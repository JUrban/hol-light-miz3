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
  ("@binding:nums.ml:35:4:IND_SUC_0_EXISTS:0", {miz|?(f:ind->ind) (z:ind).
    (!(x1:ind) (x2:ind).
         ((f:ind->ind) (x1:ind) = (f:ind->ind) (x2:ind)) =
         (x1:ind) =
         (x2:ind)) /\
    (!(x:ind). ~((f:ind->ind) (x:ind) = (z:ind))) [1]
proof
  !(f:ind->ind).
      (ONE_ONE:(ind->ind)->bool) (f:ind->ind) /\
      ~(ONTO:(ind->ind)->bool) (f:ind->ind)
      ==> (?(f':ind->ind) (z:ind).
               (!(x1:ind) (x2:ind).
                    ((f':ind->ind) (x1:ind) = (f':ind->ind) (x2:ind)) =
                    (x1:ind) =
                    (x2:ind)) /\
               (!(x:ind). ~((f':ind->ind) (x:ind) = (z:ind)))) [2]
  proof
    let f be ind->ind;
    assume (ONE_ONE:(ind->ind)->bool) (f:ind->ind) /\
           ~(ONTO:(ind->ind)->bool) (f:ind->ind) [3];
    (!(x1:ind) (x2:ind).
         (f:ind->ind) (x1:ind) = (f:ind->ind) (x2:ind)
         ==> (x1:ind) = (x2:ind)) /\
    ~(!(y:ind). ?(x:ind). (y:ind) = (f:ind->ind) (x:ind))
    ==> (?(z:ind).
             (!(x1:ind) (x2:ind).
                  ((f:ind->ind) (x1:ind) = (f:ind->ind) (x2:ind)) =
                  (x1:ind) =
                  (x2:ind)) /\
             (!(x:ind). ~((f:ind->ind) (x:ind) = (z:ind)))) [4]
      by MESON_TAC [];
    (ONE_ONE:(ind->ind)->bool) (f:ind->ind) /\
    ~(ONTO:(ind->ind)->bool) (f:ind->ind)
    ==> (?(z:ind).
             (!(x1:ind) (x2:ind).
                  ((f:ind->ind) (x1:ind) = (f:ind->ind) (x2:ind)) =
                  (x1:ind) =
                  (x2:ind)) /\
             (!(x:ind). ~((f:ind->ind) (x:ind) = (z:ind)))) [5]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ONE_ONE; ONTO]),4;
    ?(z:ind).
        (!(x1:ind) (x2:ind).
             ((f:ind->ind) (x1:ind) = (f:ind->ind) (x2:ind)) =
             (x1:ind) =
             (x2:ind)) /\
        (!(x:ind). ~((f:ind->ind) (x:ind) = (z:ind))) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),3,5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "f:ind->ind")),3,6;
qed
  by MIZ3_HOL_BRANCHES [] 1 (X_CHOOSE_TAC (parse_term "f:ind->ind") INFINITY_AX),2;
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
  ("@binding:nums.ml:75:4:NOT_SUC:0", {miz|!(n:num). ~((SUC:num->num) (n:num) = (_0:num)) [1]
proof
  !(n:num).
      ~((mk_num:ind->num)
        ((IND_SUC:ind->ind) ((dest_num:num->ind) (n:num))) =
        (mk_num:ind->num) (IND_0:ind)) [2]
    by MESON_TAC [NUM_REP_RULES; fst num_tydef; snd num_tydef; IND_SUC_0];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUC_DEF; ZERO_DEF]),2;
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
        by REWRITE_TAC [fst num_tydef; snd num_tydef];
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
      (!(n':num).
           (P:num->bool) (n':num)
           ==> (P:num->bool) ((SUC:num->num) (n':num)))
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
          (\(i':ind).
               (NUM_REP:ind->bool) (i':ind) /\
               (P:num->bool) ((mk_num:ind->num) (i':ind)))
          (i:ind)
          ==> (\(i':ind).
                   (NUM_REP:ind->bool) (i':ind) /\
                   (P:num->bool) ((mk_num:ind->num) (i':ind)))
              ((IND_SUC:ind->ind) (i:ind)))
     ==> (!(a:ind).
              (NUM_REP:ind->bool) (a:ind)
              ==> (\(i:ind).
                       (NUM_REP:ind->bool) (i:ind) /\
                       (P:num->bool) ((mk_num:ind->num) (i:ind)))
                  (a:ind)))
    ==> (P:num->bool) (n:num) [20]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [GSYM ZERO_DEF; NUM_REP_RULES]),4,3,19;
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
  ("@binding:nums.ml:116:4:num_Axiom:0", {miz|!(e:A) (f:A->num->A).
    ?!(fn:num->A).
        (fn:num->A) (_0:num) = (e:A) /\
        (!(n:num).
             (fn:num->A) ((SUC:num->num) (n:num)) =
             (f:A->num->A) ((fn:num->A) (n:num)) (n:num)) [1]
proof
  let e be A;
  let f be A->num->A;
  !(PRG:num->A->bool).
      (PRG:num->A->bool) (_0:num) (e:A) /\
      (!(b:A) (n:num).
           (PRG:num->A->bool) (n:num) (b:A)
           ==> (PRG:num->A->bool) ((SUC:num->num) (n:num))
               ((f:A->num->A) (b:A) (n:num)))
      ==> (!(PRG':num->A->bool).
               (PRG':num->A->bool) (_0:num) (e:A) /\
               (!(b:A) (n:num).
                    (PRG':num->A->bool) (n:num) (b:A)
                    ==> (PRG':num->A->bool) ((SUC:num->num) (n:num))
                        ((f:A->num->A) (b:A) (n:num)))
               ==> (!(a0:num) (a1:A).
                        (PRG:num->A->bool) (a0:num) (a1:A)
                        ==> (PRG':num->A->bool) (a0:num) (a1:A))) /\
          (!(a0:num) (a1:A).
               (PRG:num->A->bool) (a0:num) (a1:A) =
               ((a0:num) = (_0:num) /\ (a1:A) = (e:A) \/
                (?(b:A) (n:num).
                     (a0:num) = (SUC:num->num) (n:num) /\
                     (a1:A) = (f:A->num->A) (b:A) (n:num) /\
                     (PRG:num->A->bool) (n:num) (b:A))))
      ==> (?(fn:num->A).
               (fn:num->A) (_0:num) = (e:A) /\
               (!(n:num).
                    (fn:num->A) ((SUC:num->num) (n:num)) =
                    (f:A->num->A) ((fn:num->A) (n:num)) (n:num))) [2]
  proof
    let PRG be num->A->bool;
    assume (PRG:num->A->bool) (_0:num) (e:A) /\
           (!(b:A) (n:num).
                (PRG:num->A->bool) (n:num) (b:A)
                ==> (PRG:num->A->bool) ((SUC:num->num) (n:num))
                    ((f:A->num->A) (b:A) (n:num))) [3];
    (!(a0:num) (a1:A).
         ((a0:num) = (_0:num) /\ (a1:A) = (e:A) \/
          (?(b:A) (n:num).
               (a0:num) = (SUC:num->num) (n:num) /\
               (a1:A) = (f:A->num->A) (b:A) (n:num) /\
               (PRG:num->A->bool) (n:num) (b:A))) =
         (PRG:num->A->bool) (a0:num) (a1:A))
    ==> (!(PRG':num->A->bool).
             (PRG':num->A->bool) (_0:num) (e:A) /\
             (!(b:A) (n:num).
                  (PRG':num->A->bool) (n:num) (b:A)
                  ==> (PRG':num->A->bool) ((SUC:num->num) (n:num))
                      ((f:A->num->A) (b:A) (n:num)))
             ==> (!(a0:num) (a1:A).
                      (PRG:num->A->bool) (a0:num) (a1:A)
                      ==> (PRG':num->A->bool) (a0:num) (a1:A)))
    ==> (?(fn:num->A).
             (fn:num->A) (_0:num) = (e:A) /\
             (!(n:num).
                  (fn:num->A) ((SUC:num->num) (n:num)) =
                  (f:A->num->A) ((fn:num->A) (n:num)) (n:num))) [4]
    proof
      assume !(a0:num) (a1:A).
                 ((a0:num) = (_0:num) /\ (a1:A) = (e:A) \/
                  (?(b:A) (n:num).
                       (a0:num) = (SUC:num->num) (n:num) /\
                       (a1:A) = (f:A->num->A) (b:A) (n:num) /\
                       (PRG:num->A->bool) (n:num) (b:A))) =
                 (PRG:num->A->bool) (a0:num) (a1:A) [5];
      assume !(PRG':num->A->bool).
                 (PRG':num->A->bool) (_0:num) (e:A) /\
                 (!(b:A) (n:num).
                      (PRG':num->A->bool) (n:num) (b:A)
                      ==> (PRG':num->A->bool) ((SUC:num->num) (n:num))
                          ((f:A->num->A) (b:A) (n:num)))
                 ==> (!(a0:num) (a1:A).
                          (PRG:num->A->bool) (a0:num) (a1:A)
                          ==> (PRG':num->A->bool) (a0:num) (a1:A)) [6];
      ?!(y:A).
          (_0:num) = (_0:num) /\ (y:A) = (e:A) \/
          (?(b:A) (n:num).
               (_0:num) = (SUC:num->num) (n:num) /\
               (y:A) = (f:A->num->A) (b:A) (n:num) /\
               (PRG:num->A->bool) (n:num) (b:A)) [7] by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC
  [GSYM (Miz3_import_facts.get "@binding:nums.ml:75:4:NOT_SUC:0");
  Miz3_import_facts.get "@binding:nums.ml:75:4:NOT_SUC:0";
  SUC_INJ;
  EXISTS_UNIQUE_REFL]),3,6,5;
      ?!(y:A). (PRG:num->A->bool) (_0:num) (y:A) [8]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM (fun th -> GEN_REWRITE_TAC BINDER_CONV [GSYM th])),3,6,5,7;
      !(n:num).
          (?!(y:A). (PRG:num->A->bool) (n:num) (y:A))
          ==> (?!(y:A).
                   (PRG:num->A->bool) ((SUC:num->num) (n:num)) (y:A)) [9]
      proof
        let n be num;
        assume ?!(y:A). (PRG:num->A->bool) (n:num) (y:A) [10];
        !(y:A).
            (!(y':A) (x':A).
                 (PRG:num->A->bool) (n:num) (y':A) /\
                 (PRG:num->A->bool) (n:num) (x':A)
                 ==> (y':A) = (x':A))
            ==> (PRG:num->A->bool) (n:num) (y:A)
            ==> (?(y':A) (b:A).
                     (y':A) = (f:A->num->A) (b:A) (n:num) /\
                     (PRG:num->A->bool) (n:num) (b:A)) /\
                (!(y':A) (x':A).
                     (?(b:A).
                          (y':A) = (f:A->num->A) (b:A) (n:num) /\
                          (PRG:num->A->bool) (n:num) (b:A)) /\
                     (?(b:A).
                          (x':A) = (f:A->num->A) (b:A) (n:num) /\
                          (PRG:num->A->bool) (n:num) (b:A))
                     ==> (y':A) = (x':A)) [11]
        proof
          let y be A;
          assume !(y:A) (x':A).
                     (PRG:num->A->bool) (n:num) (y:A) /\
                     (PRG:num->A->bool) (n:num) (x':A)
                     ==> (y:A) = (x':A) [12];
          assume (PRG:num->A->bool) (n:num) (y:A) [13];
          (f:A->num->A) (y:A) (n:num) = (f:A->num->A) (y:A) (n:num) /\
          (PRG:num->A->bool) (n:num) (y:A) [14]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,6,5,13,12;
          ?(y:A) (b:A).
              (y:A) = (f:A->num->A) (b:A) (n:num) /\
              (PRG:num->A->bool) (n:num) (b:A) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "(f:A->num->A) y n"; parse_term "y:A"]),3,6,5,13,12,14;
          !(b':A) (b:A) (y':A) (x':A).
              (PRG:num->A->bool) (n:num) (b':A)
              ==> (x':A) = (f:A->num->A) (b':A) (n:num)
              ==> (PRG:num->A->bool) (n:num) (b:A)
              ==> (y':A) = (f:A->num->A) (b:A) (n:num)
              ==> (y':A) = (x':A) [16]
          proof
            let b' b y' x' be A;
            assume (PRG:num->A->bool) (n:num) (b':A) [17];
            assume (x':A) = (f:A->num->A) (b':A) (n:num) [18];
            assume (PRG:num->A->bool) (n:num) (b:A) [19];
            assume (y':A) = (f:A->num->A) (b:A) (n:num) [20];
            (PRG:num->A->bool) (n:num) (b:A) /\
            (PRG:num->A->bool) (n:num) (b':A) [21]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,6,5,13,12,20,19,18,17;
            (b:A) = (b':A) [22]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),3,6,5,13,12,20,19,18,17,21;
            (f:A->num->A) (b:A) = (f:A->num->A) (b':A) [23]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),3,6,5,13,12,20,19,18,17,22;
            (f:A->num->A) (b:A) (n:num) = (f:A->num->A) (b':A) (n:num) [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_THM_TAC),3,6,5,13,12,20,19,18,17,23;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,6,5,13,12,20,19,18,17,24;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),3,6,5,13,12,15,16;
        (?(y:A). (PRG:num->A->bool) (n:num) (y:A)) /\
        (!(y:A) (x':A).
             (PRG:num->A->bool) (n:num) (y:A) /\
             (PRG:num->A->bool) (n:num) (x':A)
             ==> (y:A) = (x':A))
        ==> (?(y:A) (b:A).
                 (y:A) = (f:A->num->A) (b:A) (n:num) /\
                 (PRG:num->A->bool) (n:num) (b:A)) /\
            (!(y:A) (x':A).
                 (?(b:A).
                      (y:A) = (f:A->num->A) (b:A) (n:num) /\
                      (PRG:num->A->bool) (n:num) (b:A)) /\
                 (?(b:A).
                      (x':A) = (f:A->num->A) (b:A) (n:num) /\
                      (PRG:num->A->bool) (n:num) (b:A))
                 ==> (y:A) = (x':A)) [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_TAC (parse_term "y:A")) ASSUME_TAC)),3,6,5,11;
        (?!(y:A). (PRG:num->A->bool) (n:num) (y:A))
        ==> (?!(y:A).
                 ?(b:A).
                     (y:A) = (f:A->num->A) (b:A) (n:num) /\
                     (PRG:num->A->bool) (n:num) (b:A)) [26]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EXISTS_UNIQUE_THM]),3,6,5,25;
        ?!(y:A).
            ?(b:A).
                (y:A) = (f:A->num->A) (b:A) (n:num) /\
                (PRG:num->A->bool) (n:num) (b:A) [27]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "?!y. PRG (n:num) (y:A)")),3,6,5,10,26;
        ?!(y:A).
            ?(b:A) (n':num).
                (n:num) = (n':num) /\
                (y:A) = (f:A->num->A) (b:A) (n':num) /\
                (PRG:num->A->bool) (n':num) (b:A) [28]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [UNWIND_THM1]),3,6,5,10,27;
        ?!(y:A).
            (SUC:num->num) (n:num) = (_0:num) /\ (y:A) = (e:A) \/
            (?(b:A) (n':num).
                 (SUC:num->num) (n:num) = (SUC:num->num) (n':num) /\
                 (y:A) = (f:A->num->A) (b:A) (n':num) /\
                 (PRG:num->A->bool) (n':num) (b:A)) [29] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC
  [GSYM (Miz3_import_facts.get "@binding:nums.ml:75:4:NOT_SUC:0");
  Miz3_import_facts.get "@binding:nums.ml:75:4:NOT_SUC:0";
  SUC_INJ;
  EXISTS_UNIQUE_REFL]),3,6,5,10,28;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM (fun th -> GEN_REWRITE_TAC BINDER_CONV [GSYM th])),3,6,5,10,29;
      (?!(y:A). (PRG:num->A->bool) (_0:num) (y:A)) /\
      (!(n:num).
           (?!(y:A). (PRG:num->A->bool) (n:num) (y:A))
           ==> (?!(y:A).
                    (PRG:num->A->bool) ((SUC:num->num) (n:num)) (y:A))) [30]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (REPEAT STRIP_TAC),3,6,5,8,9;
      !(n:num). ?!(y:A). (PRG:num->A->bool) (n:num) (y:A) [31]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (Miz3_import_facts.get "@binding:nums.ml:96:4:num_INDUCTION:0")),3,6,5,30;
      !(fn:num->A).
          (!(n:num) (y:A).
               ((fn:num->A) (n:num) = (y:A)) =
               (PRG:num->A->bool) (n:num) (y:A))
          ==> (?(fn':num->A).
                   (fn':num->A) (_0:num) = (e:A) /\
                   (!(n:num).
                        (fn':num->A) ((SUC:num->num) (n:num)) =
                        (f:A->num->A) ((fn':num->A) (n:num)) (n:num))) [32]
      proof
        let fn be num->A;
        assume !(n:num) (y:A).
                   ((fn:num->A) (n:num) = (y:A)) =
                   (PRG:num->A->bool) (n:num) (y:A) [33];
        !(n:num).
            (PRG:num->A->bool) ((SUC:num->num) (n:num))
            ((f:A->num->A) ((fn:num->A) (n:num)) (n:num)) [34]
        proof
          let n be num;
          (fn:num->A) (n:num) = (fn:num->A) (n:num) [35]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REFL_TAC),3,6,5,33;
          (PRG:num->A->bool) (n:num) ((fn:num->A) (n:num)) [36]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM (fun th -> GEN_REWRITE_TAC I [GSYM th])),3,6,5,33,35;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MATCH_MP_TAC CONJUNCT2)),3,6,5,33,36;
        (fn:num->A) (_0:num) = (e:A) /\
        (!(n:num).
             (fn:num->A) ((SUC:num->num) (n:num)) =
             (f:A->num->A) ((fn:num->A) (n:num)) (n:num)) [37]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,6,5,33,34;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "fn:num->A")),3,6,5,33,37;
      (?(f':num->A).
           !(n:num) (y:A).
               (PRG:num->A->bool) (n:num) (y:A) =
               (f':num->A) (n:num) =
               (y:A))
      ==> (?(fn:num->A).
               (fn:num->A) (_0:num) = (e:A) /\
               (!(n:num).
                    (fn:num->A) ((SUC:num->num) (n:num)) =
                    (f:A->num->A) ((fn:num->A) (n:num)) (n:num))) [38]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "fn:num->A") ((o) ASSUME_TAC GSYM))),3,6,5,32;
      (!(n:num). ?!(y:A). (PRG:num->A->bool) (n:num) (y:A))
      ==> (?(fn:num->A).
               (fn:num->A) (_0:num) = (e:A) /\
               (!(n:num).
                    (fn:num->A) ((SUC:num->num) (n:num)) =
                    (f:A->num->A) ((fn:num->A) (n:num)) (n:num))) [39]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [UNIQUE_SKOLEM_ALT]),3,6,5,38;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!n:num. ?!y:A. PRG n y") MP_TAC),3,6,5,31,39;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ((o) ASSUME_TAC GSYM))),3,4;
  (?(PRG:num->A->bool).
       ((PRG:num->A->bool) (_0:num) (e:A) /\
        (!(b:A) (n:num).
             (PRG:num->A->bool) (n:num) (b:A)
             ==> (PRG:num->A->bool) ((SUC:num->num) (n:num))
                 ((f:A->num->A) (b:A) (n:num)))) /\
       (!(PRG':num->A->bool).
            (PRG':num->A->bool) (_0:num) (e:A) /\
            (!(b:A) (n:num).
                 (PRG':num->A->bool) (n:num) (b:A)
                 ==> (PRG':num->A->bool) ((SUC:num->num) (n:num))
                     ((f:A->num->A) (b:A) (n:num)))
            ==> (!(a0:num) (a1:A).
                     (PRG:num->A->bool) (a0:num) (a1:A)
                     ==> (PRG':num->A->bool) (a0:num) (a1:A))) /\
       (!(a0:num) (a1:A).
            (PRG:num->A->bool) (a0:num) (a1:A) =
            ((a0:num) = (_0:num) /\ (a1:A) = (e:A) \/
             (?(b:A) (n:num).
                  (a0:num) = (SUC:num->num) (n:num) /\
                  (a1:A) = (f:A->num->A) (b:A) (n:num) /\
                  (PRG:num->A->bool) (n:num) (b:A)))))
  ==> (?(fn:num->A).
           (fn:num->A) (_0:num) = (e:A) /\
           (!(n:num).
                (fn:num->A) ((SUC:num->num) (n:num)) =
                (f:A->num->A) ((fn:num->A) (n:num)) (n:num))) [40]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CHOOSE_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),2;
  ?(fn:num->A).
      (fn:num->A) (_0:num) = (e:A) /\
      (!(n:num).
           (fn:num->A) ((SUC:num->num) (n:num)) =
           (f:A->num->A) ((fn:num->A) (n:num)) (n:num)) [41]
    by MIZ3_HOL_BRANCHES [] 1 ((o) MP_TAC prove_inductive_relations_exist
  (parse_term "PRG _0 e /\\ (!b:A n:num. PRG n b ==> PRG (SUC n) (f b n))")),40;
  !(fn:num->A) (x':num->A).
      (!(n:num).
           (x':num->A) ((SUC:num->num) (n:num)) =
           (f:A->num->A) ((x':num->A) (n:num)) (n:num))
      ==> (x':num->A) (_0:num) = (e:A)
      ==> (!(n:num).
               (fn:num->A) ((SUC:num->num) (n:num)) =
               (f:A->num->A) ((fn:num->A) (n:num)) (n:num))
      ==> (fn:num->A) (_0:num) = (e:A)
      ==> (fn:num->A) = (x':num->A) [42]
  proof
    let fn x' be num->A;
    assume !(n:num).
               (x':num->A) ((SUC:num->num) (n:num)) =
               (f:A->num->A) ((x':num->A) (n:num)) (n:num) [43];
    assume (x':num->A) (_0:num) = (e:A) [44];
    assume !(n:num).
               (fn:num->A) ((SUC:num->num) (n:num)) =
               (f:A->num->A) ((fn:num->A) (n:num)) (n:num) [45];
    assume (fn:num->A) (_0:num) = (e:A) [46];
    !(x:num).
        (fn:num->A) (x:num) = (x':num->A) (x:num)
        ==> (f:A->num->A) ((fn:num->A) (x:num)) (x:num) =
            (f:A->num->A) ((x':num->A) (x:num)) (x:num) [47]
    proof
      let x be num;
      assume (fn:num->A) (x:num) = (x':num->A) (x:num) [48];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),46,45,44,43,48;
    (fn:num->A) (_0:num) = (x':num->A) (_0:num) /\
    (!(x:num).
         (fn:num->A) (x:num) = (x':num->A) (x:num)
         ==> (fn:num->A) ((SUC:num->num) (x:num)) =
             (x':num->A) ((SUC:num->num) (x:num))) [49]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),46,45,44,43,47;
    !(x:num). (fn:num->A) (x:num) = (x':num->A) (x:num) [50]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (Miz3_import_facts.get "@binding:nums.ml:96:4:num_INDUCTION:0")),46,45,44,43,49;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [FUN_EQ_THM]),46,45,44,43,50;
  !(fn:num->A) (x':num->A).
      ((fn:num->A) (_0:num) = (e:A) /\
       (!(n:num).
            (fn:num->A) ((SUC:num->num) (n:num)) =
            (f:A->num->A) ((fn:num->A) (n:num)) (n:num))) /\
      (x':num->A) (_0:num) = (e:A) /\
      (!(n:num).
           (x':num->A) ((SUC:num->num) (n:num)) =
           (f:A->num->A) ((x':num->A) (n:num)) (n:num))
      ==> (fn:num->A) = (x':num->A) [51]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),42;
  (?(fn:num->A).
       (fn:num->A) (_0:num) = (e:A) /\
       (!(n:num).
            (fn:num->A) ((SUC:num->num) (n:num)) =
            (f:A->num->A) ((fn:num->A) (n:num)) (n:num))) /\
  (!(fn:num->A) (x':num->A).
       ((fn:num->A) (_0:num) = (e:A) /\
        (!(n:num).
             (fn:num->A) ((SUC:num->num) (n:num)) =
             (f:A->num->A) ((fn:num->A) (n:num)) (n:num))) /\
       (x':num->A) (_0:num) = (e:A) /\
       (!(n:num).
            (x':num->A) ((SUC:num->num) (n:num)) =
            (f:A->num->A) ((x':num->A) (n:num)) (n:num))
       ==> (fn:num->A) = (x':num->A)) [52]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),41,51;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [EXISTS_UNIQUE_THM]),52;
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
  ("@binding:nums.ml:177:4:num_CASES:0", {miz|!(m:num). (m:num) = 0 \/ (?(n:num). (m:num) = (SUC:num->num) (n:num)) [1]
proof
  0 = 0 \/ (?(n:num). 0 = (SUC:num->num) (n:num)) [2] by MESON_TAC [];
  !(m:num).
      (m:num) = 0 \/ (?(n:num). (m:num) = (SUC:num->num) (n:num))
      ==> (SUC:num->num) (m:num) = 0 \/
          (?(n:num). (SUC:num->num) (m:num) = (SUC:num->num) (n:num)) [3]
  proof
    let m be num;
    assume (m:num) = 0 \/ (?(n:num). (m:num) = (SUC:num->num) (n:num)) [4];
  qed by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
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

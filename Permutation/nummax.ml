(* ========================================================================= *)
(*  Maximum of two nums and of a list of nums.                               *)
(*                                                                           *)
(*  Author: Marco Maggesi                                                    *)
(*          University of Florence, Italy                                    *)
(*          http://www.math.unifi.it/~maggesi/                               *)
(*                                                                           *)
(*          (c) Copyright, Marco Maggesi, 2005-2007                          *)
(* ========================================================================= *)

needs "Permutation/morelist.ml";;

(* ------------------------------------------------------------------------- *)
(*  Maximum of two nums.                                                     *)
(* ------------------------------------------------------------------------- *)

let MAX_LT = Miz3_inline.prove
 (`!m n p. MAX m n < p <=> m < p /\ n < p`,
   ("@binding:Permutation/nummax.ml:17:4:MAX_LT:0", {miz|forall m n p. MAX m n < p <=> m < p /\ n < p by (REWRITE_TAC [MAX] THEN ARITH_TAC);
|miz}));;

let MAX_LE = Miz3_inline.prove
 (`!m n p. MAX m n <= p <=> m <= p /\ n <= p`,
   ("@binding:Permutation/nummax.ml:21:4:MAX_LE:0", {miz|forall m n p. MAX m n <= p <=> m <= p /\ n <= p by (REWRITE_TAC [MAX] THEN ARITH_TAC);
|miz}));;

let LT_MAX = Miz3_inline.prove
 (`!m n p. p < MAX m n <=> p < m \/ p < n`,
   ("@binding:Permutation/nummax.ml:25:4:LT_MAX:0", {miz|forall m n p. p < MAX m n <=> p < m \/ p < n by (REWRITE_TAC [MAX] THEN ARITH_TAC);
|miz}));;

let LE_MAX = Miz3_inline.prove
 (`!m n p. p <= MAX m n <=> p <= m \/ p <= n`,
   ("@binding:Permutation/nummax.ml:29:4:LE_MAX:0", {miz|forall m n p. p <= MAX m n <=> p <= m \/ p <= n by (REWRITE_TAC [MAX] THEN ARITH_TAC);
|miz}));;

let MAX_SYM = Miz3_inline.prove_block
  (`!m n. MAX n m = MAX m n`,
   ("@binding:Permutation/nummax.ml:33:4:MAX_SYM:0", {miz|proof
  (forall m n. MAX n m = MAX m n <=> MAX m n = MAX n m) /\
  (forall m n. m <= n ==> MAX n m = MAX m n) [sufficient]
  proof
    thus forall m n. MAX n m = MAX m n <=> MAX m n = MAX n m
    proof
      let m n be num;
      MAX n m = MAX m n ==> MAX m n = MAX n m [forward] by SIMP_TAC [];
      MAX m n = MAX n m ==> MAX n m = MAX m n [backward] by SIMP_TAC [];
    qed by EQ_TAC, forward, backward;
    thus forall m n. m <= n ==> MAX n m = MAX m n
    proof
      let m n be num;
    qed by (SIMP_TAC [MAX] THEN ARITH_TAC);
  end;
qed by MATCH_MP_TAC WLOG_LE, sufficient;
|miz}));;

let MAX_ASSOC = Miz3_inline.prove
  (`!m n p. MAX (MAX m n) p = MAX m (MAX n p)`,
   ("@binding:Permutation/nummax.ml:38:4:MAX_ASSOC:0", {miz|!(m:num) (n:num) (p:num).
    (MAX:num->num->num) ((MAX:num->num->num) (m:num) (n:num)) (p:num) =
    (MAX:num->num->num) (m:num) ((MAX:num->num->num) (n:num) (p:num)) [1]
proof
  let m n p be num;
  (m:num) <= (n:num)
  ==> (if (if (m:num) <= (n:num) then (n:num) else (m:num)) <= (p:num)
       then (p:num)
       else if (m:num) <= (n:num) then (n:num) else (m:num)) =
      (if (m:num) <= (if (n:num) <= (p:num) then (p:num) else (n:num))
       then if (n:num) <= (p:num) then (p:num) else (n:num)
       else (m:num)) [2]
  proof
    assume (m:num) <= (n:num) [3];
    (n:num) <= (p:num)
    ==> (if (n:num) <= (p:num) then (p:num) else (n:num)) =
    (if (m:num) <= (if (n:num) <= (p:num) then (p:num) else (n:num))
     then if (n:num) <= (p:num) then (p:num) else (n:num)
     else (m:num)) [4]
    proof
      assume (n:num) <= (p:num) [5];
      ?(n:num). (m:num) <= (n:num) /\ (n:num) <= (p:num) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),3,5;
      (m:num) <= (p:num) [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC LE_TRANS),3,5,6;
      (p:num) = (if (m:num) <= (p:num) then (p:num) else (m:num)) [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SUBGOAL_THEN (parse_term "m <= p") (fun th -> REWRITE_TAC [th])),3,5,7;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,5,8;
    ~((n:num) <= (p:num))
    ==> (if (n:num) <= (p:num) then (p:num) else (n:num)) =
    (if (m:num) <= (if (n:num) <= (p:num) then (p:num) else (n:num))
     then if (n:num) <= (p:num) then (p:num) else (n:num)
     else (m:num)) [9]
    proof
      assume ~((n:num) <= (p:num)) [10];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),3,10;
    (if (n:num) <= (p:num) then (p:num) else (n:num)) =
    (if (m:num) <= (if (n:num) <= (p:num) then (p:num) else (n:num))
     then if (n:num) <= (p:num) then (p:num) else (n:num)
     else (m:num)) [11]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n <= p")),3,4,9;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,11;
  ~((m:num) <= (n:num))
  ==> (if (if (m:num) <= (n:num) then (n:num) else (m:num)) <= (p:num)
       then (p:num)
       else if (m:num) <= (n:num) then (n:num) else (m:num)) =
      (if (m:num) <= (if (n:num) <= (p:num) then (p:num) else (n:num))
       then if (n:num) <= (p:num) then (p:num) else (n:num)
       else (m:num)) [12]
  proof
    assume ~((m:num) <= (n:num)) [13];
    (n:num) <= (p:num)
    ==> (if (m:num) <= (p:num) then (p:num) else (m:num)) =
    (if (m:num) <= (if (n:num) <= (p:num) then (p:num) else (n:num))
     then if (n:num) <= (p:num) then (p:num) else (n:num)
     else (m:num)) [14]
    proof
      assume (n:num) <= (p:num) [15];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),13,15;
    ~((n:num) <= (p:num))
    ==> (if (m:num) <= (p:num) then (p:num) else (m:num)) =
    (if (m:num) <= (if (n:num) <= (p:num) then (p:num) else (n:num))
     then if (n:num) <= (p:num) then (p:num) else (n:num)
     else (m:num)) [16]
    proof
      assume ~((n:num) <= (p:num)) [17];
      ~((m:num) <= (n:num))
      ==> ~((n:num) <= (p:num))
      ==> ~((m:num) <= (p:num)) [18] from ARITH_TAC;
      ~((n:num) <= (p:num)) ==> ~((m:num) <= (p:num)) [19]
        by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM MP_TAC),13,18;
      ~((m:num) <= (p:num)) [20]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM MP_TAC),13,17,19;
      (if (m:num) <= (p:num) then (p:num) else (m:num)) = (m:num) [21]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SUBGOAL_THEN (parse_term "~(m <= p)") (fun th -> REWRITE_TAC [th])),13,17,20;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),13,17,21;
    (if (m:num) <= (p:num) then (p:num) else (m:num)) =
    (if (m:num) <= (if (n:num) <= (p:num) then (p:num) else (n:num))
     then if (n:num) <= (p:num) then (p:num) else (n:num)
     else (m:num)) [22]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n <= p")),13,14,16;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),13,22;
  (if (if (m:num) <= (n:num) then (n:num) else (m:num)) <= (p:num)
   then (p:num)
   else if (m:num) <= (n:num) then (n:num) else (m:num)) =
  (if (m:num) <= (if (n:num) <= (p:num) then (p:num) else (n:num))
   then if (n:num) <= (p:num) then (p:num) else (n:num)
   else (m:num)) [23]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "m <= n")),2,12;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MAX]),23;
|miz}));;

let MAX_ACI = Miz3_inline.prove_block
  (`(!m n. MAX n m = MAX m n) /\
    (!m n p. MAX (MAX m n) p = MAX m (MAX n p)) /\
    (!m n p. MAX m (MAX n p) = MAX n (MAX m p)) /\
    (!m. MAX m m = m) /\
    (!m n. MAX m (MAX m n) = MAX m n)`,
   ("@binding:Permutation/nummax.ml:48:4:MAX_ACI:0", {miz|proof
  forall n. MAX n n = n [fact] by (REWRITE_TAC [MAX] THEN ARITH_TAC);
qed by ASM_MESON_TAC [MAX_SYM; MAX_ASSOC], fact;
|miz}));;

let MAX_0 = Miz3_inline.prove_block
  (`(!n. MAX n 0 = n) /\ (!n. MAX 0 n = n)`,
   ("@binding:Permutation/nummax.ml:58:4:MAX_0:0", {miz|proof
  forall n. MAX n 0 = n [sufficient] by (REWRITE_TAC [MAX] THEN ARITH_TAC);
qed by REWRITE_TAC [MAX_SYM], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(*  Maximum of a list of nums.                                               *)
(* ------------------------------------------------------------------------- *)

let MAXL = define
  `MAXL [] = 0 /\
   (!h t. MAXL (CONS h t) = MAX h (MAXL t))`;;

let MAXL_LE = Miz3_inline.prove_block
  (`!l n. MAXL l <= n <=> ALL (\m. m <= n) l`,
   ("@binding:Permutation/nummax.ml:70:4:MAXL_LE:0", {miz|proof
  set P = (\l:(num)list. forall n. MAXL l <= n <=> ALL (\m. m <= n) l);
  (P []) [empty] by SIMP_TAC, ALL, LE_0, MAXL;
  now [step]
    let h be num;
    let t be (num)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, ALL, MAXL, MAX_LE, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let LT_MAXL = Miz3_inline.prove_block
  (`!l n. n < MAXL l <=> EX (\m. n < m) l`,
   ("@binding:Permutation/nummax.ml:75:4:LT_MAXL:0", {miz|proof
  set P = (\l:(num)list. forall n. n < MAXL l <=> EX (\m. n < m) l);
  (P []) [empty] by SIMP_TAC, EX, LE_0, MAXL, NOT_LT;
  now [step]
    let h be num;
    let t be (num)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, EX, LT_MAX, MAXL, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let LE_MAXL = Miz3_inline.prove_block
  (`!n l. MEM n l ==> n <= MAXL l`,
   ("@binding:Permutation/nummax.ml:80:4:LE_MAXL:0", {miz|proof
  let n be num;
  (MEM n [] ==> n <= MAXL []) [base] by REWRITE_TAC [MEM; MAXL];
  now [step]
    let h be num;
    let t be (num)list;
    assume MEM n t ==> n <= MAXL t [hyp];
    thus MEM n (CONS h t) ==> n <= MAXL (CONS h t)
    proof
      now [first]
        assume n = h [hyp2];
        thus n <= MAX h (MAXL t) by ASM_SIMP_TAC [LE_REFL; LE_MAX], hyp2;
      end;
      now [second]
        assume MEM n t [hyp3];
        thus n <= MAX h (MAXL t) by ASM_SIMP_TAC [LE_REFL; LE_MAX], hyp, hyp3;
      end;
      n = h \/ MEM n t ==> n <= MAX h (MAXL t) [sufficient] by STRIP_TAC, hyp, first, second;
    qed by REWRITE_TAC [MEM; MAXL], sufficient;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

let MEM_MAXL = Miz3_inline.prove_block
  (`!l. ~NULL l ==> MEM (MAXL l) l`,
   ("@binding:Permutation/nummax.ml:85:4:MEM_MAXL:0", {miz|proof
  ~(([] :(num)list) = ([] :(num)list))
  ==> MEM (MAXL ([] :(num)list)) ([] :(num)list) [base] by REWRITE_TAC [MEM; MAXL; NOT_CONS_NIL];
  now [step]
    let h be num;
    let t be (num)list;
    assume ~(t = []) ==> MEM (MAXL t) t [hyp];
    thus ~(CONS h t = []) ==> MEM (MAXL (CONS h t)) (CONS h t)
    proof
      MAX h (MAXL t) = h \/ MEM (MAX h (MAXL t)) t [sufficient2]
      proof
        cases;
        suppose (t = []) [case_hyp];
        qed by ASM_REWRITE_TAC [MAXL; MAX_0], case_hyp;
        suppose ~(t = []) [case_hyp2];
        qed by ASM_MESON_TAC [MAX], hyp, case_hyp2;
      end;
    qed by REWRITE_TAC [MEM; MAXL; NOT_CONS_NIL], sufficient2;
  end;
  forall l. ~(l = []) ==> MEM (MAXL l) l [sufficient] by LIST_INDUCT_TAC, base, step;
qed by REWRITE_TAC [NULL_EQ_NIL], sufficient;
|miz}));;

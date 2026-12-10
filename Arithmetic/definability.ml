(* ========================================================================= *)
(* Definability in arithmetic of important notions.                          *)
(* ========================================================================= *)

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Pairing operation.                                                        *)
(* ------------------------------------------------------------------------- *)

let NPAIR = new_definition
  `NPAIR x y = (x + y) EXP 2 + x + 1`;;

let NPAIR_NONZERO = Miz3_inline.prove
 (`!x y. ~(NPAIR x y = 0)`,
  ("@binding:Arithmetic/definability.ml:14:4:NPAIR_NONZERO:0", {miz|!(x:num) (y:num). ~((NPAIR:num->num->num) (x:num) (y:num) = 0) [1] by REWRITE_TAC [NPAIR; ADD_EQ_0; ARITH];
|miz}));;

let NPAIR_INJ_LEMMA = Miz3_inline.prove
 (`x1 + y1 < x2 + y2 ==> NPAIR x1 y1 < NPAIR x2 y2`,
  ("@binding:Arithmetic/definability.ml:18:4:NPAIR_INJ_LEMMA:0", {miz|parameter x1 y1 x2 y2 be num;
(x1:num) + (y1:num) < (x2:num) + (y2:num)
==> (NPAIR:num->num->num) (x1:num) (y1:num) <
    (NPAIR:num->num->num) (x2:num) (y2:num) [1]
proof
  assume (x1:num) + (y1:num) < (x2:num) + (y2:num) [2];
  ((x1:num) + (y1:num)) * ((x1:num) + (y1:num)) + (x1:num) <
  (SUC:num->num) ((x1:num) + (y1:num)) *
  (SUC:num->num) ((x1:num) + (y1:num)) [3]
    by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),2;
  (SUC:num->num) ((x1:num) + (y1:num)) *
  (SUC:num->num) ((x1:num) + (y1:num)) <=
  ((x2:num) + (y2:num)) * ((x2:num) + (y2:num)) + (x2:num) [4]
    by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [LE_TRANS; LE_ADD; LE_MULT2; LE_SUC_LT]),2;
  ((x1:num) + (y1:num)) * ((x1:num) + (y1:num)) + (x1:num) <
  (SUC:num->num) ((x1:num) + (y1:num)) *
  (SUC:num->num) ((x1:num) + (y1:num)) /\
  (SUC:num->num) ((x1:num) + (y1:num)) *
  (SUC:num->num) ((x1:num) + (y1:num)) <=
  ((x2:num) + (y2:num)) * ((x2:num) + (y2:num)) + (x2:num) [5]
    by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),2,3,4;
  ?(n:num).
      ((x1:num) + (y1:num)) * ((x1:num) + (y1:num)) + (x1:num) <
      (n:num) /\
      (n:num) <=
      ((x2:num) + (y2:num)) * ((x2:num) + (y2:num)) + (x2:num) [6]
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "SUC(x1 + y1) * SUC(x1 + y1)")),2,5;
  ((x1:num) + (y1:num)) * ((x1:num) + (y1:num)) + (x1:num) <
  ((x2:num) + (y2:num)) * ((x2:num) + (y2:num)) + (x2:num) [7]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC LTE_TRANS),2,6;
  ((x1:num) + (y1:num)) * ((x1:num) + (y1:num)) + (x1:num) + 1 <
  ((x2:num) + (y2:num)) * ((x2:num) + (y2:num)) + (x2:num) + 1 [8]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [ARITH_RULE (parse_term "x + y + 1 < u + v + 1 <=> x + y < u + v")]),2,7;
qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NPAIR; EXP_2]),2,8;
|miz}));;

let NPAIR_INJ = Miz3_inline.prove
 (`(NPAIR x y = NPAIR x' y') <=> (x = x') /\ (y = y')`,
  ("@binding:Arithmetic/definability.ml:26:4:NPAIR_INJ:0", {miz|parameter x x' y y' be num;
((NPAIR:num->num->num) (x:num) (y:num) =
 (NPAIR:num->num->num) (x':num) (y':num)) =
((x:num) = (x':num) /\ (y:num) = (y':num)) [1]
proof
  (NPAIR:num->num->num) (x:num) (y:num) =
  (NPAIR:num->num->num) (x':num) (y':num)
  ==> (x:num) = (x':num) /\ (y:num) = (y':num) [2]
  proof
    assume (NPAIR:num->num->num) (x:num) (y:num) =
           (NPAIR:num->num->num) (x':num) (y':num) [3];
    (x':num) + (y':num) = (x:num) + (y:num) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [LT_CASES; NPAIR_INJ_LEMMA; LT_REFL]),3;
    (x':num) + (y':num) = (x:num) + (y:num)
    ==> (x:num) = (x':num) /\ (y:num) = (y':num) [5]
    proof
      assume (x':num) + (y':num) = (x:num) + (y:num) [6];
      (x':num) + (y':num) = (x:num) + (y:num)
      ==> ((x:num) + (y:num)) * ((x:num) + (y:num)) + (x:num) + 1 =
          ((x:num) + (y:num)) * ((x:num) + (y:num)) + (x':num) + 1
      ==> (x:num) = (x':num) /\ (y:num) = (y':num) [7] from ARITH_TAC;
      (x':num) + (y':num) = (x:num) + (y:num)
      ==> (NPAIR:num->num->num) (x:num) (y:num) =
          (NPAIR:num->num->num) (x':num) (y':num)
      ==> (x:num) = (x':num) /\ (y:num) = (y':num) [8]
        by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [NPAIR; EXP_2]),7;
      (NPAIR:num->num->num) (x:num) (y:num) =
      (NPAIR:num->num->num) (x':num) (y':num)
      ==> (x:num) = (x':num) /\ (y:num) = (y':num) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (UNDISCH_TAC (parse_term "x' + y' = x + y")),6,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "NPAIR x y = NPAIR x' y'")),3,6,9;
    (x:num) = (x':num) /\ (y:num) = (y':num) [10]
      by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "x' + y' = x + y") ASSUME_TAC),3,4,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,10;
  (y:num) = (y':num)
  ==> (x:num) = (x':num)
  ==> (NPAIR:num->num->num) (x:num) (y:num) =
      (NPAIR:num->num->num) (x':num) (y':num) [11]
  proof
    assume (y:num) = (y':num) [12];
    assume (x:num) = (x':num) [13];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),13,12;
  (x:num) = (x':num) /\ (y:num) = (y':num)
  ==> (NPAIR:num->num->num) (x:num) (y:num) =
      (NPAIR:num->num->num) (x':num) (y':num) [14]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),11;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,14;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Decreasingness.                                                           *)
(* ------------------------------------------------------------------------- *)

let NPAIR_LT = Miz3_inline.prove
 (`!x y. x < NPAIR x y /\ y < NPAIR x y`,
  ("@binding:Arithmetic/definability.ml:39:4:NPAIR_LT:0", {miz|!(x:num) (y:num).
    (x:num) < (NPAIR:num->num->num) (x:num) (y:num) /\
    (y:num) < (NPAIR:num->num->num) (x:num) (y:num) [1]
proof
  let x y be num;
  (y:num) < ((x:num) + (y:num)) + (x:num) + 1 [2] by ARITH_TAC;
  (y:num) < ((x:num) + (y:num)) + (x:num) + 1 /\
  ((x:num) + (y:num)) + (x:num) + 1 <=
  ((x:num) + (y:num)) EXP 2 + (x:num) + 1 [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LE_ADD_RCANCEL; EXP_2; LE_SQUARE_REFL]),2;
  ?(n:num).
      (y:num) < (n:num) /\
      (n:num) <= ((x:num) + (y:num)) EXP 2 + (x:num) + 1 [4]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(x + y) + x + 1")),3;
  (y:num) < ((x:num) + (y:num)) EXP 2 + (x:num) + 1 [5]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC LTE_TRANS),4;
  (x:num) < ((x:num) + (y:num)) EXP 2 + (x:num) + 1 /\
  (y:num) < ((x:num) + (y:num)) EXP 2 + (x:num) + 1 [6]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ARITH_RULE (parse_term "x < a + x + 1")]),5;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NPAIR]),6;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Auxiliary concepts needed. NB: these are Delta so can be negated freely.  *)
(* ------------------------------------------------------------------------- *)

let primepow = new_definition
  `primepow p x <=> prime(p) /\ ?n. x = p EXP n`;;

let divides_DELTA = Miz3_inline.prove
 (`m divides n <=> ?x. x <= n /\ n = m * x`,
  ("@binding:Arithmetic/definability.ml:54:4:divides_DELTA:0", {miz|parameter n m be num;
(num_divides:num->num->bool) (m:num) (n:num) =
(?(x:num). (x:num) <= (n:num) /\ (n:num) = (m:num) * (x:num)) [1]
proof
  (m:num) = 0
  ==> (?(x:num). (n:num) = (m:num) * (x:num)) =
      (?(x:num). (x:num) <= (n:num) /\ (n:num) = (m:num) * (x:num)) [2]
  proof
    assume (m:num) = 0 [3];
    ((n:num) = 0) = (?(x:num). (x:num) <= (n:num) /\ (n:num) = 0) [4]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC [LE_REFL]),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES]),3,4;
  ~((m:num) = 0)
  ==> (?(x:num). (n:num) = (m:num) * (x:num)) =
      (?(x:num). (x:num) <= (n:num) /\ (n:num) = (m:num) * (x:num)) [5]
  proof
    assume ~((m:num) = 0) [6];
    !(x:num).
        ((n:num) = (m:num) * (x:num)) =
        ((x:num) <= (n:num) /\ (n:num) = (m:num) * (x:num)) [7]
    proof
      let x be num;
      !(d:num).
          (m:num) = 1 + (d:num)
          ==> (n:num) = (x:num) + (d:num) * (x:num)
          ==> (?(d':num).
                   (x:num) + (d:num) * (x:num) = (x:num) + (d':num)) [8]
        by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),6;
      1 <= (m:num)
      ==> (n:num) = (m:num) * (x:num)
      ==> (x:num) <= (m:num) * (x:num) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [LE_EXISTS; LEFT_IMP_EXISTS_THM; RIGHT_ADD_DISTRIB; MULT_CLAUSES]),6,8;
      (n:num) = (m:num) * (x:num) ==> (x:num) <= (m:num) * (x:num) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM
  ((o) MP_TAC (MATCH_MP (ARITH_RULE (parse_term "~(m = 0) ==> 1 <= m"))))),6,9;
      (n:num) = (m:num) * (x:num)
      ==> (x:num) <= (n:num) /\ (n:num) = (m:num) * (x:num) [11]
        by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC []),6,10;
      (x:num) <= (n:num) /\ (n:num) = (m:num) * (x:num)
      ==> (n:num) = (m:num) * (x:num) [12]
        by MIZ3_HOL_CONTEXT [""] (SIMP_TAC []),6;
    qed by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),6,11,12;
    (\(x:num). (n:num) = (m:num) * (x:num)) =
    (\(x:num). (x:num) <= (n:num) /\ (n:num) = (m:num) * (x:num)) [13]
      by MIZ3_HOL_BRANCHES [""] 1 (ABS_TAC),6,7;
    (?(x:num). (n:num) = (m:num) * (x:num)) =
    (?(x:num). (x:num) <= (n:num) /\ (n:num) = (m:num) * (x:num)) [14]
      by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),6,13;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),6,14;
  (?(x:num). (n:num) = (m:num) * (x:num)) =
  (?(x:num). (x:num) <= (n:num) /\ (n:num) = (m:num) * (x:num)) [15]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "m = 0")),2,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [divides]),15;
|miz}));;

let prime_DELTA = Miz3_inline.prove
 (`prime(p) <=> 2 <= p /\ !n. n < p ==> n divides p ==> n = 1`,
  ("@binding:Arithmetic/definability.ml:64:4:prime_DELTA:0", {miz|parameter p be num;
(prime:num->bool) (p:num) =
(2 <= (p:num) /\
 (!(n:num).
      (n:num) < (p:num)
      ==> (num_divides:num->num->bool) (n:num) (p:num)
      ==> (n:num) = 1)) [1]
proof
  (p:num) = 0
  ==> (prime:num->bool) (p:num) =
      (2 <= (p:num) /\
       (!(n:num).
            (n:num) < (p:num)
            ==> (num_divides:num->num->bool) (n:num) (p:num)
            ==> (n:num) = 1)) [2]
  proof
    assume (p:num) = 0 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ARITH; PRIME_0]),3;
  ~((p:num) = 0)
  ==> (prime:num->bool) (p:num) =
      (2 <= (p:num) /\
       (!(n:num).
            (n:num) < (p:num)
            ==> (num_divides:num->num->bool) (n:num) (p:num)
            ==> (n:num) = 1)) [4]
  proof
    assume ~((p:num) = 0) [5];
    (p:num) = 1
    ==> (prime:num->bool) (p:num) =
        (2 <= (p:num) /\
         (!(n:num).
              (n:num) < (p:num)
              ==> (num_divides:num->num->bool) (n:num) (p:num)
              ==> (n:num) = 1)) [6]
    proof
      assume (p:num) = 1 [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [ARITH; PRIME_1]),5,7;
    ~((p:num) = 1)
    ==> (prime:num->bool) (p:num) =
        (2 <= (p:num) /\
         (!(n:num).
              (n:num) < (p:num)
              ==> (num_divides:num->num->bool) (n:num) (p:num)
              ==> (n:num) = 1)) [8]
    proof
      assume ~((p:num) = 1) [9];
      (prime:num->bool) (p:num)
      ==> 2 <= (p:num) /\
          (!(n:num).
               (n:num) < (p:num)
               ==> (num_divides:num->num->bool) (n:num) (p:num)
               ==> (n:num) = 1) [10]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [prime; LT_REFL; PRIME_GE_2]),5,9;
      2 <= (p:num) /\
      (!(n:num).
           (n:num) < (p:num)
           ==> (num_divides:num->num->bool) (n:num) (p:num)
           ==> (n:num) = 1)
      ==> (prime:num->bool) (p:num) [11]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [prime; DIVIDES_LE; LE_LT]),5,9;
      (prime:num->bool) (p:num) =
      (2 <= (p:num) /\
       (!(n:num).
            (n:num) < (p:num)
            ==> (num_divides:num->num->bool) (n:num) (p:num)
            ==> (n:num) = 1)) [12]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (EQ_TAC),5,9,10,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [ARITH; PRIME_1]),5,9,12;
    (prime:num->bool) (p:num) =
    (2 <= (p:num) /\
     (!(n:num).
          (n:num) < (p:num)
          ==> (num_divides:num->num->bool) (n:num) (p:num)
          ==> (n:num) = 1)) [13]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "p = 1")),5,6,8;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ARITH; PRIME_0]),5,13;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "p = 0")),2,4;
|miz}));;

let primepow_DELTA = Miz3_inline.prove
 (`primepow p x <=>
        prime(p) /\ ~(x = 0) /\
        !z. z <= x ==> z divides x ==> z = 1 \/ p divides z`,
  ("@binding:Arithmetic/definability.ml:71:4:primepow_DELTA:0", {miz|parameter x p be num;
(primepow:num->num->bool) (p:num) (x:num) =
((prime:num->bool) (p:num) /\
 ~((x:num) = 0) /\
 (!(z:num).
      (z:num) <= (x:num)
      ==> (num_divides:num->num->bool) (z:num) (x:num)
      ==> (z:num) = 1 \/ (num_divides:num->num->bool) (p:num) (z:num))) [1]
proof
  (prime:num->bool) (p:num)
  ==> ((prime:num->bool) (p:num) /\
       (?(n:num). (x:num) = (p:num) EXP (n:num))) =
      ((prime:num->bool) (p:num) /\
       ~((x:num) = 0) /\
       (!(z:num).
            (z:num) <= (x:num)
            ==> (num_divides:num->num->bool) (z:num) (x:num)
            ==> (z:num) = 1 \/
                (num_divides:num->num->bool) (p:num) (z:num))) [2]
  proof
    assume (prime:num->bool) (p:num) [3];
    (x:num) = 0
    ==> (?(n:num). (x:num) = (p:num) EXP (n:num)) =
        (~((x:num) = 0) /\
         (!(z:num).
              (z:num) <= (x:num)
              ==> (num_divides:num->num->bool) (z:num) (x:num)
              ==> (z:num) = 1 \/
                  (num_divides:num->num->bool) (p:num) (z:num))) [4]
    proof
      assume (x:num) = 0 [5];
      ~(?(n:num). 0 = (p:num) EXP (n:num)) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [EXP_EQ_0; PRIME_0]),3,5;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,5,6;
    ~((x:num) = 0)
    ==> (?(n:num). (x:num) = (p:num) EXP (n:num)) =
        (~((x:num) = 0) /\
         (!(z:num).
              (z:num) <= (x:num)
              ==> (num_divides:num->num->bool) (z:num) (x:num)
              ==> (z:num) = 1 \/
                  (num_divides:num->num->bool) (p:num) (z:num))) [7]
    proof
      assume ~((x:num) = 0) [8];
      (!(d:num).
           (num_divides:num->num->bool) (d:num) (x:num)
           ==> (d:num) = 1 \/
               (num_divides:num->num->bool) (p:num) (d:num)) =
      (!(z:num).
           (z:num) <= (x:num)
           ==> (num_divides:num->num->bool) (z:num) (x:num)
           ==> (z:num) = 1 \/
               (num_divides:num->num->bool) (p:num) (z:num)) [9]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [DIVIDES_LE]),3,8;
      (?(n:num). (x:num) = (p:num) EXP (n:num)) =
      (!(z:num).
           (z:num) <= (x:num)
           ==> (num_divides:num->num->bool) (z:num) (x:num)
           ==> (z:num) = 1 \/
               (num_divides:num->num->bool) (p:num) (z:num)) [10]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [PRIME_POWER_EXISTS_ALT]),3,8,9;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,8,10;
    (?(n:num). (x:num) = (p:num) EXP (n:num)) =
    (~((x:num) = 0) /\
     (!(z:num).
          (z:num) <= (x:num)
          ==> (num_divides:num->num->bool) (z:num) (x:num)
          ==> (z:num) = 1 \/
              (num_divides:num->num->bool) (p:num) (z:num))) [11]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "x = 0")),3,4,7;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,11;
  ~(prime:num->bool) (p:num)
  ==> ((prime:num->bool) (p:num) /\
       (?(n:num). (x:num) = (p:num) EXP (n:num))) =
      ((prime:num->bool) (p:num) /\
       ~((x:num) = 0) /\
       (!(z:num).
            (z:num) <= (x:num)
            ==> (num_divides:num->num->bool) (z:num) (x:num)
            ==> (z:num) = 1 \/
                (num_divides:num->num->bool) (p:num) (z:num))) [12]
  proof
    assume ~(prime:num->bool) (p:num) [13];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),13;
  ((prime:num->bool) (p:num) /\
   (?(n:num). (x:num) = (p:num) EXP (n:num))) =
  ((prime:num->bool) (p:num) /\
   ~((x:num) = 0) /\
   (!(z:num).
        (z:num) <= (x:num)
        ==> (num_divides:num->num->bool) (z:num) (x:num)
        ==> (z:num) = 1 \/ (num_divides:num->num->bool) (p:num) (z:num))) [14]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "prime(p)")),2,12;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [primepow]),14;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Sigma-representability of reflexive transitive closure.                   *)
(* ------------------------------------------------------------------------- *)

let PSEQ = new_recursive_definition num_RECURSION
  `(PSEQ p f m 0 = 0) /\
   (PSEQ p f m (SUC n) = f m + p * PSEQ p f (SUC m) n)`;;

let PSEQ_SPLIT = Miz3_inline.prove
 (`!f p n m r.
        PSEQ p f m (n + r) = PSEQ p f m n + p EXP n * PSEQ p f (m + n) r`,
  ("@binding:Arithmetic/definability.ml:89:4:PSEQ_SPLIT:0", {miz|!(f:num->num) (p:num) (n:num) (m:num) (r:num).
    (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num) (m:num)
    ((n:num) + (r:num)) =
    (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num) (m:num)
    (n:num) +
    (p:num) EXP (n:num) *
    (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
    ((m:num) + (n:num))
    (r:num) [1]
proof
  let f be num->num;
  !(p:num) (n:num) (m:num) (r:num).
      (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
      (m:num)
      ((n:num) + (r:num)) =
      (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
      (m:num)
      (n:num) +
      (p:num) EXP (n:num) *
      (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
      ((m:num) + (n:num))
      (r:num) [2]
  proof
    let p be num;
    !(m:num) (r:num).
        (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
        (m:num)
        (0 + (r:num)) =
        (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
        (m:num)
        0 +
        (p:num) EXP 0 *
        (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
        ((m:num) + 0)
        (r:num) [3]
      by REWRITE_TAC [ADD_CLAUSES; EXP; MULT_CLAUSES; PSEQ];
    !(n:num).
        (!(m:num) (r:num).
             (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
             (m:num)
             ((n:num) + (r:num)) =
             (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
             (m:num)
             (n:num) +
             (p:num) EXP (n:num) *
             (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
             ((m:num) + (n:num))
             (r:num))
        ==> (!(m:num) (r:num).
                 (PSEQ:num->(num->num)->num->num->num) (p:num)
                 (f:num->num)
                 (m:num)
                 ((SUC:num->num) (n:num) + (r:num)) =
                 (PSEQ:num->(num->num)->num->num->num) (p:num)
                 (f:num->num)
                 (m:num)
                 ((SUC:num->num) (n:num)) +
                 (p:num) EXP (SUC:num->num) (n:num) *
                 (PSEQ:num->(num->num)->num->num->num) (p:num)
                 (f:num->num)
                 ((m:num) + (SUC:num->num) (n:num))
                 (r:num)) [4]
    proof
      let n be num;
      assume !(m:num) (r:num).
                 (PSEQ:num->(num->num)->num->num->num) (p:num)
                 (f:num->num)
                 (m:num)
                 ((n:num) + (r:num)) =
                 (PSEQ:num->(num->num)->num->num->num) (p:num)
                 (f:num->num)
                 (m:num)
                 (n:num) +
                 (p:num) EXP (n:num) *
                 (PSEQ:num->(num->num)->num->num->num) (p:num)
                 (f:num->num)
                 ((m:num) + (n:num))
                 (r:num) [5];
      !(m:num) (r:num).
          (p:num) *
          ((PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
           ((SUC:num->num) (m:num))
           (n:num) +
           (p:num) EXP (n:num) *
           (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
           ((SUC:num->num) (m:num) + (n:num))
           (r:num)) =
          (p:num) *
          (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
          ((SUC:num->num) (m:num))
          (n:num) +
          ((p:num) * (p:num) EXP (n:num)) *
          (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
          ((SUC:num->num) ((m:num) + (n:num)))
          (r:num) [6]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LEFT_ADD_DISTRIB; MULT_AC; ADD_CLAUSES]),5;
      !(m:num) (r:num).
          (f:num->num) (m:num) +
          (p:num) *
          (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
          ((SUC:num->num) (m:num))
          ((n:num) + (r:num)) =
          ((f:num->num) (m:num) +
           (p:num) *
           (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
           ((SUC:num->num) (m:num))
           (n:num)) +
          ((p:num) * (p:num) EXP (n:num)) *
          (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
          ((SUC:num->num) ((m:num) + (n:num)))
          (r:num) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [GSYM ADD_ASSOC; EQ_ADD_LCANCEL]),5,6;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ADD_CLAUSES; EXP; MULT_CLAUSES; PSEQ]),5,7;
  qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let PSEQ_1 = Miz3_inline.prove
 (`PSEQ p f m 1 = f m`,
  ("@binding:Arithmetic/definability.ml:97:4:PSEQ_1:0", {miz|parameter p m be num;
parameter f be num->num;
(PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num) (m:num) 1 =
(f:num->num) (m:num) [1] by REWRITE_TAC [num_CONV (parse_term "1"); ADD_CLAUSES; MULT_CLAUSES; PSEQ];
|miz}));;

let PSEQ_BOUND = Miz3_inline.prove
 (`!n. ~(p = 0) /\ (!i. i < n ==> f i < p) ==> PSEQ p f 0 n < p EXP n`,
  ("@binding:Arithmetic/definability.ml:101:4:PSEQ_BOUND:0", {miz|parameter f be num->num;
parameter p be num;
!(n:num).
    ~((p:num) = 0) /\
    (!(i:num). (i:num) < (n:num) ==> (f:num->num) (i:num) < (p:num))
    ==> (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num) 0
        (n:num) <
        (p:num) EXP (n:num) [1]
proof
  (p:num) = 0
  ==> (!(n:num).
           ~((p:num) = 0) /\
           (!(i:num).
                (i:num) < (n:num) ==> (f:num->num) (i:num) < (p:num))
           ==> (PSEQ:num->(num->num)->num->num->num) (p:num)
               (f:num->num)
               0
               (n:num) <
               (p:num) EXP (n:num)) [2]
  proof
    assume (p:num) = 0 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
  ~((p:num) = 0)
  ==> (!(n:num).
           ~((p:num) = 0) /\
           (!(i:num).
                (i:num) < (n:num) ==> (f:num->num) (i:num) < (p:num))
           ==> (PSEQ:num->(num->num)->num->num->num) (p:num)
               (f:num->num)
               0
               (n:num) <
               (p:num) EXP (n:num)) [4]
  proof
    assume ~((p:num) = 0) [5];
    (!(i:num). (i:num) < 0 ==> (f:num->num) (i:num) < (p:num))
    ==> (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num) 0 0 <
        (p:num) EXP 0 [6]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [PSEQ; EXP; ARITH]),5;
    !(n:num).
        ((!(i:num).
              (i:num) < (n:num) ==> (f:num->num) (i:num) < (p:num))
         ==> (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
             0
             (n:num) <
             (p:num) EXP (n:num))
        ==> (!(i:num).
                 (i:num) < (SUC:num->num) (n:num)
                 ==> (f:num->num) (i:num) < (p:num))
        ==> (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
            0
            ((SUC:num->num) (n:num)) <
            (p:num) EXP (SUC:num->num) (n:num) [7]
    proof
      let n be num;
      assume (!(i:num).
                  (i:num) < (n:num) ==> (f:num->num) (i:num) < (p:num))
             ==> (PSEQ:num->(num->num)->num->num->num) (p:num)
                 (f:num->num)
                 0
                 (n:num) <
                 (p:num) EXP (n:num) [8];
      (!(i:num).
           (i:num) < (SUC:num->num) (n:num)
           ==> (f:num->num) (i:num) < (p:num))
      ==> (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num) 0
          ((SUC:num->num) (n:num)) <
          (p:num) EXP (SUC:num->num) (n:num) [9]
      proof
        assume !(i:num).
                   (i:num) < (SUC:num->num) (n:num)
                   ==> (f:num->num) (i:num) < (p:num) [10];
        (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num) 0
        ((n:num) + 1) =
        (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num) 0
        (n:num) +
        (p:num) EXP (n:num) *
        (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
        (n:num)
        1
        ==> (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
            0
            (n:num) +
            (p:num) EXP (n:num) *
            (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
            (n:num)
            1 <
            (p:num) EXP ((n:num) + 1) [11]
        proof
          assume (PSEQ:num->(num->num)->num->num->num) (p:num)
                 (f:num->num)
                 0
                 ((n:num) + 1) =
                 (PSEQ:num->(num->num)->num->num->num) (p:num)
                 (f:num->num)
                 0
                 (n:num) +
                 (p:num) EXP (n:num) *
                 (PSEQ:num->(num->num)->num->num->num) (p:num)
                 (f:num->num)
                 (n:num)
                 1 [12];
          (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
          (n:num)
          1 <
          (p:num) EXP 1 [13]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [EXP_1; PSEQ_1; LT]),5,8,10,12;
          (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
          (n:num)
          1 +
          1 <=
          (p:num) EXP 1 [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "x < p ==> x + 1 <= p"))),5,8,10,12,13;
          (p:num) EXP (n:num) *
          ((PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
           (n:num)
           1 +
           1) <=
          (p:num) EXP ((n:num) + 1) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [EXP_ADD; LE_MULT_LCANCEL; EXP_EQ_0]),5,8,10,12,14;
          (p:num) EXP (n:num) +
          (p:num) EXP (n:num) *
          (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
          (n:num)
          1 <=
          (p:num) EXP ((n:num) + 1) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "p + p * q = p * (q + 1)")]),5,8,10,12,15;
          (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num) 0
          (n:num) +
          (p:num) EXP (n:num) *
          (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
          (n:num)
          1 <
          (p:num) EXP (n:num) +
          (p:num) EXP (n:num) *
          (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
          (n:num)
          1 /\
          (p:num) EXP (n:num) +
          (p:num) EXP (n:num) *
          (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
          (n:num)
          1 <=
          (p:num) EXP ((n:num) + 1) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [LT_ADD_RCANCEL; ARITH_RULE (parse_term "i < n ==> i < SUC n")]),5,8,10,12,16;
          ?(n':num).
              (PSEQ:num->(num->num)->num->num->num) (p:num)
              (f:num->num)
              0
              (n:num) +
              (p:num) EXP (n:num) *
              (PSEQ:num->(num->num)->num->num->num) (p:num)
              (f:num->num)
              (n:num)
              1 <
              (n':num) /\
              (n':num) <= (p:num) EXP ((n:num) + 1) [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p EXP n + p EXP n * PSEQ p f n 1")),5,8,10,12,17;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC LTE_TRANS),5,8,10,12,18;
        (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num) 0
        ((n:num) + 1) =
        (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num) 0
        (n:num) +
        (p:num) EXP (n:num) *
        (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
        (0 + (n:num))
        1
        ==> (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
            0
            ((SUC:num->num) (n:num)) <
            (p:num) EXP (SUC:num->num) (n:num) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [ADD1; ADD_CLAUSES]),5,8,10,11;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "f:num->num";
     parse_term "p:num";
     parse_term "n:num";
     parse_term "0";
     parse_term "1"] PSEQ_SPLIT)),5,8,10,19;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),5,8,9;
    !(n:num).
        (!(i:num).
             (i:num) < (n:num) ==> (f:num->num) (i:num) < (p:num))
        ==> (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
            0
            (n:num) <
            (p:num) EXP (n:num) [20]
      by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),5,6,7;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),5,20;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "p = 0")),2,4;
|miz}));;

let RELPOW_LEMMA_1 = Miz3_inline.prove
 (`(f 0 = x) /\
   (f n = y) /\
   (!i. i < n ==> R (f i) (f(SUC i)))
   ==> ?p. (?i. i <= n /\ p <= SUC(FACT(f i))) /\
           prime p /\
           (?m. m < p EXP (SUC n) /\
                x < p /\ y < p /\
                (?qx. m = x + p * qx) /\
                (?ry. ry < p EXP n /\ (m = ry + p EXP n * y)) /\
                !q. q < p EXP n
                    ==> primepow p q
                        ==> ?r. r < q /\
                                ?a. a < p /\
                                    ?b. b < p /\
                                        R a b /\
                                        ?s. s <= m /\
                                            (m =
                                             r + q * (a + p * (b + p * s))))`,
  ("@binding:Arithmetic/definability.ml:117:4:RELPOW_LEMMA_1:0", {miz|parameter f be num->num;
parameter x y n be num;
parameter R be num->num->bool;
(f:num->num) 0 = (x:num) /\
(f:num->num) (n:num) = (y:num) /\
(!(i:num).
     (i:num) < (n:num)
     ==> (R:num->num->bool) ((f:num->num) (i:num))
         ((f:num->num) ((SUC:num->num) (i:num))))
==> (?(p:num).
         (?(i:num).
              (i:num) <= (n:num) /\
              (p:num) <=
              (SUC:num->num) ((FACT:num->num) ((f:num->num) (i:num)))) /\
         (prime:num->bool) (p:num) /\
         (?(m:num).
              (m:num) < (p:num) EXP (SUC:num->num) (n:num) /\
              (x:num) < (p:num) /\
              (y:num) < (p:num) /\
              (?(qx:num). (m:num) = (x:num) + (p:num) * (qx:num)) /\
              (?(ry:num).
                   (ry:num) < (p:num) EXP (n:num) /\
                   (m:num) = (ry:num) + (p:num) EXP (n:num) * (y:num)) /\
              (!(q:num).
                   (q:num) < (p:num) EXP (n:num)
                   ==> (primepow:num->num->bool) (p:num) (q:num)
                   ==> (?(r:num).
                            (r:num) < (q:num) /\
                            (?(a:num).
                                 (a:num) < (p:num) /\
                                 (?(b:num).
                                      (b:num) < (p:num) /\
                                      (R:num->num->bool) (a:num)
                                      (b:num) /\
                                      (?(s:num).
                                        (s:num) <= (m:num) /\
                                        (m:num) =
                                        (r:num) +
                                        (q:num) *
                                        ((a:num) +
                                        (p:num) *
                                        ((b:num) + (p:num) * (s:num)))))))))) [1]
proof
  (!(i:num).
       (i:num) < (n:num)
       ==> (R:num->num->bool) ((f:num->num) (i:num))
           ((f:num->num) ((SUC:num->num) (i:num))))
  ==> (f:num->num) (n:num) = (y:num)
  ==> (f:num->num) 0 = (x:num)
  ==> (?(p:num).
           (?(i:num).
                (i:num) <= (n:num) /\
                (p:num) <=
                (SUC:num->num) ((FACT:num->num) ((f:num->num) (i:num)))) /\
           (prime:num->bool) (p:num) /\
           (?(m:num).
                (m:num) < (p:num) EXP (SUC:num->num) (n:num) /\
                (x:num) < (p:num) /\
                (y:num) < (p:num) /\
                (?(qx:num). (m:num) = (x:num) + (p:num) * (qx:num)) /\
                (?(ry:num).
                     (ry:num) < (p:num) EXP (n:num) /\
                     (m:num) = (ry:num) + (p:num) EXP (n:num) * (y:num)) /\
                (!(q:num).
                     (q:num) < (p:num) EXP (n:num)
                     ==> (primepow:num->num->bool) (p:num) (q:num)
                     ==> (?(r:num).
                              (r:num) < (q:num) /\
                              (?(a:num).
                                   (a:num) < (p:num) /\
                                   (?(b:num).
                                        (b:num) < (p:num) /\
                                        (R:num->num->bool) (a:num)
                                        (b:num) /\
                                        (?(s:num).
                                          (s:num) <= (m:num) /\
                                          (m:num) =
                                          (r:num) +
                                          (q:num) *
                                          ((a:num) +
                                          (p:num) *
                                          ((b:num) + (p:num) * (s:num)))))))))) [2]
  proof
    assume !(i:num).
               (i:num) < (n:num)
               ==> (R:num->num->bool) ((f:num->num) (i:num))
                   ((f:num->num) ((SUC:num->num) (i:num))) [3];
    assume (f:num->num) (n:num) = (y:num) [4];
    assume (f:num->num) 0 = (x:num) [5];
    ?(j:num).
        (j:num) = 0 /\
        (!(i:num).
             (i:num) = 0 ==> (f:num->num) 0 <= (f:num->num) (j:num)) [6]
      from MESON_TAC [LE_REFL];
    ?(j:num).
        (j:num) <= 0 /\
        (!(i:num).
             (i:num) <= 0
             ==> (f:num->num) (i:num) <= (f:num->num) (j:num)) [7]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [LE]),6;
    !(n:num).
        (?(j:num).
             (j:num) <= (n:num) /\
             (!(i:num).
                  (i:num) <= (n:num)
                  ==> (f:num->num) (i:num) <= (f:num->num) (j:num)))
        ==> (?(j:num).
                 (j:num) <= (SUC:num->num) (n:num) /\
                 (!(i:num).
                      (i:num) <= (SUC:num->num) (n:num)
                      ==> (f:num->num) (i:num) <= (f:num->num) (j:num))) [8]
    proof
      let n be num;
      assume ?(j:num).
                 (j:num) <= (n:num) /\
                 (!(i:num).
                      (i:num) <= (n:num)
                      ==> (f:num->num) (i:num) <= (f:num->num) (j:num)) [9];
      !(j:num).
          (!(i:num).
               (i:num) <= (n:num)
               ==> (f:num->num) (i:num) <= (f:num->num) (j:num))
          ==> (j:num) <= (n:num)
          ==> (?(j:num).
                   (j:num) <= (SUC:num->num) (n:num) /\
                   (!(i:num).
                        (i:num) <= (SUC:num->num) (n:num)
                        ==> (f:num->num) (i:num) <=
                            (f:num->num) (j:num))) [10]
      proof
        let j be num;
        assume !(i:num).
                   (i:num) <= (n:num)
                   ==> (f:num->num) (i:num) <= (f:num->num) (j:num) [11];
        assume (j:num) <= (n:num) [12];
        (f:num->num) ((SUC:num->num) (n:num)) <= (f:num->num) (j:num)
        ==> (?(j:num).
                 (j:num) <= (SUC:num->num) (n:num) /\
                 (!(i:num).
                      (i:num) <= (SUC:num->num) (n:num)
                      ==> (f:num->num) (i:num) <= (f:num->num) (j:num))) [13]
        proof
          assume (f:num->num) ((SUC:num->num) (n:num)) <=
                 (f:num->num) (j:num) [14];
          !(i:num).
              (i:num) = (SUC:num->num) (n:num)
              ==> (f:num->num) (i:num) <= (f:num->num) (j:num) [15]
          proof
            let i be num;
            assume (i:num) = (SUC:num->num) (n:num) [16];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC []),9,12,11,14,16;
          !(i:num).
              (i:num) = (SUC:num->num) (n:num) \/ (i:num) <= (n:num)
              ==> (f:num->num) (i:num) <= (f:num->num) (j:num) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (REPEAT STRIP_TAC),9,12,11,14,15,11;
          !(i:num).
              (i:num) <= (SUC:num->num) (n:num)
              ==> (f:num->num) (i:num) <= (f:num->num) (j:num) [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [LE]),9,12,11,14,17;
          (j:num) <= (SUC:num->num) (n:num) /\
          (!(i:num).
               (i:num) <= (SUC:num->num) (n:num)
               ==> (f:num->num) (i:num) <= (f:num->num) (j:num)) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "j <= n ==> j <= SUC n")]),9,12,11,14,18;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "j:num")),9,12,11,14,19;
        (f:num->num) (j:num) <= (f:num->num) ((SUC:num->num) (n:num))
        ==> (?(j:num).
                 (j:num) <= (SUC:num->num) (n:num) /\
                 (!(i:num).
                      (i:num) <= (SUC:num->num) (n:num)
                      ==> (f:num->num) (i:num) <= (f:num->num) (j:num))) [20]
        proof
          assume (f:num->num) (j:num) <=
                 (f:num->num) ((SUC:num->num) (n:num)) [21];
          !(i:num).
              (i:num) = (SUC:num->num) (n:num)
              ==> (f:num->num) (i:num) <=
                  (f:num->num) ((SUC:num->num) (n:num)) [22]
          proof
            let i be num;
            assume (i:num) = (SUC:num->num) (n:num) [23];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [LE_REFL]),9,12,11,21,23;
          !(i:num).
              (i:num) <= (n:num)
              ==> (f:num->num) (i:num) <=
                  (f:num->num) ((SUC:num->num) (n:num)) [24]
          proof
            let i be num;
            assume (i:num) <= (n:num) [25];
            (f:num->num) (i:num) <=
            (f:num->num) ((SUC:num->num) (n:num)) [26]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [LE_TRANS]),9,12,11,21,25;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [LE_REFL]),9,12,11,21,25,26;
          !(i:num).
              (i:num) = (SUC:num->num) (n:num) \/ (i:num) <= (n:num)
              ==> (f:num->num) (i:num) <=
                  (f:num->num) ((SUC:num->num) (n:num)) [27]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (REPEAT STRIP_TAC),9,12,11,21,22,24;
          !(i:num).
              (i:num) <= (SUC:num->num) (n:num)
              ==> (f:num->num) (i:num) <=
                  (f:num->num) ((SUC:num->num) (n:num)) [28]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [LE]),9,12,11,21,27;
          (SUC:num->num) (n:num) <= (SUC:num->num) (n:num) /\
          (!(i:num).
               (i:num) <= (SUC:num->num) (n:num)
               ==> (f:num->num) (i:num) <=
                   (f:num->num) ((SUC:num->num) (n:num))) [29]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [LE_REFL]),9,12,11,21,28;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "SUC n")),9,12,11,21,29;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (DISJ_CASES_TAC
  (ARITH_RULE (parse_term "f(SUC n) <= f(j) \\/ f(j) <= f(SUC n)"))),9,12,11,13,20;
      ?(j:num).
          (j:num) <= (SUC:num->num) (n:num) /\
          (!(i:num).
               (i:num) <= (SUC:num->num) (n:num)
               ==> (f:num->num) (i:num) <= (f:num->num) (j:num)) [30]
        by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM (X_CHOOSE_THEN (parse_term "j:num") STRIP_ASSUME_TAC)),9,10;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),9,30;
    !(n:num).
        ?(j:num).
            (j:num) <= (n:num) /\
            (!(i:num).
                 (i:num) <= (n:num)
                 ==> (f:num->num) (i:num) <= (f:num->num) (j:num)) [31]
      by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),7,8;
    ?(j:num).
        (j:num) <= (n:num) /\
        (!(i:num).
             (i:num) <= (n:num)
             ==> (f:num->num) (i:num) <= (f:num->num) (j:num)) [32]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),5,4,3,31;
    !(ibig:num).
        (!(i:num).
             (i:num) <= (n:num)
             ==> (f:num->num) (i:num) <= (f:num->num) (ibig:num))
        ==> (ibig:num) <= (n:num)
        ==> (?(p:num).
                 (?(i:num).
                      (i:num) <= (n:num) /\
                      (p:num) <=
                      (SUC:num->num)
                      ((FACT:num->num) ((f:num->num) (i:num)))) /\
                 (prime:num->bool) (p:num) /\
                 (?(m:num).
                      (m:num) < (p:num) EXP (SUC:num->num) (n:num) /\
                      (x:num) < (p:num) /\
                      (y:num) < (p:num) /\
                      (?(qx:num).
                           (m:num) = (x:num) + (p:num) * (qx:num)) /\
                      (?(ry:num).
                           (ry:num) < (p:num) EXP (n:num) /\
                           (m:num) =
                           (ry:num) + (p:num) EXP (n:num) * (y:num)) /\
                      (!(q:num).
                           (q:num) < (p:num) EXP (n:num)
                           ==> (primepow:num->num->bool) (p:num)
                               (q:num)
                           ==> (?(r:num).
                                    (r:num) < (q:num) /\
                                    (?(a:num).
                                         (a:num) < (p:num) /\
                                         (?(b:num).
                                            (b:num) < (p:num) /\
                                            (R:num->num->bool) (a:num)
                                            (b:num) /\
                                            (?(s:num).
                                            (s:num) <= (m:num) /\
                                            (m:num) =
                                            (r:num) +
                                            (q:num) *
                                            ((a:num) +
                                            (p:num) *
                                            ((b:num) +
                                            (p:num) * (s:num)))))))))) [33]
    proof
      let ibig be num;
      assume !(i:num).
                 (i:num) <= (n:num)
                 ==> (f:num->num) (i:num) <= (f:num->num) (ibig:num) [34];
      assume (ibig:num) <= (n:num) [35];
      !(p:num).
          (p:num) <=
          (SUC:num->num) ((FACT:num->num) ((f:num->num) (ibig:num)))
          ==> (f:num->num) (ibig:num) < (p:num)
          ==> (prime:num->bool) (p:num)
          ==> (?(p:num).
                   (?(i:num).
                        (i:num) <= (n:num) /\
                        (p:num) <=
                        (SUC:num->num)
                        ((FACT:num->num) ((f:num->num) (i:num)))) /\
                   (prime:num->bool) (p:num) /\
                   (?(m:num).
                        (m:num) < (p:num) EXP (SUC:num->num) (n:num) /\
                        (x:num) < (p:num) /\
                        (y:num) < (p:num) /\
                        (?(qx:num).
                             (m:num) = (x:num) + (p:num) * (qx:num)) /\
                        (?(ry:num).
                             (ry:num) < (p:num) EXP (n:num) /\
                             (m:num) =
                             (ry:num) + (p:num) EXP (n:num) * (y:num)) /\
                        (!(q:num).
                             (q:num) < (p:num) EXP (n:num)
                             ==> (primepow:num->num->bool) (p:num)
                                 (q:num)
                             ==> (?(r:num).
                                      (r:num) < (q:num) /\
                                      (?(a:num).
                                           (a:num) < (p:num) /\
                                           (?(b:num).
                                              (b:num) < (p:num) /\
                                              (R:num->num->bool)
                                              (a:num)
                                              (b:num) /\
                                              (?(s:num).
                                              (s:num) <= (m:num) /\
                                              (m:num) =
                                              (r:num) +
                                              (q:num) *
                                              ((a:num) +
                                              (p:num) *
                                              ((b:num) +
                                              (p:num) * (s:num)))))))))) [36]
      proof
        let p be num;
        assume (p:num) <=
               (SUC:num->num)
               ((FACT:num->num) ((f:num->num) (ibig:num))) [37];
        assume (f:num->num) (ibig:num) < (p:num) [38];
        assume (prime:num->bool) (p:num) [39];
        (ibig:num) <= (n:num) /\
        (p:num) <=
        (SUC:num->num) ((FACT:num->num) ((f:num->num) (ibig:num))) [40]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,35,34,39,38,37;
        ?(i:num).
            (i:num) <= (n:num) /\
            (p:num) <=
            (SUC:num->num) ((FACT:num->num) ((f:num->num) (i:num))) [41]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "ibig:num")),5,4,3,35,34,39,38,37,40;
        ~((p:num) = 0) [42]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_0]),5,4,3,35,34,39,38,37;
        ~((p:num) = 0)
        ==> (prime:num->bool) (p:num) /\
            (?(m:num).
                 (m:num) < (p:num) EXP (SUC:num->num) (n:num) /\
                 (x:num) < (p:num) /\
                 (y:num) < (p:num) /\
                 (?(qx:num). (m:num) = (x:num) + (p:num) * (qx:num)) /\
                 (?(ry:num).
                      (ry:num) < (p:num) EXP (n:num) /\
                      (m:num) =
                      (ry:num) + (p:num) EXP (n:num) * (y:num)) /\
                 (!(q:num).
                      (q:num) < (p:num) EXP (n:num)
                      ==> (primepow:num->num->bool) (p:num) (q:num)
                      ==> (?(r:num).
                               (r:num) < (q:num) /\
                               (?(a:num).
                                    (a:num) < (p:num) /\
                                    (?(b:num).
                                         (b:num) < (p:num) /\
                                         (R:num->num->bool) (a:num)
                                         (b:num) /\
                                         (?(s:num).
                                              (s:num) <= (m:num) /\
                                              (m:num) =
                                              (r:num) +
                                              (q:num) *
                                              ((a:num) +
                                               (p:num) *
                                               ((b:num) +
                                                (p:num) * (s:num))))))))) [43]
        proof
          assume ~((p:num) = 0) [44];
          !(i:num).
              (i:num) <= (n:num) ==> (f:num->num) (i:num) < (p:num) [45]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [LET_TRANS]),5,4,3,35,34,39,38,37,44;
          (!(i:num).
               (i:num) <= (n:num) ==> (f:num->num) (i:num) < (p:num))
          ==> (?(m:num).
                   (m:num) < (p:num) EXP (SUC:num->num) (n:num) /\
                   (x:num) < (p:num) /\
                   (y:num) < (p:num) /\
                   (?(qx:num). (m:num) = (x:num) + (p:num) * (qx:num)) /\
                   (?(ry:num).
                        (ry:num) < (p:num) EXP (n:num) /\
                        (m:num) =
                        (ry:num) + (p:num) EXP (n:num) * (y:num)) /\
                   (!(q:num).
                        (q:num) < (p:num) EXP (n:num)
                        ==> (primepow:num->num->bool) (p:num) (q:num)
                        ==> (?(r:num).
                                 (r:num) < (q:num) /\
                                 (?(a:num).
                                      (a:num) < (p:num) /\
                                      (?(b:num).
                                           (b:num) < (p:num) /\
                                           (R:num->num->bool) (a:num)
                                           (b:num) /\
                                           (?(s:num).
                                                (s:num) <= (m:num) /\
                                                (m:num) =
                                                (r:num) +
                                                (q:num) *
                                                ((a:num) +
                                                 (p:num) *
                                                 ((b:num) +
                                                  (p:num) * (s:num))))))))) [46]
          proof
            assume !(i:num).
                       (i:num) <= (n:num)
                       ==> (f:num->num) (i:num) < (p:num) [47];
            ~((p:num) = 0) /\
            (!(i:num).
                 (i:num) < (SUC:num->num) (n:num)
                 ==> (f:num->num) (i:num) < (p:num)) [48]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [LT_SUC_LE]),5,4,3,35,34,39,38,37,44,47;
            (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
            0
            ((SUC:num->num) (n:num)) <
            (p:num) EXP (SUC:num->num) (n:num) [49]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PSEQ_BOUND),5,4,3,35,34,39,38,37,44,47,48;
            (x:num) < (p:num) [50]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [LE_0]),5,4,3,35,34,39,38,37,44,47;
            (y:num) < (p:num) [51]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [LE_REFL]),5,4,3,35,34,39,38,37,44,47;
            ?(qx:num).
                (x:num) +
                (p:num) *
                (PSEQ:num->(num->num)->num->num->num) (p:num)
                (f:num->num)
                ((SUC:num->num) 0)
                (n:num) =
                (x:num) + (p:num) * (qx:num) [52]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),5,4,3,35,34,39,38,37,44,47;
            ?(qx:num).
                (PSEQ:num->(num->num)->num->num->num) (p:num)
                (f:num->num)
                0
                ((SUC:num->num) (n:num)) =
                (x:num) + (p:num) * (qx:num) [53]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [PSEQ]),5,4,3,35,34,39,38,37,44,47,52;
            (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
            0
            (n:num) <
            (p:num) EXP (n:num) /\
            (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
            0
            (n:num) +
            (p:num) EXP (n:num) *
            (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
            (n:num)
            1 =
            (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
            0
            (n:num) +
            (p:num) EXP (n:num) * (y:num) [54]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [PSEQ_BOUND; PSEQ_1; LT_IMP_LE]),5,4,3,35,34,39,38,37,44,47;
            ?(ry:num).
                (ry:num) < (p:num) EXP (n:num) /\
                (PSEQ:num->(num->num)->num->num->num) (p:num)
                (f:num->num)
                0
                (n:num) +
                (p:num) EXP (n:num) *
                (PSEQ:num->(num->num)->num->num->num) (p:num)
                (f:num->num)
                (n:num)
                1 =
                (ry:num) + (p:num) EXP (n:num) * (y:num) [55]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "PSEQ p f 0 n")),5,4,3,35,34,39,38,37,44,47,54;
            (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
            0
            ((n:num) + 1) =
            (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
            0
            (n:num) +
            (p:num) EXP (n:num) *
            (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
            (n:num)
            1
            ==> (?(ry:num).
                     (ry:num) < (p:num) EXP (n:num) /\
                     (PSEQ:num->(num->num)->num->num->num) (p:num)
                     (f:num->num)
                     0
                     (n:num) +
                     (p:num) EXP (n:num) *
                     (PSEQ:num->(num->num)->num->num->num) (p:num)
                     (f:num->num)
                     (n:num)
                     1 =
                     (ry:num) + (p:num) EXP (n:num) * (y:num)) [56]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),5,4,3,35,34,39,38,37,44,47,55;
            (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
            0
            ((n:num) + 1) =
            (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
            0
            (n:num) +
            (p:num) EXP (n:num) *
            (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
            (0 + (n:num))
            1
            ==> (?(ry:num).
                     (ry:num) < (p:num) EXP (n:num) /\
                     (PSEQ:num->(num->num)->num->num->num) (p:num)
                     (f:num->num)
                     0
                     ((SUC:num->num) (n:num)) =
                     (ry:num) + (p:num) EXP (n:num) * (y:num)) [57]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ADD1; ADD_CLAUSES]),5,4,3,35,34,39,38,37,44,47,56;
            ?(ry:num).
                (ry:num) < (p:num) EXP (n:num) /\
                (PSEQ:num->(num->num)->num->num->num) (p:num)
                (f:num->num)
                0
                ((SUC:num->num) (n:num)) =
                (ry:num) + (p:num) EXP (n:num) * (y:num) [58] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "f:num->num";
     parse_term "p:num";
     parse_term "n:num";
     parse_term "0";
     parse_term "1"] PSEQ_SPLIT)),5,4,3,35,34,39,38,37,44,47,57;
            !(q:num) (n':num).
                (q:num) = (p:num) EXP (n':num)
                ==> (p:num) EXP (n':num) < (p:num) EXP (n:num)
                ==> (?(r:num).
                         (r:num) < (p:num) EXP (n':num) /\
                         (?(a:num).
                              (a:num) < (p:num) /\
                              (?(b:num).
                                   (b:num) < (p:num) /\
                                   (R:num->num->bool) (a:num) (b:num) /\
                                   (?(s:num).
                                        (s:num) <=
                                        (PSEQ:num->(num->num)->num->num->num)
                                        (p:num)
                                        (f:num->num)
                                        0
                                        ((SUC:num->num) (n:num)) /\
                                        (PSEQ:num->(num->num)->num->num->num)
                                        (p:num)
                                        (f:num->num)
                                        0
                                        ((SUC:num->num) (n:num)) =
                                        (r:num) +
                                        (p:num) EXP (n':num) *
                                        ((a:num) +
                                         (p:num) *
                                         ((b:num) + (p:num) * (s:num))))))) [59]
            proof
              let q be num;
              !(i:num).
                  (q:num) = (p:num) EXP (i:num)
                  ==> (p:num) EXP (i:num) < (p:num) EXP (n:num)
                  ==> (?(r:num).
                           (r:num) < (p:num) EXP (i:num) /\
                           (?(a:num).
                                (a:num) < (p:num) /\
                                (?(b:num).
                                     (b:num) < (p:num) /\
                                     (R:num->num->bool) (a:num) (b:num) /\
                                     (?(s:num).
                                          (s:num) <=
                                          (PSEQ:num->(num->num)->num->num->num)
                                          (p:num)
                                          (f:num->num)
                                          0
                                          ((SUC:num->num) (n:num)) /\
                                          (PSEQ:num->(num->num)->num->num->num)
                                          (p:num)
                                          (f:num->num)
                                          0
                                          ((SUC:num->num) (n:num)) =
                                          (r:num) +
                                          (p:num) EXP (i:num) *
                                          ((a:num) +
                                           (p:num) *
                                           ((b:num) +
                                            (p:num) * (s:num))))))) [60]
              proof
                let i be num;
                (i:num) < (n:num)
                ==> 2 <= (p:num)
                ==> (?(r:num).
                         (r:num) < (p:num) EXP (i:num) /\
                         (?(a:num).
                              (a:num) < (p:num) /\
                              (?(b:num).
                                   (b:num) < (p:num) /\
                                   (R:num->num->bool) (a:num) (b:num) /\
                                   (?(s:num).
                                        (s:num) <=
                                        (PSEQ:num->(num->num)->num->num->num)
                                        (p:num)
                                        (f:num->num)
                                        0
                                        ((SUC:num->num) (n:num)) /\
                                        (PSEQ:num->(num->num)->num->num->num)
                                        (p:num)
                                        (f:num->num)
                                        0
                                        ((SUC:num->num) (n:num)) =
                                        (r:num) +
                                        (p:num) EXP (i:num) *
                                        ((a:num) +
                                         (p:num) *
                                         ((b:num) + (p:num) * (s:num))))))) [61]
                proof
                  assume (i:num) < (n:num) [62];
                  assume 2 <= (p:num) [63];
                  (PSEQ:num->(num->num)->num->num->num) (p:num)
                  (f:num->num)
                  0
                  (i:num) <
                  (p:num) EXP (i:num) [64]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PSEQ_BOUND; LT_TRANS; LT_IMP_LE]),5,4,3,35,34,39,38,37,44,47,63,62;
                  1 <= ((p:num) EXP (i:num) * (p:num)) * (p:num) [65]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC
  [ARITH_RULE (parse_term "1 <= x <=> ~(x = 0)"); MULT_EQ_0; EXP_EQ_0]),5,4,3,35,34,39,38,37,44,47,63,62;
                  1 <= ((p:num) EXP (i:num) * (p:num)) * (p:num) \/
                  (PSEQ:num->(num->num)->num->num->num) (p:num)
                  (f:num->num)
                  (((i:num) + 1) + 1)
                  ((n:num) - (i:num) - 1) =
                  0 [66]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ1_TAC),5,4,3,35,34,39,38,37,44,47,63,62,65;
                  1 *
                  (PSEQ:num->(num->num)->num->num->num) (p:num)
                  (f:num->num)
                  (((i:num) + 1) + 1)
                  ((n:num) - (i:num) - 1) <=
                  (((p:num) EXP (i:num) * (p:num)) * (p:num)) *
                  (PSEQ:num->(num->num)->num->num->num) (p:num)
                  (f:num->num)
                  (((i:num) + 1) + 1)
                  ((n:num) - (i:num) - 1) [67]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LE_MULT_RCANCEL]),5,4,3,35,34,39,38,37,44,47,63,62,66;
                  (PSEQ:num->(num->num)->num->num->num) (p:num)
                  (f:num->num)
                  (((i:num) + 1) + 1)
                  ((n:num) - (i:num) - 1) <=
                  (((PSEQ:num->(num->num)->num->num->num) (p:num)
                    (f:num->num)
                    0
                    (i:num) +
                    (p:num) EXP (i:num) * (f:num->num) (i:num)) +
                   ((p:num) EXP (i:num) * (p:num)) *
                   (f:num->num) ((i:num) + 1)) +
                  (((p:num) EXP (i:num) * (p:num)) * (p:num)) *
                  (PSEQ:num->(num->num)->num->num->num) (p:num)
                  (f:num->num)
                  (((i:num) + 1) + 1)
                  ((n:num) - (i:num) - 1) [68]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "1 * a <= c ==> a <= b + c"))),5,4,3,35,34,39,38,37,44,47,63,62,67;
                  (PSEQ:num->(num->num)->num->num->num) (p:num)
                  (f:num->num)
                  (((i:num) + 1) + 1)
                  ((n:num) - (i:num) - 1) <=
                  (PSEQ:num->(num->num)->num->num->num) (p:num)
                  (f:num->num)
                  0
                  (i:num) +
                  (p:num) EXP (i:num) *
                  ((f:num->num) (i:num) +
                   (p:num) *
                   ((f:num->num) ((i:num) + 1) +
                    (p:num) *
                    (PSEQ:num->(num->num)->num->num->num) (p:num)
                    (f:num->num)
                    (((i:num) + 1) + 1)
                    ((n:num) - (i:num) - 1))) [69]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_ADD_DISTRIB; MULT_ASSOC; ADD_ASSOC]),5,4,3,35,34,39,38,37,44,47,63,62,68;
                  ?(s:num).
                      (PSEQ:num->(num->num)->num->num->num) (p:num)
                      (f:num->num)
                      (((i:num) + 1) + 1)
                      ((n:num) - (i:num) - 1) =
                      (s:num) /\
                      (s:num) <=
                      (PSEQ:num->(num->num)->num->num->num) (p:num)
                      (f:num->num)
                      0
                      (i:num) +
                      (p:num) EXP (i:num) *
                      ((f:num->num) (i:num) +
                       (p:num) *
                       ((f:num->num) ((i:num) + 1) +
                        (p:num) *
                        (PSEQ:num->(num->num)->num->num->num) (p:num)
                        (f:num->num)
                        (((i:num) + 1) + 1)
                        ((n:num) - (i:num) - 1))) [70]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [UNWIND_THM1]),5,4,3,35,34,39,38,37,44,47,63,62,69;
                  ?(s:num).
                      (s:num) <=
                      (PSEQ:num->(num->num)->num->num->num) (p:num)
                      (f:num->num)
                      0
                      (i:num) +
                      (p:num) EXP (i:num) *
                      ((f:num->num) (i:num) +
                       (p:num) *
                       ((f:num->num) ((i:num) + 1) +
                        (p:num) *
                        (PSEQ:num->(num->num)->num->num->num) (p:num)
                        (f:num->num)
                        (((i:num) + 1) + 1)
                        ((n:num) - (i:num) - 1))) /\
                      (PSEQ:num->(num->num)->num->num->num) (p:num)
                      (f:num->num)
                      (((i:num) + 1) + 1)
                      ((n:num) - (i:num) - 1) =
                      (s:num) [71]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [CONJ_SYM]),5,4,3,35,34,39,38,37,44,47,63,62,70;
                  ?(s:num).
                      (s:num) <=
                      (PSEQ:num->(num->num)->num->num->num) (p:num)
                      (f:num->num)
                      0
                      (i:num) +
                      (p:num) EXP (i:num) *
                      ((f:num->num) (i:num) +
                       (p:num) *
                       ((f:num->num) ((SUC:num->num) (i:num)) +
                        (p:num) *
                        (PSEQ:num->(num->num)->num->num->num) (p:num)
                        (f:num->num)
                        ((SUC:num->num) ((SUC:num->num) (i:num)))
                        ((n:num) - (i:num) - 1))) /\
                      (PSEQ:num->(num->num)->num->num->num) (p:num)
                      (f:num->num)
                      ((SUC:num->num) ((SUC:num->num) (i:num)))
                      ((n:num) - (i:num) - 1) =
                      (s:num) [72]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD1]),5,4,3,35,34,39,38,37,44,47,63,62,71;
                  (R:num->num->bool) ((f:num->num) (i:num))
                  ((f:num->num) ((i:num) + 1)) /\
                  (?(s:num).
                       (s:num) <=
                       (PSEQ:num->(num->num)->num->num->num) (p:num)
                       (f:num->num)
                       0
                       (i:num) +
                       (p:num) EXP (i:num) *
                       ((f:num->num) (i:num) +
                        (p:num) *
                        ((f:num->num) ((i:num) + 1) +
                         (p:num) *
                         (PSEQ:num->(num->num)->num->num->num) (p:num)
                         (f:num->num)
                         (((i:num) + 1) + 1)
                         ((n:num) - (i:num) - 1))) /\
                       (PSEQ:num->(num->num)->num->num->num) (p:num)
                       (f:num->num)
                       (((i:num) + 1) + 1)
                       ((n:num) - (i:num) - 1) =
                       (s:num)) [73]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM ADD1]),5,4,3,35,34,39,38,37,44,47,63,62,72;
                  (PSEQ:num->(num->num)->num->num->num) (p:num)
                  (f:num->num)
                  ((i:num) + 1)
                  1 <
                  (p:num) /\
                  (R:num->num->bool) ((f:num->num) (i:num))
                  ((PSEQ:num->(num->num)->num->num->num) (p:num)
                   (f:num->num)
                   ((i:num) + 1)
                  1) /\
                  (?(s:num).
                       (s:num) <=
                       (PSEQ:num->(num->num)->num->num->num) (p:num)
                       (f:num->num)
                       0
                       (i:num) +
                       (p:num) EXP (i:num) *
                       ((f:num->num) (i:num) +
                        (p:num) *
                        ((PSEQ:num->(num->num)->num->num->num) (p:num)
                         (f:num->num)
                         ((i:num) + 1)
                         1 +
                         (p:num) *
                         (PSEQ:num->(num->num)->num->num->num) (p:num)
                         (f:num->num)
                         (((i:num) + 1) + 1)
                         ((n:num) - (i:num) - 1))) /\
                       (PSEQ:num->(num->num)->num->num->num) (p:num)
                       (f:num->num)
                       (((i:num) + 1) + 1)
                       ((n:num) - (i:num) - 1) =
                       (s:num)) [74]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [PSEQ_1; ARITH_RULE (parse_term "i < n ==> i + 1 <= n")]),5,4,3,35,34,39,38,37,44,47,63,62,73;
                  (PSEQ:num->(num->num)->num->num->num) (p:num)
                  (f:num->num)
                  ((i:num) + 1)
                  1 <
                  (p:num) /\
                  (R:num->num->bool) ((f:num->num) (i:num))
                  ((PSEQ:num->(num->num)->num->num->num) (p:num)
                   (f:num->num)
                   ((i:num) + 1)
                  1) /\
                  (?(s:num).
                       (s:num) <=
                       (PSEQ:num->(num->num)->num->num->num) (p:num)
                       (f:num->num)
                       0
                       (i:num) +
                       (p:num) EXP (i:num) *
                       ((f:num->num) (i:num) +
                        (p:num) *
                        ((PSEQ:num->(num->num)->num->num->num) (p:num)
                         (f:num->num)
                         ((i:num) + 1)
                         1 +
                         (p:num) EXP 1 *
                         (PSEQ:num->(num->num)->num->num->num) (p:num)
                         (f:num->num)
                         (((i:num) + 1) + 1)
                         ((n:num) - (i:num) - 1))) /\
                       (PSEQ:num->(num->num)->num->num->num) (p:num)
                       (f:num->num)
                       ((i:num) + 1)
                       1 +
                       (p:num) EXP 1 *
                       (PSEQ:num->(num->num)->num->num->num) (p:num)
                       (f:num->num)
                       (((i:num) + 1) + 1)
                       ((n:num) - (i:num) - 1) =
                       (PSEQ:num->(num->num)->num->num->num) (p:num)
                       (f:num->num)
                       ((i:num) + 1)
                       1 +
                       (p:num) * (s:num)) [75]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [EQ_ADD_LCANCEL; EQ_MULT_LCANCEL; EXP_1]),5,4,3,35,34,39,38,37,44,47,63,62,74;
                  ?(b:num).
                      (b:num) < (p:num) /\
                      (R:num->num->bool) ((f:num->num) (i:num)) (b:num) /\
                      (?(s:num).
                           (s:num) <=
                           (PSEQ:num->(num->num)->num->num->num)
                           (p:num)
                           (f:num->num)
                           0
                           (i:num) +
                           (p:num) EXP (i:num) *
                           ((f:num->num) (i:num) +
                            (p:num) *
                            ((PSEQ:num->(num->num)->num->num->num)
                             (p:num)
                             (f:num->num)
                             ((i:num) + 1)
                             1 +
                             (p:num) EXP 1 *
                             (PSEQ:num->(num->num)->num->num->num)
                             (p:num)
                             (f:num->num)
                             (((i:num) + 1) + 1)
                             ((n:num) - (i:num) - 1))) /\
                           (PSEQ:num->(num->num)->num->num->num)
                           (p:num)
                           (f:num->num)
                           ((i:num) + 1)
                           1 +
                           (p:num) EXP 1 *
                           (PSEQ:num->(num->num)->num->num->num)
                           (p:num)
                           (f:num->num)
                           (((i:num) + 1) + 1)
                           ((n:num) - (i:num) - 1) =
                           (b:num) + (p:num) * (s:num)) [76]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "PSEQ p f (i + 1) 1")),5,4,3,35,34,39,38,37,44,47,63,62,75;
                  (PSEQ:num->(num->num)->num->num->num) (p:num)
                  (f:num->num)
                  ((i:num) + 1)
                  ((n:num) - (i:num)) =
                  (PSEQ:num->(num->num)->num->num->num) (p:num)
                  (f:num->num)
                  ((i:num) + 1)
                  1 +
                  (p:num) EXP 1 *
                  (PSEQ:num->(num->num)->num->num->num) (p:num)
                  (f:num->num)
                  (((i:num) + 1) + 1)
                  ((n:num) - (i:num) - 1)
                  ==> (?(b:num).
                           (b:num) < (p:num) /\
                           (R:num->num->bool) ((f:num->num) (i:num))
                           (b:num) /\
                           (?(s:num).
                                (s:num) <=
                                (PSEQ:num->(num->num)->num->num->num)
                                (p:num)
                                (f:num->num)
                                0
                                (i:num) +
                                (p:num) EXP (i:num) *
                                ((f:num->num) (i:num) +
                                 (p:num) *
                                 ((PSEQ:num->(num->num)->num->num->num)
                                  (p:num)
                                  (f:num->num)
                                  ((i:num) + 1)
                                  1 +
                                  (p:num) EXP 1 *
                                  (PSEQ:num->(num->num)->num->num->num)
                                  (p:num)
                                  (f:num->num)
                                  (((i:num) + 1) + 1)
                                  ((n:num) - (i:num) - 1))) /\
                                (PSEQ:num->(num->num)->num->num->num)
                                (p:num)
                                (f:num->num)
                                ((i:num) + 1)
                                1 +
                                (p:num) EXP 1 *
                                (PSEQ:num->(num->num)->num->num->num)
                                (p:num)
                                (f:num->num)
                                (((i:num) + 1) + 1)
                                ((n:num) - (i:num) - 1) =
                                (b:num) + (p:num) * (s:num))) [77]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),5,4,3,35,34,39,38,37,44,47,63,62,76;
                  (PSEQ:num->(num->num)->num->num->num) (p:num)
                  (f:num->num)
                  ((i:num) + 1)
                  (1 + (n:num) - (i:num) - 1) =
                  (PSEQ:num->(num->num)->num->num->num) (p:num)
                  (f:num->num)
                  ((i:num) + 1)
                  1 +
                  (p:num) EXP 1 *
                  (PSEQ:num->(num->num)->num->num->num) (p:num)
                  (f:num->num)
                  (((i:num) + 1) + 1)
                  ((n:num) - (i:num) - 1)
                  ==> (?(b:num).
                           (b:num) < (p:num) /\
                           (R:num->num->bool) ((f:num->num) (i:num))
                           (b:num) /\
                           (?(s:num).
                                (s:num) <=
                                (PSEQ:num->(num->num)->num->num->num)
                                (p:num)
                                (f:num->num)
                                0
                                (i:num) +
                                (p:num) EXP (i:num) *
                                ((f:num->num) (i:num) +
                                 (p:num) *
                                 (PSEQ:num->(num->num)->num->num->num)
                                 (p:num)
                                 (f:num->num)
                                 ((i:num) + 1)
                                 ((n:num) - (i:num))) /\
                                (PSEQ:num->(num->num)->num->num->num)
                                (p:num)
                                (f:num->num)
                                ((i:num) + 1)
                                ((n:num) - (i:num)) =
                                (b:num) + (p:num) * (s:num))) [78]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "i < n ==> (1 + n - i - 1 = n - i)")]),5,4,3,35,34,39,38,37,44,47,63,62,77;
                  ?(b:num).
                      (b:num) < (p:num) /\
                      (R:num->num->bool) ((f:num->num) (i:num)) (b:num) /\
                      (?(s:num).
                           (s:num) <=
                           (PSEQ:num->(num->num)->num->num->num)
                           (p:num)
                           (f:num->num)
                           0
                           (i:num) +
                           (p:num) EXP (i:num) *
                           ((f:num->num) (i:num) +
                            (p:num) *
                            (PSEQ:num->(num->num)->num->num->num)
                            (p:num)
                            (f:num->num)
                            ((i:num) + 1)
                            ((n:num) - (i:num))) /\
                           (PSEQ:num->(num->num)->num->num->num)
                           (p:num)
                           (f:num->num)
                           ((i:num) + 1)
                           ((n:num) - (i:num)) =
                           (b:num) + (p:num) * (s:num)) [79]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "f:num->num";
     parse_term "p:num";
     parse_term "1";
     parse_term "i + 1";
     parse_term "n - i - 1"] PSEQ_SPLIT)),5,4,3,35,34,39,38,37,44,47,63,62,78;
                  (PSEQ:num->(num->num)->num->num->num) (p:num)
                  (f:num->num)
                  (i:num)
                  1 <
                  (p:num) /\
                  (?(b:num).
                       (b:num) < (p:num) /\
                       (R:num->num->bool)
                       ((PSEQ:num->(num->num)->num->num->num) (p:num)
                        (f:num->num)
                        (i:num)
                       1)
                       (b:num) /\
                       (?(s:num).
                            (s:num) <=
                            (PSEQ:num->(num->num)->num->num->num)
                            (p:num)
                            (f:num->num)
                            0
                            (i:num) +
                            (p:num) EXP (i:num) *
                            ((PSEQ:num->(num->num)->num->num->num)
                             (p:num)
                             (f:num->num)
                             (i:num)
                             1 +
                             (p:num) *
                             (PSEQ:num->(num->num)->num->num->num)
                             (p:num)
                             (f:num->num)
                             ((i:num) + 1)
                             ((n:num) - (i:num))) /\
                            (PSEQ:num->(num->num)->num->num->num)
                            (p:num)
                            (f:num->num)
                            ((i:num) + 1)
                            ((n:num) - (i:num)) =
                            (b:num) + (p:num) * (s:num))) [80]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [PSEQ_1; LT_IMP_LE]),5,4,3,35,34,39,38,37,44,47,63,62,79;
                  (PSEQ:num->(num->num)->num->num->num) (p:num)
                  (f:num->num)
                  (i:num)
                  1 <
                  (p:num) /\
                  (?(b:num).
                       (b:num) < (p:num) /\
                       (R:num->num->bool)
                       ((PSEQ:num->(num->num)->num->num->num) (p:num)
                        (f:num->num)
                        (i:num)
                       1)
                       (b:num) /\
                       (?(s:num).
                            (s:num) <=
                            (PSEQ:num->(num->num)->num->num->num)
                            (p:num)
                            (f:num->num)
                            0
                            (i:num) +
                            (p:num) EXP (i:num) *
                            ((PSEQ:num->(num->num)->num->num->num)
                             (p:num)
                             (f:num->num)
                             (i:num)
                             1 +
                             (p:num) EXP 1 *
                             (PSEQ:num->(num->num)->num->num->num)
                             (p:num)
                             (f:num->num)
                             ((i:num) + 1)
                             ((n:num) - (i:num))) /\
                            (PSEQ:num->(num->num)->num->num->num)
                            (p:num)
                            (f:num->num)
                            (i:num)
                            1 +
                            (p:num) EXP 1 *
                            (PSEQ:num->(num->num)->num->num->num)
                            (p:num)
                            (f:num->num)
                            ((i:num) + 1)
                            ((n:num) - (i:num)) =
                            (PSEQ:num->(num->num)->num->num->num)
                            (p:num)
                            (f:num->num)
                            (i:num)
                            1 +
                            (p:num) * ((b:num) + (p:num) * (s:num)))) [81]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [EQ_ADD_LCANCEL; EQ_MULT_LCANCEL; EXP_1]),5,4,3,35,34,39,38,37,44,47,63,62,80;
                  ?(a:num).
                      (a:num) < (p:num) /\
                      (?(b:num).
                           (b:num) < (p:num) /\
                           (R:num->num->bool) (a:num) (b:num) /\
                           (?(s:num).
                                (s:num) <=
                                (PSEQ:num->(num->num)->num->num->num)
                                (p:num)
                                (f:num->num)
                                0
                                (i:num) +
                                (p:num) EXP (i:num) *
                                ((PSEQ:num->(num->num)->num->num->num)
                                 (p:num)
                                 (f:num->num)
                                 (i:num)
                                 1 +
                                 (p:num) EXP 1 *
                                 (PSEQ:num->(num->num)->num->num->num)
                                 (p:num)
                                 (f:num->num)
                                 ((i:num) + 1)
                                 ((n:num) - (i:num))) /\
                                (PSEQ:num->(num->num)->num->num->num)
                                (p:num)
                                (f:num->num)
                                (i:num)
                                1 +
                                (p:num) EXP 1 *
                                (PSEQ:num->(num->num)->num->num->num)
                                (p:num)
                                (f:num->num)
                                ((i:num) + 1)
                                ((n:num) - (i:num)) =
                                (a:num) +
                                (p:num) * ((b:num) + (p:num) * (s:num)))) [82]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "PSEQ p f i 1")),5,4,3,35,34,39,38,37,44,47,63,62,81;
                  (PSEQ:num->(num->num)->num->num->num) (p:num)
                  (f:num->num)
                  (i:num)
                  ((SUC:num->num) (n:num) - (i:num)) =
                  (PSEQ:num->(num->num)->num->num->num) (p:num)
                  (f:num->num)
                  (i:num)
                  1 +
                  (p:num) EXP 1 *
                  (PSEQ:num->(num->num)->num->num->num) (p:num)
                  (f:num->num)
                  ((i:num) + 1)
                  ((n:num) - (i:num))
                  ==> (?(a:num).
                           (a:num) < (p:num) /\
                           (?(b:num).
                                (b:num) < (p:num) /\
                                (R:num->num->bool) (a:num) (b:num) /\
                                (?(s:num).
                                     (s:num) <=
                                     (PSEQ:num->(num->num)->num->num->num)
                                     (p:num)
                                     (f:num->num)
                                     0
                                     (i:num) +
                                     (p:num) EXP (i:num) *
                                     ((PSEQ:num->(num->num)->num->num->num)
                                      (p:num)
                                      (f:num->num)
                                      (i:num)
                                      1 +
                                      (p:num) EXP 1 *
                                      (PSEQ:num->(num->num)->num->num->num)
                                      (p:num)
                                      (f:num->num)
                                      ((i:num) + 1)
                                      ((n:num) - (i:num))) /\
                                     (PSEQ:num->(num->num)->num->num->num)
                                     (p:num)
                                     (f:num->num)
                                     (i:num)
                                     1 +
                                     (p:num) EXP 1 *
                                     (PSEQ:num->(num->num)->num->num->num)
                                     (p:num)
                                     (f:num->num)
                                     ((i:num) + 1)
                                     ((n:num) - (i:num)) =
                                     (a:num) +
                                     (p:num) *
                                     ((b:num) + (p:num) * (s:num))))) [83]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),5,4,3,35,34,39,38,37,44,47,63,62,82;
                  (PSEQ:num->(num->num)->num->num->num) (p:num)
                  (f:num->num)
                  (i:num)
                  (1 + (n:num) - (i:num)) =
                  (PSEQ:num->(num->num)->num->num->num) (p:num)
                  (f:num->num)
                  (i:num)
                  1 +
                  (p:num) EXP 1 *
                  (PSEQ:num->(num->num)->num->num->num) (p:num)
                  (f:num->num)
                  ((i:num) + 1)
                  ((n:num) - (i:num))
                  ==> (?(a:num).
                           (a:num) < (p:num) /\
                           (?(b:num).
                                (b:num) < (p:num) /\
                                (R:num->num->bool) (a:num) (b:num) /\
                                (?(s:num).
                                     (s:num) <=
                                     (PSEQ:num->(num->num)->num->num->num)
                                     (p:num)
                                     (f:num->num)
                                     0
                                     (i:num) +
                                     (p:num) EXP (i:num) *
                                     (PSEQ:num->(num->num)->num->num->num)
                                     (p:num)
                                     (f:num->num)
                                     (i:num)
                                     ((SUC:num->num) (n:num) - (i:num)) /\
                                     (PSEQ:num->(num->num)->num->num->num)
                                     (p:num)
                                     (f:num->num)
                                     (i:num)
                                     ((SUC:num->num) (n:num) - (i:num)) =
                                     (a:num) +
                                     (p:num) *
                                     ((b:num) + (p:num) * (s:num))))) [84]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "i < n ==> (1 + n - i = SUC n - i)")]),5,4,3,35,34,39,38,37,44,47,63,62,83;
                  ?(a:num).
                      (a:num) < (p:num) /\
                      (?(b:num).
                           (b:num) < (p:num) /\
                           (R:num->num->bool) (a:num) (b:num) /\
                           (?(s:num).
                                (s:num) <=
                                (PSEQ:num->(num->num)->num->num->num)
                                (p:num)
                                (f:num->num)
                                0
                                (i:num) +
                                (p:num) EXP (i:num) *
                                (PSEQ:num->(num->num)->num->num->num)
                                (p:num)
                                (f:num->num)
                                (i:num)
                                ((SUC:num->num) (n:num) - (i:num)) /\
                                (PSEQ:num->(num->num)->num->num->num)
                                (p:num)
                                (f:num->num)
                                (i:num)
                                ((SUC:num->num) (n:num) - (i:num)) =
                                (a:num) +
                                (p:num) * ((b:num) + (p:num) * (s:num)))) [85]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "f:num->num";
     parse_term "p:num";
     parse_term "1";
     parse_term "i:num";
     parse_term "n - i"] PSEQ_SPLIT)),5,4,3,35,34,39,38,37,44,47,63,62,84;
                  (PSEQ:num->(num->num)->num->num->num) (p:num)
                  (f:num->num)
                  0
                  (i:num) <
                  (p:num) EXP (i:num) /\
                  (?(a:num).
                       (a:num) < (p:num) /\
                       (?(b:num).
                            (b:num) < (p:num) /\
                            (R:num->num->bool) (a:num) (b:num) /\
                            (?(s:num).
                                 (s:num) <=
                                 (PSEQ:num->(num->num)->num->num->num)
                                 (p:num)
                                 (f:num->num)
                                 0
                                 (i:num) +
                                 (p:num) EXP (i:num) *
                                 (PSEQ:num->(num->num)->num->num->num)
                                 (p:num)
                                 (f:num->num)
                                 (i:num)
                                 ((SUC:num->num) (n:num) - (i:num)) /\
                                 (PSEQ:num->(num->num)->num->num->num)
                                 (p:num)
                                 (f:num->num)
                                 (i:num)
                                 ((SUC:num->num) (n:num) - (i:num)) =
                                 (a:num) +
                                 (p:num) *
                                 ((b:num) + (p:num) * (s:num))))) [86]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,35,34,39,38,37,44,47,63,62,64,85;
                  (PSEQ:num->(num->num)->num->num->num) (p:num)
                  (f:num->num)
                  0
                  (i:num) <
                  (p:num) EXP (i:num) /\
                  (?(a:num).
                       (a:num) < (p:num) /\
                       (?(b:num).
                            (b:num) < (p:num) /\
                            (R:num->num->bool) (a:num) (b:num) /\
                            (?(s:num).
                                 (s:num) <=
                                 (PSEQ:num->(num->num)->num->num->num)
                                 (p:num)
                                 (f:num->num)
                                 0
                                 (i:num) +
                                 (p:num) EXP (i:num) *
                                 (PSEQ:num->(num->num)->num->num->num)
                                 (p:num)
                                 (f:num->num)
                                 (0 + (i:num))
                                 ((SUC:num->num) (n:num) - (i:num)) /\
                                 (p:num) EXP (i:num) *
                                 (PSEQ:num->(num->num)->num->num->num)
                                 (p:num)
                                 (f:num->num)
                                 (0 + (i:num))
                                 ((SUC:num->num) (n:num) - (i:num)) =
                                 (p:num) EXP (i:num) *
                                 ((a:num) +
                                  (p:num) *
                                  ((b:num) + (p:num) * (s:num)))))) [87]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [EQ_MULT_LCANCEL; EXP_EQ_0; ADD_CLAUSES]),5,4,3,35,34,39,38,37,44,47,63,62,86;
                  (PSEQ:num->(num->num)->num->num->num) (p:num)
                  (f:num->num)
                  0
                  (i:num) <
                  (p:num) EXP (i:num) /\
                  (?(a:num).
                       (a:num) < (p:num) /\
                       (?(b:num).
                            (b:num) < (p:num) /\
                            (R:num->num->bool) (a:num) (b:num) /\
                            (?(s:num).
                                 (s:num) <=
                                 (PSEQ:num->(num->num)->num->num->num)
                                 (p:num)
                                 (f:num->num)
                                 0
                                 (i:num) +
                                 (p:num) EXP (i:num) *
                                 (PSEQ:num->(num->num)->num->num->num)
                                 (p:num)
                                 (f:num->num)
                                 (0 + (i:num))
                                 ((SUC:num->num) (n:num) - (i:num)) /\
                                 (PSEQ:num->(num->num)->num->num->num)
                                 (p:num)
                                 (f:num->num)
                                 0
                                 (i:num) +
                                 (p:num) EXP (i:num) *
                                 (PSEQ:num->(num->num)->num->num->num)
                                 (p:num)
                                 (f:num->num)
                                 (0 + (i:num))
                                 ((SUC:num->num) (n:num) - (i:num)) =
                                 (PSEQ:num->(num->num)->num->num->num)
                                 (p:num)
                                 (f:num->num)
                                 0
                                 (i:num) +
                                 (p:num) EXP (i:num) *
                                 ((a:num) +
                                  (p:num) *
                                  ((b:num) + (p:num) * (s:num)))))) [88]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EQ_ADD_LCANCEL]),5,4,3,35,34,39,38,37,44,47,63,62,87;
                  ?(r:num).
                      (r:num) < (p:num) EXP (i:num) /\
                      (?(a:num).
                           (a:num) < (p:num) /\
                           (?(b:num).
                                (b:num) < (p:num) /\
                                (R:num->num->bool) (a:num) (b:num) /\
                                (?(s:num).
                                     (s:num) <=
                                     (PSEQ:num->(num->num)->num->num->num)
                                     (p:num)
                                     (f:num->num)
                                     0
                                     (i:num) +
                                     (p:num) EXP (i:num) *
                                     (PSEQ:num->(num->num)->num->num->num)
                                     (p:num)
                                     (f:num->num)
                                     (0 + (i:num))
                                     ((SUC:num->num) (n:num) - (i:num)) /\
                                     (PSEQ:num->(num->num)->num->num->num)
                                     (p:num)
                                     (f:num->num)
                                     0
                                     (i:num) +
                                     (p:num) EXP (i:num) *
                                     (PSEQ:num->(num->num)->num->num->num)
                                     (p:num)
                                     (f:num->num)
                                     (0 + (i:num))
                                     ((SUC:num->num) (n:num) - (i:num)) =
                                     (r:num) +
                                     (p:num) EXP (i:num) *
                                     ((a:num) +
                                      (p:num) *
                                      ((b:num) + (p:num) * (s:num)))))) [89]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "PSEQ p f 0 i")),5,4,3,35,34,39,38,37,44,47,63,62,88;
                  (PSEQ:num->(num->num)->num->num->num) (p:num)
                  (f:num->num)
                  0
                  ((SUC:num->num) (n:num)) =
                  (PSEQ:num->(num->num)->num->num->num) (p:num)
                  (f:num->num)
                  0
                  (i:num) +
                  (p:num) EXP (i:num) *
                  (PSEQ:num->(num->num)->num->num->num) (p:num)
                  (f:num->num)
                  (0 + (i:num))
                  ((SUC:num->num) (n:num) - (i:num))
                  ==> (?(r:num).
                           (r:num) < (p:num) EXP (i:num) /\
                           (?(a:num).
                                (a:num) < (p:num) /\
                                (?(b:num).
                                     (b:num) < (p:num) /\
                                     (R:num->num->bool) (a:num) (b:num) /\
                                     (?(s:num).
                                          (s:num) <=
                                          (PSEQ:num->(num->num)->num->num->num)
                                          (p:num)
                                          (f:num->num)
                                          0
                                          (i:num) +
                                          (p:num) EXP (i:num) *
                                          (PSEQ:num->(num->num)->num->num->num)
                                          (p:num)
                                          (f:num->num)
                                          (0 + (i:num))
                                          ((SUC:num->num) (n:num) -
                                           (i:num)) /\
                                          (PSEQ:num->(num->num)->num->num->num)
                                          (p:num)
                                          (f:num->num)
                                          0
                                          (i:num) +
                                          (p:num) EXP (i:num) *
                                          (PSEQ:num->(num->num)->num->num->num)
                                          (p:num)
                                          (f:num->num)
                                          (0 + (i:num))
                                          ((SUC:num->num) (n:num) -
                                           (i:num)) =
                                          (r:num) +
                                          (p:num) EXP (i:num) *
                                          ((a:num) +
                                           (p:num) *
                                           ((b:num) +
                                            (p:num) * (s:num))))))) [90]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),5,4,3,35,34,39,38,37,44,47,63,62,89;
                  (PSEQ:num->(num->num)->num->num->num) (p:num)
                  (f:num->num)
                  0
                  ((i:num) + (SUC:num->num) (n:num) - (i:num)) =
                  (PSEQ:num->(num->num)->num->num->num) (p:num)
                  (f:num->num)
                  0
                  (i:num) +
                  (p:num) EXP (i:num) *
                  (PSEQ:num->(num->num)->num->num->num) (p:num)
                  (f:num->num)
                  (0 + (i:num))
                  ((SUC:num->num) (n:num) - (i:num))
                  ==> (?(r:num).
                           (r:num) < (p:num) EXP (i:num) /\
                           (?(a:num).
                                (a:num) < (p:num) /\
                                (?(b:num).
                                     (b:num) < (p:num) /\
                                     (R:num->num->bool) (a:num) (b:num) /\
                                     (?(s:num).
                                          (s:num) <=
                                          (PSEQ:num->(num->num)->num->num->num)
                                          (p:num)
                                          (f:num->num)
                                          0
                                          ((SUC:num->num) (n:num)) /\
                                          (PSEQ:num->(num->num)->num->num->num)
                                          (p:num)
                                          (f:num->num)
                                          0
                                          ((SUC:num->num) (n:num)) =
                                          (r:num) +
                                          (p:num) EXP (i:num) *
                                          ((a:num) +
                                           (p:num) *
                                           ((b:num) +
                                            (p:num) * (s:num))))))) [91]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "i < n ==> (i + SUC n - i = SUC n)")]),5,4,3,35,34,39,38,37,44,47,63,62,90;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "f:num->num";
     parse_term "p:num";
     parse_term "i:num";
     parse_term "0";
     parse_term "SUC n - i"] PSEQ_SPLIT)),5,4,3,35,34,39,38,37,44,47,63,62,91;
                2 <= (p:num) /\ (i:num) < (n:num)
                ==> (?(r:num).
                         (r:num) < (p:num) EXP (i:num) /\
                         (?(a:num).
                              (a:num) < (p:num) /\
                              (?(b:num).
                                   (b:num) < (p:num) /\
                                   (R:num->num->bool) (a:num) (b:num) /\
                                   (?(s:num).
                                        (s:num) <=
                                        (PSEQ:num->(num->num)->num->num->num)
                                        (p:num)
                                        (f:num->num)
                                        0
                                        ((SUC:num->num) (n:num)) /\
                                        (PSEQ:num->(num->num)->num->num->num)
                                        (p:num)
                                        (f:num->num)
                                        0
                                        ((SUC:num->num) (n:num)) =
                                        (r:num) +
                                        (p:num) EXP (i:num) *
                                        ((a:num) +
                                         (p:num) *
                                         ((b:num) + (p:num) * (s:num))))))) [92]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),5,4,3,35,34,39,38,37,44,47,61;
                (p:num) EXP (i:num) < (p:num) EXP (n:num)
                ==> (?(r:num).
                         (r:num) < (p:num) EXP (i:num) /\
                         (?(a:num).
                              (a:num) < (p:num) /\
                              (?(b:num).
                                   (b:num) < (p:num) /\
                                   (R:num->num->bool) (a:num) (b:num) /\
                                   (?(s:num).
                                        (s:num) <=
                                        (PSEQ:num->(num->num)->num->num->num)
                                        (p:num)
                                        (f:num->num)
                                        0
                                        ((SUC:num->num) (n:num)) /\
                                        (PSEQ:num->(num->num)->num->num->num)
                                        (p:num)
                                        (f:num->num)
                                        0
                                        ((SUC:num->num) (n:num)) =
                                        (r:num) +
                                        (p:num) EXP (i:num) *
                                        ((a:num) +
                                         (p:num) *
                                         ((b:num) + (p:num) * (s:num))))))) [93]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LT_EXP]),5,4,3,35,34,39,38,37,44,47,92;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),5,4,3,35,34,39,38,37,44,47,93;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "i:num")),5,4,3,35,34,39,38,37,44,47,60;
            !(q:num).
                (primepow:num->num->bool) (p:num) (q:num)
                ==> (q:num) < (p:num) EXP (n:num)
                ==> (?(r:num).
                         (r:num) < (q:num) /\
                         (?(a:num).
                              (a:num) < (p:num) /\
                              (?(b:num).
                                   (b:num) < (p:num) /\
                                   (R:num->num->bool) (a:num) (b:num) /\
                                   (?(s:num).
                                        (s:num) <=
                                        (PSEQ:num->(num->num)->num->num->num)
                                        (p:num)
                                        (f:num->num)
                                        0
                                        ((SUC:num->num) (n:num)) /\
                                        (PSEQ:num->(num->num)->num->num->num)
                                        (p:num)
                                        (f:num->num)
                                        0
                                        ((SUC:num->num) (n:num)) =
                                        (r:num) +
                                        (q:num) *
                                        ((a:num) +
                                         (p:num) *
                                         ((b:num) + (p:num) * (s:num))))))) [94]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [primepow; LEFT_IMP_EXISTS_THM]),5,4,3,35,34,39,38,37,44,47,59;
            !(q:num).
                (q:num) < (p:num) EXP (n:num)
                ==> (primepow:num->num->bool) (p:num) (q:num)
                ==> (?(r:num).
                         (r:num) < (q:num) /\
                         (?(a:num).
                              (a:num) < (p:num) /\
                              (?(b:num).
                                   (b:num) < (p:num) /\
                                   (R:num->num->bool) (a:num) (b:num) /\
                                   (?(s:num).
                                        (s:num) <=
                                        (PSEQ:num->(num->num)->num->num->num)
                                        (p:num)
                                        (f:num->num)
                                        0
                                        ((SUC:num->num) (n:num)) /\
                                        (PSEQ:num->(num->num)->num->num->num)
                                        (p:num)
                                        (f:num->num)
                                        0
                                        ((SUC:num->num) (n:num)) =
                                        (r:num) +
                                        (q:num) *
                                        ((a:num) +
                                         (p:num) *
                                         ((b:num) + (p:num) * (s:num))))))) [95]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "a ==> b ==> c <=> b ==> a ==> c")]),5,4,3,35,34,39,38,37,44,47,94;
            (?(qx:num).
                 (PSEQ:num->(num->num)->num->num->num) (p:num)
                 (f:num->num)
                 0
                 ((SUC:num->num) (n:num)) =
                 (x:num) + (p:num) * (qx:num)) /\
            (?(ry:num).
                 (ry:num) < (p:num) EXP (n:num) /\
                 (PSEQ:num->(num->num)->num->num->num) (p:num)
                 (f:num->num)
                 0
                 ((SUC:num->num) (n:num)) =
                 (ry:num) + (p:num) EXP (n:num) * (y:num)) /\
            (!(q:num).
                 (q:num) < (p:num) EXP (n:num)
                 ==> (primepow:num->num->bool) (p:num) (q:num)
                 ==> (?(r:num).
                          (r:num) < (q:num) /\
                          (?(a:num).
                               (a:num) < (p:num) /\
                               (?(b:num).
                                    (b:num) < (p:num) /\
                                    (R:num->num->bool) (a:num) (b:num) /\
                                    (?(s:num).
                                         (s:num) <=
                                         (PSEQ:num->(num->num)->num->num->num)
                                         (p:num)
                                         (f:num->num)
                                         0
                                         ((SUC:num->num) (n:num)) /\
                                         (PSEQ:num->(num->num)->num->num->num)
                                         (p:num)
                                         (f:num->num)
                                         0
                                         ((SUC:num->num) (n:num)) =
                                         (r:num) +
                                         (q:num) *
                                         ((a:num) +
                                          (p:num) *
                                          ((b:num) + (p:num) * (s:num)))))))) [96]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),5,4,3,35,34,39,38,37,44,47,53,58,95;
            (y:num) < (p:num) /\
            (?(qx:num).
                 (PSEQ:num->(num->num)->num->num->num) (p:num)
                 (f:num->num)
                 0
                 ((SUC:num->num) (n:num)) =
                 (x:num) + (p:num) * (qx:num)) /\
            (?(ry:num).
                 (ry:num) < (p:num) EXP (n:num) /\
                 (PSEQ:num->(num->num)->num->num->num) (p:num)
                 (f:num->num)
                 0
                 ((SUC:num->num) (n:num)) =
                 (ry:num) + (p:num) EXP (n:num) * (y:num)) /\
            (!(q:num).
                 (q:num) < (p:num) EXP (n:num)
                 ==> (primepow:num->num->bool) (p:num) (q:num)
                 ==> (?(r:num).
                          (r:num) < (q:num) /\
                          (?(a:num).
                               (a:num) < (p:num) /\
                               (?(b:num).
                                    (b:num) < (p:num) /\
                                    (R:num->num->bool) (a:num) (b:num) /\
                                    (?(s:num).
                                         (s:num) <=
                                         (PSEQ:num->(num->num)->num->num->num)
                                         (p:num)
                                         (f:num->num)
                                         0
                                         ((SUC:num->num) (n:num)) /\
                                         (PSEQ:num->(num->num)->num->num->num)
                                         (p:num)
                                         (f:num->num)
                                         0
                                         ((SUC:num->num) (n:num)) =
                                         (r:num) +
                                         (q:num) *
                                         ((a:num) +
                                          (p:num) *
                                          ((b:num) + (p:num) * (s:num)))))))) [97]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,35,34,39,38,37,44,47,51,96;
            (x:num) < (p:num) /\
            (y:num) < (p:num) /\
            (?(qx:num).
                 (PSEQ:num->(num->num)->num->num->num) (p:num)
                 (f:num->num)
                 0
                 ((SUC:num->num) (n:num)) =
                 (x:num) + (p:num) * (qx:num)) /\
            (?(ry:num).
                 (ry:num) < (p:num) EXP (n:num) /\
                 (PSEQ:num->(num->num)->num->num->num) (p:num)
                 (f:num->num)
                 0
                 ((SUC:num->num) (n:num)) =
                 (ry:num) + (p:num) EXP (n:num) * (y:num)) /\
            (!(q:num).
                 (q:num) < (p:num) EXP (n:num)
                 ==> (primepow:num->num->bool) (p:num) (q:num)
                 ==> (?(r:num).
                          (r:num) < (q:num) /\
                          (?(a:num).
                               (a:num) < (p:num) /\
                               (?(b:num).
                                    (b:num) < (p:num) /\
                                    (R:num->num->bool) (a:num) (b:num) /\
                                    (?(s:num).
                                         (s:num) <=
                                         (PSEQ:num->(num->num)->num->num->num)
                                         (p:num)
                                         (f:num->num)
                                         0
                                         ((SUC:num->num) (n:num)) /\
                                         (PSEQ:num->(num->num)->num->num->num)
                                         (p:num)
                                         (f:num->num)
                                         0
                                         ((SUC:num->num) (n:num)) =
                                         (r:num) +
                                         (q:num) *
                                         ((a:num) +
                                          (p:num) *
                                          ((b:num) + (p:num) * (s:num)))))))) [98]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,35,34,39,38,37,44,47,50,97;
            (PSEQ:num->(num->num)->num->num->num) (p:num) (f:num->num)
            0
            ((SUC:num->num) (n:num)) <
            (p:num) EXP (SUC:num->num) (n:num) /\
            (x:num) < (p:num) /\
            (y:num) < (p:num) /\
            (?(qx:num).
                 (PSEQ:num->(num->num)->num->num->num) (p:num)
                 (f:num->num)
                 0
                 ((SUC:num->num) (n:num)) =
                 (x:num) + (p:num) * (qx:num)) /\
            (?(ry:num).
                 (ry:num) < (p:num) EXP (n:num) /\
                 (PSEQ:num->(num->num)->num->num->num) (p:num)
                 (f:num->num)
                 0
                 ((SUC:num->num) (n:num)) =
                 (ry:num) + (p:num) EXP (n:num) * (y:num)) /\
            (!(q:num).
                 (q:num) < (p:num) EXP (n:num)
                 ==> (primepow:num->num->bool) (p:num) (q:num)
                 ==> (?(r:num).
                          (r:num) < (q:num) /\
                          (?(a:num).
                               (a:num) < (p:num) /\
                               (?(b:num).
                                    (b:num) < (p:num) /\
                                    (R:num->num->bool) (a:num) (b:num) /\
                                    (?(s:num).
                                         (s:num) <=
                                         (PSEQ:num->(num->num)->num->num->num)
                                         (p:num)
                                         (f:num->num)
                                         0
                                         ((SUC:num->num) (n:num)) /\
                                         (PSEQ:num->(num->num)->num->num->num)
                                         (p:num)
                                         (f:num->num)
                                         0
                                         ((SUC:num->num) (n:num)) =
                                         (r:num) +
                                         (q:num) *
                                         ((a:num) +
                                          (p:num) *
                                          ((b:num) + (p:num) * (s:num)))))))) [99]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,35,34,39,38,37,44,47,49,98;
            ?(m:num).
                (m:num) < (p:num) EXP (SUC:num->num) (n:num) /\
                (x:num) < (p:num) /\
                (y:num) < (p:num) /\
                (?(qx:num). (m:num) = (x:num) + (p:num) * (qx:num)) /\
                (?(ry:num).
                     (ry:num) < (p:num) EXP (n:num) /\
                     (m:num) = (ry:num) + (p:num) EXP (n:num) * (y:num)) /\
                (!(q:num).
                     (q:num) < (p:num) EXP (n:num)
                     ==> (primepow:num->num->bool) (p:num) (q:num)
                     ==> (?(r:num).
                              (r:num) < (q:num) /\
                              (?(a:num).
                                   (a:num) < (p:num) /\
                                   (?(b:num).
                                        (b:num) < (p:num) /\
                                        (R:num->num->bool) (a:num)
                                        (b:num) /\
                                        (?(s:num).
                                             (s:num) <= (m:num) /\
                                             (m:num) =
                                             (r:num) +
                                             (q:num) *
                                             ((a:num) +
                                              (p:num) *
                                              ((b:num) +
                                               (p:num) * (s:num)))))))) [100]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "PSEQ p f 0 (SUC n)")),5,4,3,35,34,39,38,37,44,47,99;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),5,4,3,35,34,39,38,37,44,47,100;
          ?(m:num).
              (m:num) < (p:num) EXP (SUC:num->num) (n:num) /\
              (x:num) < (p:num) /\
              (y:num) < (p:num) /\
              (?(qx:num). (m:num) = (x:num) + (p:num) * (qx:num)) /\
              (?(ry:num).
                   (ry:num) < (p:num) EXP (n:num) /\
                   (m:num) = (ry:num) + (p:num) EXP (n:num) * (y:num)) /\
              (!(q:num).
                   (q:num) < (p:num) EXP (n:num)
                   ==> (primepow:num->num->bool) (p:num) (q:num)
                   ==> (?(r:num).
                            (r:num) < (q:num) /\
                            (?(a:num).
                                 (a:num) < (p:num) /\
                                 (?(b:num).
                                      (b:num) < (p:num) /\
                                      (R:num->num->bool) (a:num)
                                      (b:num) /\
                                      (?(s:num).
                                           (s:num) <= (m:num) /\
                                           (m:num) =
                                           (r:num) +
                                           (q:num) *
                                           ((a:num) +
                                            (p:num) *
                                            ((b:num) +
                                             (p:num) * (s:num)))))))) [101]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!i. i <= n ==> f i < p") ASSUME_TAC),5,4,3,35,34,39,38,37,44,45,46;
          (prime:num->bool) (p:num) /\
          (?(m:num).
               (m:num) < (p:num) EXP (SUC:num->num) (n:num) /\
               (x:num) < (p:num) /\
               (y:num) < (p:num) /\
               (?(qx:num). (m:num) = (x:num) + (p:num) * (qx:num)) /\
               (?(ry:num).
                    (ry:num) < (p:num) EXP (n:num) /\
                    (m:num) = (ry:num) + (p:num) EXP (n:num) * (y:num)) /\
               (!(q:num).
                    (q:num) < (p:num) EXP (n:num)
                    ==> (primepow:num->num->bool) (p:num) (q:num)
                    ==> (?(r:num).
                             (r:num) < (q:num) /\
                             (?(a:num).
                                  (a:num) < (p:num) /\
                                  (?(b:num).
                                       (b:num) < (p:num) /\
                                       (R:num->num->bool) (a:num)
                                       (b:num) /\
                                       (?(s:num).
                                            (s:num) <= (m:num) /\
                                            (m:num) =
                                            (r:num) +
                                            (q:num) *
                                            ((a:num) +
                                             (p:num) *
                                             ((b:num) +
                                              (p:num) * (s:num))))))))) [102]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,35,34,39,38,37,44,39,101;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),5,4,3,35,34,39,38,37,44,102;
        (prime:num->bool) (p:num) /\
        (?(m:num).
             (m:num) < (p:num) EXP (SUC:num->num) (n:num) /\
             (x:num) < (p:num) /\
             (y:num) < (p:num) /\
             (?(qx:num). (m:num) = (x:num) + (p:num) * (qx:num)) /\
             (?(ry:num).
                  (ry:num) < (p:num) EXP (n:num) /\
                  (m:num) = (ry:num) + (p:num) EXP (n:num) * (y:num)) /\
             (!(q:num).
                  (q:num) < (p:num) EXP (n:num)
                  ==> (primepow:num->num->bool) (p:num) (q:num)
                  ==> (?(r:num).
                           (r:num) < (q:num) /\
                           (?(a:num).
                                (a:num) < (p:num) /\
                                (?(b:num).
                                     (b:num) < (p:num) /\
                                     (R:num->num->bool) (a:num) (b:num) /\
                                     (?(s:num).
                                          (s:num) <= (m:num) /\
                                          (m:num) =
                                          (r:num) +
                                          (q:num) *
                                          ((a:num) +
                                           (p:num) *
                                           ((b:num) +
                                            (p:num) * (s:num))))))))) [103]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(p = 0)") ASSUME_TAC),5,4,3,35,34,39,38,37,42,43;
        (?(i:num).
             (i:num) <= (n:num) /\
             (p:num) <=
             (SUC:num->num) ((FACT:num->num) ((f:num->num) (i:num)))) /\
        (prime:num->bool) (p:num) /\
        (?(m:num).
             (m:num) < (p:num) EXP (SUC:num->num) (n:num) /\
             (x:num) < (p:num) /\
             (y:num) < (p:num) /\
             (?(qx:num). (m:num) = (x:num) + (p:num) * (qx:num)) /\
             (?(ry:num).
                  (ry:num) < (p:num) EXP (n:num) /\
                  (m:num) = (ry:num) + (p:num) EXP (n:num) * (y:num)) /\
             (!(q:num).
                  (q:num) < (p:num) EXP (n:num)
                  ==> (primepow:num->num->bool) (p:num) (q:num)
                  ==> (?(r:num).
                           (r:num) < (q:num) /\
                           (?(a:num).
                                (a:num) < (p:num) /\
                                (?(b:num).
                                     (b:num) < (p:num) /\
                                     (R:num->num->bool) (a:num) (b:num) /\
                                     (?(s:num).
                                          (s:num) <= (m:num) /\
                                          (m:num) =
                                          (r:num) +
                                          (q:num) *
                                          ((a:num) +
                                           (p:num) *
                                           ((b:num) +
                                            (p:num) * (s:num))))))))) [104]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,35,34,39,38,37,41,103;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p:num")),5,4,3,35,34,39,38,37,104;
      (?(p:num).
           (prime:num->bool) (p:num) /\
           (f:num->num) (ibig:num) < (p:num) /\
           (p:num) <=
           (SUC:num->num) ((FACT:num->num) ((f:num->num) (ibig:num))))
      ==> (?(p:num).
               (?(i:num).
                    (i:num) <= (n:num) /\
                    (p:num) <=
                    (SUC:num->num)
                    ((FACT:num->num) ((f:num->num) (i:num)))) /\
               (prime:num->bool) (p:num) /\
               (?(m:num).
                    (m:num) < (p:num) EXP (SUC:num->num) (n:num) /\
                    (x:num) < (p:num) /\
                    (y:num) < (p:num) /\
                    (?(qx:num). (m:num) = (x:num) + (p:num) * (qx:num)) /\
                    (?(ry:num).
                         (ry:num) < (p:num) EXP (n:num) /\
                         (m:num) =
                         (ry:num) + (p:num) EXP (n:num) * (y:num)) /\
                    (!(q:num).
                         (q:num) < (p:num) EXP (n:num)
                         ==> (primepow:num->num->bool) (p:num) (q:num)
                         ==> (?(r:num).
                                  (r:num) < (q:num) /\
                                  (?(a:num).
                                       (a:num) < (p:num) /\
                                       (?(b:num).
                                            (b:num) < (p:num) /\
                                            (R:num->num->bool) (a:num)
                                            (b:num) /\
                                            (?(s:num).
                                              (s:num) <= (m:num) /\
                                              (m:num) =
                                              (r:num) +
                                              (q:num) *
                                              ((a:num) +
                                              (p:num) *
                                              ((b:num) +
                                              (p:num) * (s:num)))))))))) [105]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "p:num") STRIP_ASSUME_TAC)),5,4,3,35,34,36;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "(f:num->num) ibig") EUCLID_BOUND)),5,4,3,35,34,105;
    (?(j:num).
         (j:num) <= (n:num) /\
         (!(i:num).
              (i:num) <= (n:num)
              ==> (f:num->num) (i:num) <= (f:num->num) (j:num)))
    ==> (?(p:num).
             (?(i:num).
                  (i:num) <= (n:num) /\
                  (p:num) <=
                  (SUC:num->num)
                  ((FACT:num->num) ((f:num->num) (i:num)))) /\
             (prime:num->bool) (p:num) /\
             (?(m:num).
                  (m:num) < (p:num) EXP (SUC:num->num) (n:num) /\
                  (x:num) < (p:num) /\
                  (y:num) < (p:num) /\
                  (?(qx:num). (m:num) = (x:num) + (p:num) * (qx:num)) /\
                  (?(ry:num).
                       (ry:num) < (p:num) EXP (n:num) /\
                       (m:num) =
                       (ry:num) + (p:num) EXP (n:num) * (y:num)) /\
                  (!(q:num).
                       (q:num) < (p:num) EXP (n:num)
                       ==> (primepow:num->num->bool) (p:num) (q:num)
                       ==> (?(r:num).
                                (r:num) < (q:num) /\
                                (?(a:num).
                                     (a:num) < (p:num) /\
                                     (?(b:num).
                                          (b:num) < (p:num) /\
                                          (R:num->num->bool) (a:num)
                                          (b:num) /\
                                          (?(s:num).
                                            (s:num) <= (m:num) /\
                                            (m:num) =
                                            (r:num) +
                                            (q:num) *
                                            ((a:num) +
                                            (p:num) *
                                            ((b:num) +
                                            (p:num) * (s:num)))))))))) [106]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "ibig:num") STRIP_ASSUME_TAC)),5,4,3,33;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?j. j <= n /\\ !i. i <= n ==> f i <= f j") MP_TAC),5,4,3,32,106;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let RELPOW_LEMMA_2 = Miz3_inline.prove
 (`prime p /\ x < p /\ y < p /\
   (?qx. m = x + p * qx) /\
   (?ry. ry < p EXP n /\ (m = ry + p EXP n * y)) /\
   (!q. q < p EXP n
        ==> primepow p q
            ==> ?r a b s. (m = r + q * (a + p * (b + p * s))) /\
                          r < q /\ a < p /\ b < p /\ R a b)
   ==> RELPOW n R x y`,
  ("@binding:Arithmetic/definability.ml:203:4:RELPOW_LEMMA_2:0", {miz|parameter m p n x y be num;
parameter R be num->num->bool;
(prime:num->bool) (p:num) /\
(x:num) < (p:num) /\
(y:num) < (p:num) /\
(?(qx:num). (m:num) = (x:num) + (p:num) * (qx:num)) /\
(?(ry:num).
     (ry:num) < (p:num) EXP (n:num) /\
     (m:num) = (ry:num) + (p:num) EXP (n:num) * (y:num)) /\
(!(q:num).
     (q:num) < (p:num) EXP (n:num)
     ==> (primepow:num->num->bool) (p:num) (q:num)
     ==> (?(r:num) (a:num) (b:num) (s:num).
              (m:num) =
              (r:num) +
              (q:num) *
              ((a:num) + (p:num) * ((b:num) + (p:num) * (s:num))) /\
              (r:num) < (q:num) /\
              (a:num) < (p:num) /\
              (b:num) < (p:num) /\
              (R:num->num->bool) (a:num) (b:num)))
==> (RELPOW:num->(num->num->bool)->num->num->bool) (n:num)
    (R:num->num->bool)
    (x:num)
    (y:num) [1]
proof
  !(ry:num) (qx:num).
      (!(q:num).
           (q:num) < (p:num) EXP (n:num)
           ==> (primepow:num->num->bool) (p:num) (q:num)
           ==> (?(r:num) (a:num) (b:num) (s:num).
                    (m:num) =
                    (r:num) +
                    (q:num) *
                    ((a:num) + (p:num) * ((b:num) + (p:num) * (s:num))) /\
                    (r:num) < (q:num) /\
                    (a:num) < (p:num) /\
                    (b:num) < (p:num) /\
                    (R:num->num->bool) (a:num) (b:num)))
      ==> (m:num) = (ry:num) + (p:num) EXP (n:num) * (y:num)
      ==> (ry:num) < (p:num) EXP (n:num)
      ==> (m:num) = (x:num) + (p:num) * (qx:num)
      ==> (y:num) < (p:num)
      ==> (x:num) < (p:num)
      ==> (prime:num->bool) (p:num)
      ==> (RELPOW:num->(num->num->bool)->num->num->bool) (n:num)
          (R:num->num->bool)
          (x:num)
          (y:num) [2]
  proof
    let ry qx be num;
    assume !(q:num).
               (q:num) < (p:num) EXP (n:num)
               ==> (primepow:num->num->bool) (p:num) (q:num)
               ==> (?(r:num) (a:num) (b:num) (s:num).
                        (m:num) =
                        (r:num) +
                        (q:num) *
                        ((a:num) +
                         (p:num) * ((b:num) + (p:num) * (s:num))) /\
                        (r:num) < (q:num) /\
                        (a:num) < (p:num) /\
                        (b:num) < (p:num) /\
                        (R:num->num->bool) (a:num) (b:num)) [3];
    assume (m:num) = (ry:num) + (p:num) EXP (n:num) * (y:num) [4];
    assume (ry:num) < (p:num) EXP (n:num) [5];
    assume (m:num) = (x:num) + (p:num) * (qx:num) [6];
    assume (y:num) < (p:num) [7];
    assume (x:num) < (p:num) [8];
    assume (prime:num->bool) (p:num) [9];
    ~((p:num) = 0) [10]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_0]),9,8,7,6,5,4,3;
    ~((p:num) = 0)
    ==> (\(i:num). ((m:num) DIV (p:num) EXP (i:num)) MOD (p:num)) 0 =
        (x:num) /\
        (\(i:num). ((m:num) DIV (p:num) EXP (i:num)) MOD (p:num))
        (n:num) =
        (y:num) /\
        (!(i:num).
             (i:num) < (n:num)
             ==> (R:num->num->bool)
                 ((\(i:num).
                       ((m:num) DIV (p:num) EXP (i:num)) MOD (p:num))
                 (i:num))
                 ((\(i:num).
                       ((m:num) DIV (p:num) EXP (i:num)) MOD (p:num))
                 ((SUC:num->num) (i:num)))) [11]
    proof
      assume ~((p:num) = 0) [12];
      (m:num) = (qx:num) * (p:num) + (x:num) /\ (x:num) < (p:num) [13]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ADD_AC; MULT_AC]),9,8,7,6,5,4,3,12;
      ?(q:num).
          (m:num) = (q:num) * (p:num) + (x:num) /\ (x:num) < (p:num) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "qx:num")),9,8,7,6,5,4,3,12,13;
      (m:num) MOD (p:num) = (x:num) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MOD_UNIQ),9,8,7,6,5,4,3,12,14;
      (ry:num) + (p:num) EXP (n:num) * (y:num) =
      (y:num) * (p:num) EXP (n:num) + (ry:num) /\
      (ry:num) < (p:num) EXP (n:num) [16]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ADD_AC; MULT_AC]),9,8,7,6,5,4,3,12;
      (m:num) = (y:num) * (p:num) EXP (n:num) + (ry:num) /\
      (ry:num) < (p:num) EXP (n:num) [17]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ASSUME (parse_term "m = ry + p EXP n * y")]),9,8,7,6,5,4,3,12,16;
      ?(r:num).
          (m:num) = (y:num) * (p:num) EXP (n:num) + (r:num) /\
          (r:num) < (p:num) EXP (n:num) [18]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "ry:num")),9,8,7,6,5,4,3,12,17;
      (m:num) DIV (p:num) EXP (n:num) = (y:num) [19]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIV_UNIQ),9,8,7,6,5,4,3,12,18;
      (m:num) DIV (p:num) EXP (n:num) = 0 * (p:num) + (y:num) /\
      (y:num) < (p:num) [20]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ASSUME (parse_term "y < p"); MULT_CLAUSES; ADD_CLAUSES]),9,8,7,6,5,4,3,12,19;
      ?(q:num).
          (m:num) DIV (p:num) EXP (n:num) = (q:num) * (p:num) + (y:num) /\
          (y:num) < (p:num) [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "0")),9,8,7,6,5,4,3,12,20;
      ((m:num) DIV (p:num) EXP (n:num)) MOD (p:num) = (y:num) [22]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MOD_UNIQ),9,8,7,6,5,4,3,12,21;
      !(i:num).
          (i:num) < (n:num)
          ==> (R:num->num->bool)
              (((m:num) DIV (p:num) EXP (i:num)) MOD (p:num))
              (((m:num) DIV ((p:num) * (p:num) EXP (i:num))) MOD
               (p:num)) [23]
      proof
        let i be num;
        (i:num) < (n:num)
        ==> (R:num->num->bool)
            (((m:num) DIV (p:num) EXP (i:num)) MOD (p:num))
            (((m:num) DIV ((p:num) * (p:num) EXP (i:num))) MOD (p:num)) [24]
        proof
          assume (i:num) < (n:num) [25];
          ?(n:num). (p:num) EXP (i:num) = (p:num) EXP (n:num) [26]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),9,8,7,6,5,4,12,25;
          !(s:num) (r:num) (a:num) (b:num).
              (x:num) + (p:num) * (qx:num) =
              (r:num) +
              (p:num) EXP (i:num) *
              ((a:num) + (p:num) * ((b:num) + (p:num) * (s:num))) /\
              (r:num) < (p:num) EXP (i:num) /\
              (a:num) < (p:num) /\
              (b:num) < (p:num) /\
              (R:num->num->bool) (a:num) (b:num)
              ==> (R:num->num->bool)
                  ((((x:num) + (p:num) * (qx:num)) DIV
                    (p:num) EXP (i:num)) MOD
                   (p:num))
                  ((((x:num) + (p:num) * (qx:num)) DIV
                    ((p:num) * (p:num) EXP (i:num))) MOD
                   (p:num)) [27]
          proof
            let s r a b be num;
            (R:num->num->bool) (a:num) (b:num)
            ==> (b:num) < (p:num)
            ==> (a:num) < (p:num)
            ==> (r:num) < (p:num) EXP (i:num)
            ==> (R:num->num->bool)
                ((((r:num) +
                   (p:num) EXP (i:num) *
                   ((a:num) + (p:num) * ((b:num) + (p:num) * (s:num)))) DIV
                  (p:num) EXP (i:num)) MOD
                 (p:num))
                ((((r:num) +
                   (p:num) EXP (i:num) *
                   ((a:num) + (p:num) * ((b:num) + (p:num) * (s:num)))) DIV
                  ((p:num) * (p:num) EXP (i:num))) MOD
                 (p:num)) [28]
            proof
              assume (R:num->num->bool) (a:num) (b:num) [29];
              assume (b:num) < (p:num) [30];
              assume (a:num) < (p:num) [31];
              assume (r:num) < (p:num) EXP (i:num) [32];
              (r:num) +
              (p:num) EXP (i:num) *
              ((a:num) + (p:num) * ((b:num) + (p:num) * (s:num))) =
              (((b:num) + (p:num) * (s:num)) * (p:num) + (a:num)) *
              (p:num) EXP (i:num) +
              (r:num) [33]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [ADD_AC; MULT_AC]),9,8,7,6,5,4,12,25,32,31,30;
              (r:num) +
              (p:num) EXP (i:num) *
              ((a:num) + (p:num) * ((b:num) + (p:num) * (s:num))) =
              (((b:num) + (p:num) * (s:num)) * (p:num) + (a:num)) *
              (p:num) EXP (i:num) +
              (r:num) /\
              (r:num) < (p:num) EXP (i:num) [34]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),9,8,7,6,5,4,12,25,32,31,30,33;
              ?(r':num).
                  (r:num) +
                  (p:num) EXP (i:num) *
                  ((a:num) + (p:num) * ((b:num) + (p:num) * (s:num))) =
                  (((b:num) + (p:num) * (s:num)) * (p:num) + (a:num)) *
                  (p:num) EXP (i:num) +
                  (r':num) /\
                  (r':num) < (p:num) EXP (i:num) [35]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "r:num")),9,8,7,6,5,4,12,25,32,31,30,34;
              ((r:num) +
               (p:num) EXP (i:num) *
               ((a:num) + (p:num) * ((b:num) + (p:num) * (s:num)))) DIV
              (p:num) EXP (i:num) =
              ((b:num) + (p:num) * (s:num)) * (p:num) + (a:num) [36]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIV_UNIQ),9,8,7,6,5,4,12,25,32,31,30,35;
              ((r:num) +
               (p:num) EXP (i:num) *
               ((a:num) + (p:num) * ((b:num) + (p:num) * (s:num)))) DIV
              (p:num) EXP (i:num) =
              ((b:num) + (p:num) * (s:num)) * (p:num) + (a:num) /\
              (a:num) < (p:num) [37]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),9,8,7,6,5,4,12,25,32,31,30,36;
              ?(q:num).
                  ((r:num) +
                   (p:num) EXP (i:num) *
                   ((a:num) + (p:num) * ((b:num) + (p:num) * (s:num)))) DIV
                  (p:num) EXP (i:num) =
                  (q:num) * (p:num) + (a:num) /\
                  (a:num) < (p:num) [38]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "b + p * s")),9,8,7,6,5,4,12,25,32,31,30,37;
              (((r:num) +
                (p:num) EXP (i:num) *
                ((a:num) + (p:num) * ((b:num) + (p:num) * (s:num)))) DIV
               (p:num) EXP (i:num)) MOD
              (p:num) =
              (a:num) [39]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MOD_UNIQ),9,8,7,6,5,4,12,25,32,31,30,38;
              (r:num) +
              (p:num) EXP (i:num) * (a:num) +
              (p:num) EXP (i:num) * (p:num) * (b:num) +
              (p:num) EXP (i:num) * (p:num) * (p:num) * (s:num) =
              (((s:num) * (p:num)) * (p:num) * (p:num) EXP (i:num) +
               (b:num) * (p:num) * (p:num) EXP (i:num)) +
              (r:num) +
              (a:num) * (p:num) EXP (i:num) [40]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [ADD_AC; MULT_AC]),9,8,7,6,5,4,12,25,32,31,30;
              (r:num) +
              (p:num) EXP (i:num) *
              ((a:num) + (p:num) * ((b:num) + (p:num) * (s:num))) =
              ((s:num) * (p:num) + (b:num)) *
              (p:num) *
              (p:num) EXP (i:num) +
              (r:num) +
              (a:num) * (p:num) EXP (i:num) [41]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_ADD_DISTRIB; RIGHT_ADD_DISTRIB]),9,8,7,6,5,4,12,25,32,31,30,40;
              (a:num) < (p:num) ==> (a:num) + 1 <= (p:num) [42]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),9,8,7,6,5,4,12,25,32,30;
              (a:num) + 1 <= (p:num) [43]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "a < p")),9,8,7,6,5,4,12,25,32,31,30,42;
              ((a:num) + 1) * (p:num) EXP (i:num) <=
              (p:num) * (p:num) EXP (i:num) [44]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LE_MULT_RCANCEL; EXP_EQ_0]),9,8,7,6,5,4,12,25,32,31,30,43;
              (p:num) EXP (i:num) + (a:num) * (p:num) EXP (i:num) <=
              (p:num) * (p:num) EXP (i:num) [45]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "p + q * p = (q + 1) * p")]),9,8,7,6,5,4,12,25,32,31,30,44;
              (r:num) + (a:num) * (p:num) EXP (i:num) <
              (p:num) EXP (i:num) + (a:num) * (p:num) EXP (i:num) /\
              (p:num) EXP (i:num) + (a:num) * (p:num) EXP (i:num) <=
              (p:num) * (p:num) EXP (i:num) [46]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LT_ADD_RCANCEL]),9,8,7,6,5,4,12,25,32,31,30,45;
              ?(n:num).
                  (r:num) + (a:num) * (p:num) EXP (i:num) < (n:num) /\
                  (n:num) <= (p:num) * (p:num) EXP (i:num) [47]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p EXP i + a * p EXP i")),9,8,7,6,5,4,12,25,32,31,30,46;
              (r:num) + (a:num) * (p:num) EXP (i:num) <
              (p:num) * (p:num) EXP (i:num) [48]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LTE_TRANS),9,8,7,6,5,4,12,25,32,31,30,47;
              (r:num) +
              (p:num) EXP (i:num) *
              ((a:num) + (p:num) * ((b:num) + (p:num) * (s:num))) =
              ((s:num) * (p:num) + (b:num)) *
              (p:num) *
              (p:num) EXP (i:num) +
              (r:num) +
              (a:num) * (p:num) EXP (i:num) /\
              (r:num) + (a:num) * (p:num) EXP (i:num) <
              (p:num) * (p:num) EXP (i:num) [49]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),9,8,7,6,5,4,12,25,32,31,30,41,48;
              ?(r':num).
                  (r:num) +
                  (p:num) EXP (i:num) *
                  ((a:num) + (p:num) * ((b:num) + (p:num) * (s:num))) =
                  ((s:num) * (p:num) + (b:num)) *
                  (p:num) *
                  (p:num) EXP (i:num) +
                  (r':num) /\
                  (r':num) < (p:num) * (p:num) EXP (i:num) [50]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "r + a * p EXP i")),9,8,7,6,5,4,12,25,32,31,30,49;
              ((r:num) +
               (p:num) EXP (i:num) *
               ((a:num) + (p:num) * ((b:num) + (p:num) * (s:num)))) DIV
              ((p:num) * (p:num) EXP (i:num)) =
              (s:num) * (p:num) + (b:num) [51]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIV_UNIQ),9,8,7,6,5,4,12,25,32,31,30,50;
              ((r:num) +
               (p:num) EXP (i:num) *
               ((a:num) + (p:num) * ((b:num) + (p:num) * (s:num)))) DIV
              ((p:num) * (p:num) EXP (i:num)) =
              (s:num) * (p:num) + (b:num) /\
              (b:num) < (p:num) [52]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),9,8,7,6,5,4,12,25,32,31,30,51;
              ?(q:num).
                  ((r:num) +
                   (p:num) EXP (i:num) *
                   ((a:num) + (p:num) * ((b:num) + (p:num) * (s:num)))) DIV
                  ((p:num) * (p:num) EXP (i:num)) =
                  (q:num) * (p:num) + (b:num) /\
                  (b:num) < (p:num) [53]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "s:num")),9,8,7,6,5,4,12,25,32,31,30,52;
              (((r:num) +
                (p:num) EXP (i:num) *
                ((a:num) + (p:num) * ((b:num) + (p:num) * (s:num)))) DIV
               ((p:num) * (p:num) EXP (i:num))) MOD
              (p:num) =
              (b:num) [54]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MOD_UNIQ),9,8,7,6,5,4,12,25,32,31,30,53;
              (R:num->num->bool)
              ((((r:num) +
                 (p:num) EXP (i:num) *
                 ((a:num) + (p:num) * ((b:num) + (p:num) * (s:num)))) DIV
                (p:num) EXP (i:num)) MOD
               (p:num))
              ((((r:num) +
                 (p:num) EXP (i:num) *
                 ((a:num) + (p:num) * ((b:num) + (p:num) * (s:num)))) DIV
                ((p:num) * (p:num) EXP (i:num))) MOD
               (p:num)) =
              (R:num->num->bool) (a:num) (b:num) [55]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (BINOP_TAC),9,8,7,6,5,4,12,25,32,31,30,39,54;
              (R:num->num->bool) (a:num) (b:num)
              ==> (R:num->num->bool)
                  ((((r:num) +
                     (p:num) EXP (i:num) *
                     ((a:num) +
                      (p:num) * ((b:num) + (p:num) * (s:num)))) DIV
                    (p:num) EXP (i:num)) MOD
                   (p:num))
                  ((((r:num) +
                     (p:num) EXP (i:num) *
                     ((a:num) +
                      (p:num) * ((b:num) + (p:num) * (s:num)))) DIV
                    ((p:num) * (p:num) EXP (i:num))) MOD
                   (p:num)) [56]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(b <=> a) ==> a ==> b"))),9,8,7,6,5,4,12,25,32,31,30,55;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(R:num->num->bool) a b")),9,8,7,6,5,4,12,25,32,31,30,29,56;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)),9,8,7,6,5,4,12,25,28;
          (?(r:num) (a:num) (b:num) (s:num).
               (x:num) + (p:num) * (qx:num) =
               (r:num) +
               (p:num) EXP (i:num) *
               ((a:num) + (p:num) * ((b:num) + (p:num) * (s:num))) /\
               (r:num) < (p:num) EXP (i:num) /\
               (a:num) < (p:num) /\
               (b:num) < (p:num) /\
               (R:num->num->bool) (a:num) (b:num))
          ==> (R:num->num->bool)
              ((((x:num) + (p:num) * (qx:num)) DIV (p:num) EXP (i:num)) MOD
               (p:num))
              ((((x:num) + (p:num) * (qx:num)) DIV
                ((p:num) * (p:num) EXP (i:num))) MOD
               (p:num)) [57]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (REPEAT_TCL CHOOSE_THEN MP_TAC)),9,8,7,6,5,4,12,25,27;
          ((?(n:num). (p:num) EXP (i:num) = (p:num) EXP (n:num))
           ==> (?(r:num) (a:num) (b:num) (s:num).
                    (x:num) + (p:num) * (qx:num) =
                    (r:num) +
                    (p:num) EXP (i:num) *
                    ((a:num) + (p:num) * ((b:num) + (p:num) * (s:num))) /\
                    (r:num) < (p:num) EXP (i:num) /\
                    (a:num) < (p:num) /\
                    (b:num) < (p:num) /\
                    (R:num->num->bool) (a:num) (b:num)))
          ==> (R:num->num->bool)
              ((((x:num) + (p:num) * (qx:num)) DIV (p:num) EXP (i:num)) MOD
               (p:num))
              ((((x:num) + (p:num) * (qx:num)) DIV
                ((p:num) * (p:num) EXP (i:num))) MOD
               (p:num)) [58] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (W
  ((o) ((o) (C SUBGOAL_THEN (fun th -> REWRITE_TAC [th])) (funpow 2 lhand))
     snd)),9,8,7,6,5,4,12,25,26,57;
          ((primepow:num->num->bool) (p:num) ((p:num) EXP (i:num))
           ==> (?(r:num) (a:num) (b:num) (s:num).
                    (x:num) + (p:num) * (qx:num) =
                    (r:num) +
                    (p:num) EXP (i:num) *
                    ((a:num) + (p:num) * ((b:num) + (p:num) * (s:num))) /\
                    (r:num) < (p:num) EXP (i:num) /\
                    (a:num) < (p:num) /\
                    (b:num) < (p:num) /\
                    (R:num->num->bool) (a:num) (b:num)))
          ==> (R:num->num->bool)
              ((((x:num) + (p:num) * (qx:num)) DIV (p:num) EXP (i:num)) MOD
               (p:num))
              ((((x:num) + (p:num) * (qx:num)) DIV
                ((p:num) * (p:num) EXP (i:num))) MOD
               (p:num)) [59]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [primepow]),9,8,7,6,5,4,12,25,58;
          ((p:num) EXP (i:num) < (p:num) EXP (n:num)
           ==> (primepow:num->num->bool) (p:num) ((p:num) EXP (i:num))
           ==> (?(r:num) (a:num) (b:num) (s:num).
                    (m:num) =
                    (r:num) +
                    (p:num) EXP (i:num) *
                    ((a:num) + (p:num) * ((b:num) + (p:num) * (s:num))) /\
                    (r:num) < (p:num) EXP (i:num) /\
                    (a:num) < (p:num) /\
                    (b:num) < (p:num) /\
                    (R:num->num->bool) (a:num) (b:num)))
          ==> (R:num->num->bool)
              (((m:num) DIV (p:num) EXP (i:num)) MOD (p:num))
              (((m:num) DIV ((p:num) * (p:num) EXP (i:num))) MOD
               (p:num)) [60]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [LT_EXP; PRIME_GE_2]),9,8,7,6,5,4,12,25,59;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "p EXP i")))),9,8,7,6,5,4,3,12,25,60;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),9,8,7,6,5,4,3,12,24;
      (m:num) MOD (p:num) = (x:num) /\
      ((m:num) DIV (p:num) EXP (n:num)) MOD (p:num) = (y:num) /\
      (!(i:num).
           (i:num) < (n:num)
           ==> (R:num->num->bool)
               (((m:num) DIV (p:num) EXP (i:num)) MOD (p:num))
               (((m:num) DIV ((p:num) * (p:num) EXP (i:num))) MOD
                (p:num))) [61]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),9,8,7,6,5,4,3,12,15,22,23;
      (\(i:num). ((m:num) DIV (p:num) EXP (i:num)) MOD (p:num)) 0 =
      (x:num) /\
      (\(i:num). ((m:num) DIV (p:num) EXP (i:num)) MOD (p:num)) (n:num) =
      (y:num) /\
      (!(i:num).
           (i:num) < (n:num)
           ==> (R:num->num->bool)
               ((\(i:num).
                     ((m:num) DIV (p:num) EXP (i:num)) MOD (p:num))
               (i:num))
               ((\(i:num).
                     ((m:num) DIV (p:num) EXP (i:num)) MOD (p:num))
               ((SUC:num->num) (i:num)))) [62]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXP; DIV_1])),9,8,7,6,5,4,3,12,61;
    qed
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC)),9,8,7,6,5,4,3,12,62;
    (\(i:num). ((m:num) DIV (p:num) EXP (i:num)) MOD (p:num)) 0 =
    (x:num) /\
    (\(i:num). ((m:num) DIV (p:num) EXP (i:num)) MOD (p:num)) (n:num) =
    (y:num) /\
    (!(i:num).
         (i:num) < (n:num)
         ==> (R:num->num->bool)
             ((\(i:num). ((m:num) DIV (p:num) EXP (i:num)) MOD (p:num))
             (i:num))
             ((\(i:num). ((m:num) DIV (p:num) EXP (i:num)) MOD (p:num))
             ((SUC:num->num) (i:num)))) [63]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(p = 0)") ASSUME_TAC)),9,8,7,6,5,4,3,10,11;
    ?(f:num->num).
        (f:num->num) 0 = (x:num) /\
        (f:num->num) (n:num) = (y:num) /\
        (!(i:num).
             (i:num) < (n:num)
             ==> (R:num->num->bool) ((f:num->num) (i:num))
                 ((f:num->num) ((SUC:num->num) (i:num)))) [64]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\i. (m DIV (p EXP i)) MOD p")),9,8,7,6,5,4,3,63;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RELPOW_SEQUENCE]),9,8,7,6,5,4,3,64;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

let RELPOW_LEMMA = Miz3_inline.prove
 (`RELPOW n R x y <=>
        ?m p. prime p /\ x < p /\ y < p /\
              (?qx. m = x + p * qx) /\
              (?ry. ry < p EXP n /\ (m = ry + p EXP n * y)) /\
              !q. q < p EXP n
                  ==> primepow p q
                      ==> ?r a b s. (m = r + q * (a + p * (b + p * s))) /\
                                    r < q /\ a < p /\ b < p /\ R a b`,
  ("@binding:Arithmetic/definability.ml:250:4:RELPOW_LEMMA:0", {miz|parameter x y n be num;
parameter R be num->num->bool;
(RELPOW:num->(num->num->bool)->num->num->bool) (n:num)
(R:num->num->bool)
(x:num)
(y:num) =
(?(m:num) (p:num).
     (prime:num->bool) (p:num) /\
     (x:num) < (p:num) /\
     (y:num) < (p:num) /\
     (?(qx:num). (m:num) = (x:num) + (p:num) * (qx:num)) /\
     (?(ry:num).
          (ry:num) < (p:num) EXP (n:num) /\
          (m:num) = (ry:num) + (p:num) EXP (n:num) * (y:num)) /\
     (!(q:num).
          (q:num) < (p:num) EXP (n:num)
          ==> (primepow:num->num->bool) (p:num) (q:num)
          ==> (?(r:num) (a:num) (b:num) (s:num).
                   (m:num) =
                   (r:num) +
                   (q:num) *
                   ((a:num) + (p:num) * ((b:num) + (p:num) * (s:num))) /\
                   (r:num) < (q:num) /\
                   (a:num) < (p:num) /\
                   (b:num) < (p:num) /\
                   (R:num->num->bool) (a:num) (b:num)))) [1]
proof
  !(f:num->num).
      (?(p:num).
           (?(i:num).
                (i:num) <= (n:num) /\
                (p:num) <=
                (SUC:num->num) ((FACT:num->num) ((f:num->num) (i:num)))) /\
           (prime:num->bool) (p:num) /\
           (?(m:num).
                (m:num) < (p:num) EXP (SUC:num->num) (n:num) /\
                (x:num) < (p:num) /\
                (y:num) < (p:num) /\
                (?(qx:num). (m:num) = (x:num) + (p:num) * (qx:num)) /\
                (?(ry:num).
                     (ry:num) < (p:num) EXP (n:num) /\
                     (m:num) = (ry:num) + (p:num) EXP (n:num) * (y:num)) /\
                (!(q:num).
                     (q:num) < (p:num) EXP (n:num)
                     ==> (primepow:num->num->bool) (p:num) (q:num)
                     ==> (?(r:num).
                              (r:num) < (q:num) /\
                              (?(a:num).
                                   (a:num) < (p:num) /\
                                   (?(b:num).
                                        (b:num) < (p:num) /\
                                        (R:num->num->bool) (a:num)
                                        (b:num) /\
                                        (?(s:num).
                                             (s:num) <= (m:num) /\
                                             (m:num) =
                                             (r:num) +
                                             (q:num) *
                                             ((a:num) +
                                              (p:num) *
                                              ((b:num) +
                                               (p:num) * (s:num))))))))))
      ==> (?(m:num) (p:num).
               (prime:num->bool) (p:num) /\
               (x:num) < (p:num) /\
               (y:num) < (p:num) /\
               (?(qx:num). (m:num) = (x:num) + (p:num) * (qx:num)) /\
               (?(ry:num).
                    (ry:num) < (p:num) EXP (n:num) /\
                    (m:num) = (ry:num) + (p:num) EXP (n:num) * (y:num)) /\
               (!(q:num).
                    (q:num) < (p:num) EXP (n:num)
                    ==> (primepow:num->num->bool) (p:num) (q:num)
                    ==> (?(r:num) (a:num) (b:num) (s:num).
                             (m:num) =
                             (r:num) +
                             (q:num) *
                             ((a:num) +
                              (p:num) * ((b:num) + (p:num) * (s:num))) /\
                             (r:num) < (q:num) /\
                             (a:num) < (p:num) /\
                             (b:num) < (p:num) /\
                             (R:num->num->bool) (a:num) (b:num)))) [2]
  proof
    let f be num->num;
    !(p:num).
        (?(m:num).
             (?(i:num).
                  (i:num) <= (n:num) /\
                  (p:num) <=
                  (SUC:num->num)
                  ((FACT:num->num) ((f:num->num) (i:num)))) /\
             (prime:num->bool) (p:num) /\
             (m:num) < (p:num) EXP (SUC:num->num) (n:num) /\
             (x:num) < (p:num) /\
             (y:num) < (p:num) /\
             (?(qx:num). (m:num) = (x:num) + (p:num) * (qx:num)) /\
             (?(ry:num).
                  (ry:num) < (p:num) EXP (n:num) /\
                  (m:num) = (ry:num) + (p:num) EXP (n:num) * (y:num)) /\
             (!(q:num).
                  (q:num) < (p:num) EXP (n:num)
                  ==> (primepow:num->num->bool) (p:num) (q:num)
                  ==> (?(r:num) (a:num) (b:num) (s:num).
                           (r:num) < (q:num) /\
                           (a:num) < (p:num) /\
                           (b:num) < (p:num) /\
                           (R:num->num->bool) (a:num) (b:num) /\
                           (s:num) <= (m:num) /\
                           (m:num) =
                           (r:num) +
                           (q:num) *
                           ((a:num) +
                            (p:num) * ((b:num) + (p:num) * (s:num))))))
        ==> (?(m:num).
                 (prime:num->bool) (p:num) /\
                 (x:num) < (p:num) /\
                 (y:num) < (p:num) /\
                 (?(qx:num). (m:num) = (x:num) + (p:num) * (qx:num)) /\
                 (?(ry:num).
                      (ry:num) < (p:num) EXP (n:num) /\
                      (m:num) =
                      (ry:num) + (p:num) EXP (n:num) * (y:num)) /\
                 (!(q:num).
                      (q:num) < (p:num) EXP (n:num)
                      ==> (primepow:num->num->bool) (p:num) (q:num)
                      ==> (?(r:num) (a:num) (b:num) (s:num).
                               (m:num) =
                               (r:num) +
                               (q:num) *
                               ((a:num) +
                                (p:num) * ((b:num) + (p:num) * (s:num))) /\
                               (r:num) < (q:num) /\
                               (a:num) < (p:num) /\
                               (b:num) < (p:num) /\
                               (R:num->num->bool) (a:num) (b:num)))) [3]
    proof
      let p be num;
      !(m:num).
          (?(i:num).
               (i:num) <= (n:num) /\
               (p:num) <=
               (SUC:num->num) ((FACT:num->num) ((f:num->num) (i:num)))) /\
          (prime:num->bool) (p:num) /\
          (m:num) < (p:num) EXP (SUC:num->num) (n:num) /\
          (x:num) < (p:num) /\
          (y:num) < (p:num) /\
          (?(qx:num). (m:num) = (x:num) + (p:num) * (qx:num)) /\
          (?(ry:num).
               (ry:num) < (p:num) EXP (n:num) /\
               (m:num) = (ry:num) + (p:num) EXP (n:num) * (y:num)) /\
          (!(q:num).
               (q:num) < (p:num) EXP (n:num)
               ==> (primepow:num->num->bool) (p:num) (q:num)
               ==> (?(r:num) (a:num) (b:num) (s:num).
                        (r:num) < (q:num) /\
                        (a:num) < (p:num) /\
                        (b:num) < (p:num) /\
                        (R:num->num->bool) (a:num) (b:num) /\
                        (s:num) <= (m:num) /\
                        (m:num) =
                        (r:num) +
                        (q:num) *
                        ((a:num) +
                         (p:num) * ((b:num) + (p:num) * (s:num)))))
          ==> (!(q:num).
                   (q:num) < (p:num) EXP (n:num)
                   ==> (primepow:num->num->bool) (p:num) (q:num)
                   ==> (?(r:num) (a:num) (b:num) (s:num).
                            (m:num) =
                            (r:num) +
                            (q:num) *
                            ((a:num) +
                             (p:num) * ((b:num) + (p:num) * (s:num))) /\
                            (r:num) < (q:num) /\
                            (a:num) < (p:num) /\
                            (b:num) < (p:num) /\
                            (R:num->num->bool) (a:num) (b:num))) [4]
        by MESON_TAC [];
      !(m:num).
          (?(i:num).
               (i:num) <= (n:num) /\
               (p:num) <=
               (SUC:num->num) ((FACT:num->num) ((f:num->num) (i:num)))) /\
          (prime:num->bool) (p:num) /\
          (m:num) < (p:num) EXP (SUC:num->num) (n:num) /\
          (x:num) < (p:num) /\
          (y:num) < (p:num) /\
          (?(qx:num). (m:num) = (x:num) + (p:num) * (qx:num)) /\
          (?(ry:num).
               (ry:num) < (p:num) EXP (n:num) /\
               (m:num) = (ry:num) + (p:num) EXP (n:num) * (y:num)) /\
          (!(q:num).
               (q:num) < (p:num) EXP (n:num)
               ==> (primepow:num->num->bool) (p:num) (q:num)
               ==> (?(r:num) (a:num) (b:num) (s:num).
                        (r:num) < (q:num) /\
                        (a:num) < (p:num) /\
                        (b:num) < (p:num) /\
                        (R:num->num->bool) (a:num) (b:num) /\
                        (s:num) <= (m:num) /\
                        (m:num) =
                        (r:num) +
                        (q:num) *
                        ((a:num) +
                         (p:num) * ((b:num) + (p:num) * (s:num)))))
          ==> (prime:num->bool) (p:num) /\
              (x:num) < (p:num) /\
              (y:num) < (p:num) /\
              (?(qx:num). (m:num) = (x:num) + (p:num) * (qx:num)) /\
              (?(ry:num).
                   (ry:num) < (p:num) EXP (n:num) /\
                   (m:num) = (ry:num) + (p:num) EXP (n:num) * (y:num)) /\
              (!(q:num).
                   (q:num) < (p:num) EXP (n:num)
                   ==> (primepow:num->num->bool) (p:num) (q:num)
                   ==> (?(r:num) (a:num) (b:num) (s:num).
                            (m:num) =
                            (r:num) +
                            (q:num) *
                            ((a:num) +
                             (p:num) * ((b:num) + (p:num) * (s:num))) /\
                            (r:num) < (q:num) /\
                            (a:num) < (p:num) /\
                            (b:num) < (p:num) /\
                            (R:num->num->bool) (a:num) (b:num))) [5]
        by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC []),4;
    qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MONO_EXISTS),5;
    (?(p:num) (m:num).
         (?(i:num).
              (i:num) <= (n:num) /\
              (p:num) <=
              (SUC:num->num) ((FACT:num->num) ((f:num->num) (i:num)))) /\
         (prime:num->bool) (p:num) /\
         (m:num) < (p:num) EXP (SUC:num->num) (n:num) /\
         (x:num) < (p:num) /\
         (y:num) < (p:num) /\
         (?(qx:num). (m:num) = (x:num) + (p:num) * (qx:num)) /\
         (?(ry:num).
              (ry:num) < (p:num) EXP (n:num) /\
              (m:num) = (ry:num) + (p:num) EXP (n:num) * (y:num)) /\
         (!(q:num).
              (q:num) < (p:num) EXP (n:num)
              ==> (primepow:num->num->bool) (p:num) (q:num)
              ==> (?(r:num) (a:num) (b:num) (s:num).
                       (r:num) < (q:num) /\
                       (a:num) < (p:num) /\
                       (b:num) < (p:num) /\
                       (R:num->num->bool) (a:num) (b:num) /\
                       (s:num) <= (m:num) /\
                       (m:num) =
                       (r:num) +
                       (q:num) *
                       ((a:num) +
                        (p:num) * ((b:num) + (p:num) * (s:num))))))
    ==> (?(p:num) (m:num).
             (prime:num->bool) (p:num) /\
             (x:num) < (p:num) /\
             (y:num) < (p:num) /\
             (?(qx:num). (m:num) = (x:num) + (p:num) * (qx:num)) /\
             (?(ry:num).
                  (ry:num) < (p:num) EXP (n:num) /\
                  (m:num) = (ry:num) + (p:num) EXP (n:num) * (y:num)) /\
             (!(q:num).
                  (q:num) < (p:num) EXP (n:num)
                  ==> (primepow:num->num->bool) (p:num) (q:num)
                  ==> (?(r:num) (a:num) (b:num) (s:num).
                           (m:num) =
                           (r:num) +
                           (q:num) *
                           ((a:num) +
                            (p:num) * ((b:num) + (p:num) * (s:num))) /\
                           (r:num) < (q:num) /\
                           (a:num) < (p:num) /\
                           (b:num) < (p:num) /\
                           (R:num->num->bool) (a:num) (b:num)))) [6]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MONO_EXISTS),3;
    (?(p:num) (m:num).
         (?(i:num).
              (i:num) <= (n:num) /\
              (p:num) <=
              (SUC:num->num) ((FACT:num->num) ((f:num->num) (i:num)))) /\
         (prime:num->bool) (p:num) /\
         (m:num) < (p:num) EXP (SUC:num->num) (n:num) /\
         (x:num) < (p:num) /\
         (y:num) < (p:num) /\
         (?(qx:num). (m:num) = (x:num) + (p:num) * (qx:num)) /\
         (?(ry:num).
              (ry:num) < (p:num) EXP (n:num) /\
              (m:num) = (ry:num) + (p:num) EXP (n:num) * (y:num)) /\
         (!(q:num).
              (q:num) < (p:num) EXP (n:num)
              ==> (primepow:num->num->bool) (p:num) (q:num)
              ==> (?(r:num) (a:num) (b:num) (s:num).
                       (r:num) < (q:num) /\
                       (a:num) < (p:num) /\
                       (b:num) < (p:num) /\
                       (R:num->num->bool) (a:num) (b:num) /\
                       (s:num) <= (m:num) /\
                       (m:num) =
                       (r:num) +
                       (q:num) *
                       ((a:num) +
                        (p:num) * ((b:num) + (p:num) * (s:num))))))
    ==> (?(m:num) (p:num).
             (prime:num->bool) (p:num) /\
             (x:num) < (p:num) /\
             (y:num) < (p:num) /\
             (?(qx:num). (m:num) = (x:num) + (p:num) * (qx:num)) /\
             (?(ry:num).
                  (ry:num) < (p:num) EXP (n:num) /\
                  (m:num) = (ry:num) + (p:num) EXP (n:num) * (y:num)) /\
             (!(q:num).
                  (q:num) < (p:num) EXP (n:num)
                  ==> (primepow:num->num->bool) (p:num) (q:num)
                  ==> (?(r:num) (a:num) (b:num) (s:num).
                           (m:num) =
                           (r:num) +
                           (q:num) *
                           ((a:num) +
                            (p:num) * ((b:num) + (p:num) * (s:num))) /\
                           (r:num) < (q:num) /\
                           (a:num) < (p:num) /\
                           (b:num) < (p:num) /\
                           (R:num->num->bool) (a:num) (b:num)))) [7]
      by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC RAND_CONV [SWAP_EXISTS_THM]),6;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_AND_EXISTS_THM]),7;
  (?(f:num->num).
       (f:num->num) 0 = (x:num) /\
       (f:num->num) (n:num) = (y:num) /\
       (!(i:num).
            (i:num) < (n:num)
            ==> (R:num->num->bool) ((f:num->num) (i:num))
                ((f:num->num) ((SUC:num->num) (i:num)))))
  ==> (?(m:num) (p:num).
           (prime:num->bool) (p:num) /\
           (x:num) < (p:num) /\
           (y:num) < (p:num) /\
           (?(qx:num). (m:num) = (x:num) + (p:num) * (qx:num)) /\
           (?(ry:num).
                (ry:num) < (p:num) EXP (n:num) /\
                (m:num) = (ry:num) + (p:num) EXP (n:num) * (y:num)) /\
           (!(q:num).
                (q:num) < (p:num) EXP (n:num)
                ==> (primepow:num->num->bool) (p:num) (q:num)
                ==> (?(r:num) (a:num) (b:num) (s:num).
                         (m:num) =
                         (r:num) +
                         (q:num) *
                         ((a:num) +
                          (p:num) * ((b:num) + (p:num) * (s:num))) /\
                         (r:num) < (q:num) /\
                         (a:num) < (p:num) /\
                         (b:num) < (p:num) /\
                         (R:num->num->bool) (a:num) (b:num)))) [8]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CHOOSE_THEN ((o) ((o) MP_TAC GEN_ALL) (MATCH_MP RELPOW_LEMMA_1)))),2;
  (RELPOW:num->(num->num->bool)->num->num->bool) (n:num)
  (R:num->num->bool)
  (x:num)
  (y:num)
  ==> (?(m:num) (p:num).
           (prime:num->bool) (p:num) /\
           (x:num) < (p:num) /\
           (y:num) < (p:num) /\
           (?(qx:num). (m:num) = (x:num) + (p:num) * (qx:num)) /\
           (?(ry:num).
                (ry:num) < (p:num) EXP (n:num) /\
                (m:num) = (ry:num) + (p:num) EXP (n:num) * (y:num)) /\
           (!(q:num).
                (q:num) < (p:num) EXP (n:num)
                ==> (primepow:num->num->bool) (p:num) (q:num)
                ==> (?(r:num) (a:num) (b:num) (s:num).
                         (m:num) =
                         (r:num) +
                         (q:num) *
                         ((a:num) +
                          (p:num) * ((b:num) + (p:num) * (s:num))) /\
                         (r:num) < (q:num) /\
                         (a:num) < (p:num) /\
                         (b:num) < (p:num) /\
                         (R:num->num->bool) (a:num) (b:num)))) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RELPOW_SEQUENCE]),8;
  (?(m:num) (p:num).
       (prime:num->bool) (p:num) /\
       (x:num) < (p:num) /\
       (y:num) < (p:num) /\
       (?(qx:num). (m:num) = (x:num) + (p:num) * (qx:num)) /\
       (?(ry:num).
            (ry:num) < (p:num) EXP (n:num) /\
            (m:num) = (ry:num) + (p:num) EXP (n:num) * (y:num)) /\
       (!(q:num).
            (q:num) < (p:num) EXP (n:num)
            ==> (primepow:num->num->bool) (p:num) (q:num)
            ==> (?(r:num) (a:num) (b:num) (s:num).
                     (m:num) =
                     (r:num) +
                     (q:num) *
                     ((a:num) +
                      (p:num) * ((b:num) + (p:num) * (s:num))) /\
                     (r:num) < (q:num) /\
                     (a:num) < (p:num) /\
                     (b:num) < (p:num) /\
                     (R:num->num->bool) (a:num) (b:num))))
  ==> (RELPOW:num->(num->num->bool)->num->num->bool) (n:num)
      (R:num->num->bool)
      (x:num)
      (y:num) [10]
    from REWRITE_TAC [RELPOW_LEMMA_2; LEFT_IMP_EXISTS_THM];
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),9,10;
|miz}));;

let RTC_SIGMA = Miz3_inline.prove
 (`RTC R x y <=>
        ?m p Q. primepow p Q /\ x < p /\ y < p /\
                (?s. m = x + p * s) /\
                (?r. r < Q /\ (m = r + Q * y)) /\
                !q. q < Q
                    ==> primepow p q
                        ==> ?r a b s. (m = r + q * (a + p * (b + p * s))) /\
                                      r < q /\ a < p /\ b < p /\ R a b`,
  ("@binding:Arithmetic/definability.ml:269:4:RTC_SIGMA:0", {miz|parameter x y be num;
parameter R be num->num->bool;
(RTC:(num->num->bool)->num->num->bool) (R:num->num->bool) (x:num)
(y:num) =
(?(m:num) (p:num) (Q:num).
     (primepow:num->num->bool) (p:num) (Q:num) /\
     (x:num) < (p:num) /\
     (y:num) < (p:num) /\
     (?(s:num). (m:num) = (x:num) + (p:num) * (s:num)) /\
     (?(r:num).
          (r:num) < (Q:num) /\ (m:num) = (r:num) + (Q:num) * (y:num)) /\
     (!(q:num).
          (q:num) < (Q:num)
          ==> (primepow:num->num->bool) (p:num) (q:num)
          ==> (?(r:num) (a:num) (b:num) (s:num).
                   (m:num) =
                   (r:num) +
                   (q:num) *
                   ((a:num) + (p:num) * ((b:num) + (p:num) * (s:num))) /\
                   (r:num) < (q:num) /\
                   (a:num) < (p:num) /\
                   (b:num) < (p:num) /\
                   (R:num->num->bool) (a:num) (b:num)))) [1]
proof
  !(n:num).
      (RELPOW:num->(num->num->bool)->num->num->bool) (n:num)
      (R:num->num->bool)
      (x:num)
      (y:num)
      ==> (?(m:num) (p:num) (Q:num).
               (primepow:num->num->bool) (p:num) (Q:num) /\
               (x:num) < (p:num) /\
               (y:num) < (p:num) /\
               (?(s:num). (m:num) = (x:num) + (p:num) * (s:num)) /\
               (?(r:num).
                    (r:num) < (Q:num) /\
                    (m:num) = (r:num) + (Q:num) * (y:num)) /\
               (!(q:num).
                    (q:num) < (Q:num)
                    ==> (primepow:num->num->bool) (p:num) (q:num)
                    ==> (?(r:num) (a:num) (b:num) 
                             (s:num).
                             (m:num) =
                             (r:num) +
                             (q:num) *
                             ((a:num) +
                              (p:num) * ((b:num) + (p:num) * (s:num))) /\
                             (r:num) < (q:num) /\
                             (a:num) < (p:num) /\
                             (b:num) < (p:num) /\
                             (R:num->num->bool) (a:num) (b:num)))) [2]
  proof
    let n be num;
    !(m:num).
        (?(p:num).
             (prime:num->bool) (p:num) /\
             (x:num) < (p:num) /\
             (y:num) < (p:num) /\
             (?(qx:num). (m:num) = (x:num) + (p:num) * (qx:num)) /\
             (?(ry:num).
                  (ry:num) < (p:num) EXP (n:num) /\
                  (m:num) = (ry:num) + (p:num) EXP (n:num) * (y:num)) /\
             (!(q:num).
                  (q:num) < (p:num) EXP (n:num)
                  ==> (primepow:num->num->bool) (p:num) (q:num)
                  ==> (?(r:num) (a:num) (b:num) (s:num).
                           (m:num) =
                           (r:num) +
                           (q:num) *
                           ((a:num) +
                            (p:num) * ((b:num) + (p:num) * (s:num))) /\
                           (r:num) < (q:num) /\
                           (a:num) < (p:num) /\
                           (b:num) < (p:num) /\
                           (R:num->num->bool) (a:num) (b:num))))
        ==> (?(p:num) (Q:num).
                 (primepow:num->num->bool) (p:num) (Q:num) /\
                 (x:num) < (p:num) /\
                 (y:num) < (p:num) /\
                 (?(s:num). (m:num) = (x:num) + (p:num) * (s:num)) /\
                 (?(r:num).
                      (r:num) < (Q:num) /\
                      (m:num) = (r:num) + (Q:num) * (y:num)) /\
                 (!(q:num).
                      (q:num) < (Q:num)
                      ==> (primepow:num->num->bool) (p:num) (q:num)
                      ==> (?(r:num) (a:num) (b:num) 
                               (s:num).
                               (m:num) =
                               (r:num) +
                               (q:num) *
                               ((a:num) +
                                (p:num) * ((b:num) + (p:num) * (s:num))) /\
                               (r:num) < (q:num) /\
                               (a:num) < (p:num) /\
                               (b:num) < (p:num) /\
                               (R:num->num->bool) (a:num) (b:num)))) [3]
    proof
      let m be num;
      !(p:num).
          (prime:num->bool) (p:num) /\
          (x:num) < (p:num) /\
          (y:num) < (p:num) /\
          (?(qx:num). (m:num) = (x:num) + (p:num) * (qx:num)) /\
          (?(ry:num).
               (ry:num) < (p:num) EXP (n:num) /\
               (m:num) = (ry:num) + (p:num) EXP (n:num) * (y:num)) /\
          (!(q:num).
               (q:num) < (p:num) EXP (n:num)
               ==> (primepow:num->num->bool) (p:num) (q:num)
               ==> (?(r:num) (a:num) (b:num) (s:num).
                        (m:num) =
                        (r:num) +
                        (q:num) *
                        ((a:num) +
                         (p:num) * ((b:num) + (p:num) * (s:num))) /\
                        (r:num) < (q:num) /\
                        (a:num) < (p:num) /\
                        (b:num) < (p:num) /\
                        (R:num->num->bool) (a:num) (b:num)))
          ==> (?(Q:num).
                   (primepow:num->num->bool) (p:num) (Q:num) /\
                   (x:num) < (p:num) /\
                   (y:num) < (p:num) /\
                   (?(s:num). (m:num) = (x:num) + (p:num) * (s:num)) /\
                   (?(r:num).
                        (r:num) < (Q:num) /\
                        (m:num) = (r:num) + (Q:num) * (y:num)) /\
                   (!(q:num).
                        (q:num) < (Q:num)
                        ==> (primepow:num->num->bool) (p:num) (q:num)
                        ==> (?(r:num) (a:num) (b:num) 
                                 (s:num).
                                 (m:num) =
                                 (r:num) +
                                 (q:num) *
                                 ((a:num) +
                                  (p:num) *
                                  ((b:num) + (p:num) * (s:num))) /\
                                 (r:num) < (q:num) /\
                                 (a:num) < (p:num) /\
                                 (b:num) < (p:num) /\
                                 (R:num->num->bool) (a:num) (b:num)))) [4]
      proof
        let p be num;
        (prime:num->bool) (p:num) /\
        (x:num) < (p:num) /\
        (y:num) < (p:num) /\
        (?(qx:num). (m:num) = (x:num) + (p:num) * (qx:num)) /\
        (?(ry:num).
             (ry:num) < (p:num) EXP (n:num) /\
             (m:num) = (ry:num) + (p:num) EXP (n:num) * (y:num)) /\
        (!(q:num).
             (q:num) < (p:num) EXP (n:num)
             ==> (primepow:num->num->bool) (p:num) (q:num)
             ==> (?(r:num) (a:num) (b:num) (s:num).
                      (m:num) =
                      (r:num) +
                      (q:num) *
                      ((a:num) +
                       (p:num) * ((b:num) + (p:num) * (s:num))) /\
                      (r:num) < (q:num) /\
                      (a:num) < (p:num) /\
                      (b:num) < (p:num) /\
                      (R:num->num->bool) (a:num) (b:num)))
        ==> (?(Q:num).
                 (primepow:num->num->bool) (p:num) (Q:num) /\
                 (x:num) < (p:num) /\
                 (y:num) < (p:num) /\
                 (?(s:num). (m:num) = (x:num) + (p:num) * (s:num)) /\
                 (?(r:num).
                      (r:num) < (Q:num) /\
                      (m:num) = (r:num) + (Q:num) * (y:num)) /\
                 (!(q:num).
                      (q:num) < (Q:num)
                      ==> (primepow:num->num->bool) (p:num) (q:num)
                      ==> (?(r:num) (a:num) (b:num) (s:num).
                               (m:num) =
                               (r:num) +
                               (q:num) *
                               ((a:num) +
                                (p:num) * ((b:num) + (p:num) * (s:num))) /\
                               (r:num) < (q:num) /\
                               (a:num) < (p:num) /\
                               (b:num) < (p:num) /\
                               (R:num->num->bool) (a:num) (b:num)))) [5]
        proof
          assume (prime:num->bool) (p:num) /\
                 (x:num) < (p:num) /\
                 (y:num) < (p:num) /\
                 (?(qx:num). (m:num) = (x:num) + (p:num) * (qx:num)) /\
                 (?(ry:num).
                      (ry:num) < (p:num) EXP (n:num) /\
                      (m:num) =
                      (ry:num) + (p:num) EXP (n:num) * (y:num)) /\
                 (!(q:num).
                      (q:num) < (p:num) EXP (n:num)
                      ==> (primepow:num->num->bool) (p:num) (q:num)
                      ==> (?(r:num) (a:num) (b:num) (s:num).
                               (m:num) =
                               (r:num) +
                               (q:num) *
                               ((a:num) +
                                (p:num) * ((b:num) + (p:num) * (s:num))) /\
                               (r:num) < (q:num) /\
                               (a:num) < (p:num) /\
                               (b:num) < (p:num) /\
                               (R:num->num->bool) (a:num) (b:num))) [6];
          ?(n':num). (p:num) EXP (n:num) = (p:num) EXP (n':num) [7]
            by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),6;
          (primepow:num->num->bool) (p:num) ((p:num) EXP (n:num)) /\
          (x:num) < (p:num) /\
          (y:num) < (p:num) /\
          (?(s:num). (m:num) = (x:num) + (p:num) * (s:num)) /\
          (?(r:num).
               (r:num) < (p:num) EXP (n:num) /\
               (m:num) = (r:num) + (p:num) EXP (n:num) * (y:num)) /\
          (!(q:num).
               (q:num) < (p:num) EXP (n:num)
               ==> (primepow:num->num->bool) (p:num) (q:num)
               ==> (?(r:num) (a:num) (b:num) (s:num).
                        (m:num) =
                        (r:num) +
                        (q:num) *
                        ((a:num) +
                         (p:num) * ((b:num) + (p:num) * (s:num))) /\
                        (r:num) < (q:num) /\
                        (a:num) < (p:num) /\
                        (b:num) < (p:num) /\
                        (R:num->num->bool) (a:num) (b:num))) [8]
            by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [primepow]),6,7;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "p EXP n")),6,8;
      qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),5;
    qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MONO_EXISTS),4;
    (?(m:num) (p:num).
         (prime:num->bool) (p:num) /\
         (x:num) < (p:num) /\
         (y:num) < (p:num) /\
         (?(qx:num). (m:num) = (x:num) + (p:num) * (qx:num)) /\
         (?(ry:num).
              (ry:num) < (p:num) EXP (n:num) /\
              (m:num) = (ry:num) + (p:num) EXP (n:num) * (y:num)) /\
         (!(q:num).
              (q:num) < (p:num) EXP (n:num)
              ==> (primepow:num->num->bool) (p:num) (q:num)
              ==> (?(r:num) (a:num) (b:num) (s:num).
                       (m:num) =
                       (r:num) +
                       (q:num) *
                       ((a:num) +
                        (p:num) * ((b:num) + (p:num) * (s:num))) /\
                       (r:num) < (q:num) /\
                       (a:num) < (p:num) /\
                       (b:num) < (p:num) /\
                       (R:num->num->bool) (a:num) (b:num))))
    ==> (?(m:num) (p:num) (Q:num).
             (primepow:num->num->bool) (p:num) (Q:num) /\
             (x:num) < (p:num) /\
             (y:num) < (p:num) /\
             (?(s:num). (m:num) = (x:num) + (p:num) * (s:num)) /\
             (?(r:num).
                  (r:num) < (Q:num) /\
                  (m:num) = (r:num) + (Q:num) * (y:num)) /\
             (!(q:num).
                  (q:num) < (Q:num)
                  ==> (primepow:num->num->bool) (p:num) (q:num)
                  ==> (?(r:num) (a:num) (b:num) (s:num).
                           (m:num) =
                           (r:num) +
                           (q:num) *
                           ((a:num) +
                            (p:num) * ((b:num) + (p:num) * (s:num))) /\
                           (r:num) < (q:num) /\
                           (a:num) < (p:num) /\
                           (b:num) < (p:num) /\
                           (R:num->num->bool) (a:num) (b:num)))) [9]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MONO_EXISTS),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RELPOW_LEMMA]),9;
  (?(n:num).
       (RELPOW:num->(num->num->bool)->num->num->bool) (n:num)
       (R:num->num->bool)
       (x:num)
       (y:num))
  ==> (?(m:num) (p:num) (Q:num).
           (primepow:num->num->bool) (p:num) (Q:num) /\
           (x:num) < (p:num) /\
           (y:num) < (p:num) /\
           (?(s:num). (m:num) = (x:num) + (p:num) * (s:num)) /\
           (?(r:num).
                (r:num) < (Q:num) /\
                (m:num) = (r:num) + (Q:num) * (y:num)) /\
           (!(q:num).
                (q:num) < (Q:num)
                ==> (primepow:num->num->bool) (p:num) (q:num)
                ==> (?(r:num) (a:num) (b:num) (s:num).
                         (m:num) =
                         (r:num) +
                         (q:num) *
                         ((a:num) +
                          (p:num) * ((b:num) + (p:num) * (s:num))) /\
                         (r:num) < (q:num) /\
                         (a:num) < (p:num) /\
                         (b:num) < (p:num) /\
                         (R:num->num->bool) (a:num) (b:num)))) [10]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "n:num") MP_TAC)),2;
  (?(n:num) (m:num) (p:num).
       (prime:num->bool) (p:num) /\
       (x:num) < (p:num) /\
       (y:num) < (p:num) /\
       (?(s:num). (m:num) = (x:num) + (p:num) * (s:num)) /\
       (?(r:num).
            (r:num) < (p:num) EXP (n:num) /\
            (m:num) = (r:num) + (p:num) EXP (n:num) * (y:num)) /\
       (!(q:num).
            (q:num) < (p:num) EXP (n:num)
            ==> (primepow:num->num->bool) (p:num) (q:num)
            ==> (?(r:num) (a:num) (b:num) (s:num).
                     (m:num) =
                     (r:num) +
                     (q:num) *
                     ((a:num) +
                      (p:num) * ((b:num) + (p:num) * (s:num))) /\
                     (r:num) < (q:num) /\
                     (a:num) < (p:num) /\
                     (b:num) < (p:num) /\
                     (R:num->num->bool) (a:num) (b:num))))
  ==> (?(n:num).
           (RELPOW:num->(num->num->bool)->num->num->bool) (n:num)
           (R:num->num->bool)
           (x:num)
           (y:num)) [11] from REWRITE_TAC [GSYM RELPOW_LEMMA];
  (?(m:num) (n:num) (p:num).
       (prime:num->bool) (p:num) /\
       (x:num) < (p:num) /\
       (y:num) < (p:num) /\
       (?(s:num). (m:num) = (x:num) + (p:num) * (s:num)) /\
       (?(r:num).
            (r:num) < (p:num) EXP (n:num) /\
            (m:num) = (r:num) + (p:num) EXP (n:num) * (y:num)) /\
       (!(q:num).
            (q:num) < (p:num) EXP (n:num)
            ==> (primepow:num->num->bool) (p:num) (q:num)
            ==> (?(r:num) (a:num) (b:num) (s:num).
                     (m:num) =
                     (r:num) +
                     (q:num) *
                     ((a:num) +
                      (p:num) * ((b:num) + (p:num) * (s:num))) /\
                     (r:num) < (q:num) /\
                     (a:num) < (p:num) /\
                     (b:num) < (p:num) /\
                     (R:num->num->bool) (a:num) (b:num))))
  ==> (?(n:num).
           (RELPOW:num->(num->num->bool)->num->num->bool) (n:num)
           (R:num->num->bool)
           (x:num)
           (y:num)) [12]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [SWAP_EXISTS_THM]),11;
  (?(m:num) (p:num) (n:num).
       (prime:num->bool) (p:num) /\
       (x:num) < (p:num) /\
       (y:num) < (p:num) /\
       (?(s:num). (m:num) = (x:num) + (p:num) * (s:num)) /\
       (?(r:num).
            (r:num) < (p:num) EXP (n:num) /\
            (m:num) = (r:num) + (p:num) EXP (n:num) * (y:num)) /\
       (!(q:num).
            (q:num) < (p:num) EXP (n:num)
            ==> (primepow:num->num->bool) (p:num) (q:num)
            ==> (?(r:num) (a:num) (b:num) (s:num).
                     (m:num) =
                     (r:num) +
                     (q:num) *
                     ((a:num) +
                      (p:num) * ((b:num) + (p:num) * (s:num))) /\
                     (r:num) < (q:num) /\
                     (a:num) < (p:num) /\
                     (b:num) < (p:num) /\
                     (R:num->num->bool) (a:num) (b:num))))
  ==> (?(n:num).
           (RELPOW:num->(num->num->bool)->num->num->bool) (n:num)
           (R:num->num->bool)
           (x:num)
           (y:num)) [13]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) LAND_CONV BINDER_CONV) [SWAP_EXISTS_THM]),12;
  (?(m:num) (p:num) (n:num) (Q:num).
       (Q:num) = (p:num) EXP (n:num) /\
       (prime:num->bool) (p:num) /\
       (x:num) < (p:num) /\
       (y:num) < (p:num) /\
       (?(s:num). (m:num) = (x:num) + (p:num) * (s:num)) /\
       (?(r:num).
            (r:num) < (Q:num) /\ (m:num) = (r:num) + (Q:num) * (y:num)) /\
       (!(q:num).
            (q:num) < (Q:num)
            ==> (primepow:num->num->bool) (p:num) (q:num)
            ==> (?(r:num) (a:num) (b:num) (s:num).
                     (m:num) =
                     (r:num) +
                     (q:num) *
                     ((a:num) +
                      (p:num) * ((b:num) + (p:num) * (s:num))) /\
                     (r:num) < (q:num) /\
                     (a:num) < (p:num) /\
                     (b:num) < (p:num) /\
                     (R:num->num->bool) (a:num) (b:num))))
  ==> (?(n:num).
           (RELPOW:num->(num->num->bool)->num->num->bool) (n:num)
           (R:num->num->bool)
           (x:num)
           (y:num)) [14]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [UNWIND_THM2]),13;
  (?(m:num) (p:num) (Q:num) (n:num).
       (Q:num) = (p:num) EXP (n:num) /\
       (prime:num->bool) (p:num) /\
       (x:num) < (p:num) /\
       (y:num) < (p:num) /\
       (?(s:num). (m:num) = (x:num) + (p:num) * (s:num)) /\
       (?(r:num).
            (r:num) < (Q:num) /\ (m:num) = (r:num) + (Q:num) * (y:num)) /\
       (!(q:num).
            (q:num) < (Q:num)
            ==> (primepow:num->num->bool) (p:num) (q:num)
            ==> (?(r:num) (a:num) (b:num) (s:num).
                     (m:num) =
                     (r:num) +
                     (q:num) *
                     ((a:num) +
                      (p:num) * ((b:num) + (p:num) * (s:num))) /\
                     (r:num) < (q:num) /\
                     (a:num) < (p:num) /\
                     (b:num) < (p:num) /\
                     (R:num->num->bool) (a:num) (b:num))))
  ==> (?(n:num).
           (RELPOW:num->(num->num->bool)->num->num->bool) (n:num)
           (R:num->num->bool)
           (x:num)
           (y:num)) [15] by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) ((o) LAND_CONV BINDER_CONV) BINDER_CONV)
  [SWAP_EXISTS_THM]),14;
  (?(m:num) (p:num) (Q:num).
       (?(n:num). (Q:num) = (p:num) EXP (n:num)) /\
       (prime:num->bool) (p:num) /\
       (x:num) < (p:num) /\
       (y:num) < (p:num) /\
       (?(s:num). (m:num) = (x:num) + (p:num) * (s:num)) /\
       (?(r:num).
            (r:num) < (Q:num) /\ (m:num) = (r:num) + (Q:num) * (y:num)) /\
       (!(q:num).
            (q:num) < (Q:num)
            ==> (primepow:num->num->bool) (p:num) (q:num)
            ==> (?(r:num) (a:num) (b:num) (s:num).
                     (m:num) =
                     (r:num) +
                     (q:num) *
                     ((a:num) +
                      (p:num) * ((b:num) + (p:num) * (s:num))) /\
                     (r:num) < (q:num) /\
                     (a:num) < (p:num) /\
                     (b:num) < (p:num) /\
                     (R:num->num->bool) (a:num) (b:num))))
  ==> (?(n:num).
           (RELPOW:num->(num->num->bool)->num->num->bool) (n:num)
           (R:num->num->bool)
           (x:num)
           (y:num)) [16]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) LAND_CONV (funpow 3 BINDER_CONV)) [LEFT_AND_EXISTS_THM]),15;
  (?(m:num) (p:num) (Q:num).
       (?(n:num). (Q:num) = (p:num) EXP (n:num)) /\
       (prime:num->bool) (p:num) /\
       (x:num) < (p:num) /\
       (y:num) < (p:num) /\
       (?(s:num). (m:num) = (x:num) + (p:num) * (s:num)) /\
       (?(r:num).
            (r:num) < (Q:num) /\ (m:num) = (r:num) + (Q:num) * (y:num)) /\
       (!(q:num).
            (q:num) < (Q:num)
            ==> (prime:num->bool) (p:num) /\
                (?(n:num). (q:num) = (p:num) EXP (n:num))
            ==> (?(r:num) (a:num) (b:num) (s:num).
                     (m:num) =
                     (r:num) +
                     (q:num) *
                     ((a:num) +
                      (p:num) * ((b:num) + (p:num) * (s:num))) /\
                     (r:num) < (q:num) /\
                     (a:num) < (p:num) /\
                     (b:num) < (p:num) /\
                     (R:num->num->bool) (a:num) (b:num))))
  ==> (?(n:num).
           (RELPOW:num->(num->num->bool)->num->num->bool) (n:num)
           (R:num->num->bool)
           (x:num)
           (y:num)) [17]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM primepow]),16;
  (?(m:num) (p:num) (Q:num).
       ((prime:num->bool) (p:num) /\
        (?(n:num). (Q:num) = (p:num) EXP (n:num))) /\
       (x:num) < (p:num) /\
       (y:num) < (p:num) /\
       (?(s:num). (m:num) = (x:num) + (p:num) * (s:num)) /\
       (?(r:num).
            (r:num) < (Q:num) /\ (m:num) = (r:num) + (Q:num) * (y:num)) /\
       (!(q:num).
            (q:num) < (Q:num)
            ==> (prime:num->bool) (p:num) /\
                (?(n:num). (q:num) = (p:num) EXP (n:num))
            ==> (?(r:num) (a:num) (b:num) (s:num).
                     (m:num) =
                     (r:num) +
                     (q:num) *
                     ((a:num) +
                      (p:num) * ((b:num) + (p:num) * (s:num))) /\
                     (r:num) < (q:num) /\
                     (a:num) < (p:num) /\
                     (b:num) < (p:num) /\
                     (R:num->num->bool) (a:num) (b:num))))
  ==> (?(n:num).
           (RELPOW:num->(num->num->bool)->num->num->bool) (n:num)
           (R:num->num->bool)
           (x:num)
           (y:num)) [18]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "(a /\\ b) /\\ c <=> b /\\ a /\\ c")]),17;
  (?(m:num) (p:num) (Q:num).
       (primepow:num->num->bool) (p:num) (Q:num) /\
       (x:num) < (p:num) /\
       (y:num) < (p:num) /\
       (?(s:num). (m:num) = (x:num) + (p:num) * (s:num)) /\
       (?(r:num).
            (r:num) < (Q:num) /\ (m:num) = (r:num) + (Q:num) * (y:num)) /\
       (!(q:num).
            (q:num) < (Q:num)
            ==> (primepow:num->num->bool) (p:num) (q:num)
            ==> (?(r:num) (a:num) (b:num) (s:num).
                     (m:num) =
                     (r:num) +
                     (q:num) *
                     ((a:num) +
                      (p:num) * ((b:num) + (p:num) * (s:num))) /\
                     (r:num) < (q:num) /\
                     (a:num) < (p:num) /\
                     (b:num) < (p:num) /\
                     (R:num->num->bool) (a:num) (b:num))))
  ==> (?(n:num).
           (RELPOW:num->(num->num->bool)->num->num->bool) (n:num)
           (R:num->num->bool)
           (x:num)
           (y:num)) [19]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [primepow]),18;
  (?(n:num).
       (RELPOW:num->(num->num->bool)->num->num->bool) (n:num)
       (R:num->num->bool)
       (x:num)
       (y:num)) =
  (?(m:num) (p:num) (Q:num).
       (primepow:num->num->bool) (p:num) (Q:num) /\
       (x:num) < (p:num) /\
       (y:num) < (p:num) /\
       (?(s:num). (m:num) = (x:num) + (p:num) * (s:num)) /\
       (?(r:num).
            (r:num) < (Q:num) /\ (m:num) = (r:num) + (Q:num) * (y:num)) /\
       (!(q:num).
            (q:num) < (Q:num)
            ==> (primepow:num->num->bool) (p:num) (q:num)
            ==> (?(r:num) (a:num) (b:num) (s:num).
                     (m:num) =
                     (r:num) +
                     (q:num) *
                     ((a:num) +
                      (p:num) * ((b:num) + (p:num) * (s:num))) /\
                     (r:num) < (q:num) /\
                     (a:num) < (p:num) /\
                     (b:num) < (p:num) /\
                     (R:num->num->bool) (a:num) (b:num)))) [20]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),10,19;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RTC_RELPOW]),20;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Partially automate actual definability in object language.                *)
(* ------------------------------------------------------------------------- *)

let arith_pair = new_definition
  `arith_pair s t = (s ++ t) ** (s ++ t) ++ s ++ Suc Z`;;

let ARITH_PAIR = Miz3_inline.prove
 (`!s t v. termval v (arith_pair s t) = NPAIR (termval v s) (termval v t)`,
  ("@binding:Arithmetic/definability.ml:304:4:ARITH_PAIR:0", {miz|!(s:term) (t:term) (v:num->num).
    (termval:(num->num)->term->num) (v:num->num)
    ((arith_pair:term->term->term) (s:term) (t:term)) =
    (NPAIR:num->num->num)
    ((termval:(num->num)->term->num) (v:num->num) (s:term))
    ((termval:(num->num)->term->num) (v:num->num) (t:term)) [1] by REWRITE_TAC [termval; arith_pair; NPAIR; EXP_2; ARITH_SUC];
|miz}));;

let FVT_PAIR = Miz3_inline.prove
 (`FVT(arith_pair s t) = FVT(s) UNION FVT(t)`,
  ("@binding:Arithmetic/definability.ml:308:4:FVT_PAIR:0", {miz|parameter s t be term;
(FVT:term->num->bool) ((arith_pair:term->term->term) (s:term) (t:term)) =
(FVT:term->num->bool) (s:term) UNION (FVT:term->num->bool) (t:term) [1]
proof
  (((FVT:term->num->bool) (s:term) UNION
    (FVT:term->num->bool) (t:term)) UNION
   (FVT:term->num->bool) (s:term) UNION
   (FVT:term->num->bool) (t:term)) UNION
  (FVT:term->num->bool) (s:term) UNION
  {} =
  (FVT:term->num->bool) (s:term) UNION (FVT:term->num->bool) (t:term) [2]
    by SET_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [arith_pair; FVT]),2;
|miz}));;

let OBJECTIFY =
  let is_add = is_binop `(+):num->num->num`
  and is_mul = is_binop `(*):num->num->num`
  and is_le = is_binop `(<=):num->num->bool`
  and is_lt = is_binop `(<):num->num->bool`
  and zero_tm = `0`
  and suc_tm = `SUC`
  and osuc_tm = `Suc`
  and oz_tm = `Z`
  and ov_tm = `V`
  and oadd_tm = `(++)`
  and omul_tm = `(**)`
  and oeq_tm = `(===)`
  and ole_tm = `(<<=)`
  and olt_tm = `(<<)`
  and oiff_tm = `(<->)`
  and oimp_tm = `(-->)`
  and oand_tm = `(&&)`
  and oor_tm = `(||)`
  and onot_tm = `Not`
  and oall_tm = `!!`
  and oex_tm = `??`
  and numeral_tm = `numeral`
  and assign_tm = `(|->):num->term->(num->term)->(num->term)`
  and term_ty = `:term`
  and form_ty = `:form`
  and num_ty = `:num`
  and formsubst_tm = `formsubst`
  and holdsv_tm = `holds v`
  and v_tm = `v:num->num` in
  let objectify1 fn op env tm = mk_comb(op,fn env (rand tm)) in
  let objectify2 fn op env tm =
    mk_comb(mk_comb(op,fn env (lhand tm)),fn env (rand tm)) in
  fun defs ->
    let defs' = [TERMVAL_NUMERAL; ARITH_PAIR] @ defs in
    let rec objectify_term env tm =
      if is_var tm then mk_comb(ov_tm,apply env tm)
      else if tm = zero_tm then oz_tm
      else if is_numeral tm then mk_comb(numeral_tm,tm)
      else if is_add tm then objectify2 objectify_term oadd_tm env tm
      else if is_mul tm then objectify2 objectify_term omul_tm env tm
      else if is_comb tm && rator tm = suc_tm
        then objectify1 objectify_term osuc_tm env tm
      else
        let f,args = strip_comb tm in
        let args' = map (objectify_term env) args in
        try let dth = find
              (fun th -> fst(strip_comb(rand(snd(strip_forall(concl th))))) = f)
              defs' in
            let l,r = dest_eq(snd(strip_forall(concl dth))) in
            list_mk_comb(fst(strip_comb(rand l)),args')
        with Failure _ ->
            let ty = itlist (mk_fun_ty o type_of) args' form_ty in
            let v = mk_var(fst(dest_var f),ty) in
            list_mk_comb(v,args') in
    let rec objectify_formula env fm =
      if is_forall fm then
        let x,bod = dest_forall fm in
        let n = mk_small_numeral
          (itlist (max o dest_small_numeral) (ran env) 0 + 1) in
        mk_comb(mk_comb(oall_tm,n),objectify_formula ((x |-> n) env) bod)
      else if is_exists fm then
        let x,bod = dest_exists fm in
        let n = mk_small_numeral
          (itlist (max o dest_small_numeral) (ran env) 0 + 1) in
        mk_comb(mk_comb(oex_tm,n),objectify_formula ((x |-> n) env) bod)
      else if is_iff fm then objectify2 objectify_formula oiff_tm env fm
      else if is_imp fm then objectify2 objectify_formula oimp_tm env fm
      else if is_conj fm then objectify2 objectify_formula oand_tm env fm
      else if is_disj fm then objectify2 objectify_formula oor_tm env fm
      else if is_neg fm then objectify1 objectify_formula onot_tm env fm
      else if is_le fm then objectify2 objectify_term ole_tm env fm
      else if is_lt fm then objectify2 objectify_term olt_tm env fm
      else if is_eq fm then objectify2 objectify_term oeq_tm env fm
      else objectify_term env fm in
   fun nam th ->
     let ptm,tm = dest_eq(snd(strip_forall(concl th))) in
     let vs = filter (fun v -> type_of v = num_ty) (snd(strip_comb ptm)) in
     let ns = 1--(length vs) in
     let env = itlist2 (fun v n -> v |-> mk_small_numeral n) vs ns undefined in
     let otm = objectify_formula env tm in
     let vs' = map (fun v -> mk_var(fst(dest_var v),term_ty)) vs in
     let stm = itlist2
       (fun v n a -> mk_comb(mk_comb(mk_comb(assign_tm,mk_small_numeral
         n),v),a))
       vs' ns ov_tm in
     let rside = mk_comb(mk_comb(formsubst_tm,stm),otm) in
     let vs'' = subtract (frees rside) vs' @ vs' in
     let lty = itlist (mk_fun_ty o type_of) vs'' (type_of rside) in
     let lside = list_mk_comb(mk_var(nam,lty),vs'') in
     let def = mk_eq(lside,rside) in
     let dth = new_definition def in
     let clside = lhs(snd(strip_forall(concl dth))) in
     let etm = mk_comb(holdsv_tm,clside) in
     let thm =
       (REWRITE_CONV ([dth; holds; HOLDS_FORMSUBST] @ defs') THENC
        REWRITE_CONV [termval; ARITH_EQ; o_THM; valmod] THENC
        GEN_REWRITE_CONV I [GSYM th]) etm in
     dth,DISCH_ALL (GENL (v_tm::vs') thm);;

(* ------------------------------------------------------------------------- *)
(* Some sort of common tactic for free variables.                            *)
(* ------------------------------------------------------------------------- *)

let FV_TAC ths =
  let ths' = ths @
   [FV; FORMSUBST_FV; FVT; TERMSUBST_FVT; IN_ELIM_THM;
    NOT_IN_EMPTY; IN_UNION; IN_DELETE; IN_SING]
  and tac =
     REWRITE_TAC[DISJ_ACI; TAUT `(a \/ b) /\ c <=> a /\ c \/ b /\ c`] THEN
     REWRITE_TAC[EXISTS_OR_THM; GSYM CONJ_ASSOC; UNWIND_THM2; ARITH_EQ] THEN
     REWRITE_TAC[valmod; ARITH_EQ; FVT] THEN REWRITE_TAC[DISJ_ACI] in
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  ASM_REWRITE_TAC ths' THEN tac THEN ASM_SIMP_TAC ths' THEN tac;;

(* ------------------------------------------------------------------------- *)
(* So do the formula-level stuff (more) automatically.                       *)
(* ------------------------------------------------------------------------- *)

let arith_divides,ARITH_DIVIDES =
  (let miz3_definition,_ = OBJECTIFY [] "arith_divides" divides_DELTA in (miz3_definition,(Miz3_inline.theorem "@binding:Arithmetic/definability.ml:431:18:ARITH_DIVIDES:0" {miz|forall v m n.
    holds v (arith_divides m n) <=> termval v m divides termval v n
proof
  let v be num->num;
  let m n be term;
qed by (CONV_TAC (LAND_CONV (REWRITE_CONV ([Miz3_import_facts.definition "arith_divides"; holds; HOLDS_FORMSUBST; TERMVAL_NUMERAL; ARITH_PAIR] @ ([])) THENC REWRITE_CONV [termval; ARITH_EQ; o_THM; valmod] THENC GEN_REWRITE_CONV I [GSYM (divides_DELTA)])) THEN REFL_TAC);
|miz})));;

let FV_DIVIDES = Miz3_inline.prove
 (`!s t. FV(arith_divides s t) = FVT(s) UNION FVT(t)`,
  ("@binding:Arithmetic/definability.ml:434:4:FV_DIVIDES:0", {miz|!(s:term) (t:term).
    (FV:form->num->bool)
    ((arith_divides:term->term->form) (s:term) (t:term)) =
    (FVT:term->num->bool) (s:term) UNION (FVT:term->num->bool) (t:term) [1] by FV_TAC [arith_divides];
|miz}));;

let arith_prime,ARITH_PRIME =
  (let miz3_definition,_ = OBJECTIFY [ARITH_DIVIDES] "arith_prime" prime_DELTA in (miz3_definition,(Miz3_inline.theorem "@binding:Arithmetic/definability.ml:438:16:ARITH_PRIME:0" {miz|forall v p. holds v (arith_prime p) <=> prime (termval v p)
proof
  let v be num->num;
  let p be term;
qed by (CONV_TAC (LAND_CONV (REWRITE_CONV ([Miz3_import_facts.definition "arith_prime"; holds; HOLDS_FORMSUBST; TERMVAL_NUMERAL; ARITH_PAIR] @ ([ARITH_DIVIDES])) THENC REWRITE_CONV [termval; ARITH_EQ; o_THM; valmod] THENC GEN_REWRITE_CONV I [GSYM (prime_DELTA)])) THEN REFL_TAC);
|miz})));;

let FV_PRIME = Miz3_inline.prove
 (`!t. FV(arith_prime t) = FVT(t)`,
  ("@binding:Arithmetic/definability.ml:441:4:FV_PRIME:0", {miz|!(t:term).
    (FV:form->num->bool) ((arith_prime:term->form) (t:term)) =
    (FVT:term->num->bool) (t:term) [1] by FV_TAC [arith_prime; FVT_NUMERAL; FV_DIVIDES];
|miz}));;

let arith_primepow,ARITH_PRIMEPOW =
  (let miz3_definition,_ = OBJECTIFY [ARITH_PRIME; ARITH_DIVIDES] "arith_primepow" primepow_DELTA in (miz3_definition,(Miz3_inline.theorem "@binding:Arithmetic/definability.ml:445:19:ARITH_PRIMEPOW:0" {miz|forall v p x.
    holds v (arith_primepow p x) <=>
    primepow (termval v p) (termval v x)
proof
  let v be num->num;
  let p x be term;
qed by (CONV_TAC (LAND_CONV (REWRITE_CONV ([Miz3_import_facts.definition "arith_primepow"; holds; HOLDS_FORMSUBST; TERMVAL_NUMERAL; ARITH_PAIR] @ ([ARITH_PRIME; ARITH_DIVIDES])) THENC REWRITE_CONV [termval; ARITH_EQ; o_THM; valmod] THENC GEN_REWRITE_CONV I [GSYM (primepow_DELTA)])) THEN REFL_TAC);
|miz})));;

let FV_PRIMEPOW = Miz3_inline.prove
 (`!s t. FV(arith_primepow s t) = FVT(s) UNION FVT(t)`,
  ("@binding:Arithmetic/definability.ml:448:4:FV_PRIMEPOW:0", {miz|!(s:term) (t:term).
    (FV:form->num->bool)
    ((arith_primepow:term->term->form) (s:term) (t:term)) =
    (FVT:term->num->bool) (s:term) UNION (FVT:term->num->bool) (t:term) [1] by FV_TAC [arith_primepow; FVT_NUMERAL; FV_DIVIDES; FV_PRIME];
|miz}));;

let arith_rtc,ARITH_RTC =
  (let miz3_definition,_ = OBJECTIFY
   [ARITH_PRIMEPOW;
    ASSUME `!v s t. holds v (R s t) <=> r (termval v s) (termval v t)`]
   "arith_rtc" RTC_SIGMA in (miz3_definition,(Miz3_inline.theorem "@binding:Arithmetic/definability.ml:452:14:ARITH_RTC:0" {miz|parameter R be term->term->form;
parameter r be num->num->bool;
(forall v s t. holds v (R s t) <=> r (termval v s) (termval v t))
==> (forall v x y.
         holds v (arith_rtc R x y) <=>
         RTC r (termval v x) (termval v y))
proof
  assume forall v s t. holds v (R s t) <=> r (termval v s) (termval v t) [hyp];
  let v be num->num;
  let x y be term;
qed by (CONV_TAC (LAND_CONV (REWRITE_CONV ([Miz3_import_facts.definition "arith_rtc"; holds; HOLDS_FORMSUBST; TERMVAL_NUMERAL; ARITH_PAIR] @ ([ARITH_PRIMEPOW;
ASSUME
  (parse_term "!v s t. holds v (R s t) <=> r (termval v s) (termval v t)")])) THENC REWRITE_CONV [termval; ARITH_EQ; o_THM; valmod] THENC GEN_REWRITE_CONV I [GSYM (RTC_SIGMA)])) THEN REFL_TAC), hyp;
|miz})));;

let FV_RTC = Miz3_inline.prove
 (`!R. (!s t. FV(R s t) = FVT(s) UNION FVT(t))
       ==> !s t. FV(arith_rtc R s t) = FVT(s) UNION FVT(t)`,
  ("@binding:Arithmetic/definability.ml:458:4:FV_RTC:0", {miz|!(R:term->term->form).
    (!(s:term) (t:term).
         (FV:form->num->bool) ((R:term->term->form) (s:term) (t:term)) =
         (FVT:term->num->bool) (s:term) UNION
         (FVT:term->num->bool) (t:term))
    ==> (!(s:term) (t:term).
             (FV:form->num->bool)
             ((arith_rtc:(term->term->form)->term->term->form)
              (R:term->term->form)
              (s:term)
             (t:term)) =
             (FVT:term->num->bool) (s:term) UNION
             (FVT:term->num->bool) (t:term)) [1] by FV_TAC [arith_rtc; FV_PRIMEPOW];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Automate RTC constructions, including parametrized ones.                  *)
(* ------------------------------------------------------------------------- *)

let OBJECTIFY_RTC =
  let pth = Miz3_inline.prove
   (`(!v x y. holds v (f x y) <=> f' (termval v x) (termval v y))
     ==> !g. (!n. g n = formsubst ((0 |-> n) V)
                                  (arith_rtc f (numeral 0)
                                               (arith_pair (V 0) (numeral 0))))
             ==> !v n. holds v (g n) <=> RTC f' 0 (NPAIR (termval v n) 0)`,
    ("@binding:Arithmetic/definability.ml:468:12:__miz3_local_20525:0", {miz|parameter f be term->term->form;
parameter f' be num->num->bool;
((((==>) :bool->bool->bool)
  (((!) :((num->num)->bool)->bool)
   (\(v :num->num).
    (((!) :(term->bool)->bool)
     (\(x :term).
      (((!) :(term->bool)->bool)
       (\(y :term).
        ((((=) :bool->bool->bool)
          (((holds :(num->num)->form->bool) (v :num->num))
           (((f :term->term->form) (x :term)) (y :term))))
         (((f' :num->num->bool)
           (((termval :(num->num)->term->num) (v :num->num)) (x :term)))
          (((termval :(num->num)->term->num) (v :num->num)) (y :term)))))))))))
 (((!) :((term->form)->bool)->bool)
  (\(g :term->form).
   ((((==>) :bool->bool->bool)
     (((!) :(term->bool)->bool)
      (\(n :term).
       ((((=) :form->form->bool) ((g :term->form) (n :term)))
        (((formsubst :(num->term)->form->form)
          (((((|->) :num->term->(num->term)->num->term)
             ((NUMERAL :num->num) (_0 :num))) (n :term))
           (V :num->term)))
         ((((arith_rtc :(term->term->form)->term->term->form)
            (f :term->term->form))
           ((numeral :num->term) ((NUMERAL :num->num) (_0 :num))))
          (((arith_pair :term->term->term)
            ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
           ((numeral :num->term) ((NUMERAL :num->num) (_0 :num))))))))))
    (((!) :((num->num)->bool)->bool)
     (\(v :num->num).
      (((!) :(term->bool)->bool)
       (\(n :term).
        ((((=) :bool->bool->bool)
          (((holds :(num->num)->form->bool) (v :num->num))
           ((g :term->form) (n :term))))
         ((((RTC :(num->num->bool)->num->num->bool)
            (f' :num->num->bool)) ((NUMERAL :num->num) (_0 :num)))
          (((NPAIR :num->num->num)
            (((termval :(num->num)->term->num) (v :num->num))
             (n :term))) ((NUMERAL :num->num) (_0 :num))))))))))))) [1]
proof
  ((((==>) :bool->bool->bool)
    (((!) :((num->num)->bool)->bool)
     (\(v :num->num).
      (((!) :(term->bool)->bool)
       (\(x :term).
        (((!) :(term->bool)->bool)
         (\(y :term).
          ((((=) :bool->bool->bool)
            (((holds :(num->num)->form->bool) (v :num->num))
             ((((arith_rtc :(term->term->form)->term->term->form)
                (f :term->term->form)) (x :term)) (y :term))))
           ((((RTC :(num->num->bool)->num->num->bool)
              (f' :num->num->bool))
             (((termval :(num->num)->term->num) (v :num->num))
              (x :term)))
            (((termval :(num->num)->term->num) (v :num->num))
             (y :term)))))))))))
   (((!) :((term->form)->bool)->bool)
    (\(g :term->form).
     ((((==>) :bool->bool->bool)
       (((!) :(term->bool)->bool)
        (\(n :term).
         ((((=) :form->form->bool) ((g :term->form) (n :term)))
          (((formsubst :(num->term)->form->form)
            (((((|->) :num->term->(num->term)->num->term)
               ((NUMERAL :num->num) (_0 :num))) (n :term))
             (V :num->term)))
           ((((arith_rtc :(term->term->form)->term->term->form)
              (f :term->term->form))
             ((numeral :num->term) ((NUMERAL :num->num) (_0 :num))))
            (((arith_pair :term->term->term)
              ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
             ((numeral :num->term) ((NUMERAL :num->num) (_0 :num))))))))))
      (((!) :((num->num)->bool)->bool)
       (\(v :num->num).
        (((!) :(term->bool)->bool)
         (\(n :term).
          ((((=) :bool->bool->bool)
            ((((RTC :(num->num->bool)->num->num->bool)
               (f' :num->num->bool))
              (((termval :(num->num)->term->num)
                ((((o) :(term->num)->(num->term)->num->num)
                  ((termval :(num->num)->term->num) (v :num->num)))
                 (((((|->) :num->term->(num->term)->num->term)
                    ((NUMERAL :num->num) (_0 :num))) (n :term))
                  (V :num->term))))
               ((numeral :num->term) ((NUMERAL :num->num) (_0 :num)))))
             (((termval :(num->num)->term->num)
               ((((o) :(term->num)->(num->term)->num->num)
                 ((termval :(num->num)->term->num) (v :num->num)))
                (((((|->) :num->term->(num->term)->num->term)
                   ((NUMERAL :num->num) (_0 :num))) (n :term))
                 (V :num->term))))
              (((arith_pair :term->term->term)
                ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
               ((numeral :num->term) ((NUMERAL :num->num) (_0 :num)))))))
           ((((RTC :(num->num->bool)->num->num->bool)
              (f' :num->num->bool)) ((NUMERAL :num->num) (_0 :num)))
            (((NPAIR :num->num->num)
              (((termval :(num->num)->term->num) (v :num->num))
               (n :term))) ((NUMERAL :num->num) (_0 :num))))))))))))) [2]
    by REWRITE_TAC [termval; o_DEF; ARITH_EQ; valmod; ARITH_PAIR; TERMVAL_NUMERAL];
  ((((==>) :bool->bool->bool)
    (((!) :((num->num)->bool)->bool)
     (\(v :num->num).
      (((!) :(term->bool)->bool)
       (\(x :term).
        (((!) :(term->bool)->bool)
         (\(y :term).
          ((((=) :bool->bool->bool)
            (((holds :(num->num)->form->bool) (v :num->num))
             ((((arith_rtc :(term->term->form)->term->term->form)
                (f :term->term->form)) (x :term)) (y :term))))
           ((((RTC :(num->num->bool)->num->num->bool)
              (f' :num->num->bool))
             (((termval :(num->num)->term->num) (v :num->num))
              (x :term)))
            (((termval :(num->num)->term->num) (v :num->num))
             (y :term)))))))))))
   (((!) :((term->form)->bool)->bool)
    (\(g :term->form).
     ((((==>) :bool->bool->bool)
       (((!) :(term->bool)->bool)
        (\(n :term).
         ((((=) :form->form->bool) ((g :term->form) (n :term)))
          (((formsubst :(num->term)->form->form)
            (((((|->) :num->term->(num->term)->num->term)
               ((NUMERAL :num->num) (_0 :num))) (n :term))
             (V :num->term)))
           ((((arith_rtc :(term->term->form)->term->term->form)
              (f :term->term->form))
             ((numeral :num->term) ((NUMERAL :num->num) (_0 :num))))
            (((arith_pair :term->term->term)
              ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
             ((numeral :num->term) ((NUMERAL :num->num) (_0 :num))))))))))
      (((!) :((num->num)->bool)->bool)
       (\(v :num->num).
        (((!) :(term->bool)->bool)
         (\(n :term).
          ((((=) :bool->bool->bool)
            (((holds :(num->num)->form->bool) (v :num->num))
             ((g :term->form) (n :term))))
           ((((RTC :(num->num->bool)->num->num->bool)
              (f' :num->num->bool)) ((NUMERAL :num->num) (_0 :num)))
            (((NPAIR :num->num->num)
              (((termval :(num->num)->term->num) (v :num->num))
               (n :term))) ((NUMERAL :num->num) (_0 :num))))))))))))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [HOLDS_FORMSUBST]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP ARITH_RTC))),3;
|miz})) in
  fun def nam th ->
    let th1 = MATCH_MP pth def in
    let v = fst(dest_forall(concl th1)) in
    let th2 = SPEC (mk_var(nam,type_of v)) th1 in
    let dth = new_definition (fst(dest_imp(concl th2))) in
    dth,ONCE_REWRITE_RULE[GSYM th] (MATCH_MP th2 dth);;

let RTCP = new_definition
  `RTCP R m x y <=> RTC (R m) x y`;;

let RTCP_SIGMA = (Miz3_inline.theorem "@binding:Arithmetic/definability.ml:487:4:RTCP_SIGMA:0" {miz|parameter x y m be num;
parameter R be num->num->num->bool;
(RTCP:(num->num->num->bool)->num->num->num->bool)
(R:num->num->num->bool)
(m:num)
(x:num)
(y:num) =
(?(m':num) (p:num) (Q:num).
     (primepow:num->num->bool) (p:num) (Q:num) /\
     (x:num) < (p:num) /\
     (y:num) < (p:num) /\
     (?(s:num). (m':num) = (x:num) + (p:num) * (s:num)) /\
     (?(r:num).
          (r:num) < (Q:num) /\ (m':num) = (r:num) + (Q:num) * (y:num)) /\
     (!(q:num).
          (q:num) < (Q:num)
          ==> (primepow:num->num->bool) (p:num) (q:num)
          ==> (?(r:num) (a:num) (b:num) (s:num).
                   (m':num) =
                   (r:num) +
                   (q:num) *
                   ((a:num) + (p:num) * ((b:num) + (p:num) * (s:num))) /\
                   (r:num) < (q:num) /\
                   (a:num) < (p:num) /\
                   (b:num) < (p:num) /\
                   (R:num->num->num->bool) (m:num) (a:num) (b:num)))) [1] by ACCEPT_TAC (REWRITE_RULE [GSYM RTCP]
  (INST
     [((parse_term "(R:num->num->num->bool) m"),
        (parse_term "R:num->num->bool"))] RTC_SIGMA));
|miz});;

let arith_rtcp,ARITH_RTCP =
  (let miz3_definition,_ = OBJECTIFY
   [ARITH_PRIMEPOW;
    ASSUME `!v m s t. holds v (R m s t) <=>
                   r (termval v m) (termval v s) (termval v t)`]
   "arith_rtcp" RTCP_SIGMA in (miz3_definition,(Miz3_inline.theorem "@binding:Arithmetic/definability.ml:490:15:ARITH_RTCP:0" {miz|parameter R be term->term->term->form;
parameter r be num->num->num->bool;
(forall v m s t.
     holds v (R m s t) <=> r (termval v m) (termval v s) (termval v t))
==> (forall v m x y.
         holds v (arith_rtcp R m x y) <=>
         RTCP r (termval v m) (termval v x) (termval v y))
proof
  assume forall v m s t.
      holds v (R m s t) <=> r (termval v m) (termval v s) (termval v t) [hyp];
  let v be num->num;
  let m x y be term;
qed by (CONV_TAC (LAND_CONV (REWRITE_CONV ([Miz3_import_facts.definition "arith_rtcp"; holds; HOLDS_FORMSUBST; TERMVAL_NUMERAL; ARITH_PAIR] @ ([ARITH_PRIMEPOW;
ASSUME
  (parse_term
     "!v m s t. holds v (R m s t) <=>\n                   r (termval v m) (termval v s) (termval v t)")])) THENC REWRITE_CONV [termval; ARITH_EQ; o_THM; valmod] THENC GEN_REWRITE_CONV I [GSYM (RTCP_SIGMA)])) THEN REFL_TAC), hyp;
|miz})));;

let ARITH_RTC_PARAMETRIZED = (Miz3_inline.theorem "@binding:Arithmetic/definability.ml:497:4:ARITH_RTC_PARAMETRIZED:0" {miz|parameter R be term->term->term->form;
parameter r be num->num->num->bool;
(!(v:num->num) (m:term) (s:term) (t:term).
     (holds:(num->num)->form->bool) (v:num->num)
     ((R:term->term->term->form) (m:term) (s:term) (t:term)) =
     (r:num->num->num->bool)
     ((termval:(num->num)->term->num) (v:num->num) (m:term))
     ((termval:(num->num)->term->num) (v:num->num) (s:term))
     ((termval:(num->num)->term->num) (v:num->num) (t:term)))
==> (!(v:num->num) (m:term) (x:term) (y:term).
         (holds:(num->num)->form->bool) (v:num->num)
         ((arith_rtcp:(term->term->term->form)->term->term->term->form)
          (R:term->term->term->form)
          (m:term)
          (x:term)
         (y:term)) =
         (RTC:(num->num->bool)->num->num->bool)
         ((r:num->num->num->bool)
         ((termval:(num->num)->term->num) (v:num->num) (m:term)))
         ((termval:(num->num)->term->num) (v:num->num) (x:term))
         ((termval:(num->num)->term->num) (v:num->num) (y:term))) [1] by ACCEPT_TAC (REWRITE_RULE [RTCP] ARITH_RTCP);
|miz});;

let FV_RTCP = Miz3_inline.prove
 (`!R. (!s t u. FV(R s t u) = FVT(s) UNION FVT(t) UNION FVT(u))
       ==> !s t u. FV(arith_rtcp R s t u) = FVT(s) UNION FVT(t) UNION FVT(u)`,
  ("@binding:Arithmetic/definability.ml:499:4:FV_RTCP:0", {miz|!(R:term->term->term->form).
    (!(s:term) (t:term) (u:term).
         (FV:form->num->bool)
         ((R:term->term->term->form) (s:term) (t:term) (u:term)) =
         (FVT:term->num->bool) (s:term) UNION
         (FVT:term->num->bool) (t:term) UNION
         (FVT:term->num->bool) (u:term))
    ==> (!(s:term) (t:term) (u:term).
             (FV:form->num->bool)
             ((arith_rtcp:(term->term->term->form)->term->term->term->form)
              (R:term->term->term->form)
              (s:term)
              (t:term)
             (u:term)) =
             (FVT:term->num->bool) (s:term) UNION
             (FVT:term->num->bool) (t:term) UNION
             (FVT:term->num->bool) (u:term)) [1] by FV_TAC [arith_rtcp; FV_PRIMEPOW];
|miz}));;

let OBJECTIFY_RTCP =
  let pth = Miz3_inline.prove
   (`(!v m x y. holds v (f m x y) <=>
                f' (termval v m) (termval v x) (termval v y))
     ==> !g. (!m n. g m n = formsubst ((1 |-> m) ((0 |-> n) V))
                                  (arith_rtcp f (V 1) (numeral 0)
                                               (arith_pair (V 0) (numeral 0))))
             ==> !v m n. holds v (g m n) <=>
                          RTC (f' (termval v m)) 0 (NPAIR (termval v n) 0)`,
    ("@binding:Arithmetic/definability.ml:505:12:__miz3_local_21979:0", {miz|parameter f be term->term->term->form;
parameter f' be num->num->num->bool;
((((==>) :bool->bool->bool)
  (((!) :((num->num)->bool)->bool)
   (\(v :num->num).
    (((!) :(term->bool)->bool)
     (\(m :term).
      (((!) :(term->bool)->bool)
       (\(x :term).
        (((!) :(term->bool)->bool)
         (\(y :term).
          ((((=) :bool->bool->bool)
            (((holds :(num->num)->form->bool) (v :num->num))
             ((((f :term->term->term->form) (m :term)) (x :term))
              (y :term))))
           ((((f' :num->num->num->bool)
              (((termval :(num->num)->term->num) (v :num->num))
               (m :term)))
             (((termval :(num->num)->term->num) (v :num->num))
              (x :term)))
            (((termval :(num->num)->term->num) (v :num->num))
             (y :term)))))))))))))
 (((!) :((term->term->form)->bool)->bool)
  (\(g :term->term->form).
   ((((==>) :bool->bool->bool)
     (((!) :(term->bool)->bool)
      (\(m :term).
       (((!) :(term->bool)->bool)
        (\(n :term).
         ((((=) :form->form->bool)
           (((g :term->term->form) (m :term)) (n :term)))
          (((formsubst :(num->term)->form->form)
            (((((|->) :num->term->(num->term)->num->term)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              (m :term))
             (((((|->) :num->term->(num->term)->num->term)
                ((NUMERAL :num->num) (_0 :num))) (n :term))
              (V :num->term))))
           (((((arith_rtcp :(term->term->term->form)->term->term->term->form)
               (f :term->term->term->form))
              ((V :num->term)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
             ((numeral :num->term) ((NUMERAL :num->num) (_0 :num))))
            (((arith_pair :term->term->term)
              ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
             ((numeral :num->term) ((NUMERAL :num->num) (_0 :num))))))))))))
    (((!) :((num->num)->bool)->bool)
     (\(v :num->num).
      (((!) :(term->bool)->bool)
       (\(m :term).
        (((!) :(term->bool)->bool)
         (\(n :term).
          ((((=) :bool->bool->bool)
            (((holds :(num->num)->form->bool) (v :num->num))
             (((g :term->term->form) (m :term)) (n :term))))
           ((((RTC :(num->num->bool)->num->num->bool)
              ((f' :num->num->num->bool)
               (((termval :(num->num)->term->num) (v :num->num))
                (m :term)))) ((NUMERAL :num->num) (_0 :num)))
            (((NPAIR :num->num->num)
              (((termval :(num->num)->term->num) (v :num->num))
               (n :term))) ((NUMERAL :num->num) (_0 :num))))))))))))))) [1]
proof
  ((((==>) :bool->bool->bool)
    (((!) :((num->num)->bool)->bool)
     (\(v :num->num).
      (((!) :(term->bool)->bool)
       (\(m :term).
        (((!) :(term->bool)->bool)
         (\(x :term).
          (((!) :(term->bool)->bool)
           (\(y :term).
            ((((=) :bool->bool->bool)
              (((holds :(num->num)->form->bool) (v :num->num))
               (((((arith_rtcp :(term->term->term->form)->term->term->term->form)
                   (f :term->term->term->form)) (m :term)) (x :term))
                (y :term))))
             ((((RTC :(num->num->bool)->num->num->bool)
                ((f' :num->num->num->bool)
                 (((termval :(num->num)->term->num) (v :num->num))
                  (m :term))))
               (((termval :(num->num)->term->num) (v :num->num))
                (x :term)))
              (((termval :(num->num)->term->num) (v :num->num))
               (y :term)))))))))))))
   (((!) :((term->term->form)->bool)->bool)
    (\(g :term->term->form).
     ((((==>) :bool->bool->bool)
       (((!) :(term->bool)->bool)
        (\(m :term).
         (((!) :(term->bool)->bool)
          (\(n :term).
           ((((=) :form->form->bool)
             (((g :term->term->form) (m :term)) (n :term)))
            (((formsubst :(num->term)->form->form)
              (((((|->) :num->term->(num->term)->num->term)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                (m :term))
               (((((|->) :num->term->(num->term)->num->term)
                  ((NUMERAL :num->num) (_0 :num))) (n :term))
                (V :num->term))))
             (((((arith_rtcp :(term->term->term->form)->term->term->term->form)
                 (f :term->term->term->form))
                ((V :num->term)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
               ((numeral :num->term) ((NUMERAL :num->num) (_0 :num))))
              (((arith_pair :term->term->term)
                ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
               ((numeral :num->term) ((NUMERAL :num->num) (_0 :num))))))))))))
      (((!) :((num->num)->bool)->bool)
       (\(v :num->num).
        (((!) :(term->bool)->bool)
         (\(m :term).
          (((!) :(term->bool)->bool)
           (\(n :term).
            ((((=) :bool->bool->bool)
              ((((RTC :(num->num->bool)->num->num->bool)
                 ((f' :num->num->num->bool)
                  (((termval :(num->num)->term->num)
                    ((((o) :(term->num)->(num->term)->num->num)
                      ((termval :(num->num)->term->num) (v :num->num)))
                     (((((|->) :num->term->(num->term)->num->term)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (m :term))
                      (((((|->) :num->term->(num->term)->num->term)
                         ((NUMERAL :num->num) (_0 :num))) (n :term))
                       (V :num->term)))))
                   ((V :num->term)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                (((termval :(num->num)->term->num)
                  ((((o) :(term->num)->(num->term)->num->num)
                    ((termval :(num->num)->term->num) (v :num->num)))
                   (((((|->) :num->term->(num->term)->num->term)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (m :term))
                    (((((|->) :num->term->(num->term)->num->term)
                       ((NUMERAL :num->num) (_0 :num))) (n :term))
                     (V :num->term)))))
                 ((numeral :num->term) ((NUMERAL :num->num) (_0 :num)))))
               (((termval :(num->num)->term->num)
                 ((((o) :(term->num)->(num->term)->num->num)
                   ((termval :(num->num)->term->num) (v :num->num)))
                  (((((|->) :num->term->(num->term)->num->term)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    (m :term))
                   (((((|->) :num->term->(num->term)->num->term)
                      ((NUMERAL :num->num) (_0 :num))) (n :term))
                    (V :num->term)))))
                (((arith_pair :term->term->term)
                  ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
                 ((numeral :num->term) ((NUMERAL :num->num) (_0 :num)))))))
             ((((RTC :(num->num->bool)->num->num->bool)
                ((f' :num->num->num->bool)
                 (((termval :(num->num)->term->num) (v :num->num))
                  (m :term)))) ((NUMERAL :num->num) (_0 :num)))
              (((NPAIR :num->num->num)
                (((termval :(num->num)->term->num) (v :num->num))
                 (n :term))) ((NUMERAL :num->num) (_0 :num))))))))))))))) [2]
    by REWRITE_TAC [termval; o_DEF; ARITH_EQ; valmod; ARITH_PAIR; TERMVAL_NUMERAL];
  ((((==>) :bool->bool->bool)
    (((!) :((num->num)->bool)->bool)
     (\(v :num->num).
      (((!) :(term->bool)->bool)
       (\(m :term).
        (((!) :(term->bool)->bool)
         (\(x :term).
          (((!) :(term->bool)->bool)
           (\(y :term).
            ((((=) :bool->bool->bool)
              (((holds :(num->num)->form->bool) (v :num->num))
               (((((arith_rtcp :(term->term->term->form)->term->term->term->form)
                   (f :term->term->term->form)) (m :term)) (x :term))
                (y :term))))
             ((((RTC :(num->num->bool)->num->num->bool)
                ((f' :num->num->num->bool)
                 (((termval :(num->num)->term->num) (v :num->num))
                  (m :term))))
               (((termval :(num->num)->term->num) (v :num->num))
                (x :term)))
              (((termval :(num->num)->term->num) (v :num->num))
               (y :term)))))))))))))
   (((!) :((term->term->form)->bool)->bool)
    (\(g :term->term->form).
     ((((==>) :bool->bool->bool)
       (((!) :(term->bool)->bool)
        (\(m :term).
         (((!) :(term->bool)->bool)
          (\(n :term).
           ((((=) :form->form->bool)
             (((g :term->term->form) (m :term)) (n :term)))
            (((formsubst :(num->term)->form->form)
              (((((|->) :num->term->(num->term)->num->term)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                (m :term))
               (((((|->) :num->term->(num->term)->num->term)
                  ((NUMERAL :num->num) (_0 :num))) (n :term))
                (V :num->term))))
             (((((arith_rtcp :(term->term->term->form)->term->term->term->form)
                 (f :term->term->term->form))
                ((V :num->term)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
               ((numeral :num->term) ((NUMERAL :num->num) (_0 :num))))
              (((arith_pair :term->term->term)
                ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
               ((numeral :num->term) ((NUMERAL :num->num) (_0 :num))))))))))))
      (((!) :((num->num)->bool)->bool)
       (\(v :num->num).
        (((!) :(term->bool)->bool)
         (\(m :term).
          (((!) :(term->bool)->bool)
           (\(n :term).
            ((((=) :bool->bool->bool)
              (((holds :(num->num)->form->bool) (v :num->num))
               (((g :term->term->form) (m :term)) (n :term))))
             ((((RTC :(num->num->bool)->num->num->bool)
                ((f' :num->num->num->bool)
                 (((termval :(num->num)->term->num) (v :num->num))
                  (m :term)))) ((NUMERAL :num->num) (_0 :num)))
              (((NPAIR :num->num->num)
                (((termval :(num->num)->term->num) (v :num->num))
                 (n :term))) ((NUMERAL :num->num) (_0 :num))))))))))))))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [HOLDS_FORMSUBST]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP ARITH_RTC_PARAMETRIZED))),3;
|miz})) in
  fun def nam th ->
    let th1 = MATCH_MP pth def in
    let v = fst(dest_forall(concl th1)) in
    let th2 = SPEC (mk_var(nam,type_of v)) th1 in
    let dth = new_definition (fst(dest_imp(concl th2))) in
    dth,ONCE_REWRITE_RULE[GSYM th] (MATCH_MP th2 dth);;

(* ------------------------------------------------------------------------- *)
(* Generic result about primitive recursion.                                 *)
(* ------------------------------------------------------------------------- *)

let PRIMREC_SIGMA = Miz3_inline.prove
 (`(fn 0 = e) /\
   (!n. fn (SUC n) = f (fn n) n)
   ==> !x y. RTC (\x y. ?n r. (x = NPAIR n r) /\ (y = NPAIR (SUC n) (f r n)))
                 (NPAIR 0 e) (NPAIR x y) <=>
             (fn(x) = y)`,
  ("@binding:Arithmetic/definability.ml:528:4:PRIMREC_SIGMA:0", {miz|parameter f be num->num->num;
parameter e be num;
parameter fn be num->num;
(fn:num->num) 0 = (e:num) /\
(!(n:num).
     (fn:num->num) ((SUC:num->num) (n:num)) =
     (f:num->num->num) ((fn:num->num) (n:num)) (n:num))
==> (!(x:num) (y:num).
         (RTC:(num->num->bool)->num->num->bool)
         (\(x:num) (y:num).
              ?(n:num) (r:num).
                  (x:num) = (NPAIR:num->num->num) (n:num) (r:num) /\
                  (y:num) =
                  (NPAIR:num->num->num) ((SUC:num->num) (n:num))
                  ((f:num->num->num) (r:num) (n:num)))
         ((NPAIR:num->num->num) 0 (e:num))
         ((NPAIR:num->num->num) (x:num) (y:num)) =
         (fn:num->num) (x:num) =
         (y:num)) [1]
proof
  (!(n:num).
       (fn:num->num) ((SUC:num->num) (n:num)) =
       (f:num->num->num) ((fn:num->num) (n:num)) (n:num))
  ==> (fn:num->num) 0 = (e:num)
  ==> (!(x:num) (y:num).
           (RTC:(num->num->bool)->num->num->bool)
           (\(x:num) (y:num).
                ?(n:num) (r:num).
                    (x:num) = (NPAIR:num->num->num) (n:num) (r:num) /\
                    (y:num) =
                    (NPAIR:num->num->num) ((SUC:num->num) (n:num))
                    ((f:num->num->num) (r:num) (n:num)))
           ((NPAIR:num->num->num) 0 (e:num))
           ((NPAIR:num->num->num) (x:num) (y:num)) =
           (fn:num->num) (x:num) =
           (y:num)) [2]
  proof
    assume !(n:num).
               (fn:num->num) ((SUC:num->num) (n:num)) =
               (f:num->num->num) ((fn:num->num) (n:num)) (n:num) [3];
    assume (fn:num->num) 0 = (e:num) [4];
    !(y:num).
        ((NPAIR:num->num->num) 0 (e:num) =
         (NPAIR:num->num->num) 0 (y:num) \/
         (?(y':num).
              (RTC:(num->num->bool)->num->num->bool)
              (\(x:num) (y:num).
                   ?(n:num) (r:num).
                       (x:num) = (NPAIR:num->num->num) (n:num) (r:num) /\
                       (y:num) =
                       (NPAIR:num->num->num) ((SUC:num->num) (n:num))
                       ((f:num->num->num) (r:num) (n:num)))
              ((NPAIR:num->num->num) 0 (e:num))
              (y':num) /\
              (\(x:num) (y:num).
                   ?(n:num) (r:num).
                       (x:num) = (NPAIR:num->num->num) (n:num) (r:num) /\
                       (y:num) =
                       (NPAIR:num->num->num) ((SUC:num->num) (n:num))
                       ((f:num->num->num) (r:num) (n:num)))
              (y':num)
              ((NPAIR:num->num->num) 0 (y:num)))) =
        (fn:num->num) 0 =
        (y:num) [5]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [NPAIR_INJ; NOT_SUC])),4,3;
    !(y:num).
        (RTC:(num->num->bool)->num->num->bool)
        (\(x:num) (y:num).
             ?(n:num) (r:num).
                 (x:num) = (NPAIR:num->num->num) (n:num) (r:num) /\
                 (y:num) =
                 (NPAIR:num->num->num) ((SUC:num->num) (n:num))
                 ((f:num->num->num) (r:num) (n:num)))
        ((NPAIR:num->num->num) 0 (e:num))
        ((NPAIR:num->num->num) 0 (y:num)) =
        (fn:num->num) 0 =
        (y:num) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [RTC_CASES_L]),4,3,5;
    !(x:num).
        (!(y:num).
             (RTC:(num->num->bool)->num->num->bool)
             (\(x:num) (y:num).
                  ?(n:num) (r:num).
                      (x:num) = (NPAIR:num->num->num) (n:num) (r:num) /\
                      (y:num) =
                      (NPAIR:num->num->num) ((SUC:num->num) (n:num))
                      ((f:num->num->num) (r:num) (n:num)))
             ((NPAIR:num->num->num) 0 (e:num))
             ((NPAIR:num->num->num) (x:num) (y:num)) =
             (fn:num->num) (x:num) =
             (y:num))
        ==> (!(y:num).
                 (RTC:(num->num->bool)->num->num->bool)
                 (\(x:num) (y:num).
                      ?(n:num) (r:num).
                          (x:num) =
                          (NPAIR:num->num->num) (n:num) (r:num) /\
                          (y:num) =
                          (NPAIR:num->num->num)
                          ((SUC:num->num) (n:num))
                          ((f:num->num->num) (r:num) (n:num)))
                 ((NPAIR:num->num->num) 0 (e:num))
                 ((NPAIR:num->num->num) ((SUC:num->num) (x:num))
                 (y:num)) =
                 (fn:num->num) ((SUC:num->num) (x:num)) =
                 (y:num)) [7]
    proof
      let x be num;
      assume !(y:num).
                 (RTC:(num->num->bool)->num->num->bool)
                 (\(x:num) (y:num).
                      ?(n:num) (r:num).
                          (x:num) =
                          (NPAIR:num->num->num) (n:num) (r:num) /\
                          (y:num) =
                          (NPAIR:num->num->num)
                          ((SUC:num->num) (n:num))
                          ((f:num->num->num) (r:num) (n:num)))
                 ((NPAIR:num->num->num) 0 (e:num))
                 ((NPAIR:num->num->num) (x:num) (y:num)) =
                 (fn:num->num) (x:num) =
                 (y:num) [8];
      !(y:num).
          (?(y':num) (n:num) (r:num).
               (RTC:(num->num->bool)->num->num->bool)
               (\(x:num) (y:num).
                    ?(n:num) (r:num).
                        (x:num) = (NPAIR:num->num->num) (n:num) (r:num) /\
                        (y:num) =
                        (NPAIR:num->num->num) ((SUC:num->num) (n:num))
                        ((f:num->num->num) (r:num) (n:num)))
               ((NPAIR:num->num->num) 0 (e:num))
               (y':num) /\
               (y':num) = (NPAIR:num->num->num) (n:num) (r:num) /\
               (x:num) = (n:num) /\
               (y:num) = (f:num->num->num) (r:num) (n:num)) =
          (f:num->num->num) ((fn:num->num) (x:num)) (x:num) =
          (y:num) [9]
      proof
        let y be num;
        (?(n:num) (r:num).
             (RTC:(num->num->bool)->num->num->bool)
             (\(x:num) (y:num).
                  ?(n:num) (r:num).
                      (x:num) = (NPAIR:num->num->num) (n:num) (r:num) /\
                      (y:num) =
                      (NPAIR:num->num->num) ((SUC:num->num) (n:num))
                      ((f:num->num->num) (r:num) (n:num)))
             ((NPAIR:num->num->num) 0 (e:num))
             ((NPAIR:num->num->num) (n:num) (r:num)) /\
             (x:num) = (n:num) /\
             (y:num) = (f:num->num->num) (r:num) (n:num)) =
        (f:num->num->num) ((fn:num->num) (x:num)) (x:num) =
        (y:num) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),4,3,8;
        (?(n:num) (r:num) (y':num).
             (y':num) = (NPAIR:num->num->num) (n:num) (r:num) /\
             (RTC:(num->num->bool)->num->num->bool)
             (\(x:num) (y:num).
                  ?(n:num) (r:num).
                      (x:num) = (NPAIR:num->num->num) (n:num) (r:num) /\
                      (y:num) =
                      (NPAIR:num->num->num) ((SUC:num->num) (n:num))
                      ((f:num->num->num) (r:num) (n:num)))
             ((NPAIR:num->num->num) 0 (e:num))
             (y':num) /\
             (x:num) = (n:num) /\
             (y:num) = (f:num->num->num) (r:num) (n:num)) =
        (f:num->num->num) ((fn:num->num) (x:num)) (x:num) =
        (y:num) [11]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [UNWIND_THM2]),4,3,8,10;
        (?(n:num) (r:num) (y':num).
             (RTC:(num->num->bool)->num->num->bool)
             (\(x:num) (y:num).
                  ?(n:num) (r:num).
                      (x:num) = (NPAIR:num->num->num) (n:num) (r:num) /\
                      (y:num) =
                      (NPAIR:num->num->num) ((SUC:num->num) (n:num))
                      ((f:num->num->num) (r:num) (n:num)))
             ((NPAIR:num->num->num) 0 (e:num))
             (y':num) /\
             (y':num) = (NPAIR:num->num->num) (n:num) (r:num) /\
             (x:num) = (n:num) /\
             (y:num) = (f:num->num->num) (r:num) (n:num)) =
        (f:num->num->num) ((fn:num->num) (x:num)) (x:num) =
        (y:num) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "a /\\ b /\\ c <=> b /\\ a /\\ c")]),4,3,8,11;
        (?(n:num) (y':num) (r:num).
             (RTC:(num->num->bool)->num->num->bool)
             (\(x:num) (y:num).
                  ?(n:num) (r:num).
                      (x:num) = (NPAIR:num->num->num) (n:num) (r:num) /\
                      (y:num) =
                      (NPAIR:num->num->num) ((SUC:num->num) (n:num))
                      ((f:num->num->num) (r:num) (n:num)))
             ((NPAIR:num->num->num) 0 (e:num))
             (y':num) /\
             (y':num) = (NPAIR:num->num->num) (n:num) (r:num) /\
             (x:num) = (n:num) /\
             (y:num) = (f:num->num->num) (r:num) (n:num)) =
        (f:num->num->num) ((fn:num->num) (x:num)) (x:num) =
        (y:num) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV BINDER_CONV) [SWAP_EXISTS_THM]),4,3,8,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [SWAP_EXISTS_THM]),4,3,8,13;
      !(y:num).
          (?(y':num).
               (RTC:(num->num->bool)->num->num->bool)
               (\(x:num) (y:num).
                    ?(n:num) (r:num).
                        (x:num) = (NPAIR:num->num->num) (n:num) (r:num) /\
                        (y:num) =
                        (NPAIR:num->num->num) ((SUC:num->num) (n:num))
                        ((f:num->num->num) (r:num) (n:num)))
               ((NPAIR:num->num->num) 0 (e:num))
               (y':num) /\
               (?(n:num) (r:num).
                    (y':num) = (NPAIR:num->num->num) (n:num) (r:num) /\
                    (SUC:num->num) (x:num) = (SUC:num->num) (n:num) /\
                    (y:num) = (f:num->num->num) (r:num) (n:num))) =
          (f:num->num->num) ((fn:num->num) (x:num)) (x:num) =
          (y:num) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SUC_INJ; RIGHT_AND_EXISTS_THM]),4,3,8,9;
      !(y:num).
          ((NPAIR:num->num->num) 0 (e:num) =
           (NPAIR:num->num->num) ((SUC:num->num) (x:num)) (y:num) \/
           (?(y':num).
                (RTC:(num->num->bool)->num->num->bool)
                (\(x:num) (y:num).
                     ?(n:num) (r:num).
                         (x:num) =
                         (NPAIR:num->num->num) (n:num) (r:num) /\
                         (y:num) =
                         (NPAIR:num->num->num) ((SUC:num->num) (n:num))
                         ((f:num->num->num) (r:num) (n:num)))
                ((NPAIR:num->num->num) 0 (e:num))
                (y':num) /\
                (\(x:num) (y:num).
                     ?(n:num) (r:num).
                         (x:num) =
                         (NPAIR:num->num->num) (n:num) (r:num) /\
                         (y:num) =
                         (NPAIR:num->num->num) ((SUC:num->num) (n:num))
                         ((f:num->num->num) (r:num) (n:num)))
                (y':num)
                ((NPAIR:num->num->num) ((SUC:num->num) (x:num))
                (y:num)))) =
          (fn:num->num) ((SUC:num->num) (x:num)) =
          (y:num) [15]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [NPAIR_INJ; NOT_SUC])),4,3,8,14;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [RTC_CASES_L]),4,3,8,15;
  qed by MIZ3_HOL_BRANCHES [""; ""] 2 (INDUCT_TAC),4,3,6,7;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

let arith_primrecstep = new_definition
 `arith_primrecstep R s t =
        (formsubst ((0 |-> s) ((1 |-> t) V))
                  (?? 2 (?? 3 (?? 4
                  (V 0 === arith_pair (V 2) (V 3) &&
                   V 1 === arith_pair (Suc(V 2)) (V 4) &&
                   R (V 3) (V 2) (V 4))))))`;;

let ARITH_PRIMRECSTEP = Miz3_inline.prove
 (`(!v x y z. holds v (R x y z) <=>
              (f (termval v x) (termval v y) = termval v z))
    ==> !v s t. holds v (arith_primrecstep R s t) <=>
                ?n r. (termval v s = NPAIR n r) /\
                      (termval v t = NPAIR (SUC n) (f r n))`,
  ("@binding:Arithmetic/definability.ml:550:4:ARITH_PRIMRECSTEP:0", {miz|parameter R be term->term->term->form;
parameter f be num->num->num;
(!(v:num->num) (x:term) (y:term) (z:term).
     (holds:(num->num)->form->bool) (v:num->num)
     ((R:term->term->term->form) (x:term) (y:term) (z:term)) =
     (f:num->num->num)
     ((termval:(num->num)->term->num) (v:num->num) (x:term))
     ((termval:(num->num)->term->num) (v:num->num) (y:term)) =
     (termval:(num->num)->term->num) (v:num->num) (z:term))
==> (!(v:num->num) (s:term) (t:term).
         (holds:(num->num)->form->bool) (v:num->num)
         ((arith_primrecstep:(term->term->term->form)->term->term->form)
          (R:term->term->term->form)
          (s:term)
         (t:term)) =
         (?(n:num) (r:num).
              (termval:(num->num)->term->num) (v:num->num) (s:term) =
              (NPAIR:num->num->num) (n:num) (r:num) /\
              (termval:(num->num)->term->num) (v:num->num) (t:term) =
              (NPAIR:num->num->num) ((SUC:num->num) (n:num))
              ((f:num->num->num) (r:num) (n:num)))) [1]
proof
  assume !(v:num->num) (x:term) (y:term) (z:term).
             (holds:(num->num)->form->bool) (v:num->num)
             ((R:term->term->term->form) (x:term) (y:term) (z:term)) =
             (f:num->num->num)
             ((termval:(num->num)->term->num) (v:num->num) (x:term))
             ((termval:(num->num)->term->num) (v:num->num) (y:term)) =
             (termval:(num->num)->term->num) (v:num->num) (z:term) [2];
  !(v:num->num) (s:term) (t:term).
      (?(a:num) (a':num) (a'':num).
           (termval:(num->num)->term->num) (v:num->num) (s:term) =
           (NPAIR:num->num->num) (a:num) (a':num) /\
           (termval:(num->num)->term->num) (v:num->num) (t:term) =
           (NPAIR:num->num->num) ((SUC:num->num) (a:num)) (a'':num) /\
           (f:num->num->num) (a':num) (a:num) = (a'':num)) =
      (?(n:num) (r:num).
           (termval:(num->num)->term->num) (v:num->num) (s:term) =
           (NPAIR:num->num->num) (n:num) (r:num) /\
           (termval:(num->num)->term->num) (v:num->num) (t:term) =
           (NPAIR:num->num->num) ((SUC:num->num) (n:num))
           ((f:num->num->num) (r:num) (n:num))) [3]
    by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),2;
  (((!) :((num->num)->bool)->bool)
   (\(v :num->num).
    (((!) :(term->bool)->bool)
     (\(s :term).
      (((!) :(term->bool)->bool)
       (\(t :term).
        ((((=) :bool->bool->bool)
          (((?) :(num->bool)->bool)
           (\(a :num).
            (((?) :(num->bool)->bool)
             (\(a' :num).
              (((?) :(num->bool)->bool)
               (\(a'' :num).
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    (((termval :(num->num)->term->num)
                      (((((|->) :num->num->(num->num)->num->num)
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        (a'' :num))
                       (((((|->) :num->num->(num->num)->num->num)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num)
                            ((BIT1 :num->num) (_0 :num))))) (a' :num))
                        (((((|->) :num->num->(num->num)->num->num)
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num))))) (a :num))
                         ((((o) :(term->num)->(num->term)->num->num)
                           ((termval :(num->num)->term->num)
                            (v :num->num)))
                          (((((|->) :num->term->(num->term)->num->term)
                             ((NUMERAL :num->num) (_0 :num)))
                            (s :term))
                           (((((|->) :num->term->(num->term)->num->term)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))
                             (t :term)) (V :num->term))))))))
                     ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))
                   (((termval :(num->num)->term->num)
                     (((((|->) :num->num->(num->num)->num->num)
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num) (_0 :num)))))) (a'' :num))
                      (((((|->) :num->num->(num->num)->num->num)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num)
                           ((BIT1 :num->num) (_0 :num))))) (a' :num))
                       (((((|->) :num->num->(num->num)->num->num)
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))) (a :num))
                        ((((o) :(term->num)->(num->term)->num->num)
                          ((termval :(num->num)->term->num)
                           (v :num->num)))
                         (((((|->) :num->term->(num->term)->num->term)
                            ((NUMERAL :num->num) (_0 :num))) (s :term))
                          (((((|->) :num->term->(num->term)->num->term)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))) (t :term))
                           (V :num->term))))))))
                    (((arith_pair :term->term->term)
                      ((V :num->term)
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     ((V :num->term)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     (((termval :(num->num)->term->num)
                       (((((|->) :num->num->(num->num)->num->num)
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         (a'' :num))
                        (((((|->) :num->num->(num->num)->num->num)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num)
                             ((BIT1 :num->num) (_0 :num))))) (a' :num))
                         (((((|->) :num->num->(num->num)->num->num)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))) (a :num))
                          ((((o) :(term->num)->(num->term)->num->num)
                            ((termval :(num->num)->term->num)
                             (v :num->num)))
                           (((((|->) :num->term->(num->term)->num->term)
                              ((NUMERAL :num->num) (_0 :num)))
                             (s :term))
                            (((((|->) :num->term->(num->term)->num->term)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))
                              (t :term)) (V :num->term))))))))
                      ((V :num->term)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))
                    (((termval :(num->num)->term->num)
                      (((((|->) :num->num->(num->num)->num->num)
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        (a'' :num))
                       (((((|->) :num->num->(num->num)->num->num)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num)
                            ((BIT1 :num->num) (_0 :num))))) (a' :num))
                        (((((|->) :num->num->(num->num)->num->num)
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num))))) (a :num))
                         ((((o) :(term->num)->(num->term)->num->num)
                           ((termval :(num->num)->term->num)
                            (v :num->num)))
                          (((((|->) :num->term->(num->term)->num->term)
                             ((NUMERAL :num->num) (_0 :num)))
                            (s :term))
                           (((((|->) :num->term->(num->term)->num->term)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))
                             (t :term)) (V :num->term))))))))
                     (((arith_pair :term->term->term)
                       ((Suc :term->term)
                        ((V :num->term)
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num) (_0 :num)))))))
                      ((V :num->term)
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num))))))))))
                  ((((=) :num->num->bool)
                    (((f :num->num->num)
                      (((termval :(num->num)->term->num)
                        (((((|->) :num->num->(num->num)->num->num)
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          (a'' :num))
                         (((((|->) :num->num->(num->num)->num->num)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num)
                              ((BIT1 :num->num) (_0 :num)))))
                           (a' :num))
                          (((((|->) :num->num->(num->num)->num->num)
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num)))))
                            (a :num))
                           ((((o) :(term->num)->(num->term)->num->num)
                             ((termval :(num->num)->term->num)
                              (v :num->num)))
                            (((((|->) :num->term->(num->term)->num->term)
                               ((NUMERAL :num->num) (_0 :num)))
                              (s :term))
                             (((((|->) :num->term->(num->term)->num->term)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))
                               (t :term)) (V :num->term))))))))
                       ((V :num->term)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num)
                          ((BIT1 :num->num) (_0 :num)))))))
                     (((termval :(num->num)->term->num)
                       (((((|->) :num->num->(num->num)->num->num)
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         (a'' :num))
                        (((((|->) :num->num->(num->num)->num->num)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num)
                             ((BIT1 :num->num) (_0 :num))))) (a' :num))
                         (((((|->) :num->num->(num->num)->num->num)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))) (a :num))
                          ((((o) :(term->num)->(num->term)->num->num)
                            ((termval :(num->num)->term->num)
                             (v :num->num)))
                           (((((|->) :num->term->(num->term)->num->term)
                              ((NUMERAL :num->num) (_0 :num)))
                             (s :term))
                            (((((|->) :num->term->(num->term)->num->term)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))
                              (t :term)) (V :num->term))))))))
                      ((V :num->term)
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                   (((termval :(num->num)->term->num)
                     (((((|->) :num->num->(num->num)->num->num)
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num) (_0 :num)))))) (a'' :num))
                      (((((|->) :num->num->(num->num)->num->num)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num)
                           ((BIT1 :num->num) (_0 :num))))) (a' :num))
                       (((((|->) :num->num->(num->num)->num->num)
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))) (a :num))
                        ((((o) :(term->num)->(num->term)->num->num)
                          ((termval :(num->num)->term->num)
                           (v :num->num)))
                         (((((|->) :num->term->(num->term)->num->term)
                            ((NUMERAL :num->num) (_0 :num))) (s :term))
                          (((((|->) :num->term->(num->term)->num->term)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))) (t :term))
                           (V :num->term))))))))
                    ((V :num->term)
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))))))))))
         (((?) :(num->bool)->bool)
          (\(n :num).
           (((?) :(num->bool)->bool)
            (\(r :num).
             ((((/\) :bool->bool->bool)
               ((((=) :num->num->bool)
                 (((termval :(num->num)->term->num) (v :num->num))
                  (s :term)))
                (((NPAIR :num->num->num) (n :num)) (r :num))))
              ((((=) :num->num->bool)
                (((termval :(num->num)->term->num) (v :num->num))
                 (t :term)))
               (((NPAIR :num->num->num) ((SUC :num->num) (n :num)))
                (((f :num->num->num) (r :num)) (n :num)))))))))))))))) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [termval; valmod; o_DEF; ARITH_EQ; ARITH_PAIR]),2,3;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [arith_primrecstep; holds; HOLDS_FORMSUBST]),2,4;
|miz}));;

let FV_PRIMRECSTEP = Miz3_inline.prove
 (`!R. (!s t u. FV(R s t u) SUBSET (FVT(s) UNION FVT(t) UNION FVT(u)))
       ==> !s t. FV(arith_primrecstep R s t) = FVT(s) UNION FVT(t)`,
  ("@binding:Arithmetic/definability.ml:561:4:FV_PRIMRECSTEP:0", {miz|!(R:term->term->term->form).
    (!(s:term) (t:term) (u:term).
         (FV:form->num->bool)
         ((R:term->term->term->form) (s:term) (t:term) (u:term)) SUBSET
         (FVT:term->num->bool) (s:term) UNION
         (FVT:term->num->bool) (t:term) UNION
         (FVT:term->num->bool) (u:term))
    ==> (!(s:term) (t:term).
             (FV:form->num->bool)
             ((arith_primrecstep:(term->term->term->form)->term->term->form)
              (R:term->term->term->form)
              (s:term)
             (t:term)) =
             (FVT:term->num->bool) (s:term) UNION
             (FVT:term->num->bool) (t:term)) [1]
proof
  !(R:term->term->term->form) (s:term) (t:term).
      (!(s:term) (t:term) (u:term) (x:num).
           (x:num) IN
           (FV:form->num->bool)
           ((R:term->term->term->form) (s:term) (t:term) (u:term))
           ==> (x:num) IN (FVT:term->num->bool) (s:term) \/
               (x:num) IN (FVT:term->num->bool) (t:term) \/
               (x:num) IN (FVT:term->num->bool) (u:term))
      ==> (!(x:num).
               ((?(y:num).
                     (y:num) IN
                     (FV:form->num->bool)
                     ((R:term->term->term->form) ((V:num->term) 3)
                      ((V:num->term) 2)
                     ((V:num->term) 4)) /\
                     ~((y:num) = 4) /\
                     ~((y:num) = 3) /\
                     ~((y:num) = 2) /\
                     (x:num) IN
                     (FVT:term->num->bool)
                     (if (y:num) = 0
                      then (s:term)
                      else if (y:num) = 1
                           then (t:term)
                           else (V:num->term) (y:num))) \/
                (x:num) IN (FVT:term->num->bool) (s:term) \/
                (x:num) IN (FVT:term->num->bool) (t:term)) =
               ((x:num) IN (FVT:term->num->bool) (s:term) \/
                (x:num) IN (FVT:term->num->bool) (t:term))) [2]
  proof
    let R be term->term->term->form;
    let s t be term;
    assume !(s:term) (t:term) (u:term) (x:num).
               (x:num) IN
               (FV:form->num->bool)
               ((R:term->term->term->form) (s:term) (t:term) (u:term))
               ==> (x:num) IN (FVT:term->num->bool) (s:term) \/
                   (x:num) IN (FVT:term->num->bool) (t:term) \/
                   (x:num) IN (FVT:term->num->bool) (u:term) [3];
    !(x:num).
        ((?(y:num).
              (y:num) IN
              (FV:form->num->bool)
              ((R:term->term->term->form) ((V:num->term) 3)
               ((V:num->term) 2)
              ((V:num->term) 4)) /\
              ~((y:num) = 4) /\
              ~((y:num) = 3) /\
              ~((y:num) = 2) /\
              (x:num) IN
              (FVT:term->num->bool)
              (if (y:num) = 0
               then (s:term)
               else if (y:num) = 1
                    then (t:term)
                    else (V:num->term) (y:num))) \/
         (x:num) IN (FVT:term->num->bool) (s:term) \/
         (x:num) IN (FVT:term->num->bool) (t:term)) =
        ((x:num) IN (FVT:term->num->bool) (s:term) \/
         (x:num) IN (FVT:term->num->bool) (t:term)) [4]
    proof
      let x be num;
      !(y:num).
          ~((y:num) = 4) /\
          ~((y:num) = 3) /\
          ~((y:num) = 2) /\
          (x:num) IN
          (FVT:term->num->bool)
          (if (y:num) = 0
           then (s:term)
           else if (y:num) = 1 then (t:term) else (V:num->term) (y:num))
          ==> (y:num) IN (FVT:term->num->bool) ((V:num->term) 3) \/
              (y:num) IN (FVT:term->num->bool) ((V:num->term) 2) \/
              (y:num) IN (FVT:term->num->bool) ((V:num->term) 4)
          ==> (F:bool) [5]
      proof
        let y be num;
        assume ~((y:num) = 4) /\
               ~((y:num) = 3) /\
               ~((y:num) = 2) /\
               (x:num) IN
               (FVT:term->num->bool)
               (if (y:num) = 0
                then (s:term)
                else if (y:num) = 1
                     then (t:term)
                     else (V:num->term) (y:num)) [6];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [FVT; IN_SING]),3,6;
      ~(?(y:num).
            (y:num) IN
            (FV:form->num->bool)
            ((R:term->term->term->form) ((V:num->term) 3)
             ((V:num->term) 2)
            ((V:num->term) 4)) /\
            ~((y:num) = 4) /\
            ~((y:num) = 3) /\
            ~((y:num) = 2) /\
            (x:num) IN
            (FVT:term->num->bool)
            (if (y:num) = 0
             then (s:term)
             else if (y:num) = 1
                  then (t:term)
                  else (V:num->term) (y:num))) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CHOOSE_THEN (CONJUNCTS_THEN2 (ANTE_RES_THEN MP_TAC) ASSUME_TAC))),3,5;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (TAUT (parse_term "~a ==> (a \\/ b <=> b)"))),3,7;
  qed by MIZ3_HOL_BRANCHES [""] 1 (GEN_TAC),3,4;
  !(R:term->term->term->form).
      (!(s:term) (t:term) (u:term) (x:num).
           (x:num) IN
           (FV:form->num->bool)
           ((R:term->term->term->form) (s:term) (t:term) (u:term))
           ==> (x:num) IN (FVT:term->num->bool) (s:term) \/
               (x:num) IN (FVT:term->num->bool) (t:term) \/
               (x:num) IN (FVT:term->num->bool) (u:term))
      ==> (!(s:term) (t:term).
               (FV:form->num->bool)
               ((arith_primrecstep:(term->term->term->form)->term->term->form)
                (R:term->term->term->form)
                (s:term)
               (t:term)) =
               (FVT:term->num->bool) (s:term) UNION
               (FVT:term->num->bool) (t:term)) [8]
    by MIZ3_HOL_BRANCHES [] 1 (FV_TAC [arith_primrecstep; FVT_PAIR]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUBSET; IN_UNION]),8;
|miz}));;

let arith_primrec = new_definition
  `arith_primrec R c s t =
        arith_rtc (arith_primrecstep R)
            (arith_pair Z c) (arith_pair s t)`;;

let ARITH_PRIMREC = Miz3_inline.prove
 (`!fn e f R c.
        (fn 0 = e) /\ (!n. fn (SUC n) = f (fn n) n) /\
        (!v. termval v c = e) /\
                  (!v x y z. holds v (R x y z) <=>
                             (f (termval v x) (termval v y) = termval v z))
                  ==> !v s t. holds v (arith_primrec R c s t) <=>
                               (fn(termval v s) = termval v t)`,
  ("@binding:Arithmetic/definability.ml:575:4:ARITH_PRIMREC:0", {miz|!(fn:num->num) (e:num) (f:num->num->num) (R:term->term->term->form) 
    (c:term).
    (fn:num->num) 0 = (e:num) /\
    (!(n:num).
         (fn:num->num) ((SUC:num->num) (n:num)) =
         (f:num->num->num) ((fn:num->num) (n:num)) (n:num)) /\
    (!(v:num->num).
         (termval:(num->num)->term->num) (v:num->num) (c:term) =
         (e:num)) /\
    (!(v:num->num) (x:term) (y:term) (z:term).
         (holds:(num->num)->form->bool) (v:num->num)
         ((R:term->term->term->form) (x:term) (y:term) (z:term)) =
         (f:num->num->num)
         ((termval:(num->num)->term->num) (v:num->num) (x:term))
         ((termval:(num->num)->term->num) (v:num->num) (y:term)) =
         (termval:(num->num)->term->num) (v:num->num) (z:term))
    ==> (!(v:num->num) (s:term) (t:term).
             (holds:(num->num)->form->bool) (v:num->num)
             ((arith_primrec:(term->term->term->form)->term->term->term->form)
              (R:term->term->term->form)
              (c:term)
              (s:term)
             (t:term)) =
             (fn:num->num)
             ((termval:(num->num)->term->num) (v:num->num) (s:term)) =
             (termval:(num->num)->term->num) (v:num->num) (t:term)) [1]
proof
  !(f:num->num->num) (e:num) (R:term->term->term->form) 
      (c:term) (s:term) (t:term) (fn:num->num) (v:num->num).
      (!(v:num->num) (x:term) (y:term) (z:term).
           (holds:(num->num)->form->bool) (v:num->num)
           ((R:term->term->term->form) (x:term) (y:term) (z:term)) =
           (f:num->num->num)
           ((termval:(num->num)->term->num) (v:num->num) (x:term))
           ((termval:(num->num)->term->num) (v:num->num) (y:term)) =
           (termval:(num->num)->term->num) (v:num->num) (z:term))
      ==> (!(v:num->num).
               (termval:(num->num)->term->num) (v:num->num) (c:term) =
               (e:num))
      ==> (!(n:num).
               (fn:num->num) ((SUC:num->num) (n:num)) =
               (f:num->num->num) ((fn:num->num) (n:num)) (n:num))
      ==> (fn:num->num) 0 = (e:num)
      ==> (holds:(num->num)->form->bool) (v:num->num)
          ((arith_primrec:(term->term->term->form)->term->term->term->form)
           (R:term->term->term->form)
           (c:term)
           (s:term)
          (t:term)) =
          (fn:num->num)
          ((termval:(num->num)->term->num) (v:num->num) (s:term)) =
          (termval:(num->num)->term->num) (v:num->num) (t:term) [2]
  proof
    let f be num->num->num;
    let e be num;
    let R be term->term->term->form;
    let c s t be term;
    let fn v be num->num;
    assume !(v:num->num) (x:term) (y:term) (z:term).
               (holds:(num->num)->form->bool) (v:num->num)
               ((R:term->term->term->form) (x:term) (y:term) (z:term)) =
               (f:num->num->num)
               ((termval:(num->num)->term->num) (v:num->num) (x:term))
               ((termval:(num->num)->term->num) (v:num->num) (y:term)) =
               (termval:(num->num)->term->num) (v:num->num) (z:term) [3];
    assume !(v:num->num).
               (termval:(num->num)->term->num) (v:num->num) (c:term) =
               (e:num) [4];
    assume !(n:num).
               (fn:num->num) ((SUC:num->num) (n:num)) =
               (f:num->num->num) ((fn:num->num) (n:num)) (n:num) [5];
    assume (fn:num->num) 0 = (e:num) [6];
    (!(v:num->num) (x:term) (y:term).
         (holds:(num->num)->form->bool) (v:num->num)
         ((arith_rtc:(term->term->form)->term->term->form)
          ((arith_primrecstep:(term->term->term->form)->term->term->form)
          (R:term->term->term->form))
          (x:term)
         (y:term)) =
         (RTC:(num->num->bool)->num->num->bool)
         (\(_206133:num) (_206134:num).
              ?(n:num) (r:num).
                  (_206133:num) = (NPAIR:num->num->num) (n:num) (r:num) /\
                  (_206134:num) =
                  (NPAIR:num->num->num) ((SUC:num->num) (n:num))
                  ((f:num->num->num) (r:num) (n:num)))
         ((termval:(num->num)->term->num) (v:num->num) (x:term))
         ((termval:(num->num)->term->num) (v:num->num) (y:term)))
    ==> (RTC:(num->num->bool)->num->num->bool)
        (\(_206133:num) (_206134:num).
             ?(n:num) (r:num).
                 (_206133:num) = (NPAIR:num->num->num) (n:num) (r:num) /\
                 (_206134:num) =
                 (NPAIR:num->num->num) ((SUC:num->num) (n:num))
                 ((f:num->num->num) (r:num) (n:num)))
        ((NPAIR:num->num->num) 0
        ((termval:(num->num)->term->num) (v:num->num) (c:term)))
        ((NPAIR:num->num->num)
         ((termval:(num->num)->term->num) (v:num->num) (s:term))
        ((termval:(num->num)->term->num) (v:num->num) (t:term))) =
        (fn:num->num)
        ((termval:(num->num)->term->num) (v:num->num) (s:term)) =
        (termval:(num->num)->term->num) (v:num->num) (t:term) [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [PRIMREC_SIGMA]),6,5,4,3;
    (!(v:num->num) (x:term) (y:term).
         (holds:(num->num)->form->bool) (v:num->num)
         ((arith_rtc:(term->term->form)->term->term->form)
          ((arith_primrecstep:(term->term->term->form)->term->term->form)
          (R:term->term->term->form))
          (x:term)
         (y:term)) =
         (RTC:(num->num->bool)->num->num->bool)
         (\(_206133:num) (_206134:num).
              ?(n:num) (r:num).
                  (_206133:num) = (NPAIR:num->num->num) (n:num) (r:num) /\
                  (_206134:num) =
                  (NPAIR:num->num->num) ((SUC:num->num) (n:num))
                  ((f:num->num->num) (r:num) (n:num)))
         ((termval:(num->num)->term->num) (v:num->num) (x:term))
         ((termval:(num->num)->term->num) (v:num->num) (y:term)))
    ==> (holds:(num->num)->form->bool) (v:num->num)
        ((arith_primrec:(term->term->term->form)->term->term->term->form)
         (R:term->term->term->form)
         (c:term)
         (s:term)
        (t:term)) =
        (fn:num->num)
        ((termval:(num->num)->term->num) (v:num->num) (s:term)) =
        (termval:(num->num)->term->num) (v:num->num) (t:term) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [arith_primrec; ARITH_PAIR; termval]),6,5,4,3,7;
    (!(v:num->num) (x:term) (y:term).
         (holds:(num->num)->form->bool) (v:num->num)
         ((arith_rtc:(term->term->form)->term->term->form)
          (\(s:term) (t:term).
               (arith_primrecstep:(term->term->term->form)->term->term->form)
               (R:term->term->term->form)
               (s:term)
               (t:term))
          (x:term)
         (y:term)) =
         (RTC:(num->num->bool)->num->num->bool)
         (\(_206133:num) (_206134:num).
              ?(n:num) (r:num).
                  (_206133:num) = (NPAIR:num->num->num) (n:num) (r:num) /\
                  (_206134:num) =
                  (NPAIR:num->num->num) ((SUC:num->num) (n:num))
                  ((f:num->num->num) (r:num) (n:num)))
         ((termval:(num->num)->term->num) (v:num->num) (x:term))
         ((termval:(num->num)->term->num) (v:num->num) (y:term)))
    ==> (holds:(num->num)->form->bool) (v:num->num)
        ((arith_primrec:(term->term->term->form)->term->term->term->form)
         (R:term->term->term->form)
         (c:term)
         (s:term)
        (t:term)) =
        (fn:num->num)
        ((termval:(num->num)->term->num) (v:num->num) (s:term)) =
        (termval:(num->num)->term->num) (v:num->num) (t:term) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (CONV_TAC (TOP_DEPTH_CONV ETA_CONV)),6,5,4,3,8;
    (!(v:num->num) (s:term) (t:term).
         (holds:(num->num)->form->bool) (v:num->num)
         ((arith_primrecstep:(term->term->term->form)->term->term->form)
          (R:term->term->term->form)
          (s:term)
         (t:term)) =
         (?(n:num) (r:num).
              (termval:(num->num)->term->num) (v:num->num) (s:term) =
              (NPAIR:num->num->num) (n:num) (r:num) /\
              (termval:(num->num)->term->num) (v:num->num) (t:term) =
              (NPAIR:num->num->num) ((SUC:num->num) (n:num))
              ((f:num->num->num) (r:num) (n:num))))
    ==> (holds:(num->num)->form->bool) (v:num->num)
        ((arith_primrec:(term->term->term->form)->term->term->term->form)
         (R:term->term->term->form)
         (c:term)
         (s:term)
        (t:term)) =
        (fn:num->num)
        ((termval:(num->num)->term->num) (v:num->num) (s:term)) =
        (termval:(num->num)->term->num) (v:num->num) (t:term) [10]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP ARITH_RTC))),6,5,4,3,9;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP ARITH_PRIMRECSTEP))),6,5,4,3,10;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let FV_PRIMREC = Miz3_inline.prove
 (`!R c. (FVT c = {}) /\
         (!s t u. FV(R s t u) SUBSET (FVT(s) UNION FVT(t) UNION FVT(u)))
         ==> !s t. FV(arith_primrec R c s t) = FVT(s) UNION FVT(t)`,
  ("@binding:Arithmetic/definability.ml:590:4:FV_PRIMREC:0", {miz|!(R:term->term->term->form) (c:term).
    (FVT:term->num->bool) (c:term) = {} /\
    (!(s:term) (t:term) (u:term).
         (FV:form->num->bool)
         ((R:term->term->term->form) (s:term) (t:term) (u:term)) SUBSET
         (FVT:term->num->bool) (s:term) UNION
         (FVT:term->num->bool) (t:term) UNION
         (FVT:term->num->bool) (u:term))
    ==> (!(s:term) (t:term).
             (FV:form->num->bool)
             ((arith_primrec:(term->term->term->form)->term->term->term->form)
              (R:term->term->term->form)
              (c:term)
              (s:term)
             (t:term)) =
             (FVT:term->num->bool) (s:term) UNION
             (FVT:term->num->bool) (t:term)) [1]
proof
  let R be term->term->term->form;
  let c be term;
  (FVT:term->num->bool) (c:term) = {} /\
  (!(s:term) (t:term) (u:term).
       (FV:form->num->bool)
       ((R:term->term->term->form) (s:term) (t:term) (u:term)) SUBSET
       (FVT:term->num->bool) (s:term) UNION
       (FVT:term->num->bool) (t:term) UNION
       (FVT:term->num->bool) (u:term))
  ==> (!(s:term) (t:term).
           (FV:form->num->bool)
           ((arith_primrec:(term->term->term->form)->term->term->term->form)
            (R:term->term->term->form)
            (c:term)
            (s:term)
           (t:term)) =
           (FVT:term->num->bool) (s:term) UNION
           (FVT:term->num->bool) (t:term)) [2]
  proof
    assume (FVT:term->num->bool) (c:term) = {} /\
           (!(s:term) (t:term) (u:term).
                (FV:form->num->bool)
                ((R:term->term->term->form) (s:term) (t:term) (u:term)) SUBSET
                (FVT:term->num->bool) (s:term) UNION
                (FVT:term->num->bool) (t:term) UNION
                (FVT:term->num->bool) (u:term)) [3];
    !(s:term) (t:term).
        (FV:form->num->bool)
        ((arith_rtc:(term->term->form)->term->term->form)
         ((arith_primrecstep:(term->term->term->form)->term->term->form)
         (R:term->term->term->form))
         ((arith_pair:term->term->term) (Z:term) (c:term))
        ((arith_pair:term->term->term) (s:term) (t:term))) =
        (FVT:term->num->bool) (s:term) UNION
        (FVT:term->num->bool) (t:term) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [FV_RTC; FVT_PAIR; FV_PRIMRECSTEP; UNION_EMPTY; UNION_ACI; FVT]),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [arith_primrec]),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz}));;

(* ========================================================================= *)
(* Definition of "bitsize", how many bits are needed for a natural number.   *)
(* ========================================================================= *)

let bitsize = new_definition
 `bitsize n = minimal i. n < 2 EXP i`;;

let BITSIZE_0 = Miz3_inline.prove
 (`bitsize 0 = 0`,
  ("@binding:Library/bitsize.ml:8:4:BITSIZE_0:0", {miz|(bitsize:num->num) 0 = 0 [1]
proof
  (\(i:num). 0 < 2 EXP (i:num)) 0 /\
  (!(m:num). (m:num) < 0 ==> ~(\(i:num). 0 < 2 EXP (i:num)) (m:num)) [2]
    by ARITH_TAC;
  (minimal (i:num). 0 < 2 EXP (i:num)) = 0 [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MINIMAL_UNIQUE),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [bitsize]),3;
|miz}));;

let BITSIZE_POW2 = Miz3_inline.prove
 (`!k. bitsize (2 EXP k) = k + 1`,
  ("@binding:Library/bitsize.ml:12:4:BITSIZE_POW2:0", {miz|!(k:num). (bitsize:num->num) (2 EXP (k:num)) = (k:num) + 1 [1]
proof
  let k be num;
  (\(i:num).
       2 <= 2 /\ (k:num) < (i:num) \/
       2 = 0 /\ ~((k:num) = 0) /\ (i:num) = 0)
  ((k:num) + 1) /\
  (!(m:num).
       (m:num) < (k:num) + 1
       ==> ~(\(i:num).
                 2 <= 2 /\ (k:num) < (i:num) \/
                 2 = 0 /\ ~((k:num) = 0) /\ (i:num) = 0)
            (m:num)) [2] by ARITH_TAC;
  (minimal (i:num).
       2 <= 2 /\ (k:num) < (i:num) \/
       2 = 0 /\ ~((k:num) = 0) /\ (i:num) = 0) =
  (k:num) + 1 [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MINIMAL_UNIQUE),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [bitsize; LT_EXP]),3;
|miz}));;

let BITSIZE_1 = Miz3_inline.prove
 (`bitsize 1 = 1`,
  ("@binding:Library/bitsize.ml:17:4:BITSIZE_1:0", {miz|(bitsize:num->num) 1 = 1 [1]
proof
  (bitsize:num->num) (2 EXP 0) = 0 + 1 ==> (bitsize:num->num) 1 = 1 [2]
    by CONV_TAC NUM_REDUCE_CONV;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPEC (parse_term "0") BITSIZE_POW2)),2;
|miz}));;

let BITSIZE_2 = Miz3_inline.prove
 (`bitsize 2 = 2`,
  ("@binding:Library/bitsize.ml:21:4:BITSIZE_2:0", {miz|(bitsize:num->num) 2 = 2 [1]
proof
  (bitsize:num->num) (2 EXP 1) = 1 + 1 ==> (bitsize:num->num) 2 = 2 [2]
    by CONV_TAC NUM_REDUCE_CONV;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPEC (parse_term "1") BITSIZE_POW2)),2;
|miz}));;

let BITSIZE_LE = Miz3_inline.prove
 (`!n k. bitsize n <= k <=> n < 2 EXP k`,
  ("@binding:Library/bitsize.ml:25:4:BITSIZE_LE:0", {miz|!(n:num) (k:num).
    ((bitsize:num->num) (n:num) <= (k:num)) = ((n:num) < 2 EXP (k:num)) [1]
proof
  let n k be num;
  !(i:num).
      (i:num) <= (k:num)
      ==> (n:num) < 2 EXP (i:num)
      ==> (n:num) < 2 EXP (k:num) [2]
  proof
    let i be num;
    assume (i:num) <= (k:num) [3];
    2 EXP (i:num) <= 2 EXP (k:num) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [LE_EXP; ARITH_EQ]),3;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] LTE_TRANS)),3,4;
  (?(i:num). (i:num) <= (k:num) /\ (n:num) < 2 EXP (i:num))
  ==> (n:num) < 2 EXP (k:num) [5]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "i:num") (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),2;
  (n:num) < 2 EXP (k:num)
  ==> (?(i:num). (i:num) <= (k:num) /\ (n:num) < 2 EXP (i:num)) [6]
    by MESON_TAC [LE_REFL];
  (?(i:num). (i:num) <= (k:num) /\ (n:num) < 2 EXP (i:num)) =
  ((n:num) < 2 EXP (k:num)) [7] by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),5,6;
  ((minimal (i:num). (n:num) < 2 EXP (i:num)) <= (k:num)) =
  ((n:num) < 2 EXP (k:num)) [8]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [MINIMAL_LE; MESON [LT_POW2_REFL] (parse_term "?i. n < 2 EXP i")]),7;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [bitsize]),8;
|miz}));;

let BITSIZE = Miz3_inline.prove
 (`!n. n < 2 EXP bitsize n`,
  ("@binding:Library/bitsize.ml:34:4:BITSIZE:0", {miz|!(n:num). (n:num) < 2 EXP (bitsize:num->num) (n:num) [1] by REWRITE_TAC [GSYM BITSIZE_LE; LE_REFL];
|miz}));;

let BITSIZE_UNIQUE = Miz3_inline.prove
 (`!n k. bitsize n = k <=> n < 2 EXP k /\ !j. j < k ==> 2 EXP j <= n`,
  ("@binding:Library/bitsize.ml:38:4:BITSIZE_UNIQUE:0", {miz|!(n:num) (k:num).
    ((bitsize:num->num) (n:num) = (k:num)) =
    ((n:num) < 2 EXP (k:num) /\
     (!(j:num). (j:num) < (k:num) ==> 2 EXP (j:num) <= (n:num))) [1]
proof
  !(n:num) (k:num).
      ((bitsize:num->num) (n:num) = (k:num)) =
      (~((k:num) < (bitsize:num->num) (n:num)) /\
       (!(j:num).
            (j:num) < (k:num) ==> (j:num) < (bitsize:num->num) (n:num))) [2]
    by MESON_TAC [LT_ANTISYM; LT_CASES; LT_TRANS];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM NOT_LT; GSYM BITSIZE_LE]),2;
|miz}));;

let BITSIZE_UNIQUE_ALT = Miz3_inline.prove
 (`!n k. bitsize n = k <=> !j. n < 2 EXP j <=> k <= j`,
  ("@binding:Library/bitsize.ml:43:4:BITSIZE_UNIQUE_ALT:0", {miz|!(n:num) (k:num).
    ((bitsize:num->num) (n:num) = (k:num)) =
    (!(j:num). ((n:num) < 2 EXP (j:num)) = ((k:num) <= (j:num))) [1]
proof
  !(n:num) (k:num).
      ((n:num) < 2 EXP (k:num) /\
       (!(j:num). (j:num) < (k:num) ==> 2 EXP (j:num) <= (n:num))) =
      (!(j:num). ((n:num) < 2 EXP (j:num)) = ((k:num) <= (j:num))) [2]
    by MESON_TAC
  [NOT_LE; LE_EXP; ARITH_RULE (parse_term "~(2 = 0)"); LE_TRANS; LE_ANTISYM];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [BITSIZE_UNIQUE]),2;
|miz}));;

let BITSIZE_EQ_0 = Miz3_inline.prove
 (`!n. bitsize n = 0 <=> n = 0`,
  ("@binding:Library/bitsize.ml:48:4:BITSIZE_EQ_0:0", {miz|!(n:num). ((bitsize:num->num) (n:num) = 0) = (n:num) = 0 [1]
proof
  !(n:num). ((n:num) < 2 EXP 0) = (n:num) = 0 [2] by ARITH_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [BITSIZE_UNIQUE; LT]),2;
|miz}));;

let BITSIZE_MONO = Miz3_inline.prove
 (`!m n. m <= n ==> bitsize m <= bitsize n`,
  ("@binding:Library/bitsize.ml:52:4:BITSIZE_MONO:0", {miz|!(m:num) (n:num).
    (m:num) <= (n:num)
    ==> (bitsize:num->num) (m:num) <= (bitsize:num->num) (n:num) [1]
proof
  let m n be num;
  assume (m:num) <= (n:num) [2];
  (m:num) <= (n:num) /\ (n:num) < 2 EXP (bitsize:num->num) (n:num) [3]
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [BITSIZE]),2;
  (m:num) < 2 EXP (bitsize:num->num) (n:num) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (TRANS_TAC LET_TRANS (parse_term "n:num")),2,3;
qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [BITSIZE_LE]),2,4;
|miz}));;

let BITSIZE_MAX = Miz3_inline.prove
 (`!m n. bitsize(MAX m n) = MAX (bitsize m) (bitsize n)`,
  ("@binding:Library/bitsize.ml:57:4:BITSIZE_MAX:0", {miz|!(m:num) (n:num).
    (bitsize:num->num) ((MAX:num->num->num) (m:num) (n:num)) =
    (MAX:num->num->num) ((bitsize:num->num) (m:num))
    ((bitsize:num->num) (n:num)) [1]
proof
  let m n be num;
  (m:num) <= (n:num)
  ==> (bitsize:num->num) ((MAX:num->num->num) (m:num) (n:num)) =
      (MAX:num->num->num) ((bitsize:num->num) (m:num))
      ((bitsize:num->num) (n:num)) [2]
  proof
    assume (m:num) <= (n:num) [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC
  [ARITH_RULE (parse_term "m <= n ==> MAX m n = n");
  BITSIZE_MONO;
  ARITH_RULE (parse_term "n <= m ==> MAX m n = m")]),3;
  (n:num) <= (m:num)
  ==> (bitsize:num->num) ((MAX:num->num->num) (m:num) (n:num)) =
      (MAX:num->num->num) ((bitsize:num->num) (m:num))
      ((bitsize:num->num) (n:num)) [4]
  proof
    assume (n:num) <= (m:num) [5];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC
  [ARITH_RULE (parse_term "m <= n ==> MAX m n = n");
  BITSIZE_MONO;
  ARITH_RULE (parse_term "n <= m ==> MAX m n = m")]),5;
qed
  by MIZ3_HOL_BRANCHES [] 2 (DISJ_CASES_TAC (ARITH_RULE (parse_term "m:num <= n \\/ n <= m"))),2,4;
|miz}));;

let BITSIZE_MIN = Miz3_inline.prove
 (`!m n. bitsize(MIN m n) = MIN (bitsize m) (bitsize n)`,
  ("@binding:Library/bitsize.ml:63:4:BITSIZE_MIN:0", {miz|!(m:num) (n:num).
    (bitsize:num->num) ((MIN:num->num->num) (m:num) (n:num)) =
    (MIN:num->num->num) ((bitsize:num->num) (m:num))
    ((bitsize:num->num) (n:num)) [1]
proof
  let m n be num;
  (m:num) <= (n:num)
  ==> (bitsize:num->num) ((MIN:num->num->num) (m:num) (n:num)) =
      (MIN:num->num->num) ((bitsize:num->num) (m:num))
      ((bitsize:num->num) (n:num)) [2]
  proof
    assume (m:num) <= (n:num) [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC
  [ARITH_RULE (parse_term "m <= n ==> MIN m n = m");
  BITSIZE_MONO;
  ARITH_RULE (parse_term "n <= m ==> MIN m n = n")]),3;
  (n:num) <= (m:num)
  ==> (bitsize:num->num) ((MIN:num->num->num) (m:num) (n:num)) =
      (MIN:num->num->num) ((bitsize:num->num) (m:num))
      ((bitsize:num->num) (n:num)) [4]
  proof
    assume (n:num) <= (m:num) [5];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC
  [ARITH_RULE (parse_term "m <= n ==> MIN m n = m");
  BITSIZE_MONO;
  ARITH_RULE (parse_term "n <= m ==> MIN m n = n")]),5;
qed
  by MIZ3_HOL_BRANCHES [] 2 (DISJ_CASES_TAC (ARITH_RULE (parse_term "m:num <= n \\/ n <= m"))),2,4;
|miz}));;

let BITSIZE_MULT_LE = Miz3_inline.prove
 (`!m n. bitsize(m * n) <= bitsize m + bitsize n`,
  ("@binding:Library/bitsize.ml:69:4:BITSIZE_MULT_LE:0", {miz|!(m:num) (n:num).
    (bitsize:num->num) ((m:num) * (n:num)) <=
    (bitsize:num->num) (m:num) + (bitsize:num->num) (n:num) [1]
proof
  let m n be num;
  (m:num) < 2 EXP (bitsize:num->num) (m:num) /\
  (n:num) < 2 EXP (bitsize:num->num) (n:num) [2]
    by REWRITE_TAC [BITSIZE];
  (m:num) * (n:num) <
  2 EXP (bitsize:num->num) (m:num) * 2 EXP (bitsize:num->num) (n:num) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC LT_MULT2),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [BITSIZE_LE; EXP_ADD]),3;
|miz}));;

let BITSIZE_REV_EQ = Miz3_inline.prove
 (`!n. 2 EXP (bitsize n - 1) <= n <=> ~(n = 0)`,
  ("@binding:Library/bitsize.ml:74:4:BITSIZE_REV_EQ:0", {miz|!(n:num).
    (2 EXP ((bitsize:num->num) (n:num) - 1) <= (n:num)) =
    ~((n:num) = 0) [1]
proof
  !(n:num).
      ((bitsize:num->num) (n:num) - 1 < (bitsize:num->num) (n:num)) =
      ~((n:num) = 0) [2]
    by REWRITE_TAC [ARITH_RULE (parse_term "n - 1 < n <=> ~(n = 0)"); BITSIZE_EQ_0];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM NOT_LT; GSYM BITSIZE_LE]),2;
|miz}));;

let BITSIZE_REV = Miz3_inline.prove
 (`!n. ~(n = 0) ==> 2 EXP (bitsize n - 1) <= n`,
  ("@binding:Library/bitsize.ml:79:4:BITSIZE_REV:0", {miz|!(n:num).
    ~((n:num) = 0)
    ==> 2 EXP ((bitsize:num->num) (n:num) - 1) <= (n:num) [1] by REWRITE_TAC [BITSIZE_REV_EQ];
|miz}));;

let BITSIZE_REV_EQ_ALT = Miz3_inline.prove
 (`!n. 2 EXP (bitsize n) <= 2 * n <=> ~(n = 0)`,
  ("@binding:Library/bitsize.ml:83:4:BITSIZE_REV_EQ_ALT:0", {miz|!(n:num).
    (2 EXP (bitsize:num->num) (n:num) <= 2 * (n:num)) = ~((n:num) = 0) [1]
proof
  let n be num;
  (n:num) = 0
  ==> (2 EXP (bitsize:num->num) (n:num) <= 2 * (n:num)) =
      ~((n:num) = 0) [2]
  proof
    assume (n:num) = 0 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [BITSIZE_0; ARITH]),3;
  ~((n:num) = 0)
  ==> (2 EXP (bitsize:num->num) (n:num) <= 2 * (n:num)) =
      ~((n:num) = 0) [4]
  proof
    assume ~((n:num) = 0) [5];
    (bitsize:num->num) (n:num) =
    (SUC:num->num) ((bitsize:num->num) (n:num) - 1) [6]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC
  [ARITH_RULE (parse_term "n = SUC(n - 1) <=> ~(n = 0)"); BITSIZE_EQ_0]),5;
    2 EXP (bitsize:num->num) (n:num) =
    2 EXP (SUC:num->num) ((bitsize:num->num) (n:num) - 1) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),5,6;
    2 EXP (bitsize:num->num) (n:num) <=
    2 EXP (SUC:num->num) ((bitsize:num->num) (n:num) - 1) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC EQ_IMP_LE),5,7;
    2 EXP (bitsize:num->num) (n:num) <=
    2 * 2 EXP ((bitsize:num->num) (n:num) - 1) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM (CONJUNCT2 EXP)]),5,8;
    2 EXP (bitsize:num->num) (n:num) <=
    2 * 2 EXP ((bitsize:num->num) (n:num) - 1) /\
    2 * 2 EXP ((bitsize:num->num) (n:num) - 1) <= 2 * (n:num) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LE_MULT_LCANCEL; BITSIZE_REV_EQ]),5,9;
    2 EXP (bitsize:num->num) (n:num) <= 2 * (n:num) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (TRANS_TAC LE_TRANS (parse_term "2 * 2 EXP (bitsize n - 1)")),5,10;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [BITSIZE_0; ARITH]),5,11;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),2,4;
|miz}));;

let BITSIZE_REV_ALT = Miz3_inline.prove
 (`!n. ~(n = 0) ==> 2 EXP bitsize n <= 2 * n`,
  ("@binding:Library/bitsize.ml:93:4:BITSIZE_REV_ALT:0", {miz|!(n:num).
    ~((n:num) = 0) ==> 2 EXP (bitsize:num->num) (n:num) <= 2 * (n:num) [1] by REWRITE_TAC [BITSIZE_REV_EQ_ALT];
|miz}));;

let LE_BITSIZE = Miz3_inline.prove
 (`!n k. k <= bitsize n <=> ~(k = 0) ==> 2 EXP (k - 1) <= n`,
  ("@binding:Library/bitsize.ml:97:4:LE_BITSIZE:0", {miz|!(n:num) (k:num).
    ((k:num) <= (bitsize:num->num) (n:num)) =
    (~((k:num) = 0) ==> 2 EXP ((k:num) - 1) <= (n:num)) [1]
proof
  !(k:num) (n:num).
      ((k:num) <= (bitsize:num->num) (n:num)) =
      (~((k:num) = 0) ==> 2 EXP ((k:num) - 1) <= (n:num)) [2]
  proof
    let k n be num;
    (k:num) = 0
    ==> ((k:num) <= (bitsize:num->num) (n:num)) =
        (~((k:num) = 0) ==> 2 EXP ((k:num) - 1) <= (n:num)) [3]
    proof
      assume (k:num) = 0 [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [LE_0; ARITH]),4;
    ~((k:num) = 0)
    ==> ((k:num) <= (bitsize:num->num) (n:num)) =
        (~((k:num) = 0) ==> 2 EXP ((k:num) - 1) <= (n:num)) [5]
    proof
      assume ~((k:num) = 0) [6];
      ~((bitsize:num->num) (n:num) < (k:num)) =
      ((k:num) - 1 < (bitsize:num->num) (n:num)) [7]
        by MIZ3_HOL_CONTEXT [""] (ASM_ARITH_TAC),6;
      ((k:num) <= (bitsize:num->num) (n:num)) =
      (2 EXP ((k:num) - 1) <= (n:num)) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM NOT_LT; GSYM BITSIZE_LE]),6,7;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LE_0; ARITH]),6,8;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "k = 0")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let LE_BITSIZE_ALT = Miz3_inline.prove
 (`!n k. k <= bitsize n <=> ~(k = 0) ==> 2 EXP k <= 2 * n`,
  ("@binding:Library/bitsize.ml:103:4:LE_BITSIZE_ALT:0", {miz|!(n:num) (k:num).
    ((k:num) <= (bitsize:num->num) (n:num)) =
    (~((k:num) = 0) ==> 2 EXP (k:num) <= 2 * (n:num)) [1]
proof
  !(k:num) (n:num).
      ((k:num) <= (bitsize:num->num) (n:num)) =
      (~((k:num) = 0) ==> 2 EXP (k:num) <= 2 * (n:num)) [2]
  proof
    let k n be num;
    (k:num) = 0
    ==> (~((k:num) = 0) ==> 2 EXP ((k:num) - 1) <= (n:num)) =
        (~((k:num) = 0) ==> 2 EXP (k:num) <= 2 * (n:num)) [3]
    proof
      assume (k:num) = 0 [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),4;
    ~((k:num) = 0)
    ==> (~((k:num) = 0) ==> 2 EXP ((k:num) - 1) <= (n:num)) =
        (~((k:num) = 0) ==> 2 EXP (k:num) <= 2 * (n:num)) [5]
    proof
      assume ~((k:num) = 0) [6];
      (SUC:num->num) ((k:num) - 1) = (k:num) [7]
        by MIZ3_HOL_CONTEXT [""] (ASM_ARITH_TAC),6;
      2 EXP (SUC:num->num) ((k:num) - 1) = 2 EXP (k:num) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),6,7;
      2 * 2 EXP ((k:num) - 1) = 2 EXP (k:num) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM (CONJUNCT2 EXP)]),6,8;
      (2 EXP ((k:num) - 1) <= (n:num)) = (2 EXP (k:num) <= 2 * (n:num)) [10] by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC
  (ARITH_RULE (parse_term "2 * a = b ==> (a <= n <=> b <= 2 * n)"))),6,9;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),6,10;
    (~((k:num) = 0) ==> 2 EXP ((k:num) - 1) <= (n:num)) =
    (~((k:num) = 0) ==> 2 EXP (k:num) <= 2 * (n:num)) [11]
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "k = 0")),3,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LE_BITSIZE]),11;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let BITSIZE_UNIQUE_EQ = Miz3_inline.prove
 (`!n k. bitsize n = k <=>
         n < 2 EXP k /\ (~(k = 0) ==> 2 EXP k <= 2 * n)`,
  ("@binding:Library/bitsize.ml:110:4:BITSIZE_UNIQUE_EQ:0", {miz|!(n:num) (k:num).
    ((bitsize:num->num) (n:num) = (k:num)) =
    ((n:num) < 2 EXP (k:num) /\
     (~((k:num) = 0) ==> 2 EXP (k:num) <= 2 * (n:num))) [1]
proof
  !(k:num) (n:num).
      ((bitsize:num->num) (n:num) = (k:num)) =
      ((n:num) < 2 EXP (k:num) /\
       (~((k:num) = 0) ==> 2 EXP (k:num) <= 2 * (n:num))) [2]
  proof
    let k n be num;
    ((~((k:num) = 0) ==> 2 EXP (k:num) <= 2 * (n:num)) /\
    ~(~((k:num) + 1 = 0) ==> 2 EXP (k:num) * 2 EXP 1 <= 2 * (n:num))) =
    ((n:num) < 2 EXP (k:num) /\
    (~((k:num) = 0) ==> 2 EXP (k:num) <= 2 * (n:num))) [3] by ARITH_TAC;
    ((k:num) <= (bitsize:num->num) (n:num) /\
     ~((k:num) + 1 <= (bitsize:num->num) (n:num))) =
    ((n:num) < 2 EXP (k:num) /\
     (~((k:num) = 0) ==> 2 EXP (k:num) <= 2 * (n:num))) [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LE_BITSIZE_ALT; EXP_ADD]),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV
  [ARITH_RULE (parse_term "n = k <=> k <= n /\\ ~(k + 1 <= n)")]),4;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let BITSIZE_MULT = Miz3_inline.prove
 (`(!k n. bitsize (2 EXP k * n) = if n = 0 then 0 else k + bitsize n) /\
   (!k n. bitsize (n * 2 EXP k) = if n = 0 then 0 else bitsize n + k)`,
  ("@binding:Library/bitsize.ml:117:4:BITSIZE_MULT:0", {miz|(!(k:num) (n:num).
     (bitsize:num->num) (2 EXP (k:num) * (n:num)) =
     (if (n:num) = 0 then 0 else (k:num) + (bitsize:num->num) (n:num))) /\
(!(k:num) (n:num).
     (bitsize:num->num) ((n:num) * 2 EXP (k:num)) =
     (if (n:num) = 0 then 0 else (bitsize:num->num) (n:num) + (k:num))) [1]
proof
  (!(k:num) (n:num).
       (bitsize:num->num) (2 EXP (k:num) * (n:num)) =
       (if (n:num) = 0 then 0 else (k:num) + (bitsize:num->num) (n:num)))
  ==> (!(k:num) (n:num).
           (bitsize:num->num) ((n:num) * 2 EXP (k:num)) =
           (if (n:num) = 0
            then 0
            else (bitsize:num->num) (n:num) + (k:num))) [2]
    by REWRITE_TAC [MULT_SYM; ADD_SYM];
  !(k:num) (n:num).
      (bitsize:num->num) (2 EXP (k:num) * (n:num)) =
      (if (n:num) = 0 then 0 else (k:num) + (bitsize:num->num) (n:num)) [3]
  proof
    let k n be num;
    (n:num) = 0 ==> (bitsize:num->num) (2 EXP (k:num) * (n:num)) = 0 [4]
    proof
      assume (n:num) = 0 [5];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MULT_CLAUSES; BITSIZE_0]),5;
    ~((n:num) = 0)
    ==> (bitsize:num->num) (2 EXP (k:num) * (n:num)) =
        (k:num) + (bitsize:num->num) (n:num) [6]
    proof
      assume ~((n:num) = 0) [7];
      (~(2 EXP (k:num) = 0) /\
       (n:num) < 2 EXP (bitsize:num->num) (n:num)) /\
      (~((k:num) + (bitsize:num->num) (n:num) <= 0 /\
         0 <= (k:num) + (bitsize:num->num) (n:num))
       ==> 2 EXP (k:num) = 0 \/
           2 EXP (bitsize:num->num) (n:num) <= 2 * (n:num)) [8]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [BITSIZE; EXP_EQ_0; ARITH_EQ; BITSIZE_REV_EQ_ALT]),7;
      2 EXP (k:num) * (n:num) <
      2 EXP ((k:num) + (bitsize:num->num) (n:num)) /\
      (~((k:num) + (bitsize:num->num) (n:num) <= 0 /\
         0 <= (k:num) + (bitsize:num->num) (n:num))
       ==> 2 EXP ((k:num) + (bitsize:num->num) (n:num)) <=
           2 EXP (k:num) * 2 * (n:num)) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXP_ADD; LT_MULT_LCANCEL; LE_MULT_LCANCEL]),7,8;
      2 EXP (k:num) * (n:num) <
      2 EXP ((k:num) + (bitsize:num->num) (n:num)) /\
      (~((k:num) + (bitsize:num->num) (n:num) <= 0 /\
         0 <= (k:num) + (bitsize:num->num) (n:num))
       ==> 2 EXP ((k:num) + (bitsize:num->num) (n:num)) <=
           2 * 2 EXP (k:num) * (n:num)) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [ARITH_RULE (parse_term "2 * a * b = a * 2 * b")]),7,9;
      (bitsize:num->num) (2 EXP (k:num) * (n:num)) =
      (k:num) + (bitsize:num->num) (n:num) [11]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM LE_ANTISYM; LE_BITSIZE_ALT; BITSIZE_LE]),7,10;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES; BITSIZE_0]),7,11;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),4,6;
  ((!(k:num) (n:num).
        (bitsize:num->num) (2 EXP (k:num) * (n:num)) =
        (if (n:num) = 0
         then 0
         else (k:num) + (bitsize:num->num) (n:num)))
   ==> (!(k:num) (n:num).
            (bitsize:num->num) ((n:num) * 2 EXP (k:num)) =
            (if (n:num) = 0
             then 0
             else (bitsize:num->num) (n:num) + (k:num)))) /\
  (!(k:num) (n:num).
       (bitsize:num->num) (2 EXP (k:num) * (n:num)) =
       (if (n:num) = 0 then 0 else (k:num) + (bitsize:num->num) (n:num))) [12]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (TAUT (parse_term "(p ==> q) /\\ p ==> p /\\ q"))),12;
|miz}));;

let BITSIZE_MULT_ADD = Miz3_inline.prove
 (`(!k m n. ~(m = 0) /\ n < 2 EXP k
            ==> bitsize (2 EXP k * m + n) = k + bitsize m) /\
   (!k m n. ~(m = 0) /\ n < 2 EXP k
            ==> bitsize (m * 2 EXP k + n) = k + bitsize m) /\
   (!k m n. ~(m = 0) /\ n < 2 EXP k
            ==> bitsize (n + 2 EXP k * m) = k + bitsize m) /\
   (!k m n. ~(m = 0) /\ n < 2 EXP k
            ==> bitsize (n + m * 2 EXP k) = k + bitsize m)`,
  ("@binding:Library/bitsize.ml:128:4:BITSIZE_MULT_ADD:0", {miz|(!(k:num) (m:num) (n:num).
     ~((m:num) = 0) /\ (n:num) < 2 EXP (k:num)
     ==> (bitsize:num->num) (2 EXP (k:num) * (m:num) + (n:num)) =
         (k:num) + (bitsize:num->num) (m:num)) /\
(!(k:num) (m:num) (n:num).
     ~((m:num) = 0) /\ (n:num) < 2 EXP (k:num)
     ==> (bitsize:num->num) ((m:num) * 2 EXP (k:num) + (n:num)) =
         (k:num) + (bitsize:num->num) (m:num)) /\
(!(k:num) (m:num) (n:num).
     ~((m:num) = 0) /\ (n:num) < 2 EXP (k:num)
     ==> (bitsize:num->num) ((n:num) + 2 EXP (k:num) * (m:num)) =
         (k:num) + (bitsize:num->num) (m:num)) /\
(!(k:num) (m:num) (n:num).
     ~((m:num) = 0) /\ (n:num) < 2 EXP (k:num)
     ==> (bitsize:num->num) ((n:num) + (m:num) * 2 EXP (k:num)) =
         (k:num) + (bitsize:num->num) (m:num)) [1]
proof
  (!(k:num) (m:num) (n:num).
       ~((m:num) = 0) /\ (n:num) < 2 EXP (k:num)
       ==> (bitsize:num->num) (2 EXP (k:num) * (m:num) + (n:num)) =
           (k:num) + (bitsize:num->num) (m:num))
  ==> (!(k:num) (m:num) (n:num).
           ~((m:num) = 0) /\ (n:num) < 2 EXP (k:num)
           ==> (bitsize:num->num) ((m:num) * 2 EXP (k:num) + (n:num)) =
               (k:num) + (bitsize:num->num) (m:num)) /\
      (!(k:num) (m:num) (n:num).
           ~((m:num) = 0) /\ (n:num) < 2 EXP (k:num)
           ==> (bitsize:num->num) ((n:num) + 2 EXP (k:num) * (m:num)) =
               (k:num) + (bitsize:num->num) (m:num)) /\
      (!(k:num) (m:num) (n:num).
           ~((m:num) = 0) /\ (n:num) < 2 EXP (k:num)
           ==> (bitsize:num->num) ((n:num) + (m:num) * 2 EXP (k:num)) =
               (k:num) + (bitsize:num->num) (m:num)) [2]
    by REWRITE_TAC [MULT_SYM; ADD_SYM; DISJ_SYM];
  !(n:num) (k:num) (m:num).
      (n:num) < 2 EXP (k:num)
      ==> ~((m:num) = 0)
      ==> (bitsize:num->num) (2 EXP (k:num) * (m:num) + (n:num)) =
          (k:num) + (bitsize:num->num) (m:num) [3]
  proof
    let n k m be num;
    assume (n:num) < 2 EXP (k:num) [4];
    assume ~((m:num) = 0) [5];
    2 EXP (k:num) * (m:num) + (n:num) < 2 EXP (k:num) * ((m:num) + 1) [6]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_ARITH_TAC),5,4;
    2 EXP (k:num) * (m:num) + (n:num) < 2 EXP (k:num) * ((m:num) + 1) /\
    (m:num) + 1 <= 2 EXP (bitsize:num->num) (m:num) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "m + 1 <= r <=> m < r"); BITSIZE]),5,4,6;
    2 EXP (k:num) * (m:num) + (n:num) < 2 EXP (k:num) * ((m:num) + 1) /\
    2 EXP (k:num) * ((m:num) + 1) <=
    2 EXP ((k:num) + (bitsize:num->num) (m:num)) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXP_ADD; LE_MULT_LCANCEL; EXP_EQ_0; ARITH_EQ]),5,4,7;
    2 EXP (k:num) * (m:num) + (n:num) <
    2 EXP ((k:num) + (bitsize:num->num) (m:num)) [9]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (TRANS_TAC LTE_TRANS (parse_term "2 EXP k * (m + 1)")),5,4,8;
    (bitsize:num->num) (2 EXP (k:num) * (m:num) + (n:num)) <=
    (k:num) + (bitsize:num->num) (m:num) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [BITSIZE_LE]),5,4,9;
    (k:num) + (bitsize:num->num) (m:num) <=
    (bitsize:num->num) (2 EXP (k:num) * (m:num)) [11]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [BITSIZE_MULT; LE_REFL]),5,4;
    2 EXP (k:num) * (m:num) <= 2 EXP (k:num) * (m:num) + (n:num) [12]
      by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),5,4;
    (bitsize:num->num) (2 EXP (k:num) * (m:num)) <=
    (bitsize:num->num) (2 EXP (k:num) * (m:num) + (n:num)) [13]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC BITSIZE_MONO),5,4,12;
    (k:num) + (bitsize:num->num) (m:num) <=
    (bitsize:num->num) (2 EXP (k:num) * (m:num)) /\
    (bitsize:num->num) (2 EXP (k:num) * (m:num)) <=
    (bitsize:num->num) (2 EXP (k:num) * (m:num) + (n:num)) [14]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),5,4,11,13;
    (k:num) + (bitsize:num->num) (m:num) <=
    (bitsize:num->num) (2 EXP (k:num) * (m:num) + (n:num)) [15]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (TRANS_TAC LE_TRANS (parse_term "bitsize(2 EXP k * m)")),5,4,14;
    (bitsize:num->num) (2 EXP (k:num) * (m:num) + (n:num)) <=
    (k:num) + (bitsize:num->num) (m:num) /\
    (k:num) + (bitsize:num->num) (m:num) <=
    (bitsize:num->num) (2 EXP (k:num) * (m:num) + (n:num)) [16]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),5,4,10,15;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM LE_ANTISYM]),5,4,16;
  !(k:num) (m:num) (n:num).
      ~((m:num) = 0) /\ (n:num) < 2 EXP (k:num)
      ==> (bitsize:num->num) (2 EXP (k:num) * (m:num) + (n:num)) =
          (k:num) + (bitsize:num->num) (m:num) [17]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),3;
  ((!(k:num) (m:num) (n:num).
        ~((m:num) = 0) /\ (n:num) < 2 EXP (k:num)
        ==> (bitsize:num->num) (2 EXP (k:num) * (m:num) + (n:num)) =
            (k:num) + (bitsize:num->num) (m:num))
   ==> (!(k:num) (m:num) (n:num).
            ~((m:num) = 0) /\ (n:num) < 2 EXP (k:num)
            ==> (bitsize:num->num) ((m:num) * 2 EXP (k:num) + (n:num)) =
                (k:num) + (bitsize:num->num) (m:num)) /\
       (!(k:num) (m:num) (n:num).
            ~((m:num) = 0) /\ (n:num) < 2 EXP (k:num)
            ==> (bitsize:num->num) ((n:num) + 2 EXP (k:num) * (m:num)) =
                (k:num) + (bitsize:num->num) (m:num)) /\
       (!(k:num) (m:num) (n:num).
            ~((m:num) = 0) /\ (n:num) < 2 EXP (k:num)
            ==> (bitsize:num->num) ((n:num) + (m:num) * 2 EXP (k:num)) =
                (k:num) + (bitsize:num->num) (m:num))) /\
  (!(k:num) (m:num) (n:num).
       ~((m:num) = 0) /\ (n:num) < 2 EXP (k:num)
       ==> (bitsize:num->num) (2 EXP (k:num) * (m:num) + (n:num)) =
           (k:num) + (bitsize:num->num) (m:num)) [18]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,17;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (TAUT (parse_term "(p ==> q) /\\ p ==> p /\\ q"))),18;
|miz}));;

let BITSIZE_DIV = Miz3_inline.prove
 (`!n k. bitsize(n DIV 2 EXP k) = bitsize n - k`,
  ("@binding:Library/bitsize.ml:148:4:BITSIZE_DIV:0", {miz|!(n:num) (k:num).
    (bitsize:num->num) ((n:num) DIV 2 EXP (k:num)) =
    (bitsize:num->num) (n:num) - (k:num) [1]
proof
  let n k be num;
  (bitsize:num->num) (n:num) <= (k:num)
  ==> (n:num) <
      2 EXP (k:num) * 2 EXP ((bitsize:num->num) (n:num) - (k:num)) /\
      (!(j:num).
           (j:num) < (bitsize:num->num) (n:num) - (k:num)
           ==> 2 EXP (k:num) * 2 EXP (j:num) <= (n:num)) [2]
  proof
    assume (bitsize:num->num) (n:num) <= (k:num) [3];
    if 2 = 0
     then (bitsize:num->num) (n:num) = 0 ==> (k:num) = 0
     else (T:bool) [4] by MIZ3_HOL_CONTEXT [""] (ASM_ARITH_TAC),3;
    (n:num) < 2 EXP (bitsize:num->num) (n:num) /\
    2 EXP (bitsize:num->num) (n:num) <= 2 EXP (k:num) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [BITSIZE; LE_EXP]),3,4;
    (n:num) < 2 EXP (k:num) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (TRANS_TAC LTE_TRANS (parse_term "2 EXP bitsize n")),3,5;
    (n:num) < 2 EXP (k:num) * 2 EXP 0 /\
    (!(j:num).
         (j:num) < 0 ==> 2 EXP (k:num) * 2 EXP (j:num) <= (n:num)) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [CONJUNCT1 LT; MULT_CLAUSES; EXP]),3,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "n <= k ==> n - k = 0")]),3,7;
  ~((bitsize:num->num) (n:num) <= (k:num))
  ==> (n:num) <
      2 EXP (k:num) * 2 EXP ((bitsize:num->num) (n:num) - (k:num)) /\
      (!(j:num).
           (j:num) < (bitsize:num->num) (n:num) - (k:num)
           ==> 2 EXP (k:num) * 2 EXP (j:num) <= (n:num)) [8]
  proof
    assume ~((bitsize:num->num) (n:num) <= (k:num)) [9];
    !(j:num).
        (~(((k:num) + (j:num)) + 1 = 0)
         ==> 2 EXP ((((k:num) + (j:num)) + 1) - 1) <= (n:num))
        ==> 2 EXP ((k:num) + (j:num)) <= (n:num) [10]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [ADD_SUB; ADD_EQ_0; ARITH_EQ]),9;
    !(j:num).
        (k:num) + (j:num) < (bitsize:num->num) (n:num)
        ==> 2 EXP ((k:num) + (j:num)) <= (n:num) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "a < b <=> a + 1 <= b"); LE_BITSIZE]),9,10;
    !(j:num).
        (j:num) < (bitsize:num->num) (n:num) - (k:num)
        ==> 2 EXP ((k:num) + (j:num)) <= (n:num) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC
  [ARITH_RULE (parse_term "~(n:num <= k) ==> (j < n - k <=> k + j < n)")]),9,11;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC
  [GSYM EXP_ADD;
  BITSIZE;
  ARITH_RULE (parse_term "~(n:num <= k) ==> k + n - k = n")]),9,12;
  (n:num) <
  2 EXP (k:num) * 2 EXP ((bitsize:num->num) (n:num) - (k:num)) /\
  (!(j:num).
       (j:num) < (bitsize:num->num) (n:num) - (k:num)
       ==> 2 EXP (k:num) * 2 EXP (j:num) <= (n:num)) [13]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "bitsize n <= k")),2,8;
  (n:num) DIV 2 EXP (k:num) <
  2 EXP ((bitsize:num->num) (n:num) - (k:num)) /\
  (!(j:num).
       (j:num) < (bitsize:num->num) (n:num) - (k:num)
       ==> 2 EXP (j:num) <= (n:num) DIV 2 EXP (k:num)) [14]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [RDIV_LT_EQ; LE_RDIV_EQ; EXP_EQ_0; ARITH_EQ]),13;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [BITSIZE_UNIQUE]),14;
|miz}));;

let BITSIZE_CONV =
  let rec bitfun k n =
    if n =/ num_0 then k
    else bitfun (k + 1) (quo_num n num_2) in
  fun tm ->
   (match tm with
      Comb(Const("bitsize",_),ntm) when is_numeral ntm ->
        let ktm = mk_small_numeral(bitfun 0 (dest_numeral ntm)) in
        let th = SPECL [ntm;ktm] BITSIZE_UNIQUE_EQ in
        EQT_ELIM(CONV_RULE (RAND_CONV NUM_REDUCE_CONV) th)
    | _ -> failwith "BITSIZE_CONV");;

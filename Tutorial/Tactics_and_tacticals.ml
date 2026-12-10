g `2 <= n /\ n <= 2 ==> f(2,2) + n < f(n,n) + 7`;;
e DISCH_TAC;;
b();;
e(CONV_TAC(REWRITE_CONV[LE_ANTISYM]));;
e(SIMP_TAC[]);;
e(ONCE_REWRITE_TAC[EQ_SYM_EQ]);;
e DISCH_TAC;;
e(ASM_REWRITE_TAC[]);;
e(CONV_TAC ARITH_RULE);;
let trivial = (Miz3_inline.theorem "@binding:Tutorial/Tactics_and_tacticals.ml:10:4:trivial:0" {miz|parameter f be num#num->num;
parameter n be num;
2 <= (n:num) /\ (n:num) <= 2
==> (f:num#num->num) (2,2) + (n:num) <
    (f:num#num->num) ((n:num),(n:num)) + 7 [1]
proof
  (n:num) = 2
  ==> (f:num#num->num) ((n:num),(n:num)) + (n:num) <
      (f:num#num->num) ((n:num),(n:num)) + 7 [2]
  proof
    assume (n:num) = 2 [3];
    (f:num#num->num) (2,2) + 2 < (f:num#num->num) (2,2) + 7 [4]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC ARITH_RULE),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,4;
  2 = (n:num)
  ==> (f:num#num->num) ((n:num),(n:num)) + (n:num) <
      (f:num#num->num) ((n:num),(n:num)) + 7 [5]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [EQ_SYM_EQ]),2;
  2 = (n:num)
  ==> (f:num#num->num) (2,2) + (n:num) <
      (f:num#num->num) ((n:num),(n:num)) + 7 [6]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC []),5;
qed by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (REWRITE_CONV [LE_ANTISYM])),6;
|miz});;

g `2 <= n /\ n <= 2 ==> f(2,2) + n < f(n,n) + 7`;;
e(CONV_TAC(REWRITE_CONV[LE_ANTISYM]));;
e(SIMP_TAC[]);;
e(ONCE_REWRITE_TAC[EQ_SYM_EQ]);;
e DISCH_TAC;;
e(ASM_REWRITE_TAC[]);;
e(CONV_TAC ARITH_RULE);;
let trivial = (Miz3_inline.theorem "@binding:Tutorial/Tactics_and_tacticals.ml:19:4:trivial:0" {miz|parameter f be num#num->num;
parameter n be num;
2 <= (n:num) /\ (n:num) <= 2
==> (f:num#num->num) (2,2) + (n:num) <
    (f:num#num->num) ((n:num),(n:num)) + 7 [1]
proof
  (n:num) = 2
  ==> (f:num#num->num) ((n:num),(n:num)) + (n:num) <
      (f:num#num->num) ((n:num),(n:num)) + 7 [2]
  proof
    assume (n:num) = 2 [3];
    (f:num#num->num) (2,2) + 2 < (f:num#num->num) (2,2) + 7 [4]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC ARITH_RULE),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,4;
  2 = (n:num)
  ==> (f:num#num->num) ((n:num),(n:num)) + (n:num) <
      (f:num#num->num) ((n:num),(n:num)) + 7 [5]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [EQ_SYM_EQ]),2;
  2 = (n:num)
  ==> (f:num#num->num) (2,2) + (n:num) <
      (f:num#num->num) ((n:num),(n:num)) + 7 [6]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC []),5;
qed by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (REWRITE_CONV [LE_ANTISYM])),6;
|miz});;

g `2 <= n /\ n <= 2 ==> f(2,2) + n < f(n,n) + 7`;;
e(CONV_TAC(REWRITE_CONV[LE_ANTISYM]) THEN
  SIMP_TAC[] THEN ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC ARITH_RULE);;
let trivial = (Miz3_inline.theorem "@binding:Tutorial/Tactics_and_tacticals.ml:25:4:trivial:0" {miz|parameter f be num#num->num;
parameter n be num;
2 <= (n:num) /\ (n:num) <= 2
==> (f:num#num->num) (2,2) + (n:num) <
    (f:num#num->num) ((n:num),(n:num)) + 7 [1]
proof
  (n:num) = 2
  ==> (f:num#num->num) ((n:num),(n:num)) + (n:num) <
      (f:num#num->num) ((n:num),(n:num)) + 7 [2]
  proof
    assume (n:num) = 2 [3];
    (f:num#num->num) (2,2) + 2 < (f:num#num->num) (2,2) + 7 [4]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC ARITH_RULE),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,4;
  2 = (n:num)
  ==> (f:num#num->num) ((n:num),(n:num)) + (n:num) <
      (f:num#num->num) ((n:num),(n:num)) + 7 [5]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [EQ_SYM_EQ]),2;
  2 = (n:num)
  ==> (f:num#num->num) (2,2) + (n:num) <
      (f:num#num->num) ((n:num),(n:num)) + 7 [6]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC []),5;
qed by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (REWRITE_CONV [LE_ANTISYM])),6;
|miz});;

let trivial = Miz3_inline.prove
 (`2 <= n /\ n <= 2 ==> f(2,2) + n < f(n,n) + 7`,
  ("@binding:Tutorial/Tactics_and_tacticals.ml:27:4:trivial:0", {miz|parameter f be num#num->num;
parameter n be num;
2 <= (n:num) /\ (n:num) <= 2
==> (f:num#num->num) (2,2) + (n:num) <
    (f:num#num->num) ((n:num),(n:num)) + 7 [1]
proof
  (n:num) = 2
  ==> (f:num#num->num) ((n:num),(n:num)) + (n:num) <
      (f:num#num->num) ((n:num),(n:num)) + 7 [2]
  proof
    assume (n:num) = 2 [3];
    (f:num#num->num) (2,2) + 2 < (f:num#num->num) (2,2) + 7 [4]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC ARITH_RULE),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,4;
  2 = (n:num)
  ==> (f:num#num->num) ((n:num),(n:num)) + (n:num) <
      (f:num#num->num) ((n:num),(n:num)) + 7 [5]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [EQ_SYM_EQ]),2;
  2 = (n:num)
  ==> (f:num#num->num) (2,2) + (n:num) <
      (f:num#num->num) ((n:num),(n:num)) + 7 [6]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC []),5;
qed by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (REWRITE_CONV [LE_ANTISYM])),6;
|miz}));;

let trivial = Miz3_inline.prove
 (`!x y:real. &0 < x * y ==> (&0 < x <=> &0 < y)`,
  ("@binding:Tutorial/Tactics_and_tacticals.ml:33:4:trivial:0", {miz|!(x:real) (y:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real) (x:real) (y:real))
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) =
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) [1]
proof
  let x y be real;
  ((real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
   (real_le:real->real->bool) ((real_of_num:num->real)0)
   ((real_neg:real->real) (y:real))
   ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
       ((real_mul:real->real->real) (x:real)
       ((real_neg:real->real) (y:real))))
  ==> ((real_le:real->real->bool) ((real_of_num:num->real)0)
       ((real_neg:real->real) (x:real)) /\
       (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real)
       ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
           ((real_mul:real->real->real)
            ((real_neg:real->real) (x:real))
           (y:real)))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (x:real) (y:real))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) =
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) [2]
    by REAL_ARITH_TAC;
  ((real_le:real->real->bool) ((real_of_num:num->real)0)
   ((real_neg:real->real) (x:real)) /\
   (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real)
   ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
       ((real_mul:real->real->real) ((real_neg:real->real) (x:real))
       (y:real)))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (x:real) (y:real))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) =
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPECL [parse_term "x:real"; parse_term "--y"] REAL_LE_MUL)),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPECL [parse_term "--x"; parse_term "y:real"] REAL_LE_MUL)),3;
|miz}));;

let trivial = Miz3_inline.prove
 (`!x y:real. &0 < x * y ==> (&0 < x <=> &0 < y)`,
  ("@binding:Tutorial/Tactics_and_tacticals.ml:38:4:trivial:0", {miz|!(x:real) (y:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real) (x:real) (y:real))
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) =
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) [1]
proof
  !(y:real) (x:real).
      ((real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_mul:real->real->real) (x:real) (y:real))
       ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real) =
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (y:real)) =
      ((real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_mul:real->real->real) (y:real) (x:real))
       ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (y:real) =
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real)) [2]
  proof
    let y x be real;
    ((real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_neg:real->real) (x:real)) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
     ((real_mul:real->real->real) ((real_neg:real->real) (x:real))
     (y:real)))
    ==> ((real_lt:real->real->bool) ((real_of_num:num->real)0)
     ((real_mul:real->real->real) (x:real) (y:real))
     ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) =
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real)) =
    ((real_lt:real->real->bool) ((real_of_num:num->real)0)
     ((real_mul:real->real->real) (y:real) (x:real))
     ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) =
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)) [3]
      by REAL_ARITH_TAC;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPECL [parse_term "--x"; parse_term "y:real"] REAL_LE_MUL)),3;
  !(x:real) (y:real).
      ((real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_mul:real->real->real) (x:real) (y:real))
       ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real) =
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (y:real)) =
      ((real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_mul:real->real->real) (y:real) (x:real))
       ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (y:real) =
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real)) [4] by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
  !(x:real) (y:real).
      (real_le:real->real->bool) (x:real) (y:real)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_mul:real->real->real) (x:real) (y:real))
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (x:real) =
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (y:real) [5]
  proof
    let x y be real;
    ((real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_neg:real->real) (x:real)) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
       ((real_mul:real->real->real) ((real_neg:real->real) (x:real))
       (y:real)))
    ==> (real_le:real->real->bool) (x:real) (y:real)
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (x:real) (y:real))
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) =
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) [6]
      from REAL_ARITH_TAC;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPECL [parse_term "--x"; parse_term "y:real"] REAL_LE_MUL)),6;
  (!(x:real) (y:real).
       ((real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_mul:real->real->real) (x:real) (y:real))
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (x:real) =
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (y:real)) =
       ((real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_mul:real->real->real) (y:real) (x:real))
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (y:real) =
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (x:real))) /\
  (!(x:real) (y:real).
       (real_le:real->real->bool) (x:real) (y:real)
       ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
           ((real_mul:real->real->real) (x:real) (y:real))
       ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real) =
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (y:real)) [7] by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),4,5;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC REAL_WLOG_LE),7;
|miz}));;

let SUM_OF_NUMBERS = Miz3_inline.prove
 (`!n. nsum(1..n) (\i. i) = (n * (n + 1)) DIV 2`,
  ("@binding:Tutorial/Tactics_and_tacticals.ml:43:4:SUM_OF_NUMBERS:0", {miz|!(n:num).
    (nsum:(num->bool)->(num->num)->num) (1..(n:num))
    (\(i:num). (i:num)) =
    ((n:num) * ((n:num) + 1)) DIV 2 [1]
proof
  (if 1 = 0 then 0 else 0) = (0 * (0 + 1)) DIV 2 [2] by ARITH_TAC;
  (nsum:(num->bool)->(num->num)->num) (1..0) (\(i:num). (i:num)) =
  (0 * (0 + 1)) DIV 2 [3]
    by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [NSUM_CLAUSES_NUMSEG]),2;
  !(n:num).
      (nsum:(num->bool)->(num->num)->num) (1..(n:num))
      (\(i:num). (i:num)) =
      ((n:num) * ((n:num) + 1)) DIV 2
      ==> (nsum:(num->bool)->(num->num)->num)
          (1..(SUC:num->num) (n:num))
          (\(i:num). (i:num)) =
          ((SUC:num->num) (n:num) * ((SUC:num->num) (n:num) + 1)) DIV 2 [4]
  proof
    let n be num;
    assume (nsum:(num->bool)->(num->num)->num) (1..(n:num))
           (\(i:num). (i:num)) =
           ((n:num) * ((n:num) + 1)) DIV 2 [5];
    (if 1 <= (SUC:num->num) (n:num)
     then ((n:num) * ((n:num) + 1)) DIV 2 + (SUC:num->num) (n:num)
     else ((n:num) * ((n:num) + 1)) DIV 2) =
    ((SUC:num->num) (n:num) * ((SUC:num->num) (n:num) + 1)) DIV 2 [6]
      by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [NSUM_CLAUSES_NUMSEG]),5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
|miz}));;

let SUM_OF_SQUARES = Miz3_inline.prove
 (`!n. nsum(1..n) (\i. i * i) = (n * (n + 1) * (2 * n + 1)) DIV 6`,
  ("@binding:Tutorial/Tactics_and_tacticals.ml:47:4:SUM_OF_SQUARES:0", {miz|!(n:num).
    (nsum:(num->bool)->(num->num)->num) (1..(n:num))
    (\(i:num). (i:num) * (i:num)) =
    ((n:num) * ((n:num) + 1) * (2 * (n:num) + 1)) DIV 6 [1]
proof
  (if 1 = 0 then 0 * 0 else 0) = (0 * (0 + 1) * (2 * 0 + 1)) DIV 6 [2]
    by ARITH_TAC;
  (nsum:(num->bool)->(num->num)->num) (1..0)
  (\(i:num). (i:num) * (i:num)) =
  (0 * (0 + 1) * (2 * 0 + 1)) DIV 6 [3]
    by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [NSUM_CLAUSES_NUMSEG]),2;
  !(n:num).
      (nsum:(num->bool)->(num->num)->num) (1..(n:num))
      (\(i:num). (i:num) * (i:num)) =
      ((n:num) * ((n:num) + 1) * (2 * (n:num) + 1)) DIV 6
      ==> (nsum:(num->bool)->(num->num)->num)
          (1..(SUC:num->num) (n:num))
          (\(i:num). (i:num) * (i:num)) =
          ((SUC:num->num) (n:num) *
           ((SUC:num->num) (n:num) + 1) *
           (2 * (SUC:num->num) (n:num) + 1)) DIV
          6 [4]
  proof
    let n be num;
    assume (nsum:(num->bool)->(num->num)->num) (1..(n:num))
           (\(i:num). (i:num) * (i:num)) =
           ((n:num) * ((n:num) + 1) * (2 * (n:num) + 1)) DIV 6 [5];
    (if 1 <= (SUC:num->num) (n:num)
     then ((n:num) * ((n:num) + 1) * (2 * (n:num) + 1)) DIV 6 +
          (SUC:num->num) (n:num) * (SUC:num->num) (n:num)
     else ((n:num) * ((n:num) + 1) * (2 * (n:num) + 1)) DIV 6) =
    ((SUC:num->num) (n:num) *
     ((SUC:num->num) (n:num) + 1) *
     (2 * (SUC:num->num) (n:num) + 1)) DIV
    6 [6] by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [NSUM_CLAUSES_NUMSEG]),5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
|miz}));;

let SUM_OF_CUBES = Miz3_inline.prove
 (`!n. nsum(1..n) (\i. i*i*i) = (n * n * (n + 1) * (n + 1)) DIV 4`,
  ("@binding:Tutorial/Tactics_and_tacticals.ml:51:4:SUM_OF_CUBES:0", {miz|!(n:num).
    (nsum:(num->bool)->(num->num)->num) (1..(n:num))
    (\(i:num). (i:num) * (i:num) * (i:num)) =
    ((n:num) * (n:num) * ((n:num) + 1) * ((n:num) + 1)) DIV 4 [1]
proof
  (if 1 = 0 then 0 * 0 * 0 else 0) = (0 * 0 * (0 + 1) * (0 + 1)) DIV 4 [2]
    by ARITH_TAC;
  (nsum:(num->bool)->(num->num)->num) (1..0)
  (\(i:num). (i:num) * (i:num) * (i:num)) =
  (0 * 0 * (0 + 1) * (0 + 1)) DIV 4 [3]
    by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [NSUM_CLAUSES_NUMSEG]),2;
  !(n:num).
      (nsum:(num->bool)->(num->num)->num) (1..(n:num))
      (\(i:num). (i:num) * (i:num) * (i:num)) =
      ((n:num) * (n:num) * ((n:num) + 1) * ((n:num) + 1)) DIV 4
      ==> (nsum:(num->bool)->(num->num)->num)
          (1..(SUC:num->num) (n:num))
          (\(i:num). (i:num) * (i:num) * (i:num)) =
          ((SUC:num->num) (n:num) *
           (SUC:num->num) (n:num) *
           ((SUC:num->num) (n:num) + 1) *
           ((SUC:num->num) (n:num) + 1)) DIV
          4 [4]
  proof
    let n be num;
    assume (nsum:(num->bool)->(num->num)->num) (1..(n:num))
           (\(i:num). (i:num) * (i:num) * (i:num)) =
           ((n:num) * (n:num) * ((n:num) + 1) * ((n:num) + 1)) DIV 4 [5];
    (if 1 <= (SUC:num->num) (n:num)
     then ((n:num) * (n:num) * ((n:num) + 1) * ((n:num) + 1)) DIV 4 +
          (SUC:num->num) (n:num) *
          (SUC:num->num) (n:num) *
          (SUC:num->num) (n:num)
     else ((n:num) * (n:num) * ((n:num) + 1) * ((n:num) + 1)) DIV 4) =
    ((SUC:num->num) (n:num) *
     (SUC:num->num) (n:num) *
     ((SUC:num->num) (n:num) + 1) *
     ((SUC:num->num) (n:num) + 1)) DIV
    4 [6] by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [NSUM_CLAUSES_NUMSEG]),5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
|miz}));;

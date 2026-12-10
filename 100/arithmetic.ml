(* ========================================================================= *)
(* Sum of an arithmetic series.                                              *)
(* ========================================================================= *)

let ARITHMETIC_PROGRESSION_LEMMA = Miz3_inline.prove
 (`!n. nsum(0..n) (\i. a + d * i) = ((n + 1) * (2 * a + n * d)) DIV 2`,
  ("@binding:100/arithmetic.ml:5:4:ARITHMETIC_PROGRESSION_LEMMA:0", {miz|parameter a d be num;
!(n:num).
    (nsum:(num->bool)->(num->num)->num) (0..(n:num))
    (\(i:num). (a:num) + (d:num) * (i:num)) =
    (((n:num) + 1) * (2 * (a:num) + (n:num) * (d:num))) DIV 2 [1]
proof
  (a:num) + (d:num) * 0 = ((0 + 1) * (2 * (a:num) + 0 * (d:num))) DIV 2 [2]
    by ARITH_TAC;
  (nsum:(num->bool)->(num->num)->num) (0..0)
  (\(i:num). (a:num) + (d:num) * (i:num)) =
  ((0 + 1) * (2 * (a:num) + 0 * (d:num))) DIV 2 [3]
    by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [NSUM_CLAUSES_NUMSEG]),2;
  !(n:num).
      (nsum:(num->bool)->(num->num)->num) (0..(n:num))
      (\(i:num). (a:num) + (d:num) * (i:num)) =
      (((n:num) + 1) * (2 * (a:num) + (n:num) * (d:num))) DIV 2
      ==> (nsum:(num->bool)->(num->num)->num)
          (0..(SUC:num->num) (n:num))
          (\(i:num). (a:num) + (d:num) * (i:num)) =
          (((SUC:num->num) (n:num) + 1) *
           (2 * (a:num) + (SUC:num->num) (n:num) * (d:num))) DIV
          2 [4]
  proof
    let n be num;
    assume (nsum:(num->bool)->(num->num)->num) (0..(n:num))
           (\(i:num). (a:num) + (d:num) * (i:num)) =
           (((n:num) + 1) * (2 * (a:num) + (n:num) * (d:num))) DIV 2 [5];
    (if 0 <= (SUC:num->num) (n:num)
     then (((n:num) + 1) * (2 * (a:num) + (n:num) * (d:num))) DIV 2 +
          (a:num) +
          (d:num) * (SUC:num->num) (n:num)
     else (((n:num) + 1) * (2 * (a:num) + (n:num) * (d:num))) DIV 2) =
    (((SUC:num->num) (n:num) + 1) *
     (2 * (a:num) + (SUC:num->num) (n:num) * (d:num))) DIV
    2 [6] by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [NSUM_CLAUSES_NUMSEG]),5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
|miz}));;

let ARITHMETIC_PROGRESSION = Miz3_inline.prove
 (`!n. 1 <= n
       ==> nsum(0..n-1) (\i. a + d * i) = (n * (2 * a + (n - 1) * d)) DIV 2`,
  ("@binding:100/arithmetic.ml:9:4:ARITHMETIC_PROGRESSION:0", {miz|parameter a d be num;
!(n:num).
    1 <= (n:num)
    ==> (nsum:(num->bool)->(num->num)->num) (0..(n:num) - 1)
        (\(i:num). (a:num) + (d:num) * (i:num)) =
        ((n:num) * (2 * (a:num) + ((n:num) - 1) * (d:num))) DIV 2 [1]
proof
  1 <= 0
  ==> ((0 - 1 + 1) * (2 * (a:num) + (0 - 1) * (d:num))) DIV 2 =
      (0 * (2 * (a:num) + (0 - 1) * (d:num))) DIV 2 [2] by ARITH_TAC;
  1 <= 0
  ==> (nsum:(num->bool)->(num->num)->num) (0..0 - 1)
      (\(i:num). (a:num) + (d:num) * (i:num)) =
      (0 * (2 * (a:num) + (0 - 1) * (d:num))) DIV 2 [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ARITHMETIC_PROGRESSION_LEMMA; SUC_SUB1]),2;
  !(n:num).
      (1 <= (n:num)
       ==> (nsum:(num->bool)->(num->num)->num) (0..(n:num) - 1)
           (\(i:num). (a:num) + (d:num) * (i:num)) =
           ((n:num) * (2 * (a:num) + ((n:num) - 1) * (d:num))) DIV 2)
      ==> 1 <= (SUC:num->num) (n:num)
      ==> (nsum:(num->bool)->(num->num)->num)
          (0..(SUC:num->num) (n:num) - 1)
          (\(i:num). (a:num) + (d:num) * (i:num)) =
          ((SUC:num->num) (n:num) *
           (2 * (a:num) + ((SUC:num->num) (n:num) - 1) * (d:num))) DIV
          2 [4]
  proof
    let n be num;
    assume 1 <= (n:num)
           ==> (nsum:(num->bool)->(num->num)->num) (0..(n:num) - 1)
               (\(i:num). (a:num) + (d:num) * (i:num)) =
               ((n:num) * (2 * (a:num) + ((n:num) - 1) * (d:num))) DIV
               2 [5];
    1 <= (SUC:num->num) (n:num)
    ==> (((n:num) + 1) * (2 * (a:num) + (n:num) * (d:num))) DIV 2 =
        ((SUC:num->num) (n:num) * (2 * (a:num) + (n:num) * (d:num))) DIV
        2 [6] by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ARITHMETIC_PROGRESSION_LEMMA; SUC_SUB1]),5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
|miz}));;

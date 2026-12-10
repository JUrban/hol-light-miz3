let ARITHMETIC_PROGRESSION_SIMPLE = Miz3_inline.prove
 (`!n. nsum(1..n) (\i. i) = (n*(n + 1)) DIV 2`,
  ("@binding:miz3/Samples/talk.ml:1:4:ARITHMETIC_PROGRESSION_SIMPLE:0", {miz|!(n:num).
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

horizon := 1;;

(Miz3_inline.native_theorem "@binding:miz3/Samples/talk.ml:8:0:__miz3_expression_8_0:0" {miz|
!n. nsum(0..n) (\i. i) = (n*(n + 1)) DIV 2
proof
  nsum(0..0) (\i. i) = 0 by NSUM_CLAUSES_NUMSEG;
    .= (0*(0 + 1)) DIV 2 [A1] by ARITH_TAC;
  now let n be num;
    assume nsum(0..n) (\i. i) = (n*(n + 1)) DIV 2;
    nsum(0..SUC n) (\i. i) = (n*(n + 1)) DIV 2 + SUC n
      by NSUM_CLAUSES_NUMSEG,ARITH_RULE (parse_term "0 <= SUC n");
    thus .= ((SUC n)*(SUC n + 1)) DIV 2 by ARITH_TAC;
  end;
qed by INDUCT_TAC,A1|miz});;

(Miz3_inline.native_theorem "@binding:miz3/Samples/talk.ml:21:0:__miz3_expression_21_0:0" {miz|
now
  (if 1 = 0 then 0 else 0) = (0 * (0 + 1)) DIV 2 [A1] by ARITH_TAC;
  nsum (1..0) (\i. i) = (0 * (0 + 1)) DIV 2 [A2]
    by REWRITE_TAC,NSUM_CLAUSES_NUMSEG,A1;
  now [A3]
    let n be num;
    assume nsum (1..n) (\i. i) = (n * (n + 1)) DIV 2 [A4];
    (if 1 <= SUC n then (n * (n + 1)) DIV 2 + SUC n else (n * (n + 1)) DIV 2) =
      (SUC n * (SUC n + 1)) DIV 2 [A5] by ARITH_TAC;
    thus nsum (1..SUC n) (\i. i) = (SUC n * (SUC n + 1)) DIV 2 [A6]
      by REWRITE_TAC,NSUM_CLAUSES_NUMSEG,A4,A5;
  end;
  thus !n. nsum (1..n) (\i. i) = (n * (n + 1)) DIV 2 [A7] by INDUCT_TAC,A2,A3;
end|miz});;

let EXAMPLE = ref None;;

EXAMPLE := Some `;
!n. nsum(0..n) (\i. i) = (n*(n + 1)) DIV 2
proof
  nsum(0..0) (\i. i) = (0*(0 + 1)) DIV 2;
  now let n be nat;
    assume nsum(0..n) (\i. i) = (n*(n + 1)) DIV 2;
    thus nsum(0..SUC n) (\i. i) = ((SUC n)*(SUC n + 1)) DIV 2 by #;
  end;
qed`;;

(Miz3_inline.native_theorem "@binding:miz3/Samples/talk.ml:49:0:__miz3_expression_49_0:0" {miz|
!n. nsum (1..n) (\i. i) = (n * (n + 1)) DIV 2
proof
  (if 1 = 0 then 0 else 0) = (0 * (0 + 1)) DIV 2 by ARITH_TAC;
  nsum (1..0) (\i. i) = (0 * (0 + 1)) DIV 2 [A1]
    by ASM_REWRITE_TAC[NSUM_CLAUSES_NUMSEG];
  !n. nsum (1..n) (\i. i) = (n * (n + 1)) DIV 2
      ==> nsum (1..SUC n) (\i .i) = (SUC n * (SUC n + 1)) DIV 2
  proof
    let n be num;
    assume nsum (1..n) (\i. i) = (n * (n + 1)) DIV 2 [A2];
    (if 1 <= SUC n then (n * (n + 1)) DIV 2 + SUC n else (n * (n + 1)) DIV 2) =
      (SUC n * (SUC n + 1)) DIV 2 by ARITH_TAC;
  qed by ASM_REWRITE_TAC[NSUM_CLAUSES_NUMSEG],A2;
qed by INDUCT_TAC,A1|miz});;

let NSUM_CLAUSES_NUMSEG' = (Miz3_inline.native_theorem "@binding:miz3/Samples/talk.ml:65:4:NSUM_CLAUSES_NUMSEG':0" {miz|
!s. nsum(0..0) s = s 0 /\ !n. nsum(0..n + 1) s = nsum(0..n) s + s (n + 1)
proof
  !n. 0 <= SUC n by ARITH_TAC;
qed by NSUM_CLAUSES_NUMSEG,ADD1|miz});;

let num_INDUCTION' = (Miz3_inline.theorem "@binding:miz3/Samples/talk.ml:71:4:num_INDUCTION':0" {miz|!(P:num->bool).
    (P:num->bool) 0 /\
    (!(n:num). (P:num->bool) (n:num) ==> (P:num->bool) ((n:num) + 1))
    ==> (!(n:num). (P:num->bool) (n:num)) [1] by ACCEPT_TAC (REWRITE_RULE [ADD1] num_INDUCTION);
|miz});;

(Miz3_inline.native_theorem "@binding:miz3/Samples/talk.ml:73:0:__miz3_expression_73_0:0" {miz|
!s. (!i. s i = i) ==> !n. nsum(0..n) s = (n*(n + 1)) DIV 2
proof
  let s be num->num;
  assume !i. s i = i [A1];
  set X = \n. (nsum(0..n) s = (n*(n + 1)) DIV 2);
  nsum(0..0) s = s 0 by NSUM_CLAUSES_NUMSEG';
    .= 0 by A1;
    .= (0*(0 + 1)) DIV 2 by ARITH_TAC;
  X 0 [A2];
  now [A3] let n be num;
    assume X n;
    nsum(0..n + 1) s = (n*(n + 1)) DIV 2 + s (n + 1) by NSUM_CLAUSES_NUMSEG';
      .= (n*(n + 1)) DIV 2 + (n + 1) by A1;
    thus X (n + 1) by ARITH_TAC;
  end;
  !n. X n by MATCH_MP_TAC,num_INDUCTION',A2,A3;
qed|miz});;


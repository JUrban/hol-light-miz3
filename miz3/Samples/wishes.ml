let EXAMPLE = Miz3_inline.prove
 (`!n. nsum(0..n) (\i. i) = (n*(n + 1)) DIV 2`,
  ("@binding:miz3/Samples/wishes.ml:1:4:EXAMPLE:0", {miz|!(n:num).
    (nsum:(num->bool)->(num->num)->num) (0..(n:num))
    (\(i:num). (i:num)) =
    ((n:num) * ((n:num) + 1)) DIV 2 [1]
proof
  0 = (0 * (0 + 1)) DIV 2 [2] by ARITH_TAC;
  (nsum:(num->bool)->(num->num)->num) (0..0) (\(i:num). (i:num)) =
  (0 * (0 + 1)) DIV 2 [3]
    by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [NSUM_CLAUSES_NUMSEG]),2;
  !(n:num).
      (nsum:(num->bool)->(num->num)->num) (0..(n:num))
      (\(i:num). (i:num)) =
      ((n:num) * ((n:num) + 1)) DIV 2
      ==> (nsum:(num->bool)->(num->num)->num)
          (0..(SUC:num->num) (n:num))
          (\(i:num). (i:num)) =
          ((SUC:num->num) (n:num) * ((SUC:num->num) (n:num) + 1)) DIV 2 [4]
  proof
    let n be num;
    assume (nsum:(num->bool)->(num->num)->num) (0..(n:num))
           (\(i:num). (i:num)) =
           ((n:num) * ((n:num) + 1)) DIV 2 [5];
    (if 0 <= (SUC:num->num) (n:num)
     then ((n:num) * ((n:num) + 1)) DIV 2 + (SUC:num->num) (n:num)
     else ((n:num) * ((n:num) + 1)) DIV 2) =
    ((SUC:num->num) (n:num) * ((SUC:num->num) (n:num) + 1)) DIV 2 [6]
      by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [NSUM_CLAUSES_NUMSEG]),5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
|miz}));;

let EXAMPLE_IN_MIZAR_LIGHT = thm `;
  !n. nsum (0..n) (\i. i) = (n * (n + 1)) DIV 2 [1]
  proof
    nsum (0..0) (\i. i) = 0 [2] by NSUM_CLAUSES_NUMSEG;
      ... = (0 * (0 + 1)) DIV 2 [3] by ARITH_TAC;
    !n. nsum (0..n) (\i. i) = (n * (n + 1)) DIV 2
        ==> nsum (0..SUC n) (\i. i) = (SUC n * (SUC n + 1)) DIV 2 [4]
    proof
      let n be num;
      assume nsum (0..n) (\i. i) = (n * (n + 1)) DIV 2 [5];
    qed by #;
  qed by INDUCT_TAC from 3,4`;;

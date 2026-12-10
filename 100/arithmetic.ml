(* ========================================================================= *)
(* Sum of an arithmetic series.                                              *)
(* ========================================================================= *)

let ARITHMETIC_PROGRESSION_LEMMA = Miz3_inline.prove
 (`!n. nsum(0..n) (\i. a + d * i) = ((n + 1) * (2 * a + n * d)) DIV 2`,
  ("@binding:100/arithmetic.ml:5:4:ARITHMETIC_PROGRESSION_LEMMA:0", {miz|parameter a d be num;
!(n:num). (nsum (0..n) (\i. a + d * i) = ((n + 1) * (2 * a + n * d)) DIV 2)
proof
  nsum (0..0) (\i. a + d * i) = ((0 + 1) * (2 * a + 0 * d)) DIV 2 [base] by (ASM_REWRITE_TAC [NSUM_CLAUSES_NUMSEG] THEN ARITH_TAC);
  now [step]
    let n be num;
    assume nsum (0..n) (\i. a + d * i) = ((n + 1) * (2 * a + n * d)) DIV 2 [hyp];
    thus nsum (0..SUC n) (\i. a + d * i) =
    ((SUC n + 1) * (2 * a + SUC n * d)) DIV 2 by (ASM_REWRITE_TAC [NSUM_CLAUSES_NUMSEG] THEN ARITH_TAC), hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let ARITHMETIC_PROGRESSION = Miz3_inline.prove
 (`!n. 1 <= n
       ==> nsum(0..n-1) (\i. a + d * i) = (n * (2 * a + (n - 1) * d)) DIV 2`,
  ("@binding:100/arithmetic.ml:9:4:ARITHMETIC_PROGRESSION:0", {miz|parameter a d be num;
!(n:num). (1 <= n
==> nsum (0..n - 1) (\i. a + d * i) = (n * (2 * a + (n - 1) * d)) DIV 2)
proof
  1 <= 0
  ==> nsum (0..0 - 1) (\i. a + d * i) = (0 * (2 * a + (0 - 1) * d)) DIV 2 [base] by (REWRITE_TAC [ARITHMETIC_PROGRESSION_LEMMA; SUC_SUB1] THEN ARITH_TAC);
  now [step]
    let n be num;
    assume 1 <= n
    ==> nsum (0..n - 1) (\i. a + d * i) = (n * (2 * a + (n - 1) * d)) DIV 2 [hyp];
    thus 1 <= SUC n
    ==> nsum (0..SUC n - 1) (\i. a + d * i) =
        (SUC n * (2 * a + (SUC n - 1) * d)) DIV 2 by (REWRITE_TAC [ARITHMETIC_PROGRESSION_LEMMA; SUC_SUB1] THEN ARITH_TAC), hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

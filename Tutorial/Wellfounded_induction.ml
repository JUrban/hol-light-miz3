let NSQRT_2 = Miz3_inline.prove_block
 (`!p q. p * p = 2 * q * q ==> q = 0`,
  ("@binding:Tutorial/Wellfounded_induction.ml:1:4:NSQRT_2:0", {miz|proof
  forall p q.
      (forall m q. m < p ==> m * m = 2 * q * q ==> q = 0)
      ==> p * p = 2 * q * q
      ==> q = 0 [sufficient2]
  proof
    let p q be num;
    assume forall m q. m < p ==> m * m = 2 * q * q ==> q = 0 [hyp];
    assume p * p = 2 * q * q [hyp2];
    EVEN (p * p) <=> EVEN (2 * q * q) [fact] by AP_TERM `EVEN`, hyp2;
    now [sufficient6]
      let m be num;
      assume forall m' q. m' < 2 * m ==> m' * m' = 2 * q * q ==> q = 0 [hyp3];
      assume (2 * m) * 2 * m = 2 * q * q [hyp4];
      thus q = 0
      proof
        q < 2 * m ==> q * q = 2 * m * m ==> m = 0 [fact2] by SPECL [`q:num`; `m:num`], hyp3;
        2 * m <= q ==> q = 0 [sufficient8] by ASM_MESON_TAC
          [LE_MULT2; MULT_EQ_0; ARITH_RULE `2 * x <= x <=> x = 0`], hyp4;
        (q < 2 * m ==> q * q = 2 * m * m ==> m = 0) ==> q = 0 [sufficient7] by ASM_REWRITE_TAC
          [ARITH_RULE
             `q < 2 * m ==> q * q = 2 * m * m ==> m = 0 <=>
            (2 * m) * 2 * m = 2 * q * q ==> 2 * m <= q`], hyp4, sufficient8;
      qed by MATCH_MP_TAC, sufficient7, fact2;
    end;
    (exists m. p = 2 * m) ==> q = 0 [sufficient5] by DISCH_THEN (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC), hyp, hyp2, sufficient6;
    EVEN p ==> q = 0 [sufficient4] by REWRITE_TAC [EVEN_EXISTS], sufficient5;
    (EVEN (p * p) <=> EVEN (2 * q * q)) ==> q = 0 [sufficient3] by REWRITE_TAC [EVEN_MULT; ARITH], sufficient4;
  qed by MATCH_MP_TAC, sufficient3, fact;
  forall p.
      (forall m. m < p ==> (forall q. m * m = 2 * q * q ==> q = 0))
      ==> (forall q. p * p = 2 * q * q ==> q = 0) [sufficient] by REWRITE_TAC [RIGHT_IMP_FORALL_THM], sufficient2;
qed by MATCH_MP_TAC num_WF, sufficient;
|miz}));;

(* ========================================================================= *)
(* Derivation of Machin's formula and other similar ones.                    *)
(* ========================================================================= *)

needs "Library/transc.ml";;

let REAL_LE_1_POW2 = Miz3_inline.prove
 (`!n. &1 <= &2 pow n`,
  ("@binding:Examples/machin.ml:7:4:REAL_LE_1_POW2:0", {miz|forall n. &1 <= &2 pow n by REWRITE_TAC
  [REAL_OF_NUM_POW;
  REAL_OF_NUM_LE;
  ARITH_RULE `1 <= n <=> 0 < n`;
  EXP_LT_0;
  ARITH];
|miz}));;

let REAL_LT_1_POW2 = Miz3_inline.prove
 (`!n. &1 < &2 pow n <=> ~(n = 0)`,
  ("@binding:Examples/machin.ml:12:4:REAL_LT_1_POW2:0", {miz|forall n. &1 < &2 pow n <=> ~(n = 0)
proof
  let n be num;
  cases;
  suppose n = 0 [case_hyp];
  qed by (ASM_REWRITE_TAC [] THEN CONV_TAC REAL_RAT_REDUCE_CONV), case_hyp;
  suppose ~(n = 0) [case_hyp2];
    ~(n = 0) ==> 1 < 2 /\ 0 < n [sufficient5] by ARITH_TAC;
    1 < 2 /\ 0 < n [sufficient4] by MATCH_MP_TAC, sufficient5, case_hyp2;
    &1 < &2 /\ 0 < n [sufficient3] by REWRITE_TAC [REAL_OF_NUM_LT], sufficient4;
    &2 pow 0 < &2 pow n [sufficient2] by MATCH_MP_TAC REAL_POW_MONO_LT, sufficient3;
    &1 < &2 pow n [sufficient] by SUBST1_TAC (SYM (REAL_RAT_REDUCE_CONV `&2 pow 0`)), case_hyp2, sufficient2;
  qed by ASM_REWRITE_TAC [], case_hyp2, sufficient;
end;
|miz}));;

let REAL_POW2_CLAUSES = Miz3_inline.prove
 (`(!n. &0 <= &2 pow n) /\
   (!n. &0 < &2 pow n) /\
   (!n. &0 <= inv(&2 pow n)) /\
   (!n. &0 < inv(&2 pow n)) /\
   (!n. inv(&2 pow n) <= &1) /\
   (!n. &1 - inv(&2 pow n) <= &1) /\
   (!n. &1 <= &2 pow n) /\
   (!n. &1 < &2 pow n <=> ~(n = 0)) /\
   (!n. &0 <= &1 - inv(&2 pow n)) /\
   (!n. &0 <= &2 pow n - &1) /\
   (!n. &0 < &1 - inv(&2 pow n) <=> ~(n = 0))`,
  ("@binding:Examples/machin.ml:20:4:REAL_POW2_CLAUSES:0", {miz|(forall n. &0 <= &2 pow n) /\
(forall n. &0 < &2 pow n) /\
(forall n. &0 <= inv (&2 pow n)) /\
(forall n. &0 < inv (&2 pow n)) /\
(forall n. inv (&2 pow n) <= &1) /\
(forall n. &1 - inv (&2 pow n) <= &1) /\
(forall n. &1 <= &2 pow n) /\
(forall n. &1 < &2 pow n <=> ~(n = 0)) /\
(forall n. &0 <= &1 - inv (&2 pow n)) /\
(forall n. &0 <= &2 pow n - &1) /\
(forall n. &0 < &1 - inv (&2 pow n) <=> ~(n = 0))
proof
  forall n. inv (&2 pow n) < &1 <=> ~(n = 0) [sufficient2]
  proof
    let n be num;
    cases;
    suppose n = 0 [case_hyp];
    qed by (ASM_REWRITE_TAC [] THEN CONV_TAC REAL_RAT_REDUCE_CONV), case_hyp;
    suppose ~(n = 0) [case_hyp2];
      exists y. inv (&2 pow n) <= y /\ y < &1 [sufficient4]
      proof
        take inv (&2 pow 1);
        inv (&2 pow 1) < &1 [sufficient5] by CONV_TAC REAL_RAT_REDUCE_CONV, case_hyp2;
      qed by ASM_SIMP_TAC
        [REAL_LE_INV2;
        REAL_POW_MONO;
        REAL_POW_LT;
        REAL_OF_NUM_LT;
        ARITH;
        REAL_OF_NUM_LE;
        ARITH_RULE `1 <= n <=> ~(n = 0)`], case_hyp2, sufficient5;
      inv (&2 pow n) < &1 [sufficient3] by MATCH_MP_TAC REAL_LET_TRANS, sufficient4;
    qed by ASM_REWRITE_TAC [], case_hyp2, sufficient3;
  end;
  (forall n. &0 <= &2 pow n) /\
  (forall n. &0 < &2 pow n) /\
  (forall n. &0 <= inv (&2 pow n)) /\
  (forall n. &0 < inv (&2 pow n)) /\
  (forall n. &1 - inv (&2 pow n) <= &1) /\
  (forall n. inv (&2 pow n) < &1 <=> ~(n = 0)) [sufficient] by SIMP_TAC
    [REAL_LE_INV_EQ;
    REAL_LT_INV_EQ;
    REAL_POW_LT;
    REAL_POW_LE;
    REAL_OF_NUM_LE;
    REAL_OF_NUM_LT;
    ARITH;
    REAL_ARITH `&1 - x <= &1 <=> &0 <= x`], sufficient2;
qed by SIMP_TAC
  [REAL_LE_1_POW2; REAL_LT_1_POW2; REAL_SUB_LE; REAL_SUB_LT; REAL_INV_LE_1], sufficient;
|miz}));;

let REAL_POW2_THM = Miz3_inline.prove
 (`&0 < &2 pow n /\
   &1 <= &2 pow n /\
   (&1 < &2 pow n <=> ~(n = 0)) /\
   (&2 pow m <= &2 pow n <=> m <= n) /\
   (&2 pow m < &2 pow n <=> m < n) /\
   (inv(&2 pow m) <= inv(&2 pow n) <=> n <= m) /\
   (inv(&2 pow m) < inv(&2 pow n) <=> n < m)`,
  ("@binding:Examples/machin.ml:44:4:REAL_POW2_THM:0", {miz|parameter n m be num;
&0 < &2 pow n /\
&1 <= &2 pow n /\
(&1 < &2 pow n <=> ~(n = 0)) /\
(&2 pow m <= &2 pow n <=> m <= n) /\
(&2 pow m < &2 pow n <=> m < n) /\
(inv (&2 pow m) <= inv (&2 pow n) <=> n <= m) /\
(inv (&2 pow m) < inv (&2 pow n) <=> n < m)
proof
  forall m n. &2 pow m <= &2 pow n <=> m <= n [fact]
  proof
    let m n be num;
    &2 pow m <= &2 pow n ==> m <= n [forward2] by (CONV_TAC CONTRAPOS_CONV THEN SIMP_TAC
      [REAL_NOT_LE; REAL_NOT_LT; REAL_POW_MONO_LT; REAL_OF_NUM_LT; NOT_LE; ARITH]);
    m <= n ==> &2 pow m <= &2 pow n [backward2] by SIMP_TAC [REAL_POW_MONO; REAL_OF_NUM_LE; ARITH];
  qed by EQ_TAC, forward2, backward2;
  forall m n. inv (&2 pow m) <= inv (&2 pow n) <=> &2 pow n <= &2 pow m [sufficient4]
  proof
    let m n be num;
    inv (&2 pow m) <= inv (&2 pow n) ==> &2 pow n <= &2 pow m [forward] by (CONV_TAC CONTRAPOS_CONV THEN SIMP_TAC [REAL_NOT_LE; REAL_LT_INV2; REAL_POW2_CLAUSES]), fact;
    &2 pow n <= &2 pow m ==> inv (&2 pow m) <= inv (&2 pow n) [backward] by SIMP_TAC [REAL_LE_INV2; REAL_POW2_CLAUSES];
  qed by EQ_TAC, forward, backward;
  (inv (&2 pow m) <= inv (&2 pow n) <=> n <= m) /\
  (~(inv (&2 pow n) <= inv (&2 pow m)) <=> ~(m <= n)) [sufficient3] by SUBGOAL_THEN
    `!m n. inv(&2 pow m) <= inv(&2 pow n) <=> &2 pow n <= &2 pow m`
    (fun th -> ASM_REWRITE_TAC [th]), fact, sufficient4;
  (~(n <= m) <=> m < n) /\
  (inv (&2 pow m) <= inv (&2 pow n) <=> n <= m) /\
  (~(inv (&2 pow n) <= inv (&2 pow m)) <=> n < m) [sufficient2] by REWRITE_TAC [GSYM NOT_LE], sufficient3;
  (&2 pow m <= &2 pow n <=> m <= n) /\
  (&2 pow m < &2 pow n <=> m < n) /\
  (inv (&2 pow m) <= inv (&2 pow n) <=> n <= m) /\
  (inv (&2 pow m) < inv (&2 pow n) <=> n < m) [sufficient] by ASM_REWRITE_TAC [GSYM REAL_NOT_LE], fact, sufficient2;
qed by REWRITE_TAC [REAL_POW2_CLAUSES], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Compound errors given bounds in assumptions.                              *)
(* ------------------------------------------------------------------------- *)

let BOUND_SUMPROD_RULE =
  let pth_add = REAL_ARITH
    `abs(x1) <= b1 /\ abs(x2) <= b2 ==> abs(x1 + x2) <= b1 + b2`
  and pth_sub = REAL_ARITH
    `abs(x1) <= b1 /\ abs(x2) <= b2 ==> abs(x1 - x2) <= b1 + b2`
  and pth_mul = Miz3_inline.prove
   (`abs(x1) <= b1 /\ abs(x2) <= b2 ==> abs(x1 * x2) <= b1 * b2`,
    ("@binding:Examples/machin.ml:76:16:__miz3_local_3249:0", {miz|parameter x1 x2 b1 b2 be real;
abs x1 <= b1 /\ abs x2 <= b2 ==> abs (x1 * x2) <= b1 * b2 by (REWRITE_TAC [REAL_ABS_MUL] THEN SIMP_TAC [REAL_LE_MUL2; REAL_ABS_POS]);
|miz}))
  and pth_neg = REAL_ARITH
    `abs(x1) <= b1 ==> abs(--x1) <= b1`
  and pth_pow = Miz3_inline.prove
   (`abs(x) <= b1 ==> abs(x pow n) <= b1 pow n`,
    ("@binding:Examples/machin.ml:82:16:__miz3_local_3481:0", {miz|parameter x b1 be real;
parameter n be num;
abs x <= b1 ==> abs (x pow n) <= b1 pow n
proof
  assume abs x <= b1 [hyp];
  &0 <= abs x /\ abs x <= b1 [sufficient2] by ASM_REWRITE_TAC [REAL_ABS_POS], hyp;
  abs x pow n <= b1 pow n [sufficient] by MATCH_MP_TAC REAL_POW_LE2, sufficient2;
qed by ASM_REWRITE_TAC [REAL_ABS_POW], hyp, sufficient;
|miz}))
  and pth_abs = REAL_ARITH `abs(x) <= b ==> abs(abs(x)) <= b`
  and pth_triv = REAL_ARITH `abs(x) <= abs(x)`
  and n_tm = `n:num` in
  let rec BOUND_SUMPROD_RULE (asl,w) =
    let tm = rator w in
    try tryfind (fun (_,th) -> if rator(concl th) = tm then th
                               else fail()) asl
    with Failure _ -> try
        let pth,th = tryfind
          (fun pth -> pth,PART_MATCH (rator o rand) pth tm)
          [pth_neg; pth_abs] in
        let th1 = BOUND_SUMPROD_RULE (asl,lhand(concl th)) in
        MATCH_MP pth th1
    with Failure _ -> try
        let pth = INST [funpow 3 rand tm,n_tm] pth_pow in
        let th = PART_MATCH (rator o rand) pth tm in
        let th1 = BOUND_SUMPROD_RULE (asl,lhand(concl th)) in
        MATCH_MP (INST [funpow 3 rand tm,n_tm] pth_pow) th1
    with Failure _ -> try
        let pth,th = tryfind
          (fun pth -> pth,PART_MATCH (rator o rand) pth tm)
          [pth_add; pth_sub; pth_mul] in
        let trm = lhand(concl th) in
        let th1 = BOUND_SUMPROD_RULE (asl,lhand trm)
        and th2 = BOUND_SUMPROD_RULE (asl,rand trm) in
        MATCH_MP pth (CONJ th1 th2)
    with Failure _ ->
        PART_MATCH rator pth_triv tm in
  BOUND_SUMPROD_RULE;;

let BOUND_SUMPROD_TAC =
  let tac =
    let pth =
      REAL_ARITH `x <= a ==> (!b. a <= b ==> x <= b) /\
                             (!b. a < b ==> x < b)` in
    fun th ->
      let th1,th2 = CONJ_PAIR(MATCH_MP pth th) in
      MATCH_MP_TAC th1 ORELSE MATCH_MP_TAC th2
  and le_tm = `(<=):real->real->bool` in
  fun (asl,w as gl) ->
    let l,r = dest_comb w in
    let gv = genvar(type_of r) in
    let tm = mk_comb(mk_comb(le_tm,rand l),gv) in
    let th = BOUND_SUMPROD_RULE(asl,tm) in
    tac th gl;;

(* ------------------------------------------------------------------------- *)
(* Power series for atn.                                                     *)
(* ------------------------------------------------------------------------- *)

let REAL_ATN_POWSER_SUMMABLE = Miz3_inline.prove
 (`!x. abs(x) < &1
       ==> summable (\n. (if EVEN n then &0
                          else --(&1) pow ((n - 1) DIV 2) / &n) * x pow n)`,
  ("@binding:Examples/machin.ml:136:4:REAL_ATN_POWSER_SUMMABLE:0", {miz|!x. (abs x < &1
==> summable
    (\n.
         (if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n) *
         x pow n))
proof
  let x be real;
  assume abs x < &1 [hyp];
  exists g.
      (exists N.
           forall n.
               n >= N
               ==> abs
                   ((\n.
                         (if EVEN n
                          then &0
                          else -- &1 pow ((n - 1) DIV 2) / &n) *
                         x pow n)
                   n) <=
                   g n) /\
      summable g [sufficient]
  proof
    take \n. abs x pow n;
    thus exists N.
        forall n.
            n >= N
            ==> abs
                ((\n.
                      (if EVEN n
                       then &0
                       else -- &1 pow ((n - 1) DIV 2) / &n) *
                      x pow n)
                n) <=
                (\n. abs x pow n) n
    proof
      take 0;
      let n be num;
      assume n >= 0 [hyp2];
      abs ((if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n) * x pow n) <=
      abs x pow n [sufficient4]
      proof
        cases;
        suppose EVEN n [case_hyp];
        qed by (ASM_REWRITE_TAC [] THEN SIMP_TAC [REAL_POW_LE; REAL_MUL_LZERO; REAL_ABS_POS; REAL_ABS_NUM]), hyp, hyp2, case_hyp;
        suppose ~EVEN n [case_hyp2];
          &0 < &n /\ abs x pow n <= abs x pow n * &n [sufficient10]
          proof
            thus &0 < &n by ASM_MESON_TAC [REAL_OF_NUM_LT; EVEN; LT_NZ], hyp, hyp2, case_hyp2;
            thus abs x pow n <= abs x pow n * &n
            proof
              &0 <= abs x pow n /\ &1 <= &n [sufficient12] by (SIMP_TAC [REAL_POW_LE; REAL_ABS_POS] THEN ASM_MESON_TAC
                [REAL_OF_NUM_LE; EVEN; ARITH_RULE `1 <= n <=> ~(n = 0)`]), hyp, hyp2, case_hyp2;
              abs x pow n * &1 <= abs x pow n * &n [sufficient11] by MATCH_MP_TAC REAL_LE_LMUL, sufficient12;
            qed by GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID], hyp, hyp2, case_hyp2, sufficient11;
          end;
          abs x pow n / &n <= abs x pow n [sufficient9] by MATCH_MP_TAC REAL_LE_LDIV, sufficient10;
          abs x pow n * inv (&n) <= abs x pow n [sufficient8] by REWRITE_TAC [GSYM real_div], sufficient9;
          inv (&n) * abs x pow n <= abs x pow n [sufficient7] by ONCE_REWRITE_TAC [REAL_MUL_SYM], sufficient8;
          &1 / &n * abs x pow n <= abs x pow n [sufficient6] by REWRITE_TAC [real_div; REAL_MUL_LID], sufficient7;
          abs (&1) pow ((n - 1) DIV 2) / abs (&n) * abs x pow n <= abs x pow n [sufficient5] by REWRITE_TAC [REAL_ABS_NUM; REAL_POW_ONE; REAL_MUL_LID], sufficient6;
          abs (-- &1 pow ((n - 1) DIV 2) / &n * x pow n) <= abs x pow n [reduced] by REWRITE_TAC [REAL_ABS_MUL; REAL_ABS_DIV; REAL_ABS_NEG; REAL_ABS_POW], sufficient5;
        qed by REWRITE_TAC, case_hyp2, reduced;
      end;
    qed by REWRITE_TAC [], sufficient4;
    thus summable (\n. abs x pow n)
    proof
      exists s. (\n. abs x pow n) sums s [sufficient2]
      proof
        take inv (&1 - abs x);
        abs (abs x) < &1 [sufficient3] by ASM_REWRITE_TAC [REAL_ABS_ABS], hyp;
      qed by MATCH_MP_TAC GP, sufficient3;
    qed by REWRITE_TAC [summable], sufficient2;
  end;
qed by MATCH_MP_TAC SER_COMPAR, sufficient;
|miz}));;

let REAL_ATN_POWSER_DIFFS_SUMMABLE = Miz3_inline.prove
 (`!x. abs(x) < &1
       ==> summable (\n. diffs (\n. (if EVEN n then &0
                                     else --(&1) pow ((n - 1) DIV 2) / &n)) n *
                         x pow n)`,
  ("@binding:Examples/machin.ml:159:4:REAL_ATN_POWSER_DIFFS_SUMMABLE:0", {miz|!x. (abs x < &1
==> summable
    (\n.
         diffs
         (\n. if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n)
         n *
         x pow n))
proof
  let x be real;
  assume abs x < &1 [hyp];
  exists g.
      (exists N.
           forall n.
               n >= N
               ==> abs
                   ((\n.
                         (&(SUC n) *
                          (if EVEN (SUC n)
                           then &0
                           else -- &1 pow ((SUC n - 1) DIV 2) / &(SUC n))) *
                         x pow n)
                   n) <=
                   g n) /\
      summable g [sufficient2]
  proof
    take \n. abs x pow n;
    thus exists N.
        forall n.
            n >= N
            ==> abs
                ((\n.
                      (&(SUC n) *
                       (if EVEN (SUC n)
                        then &0
                        else -- &1 pow ((SUC n - 1) DIV 2) / &(SUC n))) *
                      x pow n)
                n) <=
                (\n. abs x pow n) n
    proof
      take 0;
      let n be num;
      assume n >= 0 [hyp2];
      abs
      ((&(SUC n) *
        (if EVEN (SUC n)
         then &0
         else -- &1 pow ((SUC n - 1) DIV 2) / &(SUC n))) *
       x pow n) <=
      abs x pow n [sufficient5]
      proof
        cases;
        suppose EVEN (SUC n) [case_hyp];
        qed by (ASM_REWRITE_TAC [] THEN SIMP_TAC
          [REAL_POW_LE; REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_ABS_POS; REAL_ABS_NUM]), hyp, hyp2, case_hyp;
        suppose ~EVEN (SUC n) [case_hyp2];
          abs (-- &1 pow ((SUC n - 1) DIV 2) * x pow n) <= abs x pow n [sufficient6] by REWRITE_TAC [REAL_ABS_MUL; REAL_ABS_DIV; REAL_ABS_NEG; REAL_ABS_POW; REAL_ABS_NUM; REAL_POW_ONE; REAL_MUL_LID; REAL_LE_REFL];
          abs ((&(SUC n) * -- &1 pow ((SUC n - 1) DIV 2) / &(SUC n)) * x pow n) <=
          abs x pow n [reduced] by SIMP_TAC [REAL_MUL_ASSOC; REAL_DIV_LMUL; REAL_OF_NUM_EQ; NOT_SUC], hyp, hyp2, case_hyp2, sufficient6;
        qed by REWRITE_TAC, case_hyp2, reduced;
      end;
    qed by REWRITE_TAC [], sufficient5;
    thus summable (\n. abs x pow n)
    proof
      exists s. (\n. abs x pow n) sums s [sufficient3]
      proof
        take inv (&1 - abs x);
        abs (abs x) < &1 [sufficient4] by ASM_REWRITE_TAC [REAL_ABS_ABS], hyp;
      qed by MATCH_MP_TAC GP, sufficient4;
    qed by REWRITE_TAC [summable], sufficient3;
  end;
  summable
  (\n.
       (&(SUC n) *
        (if EVEN (SUC n)
         then &0
         else -- &1 pow ((SUC n - 1) DIV 2) / &(SUC n))) *
       x pow n) [sufficient] by MATCH_MP_TAC SER_COMPAR, sufficient2;
qed by REWRITE_TAC [diffs], sufficient;
|miz}));;

let REAL_ATN_POWSER_DIFFS_SUM = Miz3_inline.prove
 (`!x. abs(x) < &1
       ==> (\n. diffs (\n. (if EVEN n then &0
                            else --(&1) pow ((n - 1) DIV 2) / &n)) n * x pow n)
           sums (inv(&1 + x pow 2))`,
  ("@binding:Examples/machin.ml:178:4:REAL_ATN_POWSER_DIFFS_SUM:0", {miz|!x. (abs x < &1
==> (\n.
         diffs
         (\n. if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n)
         n *
         x pow n) sums
    inv (&1 + x pow 2))
proof
  let x be real;
  assume abs x < &1 [hyp];
  summable
  (\n.
       diffs (\n. if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n)
       n *
       x pow n) [fact] by MATCH_MP REAL_ATN_POWSER_DIFFS_SUMMABLE, hyp;
  (\n.
       sum (2 * n,2)
       (\n.
            diffs
            (\n. if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n)
            n *
            x pow n)) =
  (\n. --(x pow 2) pow n) [first]
  proof
    now [sufficient3]
      let n be num;
      thus sum (2 * n,2)
      (\n.
           diffs (\n. if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n)
           n *
           x pow n) =
      --(x pow 2) pow n
      proof
        -- &1 pow n * x pow 2 pow n = --(x pow 2) pow n [sufficient9] by REWRITE_TAC [GSYM REAL_POW_MUL; REAL_MUL_LNEG; REAL_MUL_LID];
        -- &1 pow n * x pow (2 * n) = --(x pow 2) pow n [sufficient8] by ONCE_REWRITE_TAC [GSYM REAL_POW_POW], sufficient9;
        (&(SUC (2 * n)) * -- &1 pow n / &(SUC (2 * n))) * x pow (2 * n) =
        --(x pow 2) pow n [sufficient7] by SIMP_TAC [REAL_MUL_ASSOC; REAL_DIV_LMUL; REAL_OF_NUM_EQ; NOT_SUC], hyp, sufficient8;
        (&(SUC (2 * n)) * -- &1 pow ((SUC (2 * n) - 1) DIV 2) / &(SUC (2 * n))) *
        x pow (2 * n) =
        --(x pow 2) pow n [sufficient6] by SIMP_TAC [ARITH_RULE `SUC n - 1 = n`; DIV_MULT; ARITH_EQ], hyp, sufficient7;
        (&0 +
         (&(SUC (2 * n)) *
          -- &1 pow ((SUC (2 * n) - 1) DIV 2) / &(SUC (2 * n))) *
         x pow (2 * n)) +
        (&(SUC (SUC (2 * n))) * &0) * x pow SUC (2 * n) =
        --(x pow 2) pow n [sufficient5] by REWRITE_TAC [REAL_ADD_LID; REAL_ADD_RID; REAL_MUL_LZERO; REAL_MUL_RZERO], sufficient6;
        sum (2 * n,SUC (SUC 0))
        (\n.
             diffs (\n. if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n)
             n *
             x pow n) =
        --(x pow 2) pow n [sufficient4] by REWRITE_TAC [sum; diffs; ADD_CLAUSES; EVEN_MULT; ARITH_EVEN; EVEN], sufficient5;
      qed by CONV_TAC (LAND_CONV (LAND_CONV (RAND_CONV (TOP_DEPTH_CONV num_CONV)))), hyp, sufficient4;
    end;
  qed by ABS_TAC, hyp, sufficient3;
  (\n. --(x pow 2) pow n) sums
  suminf
  (\n.
       diffs (\n. if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n)
       n *
       x pow n)
  ==> (\n.
           diffs
           (\n. if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n)
           n *
           x pow n) sums
      suminf
      (\n.
           diffs
           (\n. if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n)
           n *
           x pow n)
  ==> (\n.
           diffs
           (\n. if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n)
           n *
           x pow n) sums
      inv (&1 + x pow 2) [second]
  proof
    (\n. --(x pow 2) pow n) sums inv (&1 + x pow 2) [first2]
    proof
      abs x pow 2 < &1 [sufficient12] by (GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN ASM_SIMP_TAC [REAL_POW_2; REAL_LT_MUL2; REAL_ABS_POS]), hyp;
      abs (--(x pow 2)) < &1 [sufficient11] by REWRITE_TAC [REAL_ABS_NEG; REAL_ABS_POW], sufficient12;
      (\n. --(x pow 2) pow n) sums inv (&1 - --(x pow 2)) [sufficient10] by MATCH_MP_TAC GP, sufficient11;
    qed by ONCE_REWRITE_TAC [REAL_ARITH `&1 + x = &1 - (--x)`], sufficient10;
    (\n. --(x pow 2) pow n) sums inv (&1 + x pow 2)
    ==> (\n. --(x pow 2) pow n) sums
        suminf
        (\n.
             diffs
             (\n. if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n)
             n *
             x pow n)
    ==> (\n.
             diffs
             (\n. if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n)
             n *
             x pow n) sums
        suminf
        (\n.
             diffs
             (\n. if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n)
             n *
             x pow n)
    ==> (\n.
             diffs
             (\n. if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n)
             n *
             x pow n) sums
        inv (&1 + x pow 2) [second2] by MESON_TAC [SUM_UNIQ], hyp;
  qed by SUBGOAL_THEN `(\n. --(x pow 2) pow n) sums inv (&1 + x pow 2)`
    MP_TAC, hyp, first2, second2;
  (\n.
       sum (2 * n,2)
       (\n.
            diffs
            (\n. if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n)
            n *
            x pow n)) sums
  suminf
  (\n.
       diffs (\n. if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n)
       n *
       x pow n)
  ==> (\n.
           diffs
           (\n. if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n)
           n *
           x pow n) sums
      suminf
      (\n.
           diffs
           (\n. if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n)
           n *
           x pow n)
  ==> (\n.
           diffs
           (\n. if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n)
           n *
           x pow n) sums
      inv (&1 + x pow 2) [sufficient2] by SUBGOAL_THEN
    `(\n. sum (2 * n,2) (\n. diffs
        (\n. (if EVEN n then &0
              else --(&1) pow ((n - 1) DIV 2) / &n)) n * x pow n)) =
      (\n. --(x pow 2) pow n)`
    SUBST1_TAC, hyp, first, second;
  summable
  (\n.
       diffs (\n. if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n)
       n *
       x pow n)
  ==> (\n.
           diffs
           (\n. if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n)
           n *
           x pow n) sums
      inv (&1 + x pow 2) [sufficient] by DISCH_THEN
    (fun th ->
       then_ (MP_TAC (MATCH_MP SUMMABLE_SUM th))
         (MP_TAC (MATCH_MP SER_PAIR th))), hyp, sufficient2;
qed by MATCH_MP_TAC, sufficient, fact;
|miz}));;

let REAL_ATN_POWSER_DIFFS_DIFFS_SUMMABLE = Miz3_inline.prove
 (`!x. abs(x) < &1
       ==> summable
             (\n. diffs (diffs
                 (\n. (if EVEN n then &0
                       else --(&1) pow ((n - 1) DIV 2) / &n))) n * x pow n)`,
  ("@binding:Examples/machin.ml:211:4:REAL_ATN_POWSER_DIFFS_DIFFS_SUMMABLE:0", {miz|!x. (abs x < &1
==> summable
    (\n.
         diffs
         (diffs
         (\n. if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n))
         n *
         x pow n))
proof
  let x be real;
  assume abs x < &1 [hyp];
  exists g.
      (exists N.
           forall n.
               n >= N
               ==> abs
                   ((\n.
                         (&(SUC n) *
                          &(SUC (SUC n)) *
                          (if EVEN (SUC (SUC n))
                           then &0
                           else -- &1 pow ((SUC (SUC n) - 1) DIV 2) /
                                &(SUC (SUC n)))) *
                         x pow n)
                   n) <=
                   g n) /\
      summable g [sufficient2]
  proof
    take \n. &(SUC n) * abs x pow n;
    thus exists N.
        forall n.
            n >= N
            ==> abs
                ((\n.
                      (&(SUC n) *
                       &(SUC (SUC n)) *
                       (if EVEN (SUC (SUC n))
                        then &0
                        else -- &1 pow ((SUC (SUC n) - 1) DIV 2) /
                             &(SUC (SUC n)))) *
                      x pow n)
                n) <=
                (\n. &(SUC n) * abs x pow n) n
    proof
      take 0;
      let n be num;
      assume n >= 0 [hyp9];
      &(SUC (SUC n)) *
      abs
      (if EVEN (SUC (SUC n))
       then &0
       else -- &1 pow ((SUC (SUC n) - 1) DIV 2) / &(SUC (SUC n))) *
      abs (x pow n) <=
      abs x pow n [sufficient30]
      proof
        cases;
        suppose EVEN (SUC (SUC n)) [case_hyp3];
        qed by (ASM_REWRITE_TAC [] THEN SIMP_TAC
          [REAL_POW_LE; REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_ABS_POS; REAL_ABS_NUM]), hyp, hyp9, case_hyp3;
        suppose ~EVEN (SUC (SUC n)) [case_hyp4];
          abs (-- &1 pow ((SUC (SUC n) - 1) DIV 2)) * abs (x pow n) <=
          abs x pow n [sufficient32] by REWRITE_TAC
            [REAL_ABS_POW;
            REAL_ABS_NEG;
            REAL_POW_ONE;
            REAL_MUL_LID;
            REAL_ABS_NUM;
            REAL_LE_REFL];
          (&(SUC (SUC n)) *
           abs (-- &1 pow ((SUC (SUC n) - 1) DIV 2)) / &(SUC (SUC n))) *
          abs (x pow n) <=
          abs x pow n [sufficient31] by SIMP_TAC [REAL_DIV_LMUL; REAL_OF_NUM_EQ; NOT_SUC], hyp, hyp9, case_hyp4, sufficient32;
          &(SUC (SUC n)) *
          abs (-- &1 pow ((SUC (SUC n) - 1) DIV 2) / &(SUC (SUC n))) *
          abs (x pow n) <=
          abs x pow n [reduced] by REWRITE_TAC [REAL_ABS_DIV; REAL_ABS_NUM; REAL_MUL_ASSOC], sufficient31;
        qed by REWRITE_TAC, case_hyp4, reduced;
      end;
      &0 <= &(SUC n) /\
      &(SUC (SUC n)) *
      abs
      (if EVEN (SUC (SUC n))
       then &0
       else -- &1 pow ((SUC (SUC n) - 1) DIV 2) / &(SUC (SUC n))) *
      abs (x pow n) <=
      abs x pow n [sufficient29] by REWRITE_TAC [REAL_POS], sufficient30;
      &(SUC n) *
      &(SUC (SUC n)) *
      abs
      (if EVEN (SUC (SUC n))
       then &0
       else -- &1 pow ((SUC (SUC n) - 1) DIV 2) / &(SUC (SUC n))) *
      abs (x pow n) <=
      &(SUC n) * abs x pow n [sufficient28] by MATCH_MP_TAC REAL_LE_LMUL, sufficient29;
    qed by REWRITE_TAC [REAL_ABS_NUM; REAL_ABS_MUL; GSYM REAL_MUL_ASSOC], sufficient28;
    thus summable (\n. &(SUC n) * abs x pow n)
    proof
      exists c. abs x < c /\ c < &1 [first]
      proof
        take (&1 + abs x) / &2;
        abs x < &1 ==> abs x * &2 < &1 + abs x /\ &1 + abs x < &1 * &2 [sufficient5] by REAL_ARITH_TAC;
        abs x * &2 < &1 + abs x /\ &1 + abs x < &1 * &2 [sufficient4] by MATCH_MP_TAC, sufficient5, hyp;
      qed by SIMP_TAC [REAL_LT_LDIV_EQ; REAL_LT_RDIV_EQ; REAL_OF_NUM_LT; ARITH], hyp, sufficient4;
      now [second]
        let c be real;
        assume abs x < c [hyp2];
        assume c < &1 [hyp3];
        thus exists c N.
            c < &1 /\
            (forall n.
                 n >= N
                 ==> abs ((\n. &(SUC n) * abs x pow n) (SUC n)) <=
                     c * abs ((\n. &(SUC n) * abs x pow n) n))
        proof
          exists N. forall n. n >= N ==> &(SUC (SUC n)) * abs x <= &(SUC n) * c [first2]
          proof
            cases;
            suppose x = &0 [case_hyp];
              exists N. forall n. n >= N ==> &0 <= &(SUC n) * c [sufficient8]
              proof
                take 0;
                let n be num;
                assume n >= 0 [hyp4];
                abs x < c ==> &0 <= c [sufficient11] by REAL_ARITH_TAC, hyp, hyp3, case_hyp, hyp4;
                &0 <= c [sufficient10] by MATCH_MP_TAC, sufficient11, hyp2;
                &0 <= &(SUC n) /\ &0 <= c [sufficient9] by REWRITE_TAC [REAL_POS], sufficient10;
              qed by MATCH_MP_TAC REAL_LE_MUL, sufficient9;
            qed by ASM_REWRITE_TAC [REAL_ABS_NUM; REAL_MUL_RZERO], hyp, hyp2, hyp3, case_hyp, sufficient8;
            suppose ~(x = &0) [case_hyp2];
              exists N. &1 <= &N * (c / abs x - &1) [first3] by ASM_SIMP_TAC
                [GSYM REAL_LE_LDIV_EQ;
                REAL_LT_SUB_LADD;
                REAL_ADD_LID;
                REAL_LT_RDIV_EQ;
                GSYM REAL_ABS_NZ;
                REAL_MUL_LID;
                REAL_ARCH_SIMPLE], hyp2, case_hyp2;
              now [second2]
                let N be num;
                assume &1 <= &N * (c / abs x - &1) [hyp5];
                thus exists N. forall n. n >= N ==> &1 <= (&n + &1) * (c / abs x - &1)
                proof
                  forall n. N <= n ==> &1 <= (&n + &1) * (c / abs x - &1) [sufficient19]
                  proof
                    let n be num;
                    assume N <= n [hyp6];
                    &0 <= c / abs x - &1 [sufficient22] by (REWRITE_TAC [REAL_LE_SUB_LADD; REAL_ADD_LID] THEN ASM_SIMP_TAC
                      [REAL_LE_RDIV_EQ; GSYM REAL_ABS_NZ; REAL_MUL_LID; REAL_LT_IMP_LE]), hyp, hyp2, hyp3, case_hyp2, hyp5, hyp6;
                    &N <= &n + &1 /\ &0 <= c / abs x - &1 [sufficient21] by ASM_SIMP_TAC
                      [REAL_ARITH `a <= b ==> a <= b + &1`;
                      REAL_OF_NUM_LE;
                      REAL_LE_RADD], hyp, hyp2, hyp3, case_hyp2, hyp5, hyp6, sufficient22;
                    &N * (c / abs x - &1) <= (&n + &1) * (c / abs x - &1) [sufficient20] by MATCH_MP_TAC REAL_LE_RMUL, sufficient21;
                  qed by FIRST_ASSUM
                    ((o) MATCH_MP_TAC
                       (MATCH_MP (REAL_ARITH `&1 <= x ==> x <= y ==> &1 <= y`))), hyp, hyp2, hyp3, case_hyp2, hyp5, hyp6, sufficient20;
                  forall n. n >= N ==> &1 <= (&n + &1) * (c / abs x - &1) [sufficient18] by REWRITE_TAC [GE], sufficient19;
                qed by EXISTS_TAC `N:num`, hyp, hyp2, hyp3, case_hyp2, hyp5, sufficient18;
              end;
              exists N. forall n. n >= N ==> &1 <= (&n + &1) * (c / abs x - &1) [sufficient17] by SUBGOAL_THEN `?N. &1 <= &N * (c / abs x - &1)` STRIP_ASSUME_TAC, hyp, hyp2, hyp3, case_hyp2, first3, second2;
              exists N.
                  forall n. n >= N ==> &1 <= (&n + &1) * c / abs x - (&n + &1) * &1 [sufficient16] by REWRITE_TAC [GSYM REAL_SUB_LDISTRIB], sufficient17;
              exists N. forall n. n >= N ==> (&n + &1) + &1 <= (&n + &1) * c / abs x [sufficient15] by ONCE_REWRITE_TAC [REAL_ARITH `x + &1 <= y <=> &1 <= y - x * &1`], sufficient16;
              exists N. forall n. n >= N ==> &(SUC (SUC n)) <= &(SUC n) * c / abs x [sufficient14] by REWRITE_TAC [ADD1; GSYM REAL_OF_NUM_ADD], sufficient15;
              exists N.
                  forall n. n >= N ==> &(SUC (SUC n)) <= &(SUC n) * c * inv (abs x) [sufficient13] by REWRITE_TAC [GSYM real_div], sufficient14;
              exists N. forall n. n >= N ==> &(SUC (SUC n)) <= (&(SUC n) * c) / abs x [sufficient12] by REWRITE_TAC [real_div; GSYM REAL_MUL_ASSOC], sufficient13;
            qed by ASM_SIMP_TAC [GSYM REAL_LE_RDIV_EQ; GSYM REAL_ABS_NZ], hyp, hyp2, hyp3, case_hyp2, sufficient12;
          end;
          now [second3]
            let N be num;
            assume forall n. n >= N ==> &(SUC (SUC n)) * abs x <= &(SUC n) * c [hyp7];
            thus exists N.
                forall n.
                    n >= N
                    ==> abs (&(SUC (SUC n)) * abs x pow SUC n) <=
                        c * abs (&(SUC n) * abs x pow n)
            proof
              forall n.
                  n >= N
                  ==> abs (&(SUC (SUC n)) * abs x pow SUC n) <=
                      c * abs (&(SUC n) * abs x pow n) [sufficient23]
              proof
                let n be num;
                assume n >= N [hyp8];
                &(SUC (SUC n)) * abs x <= c * &(SUC n) [sufficient27] by (GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN ASM_SIMP_TAC []), hyp, hyp2, hyp3, hyp7, hyp8;
                abs (&(SUC (SUC n))) * abs (abs x) <= c * abs (&(SUC n)) [sufficient26] by REWRITE_TAC [REAL_ABS_NUM; REAL_ABS_ABS], sufficient27;
                abs (&(SUC (SUC n))) * abs (abs x) <= c * abs (&(SUC n)) /\
                &0 <= abs (abs x pow n) [sufficient25] by REWRITE_TAC [REAL_ABS_POS], sufficient26;
                (abs (&(SUC (SUC n))) * abs (abs x)) * abs (abs x pow n) <=
                (c * abs (&(SUC n))) * abs (abs x pow n) [sufficient24] by MATCH_MP_TAC REAL_LE_RMUL, sufficient25;
              qed by REWRITE_TAC [real_pow; REAL_ABS_MUL; REAL_MUL_ASSOC], sufficient24;
            qed by EXISTS_TAC `N:num`, hyp, hyp2, hyp3, hyp7, sufficient23;
          end;
          exists N.
              forall n.
                  n >= N
                  ==> abs (&(SUC (SUC n)) * abs x pow SUC n) <=
                      c * abs (&(SUC n) * abs x pow n) [sufficient7] by SUBGOAL_THEN
            `?N. !n. n >= N ==> &(SUC(SUC n)) * abs(x) <= &(SUC n) * c`
            STRIP_ASSUME_TAC, hyp, hyp2, hyp3, first2, second3;
          exists N.
              c < &1 /\
              (forall n.
                   n >= N
                   ==> abs ((\n. &(SUC n) * abs x pow n) (SUC n)) <=
                       c * abs ((\n. &(SUC n) * abs x pow n) n)) [sufficient6] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, sufficient7;
        qed by EXISTS_TAC `c:real`, hyp, hyp2, hyp3, sufficient6;
      end;
      exists c N.
          c < &1 /\
          (forall n.
               n >= N
               ==> abs ((\n. &(SUC n) * abs x pow n) (SUC n)) <=
                   c * abs ((\n. &(SUC n) * abs x pow n) n)) [sufficient3] by SUBGOAL_THEN `?c. abs(x) < c /\ c < &1` STRIP_ASSUME_TAC, hyp, first, second;
    qed by MATCH_MP_TAC SER_RATIO, sufficient3;
  end;
  summable
  (\n.
       (&(SUC n) *
        &(SUC (SUC n)) *
        (if EVEN (SUC (SUC n))
         then &0
         else -- &1 pow ((SUC (SUC n) - 1) DIV 2) / &(SUC (SUC n)))) *
       x pow n) [sufficient] by MATCH_MP_TAC SER_COMPAR, sufficient2;
qed by REWRITE_TAC [diffs], sufficient;
|miz}));;

let REAL_ATN_POWSER_DIFFL = Miz3_inline.prove
 (`!x. abs(x) < &1
       ==> ((\x. suminf (\n. (if EVEN n then &0
                              else --(&1) pow ((n - 1) DIV 2) / &n) * x pow n))
            diffl (inv(&1 + x pow 2))) x`,
  ("@binding:Examples/machin.ml:270:4:REAL_ATN_POWSER_DIFFL:0", {miz|!x. (abs x < &1
==> ((\x.
          suminf
          (\n.
               (if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n) *
               x pow n)) diffl
     inv (&1 + x pow 2))
    x)
proof
  let x be real;
  assume abs x < &1 [hyp];
  (\n.
       diffs (\n. if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n)
       n *
       x pow n) sums
  inv (&1 + x pow 2) [fact] by MATCH_MP REAL_ATN_POWSER_DIFFS_SUM, hyp;
  exists K. abs x < abs K /\ abs K < &1 [first]
  proof
    take (&1 + abs x) / &2;
    abs x < &1
    ==> abs x * &2 < abs (&1 + abs x) /\ abs (&1 + abs x) < &1 * &2 [sufficient5] by REAL_ARITH_TAC;
    abs x * &2 < abs (&1 + abs x) /\ abs (&1 + abs x) < &1 * &2 [sufficient4] by MATCH_MP_TAC, sufficient5, hyp;
  qed by SIMP_TAC
    [REAL_LT_LDIV_EQ;
    REAL_ABS_DIV;
    REAL_ABS_NUM;
    REAL_LT_RDIV_EQ;
    REAL_OF_NUM_LT;
    ARITH], hyp, sufficient4;
  now [second]
    let K be real;
    assume abs x < abs K [hyp2];
    assume abs K < &1 [hyp3];
    thus exists K.
        summable
        (\n.
             (if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n) *
             K pow n) /\
        summable
        (\n.
             diffs
             (\n. if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n)
             n *
             K pow n) /\
        summable
        (\n.
             diffs
             (diffs
             (\n. if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n))
             n *
             K pow n) /\
        abs x < abs K
    proof
      summable
      (\n. (if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n) * K pow n) /\
      summable
      (\n.
           diffs (\n. if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n)
           n *
           K pow n) /\
      summable
      (\n.
           diffs
           (diffs
           (\n. if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n))
           n *
           K pow n) [sufficient7] by ASM_SIMP_TAC
        [REAL_ATN_POWSER_SUMMABLE;
        REAL_ATN_POWSER_DIFFS_SUMMABLE;
        REAL_ATN_POWSER_DIFFS_DIFFS_SUMMABLE], hyp3;
      summable
      (\n. (if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n) * K pow n) /\
      summable
      (\n.
           diffs (\n. if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n)
           n *
           K pow n) /\
      summable
      (\n.
           diffs
           (diffs
           (\n. if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n))
           n *
           K pow n) /\
      abs x < abs K [sufficient6] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, sufficient7;
    qed by EXISTS_TAC `K:real`, hyp, hyp2, hyp3, sufficient6;
  end;
  exists K.
      summable
      (\n.
           (if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n) *
           K pow n) /\
      summable
      (\n.
           diffs
           (\n. if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n)
           n *
           K pow n) /\
      summable
      (\n.
           diffs
           (diffs
           (\n. if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n))
           n *
           K pow n) /\
      abs x < abs K [sufficient3] by SUBGOAL_THEN `?K. abs(x) < abs(K) /\ abs(K) < &1`
    STRIP_ASSUME_TAC, hyp, first, second;
  ((\x.
        suminf
        (\n.
             (if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n) *
             x pow n)) diffl
   suminf
   (\n.
        diffs (\n. if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n)
        n *
        x pow n))
  x [sufficient2] by MATCH_MP_TAC TERMDIFF, sufficient3;
  (\n.
       diffs (\n. if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n)
       n *
       x pow n) sums
  inv (&1 + x pow 2)
  ==> ((\x.
            suminf
            (\n.
                 (if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n) *
                 x pow n)) diffl
       inv (&1 + x pow 2))
      x [sufficient] by DISCH_THEN ((o) SUBST1_TAC (MATCH_MP SUM_UNIQ)), hyp, sufficient2;
qed by MATCH_MP_TAC, sufficient, fact;
|miz}));;

let REAL_ATN_POWSER = Miz3_inline.prove
 (`!x. abs(x) < &1
       ==> (\n. (if EVEN n then &0
                 else --(&1) pow ((n - 1) DIV 2) / &n) * x pow n)
           sums (atn x)`,
  ("@binding:Examples/machin.ml:288:4:REAL_ATN_POWSER:0", {miz|!(x:real).
    (real_lt:real->real->bool) ((real_abs:real->real) (x:real))
    ((real_of_num:num->real)1)
    ==> (\(n:num).
             (real_mul:real->real->real)
             (if (EVEN:num->bool) (n:num)
              then (real_of_num:num->real)0
              else (real_div:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_neg:real->real) ((real_of_num:num->real)1))
                   (((n:num) - 1) DIV 2))
                   ((real_of_num:num->real)(n:num)))
             ((real_pow:real->num->real) (x:real) (n:num))) sums
        (atn:real->real) (x:real) [1]
proof
  let x be real;
  assume (real_lt:real->real->bool) ((real_abs:real->real) (x:real))
         ((real_of_num:num->real)1) [2];
  !(n:num).
      (real_of_num:num->real)0 =
      (real_mul:real->real->real)
      (if (EVEN:num->bool) (n:num)
       then (real_of_num:num->real)0
       else (real_div:real->real->real)
            ((real_pow:real->num->real)
             ((real_neg:real->real) ((real_of_num:num->real)1))
            (((n:num) - 1) DIV 2))
            ((real_of_num:num->real)(n:num)))
      ((real_pow:real->num->real) ((real_of_num:num->real)0) (n:num)) [3]
  proof
    let n be num;
    (EVEN:num->bool) (n:num)
    ==> (real_of_num:num->real)0 =
        (real_mul:real->real->real) ((real_of_num:num->real)0)
        ((real_pow:real->num->real) ((real_of_num:num->real)0) (n:num)) [4]
    proof
      assume (EVEN:num->bool) (n:num) [5];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [REAL_MUL_LZERO]),2,5;
    ~(EVEN:num->bool) (n:num)
    ==> (real_of_num:num->real)0 =
        (real_mul:real->real->real)
        ((real_div:real->real->real)
         ((real_pow:real->num->real)
          ((real_neg:real->real) ((real_of_num:num->real)1))
         (((n:num) - 1) DIV 2))
        ((real_of_num:num->real)(n:num)))
        ((real_pow:real->num->real) ((real_of_num:num->real)0) (n:num)) [6]
    proof
      assume ~(EVEN:num->bool) (n:num) [7];
      (real_div:real->real->real)
      ((real_pow:real->num->real)
       ((real_neg:real->real) ((real_of_num:num->real)1))
      (((n:num) - 1) DIV 2))
      ((real_of_num:num->real)(n:num)) =
      (real_of_num:num->real)0 \/
      ~((n:num) = 0) [8]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [EVEN]),2,7;
      (real_mul:real->real->real)
      ((real_div:real->real->real)
       ((real_pow:real->num->real)
        ((real_neg:real->real) ((real_of_num:num->real)1))
       (((n:num) - 1) DIV 2))
      ((real_of_num:num->real)(n:num)))
      ((real_pow:real->num->real) ((real_of_num:num->real)0) (n:num)) =
      (real_of_num:num->real)0 [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_ENTIRE; REAL_POW_EQ_0]),2,7,8;
      (real_of_num:num->real)0 =
      (real_mul:real->real->real)
      ((real_div:real->real->real)
       ((real_pow:real->num->real)
        ((real_neg:real->real) ((real_of_num:num->real)1))
       (((n:num) - 1) DIV 2))
      ((real_of_num:num->real)(n:num)))
      ((real_pow:real->num->real) ((real_of_num:num->real)0) (n:num)) [10]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC SYM_CONV),2,7,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [REAL_MUL_LZERO]),2,7,10;
  qed by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),2,4,6;
  (\(n:num). (real_of_num:num->real)0) =
  (\(n:num).
       (real_mul:real->real->real)
       (if (EVEN:num->bool) (n:num)
        then (real_of_num:num->real)0
        else (real_div:real->real->real)
             ((real_pow:real->num->real)
              ((real_neg:real->real) ((real_of_num:num->real)1))
             (((n:num) - 1) DIV 2))
             ((real_of_num:num->real)(n:num)))
       ((real_pow:real->num->real) ((real_of_num:num->real)0) (n:num))) [11]
    by MIZ3_HOL_BRANCHES [""] 1 (ABS_TAC),2,3;
  ((sums):(num->real)->real->bool) (\(n:num). (real_of_num:num->real)0) =
  ((sums):(num->real)->real->bool)
  (\(n:num).
       (real_mul:real->real->real)
       (if (EVEN:num->bool) (n:num)
        then (real_of_num:num->real)0
        else (real_div:real->real->real)
             ((real_pow:real->num->real)
              ((real_neg:real->real) ((real_of_num:num->real)1))
             (((n:num) - 1) DIV 2))
             ((real_of_num:num->real)(n:num)))
       ((real_pow:real->num->real) ((real_of_num:num->real)0) (n:num))) [12]
    by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),2,11;
  ((\(n:num). (real_of_num:num->real)0) sums (real_of_num:num->real)0) =
  ((\(n:num).
        (real_mul:real->real->real)
        (if (EVEN:num->bool) (n:num)
         then (real_of_num:num->real)0
         else (real_div:real->real->real)
              ((real_pow:real->num->real)
               ((real_neg:real->real) ((real_of_num:num->real)1))
              (((n:num) - 1) DIV 2))
              ((real_of_num:num->real)(n:num)))
        ((real_pow:real->num->real) ((real_of_num:num->real)0) (n:num))) sums
   (real_of_num:num->real)0) [13]
    by MIZ3_HOL_BRANCHES [""] 1 (AP_THM_TAC),2,12;
  (\(n:num). (real_of_num:num->real)0) sums (real_of_num:num->real)0
  ==> (\(n:num).
           (real_mul:real->real->real)
           (if (EVEN:num->bool) (n:num)
            then (real_of_num:num->real)0
            else (real_div:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_neg:real->real) ((real_of_num:num->real)1))
                 (((n:num) - 1) DIV 2))
                 ((real_of_num:num->real)(n:num)))
           ((real_pow:real->num->real) ((real_of_num:num->real)0)
           (n:num))) sums
      (real_of_num:num->real)0 [14]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (TAUT (parse_term "(a = b) ==> a ==> b"))),2,13;
  (\(n:num).
       (real_mul:real->real->real) ((real_of_num:num->real)0)
       ((\(n:num).
             (real_pow:real->num->real) ((real_of_num:num->real)0)
             (n:num))
       (n:num))) sums
  (real_mul:real->real->real) ((real_of_num:num->real)0)
  ((real_inv:real->real)
  ((real_sub:real->real->real) ((real_of_num:num->real)1)
  ((real_of_num:num->real)0)))
  ==> (\(n:num).
           (real_mul:real->real->real)
           (if (EVEN:num->bool) (n:num)
            then (real_of_num:num->real)0
            else (real_div:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_neg:real->real) ((real_of_num:num->real)1))
                 (((n:num) - 1) DIV 2))
                 ((real_of_num:num->real)(n:num)))
           ((real_pow:real->num->real) ((real_of_num:num->real)0)
           (n:num))) sums
      (real_of_num:num->real)0 [15]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_MUL_LZERO])),2,14;
  (\(n:num).
       (real_pow:real->num->real) ((real_of_num:num->real)0) (n:num)) sums
  (real_inv:real->real)
  ((real_sub:real->real->real) ((real_of_num:num->real)1)
  ((real_of_num:num->real)0))
  ==> (\(n:num).
           (real_mul:real->real->real)
           (if (EVEN:num->bool) (n:num)
            then (real_of_num:num->real)0
            else (real_div:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_neg:real->real) ((real_of_num:num->real)1))
                 (((n:num) - 1) DIV 2))
                 ((real_of_num:num->real)(n:num)))
           ((real_pow:real->num->real) ((real_of_num:num->real)0)
           (n:num))) sums
      (real_of_num:num->real)0 [16]
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) ((o) MP_TAC (SPEC (parse_term "&0"))) (MATCH_MP SER_CMUL))),2,15;
  ((real_lt:real->real->bool)
   ((real_abs:real->real) ((real_of_num:num->real)0))
   ((real_of_num:num->real)1)
   ==> (\(n:num).
            (real_pow:real->num->real) ((real_of_num:num->real)0)
            (n:num)) sums
       (real_inv:real->real)
       ((real_sub:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)0)))
  ==> (\(n:num).
           (real_mul:real->real->real)
           (if (EVEN:num->bool) (n:num)
            then (real_of_num:num->real)0
            else (real_div:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_neg:real->real) ((real_of_num:num->real)1))
                 (((n:num) - 1) DIV 2))
                 ((real_of_num:num->real)(n:num)))
           ((real_pow:real->num->real) ((real_of_num:num->real)0)
           (n:num))) sums
      (real_of_num:num->real)0 [17]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_ABS_NUM; REAL_OF_NUM_LT; ARITH]),2,16;
  (\(n:num).
       (real_mul:real->real->real)
       (if (EVEN:num->bool) (n:num)
        then (real_of_num:num->real)0
        else (real_div:real->real->real)
             ((real_pow:real->num->real)
              ((real_neg:real->real) ((real_of_num:num->real)1))
             (((n:num) - 1) DIV 2))
             ((real_of_num:num->real)(n:num)))
       ((real_pow:real->num->real) ((real_of_num:num->real)0) (n:num))) sums
  (real_of_num:num->real)0 [18]
    by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC (parse_term "&0") GP)),2,17;
  (real_of_num:num->real)0 =
  (suminf:(num->real)->real)
  (\(n:num).
       (real_mul:real->real->real)
       (if (EVEN:num->bool) (n:num)
        then (real_of_num:num->real)0
        else (real_div:real->real->real)
             ((real_pow:real->num->real)
              ((real_neg:real->real) ((real_of_num:num->real)1))
             (((n:num) - 1) DIV 2))
             ((real_of_num:num->real)(n:num)))
       ((real_pow:real->num->real) ((real_of_num:num->real)0) (n:num))) [19]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC SUM_UNIQ),2,18;
  (suminf:(num->real)->real)
  (\(n:num).
       (real_mul:real->real->real)
       (if (EVEN:num->bool) (n:num)
        then (real_of_num:num->real)0
        else (real_div:real->real->real)
             ((real_pow:real->num->real)
              ((real_neg:real->real) ((real_of_num:num->real)1))
             (((n:num) - 1) DIV 2))
             ((real_of_num:num->real)(n:num)))
       ((real_pow:real->num->real) ((real_of_num:num->real)0) (n:num))) =
  (real_of_num:num->real)0 [20]
    by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC SYM_CONV),2,19;
  (real_lt:real->real->bool)
  ((real_neg:real->real)
  ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)))
  ((real_of_num:num->real)0) /\
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2)) [21]
    by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [PI2_BOUNDS; REAL_ARITH (parse_term "&0 < x ==> --x < &0")]),2;
  (atn:real->real) ((tan:real->real) ((real_of_num:num->real)0)) =
  (real_of_num:num->real)0 [22]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC TAN_ATN),2,21;
  (atn:real->real) ((real_of_num:num->real)0) =
  (real_of_num:num->real)0 [23]
    by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [GSYM TAN_0]),2,22;
  (suminf:(num->real)->real)
  (\(n:num).
       (real_mul:real->real->real)
       (if (EVEN:num->bool) (n:num)
        then (real_of_num:num->real)0
        else (real_div:real->real->real)
             ((real_pow:real->num->real)
              ((real_neg:real->real) ((real_of_num:num->real)1))
             (((n:num) - 1) DIV 2))
             ((real_of_num:num->real)(n:num)))
       ((real_pow:real->num->real) ((real_of_num:num->real)0) (n:num))) =
  (real_of_num:num->real)0 /\
  (atn:real->real) ((real_of_num:num->real)0) =
  (real_of_num:num->real)0 [24]
    by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),2,20,23;
  (real_sub:real->real->real)
  ((suminf:(num->real)->real)
  (\(n:num).
       (real_mul:real->real->real)
       (if (EVEN:num->bool) (n:num)
        then (real_of_num:num->real)0
        else (real_div:real->real->real)
             ((real_pow:real->num->real)
              ((real_neg:real->real) ((real_of_num:num->real)1))
             (((n:num) - 1) DIV 2))
             ((real_of_num:num->real)(n:num)))
       ((real_pow:real->num->real) ((real_of_num:num->real)0) (n:num))))
  ((atn:real->real) ((real_of_num:num->real)0)) =
  (real_of_num:num->real)0 [25]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "(a = &0) /\\ (b = &0) ==> (a - b = &0)"))),2,24;
  (x:real) = (real_of_num:num->real)0
  ==> (real_sub:real->real->real)
      ((suminf:(num->real)->real)
      (\(n:num).
           (real_mul:real->real->real)
           (if (EVEN:num->bool) (n:num)
            then (real_of_num:num->real)0
            else (real_div:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_neg:real->real) ((real_of_num:num->real)1))
                 (((n:num) - 1) DIV 2))
                 ((real_of_num:num->real)(n:num)))
           ((real_pow:real->num->real) ((real_of_num:num->real)0)
           (n:num))))
      ((atn:real->real) ((real_of_num:num->real)0)) =
      (real_of_num:num->real)0
  ==> (real_sub:real->real->real)
      ((suminf:(num->real)->real)
      (\(n:num).
           (real_mul:real->real->real)
           (if (EVEN:num->bool) (n:num)
            then (real_of_num:num->real)0
            else (real_div:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_neg:real->real) ((real_of_num:num->real)1))
                 (((n:num) - 1) DIV 2))
                 ((real_of_num:num->real)(n:num)))
           ((real_pow:real->num->real) (x:real) (n:num))))
      ((atn:real->real) (x:real)) =
      (real_of_num:num->real)0 [26]
  proof
    assume (x:real) = (real_of_num:num->real)0 [27];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),2,27;
  ~((x:real) = (real_of_num:num->real)0)
  ==> (real_sub:real->real->real)
      ((suminf:(num->real)->real)
      (\(n:num).
           (real_mul:real->real->real)
           (if (EVEN:num->bool) (n:num)
            then (real_of_num:num->real)0
            else (real_div:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_neg:real->real) ((real_of_num:num->real)1))
                 (((n:num) - 1) DIV 2))
                 ((real_of_num:num->real)(n:num)))
           ((real_pow:real->num->real) ((real_of_num:num->real)0)
           (n:num))))
      ((atn:real->real) ((real_of_num:num->real)0)) =
      (real_of_num:num->real)0
  ==> (real_sub:real->real->real)
      ((suminf:(num->real)->real)
      (\(n:num).
           (real_mul:real->real->real)
           (if (EVEN:num->bool) (n:num)
            then (real_of_num:num->real)0
            else (real_div:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_neg:real->real) ((real_of_num:num->real)1))
                 (((n:num) - 1) DIV 2))
                 ((real_of_num:num->real)(n:num)))
           ((real_pow:real->num->real) (x:real) (n:num))))
      ((atn:real->real) (x:real)) =
      (real_of_num:num->real)0 [28]
  proof
    assume ~((x:real) = (real_of_num:num->real)0) [29];
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (!(a:real) (b:real).
             (real_lt:real->real->bool) (a:real) (b:real) /\
             (!(x:real).
                  (real_le:real->real->bool) (a:real) (x:real) /\
                  (real_le:real->real->bool) (x:real) (b:real)
                  ==> ((\(x:real).
                            (real_sub:real->real->real)
                            ((suminf:(num->real)->real)
                            (\(n:num).
                                 (real_mul:real->real->real)
                                 (if (EVEN:num->bool) (n:num)
                                  then (real_of_num:num->real)0
                                  else (real_div:real->real->real)
                                       ((real_pow:real->num->real)
                                        ((real_neg:real->real)
                                        ((real_of_num:num->real)1))
                                       (((n:num) - 1) DIV 2))
                                       ((real_of_num:num->real)(n:num)))
                                 ((real_pow:real->num->real) (x:real)
                                 (n:num))))
                            ((atn:real->real) (x:real))) diffl
                       (real_of_num:num->real)0)
                      (x:real))
             ==> (\(x:real).
                      (real_sub:real->real->real)
                      ((suminf:(num->real)->real)
                      (\(n:num).
                           (real_mul:real->real->real)
                           (if (EVEN:num->bool) (n:num)
                            then (real_of_num:num->real)0
                            else (real_div:real->real->real)
                                 ((real_pow:real->num->real)
                                  ((real_neg:real->real)
                                  ((real_of_num:num->real)1))
                                 (((n:num) - 1) DIV 2))
                                 ((real_of_num:num->real)(n:num)))
                           ((real_pow:real->num->real) (x:real)
                           (n:num))))
                      ((atn:real->real) (x:real)))
                 (b:real) =
                 (\(x:real).
                      (real_sub:real->real->real)
                      ((suminf:(num->real)->real)
                      (\(n:num).
                           (real_mul:real->real->real)
                           (if (EVEN:num->bool) (n:num)
                            then (real_of_num:num->real)0
                            else (real_div:real->real->real)
                                 ((real_pow:real->num->real)
                                  ((real_neg:real->real)
                                  ((real_of_num:num->real)1))
                                 (((n:num) - 1) DIV 2))
                                 ((real_of_num:num->real)(n:num)))
                           ((real_pow:real->num->real) (x:real)
                           (n:num))))
                      ((atn:real->real) (x:real)))
                 (a:real))
    ==> (real_sub:real->real->real)
        ((suminf:(num->real)->real)
        (\(n:num).
             (real_mul:real->real->real)
             (if (EVEN:num->bool) (n:num)
              then (real_of_num:num->real)0
              else (real_div:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_neg:real->real) ((real_of_num:num->real)1))
                   (((n:num) - 1) DIV 2))
                   ((real_of_num:num->real)(n:num)))
             ((real_pow:real->num->real) (x:real) (n:num))))
        ((atn:real->real) (x:real)) =
        (real_sub:real->real->real)
        ((suminf:(num->real)->real)
        (\(n:num).
             (real_mul:real->real->real)
             (if (EVEN:num->bool) (n:num)
              then (real_of_num:num->real)0
              else (real_div:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_neg:real->real) ((real_of_num:num->real)1))
                   (((n:num) - 1) DIV 2))
                   ((real_of_num:num->real)(n:num)))
             ((real_pow:real->num->real) ((real_of_num:num->real)0)
             (n:num))))
        ((atn:real->real) ((real_of_num:num->real)0)) [30]
    proof
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (x:real) [31];
      ((real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
       (!(x':real).
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            (x':real) /\
            (real_le:real->real->bool) (x':real) (x:real)
            ==> ((\(x:real).
                      (real_sub:real->real->real)
                      ((suminf:(num->real)->real)
                      (\(n:num).
                           (real_mul:real->real->real)
                           (if (EVEN:num->bool) (n:num)
                            then (real_of_num:num->real)0
                            else (real_div:real->real->real)
                                 ((real_pow:real->num->real)
                                  ((real_neg:real->real)
                                  ((real_of_num:num->real)1))
                                 (((n:num) - 1) DIV 2))
                                 ((real_of_num:num->real)(n:num)))
                           ((real_pow:real->num->real) (x:real)
                           (n:num))))
                      ((atn:real->real) (x:real))) diffl
                 (real_of_num:num->real)0)
                (x':real))
       ==> (\(x:real).
                (real_sub:real->real->real)
                ((suminf:(num->real)->real)
                (\(n:num).
                     (real_mul:real->real->real)
                     (if (EVEN:num->bool) (n:num)
                      then (real_of_num:num->real)0
                      else (real_div:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_neg:real->real)
                            ((real_of_num:num->real)1))
                           (((n:num) - 1) DIV 2))
                           ((real_of_num:num->real)(n:num)))
                     ((real_pow:real->num->real) (x:real) (n:num))))
                ((atn:real->real) (x:real)))
           (x:real) =
           (\(x:real).
                (real_sub:real->real->real)
                ((suminf:(num->real)->real)
                (\(n:num).
                     (real_mul:real->real->real)
                     (if (EVEN:num->bool) (n:num)
                      then (real_of_num:num->real)0
                      else (real_div:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_neg:real->real)
                            ((real_of_num:num->real)1))
                           (((n:num) - 1) DIV 2))
                           ((real_of_num:num->real)(n:num)))
                     ((real_pow:real->num->real) (x:real) (n:num))))
                ((atn:real->real) (x:real)))
           ((real_of_num:num->real)0))
      ==> (real_sub:real->real->real)
          ((suminf:(num->real)->real)
          (\(n:num).
               (real_mul:real->real->real)
               (if (EVEN:num->bool) (n:num)
                then (real_of_num:num->real)0
                else (real_div:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_neg:real->real)
                      ((real_of_num:num->real)1))
                     (((n:num) - 1) DIV 2))
                     ((real_of_num:num->real)(n:num)))
               ((real_pow:real->num->real) (x:real) (n:num))))
          ((atn:real->real) (x:real)) =
          (real_sub:real->real->real)
          ((suminf:(num->real)->real)
          (\(n:num).
               (real_mul:real->real->real)
               (if (EVEN:num->bool) (n:num)
                then (real_of_num:num->real)0
                else (real_div:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_neg:real->real)
                      ((real_of_num:num->real)1))
                     (((n:num) - 1) DIV 2))
                     ((real_of_num:num->real)(n:num)))
               ((real_pow:real->num->real) ((real_of_num:num->real)0)
               (n:num))))
          ((atn:real->real) ((real_of_num:num->real)0)) [32] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""] (then_
  (then_
     (then_
        (thenl_
           (then_
              (then_
                 (then_
                    (then_ (then_ (REWRITE_TAC []) (DISCH_THEN MATCH_MP_TAC))
                       (ASM_REWRITE_TAC []))
                    (X_GEN_TAC (parse_term "u:real"))) (REPEAT STRIP_TAC))
              (SUBGOAL_THEN (parse_term "abs(u) < &1")
                 ((o) MP_TAC (MATCH_MP REAL_ATN_POWSER_DIFFL))))
           [then_ (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ)))
              REAL_ARITH_TAC;
           ALL_TAC])
        (DISCH_THEN
           ((o) MP_TAC (C CONJ (SPEC (parse_term "u:real") DIFF_ATN)))))
     (DISCH_THEN ((o) MP_TAC (MATCH_MP DIFF_SUB))))
  (REWRITE_TAC [REAL_SUB_REFL]))),2,29,31;
    qed
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPECL [parse_term "&0"; parse_term "x:real"])))),2,29,31,32;
    (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0)
    ==> (!(a:real) (b:real).
             (real_lt:real->real->bool) (a:real) (b:real) /\
             (!(x:real).
                  (real_le:real->real->bool) (a:real) (x:real) /\
                  (real_le:real->real->bool) (x:real) (b:real)
                  ==> ((\(x:real).
                            (real_sub:real->real->real)
                            ((suminf:(num->real)->real)
                            (\(n:num).
                                 (real_mul:real->real->real)
                                 (if (EVEN:num->bool) (n:num)
                                  then (real_of_num:num->real)0
                                  else (real_div:real->real->real)
                                       ((real_pow:real->num->real)
                                        ((real_neg:real->real)
                                        ((real_of_num:num->real)1))
                                       (((n:num) - 1) DIV 2))
                                       ((real_of_num:num->real)(n:num)))
                                 ((real_pow:real->num->real) (x:real)
                                 (n:num))))
                            ((atn:real->real) (x:real))) diffl
                       (real_of_num:num->real)0)
                      (x:real))
             ==> (\(x:real).
                      (real_sub:real->real->real)
                      ((suminf:(num->real)->real)
                      (\(n:num).
                           (real_mul:real->real->real)
                           (if (EVEN:num->bool) (n:num)
                            then (real_of_num:num->real)0
                            else (real_div:real->real->real)
                                 ((real_pow:real->num->real)
                                  ((real_neg:real->real)
                                  ((real_of_num:num->real)1))
                                 (((n:num) - 1) DIV 2))
                                 ((real_of_num:num->real)(n:num)))
                           ((real_pow:real->num->real) (x:real)
                           (n:num))))
                      ((atn:real->real) (x:real)))
                 (b:real) =
                 (\(x:real).
                      (real_sub:real->real->real)
                      ((suminf:(num->real)->real)
                      (\(n:num).
                           (real_mul:real->real->real)
                           (if (EVEN:num->bool) (n:num)
                            then (real_of_num:num->real)0
                            else (real_div:real->real->real)
                                 ((real_pow:real->num->real)
                                  ((real_neg:real->real)
                                  ((real_of_num:num->real)1))
                                 (((n:num) - 1) DIV 2))
                                 ((real_of_num:num->real)(n:num)))
                           ((real_pow:real->num->real) (x:real)
                           (n:num))))
                      ((atn:real->real) (x:real)))
                 (a:real))
    ==> (real_sub:real->real->real)
        ((suminf:(num->real)->real)
        (\(n:num).
             (real_mul:real->real->real)
             (if (EVEN:num->bool) (n:num)
              then (real_of_num:num->real)0
              else (real_div:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_neg:real->real) ((real_of_num:num->real)1))
                   (((n:num) - 1) DIV 2))
                   ((real_of_num:num->real)(n:num)))
             ((real_pow:real->num->real) (x:real) (n:num))))
        ((atn:real->real) (x:real)) =
        (real_sub:real->real->real)
        ((suminf:(num->real)->real)
        (\(n:num).
             (real_mul:real->real->real)
             (if (EVEN:num->bool) (n:num)
              then (real_of_num:num->real)0
              else (real_div:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_neg:real->real) ((real_of_num:num->real)1))
                   (((n:num) - 1) DIV 2))
                   ((real_of_num:num->real)(n:num)))
             ((real_pow:real->num->real) ((real_of_num:num->real)0)
             (n:num))))
        ((atn:real->real) ((real_of_num:num->real)0)) [33]
    proof
      assume (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) [34];
      ((real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
       (!(x':real).
            (real_le:real->real->bool) (x:real) (x':real) /\
            (real_le:real->real->bool) (x':real)
            ((real_of_num:num->real)0)
            ==> ((\(x:real).
                      (real_sub:real->real->real)
                      ((suminf:(num->real)->real)
                      (\(n:num).
                           (real_mul:real->real->real)
                           (if (EVEN:num->bool) (n:num)
                            then (real_of_num:num->real)0
                            else (real_div:real->real->real)
                                 ((real_pow:real->num->real)
                                  ((real_neg:real->real)
                                  ((real_of_num:num->real)1))
                                 (((n:num) - 1) DIV 2))
                                 ((real_of_num:num->real)(n:num)))
                           ((real_pow:real->num->real) (x:real)
                           (n:num))))
                      ((atn:real->real) (x:real))) diffl
                 (real_of_num:num->real)0)
                (x':real))
       ==> (\(x:real).
                (real_sub:real->real->real)
                ((suminf:(num->real)->real)
                (\(n:num).
                     (real_mul:real->real->real)
                     (if (EVEN:num->bool) (n:num)
                      then (real_of_num:num->real)0
                      else (real_div:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_neg:real->real)
                            ((real_of_num:num->real)1))
                           (((n:num) - 1) DIV 2))
                           ((real_of_num:num->real)(n:num)))
                     ((real_pow:real->num->real) (x:real) (n:num))))
                ((atn:real->real) (x:real)))
           ((real_of_num:num->real)0) =
           (\(x:real).
                (real_sub:real->real->real)
                ((suminf:(num->real)->real)
                (\(n:num).
                     (real_mul:real->real->real)
                     (if (EVEN:num->bool) (n:num)
                      then (real_of_num:num->real)0
                      else (real_div:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_neg:real->real)
                            ((real_of_num:num->real)1))
                           (((n:num) - 1) DIV 2))
                           ((real_of_num:num->real)(n:num)))
                     ((real_pow:real->num->real) (x:real) (n:num))))
                ((atn:real->real) (x:real)))
           (x:real))
      ==> (real_sub:real->real->real)
          ((suminf:(num->real)->real)
          (\(n:num).
               (real_mul:real->real->real)
               (if (EVEN:num->bool) (n:num)
                then (real_of_num:num->real)0
                else (real_div:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_neg:real->real)
                      ((real_of_num:num->real)1))
                     (((n:num) - 1) DIV 2))
                     ((real_of_num:num->real)(n:num)))
               ((real_pow:real->num->real) ((real_of_num:num->real)0)
               (n:num))))
          ((atn:real->real) ((real_of_num:num->real)0)) =
          (real_sub:real->real->real)
          ((suminf:(num->real)->real)
          (\(n:num).
               (real_mul:real->real->real)
               (if (EVEN:num->bool) (n:num)
                then (real_of_num:num->real)0
                else (real_div:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_neg:real->real)
                      ((real_of_num:num->real)1))
                     (((n:num) - 1) DIV 2))
                     ((real_of_num:num->real)(n:num)))
               ((real_pow:real->num->real) (x:real) (n:num))))
          ((atn:real->real) (x:real)) [35] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""] (then_
  (then_
     (then_
        (thenl_
           (then_
              (then_
                 (then_
                    (then_ (then_ (REWRITE_TAC []) (DISCH_THEN MATCH_MP_TAC))
                       (ASM_REWRITE_TAC []))
                    (X_GEN_TAC (parse_term "u:real"))) (REPEAT STRIP_TAC))
              (SUBGOAL_THEN (parse_term "abs(u) < &1")
                 ((o) MP_TAC (MATCH_MP REAL_ATN_POWSER_DIFFL))))
           [then_ (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ)))
              REAL_ARITH_TAC;
           ALL_TAC])
        (DISCH_THEN
           ((o) MP_TAC (C CONJ (SPEC (parse_term "u:real") DIFF_ATN)))))
     (DISCH_THEN ((o) MP_TAC (MATCH_MP DIFF_SUB))))
  (REWRITE_TAC [REAL_SUB_REFL]))),2,29,34;
      (!(a:real) (b:real).
           (real_lt:real->real->bool) (a:real) (b:real) /\
           (!(x:real).
                (real_le:real->real->bool) (a:real) (x:real) /\
                (real_le:real->real->bool) (x:real) (b:real)
                ==> ((\(x:real).
                          (real_sub:real->real->real)
                          ((suminf:(num->real)->real)
                          (\(n:num).
                               (real_mul:real->real->real)
                               (if (EVEN:num->bool) (n:num)
                                then (real_of_num:num->real)0
                                else (real_div:real->real->real)
                                     ((real_pow:real->num->real)
                                      ((real_neg:real->real)
                                      ((real_of_num:num->real)1))
                                     (((n:num) - 1) DIV 2))
                                     ((real_of_num:num->real)(n:num)))
                               ((real_pow:real->num->real) (x:real)
                               (n:num))))
                          ((atn:real->real) (x:real))) diffl
                     (real_of_num:num->real)0)
                    (x:real))
           ==> (\(x:real).
                    (real_sub:real->real->real)
                    ((suminf:(num->real)->real)
                    (\(n:num).
                         (real_mul:real->real->real)
                         (if (EVEN:num->bool) (n:num)
                          then (real_of_num:num->real)0
                          else (real_div:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_neg:real->real)
                                ((real_of_num:num->real)1))
                               (((n:num) - 1) DIV 2))
                               ((real_of_num:num->real)(n:num)))
                         ((real_pow:real->num->real) (x:real) (n:num))))
                    ((atn:real->real) (x:real)))
               (b:real) =
               (\(x:real).
                    (real_sub:real->real->real)
                    ((suminf:(num->real)->real)
                    (\(n:num).
                         (real_mul:real->real->real)
                         (if (EVEN:num->bool) (n:num)
                          then (real_of_num:num->real)0
                          else (real_div:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_neg:real->real)
                                ((real_of_num:num->real)1))
                               (((n:num) - 1) DIV 2))
                               ((real_of_num:num->real)(n:num)))
                         ((real_pow:real->num->real) (x:real) (n:num))))
                    ((atn:real->real) (x:real)))
               (a:real))
      ==> (real_sub:real->real->real)
          ((suminf:(num->real)->real)
          (\(n:num).
               (real_mul:real->real->real)
               (if (EVEN:num->bool) (n:num)
                then (real_of_num:num->real)0
                else (real_div:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_neg:real->real)
                      ((real_of_num:num->real)1))
                     (((n:num) - 1) DIV 2))
                     ((real_of_num:num->real)(n:num)))
               ((real_pow:real->num->real) ((real_of_num:num->real)0)
               (n:num))))
          ((atn:real->real) ((real_of_num:num->real)0)) =
          (real_sub:real->real->real)
          ((suminf:(num->real)->real)
          (\(n:num).
               (real_mul:real->real->real)
               (if (EVEN:num->bool) (n:num)
                then (real_of_num:num->real)0
                else (real_div:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_neg:real->real)
                      ((real_of_num:num->real)1))
                     (((n:num) - 1) DIV 2))
                     ((real_of_num:num->real)(n:num)))
               ((real_pow:real->num->real) (x:real) (n:num))))
          ((atn:real->real) (x:real)) [36]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPECL [parse_term "x:real"; parse_term "&0"])))),2,29,34,35;
    qed
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC (RAND_CONV SYM_CONV))),2,29,34,36;
    (!(a:real) (b:real).
         (real_lt:real->real->bool) (a:real) (b:real) /\
         (!(x:real).
              (real_le:real->real->bool) (a:real) (x:real) /\
              (real_le:real->real->bool) (x:real) (b:real)
              ==> ((\(x:real).
                        (real_sub:real->real->real)
                        ((suminf:(num->real)->real)
                        (\(n:num).
                             (real_mul:real->real->real)
                             (if (EVEN:num->bool) (n:num)
                              then (real_of_num:num->real)0
                              else (real_div:real->real->real)
                                   ((real_pow:real->num->real)
                                    ((real_neg:real->real)
                                    ((real_of_num:num->real)1))
                                   (((n:num) - 1) DIV 2))
                                   ((real_of_num:num->real)(n:num)))
                             ((real_pow:real->num->real) (x:real)
                             (n:num))))
                        ((atn:real->real) (x:real))) diffl
                   (real_of_num:num->real)0)
                  (x:real))
         ==> (\(x:real).
                  (real_sub:real->real->real)
                  ((suminf:(num->real)->real)
                  (\(n:num).
                       (real_mul:real->real->real)
                       (if (EVEN:num->bool) (n:num)
                        then (real_of_num:num->real)0
                        else (real_div:real->real->real)
                             ((real_pow:real->num->real)
                              ((real_neg:real->real)
                              ((real_of_num:num->real)1))
                             (((n:num) - 1) DIV 2))
                             ((real_of_num:num->real)(n:num)))
                       ((real_pow:real->num->real) (x:real) (n:num))))
                  ((atn:real->real) (x:real)))
             (b:real) =
             (\(x:real).
                  (real_sub:real->real->real)
                  ((suminf:(num->real)->real)
                  (\(n:num).
                       (real_mul:real->real->real)
                       (if (EVEN:num->bool) (n:num)
                        then (real_of_num:num->real)0
                        else (real_div:real->real->real)
                             ((real_pow:real->num->real)
                              ((real_neg:real->real)
                              ((real_of_num:num->real)1))
                             (((n:num) - 1) DIV 2))
                             ((real_of_num:num->real)(n:num)))
                       ((real_pow:real->num->real) (x:real) (n:num))))
                  ((atn:real->real) (x:real)))
             (a:real))
    ==> (real_sub:real->real->real)
        ((suminf:(num->real)->real)
        (\(n:num).
             (real_mul:real->real->real)
             (if (EVEN:num->bool) (n:num)
              then (real_of_num:num->real)0
              else (real_div:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_neg:real->real) ((real_of_num:num->real)1))
                   (((n:num) - 1) DIV 2))
                   ((real_of_num:num->real)(n:num)))
             ((real_pow:real->num->real) (x:real) (n:num))))
        ((atn:real->real) (x:real)) =
        (real_sub:real->real->real)
        ((suminf:(num->real)->real)
        (\(n:num).
             (real_mul:real->real->real)
             (if (EVEN:num->bool) (n:num)
              then (real_of_num:num->real)0
              else (real_div:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_neg:real->real) ((real_of_num:num->real)1))
                   (((n:num) - 1) DIV 2))
                   ((real_of_num:num->real)(n:num)))
             ((real_pow:real->num->real) ((real_of_num:num->real)0)
             (n:num))))
        ((atn:real->real) ((real_of_num:num->real)0)) [37]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 2 (FIRST_ASSUM
  ((o) DISJ_CASES_TAC
     (MATCH_MP (REAL_ARITH (parse_term "~(x = &0) ==> &0 < x \\/ x < &0")))))),2,29,30,33;
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_mul:real->real->real)
         (if (EVEN:num->bool) (n:num)
          then (real_of_num:num->real)0
          else (real_div:real->real->real)
               ((real_pow:real->num->real)
                ((real_neg:real->real) ((real_of_num:num->real)1))
               (((n:num) - 1) DIV 2))
               ((real_of_num:num->real)(n:num)))
         ((real_pow:real->num->real) (x:real) (n:num))))
    ((atn:real->real) (x:real)) =
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_mul:real->real->real)
         (if (EVEN:num->bool) (n:num)
          then (real_of_num:num->real)0
          else (real_div:real->real->real)
               ((real_pow:real->num->real)
                ((real_neg:real->real) ((real_of_num:num->real)1))
               (((n:num) - 1) DIV 2))
               ((real_of_num:num->real)(n:num)))
         ((real_pow:real->num->real) ((real_of_num:num->real)0)
         (n:num))))
    ((atn:real->real) ((real_of_num:num->real)0)) [38] by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (SPEC
     (parse_term
        "\\x. suminf (\\n. (if EVEN n then &0\n\n                       else --(&1) pow ((n - 1) DIV 2) / &n) * x pow n) -\n          atn x")
     DIFF_ISCONST_END_SIMPLE)),2,29,37;
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_mul:real->real->real)
         (if (EVEN:num->bool) (n:num)
          then (real_of_num:num->real)0
          else (real_div:real->real->real)
               ((real_pow:real->num->real)
                ((real_neg:real->real) ((real_of_num:num->real)1))
               (((n:num) - 1) DIV 2))
               ((real_of_num:num->real)(n:num)))
         ((real_pow:real->num->real) ((real_of_num:num->real)0)
         (n:num))))
    ((atn:real->real) ((real_of_num:num->real)0)) =
    (real_of_num:num->real)0
    ==> (real_sub:real->real->real)
        ((suminf:(num->real)->real)
        (\(n:num).
             (real_mul:real->real->real)
             (if (EVEN:num->bool) (n:num)
              then (real_of_num:num->real)0
              else (real_div:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_neg:real->real) ((real_of_num:num->real)1))
                   (((n:num) - 1) DIV 2))
                   ((real_of_num:num->real)(n:num)))
             ((real_pow:real->num->real) (x:real) (n:num))))
        ((atn:real->real) (x:real)) =
        (real_of_num:num->real)0 [39]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th])),2,29,38;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),2,29,39;
  (real_sub:real->real->real)
  ((suminf:(num->real)->real)
  (\(n:num).
       (real_mul:real->real->real)
       (if (EVEN:num->bool) (n:num)
        then (real_of_num:num->real)0
        else (real_div:real->real->real)
             ((real_pow:real->num->real)
              ((real_neg:real->real) ((real_of_num:num->real)1))
             (((n:num) - 1) DIV 2))
             ((real_of_num:num->real)(n:num)))
       ((real_pow:real->num->real) ((real_of_num:num->real)0) (n:num))))
  ((atn:real->real) ((real_of_num:num->real)0)) =
  (real_of_num:num->real)0
  ==> (real_sub:real->real->real)
      ((suminf:(num->real)->real)
      (\(n:num).
           (real_mul:real->real->real)
           (if (EVEN:num->bool) (n:num)
            then (real_of_num:num->real)0
            else (real_div:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_neg:real->real) ((real_of_num:num->real)1))
                 (((n:num) - 1) DIV 2))
                 ((real_of_num:num->real)(n:num)))
           ((real_pow:real->num->real) (x:real) (n:num))))
      ((atn:real->real) (x:real)) =
      (real_of_num:num->real)0 [40]
    by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "x = &0")),2,26,28;
  (real_sub:real->real->real)
  ((suminf:(num->real)->real)
  (\(n:num).
       (real_mul:real->real->real)
       (if (EVEN:num->bool) (n:num)
        then (real_of_num:num->real)0
        else (real_div:real->real->real)
             ((real_pow:real->num->real)
              ((real_neg:real->real) ((real_of_num:num->real)1))
             (((n:num) - 1) DIV 2))
             ((real_of_num:num->real)(n:num)))
       ((real_pow:real->num->real) (x:real) (n:num))))
  ((atn:real->real) (x:real)) =
  (real_of_num:num->real)0 [41] by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term
     "suminf (\\n. (if EVEN n then &0\n                 else --(&1) pow ((n - 1) DIV 2) / &n) * &0 pow n) -\n    atn(&0) = &0")
  MP_TAC),2,25,40;
  (suminf:(num->real)->real)
  (\(n:num).
       (real_mul:real->real->real)
       (if (EVEN:num->bool) (n:num)
        then (real_of_num:num->real)0
        else (real_div:real->real->real)
             ((real_pow:real->num->real)
              ((real_neg:real->real) ((real_of_num:num->real)1))
             (((n:num) - 1) DIV 2))
             ((real_of_num:num->real)(n:num)))
       ((real_pow:real->num->real) (x:real) (n:num))) =
  (atn:real->real) (x:real) [42]
    by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [REAL_ARITH (parse_term "(a = b) <=> (a - b = &0)")]),2,41;
  (\(n:num).
       (real_mul:real->real->real)
       (if (EVEN:num->bool) (n:num)
        then (real_of_num:num->real)0
        else (real_div:real->real->real)
             ((real_pow:real->num->real)
              ((real_neg:real->real) ((real_of_num:num->real)1))
             (((n:num) - 1) DIV 2))
             ((real_of_num:num->real)(n:num)))
       ((real_pow:real->num->real) (x:real) (n:num))) sums
  (suminf:(num->real)->real)
  (\(n:num).
       (real_mul:real->real->real)
       (if (EVEN:num->bool) (n:num)
        then (real_of_num:num->real)0
        else (real_div:real->real->real)
             ((real_pow:real->num->real)
              ((real_neg:real->real) ((real_of_num:num->real)1))
             (((n:num) - 1) DIV 2))
             ((real_of_num:num->real)(n:num)))
       ((real_pow:real->num->real) (x:real) (n:num)))
  ==> (\(n:num).
           (real_mul:real->real->real)
           (if (EVEN:num->bool) (n:num)
            then (real_of_num:num->real)0
            else (real_div:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_neg:real->real) ((real_of_num:num->real)1))
                 (((n:num) - 1) DIV 2))
                 ((real_of_num:num->real)(n:num)))
           ((real_pow:real->num->real) (x:real) (n:num))) sums
      (atn:real->real) (x:real) [43] by MIZ3_HOL_BRANCHES [""] 1 (SUBGOAL_THEN
  (parse_term
     "suminf (\\n. (if EVEN n then &0\n                 else --(&1) pow ((n - 1) DIV 2) / &n) * x pow n) = atn(x)")
  (fun th -> REWRITE_TAC [th])),2,42;
  (summable:(num->real)->bool)
  (\(n:num).
       (real_mul:real->real->real)
       (if (EVEN:num->bool) (n:num)
        then (real_of_num:num->real)0
        else (real_div:real->real->real)
             ((real_pow:real->num->real)
              ((real_neg:real->real) ((real_of_num:num->real)1))
             (((n:num) - 1) DIV 2))
             ((real_of_num:num->real)(n:num)))
       ((real_pow:real->num->real) (x:real) (n:num)))
  ==> (\(n:num).
           (real_mul:real->real->real)
           (if (EVEN:num->bool) (n:num)
            then (real_of_num:num->real)0
            else (real_div:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_neg:real->real) ((real_of_num:num->real)1))
                 (((n:num) - 1) DIV 2))
                 ((real_of_num:num->real)(n:num)))
           ((real_pow:real->num->real) (x:real) (n:num))) sums
      (atn:real->real) (x:real) [44]
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP SUMMABLE_SUM))),2,43;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP REAL_ATN_POWSER_SUMMABLE))),2,44;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A more Taylor-like version with a simply bounded remainder term.          *)
(* ------------------------------------------------------------------------- *)

let MCLAURIN_ATN_SIMPLE = Miz3_inline.prove
 (`!x n k. abs(x) <= inv(&2 pow k) /\ ~(k = 0)
           ==> abs(atn x -
                   sum(0,n) (\m. (if EVEN m then &0
                                  else --(&1) pow ((m - 1) DIV 2) / &m) *
                                  x pow m))
               <= &2 * abs(x) pow n`,
  ("@binding:Examples/machin.ml:348:4:MCLAURIN_ATN_SIMPLE:0", {miz|!(x:real) (n:num) (k:num).
    (real_le:real->real->bool) ((real_abs:real->real) (x:real))
    ((real_inv:real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (k:num))) /\
    ~((k:num) = 0)
    ==> (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) ((atn:real->real) (x:real))
        ((psum:num#num->(num->real)->real) (0,(n:num))
        (\(m:num).
             (real_mul:real->real->real)
             (if (EVEN:num->bool) (m:num)
              then (real_of_num:num->real)0
              else (real_div:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_neg:real->real) ((real_of_num:num->real)1))
                   (((m:num) - 1) DIV 2))
                   ((real_of_num:num->real)(m:num)))
             ((real_pow:real->num->real) (x:real) (m:num))))))
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_pow:real->num->real) ((real_abs:real->real) (x:real))
        (n:num))) [1]
proof
  !(k:num) (n:num) (x:real).
      ~((k:num) = 0)
      ==> (real_le:real->real->bool) ((real_abs:real->real) (x:real))
          ((real_inv:real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (k:num)))
      ==> (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) ((atn:real->real) (x:real))
          ((psum:num#num->(num->real)->real) (0,(n:num))
          (\(m:num).
               (real_mul:real->real->real)
               (if (EVEN:num->bool) (m:num)
                then (real_of_num:num->real)0
                else (real_div:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_neg:real->real)
                      ((real_of_num:num->real)1))
                     (((m:num) - 1) DIV 2))
                     ((real_of_num:num->real)(m:num)))
               ((real_pow:real->num->real) (x:real) (m:num))))))
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_pow:real->num->real) ((real_abs:real->real) (x:real))
          (n:num))) [2]
  proof
    let k n be num;
    let x be real;
    assume ~((k:num) = 0) [3];
    assume (real_le:real->real->bool) ((real_abs:real->real) (x:real))
           ((real_inv:real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (k:num))) [4];
    (real_le:real->real->bool) ((real_abs:real->real) (x:real))
    ((real_inv:real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (k:num))) /\
    (real_lt:real->real->bool)
    ((real_inv:real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (k:num)))
    ((real_of_num:num->real)1) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC
  [REAL_ARITH (parse_term "a < &1 <=> &0 < &1 - a"); REAL_POW2_CLAUSES]),4,3;
    ?(y:real).
        (real_le:real->real->bool) ((real_abs:real->real) (x:real))
        (y:real) /\
        (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)1) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "inv(&2 pow k)")),4,3,5;
    (real_lt:real->real->bool) ((real_abs:real->real) (x:real))
    ((real_of_num:num->real)1) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_LET_TRANS),4,3,6;
    (real_lt:real->real->bool) ((real_abs:real->real) (x:real))
    ((real_of_num:num->real)1)
    ==> (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) ((atn:real->real) (x:real))
        ((psum:num#num->(num->real)->real) (0,(n:num))
        (\(m:num).
             (real_mul:real->real->real)
             (if (EVEN:num->bool) (m:num)
              then (real_of_num:num->real)0
              else (real_div:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_neg:real->real) ((real_of_num:num->real)1))
                   (((m:num) - 1) DIV 2))
                   ((real_of_num:num->real)(m:num)))
             ((real_pow:real->num->real) (x:real) (m:num))))))
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_pow:real->num->real) ((real_abs:real->real) (x:real))
        (n:num))) [8]
    proof
      assume (real_lt:real->real->bool)
             ((real_abs:real->real) (x:real))
             ((real_of_num:num->real)1) [9];
      (suminf:(num->real)->real)
      (\(n:num).
           (real_mul:real->real->real)
           (if (EVEN:num->bool) (n:num)
            then (real_of_num:num->real)0
            else (real_div:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_neg:real->real) ((real_of_num:num->real)1))
                 (((n:num) - 1) DIV 2))
                 ((real_of_num:num->real)(n:num)))
           ((real_pow:real->num->real) (x:real) (n:num))) =
      (atn:real->real) (x:real)
      ==> (summable:(num->real)->bool)
          (\(n:num).
               (real_mul:real->real->real)
               (if (EVEN:num->bool) (n:num)
                then (real_of_num:num->real)0
                else (real_div:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_neg:real->real)
                      ((real_of_num:num->real)1))
                     (((n:num) - 1) DIV 2))
                     ((real_of_num:num->real)(n:num)))
               ((real_pow:real->num->real) (x:real) (n:num)))
      ==> (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) ((atn:real->real) (x:real))
          ((psum:num#num->(num->real)->real) (0,(n:num))
          (\(m:num).
               (real_mul:real->real->real)
               (if (EVEN:num->bool) (m:num)
                then (real_of_num:num->real)0
                else (real_div:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_neg:real->real)
                      ((real_of_num:num->real)1))
                     (((m:num) - 1) DIV 2))
                     ((real_of_num:num->real)(m:num)))
               ((real_pow:real->num->real) (x:real) (m:num))))))
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_pow:real->num->real) ((real_abs:real->real) (x:real))
          (n:num))) [10]
      proof
        assume (suminf:(num->real)->real)
               (\(n:num).
                    (real_mul:real->real->real)
                    (if (EVEN:num->bool) (n:num)
                     then (real_of_num:num->real)0
                     else (real_div:real->real->real)
                          ((real_pow:real->num->real)
                           ((real_neg:real->real)
                           ((real_of_num:num->real)1))
                          (((n:num) - 1) DIV 2))
                          ((real_of_num:num->real)(n:num)))
                    ((real_pow:real->num->real) (x:real) (n:num))) =
               (atn:real->real) (x:real) [11];
        (\(n':num).
             (real_mul:real->real->real)
             ((real_pow:real->num->real)
              ((real_abs:real->real) (x:real))
             (n:num))
             ((real_pow:real->num->real)
              ((real_abs:real->real) (x:real))
             (n':num))) sums
        (real_mul:real->real->real)
        ((real_pow:real->num->real) ((real_abs:real->real) (x:real))
        (n:num))
        ((real_inv:real->real)
        ((real_sub:real->real->real) ((real_of_num:num->real)1)
        ((real_abs:real->real) (x:real))))
        ==> (\(m:num).
                 (real_pow:real->num->real)
                 ((real_abs:real->real) (x:real))
                 ((n:num) + (m:num))) sums
            (real_mul:real->real->real)
            ((real_pow:real->num->real)
             ((real_abs:real->real) (x:real))
            (n:num))
            ((real_inv:real->real)
            ((real_sub:real->real->real) ((real_of_num:num->real)1)
            ((real_abs:real->real) (x:real)))) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [GSYM REAL_POW_ADD]),4,3,9,11;
        (\(n':num).
             (real_mul:real->real->real)
             ((real_pow:real->num->real)
              ((real_abs:real->real) (x:real))
             (n:num))
             ((\(n:num).
                   (real_pow:real->num->real)
                   ((real_abs:real->real) (x:real))
                   (n:num))
             (n':num))) sums
        (real_mul:real->real->real)
        ((real_pow:real->num->real) ((real_abs:real->real) (x:real))
        (n:num))
        ((real_inv:real->real)
        ((real_sub:real->real->real) ((real_of_num:num->real)1)
        ((real_abs:real->real) (x:real))))
        ==> (\(m:num).
                 (real_pow:real->num->real)
                 ((real_abs:real->real) (x:real))
                 ((m:num) + (n:num))) sums
            (real_mul:real->real->real)
            ((real_pow:real->num->real)
             ((real_abs:real->real) (x:real))
            (n:num))
            ((real_inv:real->real)
            ((real_sub:real->real->real) ((real_of_num:num->real)1)
            ((real_abs:real->real) (x:real)))) [13]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ADD_SYM])),4,3,9,11,12;
        (\(n:num).
             (real_pow:real->num->real)
             ((real_abs:real->real) (x:real))
             (n:num)) sums
        (real_inv:real->real)
        ((real_sub:real->real->real) ((real_of_num:num->real)1)
        ((real_abs:real->real) (x:real)))
        ==> (\(m:num).
                 (real_pow:real->num->real)
                 ((real_abs:real->real) (x:real))
                 ((m:num) + (n:num))) sums
            (real_mul:real->real->real)
            ((real_pow:real->num->real)
             ((real_abs:real->real) (x:real))
            (n:num))
            ((real_inv:real->real)
            ((real_sub:real->real->real) ((real_of_num:num->real)1)
            ((real_abs:real->real) (x:real)))) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (SPEC (parse_term "abs(x) pow n"))) (MATCH_MP SER_CMUL))),4,3,9,11,13;
        (\(m:num).
             (real_pow:real->num->real)
             ((real_abs:real->real) (x:real))
             ((m:num) + (n:num))) sums
        (real_mul:real->real->real)
        ((real_pow:real->num->real) ((real_abs:real->real) (x:real))
        (n:num))
        ((real_inv:real->real)
        ((real_sub:real->real->real) ((real_of_num:num->real)1)
        ((real_abs:real->real) (x:real)))) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (MATCH_MP GP))
     (MATCH_MP (REAL_ARITH (parse_term "abs(x) < &1 ==> abs(abs x) < &1"))))),4,3,9,11,14;
        (\(m:num).
             (real_pow:real->num->real)
             ((real_abs:real->real) (x:real))
             ((m:num) + (n:num))) sums
        (real_mul:real->real->real)
        ((real_pow:real->num->real) ((real_abs:real->real) (x:real))
        (n:num))
        ((real_inv:real->real)
        ((real_sub:real->real->real) ((real_of_num:num->real)1)
        ((real_abs:real->real) (x:real))))
        ==> (real_le:real->real->bool)
            ((real_abs:real->real)
            ((suminf:(num->real)->real)
            (\(n':num).
                 (real_mul:real->real->real)
                 (if (EVEN:num->bool) ((n':num) + (n:num))
                  then (real_of_num:num->real)0
                  else (real_div:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_neg:real->real)
                        ((real_of_num:num->real)1))
                       ((((n':num) + (n:num)) - 1) DIV 2))
                       ((real_of_num:num->real)((n':num) + (n:num))))
                 ((real_pow:real->num->real) (x:real)
                 ((n':num) + (n:num))))))
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            ((real_pow:real->num->real)
             ((real_abs:real->real) (x:real))
            (n:num))) [16]
        proof
          assume (\(m:num).
                      (real_pow:real->num->real)
                      ((real_abs:real->real) (x:real))
                      ((m:num) + (n:num))) sums
                 (real_mul:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_abs:real->real) (x:real))
                 (n:num))
                 ((real_inv:real->real)
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_abs:real->real) (x:real)))) [17];
          !(m:num).
              (real_le:real->real->bool)
              ((real_abs:real->real)
              ((real_mul:real->real->real)
               (if (EVEN:num->bool) ((m:num) + (n:num))
                then (real_of_num:num->real)0
                else (real_div:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_neg:real->real)
                      ((real_of_num:num->real)1))
                     ((((m:num) + (n:num)) - 1) DIV 2))
                     ((real_of_num:num->real)((m:num) + (n:num))))
              ((real_pow:real->num->real) (x:real) ((m:num) + (n:num)))))
              ((real_pow:real->num->real)
               ((real_abs:real->real) (x:real))
              ((m:num) + (n:num))) [18]
          proof
            let m be num;
            (EVEN:num->bool) ((m:num) + (n:num))
            ==> (real_le:real->real->bool)
                ((real_abs:real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)0)
                ((real_pow:real->num->real) (x:real)
                ((m:num) + (n:num)))))
                ((real_pow:real->num->real)
                 ((real_abs:real->real) (x:real))
                ((m:num) + (n:num))) [19]
            proof
              assume (EVEN:num->bool) ((m:num) + (n:num)) [20];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (SIMP_TAC [REAL_MUL_LZERO; REAL_ABS_NUM; REAL_POW_LE; REAL_ABS_POS]),4,3,9,11,17,20;
            ~(EVEN:num->bool) ((m:num) + (n:num))
            ==> (real_le:real->real->bool)
                ((real_abs:real->real)
                ((real_mul:real->real->real)
                 ((real_div:real->real->real)
                  ((real_pow:real->num->real)
                   ((real_neg:real->real) ((real_of_num:num->real)1))
                  ((((m:num) + (n:num)) - 1) DIV 2))
                 ((real_of_num:num->real)((m:num) + (n:num))))
                ((real_pow:real->num->real) (x:real)
                ((m:num) + (n:num)))))
                ((real_pow:real->num->real)
                 ((real_abs:real->real) (x:real))
                ((m:num) + (n:num))) [21]
            proof
              assume ~(EVEN:num->bool) ((m:num) + (n:num)) [22];
              ~((m:num) + (n:num) = 0) [23]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [EVEN]),4,3,9,11,17,22;
              (real_le:real->real->bool) ((real_of_num:num->real)1)
              ((real_of_num:num->real)((m:num) + (n:num))) [24]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_LE; ARITH_RULE (parse_term "1 <= n <=> ~(n = 0)")]),4,3,9,11,17,22,23;
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_of_num:num->real)1) /\
              (real_le:real->real->bool) ((real_of_num:num->real)1)
              ((real_of_num:num->real)((m:num) + (n:num))) [25]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),4,3,9,11,17,22,24;
              (real_le:real->real->bool)
              ((real_inv:real->real)
              ((real_of_num:num->real)((m:num) + (n:num))))
              ((real_inv:real->real) ((real_of_num:num->real)1)) [26]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_INV2),4,3,9,11,17,22,25;
              (real_le:real->real->bool)
              ((real_inv:real->real)
              ((real_of_num:num->real)((m:num) + (n:num))))
              ((real_of_num:num->real)1) [27]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_1]),4,3,9,11,17,22,26;
              (real_le:real->real->bool)
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)((m:num) + (n:num))))
              ((real_of_num:num->real)1) [28]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_div; REAL_MUL_LID]),4,3,9,11,17,22,27;
              (real_le:real->real->bool)
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)((m:num) + (n:num))))
              ((real_of_num:num->real)1) /\
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_pow:real->num->real)
               ((real_abs:real->real) (x:real))
              ((m:num) + (n:num))) [29]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [REAL_POW_LE; REAL_ABS_POS]),4,3,9,11,17,22,28;
              (real_le:real->real->bool)
              ((real_mul:real->real->real)
               ((real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_of_num:num->real)((m:num) + (n:num))))
              ((real_pow:real->num->real)
               ((real_abs:real->real) (x:real))
              ((m:num) + (n:num))))
              ((real_mul:real->real->real) ((real_of_num:num->real)1)
              ((real_pow:real->num->real)
               ((real_abs:real->real) (x:real))
              ((m:num) + (n:num)))) [30]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_RMUL),4,3,9,11,17,22,29;
              (real_le:real->real->bool)
              ((real_mul:real->real->real)
               ((real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_of_num:num->real)((m:num) + (n:num))))
              ((real_pow:real->num->real)
               ((real_abs:real->real) (x:real))
              ((m:num) + (n:num))))
              ((real_pow:real->num->real)
               ((real_abs:real->real) (x:real))
              ((m:num) + (n:num))) [31]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID]),4,3,9,11,17,22,30;
              (real_le:real->real->bool)
              ((real_mul:real->real->real)
               ((real_div:real->real->real)
                ((real_pow:real->num->real)
                 ((real_abs:real->real) ((real_of_num:num->real)1))
                ((((m:num) + (n:num)) - 1) DIV 2))
               ((real_abs:real->real)
               ((real_of_num:num->real)((m:num) + (n:num)))))
              ((real_pow:real->num->real)
               ((real_abs:real->real) (x:real))
              ((m:num) + (n:num))))
              ((real_pow:real->num->real)
               ((real_abs:real->real) (x:real))
              ((m:num) + (n:num))) [32]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_NUM; REAL_POW_ONE; REAL_MUL_LID]),4,3,9,11,17,22,31;
              (real_le:real->real->bool)
              ((real_abs:real->real)
              ((real_mul:real->real->real)
               ((real_div:real->real->real)
                ((real_pow:real->num->real)
                 ((real_neg:real->real) ((real_of_num:num->real)1))
                ((((m:num) + (n:num)) - 1) DIV 2))
               ((real_of_num:num->real)((m:num) + (n:num))))
              ((real_pow:real->num->real) (x:real) ((m:num) + (n:num)))))
              ((real_pow:real->num->real)
               ((real_abs:real->real) (x:real))
              ((m:num) + (n:num))) [33]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_MUL; REAL_ABS_DIV; REAL_ABS_POW; REAL_ABS_NEG]),4,3,9,11,17,22,32;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [REAL_MUL_LZERO; REAL_ABS_NUM; REAL_POW_LE; REAL_ABS_POS]),4,3,9,11,17,22,33;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC),4,3,9,11,17,19,21;
          (!(m:num).
               (real_le:real->real->bool)
               ((real_abs:real->real)
               ((real_mul:real->real->real)
                (if (EVEN:num->bool) ((m:num) + (n:num))
                 then (real_of_num:num->real)0
                 else (real_div:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_neg:real->real)
                       ((real_of_num:num->real)1))
                      ((((m:num) + (n:num)) - 1) DIV 2))
                      ((real_of_num:num->real)((m:num) + (n:num))))
               ((real_pow:real->num->real) (x:real)
               ((m:num) + (n:num)))))
               ((real_pow:real->num->real)
                ((real_abs:real->real) (x:real))
               ((m:num) + (n:num))))
          ==> (real_le:real->real->bool)
              ((real_abs:real->real)
              ((suminf:(num->real)->real)
              (\(n':num).
                   (real_mul:real->real->real)
                   (if (EVEN:num->bool) ((n':num) + (n:num))
                    then (real_of_num:num->real)0
                    else (real_div:real->real->real)
                         ((real_pow:real->num->real)
                          ((real_neg:real->real)
                          ((real_of_num:num->real)1))
                         ((((n':num) + (n:num)) - 1) DIV 2))
                         ((real_of_num:num->real)((n':num) + (n:num))))
                   ((real_pow:real->num->real) (x:real)
                   ((n':num) + (n:num))))))
              ((suminf:(num->real)->real)
              (\(m:num).
                   (real_pow:real->num->real)
                   ((real_abs:real->real) (x:real))
                   ((m:num) + (n:num)))) [34]
          proof
            assume !(m:num).
                       (real_le:real->real->bool)
                       ((real_abs:real->real)
                       ((real_mul:real->real->real)
                        (if (EVEN:num->bool) ((m:num) + (n:num))
                         then (real_of_num:num->real)0
                         else (real_div:real->real->real)
                              ((real_pow:real->num->real)
                               ((real_neg:real->real)
                               ((real_of_num:num->real)1))
                              ((((m:num) + (n:num)) - 1) DIV 2))
                              ((real_of_num:num->real)((m:num) +
                                                       (n:num))))
                       ((real_pow:real->num->real) (x:real)
                       ((m:num) + (n:num)))))
                       ((real_pow:real->num->real)
                        ((real_abs:real->real) (x:real))
                       ((m:num) + (n:num))) [35];
            (summable:(num->real)->bool)
            (\(m:num).
                 (real_pow:real->num->real)
                 ((real_abs:real->real) (x:real))
                 ((m:num) + (n:num))) [36]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SUM_SUMMABLE]),4,3,9,11,17,35;
            (?(N:num).
                 !(n':num).
                     (n':num) >= (N:num)
                     ==> (real_le:real->real->bool)
                         ((real_abs:real->real)
                         ((real_mul:real->real->real)
                          (if (EVEN:num->bool) ((n':num) + (n:num))
                           then (real_of_num:num->real)0
                           else (real_div:real->real->real)
                                ((real_pow:real->num->real)
                                 ((real_neg:real->real)
                                 ((real_of_num:num->real)1))
                                ((((n':num) + (n:num)) - 1) DIV 2))
                                ((real_of_num:num->real)((n':num) +
                                                         (n:num))))
                         ((real_pow:real->num->real) (x:real)
                         ((n':num) + (n:num)))))
                         ((\(m:num).
                               (real_pow:real->num->real)
                               ((real_abs:real->real) (x:real))
                               ((m:num) + (n:num)))
                         (n':num))) /\
            (summable:(num->real)->bool)
            (\(m:num).
                 (real_pow:real->num->real)
                 ((real_abs:real->real) (x:real))
                 ((m:num) + (n:num))) [37]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),4,3,9,11,17,35,36;
            ?(g:num->real).
                (?(N:num).
                     !(n':num).
                         (n':num) >= (N:num)
                         ==> (real_le:real->real->bool)
                             ((real_abs:real->real)
                             ((real_mul:real->real->real)
                              (if (EVEN:num->bool) ((n':num) + (n:num))
                               then (real_of_num:num->real)0
                               else (real_div:real->real->real)
                                    ((real_pow:real->num->real)
                                     ((real_neg:real->real)
                                     ((real_of_num:num->real)1))
                                    ((((n':num) + (n:num)) - 1) DIV 2))
                                    ((real_of_num:num->real)((n':num) +
                                                             (n:num))))
                             ((real_pow:real->num->real) (x:real)
                             ((n':num) + (n:num)))))
                             ((g:num->real) (n':num))) /\
                (summable:(num->real)->bool) (g:num->real) [38]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\m. abs(x) pow (m + n)")),4,3,9,11,17,35,37;
            (summable:(num->real)->bool)
            (\(m:num).
                 (real_abs:real->real)
                 ((real_mul:real->real->real)
                  (if (EVEN:num->bool) ((m:num) + (n:num))
                   then (real_of_num:num->real)0
                   else (real_div:real->real->real)
                        ((real_pow:real->num->real)
                         ((real_neg:real->real)
                         ((real_of_num:num->real)1))
                        ((((m:num) + (n:num)) - 1) DIV 2))
                        ((real_of_num:num->real)((m:num) + (n:num))))
                 ((real_pow:real->num->real) (x:real)
                 ((m:num) + (n:num))))) [39]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SER_COMPARA),4,3,9,11,17,35,38;
            (real_le:real->real->bool)
            ((real_abs:real->real)
            ((suminf:(num->real)->real)
            (\(n':num).
                 (real_mul:real->real->real)
                 (if (EVEN:num->bool) ((n':num) + (n:num))
                  then (real_of_num:num->real)0
                  else (real_div:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_neg:real->real)
                        ((real_of_num:num->real)1))
                       ((((n':num) + (n:num)) - 1) DIV 2))
                       ((real_of_num:num->real)((n':num) + (n:num))))
                 ((real_pow:real->num->real) (x:real)
                 ((n':num) + (n:num))))))
            ((suminf:(num->real)->real)
            (\(m:num).
                 (real_abs:real->real)
                 ((real_mul:real->real->real)
                  (if (EVEN:num->bool) ((m:num) + (n:num))
                   then (real_of_num:num->real)0
                   else (real_div:real->real->real)
                        ((real_pow:real->num->real)
                         ((real_neg:real->real)
                         ((real_of_num:num->real)1))
                        ((((m:num) + (n:num)) - 1) DIV 2))
                        ((real_of_num:num->real)((m:num) + (n:num))))
                 ((real_pow:real->num->real) (x:real)
                 ((m:num) + (n:num)))))) [40]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SER_ABS),4,3,9,11,17,35,39;
            (summable:(num->real)->bool)
            (\(m:num).
                 (real_abs:real->real)
                 ((real_mul:real->real->real)
                  (if (EVEN:num->bool) ((m:num) + (n:num))
                   then (real_of_num:num->real)0
                   else (real_div:real->real->real)
                        ((real_pow:real->num->real)
                         ((real_neg:real->real)
                         ((real_of_num:num->real)1))
                        ((((m:num) + (n:num)) - 1) DIV 2))
                        ((real_of_num:num->real)((m:num) + (n:num))))
                 ((real_pow:real->num->real) (x:real)
                 ((m:num) + (n:num))))) /\
            (summable:(num->real)->bool)
            (\(m:num).
                 (real_pow:real->num->real)
                 ((real_abs:real->real) (x:real))
                 ((m:num) + (n:num))) [41]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,9,11,17,35,39,36;
            (!(n':num).
                 (real_le:real->real->bool)
                 ((\(m:num).
                       (real_abs:real->real)
                       ((real_mul:real->real->real)
                        (if (EVEN:num->bool) ((m:num) + (n:num))
                         then (real_of_num:num->real)0
                         else (real_div:real->real->real)
                              ((real_pow:real->num->real)
                               ((real_neg:real->real)
                               ((real_of_num:num->real)1))
                              ((((m:num) + (n:num)) - 1) DIV 2))
                              ((real_of_num:num->real)((m:num) +
                                                       (n:num))))
                       ((real_pow:real->num->real) (x:real)
                       ((m:num) + (n:num)))))
                 (n':num))
                 ((\(m:num).
                       (real_pow:real->num->real)
                       ((real_abs:real->real) (x:real))
                       ((m:num) + (n:num)))
                 (n':num))) /\
            (summable:(num->real)->bool)
            (\(m:num).
                 (real_abs:real->real)
                 ((real_mul:real->real->real)
                  (if (EVEN:num->bool) ((m:num) + (n:num))
                   then (real_of_num:num->real)0
                   else (real_div:real->real->real)
                        ((real_pow:real->num->real)
                         ((real_neg:real->real)
                         ((real_of_num:num->real)1))
                        ((((m:num) + (n:num)) - 1) DIV 2))
                        ((real_of_num:num->real)((m:num) + (n:num))))
                 ((real_pow:real->num->real) (x:real)
                 ((m:num) + (n:num))))) /\
            (summable:(num->real)->bool)
            (\(m:num).
                 (real_pow:real->num->real)
                 ((real_abs:real->real) (x:real))
                 ((m:num) + (n:num))) [42]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),4,3,9,11,17,35,41;
            (real_le:real->real->bool)
            ((suminf:(num->real)->real)
            (\(m:num).
                 (real_abs:real->real)
                 ((real_mul:real->real->real)
                  (if (EVEN:num->bool) ((m:num) + (n:num))
                   then (real_of_num:num->real)0
                   else (real_div:real->real->real)
                        ((real_pow:real->num->real)
                         ((real_neg:real->real)
                         ((real_of_num:num->real)1))
                        ((((m:num) + (n:num)) - 1) DIV 2))
                        ((real_of_num:num->real)((m:num) + (n:num))))
                 ((real_pow:real->num->real) (x:real)
                 ((m:num) + (n:num))))))
            ((suminf:(num->real)->real)
            (\(m:num).
                 (real_pow:real->num->real)
                 ((real_abs:real->real) (x:real))
                 ((m:num) + (n:num)))) [43]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SER_LE),4,3,9,11,17,35,42;
            (real_le:real->real->bool)
            ((real_abs:real->real)
            ((suminf:(num->real)->real)
            (\(n':num).
                 (real_mul:real->real->real)
                 (if (EVEN:num->bool) ((n':num) + (n:num))
                  then (real_of_num:num->real)0
                  else (real_div:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_neg:real->real)
                        ((real_of_num:num->real)1))
                       ((((n':num) + (n:num)) - 1) DIV 2))
                       ((real_of_num:num->real)((n':num) + (n:num))))
                 ((real_pow:real->num->real) (x:real)
                 ((n':num) + (n:num))))))
            ((suminf:(num->real)->real)
            (\(m:num).
                 (real_abs:real->real)
                 ((real_mul:real->real->real)
                  (if (EVEN:num->bool) ((m:num) + (n:num))
                   then (real_of_num:num->real)0
                   else (real_div:real->real->real)
                        ((real_pow:real->num->real)
                         ((real_neg:real->real)
                         ((real_of_num:num->real)1))
                        ((((m:num) + (n:num)) - 1) DIV 2))
                        ((real_of_num:num->real)((m:num) + (n:num))))
                 ((real_pow:real->num->real) (x:real)
                 ((m:num) + (n:num)))))) /\
            (real_le:real->real->bool)
            ((suminf:(num->real)->real)
            (\(m:num).
                 (real_abs:real->real)
                 ((real_mul:real->real->real)
                  (if (EVEN:num->bool) ((m:num) + (n:num))
                   then (real_of_num:num->real)0
                   else (real_div:real->real->real)
                        ((real_pow:real->num->real)
                         ((real_neg:real->real)
                         ((real_of_num:num->real)1))
                        ((((m:num) + (n:num)) - 1) DIV 2))
                        ((real_of_num:num->real)((m:num) + (n:num))))
                 ((real_pow:real->num->real) (x:real)
                 ((m:num) + (n:num))))))
            ((suminf:(num->real)->real)
            (\(m:num).
                 (real_pow:real->num->real)
                 ((real_abs:real->real) (x:real))
                 ((m:num) + (n:num)))) [44]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,9,11,17,35,40,43;
            ?(y:real).
                (real_le:real->real->bool)
                ((real_abs:real->real)
                ((suminf:(num->real)->real)
                (\(n':num).
                     (real_mul:real->real->real)
                     (if (EVEN:num->bool) ((n':num) + (n:num))
                      then (real_of_num:num->real)0
                      else (real_div:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_neg:real->real)
                            ((real_of_num:num->real)1))
                           ((((n':num) + (n:num)) - 1) DIV 2))
                           ((real_of_num:num->real)((n':num) + (n:num))))
                     ((real_pow:real->num->real) (x:real)
                     ((n':num) + (n:num))))))
                (y:real) /\
                (real_le:real->real->bool) (y:real)
                ((suminf:(num->real)->real)
                (\(m:num).
                     (real_pow:real->num->real)
                     ((real_abs:real->real) (x:real))
                     ((m:num) + (n:num)))) [45]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "suminf (\\m. abs((if EVEN (m + n) then &0\n                     else --(&1) pow (((m + n) - 1) DIV 2) / &(m + n)) *\n                    x pow (m + n)))")),4,3,9,11,17,35,44;
            (real_le:real->real->bool)
            ((real_abs:real->real)
            ((suminf:(num->real)->real)
            (\(n':num).
                 (real_mul:real->real->real)
                 (if (EVEN:num->bool) ((n':num) + (n:num))
                  then (real_of_num:num->real)0
                  else (real_div:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_neg:real->real)
                        ((real_of_num:num->real)1))
                       ((((n':num) + (n:num)) - 1) DIV 2))
                       ((real_of_num:num->real)((n':num) + (n:num))))
                 ((real_pow:real->num->real) (x:real)
                 ((n':num) + (n:num))))))
            ((suminf:(num->real)->real)
            (\(m:num).
                 (real_pow:real->num->real)
                 ((real_abs:real->real) (x:real))
                 ((m:num) + (n:num)))) [46]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),4,3,9,11,17,35,45;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ALL_TAC),4,3,9,11,17,35,46;
          (real_le:real->real->bool)
          ((real_abs:real->real)
          ((suminf:(num->real)->real)
          (\(n':num).
               (real_mul:real->real->real)
               (if (EVEN:num->bool) ((n':num) + (n:num))
                then (real_of_num:num->real)0
                else (real_div:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_neg:real->real)
                      ((real_of_num:num->real)1))
                     ((((n':num) + (n:num)) - 1) DIV 2))
                     ((real_of_num:num->real)((n':num) + (n:num))))
               ((real_pow:real->num->real) (x:real)
               ((n':num) + (n:num))))))
          ((suminf:(num->real)->real)
          (\(m:num).
               (real_pow:real->num->real)
               ((real_abs:real->real) (x:real))
               ((m:num) + (n:num)))) [47] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!m. abs((if EVEN (m + n) then &0\n             else --(&1) pow (((m + n) - 1) DIV 2) / &(m + n)) *\n             x pow (m + n))\n        <= abs(x) pow (m + n)")
  ASSUME_TAC),4,3,9,11,17,18,34;
          (real_le:real->real->bool)
          ((real_pow:real->num->real) ((real_of_num:num->real)2) 1)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (k:num)) [48] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [REAL_POW_MONO;
  REAL_OF_NUM_LE;
  ARITH;
  ARITH_RULE (parse_term "~(k = 0) ==> 1 <= k")]),4,3,9,11,17;
          (real_le:real->real->bool) ((real_of_num:num->real)2)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (k:num)) [49]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW_1]),4,3,9,11,17,48;
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_of_num:num->real)2) /\
          (real_le:real->real->bool) ((real_of_num:num->real)2)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (k:num)) [50]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),4,3,9,11,17,49;
          (real_le:real->real->bool)
          ((real_inv:real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (k:num)))
          ((real_inv:real->real) ((real_of_num:num->real)2)) [51]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_INV2),4,3,9,11,17,50;
          (real_le:real->real->bool)
          ((real_inv:real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (k:num)))
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)2)) [52]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_div; REAL_MUL_LID]),4,3,9,11,17,51;
          (real_le:real->real->bool) ((real_abs:real->real) (x:real))
          ((real_inv:real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (k:num))) /\
          (real_le:real->real->bool)
          ((real_inv:real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (k:num)))
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)2)) [53]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,9,11,17,52;
          ?(y:real).
              (real_le:real->real->bool)
              ((real_abs:real->real) (x:real))
              (y:real) /\
              (real_le:real->real->bool) (y:real)
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)2)) [54]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "inv(&2 pow k)")),4,3,9,11,17,53;
          (real_le:real->real->bool) ((real_abs:real->real) (x:real))
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)2)) [55]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),4,3,9,11,17,54;
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_inv:real->real) ((real_of_num:num->real)2)) /\
          (real_le:real->real->bool) ((real_abs:real->real) (x:real))
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          ((real_inv:real->real) ((real_of_num:num->real)2))) [56]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),4,3,9,11,17,55;
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_inv:real->real) ((real_of_num:num->real)2)) /\
          (real_le:real->real->bool)
          ((real_inv:real->real) ((real_of_num:num->real)2))
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          ((real_abs:real->real) (x:real))) [57]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ARITH (parse_term "a <= &1 - b <=> b <= &1 - a")]),4,3,9,11,17,56;
          (real_le:real->real->bool)
          ((real_inv:real->real)
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          ((real_abs:real->real) (x:real))))
          ((real_inv:real->real)
          ((real_inv:real->real) ((real_of_num:num->real)2))) [58]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_INV2),4,3,9,11,17,57;
          (real_le:real->real->bool)
          ((real_inv:real->real)
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          ((real_abs:real->real) (x:real))))
          ((real_of_num:num->real)2) [59]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_INV]),4,3,9,11,17,58;
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_pow:real->num->real) ((real_abs:real->real) (x:real))
          (n:num)) /\
          (real_le:real->real->bool)
          ((real_inv:real->real)
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          ((real_abs:real->real) (x:real))))
          ((real_of_num:num->real)2) [60]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC [REAL_ABS_POS; REAL_POW_LE]),4,3,9,11,17,59;
          (real_le:real->real->bool)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_abs:real->real) (x:real))
           (n:num))
          ((real_inv:real->real)
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          ((real_abs:real->real) (x:real)))))
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_abs:real->real) (x:real))
           (n:num))
          ((real_of_num:num->real)2)) [61]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LMUL),4,3,9,11,17,60;
          (real_le:real->real->bool)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_abs:real->real) (x:real))
           (n:num))
          ((real_inv:real->real)
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          ((real_abs:real->real) (x:real)))))
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_pow:real->num->real) ((real_abs:real->real) (x:real))
          (n:num))) [62]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM]),4,3,9,11,17,61;
          (real_le:real->real->bool)
          ((suminf:(num->real)->real)
          (\(m:num).
               (real_pow:real->num->real)
               ((real_abs:real->real) (x:real))
               ((m:num) + (n:num))))
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_pow:real->num->real) ((real_abs:real->real) (x:real))
          (n:num))) [63]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) SUBST1_TAC SYM) (MATCH_MP SUM_UNIQ))),4,3,9,11,17,62;
          (real_le:real->real->bool)
          ((real_abs:real->real)
          ((suminf:(num->real)->real)
          (\(n':num).
               (real_mul:real->real->real)
               (if (EVEN:num->bool) ((n':num) + (n:num))
                then (real_of_num:num->real)0
                else (real_div:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_neg:real->real)
                      ((real_of_num:num->real)1))
                     ((((n':num) + (n:num)) - 1) DIV 2))
                     ((real_of_num:num->real)((n':num) + (n:num))))
               ((real_pow:real->num->real) (x:real)
               ((n':num) + (n:num))))))
          ((suminf:(num->real)->real)
          (\(m:num).
               (real_pow:real->num->real)
               ((real_abs:real->real) (x:real))
               ((m:num) + (n:num)))) /\
          (real_le:real->real->bool)
          ((suminf:(num->real)->real)
          (\(m:num).
               (real_pow:real->num->real)
               ((real_abs:real->real) (x:real))
               ((m:num) + (n:num))))
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_pow:real->num->real) ((real_abs:real->real) (x:real))
          (n:num))) [64]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,9,11,17,47,63;
          ?(y:real).
              (real_le:real->real->bool)
              ((real_abs:real->real)
              ((suminf:(num->real)->real)
              (\(n':num).
                   (real_mul:real->real->real)
                   (if (EVEN:num->bool) ((n':num) + (n:num))
                    then (real_of_num:num->real)0
                    else (real_div:real->real->real)
                         ((real_pow:real->num->real)
                          ((real_neg:real->real)
                          ((real_of_num:num->real)1))
                         ((((n':num) + (n:num)) - 1) DIV 2))
                         ((real_of_num:num->real)((n':num) + (n:num))))
                   ((real_pow:real->num->real) (x:real)
                   ((n':num) + (n:num))))))
              (y:real) /\
              (real_le:real->real->bool) (y:real)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_pow:real->num->real)
               ((real_abs:real->real) (x:real))
              (n:num))) [65]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "suminf (\\m. abs(x) pow (m + n))")),4,3,9,11,17,64;
          (real_le:real->real->bool)
          ((real_abs:real->real)
          ((suminf:(num->real)->real)
          (\(n':num).
               (real_mul:real->real->real)
               (if (EVEN:num->bool) ((n':num) + (n:num))
                then (real_of_num:num->real)0
                else (real_div:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_neg:real->real)
                      ((real_of_num:num->real)1))
                     ((((n':num) + (n:num)) - 1) DIV 2))
                     ((real_of_num:num->real)((n':num) + (n:num))))
               ((real_pow:real->num->real) (x:real)
               ((n':num) + (n:num))))))
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_pow:real->num->real) ((real_abs:real->real) (x:real))
          (n:num))) [66]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),4,3,9,11,17,65;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC),4,3,9,11,17,66;
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((suminf:(num->real)->real)
        (\(n':num).
             (real_mul:real->real->real)
             (if (EVEN:num->bool) ((n':num) + (n:num))
              then (real_of_num:num->real)0
              else (real_div:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_neg:real->real) ((real_of_num:num->real)1))
                   ((((n':num) + (n:num)) - 1) DIV 2))
                   ((real_of_num:num->real)((n':num) + (n:num))))
             ((real_pow:real->num->real) (x:real) ((n':num) + (n:num))))))
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_pow:real->num->real) ((real_abs:real->real) (x:real))
        (n:num))) [67] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(\\m. abs(x) pow (m + n)) sums (abs(x) pow n) * inv(&1 - abs(x))")
  ASSUME_TAC),4,3,9,11,15,16;
        (real_sub:real->real->real) ((atn:real->real) (x:real))
        ((psum:num#num->(num->real)->real) (0,(n:num))
        (\(n:num).
             (real_mul:real->real->real)
             (if (EVEN:num->bool) (n:num)
              then (real_of_num:num->real)0
              else (real_div:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_neg:real->real) ((real_of_num:num->real)1))
                   (((n:num) - 1) DIV 2))
                   ((real_of_num:num->real)(n:num)))
             ((real_pow:real->num->real) (x:real) (n:num)))) =
        (suminf:(num->real)->real)
        (\(n':num).
             (real_mul:real->real->real)
             (if (EVEN:num->bool) ((n':num) + (n:num))
              then (real_of_num:num->real)0
              else (real_div:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_neg:real->real) ((real_of_num:num->real)1))
                   ((((n':num) + (n:num)) - 1) DIV 2))
                   ((real_of_num:num->real)((n':num) + (n:num))))
             ((real_pow:real->num->real) (x:real) ((n':num) + (n:num))))
        ==> (real_le:real->real->bool)
            ((real_abs:real->real)
            ((real_sub:real->real->real) ((atn:real->real) (x:real))
            ((psum:num#num->(num->real)->real) (0,(n:num))
            (\(m:num).
                 (real_mul:real->real->real)
                 (if (EVEN:num->bool) (m:num)
                  then (real_of_num:num->real)0
                  else (real_div:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_neg:real->real)
                        ((real_of_num:num->real)1))
                       (((m:num) - 1) DIV 2))
                       ((real_of_num:num->real)(m:num)))
                 ((real_pow:real->num->real) (x:real) (m:num))))))
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            ((real_pow:real->num->real)
             ((real_abs:real->real) (x:real))
            (n:num))) [68]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "abs(r) <= e ==> (f - s = r) ==> abs(f - s) <= e"))),4,3,9,11,67;
        (\(n':num).
             (real_mul:real->real->real)
             (if (EVEN:num->bool) ((n':num) + (n:num))
              then (real_of_num:num->real)0
              else (real_div:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_neg:real->real) ((real_of_num:num->real)1))
                   ((((n':num) + (n:num)) - 1) DIV 2))
                   ((real_of_num:num->real)((n':num) + (n:num))))
             ((real_pow:real->num->real) (x:real) ((n':num) + (n:num)))) sums
        (real_sub:real->real->real) ((atn:real->real) (x:real))
        ((psum:num#num->(num->real)->real) (0,(n:num))
        (\(n:num).
             (real_mul:real->real->real)
             (if (EVEN:num->bool) (n:num)
              then (real_of_num:num->real)0
              else (real_div:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_neg:real->real) ((real_of_num:num->real)1))
                   (((n:num) - 1) DIV 2))
                   ((real_of_num:num->real)(n:num)))
             ((real_pow:real->num->real) (x:real) (n:num))))
        ==> (real_le:real->real->bool)
            ((real_abs:real->real)
            ((real_sub:real->real->real) ((atn:real->real) (x:real))
            ((psum:num#num->(num->real)->real) (0,(n:num))
            (\(m:num).
                 (real_mul:real->real->real)
                 (if (EVEN:num->bool) (m:num)
                  then (real_of_num:num->real)0
                  else (real_div:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_neg:real->real)
                        ((real_of_num:num->real)1))
                       (((m:num) - 1) DIV 2))
                       ((real_of_num:num->real)(m:num)))
                 ((real_pow:real->num->real) (x:real) (m:num))))))
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            ((real_pow:real->num->real)
             ((real_abs:real->real) (x:real))
            (n:num))) [69]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP SUM_UNIQ))),4,3,9,11,68;
        (\(n':num).
             (\(n:num).
                  (real_mul:real->real->real)
                  (if (EVEN:num->bool) (n:num)
                   then (real_of_num:num->real)0
                   else (real_div:real->real->real)
                        ((real_pow:real->num->real)
                         ((real_neg:real->real)
                         ((real_of_num:num->real)1))
                        (((n:num) - 1) DIV 2))
                        ((real_of_num:num->real)(n:num)))
                  ((real_pow:real->num->real) (x:real) (n:num)))
             ((n':num) + (n:num))) sums
        (real_sub:real->real->real)
        ((suminf:(num->real)->real)
        (\(n:num).
             (real_mul:real->real->real)
             (if (EVEN:num->bool) (n:num)
              then (real_of_num:num->real)0
              else (real_div:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_neg:real->real) ((real_of_num:num->real)1))
                   (((n:num) - 1) DIV 2))
                   ((real_of_num:num->real)(n:num)))
             ((real_pow:real->num->real) (x:real) (n:num))))
        ((psum:num#num->(num->real)->real) (0,(n:num))
        (\(n:num).
             (real_mul:real->real->real)
             (if (EVEN:num->bool) (n:num)
              then (real_of_num:num->real)0
              else (real_div:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_neg:real->real) ((real_of_num:num->real)1))
                   (((n:num) - 1) DIV 2))
                   ((real_of_num:num->real)(n:num)))
             ((real_pow:real->num->real) (x:real) (n:num))))
        ==> (real_le:real->real->bool)
            ((real_abs:real->real)
            ((real_sub:real->real->real) ((atn:real->real) (x:real))
            ((psum:num#num->(num->real)->real) (0,(n:num))
            (\(m:num).
                 (real_mul:real->real->real)
                 (if (EVEN:num->bool) (m:num)
                  then (real_of_num:num->real)0
                  else (real_div:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_neg:real->real)
                        ((real_of_num:num->real)1))
                       (((m:num) - 1) DIV 2))
                       ((real_of_num:num->real)(m:num)))
                 ((real_pow:real->num->real) (x:real) (m:num))))))
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            ((real_pow:real->num->real)
             ((real_abs:real->real) (x:real))
            (n:num))) [70]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),4,3,9,11,69;
        (!(k:num).
             (\(n:num).
                  (\(n:num).
                       (real_mul:real->real->real)
                       (if (EVEN:num->bool) (n:num)
                        then (real_of_num:num->real)0
                        else (real_div:real->real->real)
                             ((real_pow:real->num->real)
                              ((real_neg:real->real)
                              ((real_of_num:num->real)1))
                             (((n:num) - 1) DIV 2))
                             ((real_of_num:num->real)(n:num)))
                       ((real_pow:real->num->real) (x:real) (n:num)))
                  ((n:num) + (k:num))) sums
             (real_sub:real->real->real)
             ((suminf:(num->real)->real)
             (\(n:num).
                  (real_mul:real->real->real)
                  (if (EVEN:num->bool) (n:num)
                   then (real_of_num:num->real)0
                   else (real_div:real->real->real)
                        ((real_pow:real->num->real)
                         ((real_neg:real->real)
                         ((real_of_num:num->real)1))
                        (((n:num) - 1) DIV 2))
                        ((real_of_num:num->real)(n:num)))
                  ((real_pow:real->num->real) (x:real) (n:num))))
             ((psum:num#num->(num->real)->real) (0,(k:num))
             (\(n:num).
                  (real_mul:real->real->real)
                  (if (EVEN:num->bool) (n:num)
                   then (real_of_num:num->real)0
                   else (real_div:real->real->real)
                        ((real_pow:real->num->real)
                         ((real_neg:real->real)
                         ((real_of_num:num->real)1))
                        (((n:num) - 1) DIV 2))
                        ((real_of_num:num->real)(n:num)))
                  ((real_pow:real->num->real) (x:real) (n:num)))))
        ==> (real_le:real->real->bool)
            ((real_abs:real->real)
            ((real_sub:real->real->real) ((atn:real->real) (x:real))
            ((psum:num#num->(num->real)->real) (0,(n:num))
            (\(m:num).
                 (real_mul:real->real->real)
                 (if (EVEN:num->bool) (m:num)
                  then (real_of_num:num->real)0
                  else (real_div:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_neg:real->real)
                        ((real_of_num:num->real)1))
                       (((m:num) - 1) DIV 2))
                       ((real_of_num:num->real)(m:num)))
                 ((real_pow:real->num->real) (x:real) (m:num))))))
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            ((real_pow:real->num->real)
             ((real_abs:real->real) (x:real))
            (n:num))) [71]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "n:num"))))),4,3,9,11,70;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP SER_OFFSET))),4,3,9,11,71;
      (\(n:num).
           (real_mul:real->real->real)
           (if (EVEN:num->bool) (n:num)
            then (real_of_num:num->real)0
            else (real_div:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_neg:real->real) ((real_of_num:num->real)1))
                 (((n:num) - 1) DIV 2))
                 ((real_of_num:num->real)(n:num)))
           ((real_pow:real->num->real) (x:real) (n:num))) sums
      (atn:real->real) (x:real)
      ==> (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) ((atn:real->real) (x:real))
          ((psum:num#num->(num->real)->real) (0,(n:num))
          (\(m:num).
               (real_mul:real->real->real)
               (if (EVEN:num->bool) (m:num)
                then (real_of_num:num->real)0
                else (real_div:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_neg:real->real)
                      ((real_of_num:num->real)1))
                     (((m:num) - 1) DIV 2))
                     ((real_of_num:num->real)(m:num)))
               ((real_pow:real->num->real) (x:real) (m:num))))))
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_pow:real->num->real) ((real_abs:real->real) (x:real))
          (n:num))) [72] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  (fun th ->
     then_ (ASSUME_TAC (SYM (MATCH_MP SUM_UNIQ th)))
       (MP_TAC (MATCH_MP SUM_SUMMABLE th)))),4,3,9,10;
      (real_le:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) ((atn:real->real) (x:real))
      ((psum:num#num->(num->real)->real) (0,(n:num))
      (\(m:num).
           (real_mul:real->real->real)
           (if (EVEN:num->bool) (m:num)
            then (real_of_num:num->real)0
            else (real_div:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_neg:real->real) ((real_of_num:num->real)1))
                 (((m:num) - 1) DIV 2))
                 ((real_of_num:num->real)(m:num)))
           ((real_pow:real->num->real) (x:real) (m:num))))))
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_pow:real->num->real) ((real_abs:real->real) (x:real))
      (n:num))) [73]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP REAL_ATN_POWSER))),4,3,9,72;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),4,3,9,73;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "abs(x) < &1") ASSUME_TAC),4,3,7,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MCLAURIN_ATN_APPROX = Miz3_inline.prove
 (`!x n k. abs(x) <= inv(&2 pow k) /\ ~(k = 0)
           ==> abs(atn x -
                   sum(0,n) (\m. (if EVEN m then &0
                                  else --(&1) pow ((m - 1) DIV 2) / &m) *
                                  x pow m))
               <= inv(&2 pow (n * k - 1))`,
  ("@binding:Examples/machin.ml:423:4:MCLAURIN_ATN_APPROX:0", {miz|!x n k. (abs x <= inv (&2 pow k) /\ ~(k = 0)
==> abs
    (atn x -
     sum (0,n)
     (\m.
          (if EVEN m then &0 else -- &1 pow ((m - 1) DIV 2) / &m) *
          x pow m)) <=
    inv (&2 pow (n * k - 1)))
proof
  let x be real;
  let n k be num;
  assume abs x <= inv (&2 pow k) /\ ~(k = 0) [hyp];
  cases;
  suppose n = 0 [case_hyp];
    abs x <= inv (&2) [fact]
    proof
      exists y. abs x <= y /\ y <= inv (&2) [sufficient14]
      proof
        take inv (&2 pow k);
        &2 pow 1 <= &2 pow k [sufficient18] by ASM_SIMP_TAC
          [REAL_POW_MONO;
          REAL_OF_NUM_LE;
          ARITH;
          ARITH_RULE `~(k = 0) ==> 1 <= k`], hyp;
        &2 <= &2 pow k [sufficient17] by GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW_1], hyp, case_hyp, sufficient18;
        &0 < &2 /\ &2 <= &2 pow k [sufficient16] by CONV_TAC REAL_RAT_REDUCE_CONV, hyp, case_hyp, sufficient17;
        inv (&2 pow k) <= inv (&2) [sufficient15] by MATCH_MP_TAC REAL_LE_INV2, sufficient16;
      qed by ASM_REWRITE_TAC [], hyp, case_hyp, sufficient15;
    qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient14;
    exists y. abs (x pow 1) + &2 * abs x pow 2 <= y /\ y <= &1 [sufficient10]
    proof
      take inv (&2) + &2 * inv (&2) pow 2;
      abs x <= inv (&2) /\ &2 * abs x pow 2 <= &2 * inv (&2) pow 2 [sufficient13] by (ASM_REWRITE_TAC [] THEN ASM_SIMP_TAC
        [REAL_LE_LMUL_EQ;
        REAL_OF_NUM_LT;
        ARITH;
        REAL_POW_LE2;
        REAL_OF_NUM_LE;
        REAL_ABS_POS]), hyp, case_hyp, fact;
      abs x + &2 * abs x pow 2 <= inv (&2) + &2 * inv (&2) pow 2 [sufficient12] by MATCH_MP_TAC REAL_LE_ADD2, sufficient13;
      abs (x pow 1) + &2 * abs x pow 2 <= inv (&2) + &2 * inv (&2) pow 2 /\
      true [sufficient11] by REWRITE_TAC [REAL_POW_1], sufficient12;
    qed by CONV_TAC (RAND_CONV REAL_RAT_REDUCE_CONV), hyp, case_hyp, fact, sufficient11;
    abs (x pow 1) + &2 * abs x pow 2 <= &1 [sufficient9] by MATCH_MP_TAC REAL_LE_TRANS, sufficient10;
    abs (&0 + &1 * x pow 1) + &2 * abs x pow 2 <= &1 [sufficient8] by REWRITE_TAC [real_div; REAL_MUL_LID; REAL_INV_1; REAL_ADD_LID], sufficient9;
    abs (&0 * &1 + -- &1 pow 0 / &1 * x pow 1) + &2 * abs x pow 2 <=
    inv (&1) [sufficient7] by CONV_TAC REAL_RAT_REDUCE_CONV, hyp, case_hyp, sufficient8;
    abs
    ((if EVEN 0 then &0 else -- &1 pow ((0 - 1) DIV 2) / &0) * &1 +
     (if EVEN (0 + 1)
      then &0
      else -- &1 pow (((0 + 1) - 1) DIV 2) / &(0 + 1)) *
     x pow (0 + 1)) +
    &2 * abs x pow 2 <=
    inv (&1) [sufficient6] by CONV_TAC NUM_REDUCE_CONV, hyp, case_hyp, sufficient7;
    abs
    ((\m.
          (if EVEN m then &0 else -- &1 pow ((m - 1) DIV 2) / &m) * x pow m)
     0 +
     (\m.
          (if EVEN m then &0 else -- &1 pow ((m - 1) DIV 2) / &m) * x pow m)
     (0 + 1)) +
    &2 * abs x pow 2 <=
    inv (&2 pow 0) [sufficient5] by REWRITE_TAC [real_pow; REAL_POW_1], sufficient6;
    abs
    (sum (0,2)
    (\m. (if EVEN m then &0 else -- &1 pow ((m - 1) DIV 2) / &m) * x pow m)) +
    &2 * abs x pow 2 <=
    inv (&2 pow 0) [sufficient4] by CONV_TAC (ONCE_DEPTH_CONV REAL_SUM_CONV), hyp, case_hyp, sufficient5;
    abs
    (atn x -
     sum (0,2)
     (\m.
          (if EVEN m then &0 else -- &1 pow ((m - 1) DIV 2) / &m) * x pow m)) <=
    &2 * abs x pow 2
    ==> abs (atn x) <= inv (&2 pow 0) [sufficient3] by MATCH_MP_TAC
      (REAL_ARITH
         `abs(y) + d <= e ==> abs(x - y) <= d ==> abs(x) <= e`), sufficient4;
    (abs x <= inv (&2 pow k) /\ ~(k = 0)
     ==> abs
         (atn x -
          sum (0,2)
          (\m.
               (if EVEN m then &0 else -- &1 pow ((m - 1) DIV 2) / &m) *
               x pow m)) <=
         &2 * abs x pow 2)
    ==> abs (atn x) <= inv (&2 pow 0) [sufficient2] by ASM_REWRITE_TAC [], hyp, case_hyp, sufficient3;
    abs (atn x) <= inv (&2 pow 0) [sufficient] by MP_TAC
      (SPECL [`x:real`; `2`; `k:num`]
         MCLAURIN_ATN_SIMPLE), hyp, case_hyp, sufficient2;
  qed by ASM_REWRITE_TAC [sum; REAL_SUB_RZERO; MULT_CLAUSES; SUB_0], hyp, case_hyp, sufficient;
  suppose ~(n = 0) [case_hyp2];
    exists y.
        abs
        (atn x -
         sum (0,n)
         (\m.
              (if EVEN m then &0 else -- &1 pow ((m - 1) DIV 2) / &m) *
              x pow m)) <=
        y /\
        y <= inv (&2 pow (n * k - 1)) [sufficient19]
    proof
      take &2 * abs x pow n;
      thus abs
      (atn x -
       sum (0,n)
       (\m.
            (if EVEN m then &0 else -- &1 pow ((m - 1) DIV 2) / &m) * x pow m)) <=
      &2 * abs x pow n
      proof
        exists k. abs x <= inv (&2 pow k) /\ ~(k = 0) [sufficient28] by ASM_MESON_TAC [], hyp, case_hyp2;
      qed by MATCH_MP_TAC MCLAURIN_ATN_SIMPLE, sufficient28;
      thus &2 * abs x pow n <= inv (&2 pow (n * k - 1))
      proof
        &0 <= abs x /\ abs x <= inv (&2 pow k) [sufficient27] by ASM_REWRITE_TAC [REAL_ABS_POS], hyp;
        abs x pow n <= inv (&2 pow k) pow n [sufficient26] by MATCH_MP_TAC REAL_POW_LE2, sufficient27;
        abs x pow n <= inv (&2 pow k pow n) [sufficient25] by ONCE_REWRITE_TAC [GSYM REAL_POW_INV], sufficient26;
        abs x pow n <= inv (&2 pow (k * n)) [sufficient24] by REWRITE_TAC [GSYM REAL_POW_POW], sufficient25;
        abs x pow n <= inv (&2 pow (n * k)) [sufficient23] by ONCE_REWRITE_TAC [MULT_SYM], sufficient24;
        &2 * abs x pow n <= &2 * inv (&2 pow (n * k)) [sufficient22] by SIMP_TAC [REAL_LE_LMUL_EQ; REAL_OF_NUM_LT; ARITH], hyp, case_hyp2, sufficient23;
        &2 * abs x pow n <= &2 / &2 pow (n * k) [sufficient21] by REWRITE_TAC [real_div], sufficient22;
        &2 * abs x pow n <= inv (&2 pow (n * k) / &2 pow 1) [sufficient20] by REWRITE_TAC [REAL_INV_DIV; REAL_POW_1], sufficient21;
      qed by ASM_SIMP_TAC
        [REAL_POW_SUB;
        REAL_OF_NUM_EQ;
        ARITH_EQ;
        ARITH_RULE `1 <= x <=> ~(x = 0)`;
        MULT_EQ_0], hyp, case_hyp2, sufficient20;
    end;
  qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient19;
end;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Rules to return approximations to atn(x) good to 2^-p given |x| <= 2^-k.  *)
(* ------------------------------------------------------------------------- *)

let mclaurin_atn_rule,MCLAURIN_ATN_RULE =
  let x_tm = `x:real`
  and n_tm = `n:num`
  and k_tm = `k:num`
  and inv_tm = `inv`
  and le_tm = `(<=):real->real->bool`
  and pow2_tm = `(pow) (&2)` in
  let pth = SPECL [x_tm; n_tm; k_tm] MCLAURIN_ATN_APPROX
  and CLEAN_RULE = REWRITE_RULE[real_pow]
  and MATCH_REAL_LE_TRANS = MATCH_MP REAL_LE_TRANS
  and num_0 = num 0
  and num_1 = num 1 in
  let mclaurin_atn_rule k0 p0 =
    if k0 = 0 then failwith "mclaurin_atn_rule: must have |x| <= 1/2" else
    let k = num k0
    and p = num p0 in
    let n = Num.int_of_num(ceiling_num ((p +/ k) // k)) in
    let ns = if n mod 2 = 0 then 0--(n - 1) else 0--(n - 2) in
    map (fun m -> if m mod 2 = 0 then num_0 else
                  (if (m - 1) mod 4 = 0 then I else minus_num)
                  (num_1 // num m)) ns
  and MCLAURIN_ATN_RULE k0 p0 =
    if k0 = 0 then failwith "MCLAURIN_ATN_RULE: must have |x| <= 1/2" else
    let k = num k0
    and p = num p0 in
    let n = ceiling_num ((p +/ k) // k) in
    let th1 = INST [mk_numeral k,k_tm; mk_numeral n,n_tm] pth in
    let th2 = ASSUME (lhand(lhand(concl th1)))
    and th3 = EQF_ELIM(NUM_REDUCE_CONV(rand(rand(lhand(concl th1))))) in
    let th4 = MP th1 (CONJ th2 th3) in
    let th5 = CONV_RULE(ONCE_DEPTH_CONV REAL_HORNER_SUM_CONV) th4 in
    let th6 = CLEAN_RULE th5 in
    let th7 = CONV_RULE (NUM_REDUCE_CONV THENC LAND_CONV REAL_RAT_REDUCE_CONV)
                        (BETA_RULE th6) in
    let tm1 = mk_comb(inv_tm,mk_comb(pow2_tm,mk_numeral p)) in
    let tm2 = mk_comb(mk_comb(le_tm,rand(concl th7)),tm1) in
    let th8 = EQT_ELIM((NUM_REDUCE_CONV THENC REAL_RAT_REDUCE_CONV) tm2) in
    let th9 = MATCH_REAL_LE_TRANS (CONJ th7 th8) in
    GEN x_tm (DISCH_ALL th9) in
  mclaurin_atn_rule,MCLAURIN_ATN_RULE;;

(* ------------------------------------------------------------------------- *)
(* Lemmas for Machin-type formulas.                                          *)
(* ------------------------------------------------------------------------- *)

let TAN_ADD_ATN_SIDECOND = Miz3_inline.prove
 (`!x y. ~(x * y = &1) ==> ~(cos(atn x + atn y) = &0)`,
  ("@binding:Examples/machin.ml:516:4:TAN_ADD_ATN_SIDECOND:0", {miz|forall x y. ~(x * y = &1) ==> ~(cos (atn x + atn y) = &0)
proof
  let x y be real;
  assume ~(x * y = &1) [hyp];
  ~(&1 =
    (sin (atn x) * inv (cos (atn x))) * sin (atn y) * inv (cos (atn y))) [sufficient6] by ASM_REWRITE_TAC [GSYM tan; GSYM real_div; ATN_TAN], hyp;
  ~(&1 =
    inv (cos (atn y)) * inv (cos (atn x)) * sin (atn x) * sin (atn y)) [sufficient5] by ONCE_REWRITE_TAC
    [AC REAL_MUL_AC `a * b * c * d = (c * b) * (d * a)`], sufficient6;
  inv (cos (atn y)) * cos (atn y) =
  inv (cos (atn y)) * (inv (cos (atn x)) * sin (atn x)) * sin (atn y)
  ==> false [sufficient4] by SIMP_TAC [REAL_MUL_LINV; COS_ATN_NZ; REAL_MUL_LID; GSYM REAL_MUL_ASSOC], hyp, sufficient5;
  ~(cos (atn y) = (inv (cos (atn x)) * sin (atn x)) * sin (atn y)) [sufficient3] by DISCH_THEN ((o) MP_TAC (AP_TERM `(*) (inv(cos(atn y)))`)), hyp, sufficient4;
  inv (cos (atn x)) * cos (atn x) * cos (atn y) =
  inv (cos (atn x)) * sin (atn x) * sin (atn y)
  ==> false [sufficient2] by SIMP_TAC [REAL_MUL_ASSOC; REAL_MUL_LINV; COS_ATN_NZ; REAL_MUL_LID], hyp, sufficient3;
  ~(cos (atn x) * cos (atn y) = sin (atn x) * sin (atn y)) [sufficient] by DISCH_THEN ((o) MP_TAC (AP_TERM `(*) (inv(cos(atn x)))`)), hyp, sufficient2;
qed by REWRITE_TAC [COS_ADD; REAL_ARITH `(a - b = &0) <=> (a = b)`], sufficient;
|miz}));;

let ATN_ADD = Miz3_inline.prove
 (`!x y. ~(x * y = &1) /\
         abs(atn x + atn y) < pi / &2
         ==> (atn(x) + atn(y) = atn((x + y) / (&1 - x * y)))`,
  ("@binding:Examples/machin.ml:527:4:ATN_ADD:0", {miz|forall x y.
    ~(x * y = &1) /\ abs (atn x + atn y) < pi / &2
    ==> atn x + atn y = atn ((x + y) / (&1 - x * y))
proof
  let x y be real;
  assume ~(x * y = &1) /\ abs (atn x + atn y) < pi / &2 [hyp];
  tan (atn x + atn y) = (x + y) / (&1 - x * y) [first] by ASM_SIMP_TAC [ATN_TAN; TAN_ADD; COS_ATN_NZ; TAN_ADD_ATN_SIDECOND], hyp;
  tan (atn x + atn y) = (x + y) / (&1 - x * y)
  ==> atn x + atn y = atn ((x + y) / (&1 - x * y)) [second]
  proof
    atn x + atn y = atn (tan (atn x + atn y)) [sufficient] by (CONV_TAC SYM_CONV THEN ASM_SIMP_TAC
      [TAN_ATN; REAL_ARITH `abs(x) < e ==> --e < x /\ x < e`]), hyp;
  qed by DISCH_THEN ((o) SUBST1_TAC SYM), hyp, sufficient;
qed by SUBGOAL_THEN `tan(atn(x) + atn(y)) = (x + y) / (&1 - x * y)`
  MP_TAC, hyp, first, second;
|miz}));;

let ATN_ADD_SMALL_LEMMA_POS = Miz3_inline.prove
 (`!x y. &0 < y /\ x * y < &1
         ==> atn(x) + atn(y) < pi / &2`,
  ("@binding:Examples/machin.ml:537:4:ATN_ADD_SMALL_LEMMA_POS:0", {miz|forall x y. &0 < y /\ x * y < &1 ==> atn x + atn y < pi / &2
proof
  let x y be real;
  assume &0 < y /\ x * y < &1 [hyp];
  pi / &2 - atn y = atn (tan (pi / &2 - atn y)) [first]
  proof
    &0 < atn y [sufficient5] by (GEN_REWRITE_TAC LAND_CONV [GSYM ATN_0] THEN ASM_SIMP_TAC [ATN_MONO_LT]), hyp;
    &0 < atn y /\ atn y < pi / &2 [sufficient4] by REWRITE_TAC [ATN_BOUNDS], sufficient5;
    --(pi / &2) < pi / &2 - atn y /\ pi / &2 - atn y < pi / &2 [sufficient3] by MATCH_MP_TAC
      (REAL_ARITH `&0 < x /\ x < a ==> --a < a - x /\ a - x < a`), sufficient4;
    atn (tan (pi / &2 - atn y)) = pi / &2 - atn y [sufficient2] by MATCH_MP_TAC TAN_ATN, sufficient3;
  qed by CONV_TAC SYM_CONV, hyp, sufficient2;
  atn x < atn (tan (pi / &2 - atn y)) [second]
  proof
    x < inv y [sufficient7] by (GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN ASM_SIMP_TAC [GSYM real_div; REAL_LT_RDIV_EQ; REAL_LT_IMP_NZ]), hyp;
    x < tan (pi / &2 - atn y) [sufficient6] by REWRITE_TAC [TAN_COT; ATN_TAN], sufficient7;
  qed by MATCH_MP_TAC ATN_MONO_LT, sufficient6;
  atn x < pi / &2 - atn y [sufficient] by SUBGOAL_THEN `pi / &2 - atn y = atn(tan(pi / &2 - atn y))`
    SUBST1_TAC, hyp, first, second;
qed by REWRITE_TAC [GSYM REAL_LT_SUB_LADD], sufficient;
|miz}));;

let ATN_ADD_SMALL_LEMMA = Miz3_inline.prove
 (`!x y. abs(x * y) < &1 ==> abs(atn(x) + atn(y)) < pi / &2`,
  ("@binding:Examples/machin.ml:552:4:ATN_ADD_SMALL_LEMMA:0", {miz|forall x y. abs (x * y) < &1 ==> abs (atn x + atn y) < pi / &2
proof
  let x y be real;
  assume abs (x * y) < &1 [hyp];
  (&0 < atn y ==> atn x + atn y < pi / &2) /\
  (&0 < --atn y ==> --atn x + --atn y < pi / &2) [sufficient2]
  proof
    thus &0 < atn y ==> atn x + atn y < pi / &2
    proof
      assume &0 < atn y [hyp3];
      y < &0 ==> atn y < &0 [sufficient13] by (GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM ATN_0] THEN SIMP_TAC [ATN_MONO_LT]), hyp, hyp3;
      (y < &0 ==> atn y < &0) /\ (y = &0 ==> atn y = &0) [sufficient12] by SIMP_TAC [ATN_0; GSYM ATN_NEG], hyp, hyp3, sufficient13;
      y <= &0 ==> atn y <= &0 [sufficient11] by MATCH_MP_TAC
        (REAL_ARITH
           `(y < &0 ==> z < &0) /\ ((y = &0) ==> (z = &0))
          ==> y <= &0 ==> z <= &0`), sufficient12;
      &0 < y [sufficient10] by FIRST_ASSUM
        ((o) MATCH_MP_TAC
           (MATCH_MP
              (REAL_ARITH
                 `&0 < y ==> (z <= &0 ==> y <= &0) ==> &0 < z`))), hyp, hyp3, sufficient11;
      &0 < y /\ x * y < &1 [sufficient9] by ASM_SIMP_TAC
        [REAL_ARITH `abs(x) < &1 ==> x < &1`;
        REAL_ARITH `--x * -- y = x * y`], hyp, hyp3, sufficient10;
    qed by MATCH_MP_TAC ATN_ADD_SMALL_LEMMA_POS, sufficient9;
    thus &0 < --atn y ==> --atn x + --atn y < pi / &2
    proof
      assume &0 < --atn y [hyp2];
      --y < &0 ==> atn (--y) < &0 [sufficient8] by (GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM ATN_0] THEN SIMP_TAC [ATN_MONO_LT]), hyp, hyp2;
      (--y < &0 ==> --atn y < &0) /\ (--y = &0 ==> --atn y = &0) [sufficient7] by SIMP_TAC [ATN_0; GSYM ATN_NEG], hyp, hyp2, sufficient8;
      --y <= &0 ==> --atn y <= &0 [sufficient6] by MATCH_MP_TAC
        (REAL_ARITH
           `(y < &0 ==> z < &0) /\ ((y = &0) ==> (z = &0))
          ==> y <= &0 ==> z <= &0`), sufficient7;
      &0 < --y [sufficient5] by FIRST_ASSUM
        ((o) MATCH_MP_TAC
           (MATCH_MP
              (REAL_ARITH
                 `&0 < y ==> (z <= &0 ==> y <= &0) ==> &0 < z`))), hyp, hyp2, sufficient6;
      &0 < --y /\ --x * --y < &1 [sufficient4] by ASM_SIMP_TAC
        [REAL_ARITH `abs(x) < &1 ==> x < &1`;
        REAL_ARITH `--x * -- y = x * y`], hyp, hyp2, sufficient5;
      atn (--x) + atn (--y) < pi / &2 [sufficient3] by MATCH_MP_TAC ATN_ADD_SMALL_LEMMA_POS, sufficient4;
    qed by REWRITE_TAC [GSYM ATN_NEG], sufficient3;
  end;
  --(pi / &2) < atn x /\
  atn x < pi / &2 /\
  --(pi / &2) < atn y /\
  atn y < pi / &2 /\
  (&0 < atn y ==> atn x + atn y < pi / &2) /\
  (&0 < --atn y ==> --atn x + --atn y < pi / &2) [sufficient] by REWRITE_TAC [ATN_BOUNDS], sufficient2;
qed by MATCH_MP_TAC
  (REAL_ARITH
     `--a < x /\ x < a /\ --a < y /\ y < a /\
    (&0 < y ==> x + y < a) /\
    (&0 < --y ==> --x + --y < a)
    ==> abs(x + y) < a`), sufficient;
|miz}));;

let ATN_ADD_SMALL = Miz3_inline.prove
 (`!x y. abs(x * y) < &1
         ==> (atn(x) + atn(y) = atn((x + y) / (&1 - x * y)))`,
  ("@binding:Examples/machin.ml:574:4:ATN_ADD_SMALL:0", {miz|forall x y.
    abs (x * y) < &1 ==> atn x + atn y = atn ((x + y) / (&1 - x * y))
proof
  let x y be real;
  assume abs (x * y) < &1 [hyp];
  abs (x * y) < &1 ==> ~(x * y = &1) [sufficient3] by REAL_ARITH_TAC;
  ~(x * y = &1) [sufficient2] by MATCH_MP_TAC, sufficient3, hyp;
  ~(x * y = &1) /\ abs (atn x + atn y) < pi / &2 [sufficient] by ASM_SIMP_TAC [ATN_ADD_SMALL_LEMMA], hyp, sufficient2;
qed by MATCH_MP_TAC ATN_ADD, sufficient;
|miz}));;

let ATN_ADD_CONV =
  let match_fn = PART_MATCH (lhand o rand) ATN_ADD_SMALL in
  let overall_fn =
    C MP TRUTH o
    CONV_RULE
       (COMB2_CONV REAL_RAT_REDUCE_CONV
         (RAND_CONV REAL_RAT_REDUCE_CONV)) o
    match_fn in
  fun tm -> if is_ratconst(rand(rand tm)) &&
               is_ratconst(rand(lhand tm))
            then overall_fn tm
            else failwith "ATN_ADD_CONV: Atn of nonconstant";;

let ATN_CMUL_CONV =
  let pth_base = Miz3_inline.prove
   (`(&0 * atn(x) = &0) /\
     (&1 * atn(x) = atn(x))`,
    ("@binding:Examples/machin.ml:595:17:__miz3_local_27272:0", {miz|parameter x be real;
&0 * atn x = &0 /\ &1 * atn x = atn x by REWRITE_TAC [REAL_MUL_LZERO; REAL_MUL_LID];
|miz}))
  and pth_0,pth_1 = (CONJ_PAIR o prove)
   (`(&(NUMERAL(BIT0 n)) * atn(x) =
      &(NUMERAL n) * atn(x) + &(NUMERAL n) * atn(x)) /\
     (&(NUMERAL(BIT1 n)) * atn(x) =
      atn(x) + &(NUMERAL n) * atn(x) + &(NUMERAL n) * atn(x))`,
    REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_LID] THEN
    REWRITE_TAC[NUMERAL; BIT0; BIT1] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_SUC] THEN
    REAL_ARITH_TAC) in
  let rewr_base = GEN_REWRITE_CONV I [pth_base]
  and rewr_0 = GEN_REWRITE_CONV I [pth_0]
  and rewr_1 = GEN_REWRITE_CONV I [pth_1] in
  let rec ATN_CMUL_CONV tm =
    if not (is_ratconst(rand(rand tm))) then failwith "ATN_CMUL_CONV" else
    try rewr_base tm with Failure _ ->
    try let th1 = rewr_0 tm in
        let tm1 = rand(concl th1) in
        let th2 = ATN_CMUL_CONV(rand tm1) in
        let th3 = MK_COMB(AP_TERM (rator(rator tm1)) th2,th2) in
        let th4 = TRANS th3 (ATN_ADD_CONV(rand(concl th3))) in
        TRANS th1 th4
    with Failure _ ->
        let th1 = rewr_1 tm in
        let tm1 = rand(rand(concl th1)) in
        let th2 = ATN_CMUL_CONV(rand tm1) in
        let th3 = MK_COMB(AP_TERM (rator(rator tm1)) th2,th2) in
        let th4 = TRANS th3 (ATN_ADD_CONV(rand(concl th3))) in
        let th5 = AP_TERM (rator(rand(concl th1))) th4 in
        let th6 = TRANS th5 (ATN_ADD_CONV(rand(concl th5))) in
        TRANS th1 th6 in
  ATN_CMUL_CONV;;

let ATN_SUB_CONV =
  let pth = Miz3_inline.prove
   (`(atn(x) - atn(y) = atn(x) + atn(--y))`,
    ("@binding:Examples/machin.ml:632:12:__miz3_local_28801:0", {miz|parameter x y be real;
atn x - atn y = atn x + atn (--y) by REWRITE_TAC [real_sub; ATN_NEG];
|miz})) in
  GEN_REWRITE_CONV I [pth] THENC
  RAND_CONV(RAND_CONV REAL_RAT_NEG_CONV) THENC
  ATN_ADD_CONV;;

let MACHIN_CONV =
  DEPTH_CONV(ATN_ADD_CONV ORELSEC ATN_SUB_CONV ORELSEC ATN_CMUL_CONV);;

let MACHIN_RULE tm = SYM(TRANS (MACHIN_CONV tm) ATN_1);;

let MACHIN_1 = (Miz3_inline.theorem "@binding:Examples/machin.ml:644:4:MACHIN_1:0" {miz|(real_div:real->real->real) (pi:real) ((real_of_num:num->real)4) =
(real_sub:real->real->real)
((real_mul:real->real->real) ((real_of_num:num->real)4)
((atn:real->real)
((real_div:real->real->real) ((real_of_num:num->real)1)
((real_of_num:num->real)5))))
((atn:real->real)
((real_div:real->real->real) ((real_of_num:num->real)1)
((real_of_num:num->real)239))) [1] by ACCEPT_TAC (time MACHIN_RULE (parse_term "&4 * atn(&1 / &5) - atn(&1 / &239)"));
|miz});;
let MACHIN_2 = (Miz3_inline.theorem "@binding:Examples/machin.ml:645:4:MACHIN_2:0" {miz|(real_div:real->real->real) (pi:real) ((real_of_num:num->real)4) =
(real_add:real->real->real)
((atn:real->real)
((real_div:real->real->real) ((real_of_num:num->real)1)
((real_of_num:num->real)2)))
((atn:real->real)
((real_div:real->real->real) ((real_of_num:num->real)1)
((real_of_num:num->real)3))) [1] by ACCEPT_TAC (time MACHIN_RULE (parse_term "atn(&1 / &2) + atn(&1 / &3)"));
|miz});;
let MACHIN_3 = (Miz3_inline.theorem "@binding:Examples/machin.ml:646:4:MACHIN_3:0" {miz|(real_div:real->real->real) (pi:real) ((real_of_num:num->real)4) =
(real_sub:real->real->real)
((real_mul:real->real->real) ((real_of_num:num->real)2)
((atn:real->real)
((real_div:real->real->real) ((real_of_num:num->real)1)
((real_of_num:num->real)2))))
((atn:real->real)
((real_div:real->real->real) ((real_of_num:num->real)1)
((real_of_num:num->real)7))) [1] by ACCEPT_TAC (time MACHIN_RULE (parse_term "&2 * atn(&1 / &2) - atn(&1 / &7)"));
|miz});;
let MACHIN_4 = (Miz3_inline.theorem "@binding:Examples/machin.ml:647:4:MACHIN_4:0" {miz|(real_div:real->real->real) (pi:real) ((real_of_num:num->real)4) =
(real_add:real->real->real)
((real_mul:real->real->real) ((real_of_num:num->real)2)
((atn:real->real)
((real_div:real->real->real) ((real_of_num:num->real)1)
((real_of_num:num->real)3))))
((atn:real->real)
((real_div:real->real->real) ((real_of_num:num->real)1)
((real_of_num:num->real)7))) [1] by ACCEPT_TAC (time MACHIN_RULE (parse_term "&2 * atn(&1 / &3) + atn(&1 / &7)"));
|miz});;

let EULER = (Miz3_inline.theorem "@binding:Examples/machin.ml:649:4:EULER:0" {miz|(real_div:real->real->real) (pi:real) ((real_of_num:num->real)4) =
(real_add:real->real->real)
((real_mul:real->real->real) ((real_of_num:num->real)5)
((atn:real->real)
((real_div:real->real->real) ((real_of_num:num->real)1)
((real_of_num:num->real)7))))
((real_mul:real->real->real) ((real_of_num:num->real)2)
((atn:real->real)
((real_div:real->real->real) ((real_of_num:num->real)3)
((real_of_num:num->real)79)))) [1] by ACCEPT_TAC (time MACHIN_RULE (parse_term "&5 * atn(&1 / &7) + &2 * atn (&3 / &79)"));
|miz});;

let GAUSS_MACHIN = (Miz3_inline.theorem "@binding:Examples/machin.ml:651:4:GAUSS_MACHIN:0" {miz|(real_div:real->real->real) (pi:real) ((real_of_num:num->real)4) =
(real_add:real->real->real)
((real_mul:real->real->real) ((real_of_num:num->real)12)
((atn:real->real)
((real_div:real->real->real) ((real_of_num:num->real)1)
((real_of_num:num->real)18))))
((real_sub:real->real->real)
 ((real_mul:real->real->real) ((real_of_num:num->real)8)
 ((atn:real->real)
 ((real_div:real->real->real) ((real_of_num:num->real)1)
 ((real_of_num:num->real)57))))
((real_mul:real->real->real) ((real_of_num:num->real)5)
((atn:real->real)
((real_div:real->real->real) ((real_of_num:num->real)1)
((real_of_num:num->real)239))))) [1] by ACCEPT_TAC (time MACHIN_RULE
  (parse_term
     "&12 * atn(&1 / &18) + &8 * atn (&1 / &57) - &5 * atn(&1 / &239)"));
|miz});;

let STRASSNITZKY_MACHIN = (Miz3_inline.theorem "@binding:Examples/machin.ml:654:4:STRASSNITZKY_MACHIN:0" {miz|(real_div:real->real->real) (pi:real) ((real_of_num:num->real)4) =
(real_add:real->real->real)
((atn:real->real)
((real_div:real->real->real) ((real_of_num:num->real)1)
((real_of_num:num->real)2)))
((real_add:real->real->real)
 ((atn:real->real)
 ((real_div:real->real->real) ((real_of_num:num->real)1)
 ((real_of_num:num->real)5)))
((atn:real->real)
((real_div:real->real->real) ((real_of_num:num->real)1)
((real_of_num:num->real)8)))) [1] by ACCEPT_TAC (time MACHIN_RULE (parse_term "atn(&1 / &2) + atn (&1 / &5) + atn(&1 / &8)"));
|miz});;

let MACHINLIKE_1 = (Miz3_inline.theorem "@binding:Examples/machin.ml:657:4:MACHINLIKE_1:0" {miz|(real_div:real->real->real) (pi:real) ((real_of_num:num->real)4) =
(real_add:real->real->real)
((real_mul:real->real->real) ((real_of_num:num->real)6)
((atn:real->real)
((real_div:real->real->real) ((real_of_num:num->real)1)
((real_of_num:num->real)8))))
((real_add:real->real->real)
 ((real_mul:real->real->real) ((real_of_num:num->real)2)
 ((atn:real->real)
 ((real_div:real->real->real) ((real_of_num:num->real)1)
 ((real_of_num:num->real)57))))
((atn:real->real)
((real_div:real->real->real) ((real_of_num:num->real)1)
((real_of_num:num->real)239)))) [1] by ACCEPT_TAC (time MACHIN_RULE
  (parse_term "&6 * atn(&1 / &8) + &2 * atn(&1 / &57) + atn(&1 / &239)"));
|miz});;
let MACHINLIKE_2 = (Miz3_inline.theorem "@binding:Examples/machin.ml:659:4:MACHINLIKE_2:0" {miz|(real_div:real->real->real) (pi:real) ((real_of_num:num->real)4) =
(real_add:real->real->real)
((real_sub:real->real->real)
 ((real_mul:real->real->real) ((real_of_num:num->real)4)
 ((atn:real->real)
 ((real_div:real->real->real) ((real_of_num:num->real)1)
 ((real_of_num:num->real)5))))
((real_mul:real->real->real) ((real_of_num:num->real)1)
((atn:real->real)
((real_div:real->real->real) ((real_of_num:num->real)1)
((real_of_num:num->real)70)))))
((atn:real->real)
((real_div:real->real->real) ((real_of_num:num->real)1)
((real_of_num:num->real)99))) [1] by ACCEPT_TAC (time MACHIN_RULE
  (parse_term "&4 * atn(&1 / &5) - &1 * atn(&1 / &70) + atn(&1 / &99)"));
|miz});;
let MACHINLIKE_3 = (Miz3_inline.theorem "@binding:Examples/machin.ml:661:4:MACHINLIKE_3:0" {miz|(real_div:real->real->real) (pi:real) ((real_of_num:num->real)4) =
(real_add:real->real->real)
((real_mul:real->real->real) ((real_of_num:num->real)1)
((atn:real->real)
((real_div:real->real->real) ((real_of_num:num->real)1)
((real_of_num:num->real)2))))
((real_add:real->real->real)
 ((real_mul:real->real->real) ((real_of_num:num->real)1)
 ((atn:real->real)
 ((real_div:real->real->real) ((real_of_num:num->real)1)
 ((real_of_num:num->real)5))))
((atn:real->real)
((real_div:real->real->real) ((real_of_num:num->real)1)
((real_of_num:num->real)8)))) [1] by ACCEPT_TAC (time MACHIN_RULE
  (parse_term "&1 * atn(&1 / &2) + &1 * atn(&1 / &5) + atn(&1 / &8)"));
|miz});;
let MACHINLIKE_4 = (Miz3_inline.theorem "@binding:Examples/machin.ml:663:4:MACHINLIKE_4:0" {miz|(real_div:real->real->real) (pi:real) ((real_of_num:num->real)4) =
(real_sub:real->real->real)
((real_sub:real->real->real)
 ((real_mul:real->real->real) ((real_of_num:num->real)8)
 ((atn:real->real)
 ((real_div:real->real->real) ((real_of_num:num->real)1)
 ((real_of_num:num->real)10))))
((real_mul:real->real->real) ((real_of_num:num->real)1)
((atn:real->real)
((real_div:real->real->real) ((real_of_num:num->real)1)
((real_of_num:num->real)239)))))
((real_mul:real->real->real) ((real_of_num:num->real)4)
((atn:real->real)
((real_div:real->real->real) ((real_of_num:num->real)1)
((real_of_num:num->real)515)))) [1] by ACCEPT_TAC (time MACHIN_RULE
  (parse_term
     "&8 * atn(&1 / &10) - &1 * atn(&1 / &239) - &4 * atn(&1 / &515)"));
|miz});;
let MACHINLIKE_5 = (Miz3_inline.theorem "@binding:Examples/machin.ml:665:4:MACHINLIKE_5:0" {miz|(real_div:real->real->real) (pi:real) ((real_of_num:num->real)4) =
(real_add:real->real->real)
((real_mul:real->real->real) ((real_of_num:num->real)5)
((atn:real->real)
((real_div:real->real->real) ((real_of_num:num->real)1)
((real_of_num:num->real)7))))
((real_add:real->real->real)
 ((real_mul:real->real->real) ((real_of_num:num->real)4)
 ((atn:real->real)
 ((real_div:real->real->real) ((real_of_num:num->real)1)
 ((real_of_num:num->real)53))))
((real_mul:real->real->real) ((real_of_num:num->real)2)
((atn:real->real)
((real_div:real->real->real) ((real_of_num:num->real)1)
((real_of_num:num->real)4443))))) [1] by ACCEPT_TAC (time MACHIN_RULE
  (parse_term "&5 * atn(&1 / &7) + &4 * atn(&1 / &53) + &2 * atn(&1 / &4443)"));
|miz});;

(***** Hopefully this one would work, but it takes a long time

let HWANG_MACHIN = time MACHIN_RULE
  `&183 * atn(&1 / &239) + &32 * atn(&1 / &1023) -
   &68 * atn(&1 / &5832) + &12 * atn(&1 / &110443) -
   &12 * atn(&1 / &4841182) - &100 * atn(&1 / &6826318)`;;

 *****)

(* ------------------------------------------------------------------------- *)
(* Approximate the arctan of a rational number.                              *)
(* ------------------------------------------------------------------------- *)

let rec POLY l x =
  if l = [] then num_0
  else hd l +/ (x */ POLY (tl l) x);;

let atn_approx_conv,ATN_APPROX_CONV =
  let atn_tm = `atn`
  and num_0 = num 0
  and num_1 = num 1
  and num_2 = num 2 in
  let rec log_2 x = if x <=/ num_1 then log_2 (num_2 */ x) -/ num_1
       else if x >/ num_2 then log_2 (x // num_2) +/ num_1
                      else num_1 in
  let pth = Miz3_inline.prove
   (`!p. abs(atn(&0) - &0) <= inv(&2 pow p)`,
    ("@binding:Examples/machin.ml:693:12:__miz3_local_31079:0", {miz|forall p. abs (atn (&0) - &0) <= inv (&2 pow p) by SIMP_TAC
  [ATN_0; REAL_SUB_REFL; REAL_ABS_NUM; REAL_LE_INV_EQ; REAL_POW_LE; REAL_POS];
|miz})) in
  let atn_approx_conv p r =
    if r =/ num_0 then num_0 else
    let k = Num.int_of_num(minus_num(log_2(abs_num r))) in
    if k < 1 then failwith "atn_approx_conv: argument too big" else
    let rats = mclaurin_atn_rule k p in
    POLY rats r
  and ATN_APPROX_CONV p tm =
    let atm,rtm = dest_comb tm in
    if atm <> atn_tm then failwith "ATN_APPROX_CONV" else
    let r = rat_of_term rtm in
    if r =/ num_0 then SPEC (mk_small_numeral p) pth else
    let k = Num.int_of_num(minus_num(log_2(abs_num r))) in
    if k < 1 then failwith "ATN_APPROX_CONV: argument too big" else
    let th1 = MCLAURIN_ATN_RULE k p in
    let th2 = SPEC rtm th1 in
    let th3 = MP th2 (EQT_ELIM(REAL_RAT_REDUCE_CONV(lhand(concl th2)))) in
    CONV_RULE(LAND_CONV(RAND_CONV(RAND_CONV REAL_RAT_REDUCE_CONV))) th3 in
  atn_approx_conv,ATN_APPROX_CONV;;

(* ------------------------------------------------------------------------- *)
(* Approximate pi using this and a Machin-type formula.                      *)
(* ------------------------------------------------------------------------- *)

let pi_approx_rule,PI_APPROX_RULE =
  let const_1_8 = num 1 // num 8
  and const_1_57 = num 1 // num 57
  and const_1_239 = num 1 // num 239
  and const_24 = num 24
  and const_8 = num 8
  and const_4 = num 4
  and tm_1_8 = `atn(&1 / &8)`
  and tm_1_57 = `atn(&1 / &57)`
  and tm_1_239 = `atn(&1 / &239)`
  and q1_tm = `q1:num`
  and q2_tm = `q2:num`
  and p_tm = `p:num` in
  let pth = Miz3_inline.prove
   (`(q1 = p + 5) /\
     (q2 = p + 6) /\
     abs(atn(&1 / &8) - a1) <= inv(&2 pow q1) /\
     abs(atn(&1 / &57) - a2) <= inv(&2 pow q2) /\
     abs(atn(&1 / &239) - a3) <= inv(&2 pow q2)
     ==> abs(pi - (&24 * a1 + &8 * a2 + &4 * a3)) <= inv(&2 pow p)`,
    ("@binding:Examples/machin.ml:733:12:__miz3_local_32702:0", {miz|parameter q1 q2 p be num;
parameter a1 a2 a3 be real;
q1 = p + 5 /\
q2 = p + 6 /\
abs (atn (&1 / &8) - a1) <= inv (&2 pow q1) /\
abs (atn (&1 / &57) - a2) <= inv (&2 pow q2) /\
abs (atn (&1 / &239) - a3) <= inv (&2 pow q2)
==> abs (pi - (&24 * a1 + &8 * a2 + &4 * a3)) <= inv (&2 pow p)
proof
  now [sufficient]
    assume q1 = p + 5 [hyp];
    thus q2 = p + 6 /\
    abs (atn (&1 / &8) - a1) <= inv (&2 pow q1) /\
    abs (atn (&1 / &57) - a2) <= inv (&2 pow q2) /\
    abs (atn (&1 / &239) - a3) <= inv (&2 pow q2)
    ==> abs (pi - (&24 * a1 + &8 * a2 + &4 * a3)) <= inv (&2 pow p)
    proof
      now [sufficient2]
        assume q2 = p + 6 [hyp2];
        thus abs (atn (&1 / &8) - a1) <= inv (&2 pow q1) /\
        abs (atn (&1 / &57) - a2) <= inv (&2 pow q2) /\
        abs (atn (&1 / &239) - a3) <= inv (&2 pow q2)
        ==> abs (pi - (&24 * a1 + &8 * a2 + &4 * a3)) <= inv (&2 pow p)
        proof
          abs (atn (&1 / &8) - a1) <= inv (&2 pow (p + 5)) /\
          abs (atn (&1 / &57) - a2) <= inv (&2 pow (p + 6)) /\
          abs (atn (&1 / &239) - a3) <= inv (&2 pow (p + 6))
          ==> abs (pi - (&24 * a1 + &8 * a2 + &4 * a3)) <= inv (&2 pow p) [sufficient4]
          proof
            assume abs (atn (&1 / &8) - a1) <= inv (&2 pow (p + 5)) /\
            abs (atn (&1 / &57) - a2) <= inv (&2 pow (p + 6)) /\
            abs (atn (&1 / &239) - a3) <= inv (&2 pow (p + 6)) [hyp3];
            abs (atn (&1 / &8) - a1) <= inv (&2 pow (p + 5)) [part] by MESON_TAC, hyp3;
            abs (atn (&1 / &57) - a2) <= inv (&2 pow (p + 6)) [part2] by MESON_TAC, hyp3;
            abs (atn (&1 / &239) - a3) <= inv (&2 pow (p + 6)) [part3] by MESON_TAC, hyp3;
            exists x.
                &0 < x /\
                x * abs (pi - (&24 * a1 + &8 * a2 + &4 * a3)) <= x * inv (&2 pow p) [sufficient5]
            proof
              take abs (inv (&2 pow 2));
              (abs (&6) * inv (&2 pow 5)) * inv (&2 pow p) +
              (abs (&2) * inv (&2 pow 6)) * inv (&2 pow p) +
              inv (&2 pow 6) * inv (&2 pow p) <=
              inv (&2 pow 2) * inv (&2 pow p) [sufficient20] by (SIMP_TAC [GSYM REAL_ADD_RDISTRIB; REAL_LE_RMUL_EQ; REAL_POW2_CLAUSES] THEN CONV_TAC REAL_RAT_REDUCE_CONV), part, part2, part3;
              abs (&6) * inv (&2 pow (5 + p)) +
              abs (&2) * inv (&2 pow (6 + p)) +
              inv (&2 pow (6 + p)) <=
              inv (&2 pow (2 + p)) [sufficient19] by REWRITE_TAC [REAL_POW_ADD; REAL_INV_MUL; REAL_MUL_ASSOC], sufficient20;
              abs (&6) * inv (&2 pow (p + 5)) +
              abs (&2) * inv (&2 pow (p + 6)) +
              inv (&2 pow (p + 6)) <=
              inv (&2 pow (2 + p)) [sufficient18] by GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [ADD_SYM], part, part2, part3, sufficient19;
              abs
              (&6 * (atn (&1 / &8) - a1) +
               &2 * (atn (&1 / &57) - a2) +
               atn (&1 / &239) - a3) <=
              inv (&2 pow (2 + p)) [sufficient17] by BOUND_SUMPROD_TAC, part, part2, part3, sufficient18;
              abs
              (&6 * atn (&1 / &8) - &6 * a1 +
               &2 * atn (&1 / &57) - &2 * a2 +
               atn (&1 / &239) - a3) <=
              inv (&2 pow (2 + p)) [sufficient16] by REWRITE_TAC [GSYM REAL_SUB_LDISTRIB], sufficient17;
              abs
              ((&6 * atn (&1 / &8) + &2 * atn (&1 / &57) + atn (&1 / &239)) -
               (&6 * a1 + &2 * a2 + a3)) <=
              inv (&2 pow (2 + p)) [sufficient15] by REWRITE_TAC
                [REAL_ARITH
                   `(x1 + x2 + x3) - (y1 + y2 + y3) =
                                          (x1 - y1) + (x2 - y2) + (x3 - y3)`], sufficient16;
              abs (pi * inv (&4) - (&6 * a1 + &2 * a2 + a3)) <= inv (&2 pow (2 + p)) [sufficient14] by REWRITE_TAC [GSYM real_div; MACHINLIKE_1], sufficient15;
              abs (inv (&4) * pi - (&6 * a1 + &2 * a2 + a3)) <= inv (&2 pow (2 + p)) [sufficient13] by GEN_REWRITE_TAC ((o) ((o) LAND_CONV RAND_CONV) LAND_CONV) [REAL_MUL_SYM], part, part2, part3, sufficient14;
              abs (&1 / &4 * pi - (&6 * a1 + &2 * a2 + &1 * a3)) <=
              inv (&2 pow (2 + p)) [sufficient12] by REWRITE_TAC [real_div; REAL_MUL_LID], sufficient13;
              abs
              (&1 / &4 * pi -
               ((&1 / &4 * &24) * a1 + (&1 / &4 * &8) * a2 + (&1 / &4 * &4) * a3)) <=
              inv (&2 pow (2 + p)) [sufficient11] by CONV_TAC REAL_RAT_REDUCE_CONV, part, part2, part3, sufficient12;
              abs (&1 / &4 * (pi - (&24 * a1 + &8 * a2 + &4 * a3))) <=
              inv (&2 pow (2 + p)) [sufficient10] by REWRITE_TAC [REAL_SUB_LDISTRIB; REAL_ADD_LDISTRIB; REAL_MUL_ASSOC], sufficient11;
              abs (inv (&2 pow 2) * (pi - (&24 * a1 + &8 * a2 + &4 * a3))) <=
              inv (&2 pow (2 + p)) [sufficient9] by CONV_TAC REAL_RAT_REDUCE_CONV, part, part2, part3, sufficient10;
              abs (inv (&2 pow 2) * (pi - (&24 * a1 + &8 * a2 + &4 * a3))) <=
              inv (&2 pow 2) * inv (&2 pow p) [sufficient8] by REWRITE_TAC [GSYM REAL_INV_MUL; GSYM REAL_POW_ADD], sufficient9;
              abs (inv (&2 pow 2) * (pi - (&24 * a1 + &8 * a2 + &4 * a3))) <=
              abs (inv (&2 pow 2)) * inv (&2 pow p) [sufficient7] by REWRITE_TAC [REAL_ABS_INV; REAL_ABS_POW; REAL_ABS_NUM], sufficient8;
              abs (inv (&2 pow 2)) * abs (pi - (&24 * a1 + &8 * a2 + &4 * a3)) <=
              abs (inv (&2 pow 2)) * inv (&2 pow p) [sufficient6] by REWRITE_TAC [GSYM REAL_ABS_MUL], sufficient7;
            qed by SIMP_TAC
              [REAL_POW2_CLAUSES; REAL_ARITH `&0 < x ==> &0 < abs(x)`], part, part2, part3, sufficient6;
          qed by MATCH_MP_TAC REAL_LE_LCANCEL_IMP, sufficient5;
          abs (atn (&1 / &8) - a1) <= inv (&2 pow (p + 5)) /\
          abs (atn (&1 / &57) - a2) <= inv (&2 pow (p + 6)) /\
          abs (atn (&1 / &239) - a3) <= inv (&2 pow (p + 6))
          ==> abs (pi - (&24 * a1 + &8 * a2 + &4 * a3)) <= inv (&2 pow p) [sufficient3] by POP_ASSUM_LIST (K ALL_TAC), hyp, hyp2, sufficient4;
        qed by ASM_REWRITE_TAC [], hyp, hyp2, sufficient3;
      end;
    qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), hyp, sufficient2;
  end;
qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), sufficient;
|miz})) in
  let pi_approx_rule p =
    let q1 = p + 5
    and q2 = p + 6 in
    let a1 = atn_approx_conv q1 const_1_8
    and a2 = atn_approx_conv q2 const_1_57
    and a3 = atn_approx_conv q2 const_1_239 in
    const_24 */ a1 +/ const_8 */ a2 +/ const_4 */ a3
  and PI_APPROX_RULE p =
    let q1 = p + 5
    and q2 = p + 6 in
    let th1 = ATN_APPROX_CONV q1 tm_1_8
    and th2 = ATN_APPROX_CONV q2 tm_1_57
    and th3 = ATN_APPROX_CONV q2 tm_1_239 in
    let th4 = INST [mk_small_numeral p,p_tm;
                    mk_small_numeral q1,q1_tm;
                    mk_small_numeral q2,q2_tm] pth in
    let th5 = EQT_ELIM(NUM_REDUCE_CONV(lhand(lhand(concl th4))))
    and th6 = EQT_ELIM(NUM_REDUCE_CONV(lhand(rand(lhand(concl th4))))) in
    let th7 = MATCH_MP th4 (end_itlist CONJ [th5; th6; th1; th2; th3]) in
    CONV_RULE(LAND_CONV(RAND_CONV(RAND_CONV REAL_RAT_REDUCE_CONV))) th7 in
  pi_approx_rule,PI_APPROX_RULE;;

(* ------------------------------------------------------------------------- *)
(* A version that yields a fraction with power of two denominator.           *)
(* ------------------------------------------------------------------------- *)

let pi_approx_binary_rule,PI_APPROX_BINARY_RULE =
  let pth = Miz3_inline.prove
   (`abs(x - r) <= inv(&2 pow (SUC p))
     ==> !a. abs(&2 pow p * r - a) <= inv(&2)
             ==> abs(x - a / &2 pow p) <= inv(&2 pow p)`,
    ("@binding:Examples/machin.ml:788:12:__miz3_local_35448:0", {miz|parameter r x be real;
parameter p be num;
abs (x - r) <= inv (&2 pow SUC p)
==> (forall a.
         abs (&2 pow p * r - a) <= inv (&2)
         ==> abs (x - a / &2 pow p) <= inv (&2 pow p))
proof
  assume abs (x - r) <= inv (&2 pow SUC p) [hyp];
  let a be real;
  assume abs (&2 pow p * r - a) <= inv (&2) [hyp2];
  exists x.
      &0 < x /\
      x * abs (r - a / &2 pow p) <=
      x * (inv (&2 pow p) - inv (&2 pow SUC p)) [sufficient2]
  proof
    take abs (&2 pow p);
    abs (&2 pow p * r - a) <= inv (&2)
    ==> abs (&2 pow p * r - a) <= &2 pow 0 - inv (&2 pow 1) [sufficient6] by CONV_TAC REAL_RAT_REDUCE_CONV, hyp;
    abs (&2 pow p * r - a) <= &2 pow 0 - inv (&2 pow 1) [sufficient5] by MATCH_MP_TAC, sufficient6, hyp2;
    abs (&2 pow p * r - &2 pow p * a / &2 pow p) <=
    abs (&2 pow p) * inv (&2 pow p) - abs (&2 pow p) * inv (&2 pow SUC p) [sufficient4] by SIMP_TAC
      [REAL_ABS_POW;
      REAL_ABS_NUM;
      GSYM real_div;
      REAL_DIV_LMUL;
      REAL_LT_IMP_NZ;
      REAL_POW2_CLAUSES;
      REAL_DIV_POW2;
      REAL_OF_NUM_EQ;
      ARITH_EQ;
      LE_REFL;
      ARITH_RULE `~(SUC p <= p)`;
      ARITH_RULE `SUC p - p = 1`;
      SUB_REFL], hyp, hyp2, sufficient5;
    abs (&2 pow p) * abs (r - a / &2 pow p) <=
    abs (&2 pow p) * (inv (&2 pow p) - inv (&2 pow SUC p)) [sufficient3] by REWRITE_TAC [GSYM REAL_ABS_MUL; REAL_SUB_LDISTRIB], sufficient4;
  qed by SIMP_TAC [REAL_ARITH `&0 < x ==> &0 < abs(x)`; REAL_POW2_THM], hyp, hyp2, sufficient3;
  abs (r - a / &2 pow p) <= inv (&2 pow p) - inv (&2 pow SUC p) [sufficient] by MATCH_MP_TAC REAL_LE_LCANCEL_IMP, sufficient2;
qed by FIRST_ASSUM
  ((o) MATCH_MP_TAC
     (MATCH_MP
        (REAL_ARITH
           `abs(x - r) <= q ==> abs(r - r') <= p - q ==> abs(x - r') <= p`))), hyp, hyp2, sufficient;
|miz}))
  and num_2 = num 2 in
  let pi_approx_binary_rule p =
    let ppow = power_num num_2 (num p) in
    let r = pi_approx_rule (p + 1) in
    let a = round_num (ppow */ r) in
    a // ppow
  and PI_APPROX_BINARY_RULE p =
    let ppow = power_num num_2 (num p) in
    let th1 = PI_APPROX_RULE (p + 1) in
    let th2 = CONV_RULE(funpow 3 RAND_CONV num_CONV) th1 in
    let r = rat_of_term(rand(rand(lhand(concl th2)))) in
    let th3 = SPEC (mk_realintconst(round_num(ppow */ r))) (MATCH_MP pth th2) in
    let th4 = MP th3 (EQT_ELIM(REAL_RAT_REDUCE_CONV(lhand(concl th3)))) in
    CONV_RULE(LAND_CONV(RAND_CONV(RAND_CONV REAL_RAT_REDUCE_CONV))) th4 in
  pi_approx_binary_rule,PI_APPROX_BINARY_RULE;;

(* ------------------------------------------------------------------------- *)
(* Rule to expand atn(r) for rational r into more easily calculable bits.    *)
(* ------------------------------------------------------------------------- *)

let ATN_EXPAND_CONV =
  let num_0 = num 0
  and num_1 = num 1
  and num_2 = num 2
  and eighth = num 1 // num 8
  and atn_tm = `atn`
  and eighth_tm = `&1 / &8`
  and mk_mul = mk_binop `(*)`
  and mk_add = mk_binop `(+)`
  and amp_tm = `&` in
  let home_in =
    let rec homein n x =
      let x' = (x -/ eighth) // (num_1 +/ x */ eighth) in
      if x' </ num_0 then
        if abs_num(x') </ abs_num(x) then (x',n+1) else (x,n)
      else homein (n + 1) x' in
    homein 0 in
  fun tm ->
    let ltm,rtm = dest_comb tm in
    if ltm <> atn_tm then failwith "ATN_EXPAND_CONV" else
    let r = rat_of_term rtm in
    let (x,n) = home_in r in
    let xtm = mk_add (mk_mul (mk_comb(amp_tm,mk_small_numeral n))
                             (mk_comb(atn_tm,eighth_tm)))
                     (mk_comb(atn_tm,term_of_rat x)) in
    SYM(MACHIN_CONV xtm);;

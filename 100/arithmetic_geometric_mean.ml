(* ========================================================================= *)
(* Arithmetic-geometric mean inequality.                                     *)
(* ========================================================================= *)

needs "Library/products.ml";;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* There's already one proof of this in "Library/agm.ml". This one is from  *)
(* an article by Michael Hirschhorn, Math. Intelligencer vol. 29, p7.        *)
(* ------------------------------------------------------------------------- *)

let LEMMA_1 = Miz3_inline.prove
 (`!x n. x pow (n + 1) - (&n + &1) * x + &n =
         (x - &1) pow 2 * sum(1..n) (\k. &k * x pow (n - k))`,
  ("@binding:100/arithmetic_geometric_mean.ml:13:4:LEMMA_1:0", {miz|forall x n.
    x pow (n + 1) - (&n + &1) * x + &n =
    (x - &1) pow 2 * sum (1..n) (\k. &k * x pow (n - k))
proof
  forall x n.
      (x - &1) pow 2 * sum (1..n) (\k. &k * x pow (n - k)) =
      x pow (n + 1) - (&n + &1) * x + &n [sufficient]
  proof
    let x be real;
    (x - &1) pow 2 * sum (1..0) (\k. &k * x pow (0 - k)) =
    x pow (0 + 1) - (&0 + &1) * x + &0 [base] by (REWRITE_TAC [SUM_CLAUSES_NUMSEG; ARITH_EQ; ADD_CLAUSES] THEN REAL_ARITH_TAC);
    now [step]
      let n be num;
      assume (x - &1) pow 2 * sum (1..n) (\k. &k * x pow (n - k)) =
      x pow (n + 1) - (&n + &1) * x + &n [hyp];
      thus (x - &1) pow 2 * sum (1..SUC n) (\k. &k * x pow (SUC n - k)) =
      x pow (SUC n + 1) - (&(SUC n) + &1) * x + &(SUC n)
      proof
        (x pow (n + 1) - (&n + &1) * x + &n) * x + (x - &1) pow 2 * &(SUC n) =
        x * x pow (n + 1) - (&(SUC n) + &1) * x + &(SUC n) [sufficient7] by (REWRITE_TAC [GSYM REAL_OF_NUM_SUC; REAL_POW_ADD] THEN REAL_ARITH_TAC), hyp;
        (x - &1) pow 2 * (sum (1..n) (\k. (&k * x pow (n - k)) * x) + &(SUC n)) =
        x * x pow (n + 1) - (&(SUC n) + &1) * x + &(SUC n) [sufficient6] by ASM_REWRITE_TAC [SUM_RMUL; REAL_MUL_ASSOC; REAL_ADD_LDISTRIB], hyp, sufficient7;
        (x - &1) pow 2 * (sum (1..n) (\k. &k * x * x pow (n - k)) + &(SUC n)) =
        x * x pow (n + 1) - (&(SUC n) + &1) * x + &(SUC n) [sufficient5] by REWRITE_TAC [REAL_ARITH `k * x * x pow n = (k * x pow n) * x`], sufficient6;
        (x - &1) pow 2 *
        (sum (1..n) (\k. &k * x pow SUC (n - k)) + &(SUC n) * x pow 0) =
        x pow SUC (n + 1) - (&(SUC n) + &1) * x + &(SUC n) [sufficient4] by REWRITE_TAC
          [real_pow;
          Miz3_import_facts.get "@binding:realarith.ml:116:4:REAL_MUL_RID:0"], sufficient5;
        (x - &1) pow 2 *
        (sum (1..n) (\k. &k * x pow (SUC n - k)) +
         &(SUC n) * x pow (SUC n - SUC n)) =
        x pow SUC (n + 1) - (&(SUC n) + &1) * x + &(SUC n) [sufficient3] by SIMP_TAC
          [ARITH_RULE `k <= n ==> SUC n - k = SUC(n - k)`; SUB_REFL], hyp, sufficient4;
        (x - &1) pow 2 *
        (if 1 <= SUC n
         then sum (1..n) (\k. &k * x pow (SUC n - k)) +
              &(SUC n) * x pow (SUC n - SUC n)
         else sum (1..n) (\k. &k * x pow (SUC n - k))) =
        x pow SUC (n + 1) - (&(SUC n) + &1) * x + &(SUC n) [sufficient2] by REWRITE_TAC [ARITH_RULE `1 <= SUC n`], sufficient3;
      qed by REWRITE_TAC [SUM_CLAUSES_NUMSEG; ARITH_EQ; ADD_CLAUSES], sufficient2;
    end;
  qed by INDUCT_TAC, base, step;
qed by CONV_TAC (ONCE_DEPTH_CONV SYM_CONV), sufficient;
|miz}));;

let LEMMA_2 = Miz3_inline.prove
 (`!n x. &0 <= x ==> &0 <= x pow (n + 1) - (&n + &1) * x + &n`,
  ("@binding:100/arithmetic_geometric_mean.ml:25:4:LEMMA_2:0", {miz|forall n x. &0 <= x ==> &0 <= x pow (n + 1) - (&n + &1) * x + &n
proof
  let n be num;
  let x be real;
  assume &0 <= x [hyp];
  forall p. 1 <= p /\ p <= n ==> &0 <= (\k. &k * x pow (n - k)) p [sufficient4] by ASM_SIMP_TAC
    [Miz3_import_facts.get "@binding:realax.ml:1743:23:REAL_LE_MUL:0";
    Miz3_import_facts.get "@binding:realarith.ml:145:4:REAL_POS:0";
    REAL_POW_LE], hyp;
  &0 <= sum (1..n) (\k. &k * x pow (n - k)) [sufficient3] by MATCH_MP_TAC SUM_POS_LE_NUMSEG, sufficient4;
  &0 <= (x - &1) pow 2 /\ &0 <= sum (1..n) (\k. &k * x pow (n - k)) [sufficient2] by REWRITE_TAC
    [REAL_POW_2;
    Miz3_import_facts.get "@binding:realarith.ml:110:4:REAL_LE_SQUARE:0"], sufficient3;
  &0 <= (x - &1) pow 2 * sum (1..n) (\k. &k * x pow (n - k)) [sufficient] by MATCH_MP_TAC
    (Miz3_import_facts.get "@binding:realax.ml:1743:23:REAL_LE_MUL:0"), sufficient2;
qed by REWRITE_TAC [LEMMA_1], sufficient;
|miz}));;

let LEMMA_3 = Miz3_inline.prove
 (`!n x. 1 <= n /\ (!i. 1 <= i /\ i <= n + 1 ==> &0 <= x i)
         ==> x(n + 1) * (sum(1..n) x / &n) pow n
                <= (sum(1..n+1) x / (&n + &1)) pow (n + 1)`,
  ("@binding:100/arithmetic_geometric_mean.ml:32:4:LEMMA_3:0", {miz|forall n x.
    1 <= n /\ (forall i. 1 <= i /\ i <= n + 1 ==> &0 <= x i)
    ==> x (n + 1) * (sum (1..n) x / &n) pow n <=
        (sum (1..n + 1) x / (&n + &1)) pow (n + 1)
proof
  let n be num;
  let x be num->real;
  assume 1 <= n /\ (forall i. 1 <= i /\ i <= n + 1 ==> &0 <= x i) [hyp];
  set a = sum (1..n + 1) x / (&n + &1) [definition];
  sum (1..n + 1) x / (&n + &1) = a [fold] by SYM, definition;
  x (n + 1) * (sum (1..n) x / &n) pow n <= a pow (n + 1) [result2]
  proof
    set b = sum (1..n) x / &n [definition2];
    sum (1..n) x / &n = b [fold2] by SYM, definition2;
    x (n + 1) = (&n + &1) * a - &n * b [first]
    proof
      x (n + 1) = sum (1..n + 1) x - sum (1..n) x [sufficient2] by (SIMP_TAC
        [SUM_ADD_SPLIT; ARITH_RULE `1 <= n + 1`; SUM_SING_NUMSEG] THEN REAL_ARITH_TAC), hyp, fold, fold2;
      x (n + 1) =
      (&n + &1) * sum (1..n + 1) x / (&n + &1) - &n * sum (1..n) x / &n [sufficient] by ASM_SIMP_TAC
        [REAL_DIV_LMUL;
        REAL_OF_NUM_EQ;
        LE_1;
        REAL_ARITH `~(&n + &1 = &0)`], hyp, fold, fold2, sufficient2;
    qed by MAP_EVERY EXPAND_TAC ["a"; "b"], hyp, fold, fold2, sufficient;
    ((&n + &1) * a - &n * b) * b pow n <= a pow (n + 1) [second]
    proof
      &0 <= a /\ &0 <= b [first2]
      proof
        &0 <= sum (1..n + 1) x / (&n + &1) /\ &0 <= sum (1..n) x / &n [sufficient3]
        proof
          thus &0 <= sum (1..n + 1) x / (&n + &1)
          proof
            &0 <= sum (1..n + 1) x /\ &0 <= &n + &1 [sufficient5] by (thenl_ CONJ_TAC [MATCH_MP_TAC SUM_POS_LE_NUMSEG; REAL_ARITH_TAC] THEN ASM_SIMP_TAC [ARITH_RULE `p <= n ==> p <= n + 1`]), hyp, fold, fold2;
          qed by MATCH_MP_TAC REAL_LE_DIV, sufficient5;
          thus &0 <= sum (1..n) x / &n
          proof
            &0 <= sum (1..n) x /\ &0 <= &n [sufficient4] by (thenl_ CONJ_TAC [MATCH_MP_TAC SUM_POS_LE_NUMSEG; REAL_ARITH_TAC] THEN ASM_SIMP_TAC [ARITH_RULE `p <= n ==> p <= n + 1`]), hyp, fold, fold2;
          qed by MATCH_MP_TAC REAL_LE_DIV, sufficient4;
        end;
      qed by MAP_EVERY EXPAND_TAC ["a"; "b"], hyp, fold, fold2, sufficient3;
      now [second2]
        assume &0 <= a [hyp2];
        assume &0 <= b [hyp3];
        thus ((&n + &1) * a - &n * b) * b pow n <= a pow (n + 1)
        proof
          cases;
          suppose b = &0 [case_hyp];
          qed by ASM_SIMP_TAC
            [REAL_POW_ZERO;
            LE_1;
            Miz3_import_facts.get "@binding:calc_int.ml:86:4:REAL_MUL_RZERO:0";
            REAL_POW_LE], hyp, fold, fold2, hyp2, hyp3, case_hyp;
          suppose ~(b = &0) [case_hyp2];
            &0 < b [fact] by ASM_REAL_ARITH_TAC, hyp, fold, fold2, hyp2, hyp3, case_hyp2;
            ~(b = &0)
            ==> ((&n + &1) * a / b - &n) * b pow n * b pow 1 =
                ((&n + &1) * a - &n * b) * b pow n [sufficient14] by CONV_TAC REAL_FIELD, hyp, fold, fold2, hyp2, hyp3, fact;
            ((&n + &1) * a / b - &n) * b pow n * b pow 1 =
            ((&n + &1) * a - &n * b) * b pow n [sufficient13] by MATCH_MP_TAC, sufficient14, case_hyp2;
            ((&n + &1) * a / b - &n) * b pow (n + 1) =
            ((&n + &1) * a - &n * b) * b pow n [sufficient12] by REWRITE_TAC [REAL_POW_ADD], sufficient13;
            (<=) (((&n + &1) * a / b - &n) * b pow (n + 1)) =
            (<=) (((&n + &1) * a - &n * b) * b pow n) [sufficient11] by AP_TERM_TAC, sufficient12;
            ((&n + &1) * a / b - &n) * b pow (n + 1) <= a pow (n + 1) <=>
            ((&n + &1) * a - &n * b) * b pow n <= a pow (n + 1) [sufficient10] by AP_THM_TAC, hyp, fold, fold2, hyp2, hyp3, case_hyp2, fact, sufficient11;
            ((&n + &1) * a / b - &n) * b pow (n + 1) <= a pow (n + 1)
            ==> ((&n + &1) * a - &n * b) * b pow n <= a pow (n + 1) [sufficient9] by MATCH_MP_TAC EQ_IMP, sufficient10;
            (&n + &1) * a / b - &n <= a pow (n + 1) / b pow (n + 1)
            ==> ((&n + &1) * a - &n * b) * b pow n <= a pow (n + 1) [sufficient8] by ASM_SIMP_TAC [REAL_LE_RDIV_EQ; REAL_POW_LT], hyp, fold, fold2, hyp2, hyp3, case_hyp2, fact, sufficient9;
            &0 <= (a / b) pow (n + 1) - (&n + &1) * a / b + &n
            ==> ((&n + &1) * a - &n * b) * b pow n <= a pow (n + 1) [sufficient7] by REWRITE_TAC
              [REAL_ARITH `&0 <= x - a + b <=> a - b <= x`; REAL_POW_DIV], sufficient8;
            (&0 <= a / b ==> &0 <= (a / b) pow (n + 1) - (&n + &1) * a / b + &n)
            ==> ((&n + &1) * a - &n * b) * b pow n <= a pow (n + 1) [sufficient6] by ASM_SIMP_TAC [REAL_LE_DIV], hyp, fold, fold2, hyp2, hyp3, case_hyp2, sufficient7;
          qed by MP_TAC (ISPECL [`n:num`; `a / b`] LEMMA_2), hyp, fold, fold2, hyp2, hyp3, case_hyp2, sufficient6;
        end;
      end;
    qed by SUBGOAL_THEN `&0 <= a /\ &0 <= b` STRIP_ASSUME_TAC, hyp, fold, fold2, first2, second2;
    x (n + 1) * b pow n <= a pow (n + 1) [result] by SUBGOAL_THEN `x(n + 1) = (&n + &1) * a - &n * b` SUBST1_TAC, hyp, fold, fold2, first, second;
  qed by SUBS, definition2, result;
qed by SUBS, definition, result2;
|miz}));;

let AGM = Miz3_inline.prove
 (`!n a. 1 <= n /\ (!i. 1 <= i /\ i <= n ==> &0 <= a(i))
         ==> product(1..n) a <= (sum(1..n) a / &n) pow n`,
  ("@binding:100/arithmetic_geometric_mean.ml:62:4:AGM:0", {miz|forall n a.
    1 <= n /\ (forall i. 1 <= i /\ i <= n ==> &0 <= a i)
    ==> product (1..n) a <= (sum (1..n) a / &n) pow n
proof
  forall a.
      1 <= 0 /\ (forall i. 1 <= i /\ i <= 0 ==> &0 <= a i)
      ==> product (1..0) a <= (sum (1..0) a / &0) pow 0 [base] by REWRITE_TAC [ARITH; PRODUCT_CLAUSES_NUMSEG];
  now [step]
    let n be num;
    assume forall a.
        1 <= n /\ (forall i. 1 <= i /\ i <= n ==> &0 <= a i)
        ==> product (1..n) a <= (sum (1..n) a / &n) pow n [hyp];
    thus forall a.
        1 <= SUC n /\ (forall i. 1 <= i /\ i <= SUC n ==> &0 <= a i)
        ==> product (1..SUC n) a <= (sum (1..SUC n) a / &(SUC n)) pow SUC n
    proof
      now [sufficient3]
        let x be num->real;
        thus (forall i. 1 <= i /\ i <= SUC n ==> &0 <= x i)
        ==> product (1..n) x * x (SUC n) <=
            (sum (1..SUC n) x / &(SUC n)) pow SUC n
        proof
          cases;
          suppose n = 0 [case_hyp];
          qed by (ASM_REWRITE_TAC [PRODUCT_CLAUSES_NUMSEG; ARITH; SUM_SING_NUMSEG] THEN REAL_ARITH_TAC), hyp, case_hyp;
          suppose ~(n = 0) [case_hyp2];
            (forall i. 1 <= i /\ i <= n + 1 ==> &0 <= x i)
            ==> product (1..n) x * x (n + 1) <=
                (sum (1..n + 1) x / &(n + 1)) pow (n + 1) [sufficient4]
            proof
              assume forall i. 1 <= i /\ i <= n + 1 ==> &0 <= x i [hyp2];
              exists y.
                  product (1..n) x * x (n + 1) <= y /\
                  y <= (sum (1..n + 1) x / &(n + 1)) pow (n + 1) [sufficient5]
              proof
                take x (n + 1) * (sum (1..n) x / &n) pow n;
                product (1..n) x <= (sum (1..n) x / &n) pow n /\ &0 <= x (n + 1) [sufficient8] by ASM_SIMP_TAC [LE_REFL; LE_1; ARITH_RULE `i <= n ==> i <= n + 1`], hyp, case_hyp2, hyp2;
                product (1..n) x * x (n + 1) <= (sum (1..n) x / &n) pow n * x (n + 1) [sufficient7] by MATCH_MP_TAC REAL_LE_RMUL, sufficient8;
                product (1..n) x * x (n + 1) <= x (n + 1) * (sum (1..n) x / &n) pow n [sufficient6] by GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM], hyp, case_hyp2, hyp2, sufficient7;
              qed by ASM_SIMP_TAC
                [LEMMA_3;
                GSYM REAL_OF_NUM_ADD;
                LE_1;
                ARITH_RULE `i <= n ==> i <= n + 1`], hyp, case_hyp2, hyp2, sufficient6;
            qed by MATCH_MP_TAC
              (Miz3_import_facts.get "@binding:realax.ml:1742:36:REAL_LE_TRANS:0"), sufficient5;
          qed by REWRITE_TAC [ADD1], sufficient4;
        end;
      end;
      forall a.
          (forall i. 1 <= i /\ i <= SUC n ==> &0 <= a i)
          ==> product (1..n) a * a (SUC n) <=
              (sum (1..SUC n) a / &(SUC n)) pow SUC n [sufficient2] by X_GEN_TAC `x:num->real`, hyp, sufficient3;
      forall a.
          1 <= SUC n /\ (forall i. 1 <= i /\ i <= SUC n ==> &0 <= a i)
          ==> (if 1 <= SUC n
               then product (1..n) a * a (SUC n)
               else product (1..n) a) <=
              (sum (1..SUC n) a / &(SUC n)) pow SUC n [sufficient] by REWRITE_TAC [ARITH_RULE `1 <= SUC n`], sufficient2;
    qed by REWRITE_TAC [ARITH; PRODUCT_CLAUSES_NUMSEG], sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Finally, reformulate in the usual way using roots.                        *)
(* ------------------------------------------------------------------------- *)

needs "Library/transc.ml";;

let AGM_ROOT = Miz3_inline.prove
 (`!n a. 1 <= n /\ (!i. 1 <= i /\ i <= n ==> &0 <= a(i))
         ==> root n (product(1..n) a) <= sum(1..n) a / &n`,
  ("@binding:100/arithmetic_geometric_mean.ml:83:4:AGM_ROOT:0", {miz|forall n a.
    1 <= n /\ (forall i. 1 <= i /\ i <= n ==> &0 <= a i)
    ==> root n (product (1..n) a) <= sum (1..n) a / &n
proof
  forall a.
      1 <= 0 /\ (forall i. 1 <= i /\ i <= 0 ==> &0 <= a i)
      ==> root 0 (product (1..0) a) <= sum (1..0) a / &0 [base] by REWRITE_TAC [ARITH; ARITH_RULE `1 <= SUC n`];
  now [step]
    let n be num;
    assume forall a.
        1 <= n /\ (forall i. 1 <= i /\ i <= n ==> &0 <= a i)
        ==> root n (product (1..n) a) <= sum (1..n) a / &n [hyp];
    thus forall a.
        1 <= SUC n /\ (forall i. 1 <= i /\ i <= SUC n ==> &0 <= a i)
        ==> root (SUC n) (product (1..SUC n) a) <=
            sum (1..SUC n) a / &(SUC n)
    proof
      forall a.
          (forall i. 1 <= i /\ i <= SUC n ==> &0 <= a i)
          ==> root (SUC n) (product (1..SUC n) a) <=
              sum (1..SUC n) a / &(SUC n) [sufficient]
      proof
        let a be num->real;
        assume forall i. 1 <= i /\ i <= SUC n ==> &0 <= a i [hyp2];
        exists y.
            root (SUC n) (product (1..SUC n) a) <= y /\
            y <= sum (1..SUC n) a / &(SUC n) [sufficient2]
        proof
          take root (SUC n) ((sum (1..SUC n) a / &(SUC n)) pow SUC n);
          thus root (SUC n) (product (1..SUC n) a) <=
          root (SUC n) ((sum (1..SUC n) a / &(SUC n)) pow SUC n)
          proof
            FINITE (1..SUC n) /\ (forall x. x IN 1..SUC n ==> &0 <= a x) [sufficient7] by ASM_REWRITE_TAC [IN_NUMSEG; FINITE_NUMSEG], hyp2;
            &0 <= product (1..SUC n) a [sufficient6] by MATCH_MP_TAC PRODUCT_POS_LE, sufficient7;
            &0 <= product (1..SUC n) a /\
            product (1..SUC n) a <= (sum (1..SUC n) a / &(SUC n)) pow SUC n [sufficient5] by ASM_SIMP_TAC [AGM; ARITH_RULE `1 <= SUC n`], hyp, hyp2, sufficient6;
          qed by MATCH_MP_TAC ROOT_MONO_LE, sufficient5;
          thus root (SUC n) ((sum (1..SUC n) a / &(SUC n)) pow SUC n) <=
          sum (1..SUC n) a / &(SUC n)
          proof
            &0 <= sum (1..SUC n) a / &(SUC n) [sufficient4] by ASM_SIMP_TAC [REAL_LE_DIV; REAL_POS; SUM_POS_LE_NUMSEG], hyp2;
            root (SUC n) ((sum (1..SUC n) a / &(SUC n)) pow SUC n) =
            sum (1..SUC n) a / &(SUC n) [sufficient3] by MATCH_MP_TAC POW_ROOT_POS, sufficient4;
          qed by MATCH_MP_TAC REAL_EQ_IMP_LE, sufficient3;
        end;
      qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient2;
    qed by REWRITE_TAC [ARITH; ARITH_RULE `1 <= SUC n`], sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

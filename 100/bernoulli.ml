(* ========================================================================= *)
(* Bernoulli numbers and polynomials; sum of kth powers.                     *)
(* ========================================================================= *)

needs "Library/binomial.ml";;
needs "Library/analysis.ml";;
needs "Library/transc.ml";;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* A couple of basic lemmas about new-style sums.                            *)
(* ------------------------------------------------------------------------- *)

let SUM_DIFFS = Miz3_inline.prove
 (`!a m n. m <= n + 1 ==> sum(m..n) (\i. a(i + 1) - a(i)) = a(n + 1) - a(m)`,
  ("@binding:100/bernoulli.ml:15:4:SUM_DIFFS:0", {miz|!(a:num->real) (m:num) (n:num). (m <= n + 1 ==> sum (m..n) (\i. a (i + 1) - a i) = a (n + 1) - a m)
proof
  let a be num->real;
  let m be num;
  m <= 0 + 1 ==> sum (m..0) (\i. a (i + 1) - a i) = a (0 + 1) - a m [base]
  proof
    m <= 0 + 1
    ==> (if m = 0 then a (0 + 1) - a 0 else &0) = a (0 + 1) - a m [sufficient]
    proof
      m = 0 \/ m = 1
      ==> (if m = 0 then a (0 + 1) - a 0 else &0) = a (0 + 1) - a m [sufficient2]
      proof
        now [first]
          assume m = 0 [hyp];
          thus (if m = 0 then a (0 + 1) - a 0 else &0) = a (0 + 1) - a m by ASM_REWRITE_TAC [ARITH; ADD_CLAUSES; REAL_SUB_REFL], hyp;
        end;
        now [second]
          assume m = 1 [hyp2];
          thus (if m = 0 then a (0 + 1) - a 0 else &0) = a (0 + 1) - a m by ASM_REWRITE_TAC [ARITH; ADD_CLAUSES; REAL_SUB_REFL], hyp2;
        end;
      qed by STRIP_TAC, first, second;
    qed by REWRITE_TAC [ARITH_RULE (parse_term "m <= 0 + 1 <=> m = 0 \\/ m = 1")], sufficient2;
  qed by REWRITE_TAC [SUM_CLAUSES_NUMSEG], sufficient;
  now [step]
    let n be num;
    assume m <= n + 1 ==> sum (m..n) (\i. a (i + 1) - a i) = a (n + 1) - a m [hyp3];
    thus m <= SUC n + 1
    ==> sum (m..SUC n) (\i. a (i + 1) - a i) = a (SUC n + 1) - a m
    proof
      m <= SUC n + 1
      ==> (if m <= SUC n
           then sum (m..n) (\i. a (i + 1) - a i) + a (SUC n + 1) - a (SUC n)
           else sum (m..n) (\i. a (i + 1) - a i)) =
          a (SUC n + 1) - a m [sufficient3]
      proof
        m <= n + 1 \/ m = SUC n + 1
        ==> (if m <= SUC n
             then sum (m..n) (\i. a (i + 1) - a i) + a (SUC n + 1) - a (SUC n)
             else sum (m..n) (\i. a (i + 1) - a i)) =
            a (SUC n + 1) - a m [sufficient4]
        proof
          now [first2]
            assume m <= n + 1 [hyp4];
            thus (if m <= SUC n
             then sum (m..n) (\i. a (i + 1) - a i) + a (SUC n + 1) - a (SUC n)
             else sum (m..n) (\i. a (i + 1) - a i)) =
            a (SUC n + 1) - a m by (ASM_SIMP_TAC [ADD1] THEN REAL_ARITH_TAC), hyp3, hyp4;
          end;
          now [second2]
            assume m = SUC n + 1 [hyp5];
            thus (if m <= SUC n
             then sum (m..n) (\i. a (i + 1) - a i) + a (SUC n + 1) - a (SUC n)
             else sum (m..n) (\i. a (i + 1) - a i)) =
            a (SUC n + 1) - a m
            proof
              (if (n + 1) + 1 <= n + 1
               then a (n + 1) - a ((n + 1) + 1) + a ((n + 1) + 1) - a (n + 1)
               else sum ((n + 1) + 1..n) (\i. a (i + 1) - a i)) =
              a ((n + 1) + 1) - a ((n + 1) + 1) [sufficient5]
              proof
                sum ((n + 1) + 1..n) (\i. a (i + 1) - a i) = &0 [sufficient6]
                proof
                  n < (n + 1) + 1 [sufficient7] by ARITH_TAC, hyp3, hyp5;
                qed by MATCH_MP_TAC SUM_TRIV_NUMSEG, sufficient7;
              qed by REWRITE_TAC
                [REAL_SUB_REFL; ARITH_RULE (parse_term "~((n + 1) + 1 <= n + 1)")], hyp3, hyp5, sufficient6;
            qed by ASM_SIMP_TAC [ADD1], hyp3, hyp5, sufficient5;
          end;
        qed by STRIP_TAC, hyp3, first2, second2;
      qed by SIMP_TAC
        [ARITH_RULE (parse_term "m <= SUC n + 1 <=> m <= n + 1 \\/ m = SUC n + 1")], hyp3, sufficient4;
    qed by REWRITE_TAC [SUM_CLAUSES_NUMSEG], sufficient3;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let DIFF_SUM = Miz3_inline.prove
 (`!f f' a b.
        (!k. a <= k /\ k <= b ==> ((\x. f x k) diffl f'(k)) x)
        ==> ((\x. sum(a..b) (f x)) diffl (sum(a..b) f')) x`,
  ("@binding:100/bernoulli.ml:26:4:DIFF_SUM:0", {miz|parameter x be real;
!(f:real->num->real) (f':num->real) (a:num) (b:num). ((forall k. a <= k /\ k <= b ==> ((\x. f x k) diffl f' k) x)
==> ((\x. sum (a..b) (f x)) diffl sum (a..b) f') x)
proof
  let f be real->num->real;
  let f' be num->real;
  let a be num;
  (forall k. a <= k /\ k <= 0 ==> ((\x. f x k) diffl f' k) x)
  ==> ((\x. sum (a..0) (f x)) diffl sum (a..0) f') x [base]
  proof
    (forall k. a <= k /\ k <= 0 ==> ((\x. f x k) diffl f' k) x)
    ==> ((\x. if a = 0 then f x 0 else &0) diffl
         (if a = 0 then f' 0 else &0))
        x [sufficient]
    proof
      now [first]
        assume a = 0 [hyp];
        thus (forall k. a <= k /\ k <= 0 ==> ((\x. f x k) diffl f' k) x)
        ==> ((\x. if true then f x 0 else &0) diffl f' 0) x by ASM_SIMP_TAC
          [ARITH;
          DIFF_CONST;
          SUM_TRIV_NUMSEG;
          ARITH_RULE (parse_term "~(a <= SUC b) ==> b < a")], hyp;
      end;
      now [second]
        assume ~(a = 0) [hyp2];
        thus (forall k. a <= k /\ k <= 0 ==> ((\x. f x k) diffl f' k) x)
        ==> ((\x. if false then f x 0 else &0) diffl &0) x by ASM_SIMP_TAC
          [ARITH;
          DIFF_CONST;
          SUM_TRIV_NUMSEG;
          ARITH_RULE (parse_term "~(a <= SUC b) ==> b < a")], hyp2;
      end;
    qed by COND_CASES_TAC, first, second;
  qed by REWRITE_TAC [SUM_CLAUSES_NUMSEG], sufficient;
  now [step]
    let b be num;
    assume (forall k. a <= k /\ k <= b ==> ((\x. f x k) diffl f' k) x)
    ==> ((\x. sum (a..b) (f x)) diffl sum (a..b) f') x [hyp3];
    thus (forall k. a <= k /\ k <= SUC b ==> ((\x. f x k) diffl f' k) x)
    ==> ((\x. sum (a..SUC b) (f x)) diffl sum (a..SUC b) f') x
    proof
      (forall k. a <= k /\ k <= SUC b ==> ((\x. f x k) diffl f' k) x)
      ==> ((\x.
                if a <= SUC b
                then sum (a..b) (f x) + f x (SUC b)
                else sum (a..b) (f x)) diffl
           (if a <= SUC b then sum (a..b) f' + f' (SUC b) else sum (a..b) f'))
          x [sufficient2]
      proof
        now [first2]
          assume a <= SUC b [hyp4];
          thus (forall k. a <= k /\ k <= SUC b ==> ((\x. f x k) diffl f' k) x)
          ==> ((\x.
                    if true
                    then sum (a..b) (f x) + f x (SUC b)
                    else sum (a..b) (f x)) diffl
               sum (a..b) f' + f' (SUC b))
              x
          proof
            (forall k. a <= k /\ k <= SUC b ==> ((\x. f x k) diffl f' k) x)
            ==> ((\x. sum (a..b) (f x) + f x (SUC b)) diffl
                 sum (a..b) f' + f' (SUC b))
                x [sufficient3]
            proof
              assume forall k. a <= k /\ k <= SUC b ==> ((\x. f x k) diffl f' k) x [hyp5];
              ((\x. sum (a..b) (f x)) diffl sum (a..b) f') x /\
              ((\x. f x (SUC b)) diffl f' (SUC b)) x [sufficient4] by ASM_SIMP_TAC [LE_REFL; ARITH_RULE (parse_term "k <= b ==> k <= SUC b")], hyp3, hyp4, hyp5;
            qed by MATCH_MP_TAC DIFF_ADD, sufficient4;
          qed by ASM_SIMP_TAC
            [ARITH;
            DIFF_CONST;
            SUM_TRIV_NUMSEG;
            ARITH_RULE (parse_term "~(a <= SUC b) ==> b < a")], hyp3, hyp4, sufficient3;
        end;
        now [second2]
          assume ~(a <= SUC b) [hyp6];
          thus (forall k. a <= k /\ k <= SUC b ==> ((\x. f x k) diffl f' k) x)
          ==> ((\x.
                    if false
                    then sum (a..b) (f x) + f x (SUC b)
                    else sum (a..b) (f x)) diffl
               sum (a..b) f')
              x by ASM_SIMP_TAC
            [ARITH;
            DIFF_CONST;
            SUM_TRIV_NUMSEG;
            ARITH_RULE (parse_term "~(a <= SUC b) ==> b < a")], hyp3, hyp6;
        end;
      qed by COND_CASES_TAC, hyp3, first2, second2;
    qed by REWRITE_TAC [SUM_CLAUSES_NUMSEG], sufficient2;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Bernoulli numbers.                                                        *)
(* ------------------------------------------------------------------------- *)

let bernoulli = define
 `(bernoulli 0 = &1) /\
  (!n. bernoulli(SUC n) =
       --sum(0..n) (\j. &(binom(n + 2,j)) * bernoulli j) / (&n + &2))`;;

(* ------------------------------------------------------------------------- *)
(* A slightly tidier-looking form of the recurrence.                         *)
(* ------------------------------------------------------------------------- *)

let BERNOULLI = Miz3_inline.prove
 (`!n. sum(0..n) (\j. &(binom(n + 1,j)) * bernoulli j) =
       if n = 0 then &1 else &0`,
  ("@binding:100/bernoulli.ml:50:4:BERNOULLI:0", {miz|!(n:num). (sum (0..n) (\j. &(binom (n + 1,j)) * bernoulli j) =
(if n = 0 then &1 else &0))
proof
  sum (0..0) (\j. &(binom (0 + 1,j)) * bernoulli j) =
  (if 0 = 0 then &1 else &0) [base] by REWRITE_TAC
    [bernoulli;
    SUM_CLAUSES_NUMSEG;
    GSYM ADD1;
    ADD_CLAUSES;
    binom;
    REAL_MUL_LID;
    LE_0;
    NOT_SUC];
  now [step]
    let n be num;
    assume sum (0..n) (\j. &(binom (n + 1,j)) * bernoulli j) =
    (if n = 0 then &1 else &0) [hyp];
    thus sum (0..SUC n) (\j. &(binom (SUC n + 1,j)) * bernoulli j) =
    (if SUC n = 0 then &1 else &0)
    proof
      sum (0..n) (\j. &(binom (SUC (SUC n),j)) * bernoulli j) +
      &((binom (n,SUC n) + binom (n,n)) + binom (SUC n,n)) *
      --sum (0..n) (\j. &(binom (n + 2,j)) * bernoulli j) / (&n + &2) =
      &0 [sufficient]
      proof
        sum (0..n) (\j. &(binom (SUC (SUC n),j)) * bernoulli j) +
        &((0 + 1) + binom (SUC n,n)) *
        --sum (0..n) (\j. &(binom (n + 2,j)) * bernoulli j) / (&n + &2) =
        &0 [sufficient2]
        proof
          sum (0..n) (\j. &(binom (SUC (SUC n),j)) * bernoulli j) +
          &(1 + binom (SUC n,n)) *
          --sum (0..n) (\j. &(binom (n + 2,j)) * bernoulli j) / (&n + &2) =
          &0 [sufficient3]
          proof
            sum (0..n) (\j. &(binom (SUC (SUC n),j)) * bernoulli j) +
            (&1 + &(binom (SUC n,n))) *
            --sum (0..n) (\j. &(binom (n + 2,j)) * bernoulli j) / (&n + &2) =
            &0 [sufficient4]
            proof
              sum (0..n) (\j. &(binom (n + 2,j)) * bernoulli j) +
              (&1 + &(binom (SUC n,n))) *
              --sum (0..n) (\j. &(binom (n + 2,j)) * bernoulli j) / (&n + &2) =
              &0 [sufficient5]
              proof
                &1 + &(binom (SUC n,n)) = &n + &2 [sufficient6]
                proof
                  &1 + (&n + &1) / (&n + &1 - &n) * &(binom (n,n)) = &n + &2 [sufficient7] by (REWRITE_TAC [BINOM_REFL] THEN REAL_ARITH_TAC), hyp;
                qed by REWRITE_TAC
                  [ADD1; BINOM_TOP_STEP_REAL; ARITH_RULE (parse_term "~(n = n + 1)")], hyp, sufficient7;
              qed by MATCH_MP_TAC
                (REAL_FIELD (parse_term "x = &n + &2 ==> s + x * --s / (&n + &2) = &0")), hyp, sufficient6;
            qed by REWRITE_TAC [ARITH_RULE (parse_term "SUC(SUC n) = n + 2")], sufficient5;
          qed by REWRITE_TAC [GSYM REAL_OF_NUM_ADD], sufficient4;
        qed by REWRITE_TAC [ADD_CLAUSES], sufficient3;
      qed by SIMP_TAC
        [BINOM_LT; ARITH_RULE (parse_term "n < SUC n"); BINOM_REFL; REAL_ADD_LID], hyp, sufficient2;
    qed by REWRITE_TAC
      [bernoulli;
      SUM_CLAUSES_NUMSEG;
      GSYM ADD1;
      ADD_CLAUSES;
      binom;
      REAL_MUL_LID;
      LE_0;
      NOT_SUC], hyp, sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Bernoulli polynomials.                                                    *)
(* ------------------------------------------------------------------------- *)

let bernpoly = new_definition
 `bernpoly n x = sum(0..n) (\k. &(binom(n,k)) * bernoulli k * x pow (n - k))`;;

(* ------------------------------------------------------------------------- *)
(* The key derivative recurrence.                                            *)
(* ------------------------------------------------------------------------- *)

let DIFF_BERNPOLY = Miz3_inline.prove
 (`!n x. ((bernpoly (SUC n)) diffl (&(SUC n) * bernpoly n x)) x`,
  ("@binding:100/bernoulli.ml:74:4:DIFF_BERNPOLY:0", {miz|!(n:num) (x:real). ((bernpoly (SUC n) diffl &(SUC n) * bernpoly n x) x)
proof
  let n be num;
  let x be real;
  ((\x. bernpoly (SUC n) x) diffl &(SUC n) * bernpoly n x) x [sufficient]
  proof
    ((\x.
          sum (0..n)
          (\k. &(binom (SUC n,k)) * bernoulli k * x pow (SUC n - k)) +
          &(binom (SUC n,SUC n)) *
          bernoulli (SUC n) *
          x pow (SUC n - SUC n)) diffl
     &(SUC n) *
     sum (0..n) (\k. &(binom (n,k)) * bernoulli k * x pow (n - k)))
    x [sufficient2]
    proof
      ((\x.
            sum (0..n)
            (\k. &(binom (SUC n,k)) * bernoulli k * x pow (SUC n - k)) +
            &(binom (SUC n,SUC n)) *
            bernoulli (SUC n) *
            x pow (SUC n - SUC n)) diffl
       &(SUC n) *
       sum (0..n) (\k. &(binom (n,k)) * bernoulli k * x pow (n - k)) +
       &0)
      x [sufficient3]
      proof
        ((\x.
              sum (0..n)
              (\k. &(binom (SUC n,k)) * bernoulli k * x pow (SUC n - k))) diffl
         &(SUC n) *
         sum (0..n) (\k. &(binom (n,k)) * bernoulli k * x pow (n - k)))
        x /\
        ((\x.
              &(binom (SUC n,SUC n)) *
              bernoulli (SUC n) *
              x pow (SUC n - SUC n)) diffl
         &0)
        x [sufficient4]
        proof
          ((\x.
                sum (0..n)
                (\k. &(binom (SUC n,k)) * bernoulli k * x pow (SUC n - k))) diffl
           &(SUC n) *
           sum (0..n) (\k. &(binom (n,k)) * bernoulli k * x pow (n - k)))
          x [sufficient5]
          proof
            ((\x.
                  sum (0..n)
                  (\k. &(binom (SUC n,k)) * bernoulli k * x pow (SUC n - k))) diffl
             sum (0..n)
             (\x'. &(SUC n) * &(binom (n,x')) * bernoulli x' * x pow (n - x')))
            x [sufficient6]
            proof
              forall k.
                  0 <= k /\ k <= n
                  ==> ((\x.
                            (\k.
                                 &(binom (SUC n,k)) * bernoulli k * x pow (SUC n - k))
                            k) diffl
                       (\x'.
                            &(SUC n) *
                            &(binom (n,x')) *
                            bernoulli x' *
                            x pow (n - x'))
                       k)
                      x [sufficient7]
              proof
                let k be num;
                assume 0 <= k /\ k <= n [hyp];
                0 <= k [part] by MESON_TAC, hyp;
                k <= n [part2] by MESON_TAC, hyp;
                ((\x.
                      (if k = n + 1
                       then &1
                       else (&n + &1) / (&n + &1 - &k) * &(binom (n,k))) *
                      bernoulli k *
                      x pow ((n + 1) - k)) diffl
                 &(n + 1) * &(binom (n,k)) * bernoulli k * x pow (n - k))
                x [sufficient8]
                proof
                  &0 * bernoulli k * x pow ((n + 1) - k) +
                  (&0 * x pow ((n + 1) - k) +
                   ((&((n + 1) - k) * x pow ((n + 1) - k - 1)) * &1) * bernoulli k) *
                  (if k = n + 1 then &1 else (&n + &1) / (&n + &1 - &k) * &(binom (n,k))) =
                  &(n + 1) * &(binom (n,k)) * bernoulli k * x pow (n - k) [sufficient9]
                  proof
                    &0 * bernoulli k * x pow ((n + 1) - k) +
                    (&0 * x pow ((n + 1) - k) +
                     ((&((n + 1) - k) * x pow ((n + 1) - k - 1)) * &1) * bernoulli k) *
                    (&n + &1) / (&n + &1 - &k) *
                    &(binom (n,k)) =
                    &(n + 1) * &(binom (n,k)) * bernoulli k * x pow (n - k) [sufficient10]
                    proof
                      (((&((n + 1) - k) * x pow ((n + 1) - k - 1)) * &1) * bernoulli k) *
                      (&n + &1) / (&n + &1 - &k) *
                      &(binom (n,k)) =
                      &(n + 1) * &(binom (n,k)) * bernoulli k * x pow (n - k) [sufficient11]
                      proof
                        (((&((n + 1) - k) * x pow (n - k)) * &1) * bernoulli k) *
                        (&n + &1) / (&n + &1 - &k) *
                        &(binom (n,k)) =
                        &(n + 1) * &(binom (n,k)) * bernoulli k * x pow (n - k) [sufficient12]
                        proof
                          ((((&(n + 1) - &k) * x pow (n - k)) * &1) * bernoulli k) *
                          (&n + &1) / (&n + &1 - &k) *
                          &(binom (n,k)) =
                          &(n + 1) * &(binom (n,k)) * bernoulli k * x pow (n - k) [sufficient13]
                          proof
                            k <= n
                            ==> ((((&(n + 1) - &k) * x pow (n - k)) * &1) * bernoulli k) *
                                (&n + &1) / (&n + &1 - &k) *
                                &(binom (n,k)) =
                                &(n + 1) * &(binom (n,k)) * bernoulli k * x pow (n - k) [sufficient14]
                            proof
                              &k <= &n
                              ==> (((((&n + &1) - &k) * x pow (n - k)) * &1) * bernoulli k) *
                                  (&n + &1) / (&n + &1 - &k) *
                                  &(binom (n,k)) =
                                  (&n + &1) * &(binom (n,k)) * bernoulli k * x pow (n - k) [sufficient15]
                              proof
                                now [sufficient16]
                                  let z be real;
                                  assume x pow (n - k) = z [hyp2];
                                  thus &k <= &n
                                  ==> (((((&n + &1) - &k) * z) * &1) * bernoulli k) *
                                      (&n + &1) / (&n + &1 - &k) *
                                      &(binom (n,k)) =
                                      (&n + &1) * &(binom (n,k)) * bernoulli k * z by CONV_TAC REAL_FIELD, part, hyp2;
                                end;
                              qed by ABBREV_TAC (parse_term "z = x pow (n - k)"), part, sufficient16;
                            qed by REWRITE_TAC [GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_LE], sufficient15;
                          qed by UNDISCH_TAC (parse_term "k <= n:num"), part, part2, sufficient14;
                        qed by ASM_SIMP_TAC
                          [GSYM REAL_OF_NUM_SUB; ARITH_RULE (parse_term "k <= n ==> k <= n + 1")], part, part2, sufficient13;
                      qed by ASM_SIMP_TAC [ARITH_RULE (parse_term "k <= n ==> (n + 1) - k - 1 = n - k")], part, part2, sufficient12;
                    qed by REWRITE_TAC [REAL_MUL_LZERO; REAL_ADD_LID], sufficient11;
                  qed by ASM_SIMP_TAC [ARITH_RULE (parse_term "k <= n ==> ~(k = n + 1)")], part, part2, sufficient10;
                qed by DIFF_TAC, part, part2, sufficient9;
              qed by REWRITE_TAC [ADD1; BINOM_TOP_STEP_REAL], sufficient8;
            qed by MATCH_MP_TAC DIFF_SUM, sufficient7;
          qed by REWRITE_TAC [GSYM SUM_LMUL], sufficient6;
        qed by REWRITE_TAC [SUB_REFL; real_pow; DIFF_CONST], sufficient5;
      qed by MATCH_MP_TAC DIFF_ADD, sufficient4;
    qed by GEN_REWRITE_TAC LAND_CONV [GSYM REAL_ADD_RID], sufficient3;
  qed by REWRITE_TAC [bernpoly; SUM_CLAUSES_NUMSEG; LE_0], sufficient2;
qed by GEN_REWRITE_TAC ((o) RATOR_CONV LAND_CONV) [GSYM ETA_AX], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence the key stepping recurrence.                                        *)
(* ------------------------------------------------------------------------- *)

let INTEGRALS_EQ = Miz3_inline.prove
 (`!f g. (!x. ((\x. f(x) - g(x)) diffl &0) x) /\ f(&0) = g(&0)
         ==> !x. f(x) = g(x)`,
  ("@binding:100/bernoulli.ml:95:4:INTEGRALS_EQ:0", {miz|!(f:real->real) (g:real->real).
    (!(x:real).
         ((\(x:real).
               (real_sub:real->real->real) ((f:real->real) (x:real))
               ((g:real->real) (x:real))) diffl
          (real_of_num:num->real)0)
         (x:real)) /\
    (f:real->real) ((real_of_num:num->real)0) =
    (g:real->real) ((real_of_num:num->real)0)
    ==> (!(x:real). (f:real->real) (x:real) = (g:real->real) (x:real)) [1]
proof
  !(f:real->real) (g:real->real) (x:real).
      (f:real->real) ((real_of_num:num->real)0) =
      (g:real->real) ((real_of_num:num->real)0)
      ==> (!(x:real).
               ((\(x:real).
                     (real_sub:real->real->real)
                     ((f:real->real) (x:real))
                     ((g:real->real) (x:real))) diffl
                (real_of_num:num->real)0)
               (x:real))
      ==> (f:real->real) (x:real) = (g:real->real) (x:real) [2]
  proof
    let f g be real->real;
    let x be real;
    assume (f:real->real) ((real_of_num:num->real)0) =
           (g:real->real) ((real_of_num:num->real)0) [3];
    assume !(x:real).
               ((\(x:real).
                     (real_sub:real->real->real)
                     ((f:real->real) (x:real))
                     ((g:real->real) (x:real))) diffl
                (real_of_num:num->real)0)
               (x:real) [4];
    (real_sub:real->real->real) ((f:real->real) (x:real))
    ((g:real->real) (x:real)) =
    (real_sub:real->real->real)
    ((g:real->real) ((real_of_num:num->real)0))
    ((g:real->real) ((real_of_num:num->real)0))
    ==> (f:real->real) (x:real) = (g:real->real) (x:real) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),4,3;
    ((!(x:real).
          ((\(x:real).
                (real_sub:real->real->real) ((f:real->real) (x:real))
                ((g:real->real) (x:real))) diffl
           (real_of_num:num->real)0)
          (x:real))
     ==> (\(x:real).
              (real_sub:real->real->real) ((f:real->real) (x:real))
              ((g:real->real) (x:real)))
         (x:real) =
         (\(x:real).
              (real_sub:real->real->real) ((f:real->real) (x:real))
              ((g:real->real) (x:real)))
         ((real_of_num:num->real)0))
    ==> (f:real->real) (x:real) = (g:real->real) (x:real) [6]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [])),4,3,5;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "\\x:real. f(x) - g(x)";
     parse_term "x:real";
     parse_term "&0"] DIFF_ISCONST_ALL)),4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let RECURRENCE_BERNPOLY = Miz3_inline.prove
 (`!n x. bernpoly n (x + &1) - bernpoly n x = &n * x pow (n - 1)`,
  ("@binding:100/bernoulli.ml:102:4:RECURRENCE_BERNPOLY:0", {miz|!(n:num) (x:real).
    (real_sub:real->real->real)
    ((bernpoly:num->real->real) (n:num)
    ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1)))
    ((bernpoly:num->real->real) (n:num) (x:real)) =
    (real_mul:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_pow:real->num->real) (x:real) ((n:num) - 1)) [1]
proof
  !(x:real).
      (real_sub:real->real->real)
      ((bernpoly:num->real->real) 0
      ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1)))
      ((bernpoly:num->real->real) 0 (x:real)) =
      (real_mul:real->real->real) ((real_of_num:num->real)0)
      ((real_pow:real->num->real) (x:real) (0 - 1)) [2] by REWRITE_TAC
  [bernpoly;
  SUM_SING_NUMSEG;
  REAL_SUB_REFL;
  SUB_REFL;
  real_pow;
  REAL_MUL_LZERO];
  !(n:num).
      (!(x:real).
           (real_sub:real->real->real)
           ((bernpoly:num->real->real) (n:num)
           ((real_add:real->real->real) (x:real)
           ((real_of_num:num->real)1)))
           ((bernpoly:num->real->real) (n:num) (x:real)) =
           (real_mul:real->real->real) ((real_of_num:num->real)(n:num))
           ((real_pow:real->num->real) (x:real) ((n:num) - 1)))
      ==> (!(x:real).
               (real_sub:real->real->real)
               ((bernpoly:num->real->real) ((SUC:num->num) (n:num))
               ((real_add:real->real->real) (x:real)
               ((real_of_num:num->real)1)))
               ((bernpoly:num->real->real) ((SUC:num->num) (n:num))
               (x:real)) =
               (real_mul:real->real->real)
               ((real_of_num:num->real)((SUC:num->num) (n:num)))
               ((real_pow:real->num->real) (x:real)
               ((SUC:num->num) (n:num) - 1))) [3]
  proof
    let n be num;
    assume !(x:real).
               (real_sub:real->real->real)
               ((bernpoly:num->real->real) (n:num)
               ((real_add:real->real->real) (x:real)
               ((real_of_num:num->real)1)))
               ((bernpoly:num->real->real) (n:num) (x:real)) =
               (real_mul:real->real->real)
               ((real_of_num:num->real)(n:num))
               ((real_pow:real->num->real) (x:real) ((n:num) - 1)) [4];
    !(x:real).
        ((\(x:real).
              (real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((bernpoly:num->real->real) ((SUC:num->num) (n:num))
               ((real_add:real->real->real) (x:real)
               ((real_of_num:num->real)1)))
              ((bernpoly:num->real->real) ((SUC:num->num) (n:num))
              (x:real)))
              ((real_mul:real->real->real)
               ((real_of_num:num->real)((SUC:num->num) (n:num)))
              ((real_pow:real->num->real) (x:real)
              ((SUC:num->num) (n:num) - 1)))) diffl
         (real_of_num:num->real)0)
        (x:real) [5]
    proof
      let x be real;
      (real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)0) =
      (real_of_num:num->real)1 [6] from REAL_ARITH_TAC;
      ((\(x:real).
            (real_add:real->real->real) (x:real)
            ((real_of_num:num->real)1)) diffl
       (real_of_num:num->real)1)
      (x:real) [7] by MIZ3_HOL_BRANCHES [] 1 (DIFF_TAC),6;
      ((bernpoly:num->real->real) ((SUC:num->num) (n:num)) diffl
       (real_mul:real->real->real)
       ((real_of_num:num->real)((SUC:num->num) (n:num)))
       ((bernpoly:num->real->real) (n:num)
       ((real_add:real->real->real) (x:real)
       ((real_of_num:num->real)1))))
      ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1)) /\
      ((\(x:real).
            (real_add:real->real->real) (x:real)
            ((real_of_num:num->real)1)) diffl
       (real_of_num:num->real)1)
      (x:real) [8]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [DIFF_BERNPOLY]),7;
      ((\(x:real).
            (bernpoly:num->real->real) ((SUC:num->num) (n:num))
            ((real_add:real->real->real) (x:real)
            ((real_of_num:num->real)1))) diffl
       (real_mul:real->real->real)
       ((real_mul:real->real->real)
        ((real_of_num:num->real)((SUC:num->num) (n:num)))
       ((bernpoly:num->real->real) (n:num)
       ((real_add:real->real->real) (x:real)
       ((real_of_num:num->real)1))))
       ((real_of_num:num->real)1))
      (x:real) [9] by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC DIFF_CHAIN),8;
      ((\(x:real).
            (bernpoly:num->real->real) ((SUC:num->num) (n:num))
            ((real_add:real->real->real) (x:real)
            ((real_of_num:num->real)1))) diffl
       (real_mul:real->real->real)
       ((real_of_num:num->real)((SUC:num->num) (n:num)))
       ((bernpoly:num->real->real) (n:num)
       ((real_add:real->real->real) (x:real)
       ((real_of_num:num->real)1))))
      (x:real) [10]
        by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID]),9;
      ((\(x:real).
            (bernpoly:num->real->real) ((SUC:num->num) (n:num))
            (x:real)) diffl
       (real_mul:real->real->real)
       ((real_of_num:num->real)((SUC:num->num) (n:num)))
       ((bernpoly:num->real->real) (n:num) (x:real)))
      (x:real) [11]
        from SIMP_TAC [SUC_SUB1; DIFF_CMUL; DIFF_POW; DIFF_BERNPOLY; ETA_AX];
      ((\(x:real).
            (real_mul:real->real->real)
            ((real_of_num:num->real)((SUC:num->num) (n:num)))
            ((real_pow:real->num->real) (x:real)
            ((SUC:num->num) (n:num) - 1))) diffl
       (real_mul:real->real->real)
       ((real_of_num:num->real)((SUC:num->num) (n:num)))
       ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_pow:real->num->real) (x:real) ((n:num) - 1))))
      (x:real) [12]
        from SIMP_TAC [SUC_SUB1; DIFF_CMUL; DIFF_POW; DIFF_BERNPOLY; ETA_AX];
      ((\(x:real).
            (real_sub:real->real->real)
            ((real_sub:real->real->real)
             ((bernpoly:num->real->real) ((SUC:num->num) (n:num))
             ((real_add:real->real->real) (x:real)
             ((real_of_num:num->real)1)))
            ((bernpoly:num->real->real) ((SUC:num->num) (n:num))
            (x:real)))
            ((real_mul:real->real->real)
             ((real_of_num:num->real)((SUC:num->num) (n:num)))
            ((real_pow:real->num->real) (x:real)
            ((SUC:num->num) (n:num) - 1)))) diffl
       (real_sub:real->real->real)
       ((real_sub:real->real->real)
        ((real_mul:real->real->real)
         ((real_of_num:num->real)((SUC:num->num) (n:num)))
        ((bernpoly:num->real->real) (n:num)
        ((real_add:real->real->real) (x:real)
        ((real_of_num:num->real)1))))
       ((real_mul:real->real->real)
        ((real_of_num:num->real)((SUC:num->num) (n:num)))
       ((bernpoly:num->real->real) (n:num) (x:real))))
       ((real_mul:real->real->real)
        ((real_of_num:num->real)((SUC:num->num) (n:num)))
       ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_pow:real->num->real) (x:real) ((n:num) - 1)))))
      (x:real) [13]
        by MIZ3_HOL_BRANCHES [] 3 (REPEAT (then_ (MATCH_MP_TAC DIFF_SUB) CONJ_TAC)),10,11,12;
      ((\(x:real).
            (real_sub:real->real->real)
            ((real_sub:real->real->real)
             ((bernpoly:num->real->real) ((SUC:num->num) (n:num))
             ((real_add:real->real->real) (x:real)
             ((real_of_num:num->real)1)))
            ((bernpoly:num->real->real) ((SUC:num->num) (n:num))
            (x:real)))
            ((real_mul:real->real->real)
             ((real_of_num:num->real)((SUC:num->num) (n:num)))
            ((real_pow:real->num->real) (x:real)
            ((SUC:num->num) (n:num) - 1)))) diffl
       (real_mul:real->real->real)
       ((real_of_num:num->real)((SUC:num->num) (n:num)))
       ((real_sub:real->real->real)
        ((real_sub:real->real->real)
         ((bernpoly:num->real->real) (n:num)
         ((real_add:real->real->real) (x:real)
         ((real_of_num:num->real)1)))
        ((bernpoly:num->real->real) (n:num) (x:real)))
       ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_pow:real->num->real) (x:real) ((n:num) - 1)))))
      (x:real) [14]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_SUB_LDISTRIB]),13;
      (real_mul:real->real->real)
      ((real_of_num:num->real)((SUC:num->num) (n:num)))
      ((real_sub:real->real->real)
       ((real_sub:real->real->real)
        ((bernpoly:num->real->real) (n:num)
        ((real_add:real->real->real) (x:real)
        ((real_of_num:num->real)1)))
       ((bernpoly:num->real->real) (n:num) (x:real)))
      ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_pow:real->num->real) (x:real) ((n:num) - 1)))) =
      (real_of_num:num->real)0
      ==> ((\(x:real).
                (real_sub:real->real->real)
                ((real_sub:real->real->real)
                 ((bernpoly:num->real->real) ((SUC:num->num) (n:num))
                 ((real_add:real->real->real) (x:real)
                 ((real_of_num:num->real)1)))
                ((bernpoly:num->real->real) ((SUC:num->num) (n:num))
                (x:real)))
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)((SUC:num->num) (n:num)))
                ((real_pow:real->num->real) (x:real)
                ((SUC:num->num) (n:num) - 1)))) diffl
           (real_of_num:num->real)0)
          (x:real) [15]
        by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),14;
      (real_mul:real->real->real)
      ((real_of_num:num->real)((SUC:num->num) (n:num)))
      ((real_sub:real->real->real)
       ((real_sub:real->real->real)
        ((bernpoly:num->real->real) (n:num)
        ((real_add:real->real->real) (x:real)
        ((real_of_num:num->real)1)))
       ((bernpoly:num->real->real) (n:num) (x:real)))
      ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_pow:real->num->real) (x:real) ((n:num) - 1)))) =
      (real_mul:real->real->real)
      ((real_of_num:num->real)((SUC:num->num) (n:num)))
      ((real_of_num:num->real)0)
      ==> ((\(x:real).
                (real_sub:real->real->real)
                ((real_sub:real->real->real)
                 ((bernpoly:num->real->real) ((SUC:num->num) (n:num))
                 ((real_add:real->real->real) (x:real)
                 ((real_of_num:num->real)1)))
                ((bernpoly:num->real->real) ((SUC:num->num) (n:num))
                (x:real)))
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)((SUC:num->num) (n:num)))
                ((real_pow:real->num->real) (x:real)
                ((SUC:num->num) (n:num) - 1)))) diffl
           (real_of_num:num->real)0)
          (x:real) [16]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_MUL_RZERO]),15;
      (real_sub:real->real->real)
      ((real_sub:real->real->real)
       ((bernpoly:num->real->real) (n:num)
       ((real_add:real->real->real) (x:real)
       ((real_of_num:num->real)1)))
      ((bernpoly:num->real->real) (n:num) (x:real)))
      ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_pow:real->num->real) (x:real) ((n:num) - 1))) =
      (real_of_num:num->real)0
      ==> ((\(x:real).
                (real_sub:real->real->real)
                ((real_sub:real->real->real)
                 ((bernpoly:num->real->real) ((SUC:num->num) (n:num))
                 ((real_add:real->real->real) (x:real)
                 ((real_of_num:num->real)1)))
                ((bernpoly:num->real->real) ((SUC:num->num) (n:num))
                (x:real)))
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)((SUC:num->num) (n:num)))
                ((real_pow:real->num->real) (x:real)
                ((SUC:num->num) (n:num) - 1)))) diffl
           (real_of_num:num->real)0)
          (x:real) [17]
        by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (AP_TERM (parse_term "(*) (&(SUC n))")))),16;
      (real_sub:real->real->real)
      ((bernpoly:num->real->real) (n:num)
      ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1)))
      ((bernpoly:num->real->real) (n:num) (x:real)) =
      (real_mul:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_pow:real->num->real) (x:real) ((n:num) - 1))
      ==> ((\(x:real).
                (real_sub:real->real->real)
                ((real_sub:real->real->real)
                 ((bernpoly:num->real->real) ((SUC:num->num) (n:num))
                 ((real_add:real->real->real) (x:real)
                 ((real_of_num:num->real)1)))
                ((bernpoly:num->real->real) ((SUC:num->num) (n:num))
                (x:real)))
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)((SUC:num->num) (n:num)))
                ((real_pow:real->num->real) (x:real)
                ((SUC:num->num) (n:num) - 1)))) diffl
           (real_of_num:num->real)0)
          (x:real) [18]
        by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM REAL_SUB_0]),17;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "x:real")))),4,18;
    (n:num) = 0
    ==> (real_of_num:num->real)1 =
        (real_mul:real->real->real)
        ((real_of_num:num->real)((n:num) + 1))
        ((real_pow:real->num->real) ((real_of_num:num->real)0)
        (((n:num) + 1) - 1)) [19]
    proof
      assume (n:num) = 0 [20];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [ARITH; real_pow; REAL_MUL_LID]),4,20;
    ~((n:num) = 0)
    ==> (real_of_num:num->real)0 =
        (real_mul:real->real->real)
        ((real_of_num:num->real)((n:num) + 1))
        ((real_pow:real->num->real) ((real_of_num:num->real)0)
        (((n:num) + 1) - 1)) [21]
    proof
      assume ~((n:num) = 0) [22];
      (real_of_num:num->real)((n:num) + 1) = (real_of_num:num->real)0 \/
      ~(((n:num) + 1) - 1 = 0) [23]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [ADD_SUB]),4,22;
      (real_mul:real->real->real)
      ((real_of_num:num->real)((n:num) + 1))
      ((real_pow:real->num->real) ((real_of_num:num->real)0)
      (((n:num) + 1) - 1)) =
      (real_of_num:num->real)0 [24]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_ENTIRE; REAL_POW_EQ_0]),4,22,23;
      (real_of_num:num->real)0 =
      (real_mul:real->real->real)
      ((real_of_num:num->real)((n:num) + 1))
      ((real_pow:real->num->real) ((real_of_num:num->real)0)
      (((n:num) + 1) - 1)) [25]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC SYM_CONV),4,22,24;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [ARITH; real_pow; REAL_MUL_LID]),4,22,25;
    (if (n:num) = 0
     then (real_of_num:num->real)1
     else (real_of_num:num->real)0) =
    (real_mul:real->real->real) ((real_of_num:num->real)((n:num) + 1))
    ((real_pow:real->num->real) ((real_of_num:num->real)0)
    (((n:num) + 1) - 1)) [26]
      by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),4,19,21;
    (sum:(num->bool)->(num->real)->real) (0..(n:num))
    (\(i:num).
         (real_mul:real->real->real)
         ((real_of_num:num->real)((binom:num#num->num)
                                 ((SUC:num->num) (n:num),(i:num))))
         ((bernoulli:num->real) (i:num))) =
    (real_mul:real->real->real)
    ((real_of_num:num->real)((SUC:num->num) (n:num)))
    ((real_pow:real->num->real) ((real_of_num:num->real)0)
    ((SUC:num->num) (n:num) - 1)) [27]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [BERNOULLI; ADD1]),4,26;
    (sum:(num->bool)->(num->real)->real) (0..(n:num))
    (\(i:num).
         (real_mul:real->real->real)
         ((real_of_num:num->real)((binom:num#num->num)
                                 ((SUC:num->num) (n:num),(i:num))))
         ((real_mul:real->real->real) ((bernoulli:num->real) (i:num))
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) ((real_of_num:num->real)0)
         ((SUC:num->num) ((n:num) - (i:num))))))) =
    (real_mul:real->real->real)
    ((real_of_num:num->real)((SUC:num->num) (n:num)))
    ((real_pow:real->num->real) ((real_of_num:num->real)0)
    ((SUC:num->num) (n:num) - 1)) [28]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [real_pow; REAL_MUL_LZERO; REAL_SUB_RZERO; REAL_MUL_RID]),4,27;
    (sum:(num->bool)->(num->real)->real) (0..(n:num))
    (\(i:num).
         (real_mul:real->real->real)
         ((real_of_num:num->real)((binom:num#num->num)
                                 ((SUC:num->num) (n:num),(i:num))))
         ((real_mul:real->real->real) ((bernoulli:num->real) (i:num))
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) ((real_of_num:num->real)0)
         ((SUC:num->num) (n:num) - (i:num)))))) =
    (real_mul:real->real->real)
    ((real_of_num:num->real)((SUC:num->num) (n:num)))
    ((real_pow:real->num->real) ((real_of_num:num->real)0)
    ((SUC:num->num) (n:num) - 1)) [29]
      by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [ARITH_RULE (parse_term "i <= n ==> SUC n - i = SUC(n - i)")]),4,28;
    (real_add:real->real->real)
    ((sum:(num->bool)->(num->real)->real) (0..(n:num))
    (\(i:num).
         (real_mul:real->real->real)
         ((real_of_num:num->real)((binom:num#num->num)
                                 ((SUC:num->num) (n:num),(i:num))))
         ((real_mul:real->real->real) ((bernoulli:num->real) (i:num))
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) ((real_of_num:num->real)0)
         ((SUC:num->num) (n:num) - (i:num)))))))
    ((real_mul:real->real->real)
     ((real_of_num:num->real)((binom:num#num->num)
                             ((SUC:num->num) (n:num),
                              (SUC:num->num) (n:num))))
    ((real_mul:real->real->real)
     ((bernoulli:num->real) ((SUC:num->num) (n:num)))
    ((real_sub:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)1)))) =
    (real_mul:real->real->real)
    ((real_of_num:num->real)((SUC:num->num) (n:num)))
    ((real_pow:real->num->real) ((real_of_num:num->real)0)
    ((SUC:num->num) (n:num) - 1)) [30]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_SUB_REFL; REAL_MUL_RZERO; REAL_ADD_RID]),4,29;
    (sum:(num->bool)->(num->real)->real) (0..(SUC:num->num) (n:num))
    (\(i:num).
         (real_mul:real->real->real)
         ((real_of_num:num->real)((binom:num#num->num)
                                 ((SUC:num->num) (n:num),(i:num))))
         ((real_mul:real->real->real) ((bernoulli:num->real) (i:num))
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) ((real_of_num:num->real)0)
         ((SUC:num->num) (n:num) - (i:num)))))) =
    (real_mul:real->real->real)
    ((real_of_num:num->real)((SUC:num->num) (n:num)))
    ((real_pow:real->num->real) ((real_of_num:num->real)0)
    ((SUC:num->num) (n:num) - 1)) [31]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [SUM_CLAUSES_NUMSEG; LE_0; SUB_REFL; real_pow]),4,30;
    (sum:(num->bool)->(num->real)->real) (0..(SUC:num->num) (n:num))
    (\(i:num).
         (real_sub:real->real->real)
         ((real_mul:real->real->real)
          ((real_of_num:num->real)((binom:num#num->num)
                                  ((SUC:num->num) (n:num),(i:num))))
         ((real_mul:real->real->real) ((bernoulli:num->real) (i:num))
         ((real_pow:real->num->real)
          ((real_add:real->real->real) ((real_of_num:num->real)0)
          ((real_of_num:num->real)1))
         ((SUC:num->num) (n:num) - (i:num)))))
         ((real_mul:real->real->real)
          ((real_of_num:num->real)((binom:num#num->num)
                                  ((SUC:num->num) (n:num),(i:num))))
         ((real_mul:real->real->real) ((bernoulli:num->real) (i:num))
         ((real_pow:real->num->real) ((real_of_num:num->real)0)
         ((SUC:num->num) (n:num) - (i:num)))))) =
    (real_mul:real->real->real)
    ((real_of_num:num->real)((SUC:num->num) (n:num)))
    ((real_pow:real->num->real) ((real_of_num:num->real)0)
    ((SUC:num->num) (n:num) - 1)) [32]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_ADD_LID; REAL_POW_ONE; GSYM REAL_SUB_LDISTRIB]),4,31;
    (real_sub:real->real->real)
    ((bernpoly:num->real->real) ((SUC:num->num) (n:num))
    ((real_add:real->real->real) ((real_of_num:num->real)0)
    ((real_of_num:num->real)1)))
    ((bernpoly:num->real->real) ((SUC:num->num) (n:num))
    ((real_of_num:num->real)0)) =
    (real_mul:real->real->real)
    ((real_of_num:num->real)((SUC:num->num) (n:num)))
    ((real_pow:real->num->real) ((real_of_num:num->real)0)
    ((SUC:num->num) (n:num) - 1)) [33]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [bernpoly; GSYM SUM_SUB_NUMSEG]),4,32;
    (!(x:real).
         ((\(x:real).
               (real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((bernpoly:num->real->real) ((SUC:num->num) (n:num))
                ((real_add:real->real->real) (x:real)
                ((real_of_num:num->real)1)))
               ((bernpoly:num->real->real) ((SUC:num->num) (n:num))
               (x:real)))
               ((real_mul:real->real->real)
                ((real_of_num:num->real)((SUC:num->num) (n:num)))
               ((real_pow:real->num->real) (x:real)
               ((SUC:num->num) (n:num) - 1)))) diffl
          (real_of_num:num->real)0)
         (x:real)) /\
    (real_sub:real->real->real)
    ((bernpoly:num->real->real) ((SUC:num->num) (n:num))
    ((real_add:real->real->real) ((real_of_num:num->real)0)
    ((real_of_num:num->real)1)))
    ((bernpoly:num->real->real) ((SUC:num->num) (n:num))
    ((real_of_num:num->real)0)) =
    (real_mul:real->real->real)
    ((real_of_num:num->real)((SUC:num->num) (n:num)))
    ((real_pow:real->num->real) ((real_of_num:num->real)0)
    ((SUC:num->num) (n:num) - 1)) [34]
      by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),4,5,33;
    !(x:real).
        (real_sub:real->real->real)
        ((bernpoly:num->real->real) ((SUC:num->num) (n:num))
        ((real_add:real->real->real) (x:real)
        ((real_of_num:num->real)1)))
        ((bernpoly:num->real->real) ((SUC:num->num) (n:num)) (x:real)) =
        (real_mul:real->real->real)
        ((real_of_num:num->real)((SUC:num->num) (n:num)))
        ((real_pow:real->num->real) (x:real)
        ((SUC:num->num) (n:num) - 1)) [35]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INTEGRALS_EQ),4,34;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),4,35;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence we get the main result.                                             *)
(* ------------------------------------------------------------------------- *)

let SUM_OF_POWERS = Miz3_inline.prove
 (`!n. sum(0..n) (\k. &k pow m) =
        (bernpoly(SUC m) (&n + &1) - bernpoly(SUC m) (&0)) / (&m + &1)`,
  ("@binding:100/bernoulli.ml:135:4:SUM_OF_POWERS:0", {miz|parameter m be num;
!(n:num). (sum (0..n) (\k. &k pow m) =
(bernpoly (SUC m) (&n + &1) - bernpoly (SUC m) (&0)) / (&m + &1))
proof
  let n be num;
  sum (0..n) (\k. &k pow m) * (&m + &1) =
  bernpoly (SUC m) (&n + &1) - bernpoly (SUC m) (&0) [sufficient]
  proof
    (&m + &1) * sum (0..n) (\k. &k pow m) =
    bernpoly (SUC m) (&n + &1) - bernpoly (SUC m) (&0) [sufficient2]
    proof
      sum (0..n) (\x. (&m + &1) * &x pow m) =
      bernpoly (SUC m) (&n + &1) - bernpoly (SUC m) (&0) [sufficient3]
      proof
        exists y.
            sum (0..n) (\x. (&m + &1) * &x pow m) = y /\
            y = bernpoly (SUC m) (&n + &1) - bernpoly (SUC m) (&0) [sufficient4]
        proof
          take sum (0..n) (\i. bernpoly (SUC m) (&(i + 1)) - bernpoly (SUC m) (&i));
          thus sum (0..n) (\x. (&m + &1) * &x pow m) =
          sum (0..n) (\i. bernpoly (SUC m) (&(i + 1)) - bernpoly (SUC m) (&i)) by (REWRITE_TAC [RECURRENCE_BERNPOLY; GSYM REAL_OF_NUM_ADD] THEN REWRITE_TAC [GSYM REAL_OF_NUM_SUC; SUC_SUB1]);
          thus sum (0..n) (\i. bernpoly (SUC m) (&(i + 1)) - bernpoly (SUC m) (&i)) =
          bernpoly (SUC m) (&n + &1) - bernpoly (SUC m) (&0) by (SIMP_TAC [SUM_DIFFS; LE_0] THEN REWRITE_TAC [REAL_OF_NUM_ADD]);
        end;
      qed by MATCH_MP_TAC EQ_TRANS, sufficient4;
    qed by REWRITE_TAC [GSYM SUM_LMUL], sufficient3;
  qed by ONCE_REWRITE_TAC [GSYM REAL_MUL_SYM], sufficient2;
qed by ASM_SIMP_TAC [REAL_EQ_RDIV_EQ; REAL_ARITH (parse_term "&0 < &n + &1")], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now explicit computations of the various terms on specific instances.     *)
(* ------------------------------------------------------------------------- *)

let SUM_CONV =
  let pth = Miz3_inline.prove
   (`sum(0..0) f = f 0 /\ sum(0..SUC n) f = sum(0..n) f + f(SUC n)`,
    ("@binding:100/bernoulli.ml:152:12:__miz3_local_7558:0", {miz|parameter f be num->real;
parameter n be num;
sum (0..0) f = f 0 /\ sum (0..SUC n) f = sum (0..n) f + f (SUC n) by SIMP_TAC [SUM_CLAUSES_NUMSEG; LE_0];
|miz})) in
  let econv_0 = GEN_REWRITE_CONV I [CONJUNCT1 pth]
  and econv_1 = GEN_REWRITE_CONV I [CONJUNCT2 pth] in
  let rec sconv tm =
    (econv_0 ORELSEC
     (LAND_CONV(RAND_CONV num_CONV) THENC econv_1 THENC
      COMB2_CONV (RAND_CONV sconv) (RAND_CONV NUM_SUC_CONV))) tm in
  sconv;;

let BINOM_CONV =
  let pth = Miz3_inline.prove
   (`a * b * x = FACT c ==> x = (FACT c) DIV (a * b)`,
    ("@binding:100/bernoulli.ml:164:12:__miz3_local_7987:0", {miz|parameter x c a b be num;
(a:num) * (b:num) * (x:num) = (FACT:num->num) (c:num)
==> (x:num) = (FACT:num->num) (c:num) DIV ((a:num) * (b:num)) [1]
proof
  assume (a:num) * (b:num) * (x:num) = (FACT:num->num) (c:num) [2];
  (a:num) * (b:num) * (x:num) = (FACT:num->num) (c:num)
  ==> (FACT:num->num) (c:num) = (x:num) * (a:num) * (b:num) + 0 [3]
    from ARITH_TAC;
  (FACT:num->num) (c:num) = (x:num) * (a:num) * (b:num) + 0 [4]
    by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),2,3;
  (a:num) * (b:num) = 0 ==> ~(0 = (FACT:num->num) (c:num)) [5]
    from MESON_TAC [LT_NZ; FACT_LT];
  ~(0 < (a:num) * (b:num))
  ==> ~((a:num) * (b:num) * (x:num) = (FACT:num->num) (c:num)) [6]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [LT_NZ; MULT_ASSOC; MULT_CLAUSES]),5;
  (a:num) * (b:num) * (x:num) = (FACT:num->num) (c:num)
  ==> 0 < (a:num) * (b:num) [7]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM]),6;
  0 < (a:num) * (b:num) [8]
    by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),2,7;
  (FACT:num->num) (c:num) = (x:num) * (a:num) * (b:num) + 0 /\
  0 < (a:num) * (b:num) [9] by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),2,4,8;
  ?(r:num).
      (FACT:num->num) (c:num) = (x:num) * (a:num) * (b:num) + (r:num) /\
      (r:num) < (a:num) * (b:num) [10]
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "0")),2,9;
  (FACT:num->num) (c:num) DIV ((a:num) * (b:num)) = (x:num) [11]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC DIV_UNIQ),2,10;
qed by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC SYM_CONV),2,11;
|miz})) in
  let match_pth = MATCH_MP pth
  and binom_tm = `binom` in
  fun tm ->
    let bop,lr = dest_comb tm in
    if bop <> binom_tm then failwith "BINOM_CONV" else
    let l,r = dest_pair lr in
    let n = dest_numeral l and k = dest_numeral r in
    if n </ k then
      let th = SPECL [l;r] BINOM_LT in
      MP th (EQT_ELIM(NUM_LT_CONV(lhand(concl th))))
    else
      let d = n -/ k in
      let th1 = match_pth(SPECL [mk_numeral d; r] BINOM_FACT) in
      CONV_RULE NUM_REDUCE_CONV th1;;

let BERNOULLIS =
  let th_0,th_1 = CONJ_PAIR bernoulli
  and b_tm = `bernoulli` in
  let conv_1 = GEN_REWRITE_CONV I [th_1] in
  let rec bconv n =
    if n <= 0 then [th_0] else
    let bths = bconv (n - 1)
    and tm = mk_comb(b_tm,mk_small_numeral n) in
    (RAND_CONV num_CONV THENC conv_1 THENC
     LAND_CONV(RAND_CONV SUM_CONV) THENC
     ONCE_DEPTH_CONV BETA_CONV THENC
     DEPTH_CONV(NUM_RED_CONV ORELSEC BINOM_CONV) THENC
     GEN_REWRITE_CONV ONCE_DEPTH_CONV bths THENC
     REAL_RAT_REDUCE_CONV) tm :: bths in
  bconv;;

let BERNOULLI_CONV =
  let b_tm = `bernoulli` in
  fun tm -> let op,n = dest_comb tm in
            if op <> b_tm || not(is_numeral n) then failwith "BERNOULLI_CONV"
            else hd(BERNOULLIS(dest_small_numeral n));;

let BERNPOLY_CONV =
  let conv_1 =
    REWR_CONV bernpoly THENC SUM_CONV THENC
    TOP_DEPTH_CONV BETA_CONV THENC NUM_REDUCE_CONV
  and conv_3 =
    ONCE_DEPTH_CONV BINOM_CONV THENC REAL_POLY_CONV in
  fun tm ->
    let n = dest_small_numeral(lhand tm) in
    let conv_2 = GEN_REWRITE_CONV ONCE_DEPTH_CONV (BERNOULLIS n) in
    (conv_1 THENC conv_2 THENC conv_3) tm;;

let SOP_CONV =
  let pth = prove
   (`sum(0..n) (\k. &k pow m) =
        (\p. (p(&n + &1) - p(&0)) / (&m + &1))
        (\x. bernpoly (SUC m) x)`,
    REWRITE_TAC[SUM_OF_POWERS]) in
  let conv_0 = REWR_CONV pth in
  REWR_CONV pth THENC
  RAND_CONV(ABS_CONV(LAND_CONV NUM_SUC_CONV THENC BERNPOLY_CONV)) THENC
  TOP_DEPTH_CONV BETA_CONV THENC
  REAL_POLY_CONV;;

let SOP_NUM_CONV =
  let pth = Miz3_inline.prove
   (`sum(0..n) (\k. &k pow p) = &m ==> nsum(0..n) (\k. k EXP p) = m`,
    ("@binding:100/bernoulli.ml:233:12:__miz3_local_10369:0", {miz|parameter n p m be num;
sum (0..n) (\k. &k pow p) = &m ==> nsum (0..n) (\k. k EXP p) = m by REWRITE_TAC [REAL_OF_NUM_POW; GSYM REAL_OF_NUM_SUM_NUMSEG; REAL_OF_NUM_EQ];
|miz})) in
  let rule_1 = PART_MATCH (lhs o rand) pth in
  fun tm ->
    let th1 = rule_1 tm in
    let th2 = SOP_CONV(lhs(lhand(concl th1))) in
    MATCH_MP th1 th2;;

(* ------------------------------------------------------------------------- *)
(* The example Bernoulli bragged about.                                      *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:100/bernoulli.ml:247:0:__miz3_expression_247_0:0" {miz|(nsum:(num->bool)->(num->num)->num) (0..1000)
(\(k:num). (k:num) EXP 10) =
91409924241424243424241924242500 [1] by ACCEPT_TAC (time SOP_NUM_CONV (parse_term "nsum(0..1000) (\\k. k EXP 10)"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* The general formulas for moderate powers.                                 *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:100/bernoulli.ml:253:0:__miz3_expression_253_0:0" {miz|parameter n be num;
(sum:(num->bool)->(num->real)->real) (0..(n:num))
(\(k:num).
     (real_pow:real->num->real) ((real_of_num:num->real)(k:num)) 0) =
(real_add:real->real->real) ((real_of_num:num->real)(n:num))
((real_of_num:num->real)1) [1] by ACCEPT_TAC (time SOP_CONV (parse_term "sum(0..n) (\\k. &k pow 0)"));
|miz});;
(Miz3_inline.theorem "@binding:100/bernoulli.ml:254:0:__miz3_expression_254_0:0" {miz|parameter n be num;
(sum:(num->bool)->(num->real)->real) (0..(n:num))
(\(k:num).
     (real_pow:real->num->real) ((real_of_num:num->real)(k:num)) 1) =
(real_add:real->real->real)
((real_mul:real->real->real)
 ((real_div:real->real->real) ((real_of_num:num->real)1)
 ((real_of_num:num->real)2))
((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 2))
((real_mul:real->real->real)
 ((real_div:real->real->real) ((real_of_num:num->real)1)
 ((real_of_num:num->real)2))
((real_of_num:num->real)(n:num))) [1] by ACCEPT_TAC (time SOP_CONV (parse_term "sum(0..n) (\\k. &k pow 1)"));
|miz});;
(Miz3_inline.theorem "@binding:100/bernoulli.ml:255:0:__miz3_expression_255_0:0" {miz|parameter n be num;
(sum:(num->bool)->(num->real)->real) (0..(n:num))
(\(k:num).
     (real_pow:real->num->real) ((real_of_num:num->real)(k:num)) 2) =
(real_add:real->real->real)
((real_mul:real->real->real)
 ((real_div:real->real->real) ((real_of_num:num->real)1)
 ((real_of_num:num->real)3))
((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 3))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_of_num:num->real)2))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 2))
((real_mul:real->real->real)
 ((real_div:real->real->real) ((real_of_num:num->real)1)
 ((real_of_num:num->real)6))
((real_of_num:num->real)(n:num)))) [1] by ACCEPT_TAC (time SOP_CONV (parse_term "sum(0..n) (\\k. &k pow 2)"));
|miz});;
(Miz3_inline.theorem "@binding:100/bernoulli.ml:256:0:__miz3_expression_256_0:0" {miz|parameter n be num;
(sum:(num->bool)->(num->real)->real) (0..(n:num))
(\(k:num).
     (real_pow:real->num->real) ((real_of_num:num->real)(k:num)) 3) =
(real_add:real->real->real)
((real_mul:real->real->real)
 ((real_div:real->real->real) ((real_of_num:num->real)1)
 ((real_of_num:num->real)4))
((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 4))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_of_num:num->real)2))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 3))
((real_mul:real->real->real)
 ((real_div:real->real->real) ((real_of_num:num->real)1)
 ((real_of_num:num->real)4))
((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 2))) [1] by ACCEPT_TAC (time SOP_CONV (parse_term "sum(0..n) (\\k. &k pow 3)"));
|miz});;
(Miz3_inline.theorem "@binding:100/bernoulli.ml:257:0:__miz3_expression_257_0:0" {miz|parameter n be num;
(sum:(num->bool)->(num->real)->real) (0..(n:num))
(\(k:num).
     (real_pow:real->num->real) ((real_of_num:num->real)(k:num)) 4) =
(real_add:real->real->real)
((real_mul:real->real->real)
 ((real_div:real->real->real) ((real_of_num:num->real)1)
 ((real_of_num:num->real)5))
((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 5))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_of_num:num->real)2))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 4))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_of_num:num->real)3))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 3))
((real_mul:real->real->real)
 ((real_div:real->real->real)
  ((real_neg:real->real) ((real_of_num:num->real)1))
 ((real_of_num:num->real)30))
((real_of_num:num->real)(n:num))))) [1] by ACCEPT_TAC (time SOP_CONV (parse_term "sum(0..n) (\\k. &k pow 4)"));
|miz});;
(Miz3_inline.theorem "@binding:100/bernoulli.ml:258:0:__miz3_expression_258_0:0" {miz|parameter n be num;
(sum:(num->bool)->(num->real)->real) (0..(n:num))
(\(k:num).
     (real_pow:real->num->real) ((real_of_num:num->real)(k:num)) 5) =
(real_add:real->real->real)
((real_mul:real->real->real)
 ((real_div:real->real->real) ((real_of_num:num->real)1)
 ((real_of_num:num->real)6))
((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 6))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_of_num:num->real)2))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 5))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)5)
  ((real_of_num:num->real)12))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 4))
((real_mul:real->real->real)
 ((real_div:real->real->real)
  ((real_neg:real->real) ((real_of_num:num->real)1))
 ((real_of_num:num->real)12))
((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 2)))) [1] by ACCEPT_TAC (time SOP_CONV (parse_term "sum(0..n) (\\k. &k pow 5)"));
|miz});;
(Miz3_inline.theorem "@binding:100/bernoulli.ml:259:0:__miz3_expression_259_0:0" {miz|parameter n be num;
(sum:(num->bool)->(num->real)->real) (0..(n:num))
(\(k:num).
     (real_pow:real->num->real) ((real_of_num:num->real)(k:num)) 6) =
(real_add:real->real->real)
((real_mul:real->real->real)
 ((real_div:real->real->real) ((real_of_num:num->real)1)
 ((real_of_num:num->real)7))
((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 7))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_of_num:num->real)2))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 6))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_of_num:num->real)2))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 5))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_neg:real->real) ((real_of_num:num->real)1))
  ((real_of_num:num->real)6))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 3))
((real_mul:real->real->real)
 ((real_div:real->real->real) ((real_of_num:num->real)1)
 ((real_of_num:num->real)42))
((real_of_num:num->real)(n:num)))))) [1] by ACCEPT_TAC (time SOP_CONV (parse_term "sum(0..n) (\\k. &k pow 6)"));
|miz});;
(Miz3_inline.theorem "@binding:100/bernoulli.ml:260:0:__miz3_expression_260_0:0" {miz|parameter n be num;
(sum:(num->bool)->(num->real)->real) (0..(n:num))
(\(k:num).
     (real_pow:real->num->real) ((real_of_num:num->real)(k:num)) 7) =
(real_add:real->real->real)
((real_mul:real->real->real)
 ((real_div:real->real->real) ((real_of_num:num->real)1)
 ((real_of_num:num->real)8))
((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 8))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_of_num:num->real)2))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 7))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)7)
  ((real_of_num:num->real)12))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 6))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_neg:real->real) ((real_of_num:num->real)7))
  ((real_of_num:num->real)24))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 4))
((real_mul:real->real->real)
 ((real_div:real->real->real) ((real_of_num:num->real)1)
 ((real_of_num:num->real)12))
((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 2))))) [1] by ACCEPT_TAC (time SOP_CONV (parse_term "sum(0..n) (\\k. &k pow 7)"));
|miz});;
(Miz3_inline.theorem "@binding:100/bernoulli.ml:261:0:__miz3_expression_261_0:0" {miz|parameter n be num;
(sum:(num->bool)->(num->real)->real) (0..(n:num))
(\(k:num).
     (real_pow:real->num->real) ((real_of_num:num->real)(k:num)) 8) =
(real_add:real->real->real)
((real_mul:real->real->real)
 ((real_div:real->real->real) ((real_of_num:num->real)1)
 ((real_of_num:num->real)9))
((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 9))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_of_num:num->real)2))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 8))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)2)
  ((real_of_num:num->real)3))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 7))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_neg:real->real) ((real_of_num:num->real)7))
  ((real_of_num:num->real)15))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 5))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)2)
  ((real_of_num:num->real)9))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 3))
((real_mul:real->real->real)
 ((real_div:real->real->real)
  ((real_neg:real->real) ((real_of_num:num->real)1))
 ((real_of_num:num->real)30))
((real_of_num:num->real)(n:num))))))) [1] by ACCEPT_TAC (time SOP_CONV (parse_term "sum(0..n) (\\k. &k pow 8)"));
|miz});;
(Miz3_inline.theorem "@binding:100/bernoulli.ml:262:0:__miz3_expression_262_0:0" {miz|parameter n be num;
(sum:(num->bool)->(num->real)->real) (0..(n:num))
(\(k:num).
     (real_pow:real->num->real) ((real_of_num:num->real)(k:num)) 9) =
(real_add:real->real->real)
((real_mul:real->real->real)
 ((real_div:real->real->real) ((real_of_num:num->real)1)
 ((real_of_num:num->real)10))
((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 10))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_of_num:num->real)2))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 9))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)3)
  ((real_of_num:num->real)4))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 8))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_neg:real->real) ((real_of_num:num->real)7))
  ((real_of_num:num->real)10))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 6))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_of_num:num->real)2))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 4))
((real_mul:real->real->real)
 ((real_div:real->real->real)
  ((real_neg:real->real) ((real_of_num:num->real)3))
 ((real_of_num:num->real)20))
((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 2)))))) [1] by ACCEPT_TAC (time SOP_CONV (parse_term "sum(0..n) (\\k. &k pow 9)"));
|miz});;
(Miz3_inline.theorem "@binding:100/bernoulli.ml:263:0:__miz3_expression_263_0:0" {miz|parameter n be num;
(sum:(num->bool)->(num->real)->real) (0..(n:num))
(\(k:num).
     (real_pow:real->num->real) ((real_of_num:num->real)(k:num)) 10) =
(real_add:real->real->real)
((real_mul:real->real->real)
 ((real_div:real->real->real) ((real_of_num:num->real)1)
 ((real_of_num:num->real)11))
((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 11))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_of_num:num->real)2))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 10))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)5)
  ((real_of_num:num->real)6))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 9))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_neg:real->real) ((real_of_num:num->real)1))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 7))
((real_add:real->real->real)
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 5)
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_neg:real->real) ((real_of_num:num->real)1))
  ((real_of_num:num->real)2))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 3))
((real_mul:real->real->real)
 ((real_div:real->real->real) ((real_of_num:num->real)5)
 ((real_of_num:num->real)66))
((real_of_num:num->real)(n:num)))))))) [1] by ACCEPT_TAC (time SOP_CONV (parse_term "sum(0..n) (\\k. &k pow 10)"));
|miz});;
(Miz3_inline.theorem "@binding:100/bernoulli.ml:264:0:__miz3_expression_264_0:0" {miz|parameter n be num;
(sum:(num->bool)->(num->real)->real) (0..(n:num))
(\(k:num).
     (real_pow:real->num->real) ((real_of_num:num->real)(k:num)) 11) =
(real_add:real->real->real)
((real_mul:real->real->real)
 ((real_div:real->real->real) ((real_of_num:num->real)1)
 ((real_of_num:num->real)12))
((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 12))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_of_num:num->real)2))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 11))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)11)
  ((real_of_num:num->real)12))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 10))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_neg:real->real) ((real_of_num:num->real)11))
  ((real_of_num:num->real)8))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 8))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)11)
  ((real_of_num:num->real)6))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 6))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_neg:real->real) ((real_of_num:num->real)11))
  ((real_of_num:num->real)8))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 4))
((real_mul:real->real->real)
 ((real_div:real->real->real) ((real_of_num:num->real)5)
 ((real_of_num:num->real)12))
((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 2))))))) [1] by ACCEPT_TAC (time SOP_CONV (parse_term "sum(0..n) (\\k. &k pow 11)"));
|miz});;
(Miz3_inline.theorem "@binding:100/bernoulli.ml:265:0:__miz3_expression_265_0:0" {miz|parameter n be num;
(sum:(num->bool)->(num->real)->real) (0..(n:num))
(\(k:num).
     (real_pow:real->num->real) ((real_of_num:num->real)(k:num)) 12) =
(real_add:real->real->real)
((real_mul:real->real->real)
 ((real_div:real->real->real) ((real_of_num:num->real)1)
 ((real_of_num:num->real)13))
((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 13))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_of_num:num->real)2))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 12))
((real_add:real->real->real)
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 11)
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_neg:real->real) ((real_of_num:num->real)11))
  ((real_of_num:num->real)6))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 9))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)22)
  ((real_of_num:num->real)7))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 7))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_neg:real->real) ((real_of_num:num->real)33))
  ((real_of_num:num->real)10))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 5))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)5)
  ((real_of_num:num->real)3))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 3))
((real_mul:real->real->real)
 ((real_div:real->real->real)
  ((real_neg:real->real) ((real_of_num:num->real)691))
 ((real_of_num:num->real)2730))
((real_of_num:num->real)(n:num))))))))) [1] by ACCEPT_TAC (time SOP_CONV (parse_term "sum(0..n) (\\k. &k pow 12)"));
|miz});;
(Miz3_inline.theorem "@binding:100/bernoulli.ml:266:0:__miz3_expression_266_0:0" {miz|parameter n be num;
(sum:(num->bool)->(num->real)->real) (0..(n:num))
(\(k:num).
     (real_pow:real->num->real) ((real_of_num:num->real)(k:num)) 13) =
(real_add:real->real->real)
((real_mul:real->real->real)
 ((real_div:real->real->real) ((real_of_num:num->real)1)
 ((real_of_num:num->real)14))
((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 14))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_of_num:num->real)2))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 13))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)13)
  ((real_of_num:num->real)12))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 12))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_neg:real->real) ((real_of_num:num->real)143))
  ((real_of_num:num->real)60))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 10))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)143)
  ((real_of_num:num->real)28))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 8))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_neg:real->real) ((real_of_num:num->real)143))
  ((real_of_num:num->real)20))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 6))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)65)
  ((real_of_num:num->real)12))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 4))
((real_mul:real->real->real)
 ((real_div:real->real->real)
  ((real_neg:real->real) ((real_of_num:num->real)691))
 ((real_of_num:num->real)420))
((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 2)))))))) [1] by ACCEPT_TAC (time SOP_CONV (parse_term "sum(0..n) (\\k. &k pow 13)"));
|miz});;
(Miz3_inline.theorem "@binding:100/bernoulli.ml:267:0:__miz3_expression_267_0:0" {miz|parameter n be num;
(sum:(num->bool)->(num->real)->real) (0..(n:num))
(\(k:num).
     (real_pow:real->num->real) ((real_of_num:num->real)(k:num)) 14) =
(real_add:real->real->real)
((real_mul:real->real->real)
 ((real_div:real->real->real) ((real_of_num:num->real)1)
 ((real_of_num:num->real)15))
((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 15))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_of_num:num->real)2))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 14))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)7)
  ((real_of_num:num->real)6))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 13))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_neg:real->real) ((real_of_num:num->real)91))
  ((real_of_num:num->real)30))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 11))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)143)
  ((real_of_num:num->real)18))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 9))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_neg:real->real) ((real_of_num:num->real)143))
  ((real_of_num:num->real)10))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 7))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)91)
  ((real_of_num:num->real)6))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 5))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_neg:real->real) ((real_of_num:num->real)691))
  ((real_of_num:num->real)90))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 3))
((real_mul:real->real->real)
 ((real_div:real->real->real) ((real_of_num:num->real)7)
 ((real_of_num:num->real)6))
((real_of_num:num->real)(n:num)))))))))) [1] by ACCEPT_TAC (time SOP_CONV (parse_term "sum(0..n) (\\k. &k pow 14)"));
|miz});;
(Miz3_inline.theorem "@binding:100/bernoulli.ml:268:0:__miz3_expression_268_0:0" {miz|parameter n be num;
(sum:(num->bool)->(num->real)->real) (0..(n:num))
(\(k:num).
     (real_pow:real->num->real) ((real_of_num:num->real)(k:num)) 15) =
(real_add:real->real->real)
((real_mul:real->real->real)
 ((real_div:real->real->real) ((real_of_num:num->real)1)
 ((real_of_num:num->real)16))
((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 16))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_of_num:num->real)2))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 15))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)5)
  ((real_of_num:num->real)4))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 14))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_neg:real->real) ((real_of_num:num->real)91))
  ((real_of_num:num->real)24))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 12))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)143)
  ((real_of_num:num->real)12))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 10))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_neg:real->real) ((real_of_num:num->real)429))
  ((real_of_num:num->real)16))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 8))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)455)
  ((real_of_num:num->real)12))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 6))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_neg:real->real) ((real_of_num:num->real)691))
  ((real_of_num:num->real)24))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 4))
((real_mul:real->real->real)
 ((real_div:real->real->real) ((real_of_num:num->real)35)
 ((real_of_num:num->real)4))
((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 2))))))))) [1] by ACCEPT_TAC (time SOP_CONV (parse_term "sum(0..n) (\\k. &k pow 15)"));
|miz});;
(Miz3_inline.theorem "@binding:100/bernoulli.ml:269:0:__miz3_expression_269_0:0" {miz|parameter n be num;
(sum:(num->bool)->(num->real)->real) (0..(n:num))
(\(k:num).
     (real_pow:real->num->real) ((real_of_num:num->real)(k:num)) 16) =
(real_add:real->real->real)
((real_mul:real->real->real)
 ((real_div:real->real->real) ((real_of_num:num->real)1)
 ((real_of_num:num->real)17))
((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 17))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_of_num:num->real)2))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 16))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)4)
  ((real_of_num:num->real)3))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 15))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_neg:real->real) ((real_of_num:num->real)14))
  ((real_of_num:num->real)3))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 13))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)52)
  ((real_of_num:num->real)3))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 11))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_neg:real->real) ((real_of_num:num->real)143))
  ((real_of_num:num->real)3))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 9))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)260)
  ((real_of_num:num->real)3))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 7))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_neg:real->real) ((real_of_num:num->real)1382))
  ((real_of_num:num->real)15))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 5))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)140)
  ((real_of_num:num->real)3))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 3))
((real_mul:real->real->real)
 ((real_div:real->real->real)
  ((real_neg:real->real) ((real_of_num:num->real)3617))
 ((real_of_num:num->real)510))
((real_of_num:num->real)(n:num))))))))))) [1] by ACCEPT_TAC (time SOP_CONV (parse_term "sum(0..n) (\\k. &k pow 16)"));
|miz});;
(Miz3_inline.theorem "@binding:100/bernoulli.ml:270:0:__miz3_expression_270_0:0" {miz|parameter n be num;
(sum:(num->bool)->(num->real)->real) (0..(n:num))
(\(k:num).
     (real_pow:real->num->real) ((real_of_num:num->real)(k:num)) 17) =
(real_add:real->real->real)
((real_mul:real->real->real)
 ((real_div:real->real->real) ((real_of_num:num->real)1)
 ((real_of_num:num->real)18))
((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 18))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_of_num:num->real)2))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 17))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)17)
  ((real_of_num:num->real)12))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 16))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_neg:real->real) ((real_of_num:num->real)17))
  ((real_of_num:num->real)3))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 14))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)221)
  ((real_of_num:num->real)9))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 12))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_neg:real->real) ((real_of_num:num->real)2431))
  ((real_of_num:num->real)30))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 10))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)1105)
  ((real_of_num:num->real)6))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 8))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_neg:real->real) ((real_of_num:num->real)11747))
  ((real_of_num:num->real)45))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 6))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)595)
  ((real_of_num:num->real)3))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 4))
((real_mul:real->real->real)
 ((real_div:real->real->real)
  ((real_neg:real->real) ((real_of_num:num->real)3617))
 ((real_of_num:num->real)60))
((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 2)))))))))) [1] by ACCEPT_TAC (time SOP_CONV (parse_term "sum(0..n) (\\k. &k pow 17)"));
|miz});;
(Miz3_inline.theorem "@binding:100/bernoulli.ml:271:0:__miz3_expression_271_0:0" {miz|parameter n be num;
(sum:(num->bool)->(num->real)->real) (0..(n:num))
(\(k:num).
     (real_pow:real->num->real) ((real_of_num:num->real)(k:num)) 18) =
(real_add:real->real->real)
((real_mul:real->real->real)
 ((real_div:real->real->real) ((real_of_num:num->real)1)
 ((real_of_num:num->real)19))
((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 19))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_of_num:num->real)2))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 18))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)3)
  ((real_of_num:num->real)2))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 17))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_neg:real->real) ((real_of_num:num->real)34))
  ((real_of_num:num->real)5))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 15))
((real_add:real->real->real)
 ((real_mul:real->real->real) ((real_of_num:num->real)34)
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 13))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_neg:real->real) ((real_of_num:num->real)663))
  ((real_of_num:num->real)5))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 11))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)1105)
  ((real_of_num:num->real)3))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 9))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_neg:real->real) ((real_of_num:num->real)23494))
  ((real_of_num:num->real)35))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 7))
((real_add:real->real->real)
 ((real_mul:real->real->real) ((real_of_num:num->real)714)
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 5))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_neg:real->real) ((real_of_num:num->real)3617))
  ((real_of_num:num->real)10))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 3))
((real_mul:real->real->real)
 ((real_div:real->real->real) ((real_of_num:num->real)43867)
 ((real_of_num:num->real)798))
((real_of_num:num->real)(n:num)))))))))))) [1] by ACCEPT_TAC (time SOP_CONV (parse_term "sum(0..n) (\\k. &k pow 18)"));
|miz});;
(Miz3_inline.theorem "@binding:100/bernoulli.ml:272:0:__miz3_expression_272_0:0" {miz|parameter n be num;
(sum:(num->bool)->(num->real)->real) (0..(n:num))
(\(k:num).
     (real_pow:real->num->real) ((real_of_num:num->real)(k:num)) 19) =
(real_add:real->real->real)
((real_mul:real->real->real)
 ((real_div:real->real->real) ((real_of_num:num->real)1)
 ((real_of_num:num->real)20))
((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 20))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_of_num:num->real)2))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 19))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)19)
  ((real_of_num:num->real)12))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 18))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_neg:real->real) ((real_of_num:num->real)323))
  ((real_of_num:num->real)40))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 16))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)323)
  ((real_of_num:num->real)7))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 14))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_neg:real->real) ((real_of_num:num->real)4199))
  ((real_of_num:num->real)20))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 12))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)4199)
  ((real_of_num:num->real)6))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 10))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_neg:real->real) ((real_of_num:num->real)223193))
  ((real_of_num:num->real)140))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 8))
((real_add:real->real->real)
 ((real_mul:real->real->real) ((real_of_num:num->real)2261)
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 6))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_neg:real->real) ((real_of_num:num->real)68723))
  ((real_of_num:num->real)40))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 4))
((real_mul:real->real->real)
 ((real_div:real->real->real) ((real_of_num:num->real)43867)
 ((real_of_num:num->real)84))
((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 2))))))))))) [1] by ACCEPT_TAC (time SOP_CONV (parse_term "sum(0..n) (\\k. &k pow 19)"));
|miz});;
(Miz3_inline.theorem "@binding:100/bernoulli.ml:273:0:__miz3_expression_273_0:0" {miz|parameter n be num;
(sum:(num->bool)->(num->real)->real) (0..(n:num))
(\(k:num).
     (real_pow:real->num->real) ((real_of_num:num->real)(k:num)) 20) =
(real_add:real->real->real)
((real_mul:real->real->real)
 ((real_div:real->real->real) ((real_of_num:num->real)1)
 ((real_of_num:num->real)21))
((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 21))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_of_num:num->real)2))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 20))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)5)
  ((real_of_num:num->real)3))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 19))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_neg:real->real) ((real_of_num:num->real)19))
  ((real_of_num:num->real)2))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 17))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)1292)
  ((real_of_num:num->real)21))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 15))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_neg:real->real) ((real_of_num:num->real)323))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 13))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)41990)
  ((real_of_num:num->real)33))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 11))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_neg:real->real) ((real_of_num:num->real)223193))
  ((real_of_num:num->real)63))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 9))
((real_add:real->real->real)
 ((real_mul:real->real->real) ((real_of_num:num->real)6460)
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 7))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_neg:real->real) ((real_of_num:num->real)68723))
  ((real_of_num:num->real)10))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 5))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)219335)
  ((real_of_num:num->real)63))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 3))
((real_mul:real->real->real)
 ((real_div:real->real->real)
  ((real_neg:real->real) ((real_of_num:num->real)174611))
 ((real_of_num:num->real)330))
((real_of_num:num->real)(n:num))))))))))))) [1] by ACCEPT_TAC (time SOP_CONV (parse_term "sum(0..n) (\\k. &k pow 20)"));
|miz});;
(Miz3_inline.theorem "@binding:100/bernoulli.ml:274:0:__miz3_expression_274_0:0" {miz|parameter n be num;
(sum:(num->bool)->(num->real)->real) (0..(n:num))
(\(k:num).
     (real_pow:real->num->real) ((real_of_num:num->real)(k:num)) 21) =
(real_add:real->real->real)
((real_mul:real->real->real)
 ((real_div:real->real->real) ((real_of_num:num->real)1)
 ((real_of_num:num->real)22))
((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 22))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_of_num:num->real)2))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 21))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)7)
  ((real_of_num:num->real)4))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 20))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_neg:real->real) ((real_of_num:num->real)133))
  ((real_of_num:num->real)12))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 18))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)323)
  ((real_of_num:num->real)4))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 16))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_neg:real->real) ((real_of_num:num->real)969))
  ((real_of_num:num->real)2))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 14))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)146965)
  ((real_of_num:num->real)66))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 12))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_neg:real->real) ((real_of_num:num->real)223193))
  ((real_of_num:num->real)30))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 10))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)33915)
  ((real_of_num:num->real)2))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 8))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real)
   ((real_neg:real->real) ((real_of_num:num->real)481061))
  ((real_of_num:num->real)20))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 6))
((real_add:real->real->real)
 ((real_mul:real->real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)219335)
  ((real_of_num:num->real)12))
 ((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 4))
((real_mul:real->real->real)
 ((real_div:real->real->real)
  ((real_neg:real->real) ((real_of_num:num->real)1222277))
 ((real_of_num:num->real)220))
((real_pow:real->num->real) ((real_of_num:num->real)(n:num)) 2)))))))))))) [1] by ACCEPT_TAC (time SOP_CONV (parse_term "sum(0..n) (\\k. &k pow 21)"));
|miz});;

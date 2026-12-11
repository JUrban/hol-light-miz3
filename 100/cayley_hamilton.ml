(* ========================================================================= *)
(* The Cayley-Hamilton theorem (for real matrices).                          *)
(* ========================================================================= *)

needs "Multivariate/complexes.ml";;
needs "Multivariate/msum.ml";;

(* ------------------------------------------------------------------------- *)
(* Powers of a square matrix (mpow).                                         *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("mpow",(24,"left"));;

let mpow = define
  `(!A:real^N^N. A mpow 0 = (mat 1 :real^N^N)) /\
   (!A:real^N^N n. A mpow (SUC n) = A ** A mpow n)`;;

let MPOW_ADD = Miz3_inline.prove
 (`!A:real^N^N m n. A mpow (m + n) = A mpow m ** A mpow n`,
  ("@binding:100/cayley_hamilton.ml:18:4:MPOW_ADD:0", {miz|!(A:real^N^N) m n. (A mpow (m + n) = A mpow m ** A mpow n)
proof
  let A be real^N^N;
  forall n. A mpow (0 + n) = A mpow 0 ** A mpow n [base] by ASM_REWRITE_TAC [ADD_CLAUSES; mpow; MATRIX_MUL_LID];
  now [step]
    let m be num;
    assume forall n. A mpow (m + n) = A mpow m ** A mpow n [hyp];
    thus forall n. A mpow (SUC m + n) = A mpow SUC m ** A mpow n by (ASM_REWRITE_TAC [ADD_CLAUSES; mpow; MATRIX_MUL_LID] THEN REWRITE_TAC [MATRIX_MUL_ASSOC]), hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let MPOW_1 = Miz3_inline.prove
 (`!A:real^N^N. A mpow 1 = A`,
  ("@binding:100/cayley_hamilton.ml:24:4:MPOW_1:0", {miz|!(A:real^N^N). (A mpow 1 = A) by (REWRITE_TAC [num_CONV `1`; mpow] THEN REWRITE_TAC [SYM (num_CONV `1`); MATRIX_MUL_RID]);
|miz}));;

let MPOW_SUC = Miz3_inline.prove
 (`!A:real^N^N n. A mpow (SUC n) = A mpow n ** A`,
  ("@binding:100/cayley_hamilton.ml:29:4:MPOW_SUC:0", {miz|!(A:real^N^N) n. (A mpow SUC n = A mpow n ** A) by REWRITE_TAC [ADD1; MPOW_ADD; MPOW_1];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The main lemma underlying the proof.                                      *)
(* ------------------------------------------------------------------------- *)

let MATRIC_POLYFUN_EQ_0 = Miz3_inline.prove
 (`!n A:num->real^N^M.
        (!x. msum(0..n) (\i. x pow i %% A i) = mat 0) <=>
        (!i. i IN 0..n ==> A i = mat 0)`,
  ("@binding:100/cayley_hamilton.ml:37:4:MATRIC_POLYFUN_EQ_0:0", {miz|!n (A:num->real^N^M). ((forall x. msum (0..n) (\i. x pow i %% A i) = mat 0) <=>
(forall i. i IN 0..n ==> A i = mat 0))
proof
  forall n (A :num->real^N^M).
      (forall i.
           1 <= i /\ i <= dimindex (:M)
           ==> (forall i'.
                    1 <= i' /\ i' <= dimindex (:N)
                    ==> (forall x.
                             sum (0..n)
                             (\x'. (A :num->real^N^M) x'$i$i' * x pow x') =
                             &0))) <=>
      (forall i.
           i IN 0..n
           ==> (forall i'.
                    1 <= i' /\ i' <= dimindex (:M)
                    ==> (forall i''.
                             1 <= i'' /\ i'' <= dimindex (:N)
                             ==> (A :num->real^N^M) i$i'$i'' = &0))) [sufficient2] by (REWRITE_TAC [REAL_POLYFUN_EQ_0] THEN MESON_TAC []);
  forall n (A :num->real^N^M).
      (forall x i.
           1 <= i /\ i <= dimindex (:M)
           ==> (forall i'.
                    1 <= i' /\ i' <= dimindex (:N)
                    ==> sum (0..n)
                        (\x'. (A :num->real^N^M) x'$i$i' * x pow x') =
                        &0)) <=>
      (forall i.
           i IN 0..n
           ==> (forall i'.
                    1 <= i' /\ i' <= dimindex (:M)
                    ==> (forall i''.
                             1 <= i'' /\ i'' <= dimindex (:N)
                             ==> (A :num->real^N^M) i$i'$i'' = &0))) [sufficient] by REWRITE_TAC
    [MESON []
       `(!x i. P i ==> !j. Q j ==> R x i j) <=>
      (!i. P i ==> !j. Q j ==> !x. R x i j)`], sufficient2;
qed by SIMP_TAC
  [CART_EQ;
  MSUM_COMPONENT;
  MAT_COMPONENT;
  LAMBDA_BETA;
  FINITE_NUMSEG;
  COND_ID;
  ONCE_REWRITE_RULE [REAL_MUL_SYM] MATRIX_CMUL_COMPONENT], sufficient;
|miz}));;

let MATRIC_POLY_LEMMA = Miz3_inline.prove
 (`!(A:real^N^N) B (C:real^N^N) n.
        (!x. msum (0..n) (\i. (x pow i) %% B i) ** (A - x %% mat 1) = C)
        ==> C = mat 0`,
  ("@binding:100/cayley_hamilton.ml:49:4:MATRIC_POLY_LEMMA:0", {miz|!(A:real^N^N) (B:num->real^N^N) (C:real^N^N) (n:num).
    (!(x:real).
         (matrix_mul:real^N^N->real^N^N->real^N^N)
         ((msum:(num->bool)->(num->real^N^N)->real^N^N) (0..(n:num))
         (\(i:num).
              (real_pow:real->num->real) (x:real) (i:num) %%
              (B:num->real^N^N) (i:num)))
         ((matrix_sub:real^N^N->real^N^N->real^N^N) (A:real^N^N)
         ((x:real) %% (mat:num->real^N^N) 1)) =
         (C:real^N^N))
    ==> (C:real^N^N) = (mat:num->real^N^N) 0 [1]
proof
  !(A:real^N^N) (C:real^N^N) (n:num) (B:num->real^N^N).
      (!(x:real).
           (matrix_sub:real^N^N->real^N^N->real^N^N)
           ((msum:(num->bool)->(num->real^N^N)->real^N^N) (0..(n:num))
           (\(i:num).
                (real_pow:real->num->real) (x:real) (i:num) %%
                (matrix_mul:real^N^N->real^N^N->real^N^N)
                ((B:num->real^N^N) (i:num))
                (A:real^N^N)))
           ((msum:(num->bool)->(num->real^N^N)->real^N^N) (0..(n:num))
           (\(i:num).
                (real_pow:real->num->real) (x:real)
                ((SUC:num->num) (i:num)) %%
                (matrix_mul:real^N^N->real^N^N->real^N^N)
                ((B:num->real^N^N) (i:num))
                ((mat:num->real^N^N) 1))) =
           (C:real^N^N))
      ==> (C:real^N^N) = (mat:num->real^N^N) 0 [2]
  proof
    let A C be real^N^N;
    let n be num;
    let B be num->real^N^N;
    assume !(x:real).
               (matrix_sub:real^N^N->real^N^N->real^N^N)
               ((msum:(num->bool)->(num->real^N^N)->real^N^N)
                (0..(n:num))
               (\(i:num).
                    (real_pow:real->num->real) (x:real) (i:num) %%
                    (matrix_mul:real^N^N->real^N^N->real^N^N)
                    ((B:num->real^N^N) (i:num))
                    (A:real^N^N)))
               ((msum:(num->bool)->(num->real^N^N)->real^N^N)
                (0..(n:num))
               (\(i:num).
                    (real_pow:real->num->real) (x:real)
                    ((SUC:num->num) (i:num)) %%
                    (matrix_mul:real^N^N->real^N^N->real^N^N)
                    ((B:num->real^N^N) (i:num))
                    ((mat:num->real^N^N) 1))) =
               (C:real^N^N) [3];
    !(x:real).
    (matrix_add:real^N^N->real^N^N->real^N^N)
    ((msum:(num->bool)->(num->real^N^N)->real^N^N) (0..(n:num))
    (\(i:num).
    (real_pow:real->num->real) (x:real) ((i:num) + 1) %%
    (matrix_mul:real^N^N->real^N^N->real^N^N)
    ((B:num->real^N^N) (i:num))
    ((mat:num->real^N^N) (0 + 1))))
    ((matrix_neg:real^N^N->real^N^N)
    ((msum:(num->bool)->(num->real^N^N)->real^N^N) (0..(n:num))
    (\(i:num).
    (real_pow:real->num->real) (x:real) ((i:num) + 1) %%
    (matrix_mul:real^N^N->real^N^N->real^N^N)
    ((B:num->real^N^N) (((i:num) + 1) - (0 + 1)))
    ((mat:num->real^N^N) (0 + 1))))) =
    (mat:num->real^N^N) 0 [4]
      from REWRITE_TAC [ADD_CLAUSES; ADD_SUB; MATRIX_ADD_RNEG];
    !(x:real).
    (matrix_add:real^N^N->real^N^N->real^N^N)
    ((msum:(num->bool)->(num->real^N^N)->real^N^N) (0..(n:num))
    (\(i:num).
    (real_pow:real->num->real) (x:real) ((SUC:num->num) (i:num)) %%
    (matrix_mul:real^N^N->real^N^N->real^N^N)
    ((B:num->real^N^N) (i:num))
    ((mat:num->real^N^N) ((SUC:num->num) 0))))
    ((matrix_neg:real^N^N->real^N^N)
    ((msum:(num->bool)->(num->real^N^N)->real^N^N)
    ((SUC:num->num) 0..(SUC:num->num) (n:num))
    (\(i:num).
    (real_pow:real->num->real) (x:real) (i:num) %%
    (matrix_mul:real^N^N->real^N^N->real^N^N)
    ((B:num->real^N^N) ((i:num) - (SUC:num->num) 0))
    ((mat:num->real^N^N) ((SUC:num->num) 0))))) =
    (mat:num->real^N^N) 0 [5]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ADD1; MSUM_OFFSET]),4;
    !(x:real).
    (matrix_add:real^N^N->real^N^N->real^N^N)
    ((msum:(num->bool)->(num->real^N^N)->real^N^N) (0..(n:num))
    (\(i:num).
    (real_pow:real->num->real) (x:real) ((SUC:num->num) (i:num)) %%
    (matrix_mul:real^N^N->real^N^N->real^N^N)
    ((B:num->real^N^N) (i:num))
    ((mat:num->real^N^N) 1)))
    ((matrix_neg:real^N^N->real^N^N)
    ((msum:(num->bool)->(num->real^N^N)->real^N^N)
    (1..(SUC:num->num) (n:num))
    (\(i:num).
    (real_pow:real->num->real) (x:real) (i:num) %%
    (matrix_mul:real^N^N->real^N^N->real^N^N)
    ((B:num->real^N^N) ((i:num) - 1))
    ((mat:num->real^N^N) 1)))) =
    (mat:num->real^N^N) 0 [6]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [num_CONV (parse_term "1")]),5;
    !(x:real).
    (matrix_add:real^N^N->real^N^N->real^N^N)
    ((matrix_add:real^N^N->real^N^N->real^N^N)
    ((matrix_neg:real^N^N->real^N^N)
    ((msum:(num->bool)->(num->real^N^N)->real^N^N) (0..(n:num))
    (\(i:num).
    (real_pow:real->num->real) (x:real) (i:num) %%
    (matrix_mul:real^N^N->real^N^N->real^N^N)
    ((B:num->real^N^N) (i:num))
    (A:real^N^N))))
    ((msum:(num->bool)->(num->real^N^N)->real^N^N) (0..(n:num))
    (\(i:num).
    (real_pow:real->num->real) (x:real) (i:num) %%
    (matrix_mul:real^N^N->real^N^N->real^N^N)
    ((B:num->real^N^N) (i:num))
    (A:real^N^N))))
    ((matrix_add:real^N^N->real^N^N->real^N^N)
    ((msum:(num->bool)->(num->real^N^N)->real^N^N) (0..(n:num))
    (\(i:num).
    (real_pow:real->num->real) (x:real) ((SUC:num->num) (i:num)) %%
    (matrix_mul:real^N^N->real^N^N->real^N^N)
    ((B:num->real^N^N) (i:num))
    ((mat:num->real^N^N) 1)))
    ((matrix_neg:real^N^N->real^N^N)
    ((msum:(num->bool)->(num->real^N^N)->real^N^N)
    (1..(SUC:num->num) (n:num))
    (\(i:num).
    (real_pow:real->num->real) (x:real) (i:num) %%
    (matrix_mul:real^N^N->real^N^N->real^N^N)
    ((B:num->real^N^N) ((i:num) - 1))
    ((mat:num->real^N^N) 1))))) =
    (mat:num->real^N^N) 0 [7]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MATRIX_ADD_LNEG; MATRIX_ADD_LID]),6;
    !(x:real).
    (matrix_sub:real^N^N->real^N^N->real^N^N)
    ((matrix_add:real^N^N->real^N^N->real^N^N)
    ((matrix_sub:real^N^N->real^N^N->real^N^N)
    ((msum:(num->bool)->(num->real^N^N)->real^N^N) (0..(n:num))
    (\(i:num).
     (real_pow:real->num->real) (x:real) ((SUC:num->num) (i:num)) %%
     (matrix_mul:real^N^N->real^N^N->real^N^N)
     ((B:num->real^N^N) (i:num))
     ((mat:num->real^N^N) 1)))
    ((msum:(num->bool)->(num->real^N^N)->real^N^N) (0..(n:num))
    (\(i:num).
    (real_pow:real->num->real) (x:real) (i:num) %%
    (matrix_mul:real^N^N->real^N^N->real^N^N)
    ((B:num->real^N^N) (i:num))
    (A:real^N^N))))
    ((msum:(num->bool)->(num->real^N^N)->real^N^N) (0..(n:num))
    (\(i:num).
    (real_pow:real->num->real) (x:real) (i:num) %%
    (matrix_mul:real^N^N->real^N^N->real^N^N)
    ((B:num->real^N^N) (i:num))
    (A:real^N^N))))
    ((msum:(num->bool)->(num->real^N^N)->real^N^N)
    (1..(SUC:num->num) (n:num))
    (\(i:num).
    (real_pow:real->num->real) (x:real) (i:num) %%
    (matrix_mul:real^N^N->real^N^N->real^N^N)
    ((B:num->real^N^N) ((i:num) - 1))
    ((mat:num->real^N^N) 1))) =
    (mat:num->real^N^N) 0 [8]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [MATRIX_SUB;
  AC MATRIX_ADD_AC
    (parse_term "(((A:real^N^N) + --B) + B) + C = (--B + B) + A + C")]),7;
    !(x:real).
    (matrix_sub:real^N^N->real^N^N->real^N^N)
    ((matrix_add:real^N^N->real^N^N->real^N^N)
    ((matrix_neg:real^N^N->real^N^N)
    ((matrix_sub:real^N^N->real^N^N->real^N^N)
    ((msum:(num->bool)->(num->real^N^N)->real^N^N) (0..(n:num))
    (\(i:num).
     (real_pow:real->num->real) (x:real) (i:num) %%
     (matrix_mul:real^N^N->real^N^N->real^N^N)
     ((B:num->real^N^N) (i:num))
     (A:real^N^N)))
    ((msum:(num->bool)->(num->real^N^N)->real^N^N) (0..(n:num))
    (\(i:num).
    (real_pow:real->num->real) (x:real) ((SUC:num->num) (i:num)) %%
    (matrix_mul:real^N^N->real^N^N->real^N^N)
    ((B:num->real^N^N) (i:num))
    ((mat:num->real^N^N) 1)))))
    ((msum:(num->bool)->(num->real^N^N)->real^N^N) (0..(n:num))
    (\(i:num).
    (real_pow:real->num->real) (x:real) (i:num) %%
    (matrix_mul:real^N^N->real^N^N->real^N^N)
    ((B:num->real^N^N) (i:num))
    (A:real^N^N))))
    ((msum:(num->bool)->(num->real^N^N)->real^N^N)
    (1..(SUC:num->num) (n:num))
    (\(i:num).
    (real_pow:real->num->real) (x:real) (i:num) %%
    (matrix_mul:real^N^N->real^N^N->real^N^N)
    ((B:num->real^N^N) ((i:num) - 1))
    ((mat:num->real^N^N) 1))) =
    (mat:num->real^N^N) 0 [9]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MATRIX_NEG_SUB]),8;
    !(x:real).
    (matrix_sub:real^N^N->real^N^N->real^N^N)
    ((matrix_add:real^N^N->real^N^N->real^N^N)
    ((matrix_neg:real^N^N->real^N^N) (C:real^N^N))
    ((msum:(num->bool)->(num->real^N^N)->real^N^N) (0..(n:num))
    (\(i:num).
    (real_pow:real->num->real) (x:real) (i:num) %%
    (matrix_mul:real^N^N->real^N^N->real^N^N)
    ((B:num->real^N^N) (i:num))
    (A:real^N^N))))
    ((msum:(num->bool)->(num->real^N^N)->real^N^N)
    (1..(SUC:num->num) (n:num))
    (\(i:num).
    (real_pow:real->num->real) (x:real) (i:num) %%
    (matrix_mul:real^N^N->real^N^N->real^N^N)
    ((B:num->real^N^N) ((i:num) - 1))
    ((mat:num->real^N^N) 1))) =
    (mat:num->real^N^N) 0 [10]
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM (fun th -> GEN_REWRITE_TAC ONCE_DEPTH_CONV [GSYM th])),3,9;
    !(x:real).
    (matrix_sub:real^N^N->real^N^N->real^N^N)
    ((matrix_add:real^N^N->real^N^N->real^N^N)
    ((real_of_num:num->real)1 %%
    (matrix_neg:real^N^N->real^N^N) (C:real^N^N))
    ((msum:(num->bool)->(num->real^N^N)->real^N^N) (0..(n:num))
    (\(i:num).
    (real_pow:real->num->real) (x:real) (i:num) %%
    (matrix_mul:real^N^N->real^N^N->real^N^N)
    ((B:num->real^N^N) (i:num))
    (A:real^N^N))))
    ((msum:(num->bool)->(num->real^N^N)->real^N^N)
    (1..(SUC:num->num) (n:num))
    (\(i:num).
    (real_pow:real->num->real) (x:real) (i:num) %%
    (matrix_mul:real^N^N->real^N^N->real^N^N)
    ((B:num->real^N^N) ((i:num) - 1))
    ((mat:num->real^N^N) 1))) =
    (mat:num->real^N^N) 0 [11]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MATRIX_CMUL_LID]),3,10;
    !(x:real).
    (matrix_sub:real^N^N->real^N^N->real^N^N)
    ((matrix_add:real^N^N->real^N^N->real^N^N)
    ((msum:(num->bool)->(num->real^N^N)->real^N^N) {(i:num) | (i:num) = 0}
    (\(i:num).
    (real_pow:real->num->real) (x:real) (i:num) %%
    (matrix_neg:real^N^N->real^N^N) (C:real^N^N)))
    ((msum:(num->bool)->(num->real^N^N)->real^N^N)
    {(i:num) | 0 <= (i:num) /\ (i:num) <= (n:num)}
    (\(i:num).
    (real_pow:real->num->real) (x:real) (i:num) %%
    (matrix_mul:real^N^N->real^N^N->real^N^N)
    ((B:num->real^N^N) (i:num))
    (A:real^N^N))))
    ((msum:(num->bool)->(num->real^N^N)->real^N^N)
    {(i:num) | 1 <= (i:num) /\ (i:num) <= (SUC:num->num) (n:num)}
    (\(i:num).
    (real_pow:real->num->real) (x:real) (i:num) %%
    (matrix_mul:real^N^N->real^N^N->real^N^N)
    ((B:num->real^N^N) ((i:num) - 1))
    ((mat:num->real^N^N) 1))) =
    (mat:num->real^N^N) 0 [12]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [SING_GSPEC; GSYM numseg; MSUM_SING; real_pow]),3,11;
    !(x:real).
    (matrix_sub:real^N^N->real^N^N->real^N^N)
    ((matrix_add:real^N^N->real^N^N->real^N^N)
    ((msum:(num->bool)->(num->real^N^N)->real^N^N)
    {(i:num) | (0 <= (i:num) /\ (i:num) <= (SUC:num->num) (n:num)) /\
           (i:num) = 0}
    (\(i:num).
    (real_pow:real->num->real) (x:real) (i:num) %%
    (matrix_neg:real^N^N->real^N^N) (C:real^N^N)))
    ((msum:(num->bool)->(num->real^N^N)->real^N^N)
    {(i:num) | (0 <= (i:num) /\ (i:num) <= (SUC:num->num) (n:num)) /\
          (i:num) <= (n:num)}
    (\(i:num).
    (real_pow:real->num->real) (x:real) (i:num) %%
    (matrix_mul:real^N^N->real^N^N->real^N^N)
    ((B:num->real^N^N) (i:num))
    (A:real^N^N))))
    ((msum:(num->bool)->(num->real^N^N)->real^N^N)
    {(i:num) | (0 <= (i:num) /\ (i:num) <= (SUC:num->num) (n:num)) /\
          ~((i:num) = 0)}
    (\(i:num).
    (real_pow:real->num->real) (x:real) (i:num) %%
    (matrix_mul:real^N^N->real^N^N->real^N^N)
    ((B:num->real^N^N) ((i:num) - 1))
    ((mat:num->real^N^N) 1))) =
    (mat:num->real^N^N) 0 [13]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [ARITH_RULE (parse_term "(0 <= i /\\ i <= SUC n) /\\ i = 0 <=> i = 0");
  ARITH_RULE
    (parse_term "(0 <= i /\\ i <= SUC n) /\\ i <= n <=> 0 <= i /\\ i <= n");
  ARITH_RULE
    (parse_term
       "(0 <= i /\\ i <= SUC n) /\\ ~(i = 0) <=>\n                  1 <= i /\\ i <= SUC n")]),3,12;
    !(x:real).
    (matrix_sub:real^N^N->real^N^N->real^N^N)
    ((matrix_add:real^N^N->real^N^N->real^N^N)
    ((msum:(num->bool)->(num->real^N^N)->real^N^N)
    (0..(SUC:num->num) (n:num))
    (\(i:num).
    if (i:num) = 0
     then (real_pow:real->num->real) (x:real) (i:num) %%
         (matrix_neg:real^N^N->real^N^N) (C:real^N^N)
     else (mat:num->real^N^N) 0))
    ((msum:(num->bool)->(num->real^N^N)->real^N^N)
    (0..(SUC:num->num) (n:num))
    (\(i:num).
    if (i:num) <= (n:num)
     then (real_pow:real->num->real) (x:real) (i:num) %%
        (matrix_mul:real^N^N->real^N^N->real^N^N)
        ((B:num->real^N^N) (i:num))
        (A:real^N^N)
     else (mat:num->real^N^N) 0)))
    ((msum:(num->bool)->(num->real^N^N)->real^N^N)
    (0..(SUC:num->num) (n:num))
    (\(i:num).
    if ~((i:num) = 0)
     then (real_pow:real->num->real) (x:real) (i:num) %%
        (matrix_mul:real^N^N->real^N^N->real^N^N)
        ((B:num->real^N^N) ((i:num) - 1))
        ((mat:num->real^N^N) 1)
     else (mat:num->real^N^N) 0)) =
    (mat:num->real^N^N) 0 [14]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM MSUM_RESTRICT_SET; IN_NUMSEG]),3,13;
    !(x:real).
    (matrix_sub:real^N^N->real^N^N->real^N^N)
    ((matrix_add:real^N^N->real^N^N->real^N^N)
    ((msum:(num->bool)->(num->real^N^N)->real^N^N)
    (0..(SUC:num->num) (n:num))
    (\(i:num).
    if (i:num) = 0
     then (real_pow:real->num->real) (x:real) (i:num) %%
         (matrix_neg:real^N^N->real^N^N) (C:real^N^N)
     else (mat:num->real^N^N) 0))
    ((msum:(num->bool)->(num->real^N^N)->real^N^N)
    (0..(SUC:num->num) (n:num))
    (\(i:num).
    if (i:num) <= (n:num)
     then (real_pow:real->num->real) (x:real) (i:num) %%
        (matrix_mul:real^N^N->real^N^N->real^N^N)
        ((B:num->real^N^N) (i:num))
        (A:real^N^N)
     else (mat:num->real^N^N) 0)))
    ((msum:(num->bool)->(num->real^N^N)->real^N^N)
    (0..(SUC:num->num) (n:num))
    (\(i:num).
    if (i:num) = 0
     then (mat:num->real^N^N) 0
     else (real_pow:real->num->real) (x:real) (i:num) %%
        (matrix_mul:real^N^N->real^N^N->real^N^N)
        ((B:num->real^N^N) ((i:num) - 1))
        ((mat:num->real^N^N) 1))) =
    (mat:num->real^N^N) 0 [15]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC
  [MESON []
     (parse_term "(if p then mat 0 else x) = (if ~p then x else mat 0)")]),3,14;
    !(x:real).
    (matrix_sub:real^N^N->real^N^N->real^N^N)
    ((matrix_add:real^N^N->real^N^N->real^N^N)
    ((msum:(num->bool)->(num->real^N^N)->real^N^N)
    (0..(SUC:num->num) (n:num))
    (\(i:num).
    if (i:num) = 0
     then (real_pow:real->num->real) (x:real) (i:num) %%
         (matrix_neg:real^N^N->real^N^N) (C:real^N^N)
     else (real_pow:real->num->real) (x:real) (i:num) %%
         (mat:num->real^N^N) 0))
    ((msum:(num->bool)->(num->real^N^N)->real^N^N)
    (0..(SUC:num->num) (n:num))
    (\(i:num).
    if (i:num) <= (n:num)
     then (real_pow:real->num->real) (x:real) (i:num) %%
        (matrix_mul:real^N^N->real^N^N->real^N^N)
        ((B:num->real^N^N) (i:num))
        (A:real^N^N)
     else (real_pow:real->num->real) (x:real) (i:num) %%
        (mat:num->real^N^N) 0)))
    ((msum:(num->bool)->(num->real^N^N)->real^N^N)
    (0..(SUC:num->num) (n:num))
    (\(i:num).
    if (i:num) = 0
     then (real_pow:real->num->real) (x:real) (i:num) %%
        (mat:num->real^N^N) 0
     else (real_pow:real->num->real) (x:real) (i:num) %%
        (matrix_mul:real^N^N->real^N^N->real^N^N)
        ((B:num->real^N^N) ((i:num) - 1))
        ((mat:num->real^N^N) 1))) =
    (mat:num->real^N^N) 0 [16]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MATRIX_CMUL_RZERO]),3,15;
    !(x:real).
    (matrix_sub:real^N^N->real^N^N->real^N^N)
    ((matrix_add:real^N^N->real^N^N->real^N^N)
    ((msum:(num->bool)->(num->real^N^N)->real^N^N)
    (0..(SUC:num->num) (n:num))
    (\(i:num).
    (real_pow:real->num->real) (x:real) (i:num) %%
    (if (i:num) = 0
     then (matrix_neg:real^N^N->real^N^N) (C:real^N^N)
     else (mat:num->real^N^N) 0)))
    ((msum:(num->bool)->(num->real^N^N)->real^N^N)
    (0..(SUC:num->num) (n:num))
    (\(i:num).
    (real_pow:real->num->real) (x:real) (i:num) %%
    (if (i:num) <= (n:num)
     then (matrix_mul:real^N^N->real^N^N->real^N^N)
         ((B:num->real^N^N) (i:num))
         (A:real^N^N)
     else (mat:num->real^N^N) 0))))
    ((msum:(num->bool)->(num->real^N^N)->real^N^N)
    (0..(SUC:num->num) (n:num))
    (\(i:num).
    (real_pow:real->num->real) (x:real) (i:num) %%
    (if (i:num) = 0
     then (mat:num->real^N^N) 0
     else (matrix_mul:real^N^N->real^N^N->real^N^N)
         ((B:num->real^N^N) ((i:num) - 1))
         ((mat:num->real^N^N) 1)))) =
    (mat:num->real^N^N) 0 [17]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [COND_RAND]),3,16;
    !(x:real).
    (msum:(num->bool)->(num->real^N^N)->real^N^N) (0..(SUC:num->num) (n:num))
    (\(i:num).
    (real_pow:real->num->real) (x:real) (i:num) %%
    (matrix_sub:real^N^N->real^N^N->real^N^N)
    ((matrix_add:real^N^N->real^N^N->real^N^N)
    (if (i:num) = 0
     then (matrix_neg:real^N^N->real^N^N) (C:real^N^N)
     else (mat:num->real^N^N) 0)
    (if (i:num) <= (n:num)
     then (matrix_mul:real^N^N->real^N^N->real^N^N)
         ((B:num->real^N^N) (i:num))
         (A:real^N^N)
     else (mat:num->real^N^N) 0))
    (if (i:num) = 0
     then (mat:num->real^N^N) 0
     else (matrix_mul:real^N^N->real^N^N->real^N^N)
         ((B:num->real^N^N) ((i:num) - 1))
         ((mat:num->real^N^N) 1))) =
    (mat:num->real^N^N) 0 [18] by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC
  [MATRIX_CMUL_SUB_LDISTRIB;
  MSUM_SUB;
  FINITE_NUMSEG;
  MATRIX_CMUL_ADD_LDISTRIB;
  MSUM_ADD]),3,17;
    (!(i:num).
    (i:num) <= (SUC:num->num) (n:num)
    ==> (matrix_sub:real^N^N->real^N^N->real^N^N)
    ((matrix_add:real^N^N->real^N^N->real^N^N)
    (if (i:num) = 0
     then (matrix_neg:real^N^N->real^N^N) (C:real^N^N)
     else (mat:num->real^N^N) 0)
    (if (i:num) <= (n:num)
     then (matrix_mul:real^N^N->real^N^N->real^N^N)
         ((B:num->real^N^N) (i:num))
         (A:real^N^N)
     else (mat:num->real^N^N) 0))
    (if (i:num) = 0
     then (mat:num->real^N^N) 0
     else (matrix_mul:real^N^N->real^N^N->real^N^N)
         ((B:num->real^N^N) ((i:num) - 1))
         ((mat:num->real^N^N) 1)) =
    (mat:num->real^N^N) 0)
    ==> (C:real^N^N) = (mat:num->real^N^N) 0 [19]
    proof
      assume !(i:num).
                 (i:num) <= (SUC:num->num) (n:num)
                 ==> (matrix_sub:real^N^N->real^N^N->real^N^N)
                     ((matrix_add:real^N^N->real^N^N->real^N^N)
                      (if (i:num) = 0
                       then (matrix_neg:real^N^N->real^N^N)
                            (C:real^N^N)
                       else (mat:num->real^N^N) 0)
                     (if (i:num) <= (n:num)
                      then (matrix_mul:real^N^N->real^N^N->real^N^N)
                           ((B:num->real^N^N) (i:num))
                           (A:real^N^N)
                      else (mat:num->real^N^N) 0))
                     (if (i:num) = 0
                      then (mat:num->real^N^N) 0
                      else (matrix_mul:real^N^N->real^N^N->real^N^N)
                           ((B:num->real^N^N) ((i:num) - 1))
                           ((mat:num->real^N^N) 1)) =
                     (mat:num->real^N^N) 0 [20];
      (matrix_sub:real^N^N->real^N^N->real^N^N) ((mat:num->real^N^N) 0)
      ((B:num->real^N^N) (n:num)) =
      (mat:num->real^N^N) 0
      ==> (B:num->real^N^N) (n:num) = (mat:num->real^N^N) 0 [21]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [MATRIX_SUB_LZERO; MATRIX_NEG_EQ_0]),3;
      (matrix_sub:real^N^N->real^N^N->real^N^N)
      ((matrix_add:real^N^N->real^N^N->real^N^N)
       ((mat:num->real^N^N) 0)
      ((mat:num->real^N^N) 0))
      ((matrix_mul:real^N^N->real^N^N->real^N^N)
       ((B:num->real^N^N) ((SUC:num->num) (n:num) - 1))
      ((mat:num->real^N^N) 1)) =
      (mat:num->real^N^N) 0
      ==> (B:num->real^N^N) (n:num) = (mat:num->real^N^N) 0 [22]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MATRIX_ADD_LID; SUC_SUB1; MATRIX_MUL_RID]),3,21;
      ((SUC:num->num) (n:num) <= (SUC:num->num) (n:num)
       ==> (matrix_sub:real^N^N->real^N^N->real^N^N)
           ((matrix_add:real^N^N->real^N^N->real^N^N)
            (if (SUC:num->num) (n:num) = 0
             then (matrix_neg:real^N^N->real^N^N) (C:real^N^N)
             else (mat:num->real^N^N) 0)
           (if (SUC:num->num) (n:num) <= (n:num)
            then (matrix_mul:real^N^N->real^N^N->real^N^N)
                 ((B:num->real^N^N) ((SUC:num->num) (n:num)))
                 (A:real^N^N)
            else (mat:num->real^N^N) 0))
           (if (SUC:num->num) (n:num) = 0
            then (mat:num->real^N^N) 0
            else (matrix_mul:real^N^N->real^N^N->real^N^N)
                 ((B:num->real^N^N) ((SUC:num->num) (n:num) - 1))
                 ((mat:num->real^N^N) 1)) =
           (mat:num->real^N^N) 0)
      ==> (B:num->real^N^N) ((n:num) - 0) = (mat:num->real^N^N) 0 [23]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [LE_REFL; SUB_0; NOT_SUC; ARITH_RULE (parse_term "~(SUC n <= n)")]),3,22;
      (B:num->real^N^N) ((n:num) - 0) = (mat:num->real^N^N) 0 [24]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "SUC n")))),3,20,23;
      !(m:num).
          (B:num->real^N^N) ((n:num) - (m:num)) = (mat:num->real^N^N) 0
          ==> (B:num->real^N^N) ((n:num) - (SUC:num->num) (m:num)) =
              (mat:num->real^N^N) 0 [25]
      proof
        let m be num;
        (B:num->real^N^N) ((n:num) - (m:num)) = (mat:num->real^N^N) 0
        ==> (B:num->real^N^N) ((n:num) - (SUC:num->num) (m:num)) =
            (mat:num->real^N^N) 0 [26]
        proof
          assume (B:num->real^N^N) ((n:num) - (m:num)) =
                 (mat:num->real^N^N) 0 [27];
          (n:num) - (SUC:num->num) (m:num) = (n:num) - (m:num)
          ==> (B:num->real^N^N) ((n:num) - (SUC:num->num) (m:num)) =
              (mat:num->real^N^N) 0 [28]
          proof
            assume (n:num) - (SUC:num->num) (m:num) = (n:num) - (m:num) [29];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),3,20,27,29;
          (m:num) < (n:num)
          ==> (B:num->real^N^N) ((n:num) - (SUC:num->num) (m:num)) =
              (mat:num->real^N^N) 0 [30]
          proof
            assume (m:num) < (n:num) [31];
            (B:num->real^N^N) ((n:num) - (m:num) - 1) =
            (mat:num->real^N^N) 0
            ==> (B:num->real^N^N) ((n:num) - (SUC:num->num) (m:num)) =
                (mat:num->real^N^N) 0 [32]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [ARITH_RULE (parse_term "n - m - 1 = n - SUC m")]),3,27,31;
            (matrix_neg:real^N^N->real^N^N)
            ((matrix_mul:real^N^N->real^N^N->real^N^N)
             ((B:num->real^N^N) ((n:num) - (m:num) - 1))
            ((mat:num->real^N^N) 1)) =
            (mat:num->real^N^N) 0
            ==> (B:num->real^N^N) ((n:num) - (SUC:num->num) (m:num)) =
                (mat:num->real^N^N) 0 [33]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [MATRIX_MUL_RID; MATRIX_NEG_EQ_0]),3,27,31,32;
            (matrix_sub:real^N^N->real^N^N->real^N^N)
            ((matrix_add:real^N^N->real^N^N->real^N^N)
             ((mat:num->real^N^N) 0)
            ((matrix_mul:real^N^N->real^N^N->real^N^N)
             ((mat:num->real^N^N) 0)
            (A:real^N^N)))
            ((matrix_mul:real^N^N->real^N^N->real^N^N)
             ((B:num->real^N^N) ((n:num) - (m:num) - 1))
            ((mat:num->real^N^N) 1)) =
            (mat:num->real^N^N) 0
            ==> (B:num->real^N^N) ((n:num) - (SUC:num->num) (m:num)) =
                (mat:num->real^N^N) 0 [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [MATRIX_MUL_LZERO; MATRIX_ADD_LID; MATRIX_SUB_LZERO]),3,27,31,33;
            ((n:num) - (m:num) <= (SUC:num->num) (n:num)
             ==> (matrix_sub:real^N^N->real^N^N->real^N^N)
                 ((matrix_add:real^N^N->real^N^N->real^N^N)
                  (if (n:num) - (m:num) = 0
                   then (matrix_neg:real^N^N->real^N^N) (C:real^N^N)
                   else (mat:num->real^N^N) 0)
                 (if (n:num) - (m:num) <= (n:num)
                  then (matrix_mul:real^N^N->real^N^N->real^N^N)
                       ((B:num->real^N^N) ((n:num) - (m:num)))
                       (A:real^N^N)
                  else (mat:num->real^N^N) 0))
                 (if (n:num) - (m:num) = 0
                  then (mat:num->real^N^N) 0
                  else (matrix_mul:real^N^N->real^N^N->real^N^N)
                       ((B:num->real^N^N) ((n:num) - (m:num) - 1))
                       ((mat:num->real^N^N) 1)) =
                 (mat:num->real^N^N) 0)
            ==> (B:num->real^N^N) ((n:num) - (SUC:num->num) (m:num)) =
                (mat:num->real^N^N) 0 [35] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC
  [ARITH_RULE (parse_term "m < n ==> ~(n - m = 0)");
  ARITH_RULE (parse_term "n - m <= SUC n /\\ n - m <= n")]),3,27,31,34;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "n - m:num")))),3,20,27,31,35;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (DISJ_CASES_TAC (ARITH_RULE (parse_term "n - SUC m = n - m \\/ m < n"))),3,20,27,28,30;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),3,20,26;
      !(i:num).
          (B:num->real^N^N) ((n:num) - (i:num)) = (mat:num->real^N^N) 0
          ==> (B:num->real^N^N) ((n:num) - (SUC:num->num) (i:num)) =
              (mat:num->real^N^N) 0 [36]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "m:num")),3,20,25;
      (B:num->real^N^N) ((n:num) - 0) = (mat:num->real^N^N) 0 /\
      (!(i:num).
           (B:num->real^N^N) ((n:num) - (i:num)) =
           (mat:num->real^N^N) 0
           ==> (B:num->real^N^N) ((n:num) - (SUC:num->num) (i:num)) =
               (mat:num->real^N^N) 0) [37]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),3,20,24,36;
      !(i:num).
          (B:num->real^N^N) ((n:num) - (i:num)) = (mat:num->real^N^N) 0 [38]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC num_INDUCTION),3,20,37;
      (B:num->real^N^N) 0 = (mat:num->real^N^N) 0
      ==> (C:real^N^N) = (mat:num->real^N^N) 0 [39]
      proof
        assume (B:num->real^N^N) 0 = (mat:num->real^N^N) 0 [40];
        (matrix_sub:real^N^N->real^N^N->real^N^N)
        ((matrix_neg:real^N^N->real^N^N) (C:real^N^N))
        ((mat:num->real^N^N) 0) =
        (mat:num->real^N^N) 0
        ==> (C:real^N^N) = (mat:num->real^N^N) 0 [41]
          by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [MATRIX_SUB_RZERO; MATRIX_NEG_EQ_0]),3,40;
        (0 <= (SUC:num->num) (n:num)
         ==> (matrix_sub:real^N^N->real^N^N->real^N^N)
             ((matrix_add:real^N^N->real^N^N->real^N^N)
              (if 0 = 0
               then (matrix_neg:real^N^N->real^N^N) (C:real^N^N)
               else (mat:num->real^N^N) 0)
             (if 0 <= (n:num)
              then (matrix_mul:real^N^N->real^N^N->real^N^N)
                   ((B:num->real^N^N) 0)
                   (A:real^N^N)
              else (mat:num->real^N^N) 0))
             (if 0 = 0
              then (mat:num->real^N^N) 0
              else (matrix_mul:real^N^N->real^N^N->real^N^N)
                   ((B:num->real^N^N) (0 - 1))
                   ((mat:num->real^N^N) 1)) =
             (mat:num->real^N^N) 0)
        ==> (C:real^N^N) = (mat:num->real^N^N) 0 [42]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [LE_0; MATRIX_MUL_LZERO; MATRIX_ADD_RID]),3,40,41;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "0")))),3,20,40,42;
      (B:num->real^N^N) ((n:num) - (n:num)) = (mat:num->real^N^N) 0
      ==> (C:real^N^N) = (mat:num->real^N^N) 0 [43]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SUB_REFL]),3,20,39;
      (!(i:num).
           (B:num->real^N^N) ((n:num) - (i:num)) =
           (mat:num->real^N^N) 0)
      ==> (C:real^N^N) = (mat:num->real^N^N) 0 [44]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "n:num")))),3,20,43;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "!i:num. B(n - i) = (mat 0:real^N^N)") MP_TAC),3,20,38,44;
    (!(x:real).
    (msum:(num->bool)->(num->real^N^N)->real^N^N)
    (0..(SUC:num->num) (n:num))
    (\(i:num).
    (real_pow:real->num->real) (x:real) (i:num) %%
    (matrix_sub:real^N^N->real^N^N->real^N^N)
    ((matrix_add:real^N^N->real^N^N->real^N^N)
     (if (i:num) = 0
      then (matrix_neg:real^N^N->real^N^N) (C:real^N^N)
      else (mat:num->real^N^N) 0)
    (if (i:num) <= (n:num)
     then (matrix_mul:real^N^N->real^N^N->real^N^N)
          ((B:num->real^N^N) (i:num))
          (A:real^N^N)
     else (mat:num->real^N^N) 0))
    (if (i:num) = 0
     then (mat:num->real^N^N) 0
     else (matrix_mul:real^N^N->real^N^N->real^N^N)
          ((B:num->real^N^N) ((i:num) - 1))
          ((mat:num->real^N^N) 1))) =
    (mat:num->real^N^N) 0)
    ==> (C:real^N^N) = (mat:num->real^N^N) 0 [45]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MATRIC_POLYFUN_EQ_0; IN_NUMSEG; LE_0]),3,19;
  qed by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term
     "!x. msum(0..SUC n)\n         (\\i. x pow i %% (((if i = 0 then (--C:real^N^N) else mat 0) +\n                           (if i <= n then B i ** (A:real^N^N) else mat 0)) -\n                          (if i = 0 then mat 0 else B(i - 1) ** mat 1))) =\n        mat 0")
  MP_TAC),3,18,45;
  !(A:real^N^N) (B:num->real^N^N) (C:real^N^N) (n:num).
      (!(x:real).
           (matrix_sub:real^N^N->real^N^N->real^N^N)
           ((msum:(num->bool)->(num->real^N^N)->real^N^N) (0..(n:num))
           (\(i:num).
                (real_pow:real->num->real) (x:real) (i:num) %%
                (matrix_mul:real^N^N->real^N^N->real^N^N)
                ((B:num->real^N^N) (i:num))
                (A:real^N^N)))
           ((msum:(num->bool)->(num->real^N^N)->real^N^N) (0..(n:num))
           (\(i:num).
                (real_pow:real->num->real) (x:real)
                ((SUC:num->num) (i:num)) %%
                (matrix_mul:real^N^N->real^N^N->real^N^N)
                ((B:num->real^N^N) (i:num))
                ((mat:num->real^N^N) 1))) =
           (C:real^N^N))
      ==> (C:real^N^N) = (mat:num->real^N^N) 0 [46]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
  !(A:real^N^N) (B:num->real^N^N) (C:real^N^N) (n:num).
      (!(x:real).
           (msum:(num->bool)->(num->real^N^N)->real^N^N) (0..(n:num))
           (\(i:num).
                (matrix_sub:real^N^N->real^N^N->real^N^N)
                ((real_pow:real->num->real) (x:real) (i:num) %%
                 (matrix_mul:real^N^N->real^N^N->real^N^N)
                 ((B:num->real^N^N) (i:num))
                 (A:real^N^N))
                ((real_pow:real->num->real) (x:real)
                 ((SUC:num->num) (i:num)) %%
                 (matrix_mul:real^N^N->real^N^N->real^N^N)
                 ((B:num->real^N^N) (i:num))
                 ((mat:num->real^N^N) 1))) =
           (C:real^N^N))
      ==> (C:real^N^N) = (mat:num->real^N^N) 0 [47]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [MSUM_SUB; FINITE_NUMSEG]),46;
  !(A:real^N^N) (B:num->real^N^N) (C:real^N^N) (n:num).
      (!(x:real).
           (msum:(num->bool)->(num->real^N^N)->real^N^N) (0..(n:num))
           (\(i:num).
                (matrix_sub:real^N^N->real^N^N->real^N^N)
                ((real_pow:real->num->real) (x:real) (i:num) %%
                 (matrix_mul:real^N^N->real^N^N->real^N^N)
                 ((B:num->real^N^N) (i:num))
                 (A:real^N^N))
                ((real_mul:real->real->real) (x:real)
                 ((real_pow:real->num->real) (x:real) (i:num)) %%
                 (matrix_mul:real^N^N->real^N^N->real^N^N)
                 ((B:num->real^N^N) (i:num))
                 ((mat:num->real^N^N) 1))) =
           (C:real^N^N))
      ==> (C:real^N^N) = (mat:num->real^N^N) 0 [48]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM (CONJUNCT2 real_pow)]),47;
  !(A:real^N^N) (B:num->real^N^N) (C:real^N^N) (n:num).
      (!(x:real).
           (msum:(num->bool)->(num->real^N^N)->real^N^N) (0..(n:num))
           (\(i:num).
                (matrix_sub:real^N^N->real^N^N->real^N^N)
                ((real_pow:real->num->real) (x:real) (i:num) %%
                 (matrix_mul:real^N^N->real^N^N->real^N^N)
                 ((B:num->real^N^N) (i:num))
                 (A:real^N^N))
                ((x:real) %%
                 (real_pow:real->num->real) (x:real) (i:num) %%
                 (matrix_mul:real^N^N->real^N^N->real^N^N)
                 ((B:num->real^N^N) (i:num))
                 ((mat:num->real^N^N) 1))) =
           (C:real^N^N))
      ==> (C:real^N^N) = (mat:num->real^N^N) 0 [49]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [MATRIX_CMUL_ASSOC]),48;
  !(A:real^N^N) (B:num->real^N^N) (C:real^N^N) (n:num).
      (!(x:real).
           (msum:(num->bool)->(num->real^N^N)->real^N^N) (0..(n:num))
           (\(i:num).
                (matrix_sub:real^N^N->real^N^N->real^N^N)
                ((matrix_mul:real^N^N->real^N^N->real^N^N)
                 ((real_pow:real->num->real) (x:real) (i:num) %%
                  (B:num->real^N^N) (i:num))
                (A:real^N^N))
                ((x:real) %%
                 (matrix_mul:real^N^N->real^N^N->real^N^N)
                 ((real_pow:real->num->real) (x:real) (i:num) %%
                  (B:num->real^N^N) (i:num))
                 ((mat:num->real^N^N) 1))) =
           (C:real^N^N))
      ==> (C:real^N^N) = (mat:num->real^N^N) 0 [50]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [MATRIX_MUL_LMUL]),49;
  !(A:real^N^N) (B:num->real^N^N) (C:real^N^N) (n:num).
      (!(x:real).
           (msum:(num->bool)->(num->real^N^N)->real^N^N) (0..(n:num))
           (\(i:num).
                (matrix_sub:real^N^N->real^N^N->real^N^N)
                ((matrix_mul:real^N^N->real^N^N->real^N^N)
                 ((real_pow:real->num->real) (x:real) (i:num) %%
                  (B:num->real^N^N) (i:num))
                (A:real^N^N))
                ((matrix_mul:real^N^N->real^N^N->real^N^N)
                 ((real_pow:real->num->real) (x:real) (i:num) %%
                  (B:num->real^N^N) (i:num))
                ((x:real) %% (mat:num->real^N^N) 1))) =
           (C:real^N^N))
      ==> (C:real^N^N) = (mat:num->real^N^N) 0 [51]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MATRIX_MUL_RMUL]),50;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [GSYM MSUM_MATRIX_RMUL; FINITE_NUMSEG; MATRIX_SUB_LDISTRIB]),51;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Show that cofactor and determinant are n-1 and n degree polynomials.      *)
(* ------------------------------------------------------------------------- *)

let POLYFUN_N_CONST = Miz3_inline.prove
 (`!c n. ?b. !x. c = sum(0..n) (\i. b i * x pow i)`,
  ("@binding:100/cayley_hamilton.ml:108:4:POLYFUN_N_CONST:0", {miz|forall c n. exists b. forall x. c = sum (0..n) (\i. b i * x pow i)
proof
  let c be real;
  let n be num;
  take \i. if i = 0 then c else &0;
  forall x. c = sum {i | i = 0} (\i. c * x pow i) [sufficient3] by REWRITE_TAC [SING_GSPEC; SUM_SING; real_pow; REAL_MUL_RID];
  forall x. c = sum {i | (0 <= i /\ i <= n) /\ i = 0} (\i. c * x pow i) [sufficient2] by REWRITE_TAC
    [ARITH_RULE `(0 <= i /\ i <= n) /\ i = 0 <=> i = 0`], sufficient3;
  forall x. c = sum (0..n) (\i. if i = 0 then c * x pow i else &0) [sufficient] by REWRITE_TAC [GSYM SUM_RESTRICT_SET; IN_NUMSEG], sufficient2;
qed by REWRITE_TAC [COND_RAND; COND_RATOR; REAL_MUL_LZERO], sufficient;
|miz}));;

let POLYFUN_N_ADD = Miz3_inline.prove
 (`!f g. (?b. !x. f(x) = sum(0..n) (\i. b i * x pow i)) /\
         (?c. !x. g(x) = sum(0..n) (\i. c i * x pow i))
         ==> ?d. !x. f(x) + g(x) = sum(0..n) (\i. d i * x pow i)`,
  ("@binding:100/cayley_hamilton.ml:117:4:POLYFUN_N_ADD:0", {miz|parameter n be num;
!f g. ((exists b. forall x. f x = sum (0..n) (\i. b i * x pow i)) /\
(exists c. forall x. g x = sum (0..n) (\i. c i * x pow i))
==> (exists d. forall x. f x + g x = sum (0..n) (\i. d i * x pow i)))
proof
  now [sufficient]
    let c b be num->real;
    let f g be real->real;
    assume forall x. f x = sum (0..n) (\i. b i * x pow i) [hyp];
    assume forall x. g x = sum (0..n) (\i. c i * x pow i) [hyp2];
    thus exists d. forall x. f x + g x = sum (0..n) (\i. d i * x pow i)
    proof
      take \i. b i + c i;
    qed by ASM_REWRITE_TAC [SUM_ADD_NUMSEG; REAL_ADD_RDISTRIB], hyp, hyp2;
  end;
qed by REPEAT STRIP_TAC, sufficient;
|miz}));;

let POLYFUN_N_CMUL = Miz3_inline.prove
 (`!f c. (?b. !x. f(x) = sum(0..n) (\i. b i * x pow i))
         ==> ?b. !x. c * f(x) = sum(0..n) (\i. b i * x pow i)`,
  ("@binding:100/cayley_hamilton.ml:125:4:POLYFUN_N_CMUL:0", {miz|parameter n be num;
forall f c.
    (exists b. forall x. f x = sum (0..n) (\i. b i * x pow i))
    ==> (exists b. forall x. c * f x = sum (0..n) (\i. b i * x pow i))
proof
  now [sufficient]
    let b be num->real;
    let c be real;
    let f be real->real;
    assume forall x. f x = sum (0..n) (\i. b i * x pow i) [hyp];
    thus exists b. forall x. c * f x = sum (0..n) (\i. b i * x pow i)
    proof
      take \i. c * b i;
    qed by ASM_REWRITE_TAC [SUM_LMUL; GSYM REAL_MUL_ASSOC], hyp;
  end;
qed by REPEAT STRIP_TAC, sufficient;
|miz}));;

let POLYFUN_N_SUM = Miz3_inline.prove
 (`!f s. FINITE s /\
         (!a. a IN s ==> ?b. !x. f x a = sum(0..n) (\i. b i * x pow i))
         ==> ?b. !x. sum s (f x) = sum(0..n) (\i. b i * x pow i)`,
  ("@binding:100/cayley_hamilton.ml:132:4:POLYFUN_N_SUM:0", {miz|parameter n be num;
!(f:real->?923982->real) s. (FINITE s /\
(forall a.
     a IN s
     ==> (exists b. forall x. f x a = sum (0..n) (\i. b i * x pow i)))
==> (exists b. forall x. sum s (f x) = sum (0..n) (\i. b i * x pow i)))
proof
  let f be real->?923982->real;
  forall x s.
      ((forall a.
            a IN s
            ==> (exists b.
                     forall x. f x a = sum (0..n) (\i. b i * x pow i)))
       ==> (exists b.
                forall x. sum s (f x) = sum (0..n) (\i. b i * x pow i))) /\
      ~(x IN s) /\
      FINITE s
      ==> (exists b. forall x'. f x' x = sum (0..n) (\i. b i * x' pow i)) /\
          (forall a.
               a IN s
               ==> (exists b.
                        forall x. f x a = sum (0..n) (\i. b i * x pow i)))
      ==> (exists b.
               forall x'.
                   f x' x + sum s (f x') =
                   sum (0..n) (\i. b i * x' pow i)) [sufficient3]
  proof
    let x be ?923982;
    let s be ?923982->bool;
    assume ((forall a.
          a IN s
          ==> (exists b. forall x. f x a = sum (0..n) (\i. b i * x pow i)))
     ==> (exists b. forall x. sum s (f x) = sum (0..n) (\i. b i * x pow i))) /\
    ~(x IN s) /\
    FINITE s [hyp];
    assume (exists b. forall x'. f x' x = sum (0..n) (\i. b i * x' pow i)) /\
    (forall a.
         a IN s
         ==> (exists b. forall x. f x a = sum (0..n) (\i. b i * x pow i))) [hyp2];
    (exists b. forall x'. f x' x = sum (0..n) (\i. b i * x' pow i)) /\
    (exists c. forall x. sum s (f x) = sum (0..n) (\i. c i * x pow i)) [sufficient4] by ASM_SIMP_TAC [], hyp, hyp2;
  qed by MATCH_MP_TAC POLYFUN_N_ADD, sufficient4;
  ((forall a.
        a IN {}
        ==> (exists b. forall x. f x a = sum (0..n) (\i. b i * x pow i)))
   ==> (exists b.
            forall x. sum {} (f x) = sum (0..n) (\i. b i * x pow i))) /\
  (forall x s.
       ((forall a.
             a IN s
             ==> (exists b.
                      forall x. f x a = sum (0..n) (\i. b i * x pow i)))
        ==> (exists b.
                 forall x. sum s (f x) = sum (0..n) (\i. b i * x pow i))) /\
       ~(x IN s) /\
       FINITE s
       ==> (forall a.
                a IN x INSERT s
                ==> (exists b.
                         forall x. f x a = sum (0..n) (\i. b i * x pow i)))
       ==> (exists b.
                forall x'.
                    sum (x INSERT s) (f x') =
                    sum (0..n) (\i. b i * x' pow i))) [sufficient2] by SIMP_TAC [SUM_CLAUSES; FORALL_IN_INSERT; NOT_IN_EMPTY; POLYFUN_N_CONST], sufficient3;
  forall s.
      FINITE s
      ==> (forall a.
               a IN s
               ==> (exists b.
                        forall x. f x a = sum (0..n) (\i. b i * x pow i)))
      ==> (exists b.
               forall x. sum s (f x) = sum (0..n) (\i. b i * x pow i)) [sufficient] by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let POLYFUN_N_PRODUCT = Miz3_inline.prove
 (`!f s n. FINITE s /\
           (!a:A. a IN s ==> ?c d. !x. f x a = c + d * x) /\ CARD(s) <= n
           ==> ?b. !x. product s (f x) = sum(0..n) (\i. b i * x pow i)`,
  ("@binding:100/cayley_hamilton.ml:142:4:POLYFUN_N_PRODUCT:0", {miz|!(f:real->A->real) s n. (FINITE s /\
(forall a. a IN s ==> (exists c d. forall x. f x a = c + d * x)) /\
CARD s <= n
==> (exists b.
         forall x. product s (f x) = sum (0..n) (\i. b i * x pow i)))
proof
  let f be real->A->real;
  forall x s.
      ((forall a. a IN s ==> (exists c d. forall x. f x a = c + d * x))
       ==> (forall n.
                CARD s <= n
                ==> (exists b.
                         forall x.
                             product s (f x) =
                             sum (0..n) (\i. b i * x pow i)))) /\
      ~(x IN s) /\
      FINITE s
      ==> (exists c d. forall x'. f x' x = c + d * x') /\
          (forall a.
               a IN s ==> (exists c d. forall x. f x a = c + d * x))
      ==> (forall n.
               CARD (x INSERT s) <= n
               ==> (exists b.
                        forall x'.
                            f x' x * product s (f x') =
                            sum (0..n) (\i. b i * x' pow i))) [sufficient3]
  proof
    let x be A;
    let s be A->bool;
    now [sufficient4]
      assume exists c d. forall x'. f x' x = c + d * x' [hyp];
      assume forall a. a IN s ==> (exists c d. forall x. f x a = c + d * x) [hyp2];
      thus ((forall a. a IN s ==> (exists c d. forall x. f x a = c + d * x))
       ==> (forall n.
                CARD s <= n
                ==> (exists b.
                         forall x.
                             product s (f x) = sum (0..n) (\i. b i * x pow i)))) /\
      ~(x IN s) /\
      FINITE s
      ==> (forall n.
               CARD (x INSERT s) <= n
               ==> (exists b.
                        forall x'.
                            f x' x * product s (f x') =
                            sum (0..n) (\i. b i * x' pow i)))
      proof
        (forall n.
             CARD s <= n
             ==> (exists b.
                      forall x.
                          product s (f x) = sum (0..n) (\i. b i * x pow i))) /\
        ~(x IN s) /\
        FINITE s
        ==> (forall n.
                 CARD (x INSERT s) <= n
                 ==> (exists b.
                          forall x'.
                              f x' x * product s (f x') =
                              sum (0..n) (\i. b i * x' pow i))) [sufficient5]
        proof
          assume (forall n.
               CARD s <= n
               ==> (exists b.
                        forall x.
                            product s (f x) = sum (0..n) (\i. b i * x pow i))) /\
          ~(x IN s) /\
          FINITE s [hyp3];
          forall n.
              CARD s <= n
              ==> (exists b.
                       forall x. product s (f x) = sum (0..n) (\i. b i * x pow i)) [part] by MESON_TAC, hyp3;
          ~(x IN s) [part2] by MESON_TAC, hyp3;
          FINITE s [part3] by MESON_TAC, hyp3;
          SUC (CARD s) <= 0
          ==> (exists b.
                   forall x'.
                       f x' x * product s (f x') =
                       sum (0..0) (\i. b i * x' pow i)) [base] by ARITH_TAC, hyp, hyp2, part, part2, part3;
          now [step]
            let n be num;
            assume SUC (CARD s) <= n
            ==> (exists b.
                     forall x'.
                         f x' x * product s (f x') =
                         sum (0..n) (\i. b i * x' pow i)) [hyp4];
            thus SUC (CARD s) <= SUC n
            ==> (exists b.
                     forall x'.
                         f x' x * product s (f x') =
                         sum (0..SUC n) (\i. b i * x' pow i))
            proof
              CARD s <= n
              ==> (exists b.
                       forall x'.
                           f x' x * product s (f x') =
                           sum (0..SUC n) (\i. b i * x' pow i)) [sufficient7]
              proof
                assume CARD s <= n [hyp5];
                CARD s <= n
                ==> (exists b.
                         forall x. product s (f x) = sum (0..n) (\i. b i * x pow i)) [fact] by SPEC `n:num`, part;
                (exists b. forall x. product s (f x) = sum (0..n) (\i. b i * x pow i))
                ==> (exists b.
                         forall x'.
                             f x' x * product s (f x') =
                             sum (0..SUC n) (\i. b i * x' pow i)) [sufficient9]
                proof
                  assume exists b. forall x. product s (f x) = sum (0..n) (\i. b i * x pow i) [given];
                  consider b such that forall x. product s (f x) = sum (0..n) (\i. b i * x pow i) [given_fact] by MESON_TAC, given;
                  now [sufficient10]
                    let c d be real;
                    assume forall x'. f x' x = c + d * x' [hyp6];
                    thus exists b.
                        forall x'.
                            f x' x * product s (f x') = sum (0..SUC n) (\i. b i * x' pow i)
                    proof
                      exists b'.
                          forall x.
                              (c + d * x) * sum (0..n) (\i. b i * x pow i) =
                              sum (0..SUC n) (\i. b' i * x pow i) [sufficient11]
                      proof
                        take \i.
                            (if i <= n then c * b i else &0) +
                            (if ~(i = 0) then d * b (i - 1) else &0);
                        let x be real;
                        sum (0..n) (\x'. c * b x' * x pow x') =
                        sum (0..n) (\i. (c * b i) * x pow i) [first]
                        proof
                          forall i.
                              0 <= i /\ i <= n
                              ==> (\x'. c * b x' * x pow x') i = (\i. (c * b i) * x pow i) i [sufficient19] by REAL_ARITH_TAC, hyp2, part2, part3, hyp4, hyp5, given_fact, hyp6;
                        qed by MATCH_MP_TAC SUM_EQ_NUMSEG, sufficient19;
                        sum (0..n) (\x'. (d * x) * b x' * x pow x') =
                        sum (0..n) (\i. (d * b i) * x pow i * x pow 1) [second]
                        proof
                          forall i.
                              0 <= i /\ i <= n
                              ==> (\x'. (d * x) * b x' * x pow x') i =
                                  (\i. (d * b i) * x pow i * x pow 1) i [sufficient20] by REAL_ARITH_TAC, hyp2, part2, part3, hyp4, hyp5, given_fact, hyp6;
                        qed by MATCH_MP_TAC SUM_EQ_NUMSEG, sufficient20;
                        sum (0..n) (\x'. c * b x' * x pow x') +
                        sum (0..n) (\x'. (d * x) * b x' * x pow x') =
                        sum (0..n) (\i. (c * b i) * x pow i) +
                        sum (0..n) (\i. (d * b i) * x pow i * x pow 1) [sufficient18] by BINOP_TAC, hyp2, part2, part3, hyp4, hyp5, given_fact, hyp6, first, second;
                        sum (0..n) (\x'. c * b x' * x pow x') +
                        sum (0..n) (\x'. (d * x) * b x' * x pow x') =
                        sum (0..n) (\i. (c * b i) * x pow i) +
                        sum (0 + 1..n + 1) (\i. (d * b (i - 1)) * x pow i) [sufficient17] by REWRITE_TAC [SUM_OFFSET; ADD_SUB; REAL_POW_ADD], sufficient18;
                        sum (0..n) (\x'. c * b x' * x pow x') +
                        sum (0..n) (\x'. (d * x) * b x' * x pow x') =
                        sum (0..n) (\i. (c * b i) * x pow i) +
                        sum (1..SUC n) (\i. (d * b (i - 1)) * x pow i) [sufficient16] by REWRITE_TAC
                          [MESON [num_CONV `1`; ADD1] `1..SUC n = 0+1..n+1`], sufficient17;
                        sum (0..n) (\x'. c * b x' * x pow x') +
                        sum (0..n) (\x'. (d * x) * b x' * x pow x') =
                        sum {i | 0 <= i /\ i <= n} (\i. (c * b i) * x pow i) +
                        sum {i | 1 <= i /\ i <= SUC n} (\i. (d * b (i - 1)) * x pow i) [sufficient15] by REWRITE_TAC [GSYM numseg], sufficient16;
                        sum (0..n) (\x'. c * b x' * x pow x') +
                        sum (0..n) (\x'. (d * x) * b x' * x pow x') =
                        sum {i | (0 <= i /\ i <= SUC n) /\ i <= n} (\i. (c * b i) * x pow i) +
                        sum {i | (0 <= i /\ i <= SUC n) /\ ~(i = 0)}
                        (\i. (d * b (i - 1)) * x pow i) [sufficient14] by REWRITE_TAC
                          [ARITH_RULE
                             `((0 <= i /\ i <= SUC n) /\ i <= n <=> 0 <= i /\ i <= n) /\
                            ((0 <= i /\ i <= SUC n) /\ ~(i = 0) <=> 1 <= i /\ i <= SUC n)`], sufficient15;
                        sum (0..n) (\x'. c * b x' * x pow x') +
                        sum (0..n) (\x'. (d * x) * b x' * x pow x') =
                        sum (0..SUC n) (\i. if i <= n then (c * b i) * x pow i else &0) +
                        sum (0..SUC n) (\i. if ~(i = 0) then (d * b (i - 1)) * x pow i else &0) [sufficient13] by REWRITE_TAC [GSYM SUM_RESTRICT_SET; IN_NUMSEG], sufficient14;
                        c * sum (0..n) (\i. b i * x pow i) +
                        (d * x) * sum (0..n) (\i. b i * x pow i) =
                        sum (0..SUC n) (\i. (if i <= n then c * b i else &0) * x pow i) +
                        sum (0..SUC n) (\i. (if ~(i = 0) then d * b (i - 1) else &0) * x pow i) [sufficient12] by REWRITE_TAC [COND_RAND; COND_RATOR; GSYM SUM_LMUL; REAL_MUL_LZERO], sufficient13;
                      qed by REWRITE_TAC [REAL_ADD_RDISTRIB; SUM_ADD_NUMSEG], sufficient12;
                    qed by ASM_REWRITE_TAC [], hyp2, part2, part3, hyp4, hyp5, given_fact, hyp6, sufficient11;
                  end;
                qed by FIRST_X_ASSUM
                  (X_CHOOSE_THEN `c:real` (X_CHOOSE_TAC `d:real`)), hyp, hyp2, part2, part3, hyp4, hyp5, given_fact, sufficient10;
                (CARD s <= n
                 ==> (exists b.
                          forall x. product s (f x) = sum (0..n) (\i. b i * x pow i)))
                ==> (exists b.
                         forall x'.
                             f x' x * product s (f x') =
                             sum (0..SUC n) (\i. b i * x' pow i)) [sufficient8] by ASM_REWRITE_TAC [], hyp, hyp2, part2, part3, hyp4, hyp5, sufficient9;
              qed by MATCH_MP_TAC, sufficient8, fact;
            qed by REWRITE_TAC [LE_SUC], sufficient7;
          end;
          forall n.
              SUC (CARD s) <= n
              ==> (exists b.
                       forall x'.
                           f x' x * product s (f x') =
                           sum (0..n) (\i. b i * x' pow i)) [sufficient6] by INDUCT_TAC, base, step;
        qed by ASM_SIMP_TAC [CARD_CLAUSES], hyp, hyp2, part, part2, part3, sufficient6;
      qed by ASM_REWRITE_TAC [], hyp, hyp2, sufficient5;
    end;
  qed by DISCH_THEN
    (fun th -> then_ (DISCH_THEN (CONJUNCTS_THEN ASSUME_TAC)) (MP_TAC th)), sufficient4;
  ((((/\) :bool->bool->bool)
    ((((==>) :bool->bool->bool)
      (((!) :(A->bool)->bool)
       (\(a :A).
        ((((==>) :bool->bool->bool)
          ((((IN) :A->(A->bool)->bool) (a :A)) (EMPTY :A->bool)))
         (((?) :(real->bool)->bool)
          (\(c :real).
           (((?) :(real->bool)->bool)
            (\(d :real).
             (((!) :(real->bool)->bool)
              (\(x :real).
               ((((=) :real->real->bool)
                 (((f :real->A->real) (x :real)) (a :A)))
                (((real_add :real->real->real) (c :real))
                 (((real_mul :real->real->real) (d :real)) (x :real))))))))))))))
     (((!) :(num->bool)->bool)
      (\(n :num).
       ((((==>) :bool->bool->bool)
         ((((<=) :num->num->bool)
           ((CARD :(A->bool)->num) (EMPTY :A->bool))) (n :num)))
        (((?) :((num->real)->bool)->bool)
         (\(b :num->real).
          (((!) :(real->bool)->bool)
           (\(x :real).
            ((((=) :real->real->bool)
              (((product :(A->bool)->(A->real)->real) (EMPTY :A->bool))
               ((f :real->A->real) (x :real))))
             (((sum :(num->bool)->(num->real)->real)
               ((((..) :num->num->num->bool)
                 ((NUMERAL :num->num) (_0 :num))) (n :num)))
              (\(i :num).
               (((real_mul :real->real->real) ((b :num->real) (i :num)))
                (((real_pow :real->num->real) (x :real)) (i :num)))))))))))))))
   (((!) :(A->bool)->bool)
    (\(x :A).
     (((!) :((A->bool)->bool)->bool)
      (\(s :A->bool).
       ((((==>) :bool->bool->bool)
         ((((/\) :bool->bool->bool)
           ((((==>) :bool->bool->bool)
             (((!) :(A->bool)->bool)
              (\(a :A).
               ((((==>) :bool->bool->bool)
                 ((((IN) :A->(A->bool)->bool) (a :A)) (s :A->bool)))
                (((?) :(real->bool)->bool)
                 (\(c :real).
                  (((?) :(real->bool)->bool)
                   (\(d :real).
                    (((!) :(real->bool)->bool)
                     (\(x :real).
                      ((((=) :real->real->bool)
                        (((f :real->A->real) (x :real)) (a :A)))
                       (((real_add :real->real->real) (c :real))
                        (((real_mul :real->real->real) (d :real))
                         (x :real))))))))))))))
            (((!) :(num->bool)->bool)
             (\(n :num).
              ((((==>) :bool->bool->bool)
                ((((<=) :num->num->bool)
                  ((CARD :(A->bool)->num) (s :A->bool))) (n :num)))
               (((?) :((num->real)->bool)->bool)
                (\(b :num->real).
                 (((!) :(real->bool)->bool)
                  (\(x :real).
                   ((((=) :real->real->bool)
                     (((product :(A->bool)->(A->real)->real)
                       (s :A->bool)) ((f :real->A->real) (x :real))))
                    (((sum :(num->bool)->(num->real)->real)
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num) (_0 :num))) (n :num)))
                     (\(i :num).
                      (((real_mul :real->real->real)
                        ((b :num->real) (i :num)))
                       (((real_pow :real->num->real) (x :real)) (i :num)))))))))))))))
          ((((/\) :bool->bool->bool)
            (((~) :bool->bool)
             ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool))))
           ((FINITE :(A->bool)->bool) (s :A->bool)))))
        ((((==>) :bool->bool->bool)
          (((!) :(A->bool)->bool)
           (\(a :A).
            ((((==>) :bool->bool->bool)
              ((((IN) :A->(A->bool)->bool) (a :A))
               ((((INSERT) :A->(A->bool)->A->bool) (x :A)) (s :A->bool))))
             (((?) :(real->bool)->bool)
              (\(c :real).
               (((?) :(real->bool)->bool)
                (\(d :real).
                 (((!) :(real->bool)->bool)
                  (\(x :real).
                   ((((=) :real->real->bool)
                     (((f :real->A->real) (x :real)) (a :A)))
                    (((real_add :real->real->real) (c :real))
                     (((real_mul :real->real->real) (d :real)) (x :real))))))))))))))
         (((!) :(num->bool)->bool)
          (\(n :num).
           ((((==>) :bool->bool->bool)
             ((((<=) :num->num->bool)
               ((CARD :(A->bool)->num)
                ((((INSERT) :A->(A->bool)->A->bool) (x :A)) (s :A->bool))))
              (n :num)))
            (((?) :((num->real)->bool)->bool)
             (\(b :num->real).
              (((!) :(real->bool)->bool)
               (\(x' :real).
                ((((=) :real->real->bool)
                  (((product :(A->bool)->(A->real)->real)
                    ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                     (s :A->bool))) ((f :real->A->real) (x' :real))))
                 (((sum :(num->bool)->(num->real)->real)
                   ((((..) :num->num->num->bool)
                     ((NUMERAL :num->num) (_0 :num))) (n :num)))
                  (\(i :num).
                   (((real_mul :real->real->real)
                     ((b :num->real) (i :num)))
                    (((real_pow :real->num->real) (x' :real)) (i :num)))))))))))))))))))) [sufficient2] by SIMP_TAC [PRODUCT_CLAUSES; POLYFUN_N_CONST; FORALL_IN_INSERT], sufficient3;
  forall s.
      FINITE s
      ==> (forall a.
               a IN s ==> (exists c d. forall x. f x a = c + d * x))
      ==> (forall n.
               CARD s <= n
               ==> (exists b.
                        forall x.
                            product s (f x) =
                            sum (0..n) (\i. b i * x pow i))) [sufficient] by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let COFACTOR_ENTRY_AS_POLYFUN = Miz3_inline.prove
 (`!A:real^N^N x i j.
        1 <= i /\ i <= dimindex(:N) /\
        1 <= j /\ j <= dimindex(:N)
        ==> ?c. !x. cofactor(A - x %% mat 1)$i$j =
                    sum(0..dimindex(:N)-1) (\i. c(i) * x pow i)`,
  ("@binding:100/cayley_hamilton.ml:172:4:COFACTOR_ENTRY_AS_POLYFUN:0", {miz|!(A:real^N^N) (x:?924308) i j. (1 <= i /\ i <= dimindex (:N) /\ 1 <= j /\ j <= dimindex (:N)
==> (exists c.
         forall x.
             cofactor (A - x %% mat 1)$i$j =
             sum (0..dimindex (:N) - 1) (\i. c i * x pow i)))
proof
  let A be real^N^N;
  let x be ?924308;
  let i j be num;
  assume 1 <= i /\ i <= dimindex (:N) /\ 1 <= j /\ j <= dimindex (:N) [hyp];
  (((!) :((num->num)->bool)->bool)
   (\(p :num->num).
    ((((==>) :bool->bool->bool)
      ((((permutes) :(num->num)->(num->bool)->bool) (p :num->num))
       ((((..) :num->num->num->bool)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
        ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
     (((?) :((num->real)->bool)->bool)
      (\(c :num->real).
       (((!) :(real->bool)->bool)
        (\(x :real).
         ((((=) :real->real->bool)
           (((real_mul :real->real->real)
             ((sign :(num->num)->real) (p :num->num)))
            (((product :(num->bool)->(num->real)->real)
              ((((..) :num->num->num->bool)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
               ((dimindex :(N->bool)->num) (UNIV :N->bool))))
             (\(i' :num).
              (((($) :real^N->num->real)
                (((lambda) :(num->real)->real^N)
                 (\(l :num).
                  ((((COND :bool->real->real->real)
                     ((((/\) :bool->bool->bool)
                       ((((=) :num->num->bool) (i' :num)) (i :num)))
                      ((((=) :num->num->bool) (l :num)) (j :num))))
                    ((real_of_num :num->real)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                   ((((COND :bool->real->real->real)
                      ((((\/) :bool->bool->bool)
                        ((((=) :num->num->bool) (i' :num)) (i :num)))
                       ((((=) :num->num->bool) (l :num)) (j :num))))
                     ((real_of_num :num->real)
                      ((NUMERAL :num->num) (_0 :num))))
                    (((($) :real^N->num->real)
                      (((($) :real^N^N->num->real^N)
                        (((matrix_sub :real^N^N->real^N^N->real^N^N)
                          (A :real^N^N))
                         ((((%%) :real->real^N^N->real^N^N) (x :real))
                          ((mat :num->real^N^N)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num))))))) (i' :num)))
                     (l :num))))))) ((p :num->num) (i' :num)))))))
          (((sum :(num->bool)->(num->real)->real)
            ((((..) :num->num->num->bool)
              ((NUMERAL :num->num) (_0 :num)))
             ((((-) :num->num->num)
               ((dimindex :(N->bool)->num) (UNIV :N->bool)))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           (\(i :num).
            (((real_mul :real->real->real) ((c :num->real) (i :num)))
             (((real_pow :real->num->real) (x :real)) (i :num))))))))))))) [sufficient3]
  proof
    let p be num->num;
    assume p permutes 1..dimindex (:N) [hyp2];
    1..dimindex (:N) = i INSERT ((1..dimindex (:N)) DELETE i) [first] by (REWRITE_TAC [EXTENSION; IN_INSERT; IN_DELETE; IN_NUMSEG] THEN ASM_ARITH_TAC), hyp, hyp2;
    (((?) :((num->real)->bool)->bool)
     (\(c :num->real).
      (((!) :(real->bool)->bool)
       (\(x :real).
        ((((=) :real->real->bool)
          (((product :(num->bool)->(num->real)->real)
            ((((INSERT) :num->(num->bool)->num->bool) (i :num))
             ((((DELETE) :(num->bool)->num->num->bool)
               ((((..) :num->num->num->bool)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                ((dimindex :(N->bool)->num) (UNIV :N->bool)))) (i :num))))
           (\(i' :num).
            (((($) :real^N->num->real)
              (((lambda) :(num->real)->real^N)
               (\(l :num).
                ((((COND :bool->real->real->real)
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool) (i' :num)) (i :num)))
                    ((((=) :num->num->bool) (l :num)) (j :num))))
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                 ((((COND :bool->real->real->real)
                    ((((\/) :bool->bool->bool)
                      ((((=) :num->num->bool) (i' :num)) (i :num)))
                     ((((=) :num->num->bool) (l :num)) (j :num))))
                   ((real_of_num :num->real)
                    ((NUMERAL :num->num) (_0 :num))))
                  (((($) :real^N->num->real)
                    (((($) :real^N^N->num->real^N)
                      (((matrix_sub :real^N^N->real^N^N->real^N^N)
                        (A :real^N^N))
                       ((((%%) :real->real^N^N->real^N^N) (x :real))
                        ((mat :num->real^N^N)
                         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                     (i' :num))) (l :num))))))) ((p :num->num) (i' :num))))))
         (((sum :(num->bool)->(num->real)->real)
           ((((..) :num->num->num->bool) ((NUMERAL :num->num) (_0 :num)))
            ((((-) :num->num->num)
              ((dimindex :(N->bool)->num) (UNIV :N->bool)))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          (\(i :num).
           (((real_mul :real->real->real) ((c :num->real) (i :num)))
            (((real_pow :real->num->real) (x :real)) (i :num)))))))))) [second]
    proof
      now [sufficient11]
        let k be num;
        thus ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((<=) :num->num->bool)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (k :num)))
             ((((<=) :num->num->bool) (k :num))
              ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
           (((~) :bool->bool) ((((=) :num->num->bool) (k :num)) (i :num)))))
         (((?) :(real->bool)->bool)
          (\(c :real).
           (((?) :(real->bool)->bool)
            (\(d :real).
             (((!) :(real->bool)->bool)
              (\(x :real).
               ((((=) :real->real->bool)
                 (((($) :real^N->num->real)
                   (((lambda) :(num->real)->real^N)
                    (\(l :num).
                     ((((COND :bool->real->real->real)
                        ((((/\) :bool->bool->bool)
                          ((((=) :num->num->bool) (k :num)) (i :num)))
                         ((((=) :num->num->bool) (l :num)) (j :num))))
                       ((real_of_num :num->real)
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                      ((((COND :bool->real->real->real)
                         ((((\/) :bool->bool->bool)
                           ((((=) :num->num->bool) (k :num)) (i :num)))
                          ((((=) :num->num->bool) (l :num)) (j :num))))
                        ((real_of_num :num->real)
                         ((NUMERAL :num->num) (_0 :num))))
                       (((($) :real^N->num->real)
                         (((($) :real^N^N->num->real^N)
                           (((matrix_sub :real^N^N->real^N^N->real^N^N)
                             (A :real^N^N))
                            ((((%%) :real->real^N^N->real^N^N) (x :real))
                             ((mat :num->real^N^N)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))) (k :num)))
                        (l :num))))))) ((p :num->num) (k :num))))
                (((real_add :real->real->real) (c :real))
                 (((real_mul :real->real->real) (d :real)) (x :real)))))))))))
        proof
          assume (1 <= k /\ k <= dimindex (:N)) /\ ~(k = i) [hyp3];
          p k IN 1..dimindex (:N) [first2] by ASM_MESON_TAC [PERMUTES_IN_IMAGE; IN_NUMSEG], hyp, hyp2, hyp3;
          ((((==>) :bool->bool->bool)
            ((((IN) :num->(num->bool)->bool) ((p :num->num) (k :num)))
             ((((..) :num->num->num->bool)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
           (((?) :(real->bool)->bool)
            (\(c :real).
             (((?) :(real->bool)->bool)
              (\(d :real).
               (((!) :(real->bool)->bool)
                (\(x :real).
                 ((((=) :real->real->bool)
                   (((($) :real^N->num->real)
                     (((lambda) :(num->real)->real^N)
                      (\(l :num).
                       ((((COND :bool->real->real->real)
                          ((((/\) :bool->bool->bool)
                            ((((=) :num->num->bool) (k :num)) (i :num)))
                           ((((=) :num->num->bool) (l :num)) (j :num))))
                         ((real_of_num :num->real)
                          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                        ((((COND :bool->real->real->real)
                           ((((\/) :bool->bool->bool)
                             ((((=) :num->num->bool) (k :num)) (i :num)))
                            ((((=) :num->num->bool) (l :num)) (j :num))))
                          ((real_of_num :num->real)
                           ((NUMERAL :num->num) (_0 :num))))
                         (((($) :real^N->num->real)
                           (((($) :real^N^N->num->real^N)
                             (((matrix_sub :real^N^N->real^N^N->real^N^N)
                               (A :real^N^N))
                              ((((%%) :real->real^N^N->real^N^N) (x :real))
                               ((mat :num->real^N^N)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))) (k :num)))
                          (l :num))))))) ((p :num->num) (k :num))))
                  (((real_add :real->real->real) (c :real))
                   (((real_mul :real->real->real) (d :real)) (x :real))))))))))) [second2]
          proof
            1 <= p k /\ p k <= dimindex (:N)
            ==> (exists c d.
                     forall x.
                         (if p k = j then &0 else (A - x %% mat 1)$k$p k) =
                         c + d * x) [sufficient12]
            proof
              assume 1 <= p k /\ p k <= dimindex (:N) [hyp4];
              cases;
              suppose p k = j [case_hyp];
                exists c d. forall x. &0 = c + d * x [sufficient13] by (REPEAT (EXISTS_TAC `&0`) THEN REAL_ARITH_TAC), hyp, hyp2, hyp3, hyp4, case_hyp;
              qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, case_hyp, sufficient13;
              suppose ~(p k = j) [case_hyp2];
                exists c d.
                    forall x. A$k$p k - x * (if k = p k then &1 else &0) = c + d * x [sufficient15] by (REWRITE_TAC [REAL_ARITH `a - x * d:real = a + (--d) * x`] THEN MESON_TAC []), hyp, hyp2, hyp3, hyp4, case_hyp2;
                exists c d. forall x. (A - x %% mat 1)$k$p k = c + d * x [sufficient14] by ASM_SIMP_TAC [MATRIX_SUB_COMPONENT; MATRIX_CMUL_COMPONENT; MAT_COMPONENT], hyp, hyp2, hyp3, hyp4, case_hyp2, sufficient15;
              qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, case_hyp2, sufficient14;
            end;
          qed by ASM_SIMP_TAC [IN_NUMSEG; LAMBDA_BETA], hyp, hyp2, hyp3, sufficient12;
        qed by SUBGOAL_THEN `(p:num->num) k IN 1..dimindex(:N)` MP_TAC, hyp, hyp2, hyp3, first2, second2;
      end;
      (((!) :(num->bool)->bool)
       (\(a :num).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((<=) :num->num->bool)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (a :num)))
             ((((<=) :num->num->bool) (a :num))
              ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
           (((~) :bool->bool) ((((=) :num->num->bool) (a :num)) (i :num)))))
         (((?) :(real->bool)->bool)
          (\(c :real).
           (((?) :(real->bool)->bool)
            (\(d :real).
             (((!) :(real->bool)->bool)
              (\(x :real).
               ((((=) :real->real->bool)
                 (((($) :real^N->num->real)
                   (((lambda) :(num->real)->real^N)
                    (\(l :num).
                     ((((COND :bool->real->real->real)
                        ((((/\) :bool->bool->bool)
                          ((((=) :num->num->bool) (a :num)) (i :num)))
                         ((((=) :num->num->bool) (l :num)) (j :num))))
                       ((real_of_num :num->real)
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                      ((((COND :bool->real->real->real)
                         ((((\/) :bool->bool->bool)
                           ((((=) :num->num->bool) (a :num)) (i :num)))
                          ((((=) :num->num->bool) (l :num)) (j :num))))
                        ((real_of_num :num->real)
                         ((NUMERAL :num->num) (_0 :num))))
                       (((($) :real^N->num->real)
                         (((($) :real^N^N->num->real^N)
                           (((matrix_sub :real^N^N->real^N^N->real^N^N)
                             (A :real^N^N))
                            ((((%%) :real->real^N^N->real^N^N) (x :real))
                             ((mat :num->real^N^N)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))) (a :num)))
                        (l :num))))))) ((p :num->num) (a :num))))
                (((real_add :real->real->real) (c :real))
                 (((real_mul :real->real->real) (d :real)) (x :real))))))))))))) [sufficient10] by X_GEN_TAC `k:num`, hyp, hyp2, sufficient11;
      ((((/\) :bool->bool->bool)
        (((!) :(num->bool)->bool)
         (\(a :num).
          ((((==>) :bool->bool->bool)
            ((((IN) :num->(num->bool)->bool) (a :num))
             ((((DELETE) :(num->bool)->num->num->bool)
               ((((..) :num->num->num->bool)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                ((dimindex :(N->bool)->num) (UNIV :N->bool)))) (i :num))))
           (((?) :(real->bool)->bool)
            (\(c :real).
             (((?) :(real->bool)->bool)
              (\(d :real).
               (((!) :(real->bool)->bool)
                (\(x :real).
                 ((((=) :real->real->bool)
                   (((($) :real^N->num->real)
                     (((lambda) :(num->real)->real^N)
                      (\(l :num).
                       ((((COND :bool->real->real->real)
                          ((((/\) :bool->bool->bool)
                            ((((=) :num->num->bool) (a :num)) (i :num)))
                           ((((=) :num->num->bool) (l :num)) (j :num))))
                         ((real_of_num :num->real)
                          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                        ((((COND :bool->real->real->real)
                           ((((\/) :bool->bool->bool)
                             ((((=) :num->num->bool) (a :num)) (i :num)))
                            ((((=) :num->num->bool) (l :num)) (j :num))))
                          ((real_of_num :num->real)
                           ((NUMERAL :num->num) (_0 :num))))
                         (((($) :real^N->num->real)
                           (((($) :real^N^N->num->real^N)
                             (((matrix_sub :real^N^N->real^N^N->real^N^N)
                               (A :real^N^N))
                              ((((%%) :real->real^N^N->real^N^N) (x :real))
                               ((mat :num->real^N^N)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))) (a :num)))
                          (l :num))))))) ((p :num->num) (a :num))))
                  (((real_add :real->real->real) (c :real))
                   (((real_mul :real->real->real) (d :real)) (x :real))))))))))))))
       ((((<=) :num->num->bool)
         ((((COND :bool->num->num->num)
            ((((IN) :num->(num->bool)->bool) (i :num))
             ((((..) :num->num->num->bool)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
           ((((-) :num->num->num)
             ((CARD :(num->bool)->num)
              ((((..) :num->num->num->bool)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
               ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          ((CARD :(num->bool)->num)
           ((((..) :num->num->num->bool)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
            ((dimindex :(N->bool)->num) (UNIV :N->bool))))))
        ((((-) :num->num->num) ((dimindex :(N->bool)->num) (UNIV :N->bool)))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))) [sufficient9] by ASM_REWRITE_TAC [IN_NUMSEG; IN_DELETE; CARD_NUMSEG_1; LE_REFL], hyp, hyp2, sufficient10;
      ((((/\) :bool->bool->bool)
        ((FINITE :(num->bool)->bool)
         ((((DELETE) :(num->bool)->num->num->bool)
           ((((..) :num->num->num->bool)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
            ((dimindex :(N->bool)->num) (UNIV :N->bool)))) (i :num))))
       ((((/\) :bool->bool->bool)
         (((!) :(num->bool)->bool)
          (\(a :num).
           ((((==>) :bool->bool->bool)
             ((((IN) :num->(num->bool)->bool) (a :num))
              ((((DELETE) :(num->bool)->num->num->bool)
                ((((..) :num->num->num->bool)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                 ((dimindex :(N->bool)->num) (UNIV :N->bool)))) (i :num))))
            (((?) :(real->bool)->bool)
             (\(c :real).
              (((?) :(real->bool)->bool)
               (\(d :real).
                (((!) :(real->bool)->bool)
                 (\(x :real).
                  ((((=) :real->real->bool)
                    ((\(i' :num).
                      (((($) :real^N->num->real)
                        (((lambda) :(num->real)->real^N)
                         (\(l :num).
                          ((((COND :bool->real->real->real)
                             ((((/\) :bool->bool->bool)
                               ((((=) :num->num->bool) (i' :num)) (i :num)))
                              ((((=) :num->num->bool) (l :num)) (j :num))))
                            ((real_of_num :num->real)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))))
                           ((((COND :bool->real->real->real)
                              ((((\/) :bool->bool->bool)
                                ((((=) :num->num->bool) (i' :num)) (i :num)))
                               ((((=) :num->num->bool) (l :num)) (j :num))))
                             ((real_of_num :num->real)
                              ((NUMERAL :num->num) (_0 :num))))
                            (((($) :real^N->num->real)
                              (((($) :real^N^N->num->real^N)
                                (((matrix_sub :real^N^N->real^N^N->real^N^N)
                                  (A :real^N^N))
                                 ((((%%) :real->real^N^N->real^N^N)
                                   (x :real))
                                  ((mat :num->real^N^N)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))))
                               (i' :num))) (l :num)))))))
                       ((p :num->num) (i' :num)))) (a :num)))
                   (((real_add :real->real->real) (c :real))
                    (((real_mul :real->real->real) (d :real)) (x :real))))))))))))))
        ((((<=) :num->num->bool)
          ((CARD :(num->bool)->num)
           ((((DELETE) :(num->bool)->num->num->bool)
             ((((..) :num->num->num->bool)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              ((dimindex :(N->bool)->num) (UNIV :N->bool)))) (i :num))))
         ((((-) :num->num->num) ((dimindex :(N->bool)->num) (UNIV :N->bool)))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))) [sufficient8] by SIMP_TAC [CARD_DELETE; FINITE_DELETE; FINITE_NUMSEG], hyp, hyp2, sufficient9;
      (((?) :((num->real)->bool)->bool)
       (\(c :num->real).
        (((!) :(real->bool)->bool)
         (\(x :real).
          ((((=) :real->real->bool)
            (((product :(num->bool)->(num->real)->real)
              ((((DELETE) :(num->bool)->num->num->bool)
                ((((..) :num->num->num->bool)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                 ((dimindex :(N->bool)->num) (UNIV :N->bool)))) (i :num)))
             (\(i' :num).
              (((($) :real^N->num->real)
                (((lambda) :(num->real)->real^N)
                 (\(l :num).
                  ((((COND :bool->real->real->real)
                     ((((/\) :bool->bool->bool)
                       ((((=) :num->num->bool) (i' :num)) (i :num)))
                      ((((=) :num->num->bool) (l :num)) (j :num))))
                    ((real_of_num :num->real)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                   ((((COND :bool->real->real->real)
                      ((((\/) :bool->bool->bool)
                        ((((=) :num->num->bool) (i' :num)) (i :num)))
                       ((((=) :num->num->bool) (l :num)) (j :num))))
                     ((real_of_num :num->real)
                      ((NUMERAL :num->num) (_0 :num))))
                    (((($) :real^N->num->real)
                      (((($) :real^N^N->num->real^N)
                        (((matrix_sub :real^N^N->real^N^N->real^N^N)
                          (A :real^N^N))
                         ((((%%) :real->real^N^N->real^N^N) (x :real))
                          ((mat :num->real^N^N)
                           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                       (i' :num))) (l :num))))))) ((p :num->num) (i' :num))))))
           (((sum :(num->bool)->(num->real)->real)
             ((((..) :num->num->num->bool) ((NUMERAL :num->num) (_0 :num)))
              ((((-) :num->num->num)
                ((dimindex :(N->bool)->num) (UNIV :N->bool)))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            (\(i :num).
             (((real_mul :real->real->real) ((c :num->real) (i :num)))
              (((real_pow :real->num->real) (x :real)) (i :num)))))))))) [sufficient7] by MATCH_MP_TAC POLYFUN_N_PRODUCT, sufficient8;
      (((?) :((num->real)->bool)->bool)
       (\(c :num->real).
        (((!) :(real->bool)->bool)
         (\(x :real).
          ((((=) :real->real->bool)
            (((real_mul :real->real->real)
              (((($) :real^N->num->real)
                (((lambda) :(num->real)->real^N)
                 (\(l :num).
                  ((((COND :bool->real->real->real)
                     ((((=) :num->num->bool) (l :num)) (j :num)))
                    ((real_of_num :num->real)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                   ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))))
               ((p :num->num) (i :num))))
             (((product :(num->bool)->(num->real)->real)
               ((((DELETE) :(num->bool)->num->num->bool)
                 ((((..) :num->num->num->bool)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                  ((dimindex :(N->bool)->num) (UNIV :N->bool)))) (i :num)))
              (\(i' :num).
               (((($) :real^N->num->real)
                 (((lambda) :(num->real)->real^N)
                  (\(l :num).
                   ((((COND :bool->real->real->real)
                      ((((/\) :bool->bool->bool)
                        ((((=) :num->num->bool) (i' :num)) (i :num)))
                       ((((=) :num->num->bool) (l :num)) (j :num))))
                     ((real_of_num :num->real)
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                    ((((COND :bool->real->real->real)
                       ((((\/) :bool->bool->bool)
                         ((((=) :num->num->bool) (i' :num)) (i :num)))
                        ((((=) :num->num->bool) (l :num)) (j :num))))
                      ((real_of_num :num->real)
                       ((NUMERAL :num->num) (_0 :num))))
                     (((($) :real^N->num->real)
                       (((($) :real^N^N->num->real^N)
                         (((matrix_sub :real^N^N->real^N^N->real^N^N)
                           (A :real^N^N))
                          ((((%%) :real->real^N^N->real^N^N) (x :real))
                           ((mat :num->real^N^N)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num))))))) (i' :num)))
                      (l :num))))))) ((p :num->num) (i' :num)))))))
           (((sum :(num->bool)->(num->real)->real)
             ((((..) :num->num->num->bool) ((NUMERAL :num->num) (_0 :num)))
              ((((-) :num->num->num)
                ((dimindex :(N->bool)->num) (UNIV :N->bool)))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            (\(i :num).
             (((real_mul :real->real->real) ((c :num->real) (i :num)))
              (((real_pow :real->num->real) (x :real)) (i :num)))))))))) [sufficient6] by MATCH_MP_TAC POLYFUN_N_CMUL, sufficient7;
      (((?) :((num->real)->bool)->bool)
       (\(c :num->real).
        (((!) :(real->bool)->bool)
         (\(x :real).
          ((((=) :real->real->bool)
            ((((COND :bool->real->real->real)
               ((((IN) :num->(num->bool)->bool) (i :num))
                ((((DELETE) :(num->bool)->num->num->bool)
                  ((((..) :num->num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   ((dimindex :(N->bool)->num) (UNIV :N->bool)))) (i :num))))
              (((product :(num->bool)->(num->real)->real)
                ((((DELETE) :(num->bool)->num->num->bool)
                  ((((..) :num->num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   ((dimindex :(N->bool)->num) (UNIV :N->bool)))) (i :num)))
               (\(i' :num).
                (((($) :real^N->num->real)
                  (((lambda) :(num->real)->real^N)
                   (\(l :num).
                    ((((COND :bool->real->real->real)
                       ((((/\) :bool->bool->bool)
                         ((((=) :num->num->bool) (i' :num)) (i :num)))
                        ((((=) :num->num->bool) (l :num)) (j :num))))
                      ((real_of_num :num->real)
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                     ((((COND :bool->real->real->real)
                        ((((\/) :bool->bool->bool)
                          ((((=) :num->num->bool) (i' :num)) (i :num)))
                         ((((=) :num->num->bool) (l :num)) (j :num))))
                       ((real_of_num :num->real)
                        ((NUMERAL :num->num) (_0 :num))))
                      (((($) :real^N->num->real)
                        (((($) :real^N^N->num->real^N)
                          (((matrix_sub :real^N^N->real^N^N->real^N^N)
                            (A :real^N^N))
                           ((((%%) :real->real^N^N->real^N^N) (x :real))
                            ((mat :num->real^N^N)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num))))))) (i' :num)))
                       (l :num))))))) ((p :num->num) (i' :num))))))
             (((real_mul :real->real->real)
               (((($) :real^N->num->real)
                 (((lambda) :(num->real)->real^N)
                  (\(l :num).
                   ((((COND :bool->real->real->real)
                      ((((=) :num->num->bool) (l :num)) (j :num)))
                     ((real_of_num :num->real)
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                    ((real_of_num :num->real)
                     ((NUMERAL :num->num) (_0 :num)))))))
                ((p :num->num) (i :num))))
              (((product :(num->bool)->(num->real)->real)
                ((((DELETE) :(num->bool)->num->num->bool)
                  ((((..) :num->num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   ((dimindex :(N->bool)->num) (UNIV :N->bool)))) (i :num)))
               (\(i' :num).
                (((($) :real^N->num->real)
                  (((lambda) :(num->real)->real^N)
                   (\(l :num).
                    ((((COND :bool->real->real->real)
                       ((((/\) :bool->bool->bool)
                         ((((=) :num->num->bool) (i' :num)) (i :num)))
                        ((((=) :num->num->bool) (l :num)) (j :num))))
                      ((real_of_num :num->real)
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                     ((((COND :bool->real->real->real)
                        ((((\/) :bool->bool->bool)
                          ((((=) :num->num->bool) (i' :num)) (i :num)))
                         ((((=) :num->num->bool) (l :num)) (j :num))))
                       ((real_of_num :num->real)
                        ((NUMERAL :num->num) (_0 :num))))
                      (((($) :real^N->num->real)
                        (((($) :real^N^N->num->real^N)
                          (((matrix_sub :real^N^N->real^N^N->real^N^N)
                            (A :real^N^N))
                           ((((%%) :real->real^N^N->real^N^N) (x :real))
                            ((mat :num->real^N^N)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num))))))) (i' :num)))
                       (l :num))))))) ((p :num->num) (i' :num))))))))
           (((sum :(num->bool)->(num->real)->real)
             ((((..) :num->num->num->bool) ((NUMERAL :num->num) (_0 :num)))
              ((((-) :num->num->num)
                ((dimindex :(N->bool)->num) (UNIV :N->bool)))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            (\(i :num).
             (((real_mul :real->real->real) ((c :num->real) (i :num)))
              (((real_pow :real->num->real) (x :real)) (i :num)))))))))) [sufficient5] by ASM_REWRITE_TAC [IN_DELETE; IN_NUMSEG], hyp, hyp2, sufficient6;
    qed by SIMP_TAC [PRODUCT_CLAUSES; FINITE_DELETE; FINITE_NUMSEG], hyp, hyp2, sufficient5;
    (((?) :((num->real)->bool)->bool)
     (\(c :num->real).
      (((!) :(real->bool)->bool)
       (\(x :real).
        ((((=) :real->real->bool)
          (((product :(num->bool)->(num->real)->real)
            ((((..) :num->num->num->bool)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
             ((dimindex :(N->bool)->num) (UNIV :N->bool))))
           (\(i' :num).
            (((($) :real^N->num->real)
              (((lambda) :(num->real)->real^N)
               (\(l :num).
                ((((COND :bool->real->real->real)
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool) (i' :num)) (i :num)))
                    ((((=) :num->num->bool) (l :num)) (j :num))))
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                 ((((COND :bool->real->real->real)
                    ((((\/) :bool->bool->bool)
                      ((((=) :num->num->bool) (i' :num)) (i :num)))
                     ((((=) :num->num->bool) (l :num)) (j :num))))
                   ((real_of_num :num->real)
                    ((NUMERAL :num->num) (_0 :num))))
                  (((($) :real^N->num->real)
                    (((($) :real^N^N->num->real^N)
                      (((matrix_sub :real^N^N->real^N^N->real^N^N)
                        (A :real^N^N))
                       ((((%%) :real->real^N^N->real^N^N) (x :real))
                        ((mat :num->real^N^N)
                         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                     (i' :num))) (l :num))))))) ((p :num->num) (i' :num))))))
         (((sum :(num->bool)->(num->real)->real)
           ((((..) :num->num->num->bool) ((NUMERAL :num->num) (_0 :num)))
            ((((-) :num->num->num)
              ((dimindex :(N->bool)->num) (UNIV :N->bool)))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          (\(i :num).
           (((real_mul :real->real->real) ((c :num->real) (i :num)))
            (((real_pow :real->num->real) (x :real)) (i :num)))))))))) [sufficient4] by SUBGOAL_THEN
      `1..dimindex(:N) = i INSERT ((1..dimindex(:N)) DELETE i)`
      SUBST1_TAC, hyp, hyp2, first, second;
  qed by MATCH_MP_TAC POLYFUN_N_CMUL, sufficient4;
  ((((/\) :bool->bool->bool)
    ((FINITE :((num->num)->bool)->bool)
     ((GSPEC :((num->num)->bool)->(num->num)->bool)
      (\(v :num->num).
       (((?) :((num->num)->bool)->bool)
        (\(p :num->num).
         ((((SETSPEC :(num->num)->bool->(num->num)->bool) (v :num->num))
           ((((permutes) :(num->num)->(num->bool)->bool) (p :num->num))
            ((((..) :num->num->num->bool)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
             ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
          (p :num->num))))))))
   (((!) :((num->num)->bool)->bool)
    (\(a :num->num).
     ((((==>) :bool->bool->bool)
       ((((IN) :(num->num)->((num->num)->bool)->bool) (a :num->num))
        ((GSPEC :((num->num)->bool)->(num->num)->bool)
         (\(v :num->num).
          (((?) :((num->num)->bool)->bool)
           (\(p :num->num).
            ((((SETSPEC :(num->num)->bool->(num->num)->bool)
               (v :num->num))
              ((((permutes) :(num->num)->(num->bool)->bool)
                (p :num->num))
               ((((..) :num->num->num->bool)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
             (p :num->num))))))))
      (((?) :((num->real)->bool)->bool)
       (\(c :num->real).
        (((!) :(real->bool)->bool)
         (\(x :real).
          ((((=) :real->real->bool)
            ((\(x' :num->num).
              (((real_mul :real->real->real)
                ((sign :(num->num)->real) (x' :num->num)))
               (((product :(num->bool)->(num->real)->real)
                 ((((..) :num->num->num->bool)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                  ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                (\(i' :num).
                 (((($) :real^N->num->real)
                   (((lambda) :(num->real)->real^N)
                    (\(l :num).
                     ((((COND :bool->real->real->real)
                        ((((/\) :bool->bool->bool)
                          ((((=) :num->num->bool) (i' :num)) (i :num)))
                         ((((=) :num->num->bool) (l :num)) (j :num))))
                       ((real_of_num :num->real)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))))
                      ((((COND :bool->real->real->real)
                         ((((\/) :bool->bool->bool)
                           ((((=) :num->num->bool) (i' :num)) (i :num)))
                          ((((=) :num->num->bool) (l :num)) (j :num))))
                        ((real_of_num :num->real)
                         ((NUMERAL :num->num) (_0 :num))))
                       (((($) :real^N->num->real)
                         (((($) :real^N^N->num->real^N)
                           (((matrix_sub :real^N^N->real^N^N->real^N^N)
                             (A :real^N^N))
                            ((((%%) :real->real^N^N->real^N^N) (x :real))
                             ((mat :num->real^N^N)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num)))))))
                          (i' :num))) (l :num)))))))
                  ((x' :num->num) (i' :num))))))) (a :num->num)))
           (((sum :(num->bool)->(num->real)->real)
             ((((..) :num->num->num->bool)
               ((NUMERAL :num->num) (_0 :num)))
              ((((-) :num->num->num)
                ((dimindex :(N->bool)->num) (UNIV :N->bool)))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            (\(i :num).
             (((real_mul :real->real->real) ((c :num->real) (i :num)))
              (((real_pow :real->num->real) (x :real)) (i :num)))))))))))))) [sufficient2] by SIMP_TAC [FINITE_PERMUTATIONS; FINITE_NUMSEG; FORALL_IN_GSPEC], hyp, sufficient3;
  (((?) :((num->real)->bool)->bool)
   (\(c :num->real).
    (((!) :(real->bool)->bool)
     (\(x :real).
      ((((=) :real->real->bool)
        (((sum :((num->num)->bool)->((num->num)->real)->real)
          ((GSPEC :((num->num)->bool)->(num->num)->bool)
           (\(v :num->num).
            (((?) :((num->num)->bool)->bool)
             (\(p :num->num).
              ((((SETSPEC :(num->num)->bool->(num->num)->bool)
                 (v :num->num))
                ((((permutes) :(num->num)->(num->bool)->bool)
                  (p :num->num))
                 ((((..) :num->num->num->bool)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                  ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
               (p :num->num)))))))
         (\(x' :num->num).
          (((real_mul :real->real->real)
            ((sign :(num->num)->real) (x' :num->num)))
           (((product :(num->bool)->(num->real)->real)
             ((((..) :num->num->num->bool)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              ((dimindex :(N->bool)->num) (UNIV :N->bool))))
            (\(i' :num).
             (((($) :real^N->num->real)
               (((lambda) :(num->real)->real^N)
                (\(l :num).
                 ((((COND :bool->real->real->real)
                    ((((/\) :bool->bool->bool)
                      ((((=) :num->num->bool) (i' :num)) (i :num)))
                     ((((=) :num->num->bool) (l :num)) (j :num))))
                   ((real_of_num :num->real)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                  ((((COND :bool->real->real->real)
                     ((((\/) :bool->bool->bool)
                       ((((=) :num->num->bool) (i' :num)) (i :num)))
                      ((((=) :num->num->bool) (l :num)) (j :num))))
                    ((real_of_num :num->real)
                     ((NUMERAL :num->num) (_0 :num))))
                   (((($) :real^N->num->real)
                     (((($) :real^N^N->num->real^N)
                       (((matrix_sub :real^N^N->real^N^N->real^N^N)
                         (A :real^N^N))
                        ((((%%) :real->real^N^N->real^N^N) (x :real))
                         ((mat :num->real^N^N)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num))))))) (i' :num)))
                    (l :num))))))) ((x' :num->num) (i' :num)))))))))
       (((sum :(num->bool)->(num->real)->real)
         ((((..) :num->num->num->bool) ((NUMERAL :num->num) (_0 :num)))
          ((((-) :num->num->num)
            ((dimindex :(N->bool)->num) (UNIV :N->bool)))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
        (\(i :num).
         (((real_mul :real->real->real) ((c :num->real) (i :num)))
          (((real_pow :real->num->real) (x :real)) (i :num)))))))))) [sufficient] by MATCH_MP_TAC POLYFUN_N_SUM, sufficient2;
qed by ASM_SIMP_TAC [cofactor; LAMBDA_BETA; det], hyp, sufficient;
|miz}));;

let DETERMINANT_AS_POLYFUN = Miz3_inline.prove
 (`!A:real^N^N.
        ?c. !x. det(A - x %% mat 1) =
                sum(0..dimindex(:N)) (\i. c(i) * x pow i)`,
  ("@binding:100/cayley_hamilton.ml:201:4:DETERMINANT_AS_POLYFUN:0", {miz|!(A:real^N^N). (exists c.
    forall x.
        det (A - x %% mat 1) =
        sum (0..dimindex (:N)) (\i. c i * x pow i))
proof
  let A be real^N^N;
  forall p.
      p permutes 1..dimindex (:N)
      ==> (exists c.
               forall x.
                   sign p *
                   product (1..dimindex (:N))
                   (\i. (A - x %% mat 1)$i$p i) =
                   sum (0..dimindex (:N)) (\i. c i * x pow i)) [sufficient3]
  proof
    let p be num->num;
    assume p permutes 1..dimindex (:N) [hyp];
    now [sufficient7]
      let k be num;
      thus 1 <= k /\ k <= dimindex (:N)
      ==> (exists c d. forall x. (A - x %% mat 1)$k$p k = c + d * x)
      proof
        assume 1 <= k /\ k <= dimindex (:N) [hyp2];
        p k IN 1..dimindex (:N) [first] by ASM_MESON_TAC [PERMUTES_IN_IMAGE; IN_NUMSEG], hyp, hyp2;
        p k IN 1..dimindex (:N)
        ==> (exists c d. forall x. (A - x %% mat 1)$k$p k = c + d * x) [second]
        proof
          1 <= p k /\ p k <= dimindex (:N)
          ==> (exists c d. forall x. (A - x %% mat 1)$k$p k = c + d * x) [sufficient8]
          proof
            assume 1 <= p k /\ p k <= dimindex (:N) [hyp3];
            exists c d.
                forall x. A$k$p k - x * (if k = p k then &1 else &0) = c + d * x [sufficient9] by (REWRITE_TAC [REAL_ARITH `a - x * d:real = a + (--d) * x`] THEN MESON_TAC []), hyp, hyp2, hyp3;
          qed by ASM_SIMP_TAC [MATRIX_SUB_COMPONENT; MATRIX_CMUL_COMPONENT; MAT_COMPONENT], hyp, hyp2, hyp3, sufficient9;
        qed by ASM_SIMP_TAC [IN_NUMSEG; LAMBDA_BETA], hyp, hyp2, sufficient8;
      qed by SUBGOAL_THEN `(p:num->num) k IN 1..dimindex(:N)` MP_TAC, hyp, hyp2, first, second;
    end;
    forall a.
        1 <= a /\ a <= dimindex (:N)
        ==> (exists c d. forall x. (A - x %% mat 1)$a$p a = c + d * x) [sufficient6] by X_GEN_TAC `k:num`, hyp, sufficient7;
    FINITE (1..dimindex (:N)) /\
    (forall a.
         a IN 1..dimindex (:N)
         ==> (exists c d.
                  forall x. (\i. (A - x %% mat 1)$i$p i) a = c + d * x)) /\
    CARD (1..dimindex (:N)) <= dimindex (:N) [sufficient5] by SIMP_TAC [FINITE_NUMSEG; CARD_NUMSEG_1; LE_REFL; IN_NUMSEG], hyp, sufficient6;
    exists c.
        forall x.
            product (1..dimindex (:N)) (\i. (A - x %% mat 1)$i$p i) =
            sum (0..dimindex (:N)) (\i. c i * x pow i) [sufficient4] by MATCH_MP_TAC POLYFUN_N_PRODUCT, sufficient5;
  qed by MATCH_MP_TAC POLYFUN_N_CMUL, sufficient4;
  FINITE {p | p permutes 1..dimindex (:N)} /\
  (forall a.
       a IN {p | p permutes 1..dimindex (:N)}
       ==> (exists c.
                forall x.
                    (\p.
                         sign p *
                         product (1..dimindex (:N))
                         (\i. (A - x %% mat 1)$i$p i))
                    a =
                    sum (0..dimindex (:N)) (\i. c i * x pow i))) [sufficient2] by SIMP_TAC [FINITE_PERMUTATIONS; FINITE_NUMSEG; FORALL_IN_GSPEC], sufficient3;
  exists c.
      forall x.
          sum {p | p permutes 1..dimindex (:N)}
          (\p.
               sign p *
               product (1..dimindex (:N)) (\i. (A - x %% mat 1)$i$p i)) =
          sum (0..dimindex (:N)) (\i. c i * x pow i) [sufficient] by MATCH_MP_TAC POLYFUN_N_SUM, sufficient2;
qed by REWRITE_TAC [det], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence define characteristic polynomial coefficients.                      *)
(* ------------------------------------------------------------------------- *)

let char_poly = new_specification ["char_poly"]
  (REWRITE_RULE[SKOLEM_THM] DETERMINANT_AS_POLYFUN);;

(* ------------------------------------------------------------------------- *)
(* Now the Cayley-Hamilton proof.                                            *)
(* ------------------------------------------------------------------------- *)

let COFACTOR_AS_MATRIC_POLYNOMIAL = Miz3_inline.prove
 (`!A:real^N^N. ?C.
      !x. cofactor(A - x %% mat 1) =
          msum(0..dimindex(:N)-1) (\i. x pow i %% C i)`,
  ("@binding:100/cayley_hamilton.ml:229:4:COFACTOR_AS_MATRIC_POLYNOMIAL:0", {miz|!(A:real^N^N).
    ?(C:num->real^N^N).
        !(x:real).
            (cofactor:real^N^N->real^N^N)
            ((matrix_sub:real^N^N->real^N^N->real^N^N) (A:real^N^N)
            ((x:real) %% (mat:num->real^N^N) 1)) =
            (msum:(num->bool)->(num->real^N^N)->real^N^N)
            (0..(dimindex:(N->bool)->num) (:N) - 1)
            (\(i:num).
                 (real_pow:real->num->real) (x:real) (i:num) %%
                 (C:num->real^N^N) (i:num)) [1]
proof
  let A be real^N^N;
  !(c:(num->real)^N^N).
      (!(i:num).
           1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
           ==> (!(j:num).
                    1 <= (j:num) /\
                    (j:num) <= (dimindex:(N->bool)->num) (:N)
                    ==> (!(x:real).
                             (cofactor:real^N^N->real^N^N)
                             ((matrix_sub:real^N^N->real^N^N->real^N^N)
                              (A:real^N^N)
                             ((x:real) %% (mat:num->real^N^N) 1))$
                             (i:num)$
                             (j:num) =
                             (sum:(num->bool)->(num->real)->real)
                             (0..(dimindex:(N->bool)->num) (:N) - 1)
                             (\(i':num).
                                  (real_mul:real->real->real)
                                  (((c:(num->real)^N^N)$
                                    (i:num)$
                                    (j:num))
                                  (i':num))
                                  ((real_pow:real->num->real) (x:real)
                                  (i':num))))))
      ==> (?(C:num->real^N^N).
               !(x:real) (i:num).
                   1 <= (i:num) /\
                   (i:num) <= (dimindex:(N->bool)->num) (:N)
                   ==> (!(i':num).
                            1 <= (i':num) /\
                            (i':num) <= (dimindex:(N->bool)->num) (:N)
                            ==> (cofactor:real^N^N->real^N^N)
                                ((matrix_sub:real^N^N->real^N^N->real^N^N)
                                 (A:real^N^N)
                                ((x:real) %% (mat:num->real^N^N) 1))$
                                (i:num)$
                                (i':num) =
                                (sum:(num->bool)->(num->real)->real)
                                (0..(dimindex:(N->bool)->num) (:N) - 1)
                                (\(x':num).
                                     ((real_pow:real->num->real)
                                      (x:real)
                                      (x':num) %%
                                      (C:num->real^N^N) (x':num))$
                                     (i:num)$
                                     (i':num)))) [2]
  proof
    let c be (num->real)^N^N;
    assume !(i:num).
               1 <= (i:num) /\
               (i:num) <= (dimindex:(N->bool)->num) (:N)
               ==> (!(j:num).
                        1 <= (j:num) /\
                        (j:num) <= (dimindex:(N->bool)->num) (:N)
                        ==> (!(x:real).
                                 (cofactor:real^N^N->real^N^N)
                                 ((matrix_sub:real^N^N->real^N^N->real^N^N)
                                  (A:real^N^N)
                                 ((x:real) %% (mat:num->real^N^N) 1))$
                                 (i:num)$
                                 (j:num) =
                                 (sum:(num->bool)->(num->real)->real)
                                 (0..
                                  (dimindex:(N->bool)->num) (:N) - 1)
                                 (\(i':num).
                                      (real_mul:real->real->real)
                                      (((c:(num->real)^N^N)$
                                        (i:num)$
                                        (j:num))
                                      (i':num))
                                      ((real_pow:real->num->real)
                                       (x:real)
                                      (i':num))))) [3];
    (((!) :(real->bool)->bool)
    (\(x :real).
    (((!) :(num->bool)->bool)
    (\(i :num).
    ((((==>) :bool->bool->bool)
    ((((/\) :bool->bool->bool)
    ((((<=) :num->num->bool)
    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (i :num)))
    ((((<=) :num->num->bool) (i :num))
    ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
    (((!) :(num->bool)->bool)
    (\(i' :num).
    ((((==>) :bool->bool->bool)
    ((((/\) :bool->bool->bool)
     ((((<=) :num->num->bool)
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (i' :num)))
    ((((<=) :num->num->bool) (i' :num))
     ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
    ((((=) :real->real->bool)
    (((($) :real^N->num->real)
      (((($) :real^N^N->num->real^N)
        ((cofactor :real^N^N->real^N^N)
         (((matrix_sub :real^N^N->real^N^N->real^N^N) (A :real^N^N))
          ((((%%) :real->real^N^N->real^N^N) (x :real))
           ((mat :num->real^N^N)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
       (i :num))) (i' :num)))
    (((sum :(num->bool)->(num->real)->real)
     ((((..) :num->num->num->bool) ((NUMERAL :num->num) (_0 :num)))
      ((((-) :num->num->num)
        ((dimindex :(N->bool)->num) (UNIV :N->bool)))
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
    (\(x' :num).
     (((($) :real^N->num->real)
       (((($) :real^N^N->num->real^N)
         ((((%%) :real->real^N^N->real^N^N)
           (((real_pow :real->num->real) (x :real)) (x' :num)))
          ((\(i :num).
            (((lambda) :(num->real^N)->real^N^N)
             (\(j :num).
              (((lambda) :(num->real)->real^N)
               (\(k :num).
                ((((($) :(num->real)^N->num->num->real)
                   (((($) :(num->real)^N^N->num->(num->real)^N)
                     (c :(num->real)^N^N)) (j :num))) (k :num))
                 (i :num))))))) (x' :num)))) (i :num))) (i' :num))))))))))))) [4]
    proof
      let x be real;
      let i be num;
      ((((==>) :bool->bool->bool)
        ((((<=) :num->num->bool) (i :num))
         ((dimindex :(N->bool)->num) (UNIV :N->bool))))
       ((((==>) :bool->bool->bool)
         ((((<=) :num->num->bool)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          (i :num)))
        (((!) :(num->bool)->bool)
         (\(i' :num).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((<=) :num->num->bool)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
               (i' :num)))
             ((((<=) :num->num->bool) (i' :num))
              ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
           ((((=) :real->real->bool)
             (((($) :real^N->num->real)
               (((($) :real^N^N->num->real^N)
                 ((cofactor :real^N^N->real^N^N)
                  (((matrix_sub :real^N^N->real^N^N->real^N^N)
                    (A :real^N^N))
                   ((((%%) :real->real^N^N->real^N^N) (x :real))
                    ((mat :num->real^N^N)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
                (i :num))) (i' :num)))
            (((sum :(num->bool)->(num->real)->real)
              ((((..) :num->num->num->bool)
                ((NUMERAL :num->num) (_0 :num)))
               ((((-) :num->num->num)
                 ((dimindex :(N->bool)->num) (UNIV :N->bool)))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
             (\(x' :num).
              (((($) :real^N->num->real)
                (((($) :real^N^N->num->real^N)
                  ((((%%) :real->real^N^N->real^N^N)
                    (((real_pow :real->num->real) (x :real)) (x' :num)))
                   ((\(i :num).
                     (((lambda) :(num->real^N)->real^N^N)
                      (\(j :num).
                       (((lambda) :(num->real)->real^N)
                        (\(k :num).
                         ((((($) :(num->real)^N->num->num->real)
                            (((($) :(num->real)^N^N->num->(num->real)^N)
                              (c :(num->real)^N^N)) (j :num)))
                           (k :num)) (i :num))))))) (x' :num))))
                 (i :num))) (i' :num)))))))))) [5]
      proof
        assume (i:num) <= (dimindex:(N->bool)->num) (:N) [6];
        assume 1 <= (i:num) [7];
        (((!) :(num->bool)->bool)
         (\(j :num).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((<=) :num->num->bool)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
               (j :num)))
             ((((<=) :num->num->bool) (j :num))
              ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
           ((((=) :real->real->bool)
             (((($) :real^N->num->real)
               (((($) :real^N^N->num->real^N)
                 ((cofactor :real^N^N->real^N^N)
                  (((matrix_sub :real^N^N->real^N^N->real^N^N)
                    (A :real^N^N))
                   ((((%%) :real->real^N^N->real^N^N) (x :real))
                    ((mat :num->real^N^N)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
                (i :num))) (j :num)))
            (((sum :(num->bool)->(num->real)->real)
              ((((..) :num->num->num->bool)
                ((NUMERAL :num->num) (_0 :num)))
               ((((-) :num->num->num)
                 ((dimindex :(N->bool)->num) (UNIV :N->bool)))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
             (\(x' :num).
              (((($) :real^N->num->real)
                (((($) :real^N^N->num->real^N)
                  ((((%%) :real->real^N^N->real^N^N)
                    (((real_pow :real->num->real) (x :real)) (x' :num)))
                   ((\(i :num).
                     (((lambda) :(num->real^N)->real^N^N)
                      (\(j :num).
                       (((lambda) :(num->real)->real^N)
                        (\(k :num).
                         ((((($) :(num->real)^N->num->num->real)
                            (((($) :(num->real)^N^N->num->(num->real)^N)
                              (c :(num->real)^N^N)) (j :num)))
                           (k :num)) (i :num))))))) (x' :num))))
                 (i :num))) (j :num)))))))) [8]
        proof
          let j be num;
          ((((==>) :bool->bool->bool)
            ((((<=) :num->num->bool) (j :num))
             ((dimindex :(N->bool)->num) (UNIV :N->bool))))
           ((((==>) :bool->bool->bool)
             ((((<=) :num->num->bool)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              (j :num)))
            ((((=) :real->real->bool)
              (((($) :real^N->num->real)
                (((($) :real^N^N->num->real^N)
                  ((cofactor :real^N^N->real^N^N)
                   (((matrix_sub :real^N^N->real^N^N->real^N^N)
                     (A :real^N^N))
                    ((((%%) :real->real^N^N->real^N^N) (x :real))
                     ((mat :num->real^N^N)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))))))) (i :num)))
               (j :num)))
             (((sum :(num->bool)->(num->real)->real)
               ((((..) :num->num->num->bool)
                 ((NUMERAL :num->num) (_0 :num)))
                ((((-) :num->num->num)
                  ((dimindex :(N->bool)->num) (UNIV :N->bool)))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              (\(x' :num).
               (((($) :real^N->num->real)
                 (((($) :real^N^N->num->real^N)
                   ((((%%) :real->real^N^N->real^N^N)
                     (((real_pow :real->num->real) (x :real))
                      (x' :num)))
                    ((\(i :num).
                      (((lambda) :(num->real^N)->real^N^N)
                       (\(j :num).
                        (((lambda) :(num->real)->real^N)
                         (\(k :num).
                          ((((($) :(num->real)^N->num->num->real)
                             (((($) :(num->real)^N^N->num->(num->real)^N)
                               (c :(num->real)^N^N)) (j :num)))
                            (k :num)) (i :num))))))) (x' :num))))
                  (i :num))) (j :num))))))) [9]
          proof
            assume (j:num) <= (dimindex:(N->bool)->num) (:N) [10];
            assume 1 <= (j:num) [11];
            (((!) :(num->bool)->bool)
             (\(i' :num).
              ((((==>) :bool->bool->bool)
                ((((<=) :num->num->bool) (i' :num))
                 ((((-) :num->num->num)
                   ((dimindex :(N->bool)->num) (UNIV :N->bool)))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((((==>) :bool->bool->bool)
                 ((((<=) :num->num->bool)
                   ((NUMERAL :num->num) (_0 :num))) (i' :num)))
                ((((=) :real->real->bool)
                  ((\(i' :num).
                    (((real_mul :real->real->real)
                      ((((($) :(num->real)^N->num->num->real)
                         (((($) :(num->real)^N^N->num->(num->real)^N)
                           (c :(num->real)^N^N)) (i :num))) (j :num))
                       (i' :num)))
                     (((real_pow :real->num->real) (x :real))
                      (i' :num)))) (i' :num)))
                 ((\(x' :num).
                   (((($) :real^N->num->real)
                     (((($) :real^N^N->num->real^N)
                       ((((%%) :real->real^N^N->real^N^N)
                         (((real_pow :real->num->real) (x :real))
                          (x' :num)))
                        (((lambda) :(num->real^N)->real^N^N)
                         (\(j :num).
                          (((lambda) :(num->real)->real^N)
                           (\(k :num).
                            ((((($) :(num->real)^N->num->num->real)
                               (((($) :(num->real)^N^N->num->(num->real)^N)
                                 (c :(num->real)^N^N)) (j :num)))
                              (k :num)) (x' :num)))))))) (i :num)))
                    (j :num))) (i' :num))))))) [12]
            proof
              let i' be num;
              assume (i':num) <= (dimindex:(N->bool)->num) (:N) - 1 [13];
              assume 0 <= (i':num) [14];
              (real_mul:real->real->real)
              (((c:(num->real)^N^N)$(i:num)$(j:num)) (i':num))
              ((real_pow:real->num->real) (x:real) (i':num)) =
              (real_mul:real->real->real)
              ((real_pow:real->num->real) (x:real) (i':num))
              (((c:(num->real)^N^N)$(i:num)$(j:num)) (i':num)) [15]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),3,7,6,11,10,14,13;
            qed
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [MATRIX_CMUL_COMPONENT; LAMBDA_BETA])),3,7,6,11,10,14,13,15;
            (((!) :(num->bool)->bool)
             (\(i' :num).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((<=) :num->num->bool)
                    ((NUMERAL :num->num) (_0 :num))) (i' :num)))
                 ((((<=) :num->num->bool) (i' :num))
                  ((((-) :num->num->num)
                    ((dimindex :(N->bool)->num) (UNIV :N->bool)))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
               ((((=) :real->real->bool)
                 ((\(i' :num).
                   (((real_mul :real->real->real)
                     ((((($) :(num->real)^N->num->num->real)
                        (((($) :(num->real)^N^N->num->(num->real)^N)
                          (c :(num->real)^N^N)) (i :num))) (j :num))
                      (i' :num)))
                    (((real_pow :real->num->real) (x :real)) (i' :num))))
                  (i' :num)))
                ((\(x' :num).
                  (((($) :real^N->num->real)
                    (((($) :real^N^N->num->real^N)
                      ((((%%) :real->real^N^N->real^N^N)
                        (((real_pow :real->num->real) (x :real))
                         (x' :num)))
                       (((lambda) :(num->real^N)->real^N^N)
                        (\(j :num).
                         (((lambda) :(num->real)->real^N)
                          (\(k :num).
                           ((((($) :(num->real)^N->num->num->real)
                              (((($) :(num->real)^N^N->num->(num->real)^N)
                                (c :(num->real)^N^N)) (j :num)))
                             (k :num)) (x' :num)))))))) (i :num)))
                   (j :num))) (i' :num)))))) [16]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC)),3,7,6,11,10,12;
            ((((=) :real->real->bool)
              (((sum :(num->bool)->(num->real)->real)
                ((((..) :num->num->num->bool)
                  ((NUMERAL :num->num) (_0 :num)))
                 ((((-) :num->num->num)
                   ((dimindex :(N->bool)->num) (UNIV :N->bool)))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               (\(i' :num).
                (((real_mul :real->real->real)
                  ((((($) :(num->real)^N->num->num->real)
                     (((($) :(num->real)^N^N->num->(num->real)^N)
                       (c :(num->real)^N^N)) (i :num))) (j :num))
                   (i' :num)))
                 (((real_pow :real->num->real) (x :real)) (i' :num))))))
             (((sum :(num->bool)->(num->real)->real)
               ((((..) :num->num->num->bool)
                 ((NUMERAL :num->num) (_0 :num)))
                ((((-) :num->num->num)
                  ((dimindex :(N->bool)->num) (UNIV :N->bool)))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              (\(x' :num).
               (((($) :real^N->num->real)
                 (((($) :real^N^N->num->real^N)
                   ((((%%) :real->real^N^N->real^N^N)
                     (((real_pow :real->num->real) (x :real))
                      (x' :num)))
                    (((lambda) :(num->real^N)->real^N^N)
                     (\(j :num).
                      (((lambda) :(num->real)->real^N)
                       (\(k :num).
                        ((((($) :(num->real)^N->num->num->real)
                           (((($) :(num->real)^N^N->num->(num->real)^N)
                             (c :(num->real)^N^N)) (j :num))) (k :num))
                         (x' :num)))))))) (i :num))) (j :num))))) [17]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUM_EQ_NUMSEG),3,7,6,11,10,16;
          qed
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [])),3,7,6,11,10,17;
        qed
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC)),3,7,6,9;
      qed
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "j:num"))),3,7,6,8;
    qed
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC)),3,5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC
  (parse_term "(\\i. lambda j k. ((c:(num->real)^N^N)$j$k) i):num->real^N^N")),3,4;
  (?(c:(num->real)^N^N).
       !(i:num).
           1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
           ==> (!(j:num).
                    1 <= (j:num) /\
                    (j:num) <= (dimindex:(N->bool)->num) (:N)
                    ==> (!(x:real).
                             (cofactor:real^N^N->real^N^N)
                             ((matrix_sub:real^N^N->real^N^N->real^N^N)
                              (A:real^N^N)
                             ((x:real) %% (mat:num->real^N^N) 1))$
                             (i:num)$
                             (j:num) =
                             (sum:(num->bool)->(num->real)->real)
                             (0..(dimindex:(N->bool)->num) (:N) - 1)
                             (\(i':num).
                                  (real_mul:real->real->real)
                                  (((c:(num->real)^N^N)$
                                    (i:num)$
                                    (j:num))
                                  (i':num))
                                  ((real_pow:real->num->real) (x:real)
                                  (i':num))))))
  ==> (?(C:num->real^N^N).
           !(x:real) (i:num).
               1 <= (i:num) /\
               (i:num) <= (dimindex:(N->bool)->num) (:N)
               ==> (!(i':num).
                        1 <= (i':num) /\
                        (i':num) <= (dimindex:(N->bool)->num) (:N)
                        ==> (cofactor:real^N^N->real^N^N)
                            ((matrix_sub:real^N^N->real^N^N->real^N^N)
                             (A:real^N^N)
                            ((x:real) %% (mat:num->real^N^N) 1))$
                            (i:num)$
                            (i':num) =
                            (sum:(num->bool)->(num->real)->real)
                            (0..(dimindex:(N->bool)->num) (:N) - 1)
                            (\(x':num).
                                 ((real_pow:real->num->real) (x:real)
                                  (x':num) %%
                                  (C:num->real^N^N) (x':num))$
                                 (i:num)$
                                 (i':num)))) [18]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "c:(num->real)^N^N") ASSUME_TAC)),2;
  (!(i:num).
       1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
       ==> (!(j:num).
                1 <= (j:num) /\
                (j:num) <= (dimindex:(N->bool)->num) (:N)
                ==> (?(c:num->real).
                         !(x:real).
                             (cofactor:real^N^N->real^N^N)
                             ((matrix_sub:real^N^N->real^N^N->real^N^N)
                              (A:real^N^N)
                             ((x:real) %% (mat:num->real^N^N) 1))$
                             (i:num)$
                             (j:num) =
                             (sum:(num->bool)->(num->real)->real)
                             (0..(dimindex:(N->bool)->num) (:N) - 1)
                             (\(i:num).
                                  (real_mul:real->real->real)
                                  ((c:num->real) (i:num))
                                  ((real_pow:real->num->real) (x:real)
                                  (i:num))))))
  ==> (?(C:num->real^N^N).
           !(x:real) (i:num).
               1 <= (i:num) /\
               (i:num) <= (dimindex:(N->bool)->num) (:N)
               ==> (!(i':num).
                        1 <= (i':num) /\
                        (i':num) <= (dimindex:(N->bool)->num) (:N)
                        ==> (cofactor:real^N^N->real^N^N)
                            ((matrix_sub:real^N^N->real^N^N->real^N^N)
                             (A:real^N^N)
                            ((x:real) %% (mat:num->real^N^N) 1))$
                            (i:num)$
                            (i':num) =
                            (sum:(num->bool)->(num->real)->real)
                            (0..(dimindex:(N->bool)->num) (:N) - 1)
                            (\(x':num).
                                 ((real_pow:real->num->real) (x:real)
                                  (x':num) %%
                                  (C:num->real^N^N) (x':num))$
                                 (i:num)$
                                 (i':num)))) [19]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LAMBDA_SKOLEM]),18;
  (!(i:num).
       1 <= (i:num)
       ==> (i:num) <= (dimindex:(N->bool)->num) (:N)
       ==> (!(j:num).
                1 <= (j:num)
                ==> (j:num) <= (dimindex:(N->bool)->num) (:N)
                ==> (?(c:num->real).
                         !(x:real).
                             (cofactor:real^N^N->real^N^N)
                             ((matrix_sub:real^N^N->real^N^N->real^N^N)
                              (A:real^N^N)
                             ((x:real) %% (mat:num->real^N^N) 1))$
                             (i:num)$
                             (j:num) =
                             (sum:(num->bool)->(num->real)->real)
                             (0..(dimindex:(N->bool)->num) (:N) - 1)
                             (\(i:num).
                                  (real_mul:real->real->real)
                                  ((c:num->real) (i:num))
                                  ((real_pow:real->num->real) (x:real)
                                  (i:num))))))
  ==> (?(C:num->real^N^N).
           !(x:real) (i:num).
               1 <= (i:num)
               ==> (i:num) <= (dimindex:(N->bool)->num) (:N)
               ==> (!(i':num).
                        1 <= (i':num)
                        ==> (i':num) <= (dimindex:(N->bool)->num) (:N)
                        ==> (cofactor:real^N^N->real^N^N)
                            ((matrix_sub:real^N^N->real^N^N->real^N^N)
                             (A:real^N^N)
                            ((x:real) %% (mat:num->real^N^N) 1))$
                            (i:num)$
                            (i':num) =
                            (sum:(num->bool)->(num->real)->real)
                            (0..(dimindex:(N->bool)->num) (:N) - 1)
                            (\(x':num).
                                 ((real_pow:real->num->real) (x:real)
                                  (x':num) %%
                                  (C:num->real^N^N) (x':num))$
                                 (i:num)$
                                 (i':num)))) [20]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_IMP]),19;
  (!(x:?924308) (i:num) (j:num).
       1 <= (i:num) /\
       (i:num) <= (dimindex:(N->bool)->num) (:N) /\
       1 <= (j:num) /\
       (j:num) <= (dimindex:(N->bool)->num) (:N)
       ==> (?(c:num->real).
                !(x:real).
                    (cofactor:real^N^N->real^N^N)
                    ((matrix_sub:real^N^N->real^N^N->real^N^N)
                     (A:real^N^N)
                    ((x:real) %% (mat:num->real^N^N) 1))$
                    (i:num)$
                    (j:num) =
                    (sum:(num->bool)->(num->real)->real)
                    (0..(dimindex:(N->bool)->num) (:N) - 1)
                    (\(i:num).
                         (real_mul:real->real->real)
                         ((c:num->real) (i:num))
                         ((real_pow:real->num->real) (x:real) (i:num)))))
  ==> (?(C:num->real^N^N).
           !(x:real) (i:num).
               1 <= (i:num) /\
               (i:num) <= (dimindex:(N->bool)->num) (:N)
               ==> (!(i':num).
                        1 <= (i':num) /\
                        (i':num) <= (dimindex:(N->bool)->num) (:N)
                        ==> (cofactor:real^N^N->real^N^N)
                            ((matrix_sub:real^N^N->real^N^N->real^N^N)
                             (A:real^N^N)
                            ((x:real) %% (mat:num->real^N^N) 1))$
                            (i:num)$
                            (i':num) =
                            (sum:(num->bool)->(num->real)->real)
                            (0..(dimindex:(N->bool)->num) (:N) - 1)
                            (\(x':num).
                                 ((real_pow:real->num->real) (x:real)
                                  (x':num) %%
                                  (C:num->real^N^N) (x':num))$
                                 (i:num)$
                                 (i':num)))) [21]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),20;
  ?(C:num->real^N^N).
      !(x:real) (i:num).
          1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
          ==> (!(i':num).
                   1 <= (i':num) /\
                   (i':num) <= (dimindex:(N->bool)->num) (:N)
                   ==> (cofactor:real^N^N->real^N^N)
                       ((matrix_sub:real^N^N->real^N^N->real^N^N)
                        (A:real^N^N)
                       ((x:real) %% (mat:num->real^N^N) 1))$
                       (i:num)$
                       (i':num) =
                       (sum:(num->bool)->(num->real)->real)
                       (0..(dimindex:(N->bool)->num) (:N) - 1)
                       (\(x':num).
                            ((real_pow:real->num->real) (x:real)
                             (x':num) %%
                             (C:num->real^N^N) (x':num))$
                            (i:num)$
                            (i':num))) [22]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (ISPEC (parse_term "A:real^N^N") COFACTOR_ENTRY_AS_POLYFUN)),21;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [CART_EQ; MSUM_COMPONENT; FINITE_NUMSEG]),22;
|miz}));;

let MATRIC_POWER_DIFFERENCE = Miz3_inline.prove
 (`!A:real^N^N x n.
        A mpow (SUC n) - x pow (SUC n) %% mat 1 =
        msum (0..n) (\i. x pow i %% A mpow (n - i)) ** (A - x %% mat 1)`,
  ("@binding:100/cayley_hamilton.ml:244:4:MATRIC_POWER_DIFFERENCE:0", {miz|!(A:real^N^N) x n. (A mpow SUC n - x pow SUC n %% mat 1 =
msum (0..n) (\i. x pow i %% A mpow (n - i)) ** (A - x %% mat 1))
proof
  let A be real^N^N;
  let x be real;
  A mpow SUC 0 - x pow SUC 0 %% mat 1 =
  msum (0..0) (\i. x pow i %% A mpow (0 - i)) ** (A - x %% mat 1) [base]
  proof
    A ** mat 1 - (x * &1) %% mat 1 = &1 %% mat 1 ** (A - x %% mat 1) [sufficient] by REWRITE_TAC [MATRIX_MUL_RID; MATRIX_CMUL_LID; MATRIX_MUL_LID; REAL_MUL_RID];
  qed by REWRITE_TAC [MSUM_CLAUSES_NUMSEG; real_pow; SUB_0; mpow], sufficient;
  now [step]
    let n be num;
    assume A mpow SUC n - x pow SUC n %% mat 1 =
    msum (0..n) (\i. x pow i %% A mpow (n - i)) ** (A - x %% mat 1) [hyp];
    thus A mpow SUC (SUC n) - x pow SUC (SUC n) %% mat 1 =
    msum (0..SUC n) (\i. x pow i %% A mpow (SUC n - i)) ** (A - x %% mat 1)
    proof
      exists y.
          A mpow SUC (SUC n) - x pow SUC (SUC n) %% mat 1 = y /\
          y =
          msum (0..SUC n) (\i. x pow i %% A mpow (SUC n - i)) **
          (A - x %% mat 1) [sufficient2]
      proof
        take (A mpow SUC n - x pow SUC n %% mat 1) ** A +
        x pow SUC n %% mat 1 ** (A - x %% mat 1);
        thus A mpow SUC (SUC n) - x pow SUC (SUC n) %% mat 1 =
        (A mpow SUC n - x pow SUC n %% mat 1) ** A +
        x pow SUC n %% mat 1 ** (A - x %% mat 1)
        proof
          --(x pow SUC (SUC n) %% (mat :num->real^N^N) 1) =
          --(x pow SUC n %% x %% (mat :num->real^N^N) 1) [sufficient23] by REWRITE_TAC [real_pow; MATRIX_CMUL_ASSOC; REAL_MUL_AC];
          --(x pow SUC (SUC n) %% mat 1) =
          --(x pow SUC n %% A) + x pow SUC n %% A + --(x pow SUC n %% x %% mat 1) [sufficient22] by REWRITE_TAC [MATRIX_ADD_ASSOC; MATRIX_ADD_LNEG; MATRIX_ADD_LID], sufficient23;
          A mpow SUC n ** A + --(x pow SUC (SUC n) %% mat 1) =
          A mpow SUC n ** A +
          --(x pow SUC n %% A) +
          x pow SUC n %% A +
          --(x pow SUC n %% x %% mat 1) [sufficient21] by AP_TERM_TAC, sufficient22;
          A mpow SUC n ** A + --(x pow SUC (SUC n) %% mat 1) =
          (A mpow SUC n ** A + --(x pow SUC n %% A)) +
          x pow SUC n %% A +
          --(x pow SUC n %% x %% mat 1) [sufficient20] by REWRITE_TAC [GSYM MATRIX_ADD_ASSOC], sufficient21;
          A mpow SUC n ** A - x pow SUC (SUC n) %% (mat :num->real^N^N) 1 =
          A mpow SUC n ** A - x pow SUC n %% (mat :num->real^N^N) 1 ** A +
          x pow SUC n %% (mat :num->real^N^N) 1 ** A -
          x pow SUC n %% (mat :num->real^N^N) 1 ** x %% (mat :num->real^N^N) 1 [sufficient19] by REWRITE_TAC [MATRIX_SUB; MATRIX_MUL_LMUL; MATRIX_MUL_LID], sufficient20;
          A mpow SUC n ** A - x pow SUC (SUC n) %% mat 1 =
          (A mpow SUC n - x pow SUC n %% mat 1) ** A +
          x pow SUC n %% mat 1 ** (A - x %% mat 1) [sufficient18] by REWRITE_TAC [MATRIX_SUB_RDISTRIB; MATRIX_SUB_LDISTRIB], sufficient19;
        qed by GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [MPOW_SUC], hyp, sufficient18;
        thus (A mpow SUC n - x pow SUC n %% mat 1) ** A +
        x pow SUC n %% mat 1 ** (A - x %% mat 1) =
        msum (0..SUC n) (\i. x pow i %% A mpow (SUC n - i)) ** (A - x %% mat 1)
        proof
          now [sufficient10]
            let i be num;
            thus i IN 0..n
            ==> (x pow i %% A mpow (n - i) ** (A - x %% mat 1)) ** A =
                x pow i %% A mpow (SUC n - i) ** (A - x %% mat 1)
            proof
              0 <= i /\ i <= n
              ==> (x pow i %% A mpow (n - i) ** (A - x %% mat 1)) ** A =
                  x pow i %% A mpow (SUC n - i) ** (A - x %% mat 1) [sufficient11]
              proof
                assume 0 <= i /\ i <= n [hyp2];
                A ** A - x %% mat 1 ** A = A ** A - A ** x %% mat 1 [sufficient17] by REWRITE_TAC [MATRIX_MUL_RMUL; MATRIX_MUL_LMUL; MATRIX_MUL_LID; MATRIX_MUL_RID];
                (A - x %% mat 1) ** A = A ** (A - x %% mat 1) [sufficient16] by REWRITE_TAC [MATRIX_SUB_LDISTRIB; MATRIX_SUB_RDISTRIB], sufficient17;
                A mpow (n - i) ** (A - x %% mat 1) ** A =
                A mpow (n - i) ** A ** (A - x %% mat 1) [sufficient15] by AP_TERM_TAC, sufficient16;
                (A mpow (n - i) ** (A - x %% mat 1)) ** A =
                A mpow SUC (n - i) ** (A - x %% mat 1) [sufficient14] by REWRITE_TAC [MPOW_SUC; GSYM MATRIX_MUL_ASSOC], sufficient15;
                (A mpow (n - i) ** (A - x %% mat 1)) ** A =
                A mpow (SUC n - i) ** (A - x %% mat 1) [sufficient13] by ASM_SIMP_TAC [ARITH_RULE `i <= n ==> SUC n - i = SUC(n - i)`], hyp, hyp2, sufficient14;
                x pow i %% ((A mpow (n - i) ** (A - x %% mat 1)) ** A) =
                x pow i %% (A mpow (SUC n - i) ** (A - x %% mat 1)) [sufficient12] by AP_TERM_TAC, sufficient13;
              qed by ASM_SIMP_TAC [MATRIX_MUL_LMUL], hyp, hyp2, sufficient12;
            qed by REWRITE_TAC [IN_NUMSEG], sufficient11;
          end;
          forall x'.
              x' IN 0..n
              ==> (x pow x' %% A mpow (n - x') ** (A - x %% mat 1)) ** A =
                  x pow x' %% A mpow (SUC n - x') ** (A - x %% mat 1) [sufficient9] by X_GEN_TAC `i:num`, hyp, sufficient10;
          forall x'.
              x' IN 0..n
              ==> (\i. (x pow i %% A mpow (n - i) ** (A - x %% mat 1)) ** A) x' =
                  (\i. x pow i %% A mpow (SUC n - i) ** (A - x %% mat 1)) x' [sufficient8] by REWRITE_TAC [FINITE_NUMSEG], sufficient9;
          msum (0..n) (\i. (x pow i %% A mpow (n - i) ** (A - x %% mat 1)) ** A) =
          msum (0..n) (\i. x pow i %% A mpow (SUC n - i) ** (A - x %% mat 1)) [sufficient7] by MATCH_MP_TAC MSUM_EQ, sufficient8;
          (msum (0..n) (\i. x pow i %% A mpow (n - i)) ** (A - x %% mat 1)) ** A =
          msum (0..n) (\i. x pow i %% A mpow (SUC n - i)) ** (A - x %% mat 1) [sufficient6] by SIMP_TAC [GSYM MSUM_MATRIX_RMUL; FINITE_NUMSEG], hyp, sufficient7;
          (+)
          ((msum (0..n) (\i. x pow i %% A mpow (n - i)) ** (A - x %% mat 1)) **
           A) =
          (+)
          (msum (0..n) (\i. x pow i %% A mpow (SUC n - i)) ** (A - x %% mat 1)) [sufficient5] by AP_TERM_TAC, sufficient6;
          (msum (0..n) (\i. x pow i %% A mpow (n - i)) ** (A - x %% mat 1)) ** A +
          x pow SUC n %% mat 1 ** (A - x %% mat 1) =
          msum (0..n) (\i. x pow i %% A mpow (SUC n - i)) ** (A - x %% mat 1) +
          x pow SUC n %% mat 1 ** (A - x %% mat 1) [sufficient4] by AP_THM_TAC, hyp, sufficient5;
          (msum (0..n) (\i. x pow i %% A mpow (n - i)) ** (A - x %% mat 1)) ** A +
          x pow SUC n %% mat 1 ** (A - x %% mat 1) =
          (msum (0..n) (\i. x pow i %% A mpow (SUC n - i)) +
           x pow SUC n %% A mpow (SUC n - SUC n)) **
          (A - x %% mat 1) [sufficient3] by REWRITE_TAC [SUB_REFL; mpow; MATRIX_ADD_RDISTRIB], sufficient4;
        qed by ASM_REWRITE_TAC [MSUM_CLAUSES_NUMSEG; LE_0], hyp, sufficient3;
      end;
    qed by MATCH_MP_TAC EQ_TRANS, sufficient2;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let MATRIC_CHARPOLY_DIFFERENCE = Miz3_inline.prove
 (`!A:real^N^N. ?B.
      !x. msum(0..dimindex(:N)) (\i. char_poly A i %% A mpow i) -
          sum(0..dimindex(:N)) (\i. char_poly A i * x pow i) %% mat 1 =
          msum(0..(dimindex(:N)-1)) (\i. x pow i %% B i) ** (A - x %% mat 1)`,
  ("@binding:100/cayley_hamilton.ml:277:4:MATRIC_CHARPOLY_DIFFERENCE:0", {miz|!(A:real^N^N). (exists B.
    forall x.
        msum (0..dimindex (:N)) (\i. char_poly A i %% A mpow i) -
        sum (0..dimindex (:N)) (\i. char_poly A i * x pow i) %% mat 1 =
        msum (0..dimindex (:N) - 1) (\i. x pow i %% B i) **
        (A - x %% mat 1))
proof
  let A be real^N^N;
  forall c n.
      exists B.
          forall x.
              msum (0..n) (\i. c i %% A mpow i) -
              sum (0..n) (\i. c i * x pow i) %% mat 1 =
              msum (0..n - 1) (\i. x pow i %% B i) ** (A - x %% mat 1) [sufficient2]
  proof
    let c be num->real;
    exists B.
        forall x.
            msum (0..0) (\i. c i %% A mpow i) -
            sum (0..0) (\i. c i * x pow i) %% mat 1 =
            msum (0..0 - 1) (\i. x pow i %% B i) ** (A - x %% mat 1) [base]
    proof
      exists B.
          forall x.
              c 0 %% A mpow 0 - (c 0 * x pow 0) %% mat 1 =
              msum (0..0 - 1) (\i. x pow i %% B i) ** (A - x %% mat 1) [sufficient3]
      proof
        take (\(i :num). ((mat :num->real^N^N) ((NUMERAL :num->num) (_0 :num))));
        forall x.
            c 0 %% A mpow 0 - (c 0 * x pow 0) %% mat 1 =
            msum (0..0) (\i. x pow i %% mat 0) ** (A - x %% mat 1) [sufficient4] by REWRITE_TAC [MSUM_CLAUSES_NUMSEG; real_pow; MATRIX_MUL_LMUL; MATRIX_MUL_LZERO; mpow; REAL_MUL_RID; MATRIX_CMUL_RZERO; MATRIX_SUB_REFL];
      qed by CONV_TAC NUM_REDUCE_CONV, sufficient4;
    qed by SIMP_TAC [MSUM_CLAUSES_NUMSEG; SUM_CLAUSES_NUMSEG; LE_0], sufficient3;
    now [step]
      let n be num;
      assume exists B.
          forall x.
              msum (0..n) (\i. c i %% A mpow i) -
              sum (0..n) (\i. c i * x pow i) %% mat 1 =
              msum (0..n - 1) (\i. x pow i %% B i) ** (A - x %% mat 1) [hyp];
      thus exists B.
          forall x.
              msum (0..SUC n) (\i. c i %% A mpow i) -
              sum (0..SUC n) (\i. c i * x pow i) %% mat 1 =
              msum (0..SUC n - 1) (\i. x pow i %% B i) ** (A - x %% mat 1)
      proof
        now [sufficient6]
          let B be num->real^N^N;
          assume forall x.
              msum (0..n) (\i. c i %% A mpow i) -
              sum (0..n) (\i. c i * x pow i) %% mat 1 =
              msum (0..n - 1) (\i. x pow i %% B i) ** (A - x %% mat 1) [hyp2];
          thus exists B.
              forall x.
                  (msum (0..n) (\i. c i %% A mpow i) + c (SUC n) %% A mpow SUC n) -
                  (sum (0..n) (\i. c i * x pow i) + c (SUC n) * x pow SUC n) %%
                  mat 1 =
                  msum (0..SUC n - 1) (\i. x pow i %% B i) ** (A - x %% mat 1)
          proof
            exists B'.
                forall x.
                    msum (0..n - 1) (\i. x pow i %% B i) ** (A - x %% mat 1) +
                    c (SUC n) %%
                    (msum (0..n) (\i. x pow i %% A mpow (n - i)) **
                     (A - x %% mat 1)) =
                    msum (0..n) (\i. x pow i %% B' i) ** (A - x %% mat 1) [sufficient11]
            proof
              take \i. (if i <= n - 1 then B i else mat 0) + c (SUC n) %% A mpow (n - i);
              let x be real;
              msum (0..n - 1) (\i. x pow i %% B i) ** (A - x %% mat 1) =
              msum (0..n) (\i. x pow i %% (if i <= n - 1 then B i else mat 0)) **
              (A - x %% mat 1) [first]
              proof
                msum (0..n - 1) (\i. x pow i %% B i) =
                msum (0..n) (\i. if i <= n - 1 then x pow i %% B i else mat 0) [sufficient17] by REWRITE_TAC [GSYM MSUM_RESTRICT_SET; IN_NUMSEG; numseg; ARITH_RULE
                  `(0 <= i /\ i <= n) /\ i <= n - 1 <=> 0 <= i /\ i <= n - 1`];
                msum (0..n - 1) (\i. x pow i %% B i) =
                msum (0..n) (\i. x pow i %% (if i <= n - 1 then B i else mat 0)) [sufficient16] by REWRITE_TAC [COND_RAND; COND_RATOR; MATRIX_CMUL_RZERO], sufficient17;
                ((**) :real^N^N->real^N^N->real^N^N)
                (msum (0..n - 1) (\i. x pow i %% B i)) =
                ((**) :real^N^N->real^N^N->real^N^N)
                (msum (0..n) (\i. x pow i %% (if i <= n - 1 then B i else mat 0))) [sufficient15] by AP_TERM_TAC, sufficient16;
              qed by AP_THM_TAC, hyp2, sufficient15;
              c (SUC n) %% msum (0..n) (\i. x pow i %% A mpow (n - i)) **
              (A - x %% mat 1) =
              msum (0..n) (\i. x pow i %% c (SUC n) %% A mpow (n - i)) **
              (A - x %% mat 1) [second]
              proof
                c (SUC n) %% msum (0..n) (\i. x pow i %% A mpow (n - i)) =
                msum (0..n) (\i. x pow i %% c (SUC n) %% A mpow (n - i)) [sufficient19] by (SIMP_TAC [GSYM MSUM_LMUL; FINITE_NUMSEG; MATRIX_CMUL_ASSOC] THEN REWRITE_TAC [REAL_MUL_SYM]), hyp2;
                ((**) :real^N^N->real^N^N->real^N^N)
                (c (SUC n) %% msum (0..n) (\i. x pow i %% A mpow (n - i))) =
                ((**) :real^N^N->real^N^N->real^N^N)
                (msum (0..n) (\i. x pow i %% c (SUC n) %% A mpow (n - i))) [sufficient18] by AP_TERM_TAC, sufficient19;
              qed by AP_THM_TAC, hyp2, sufficient18;
              msum (0..n - 1) (\i. x pow i %% B i) ** (A - x %% mat 1) +
              c (SUC n) %% msum (0..n) (\i. x pow i %% A mpow (n - i)) **
              (A - x %% mat 1) =
              msum (0..n) (\i. x pow i %% (if i <= n - 1 then B i else mat 0)) **
              (A - x %% mat 1) +
              msum (0..n) (\i. x pow i %% c (SUC n) %% A mpow (n - i)) **
              (A - x %% mat 1) [sufficient14] by BINOP_TAC, hyp2, first, second;
              msum (0..n - 1) (\i. x pow i %% B i) ** (A - x %% mat 1) +
              c (SUC n) %%
              (msum (0..n) (\i. x pow i %% A mpow (n - i)) ** (A - x %% mat 1)) =
              msum (0..n) (\i. x pow i %% (if i <= n - 1 then B i else mat 0)) **
              (A - x %% mat 1) +
              msum (0..n) (\i. x pow i %% c (SUC n) %% A mpow (n - i)) **
              (A - x %% mat 1) [sufficient13] by REWRITE_TAC [GSYM MATRIX_MUL_LMUL], sufficient14;
              msum (0..n - 1) (\i. x pow i %% B i) ** (A - x %% mat 1) +
              c (SUC n) %%
              (msum (0..n) (\i. x pow i %% A mpow (n - i)) ** (A - x %% mat 1)) =
              msum (0..n)
              (\i.
                   x pow i %% (if i <= n - 1 then B i else mat 0) +
                   x pow i %% c (SUC n) %% A mpow (n - i)) **
              (A - x %% mat 1) [sufficient12] by SIMP_TAC [MSUM_ADD; FINITE_NUMSEG; MATRIX_ADD_RDISTRIB], hyp2, sufficient13;
            qed by REWRITE_TAC [MATRIX_CMUL_ADD_LDISTRIB], sufficient12;
            exists B'.
                forall x.
                    msum (0..n - 1) (\i. x pow i %% B i) ** (A - x %% mat 1) +
                    c (SUC n) %% (A mpow SUC n - x pow SUC n %% mat 1) =
                    msum (0..SUC n - 1) (\i. x pow i %% B' i) ** (A - x %% mat 1) [sufficient10] by REWRITE_TAC [MATRIC_POWER_DIFFERENCE; SUC_SUB1], sufficient11;
            exists B'.
                forall x.
                    msum (0..n - 1) (\i. x pow i %% B i) ** (A - x %% mat 1) +
                    c (SUC n) %% A mpow SUC n - (c (SUC n) * x pow SUC n) %% mat 1 =
                    msum (0..SUC n - 1) (\i. x pow i %% B' i) ** (A - x %% mat 1) [sufficient9] by REWRITE_TAC [GSYM MATRIX_CMUL_ASSOC; GSYM MATRIX_CMUL_SUB_LDISTRIB], sufficient10;
            exists B.
                forall x.
                    (msum (0..n) (\i. c i %% A mpow i) +
                     --(sum (0..n) (\i. c i * x pow i) %% mat 1)) +
                    c (SUC n) %% A mpow SUC n +
                    --((c (SUC n) * x pow SUC n) %% mat 1) =
                    msum (0..SUC n - 1) (\i. x pow i %% B i) **
                    (A + --(x %% mat 1)) [sufficient8] by ASM_REWRITE_TAC [GSYM MATRIX_SUB], hyp2, sufficient9;
            exists B.
                forall x.
                    (msum (0..n) (\i. c i %% A mpow i) + c (SUC n) %% A mpow SUC n) +
                    --(sum (0..n) (\i. c i * x pow i) %% mat 1) +
                    --((c (SUC n) * x pow SUC n) %% mat 1) =
                    msum (0..SUC n - 1) (\i. x pow i %% B i) **
                    (A + --(x %% mat 1)) [sufficient7] by ONCE_REWRITE_TAC
              [AC MATRIX_ADD_AC
                 `(A + B) + (C + D):real^N^N = (A + C) + (B + D)`], sufficient8;
          qed by REWRITE_TAC [MATRIX_SUB; MATRIX_NEG_ADD; MATRIX_CMUL_ADD_RDISTRIB], sufficient7;
        end;
        exists B.
            forall x.
                (msum (0..n) (\i. c i %% A mpow i) + c (SUC n) %% A mpow SUC n) -
                (sum (0..n) (\i. c i * x pow i) + c (SUC n) * x pow SUC n) %%
                mat 1 =
                msum (0..SUC n - 1) (\i. x pow i %% B i) ** (A - x %% mat 1) [sufficient5] by FIRST_X_ASSUM (X_CHOOSE_TAC `B:num->real^N^N`), hyp, sufficient6;
      qed by SIMP_TAC [MSUM_CLAUSES_NUMSEG; SUM_CLAUSES_NUMSEG; LE_0], hyp, sufficient5;
    end;
  qed by INDUCT_TAC, base, step;
  forall n.
      exists B.
          forall x.
              msum (0..n) (\i. char_poly A i %% A mpow i) -
              sum (0..n) (\i. char_poly A i * x pow i) %% mat 1 =
              msum (0..n - 1) (\i. x pow i %% B i) ** (A - x %% mat 1) [sufficient] by SPEC_TAC (`char_poly(A:real^N^N)`, `c:num->real`), sufficient2;
qed by SPEC_TAC (`dimindex(:N)`, `n:num`), sufficient;
|miz}));;

let CAYLEY_HAMILTON = Miz3_inline.prove
 (`!A:real^N^N. msum(0..dimindex(:N)) (\i. char_poly A i %% A mpow i) = mat 0`,
  ("@binding:100/cayley_hamilton.ml:310:4:CAYLEY_HAMILTON:0", {miz|!(A:real^N^N). (msum (0..dimindex (:N)) (\i. char_poly A i %% A mpow i) = mat 0)
proof
  let A be real^N^N;
  exists g.
      (forall x.
           g x = msum (0..dimindex (:N)) (\i. char_poly A i %% A mpow i)) /\
      (exists A' (B :num->real^N^N) n.
           forall x.
               msum (0..n) (\i. x pow i %% (B :num->real^N^N) i) **
               (A' - x %% mat 1) =
               g x) [sufficient2]
  proof
    take \x.
        msum (0..dimindex (:N)) (\i. char_poly A i %% A mpow i) -
        sum (0..dimindex (:N)) (\i. char_poly A i * x pow i) %% mat 1 +
        sum (0..dimindex (:N)) (\i. char_poly A i * x pow i) %% mat 1;
    (forall x.
         msum (0..dimindex (:N)) (\i. char_poly A i %% A mpow i) -
         sum (0..dimindex (:N)) (\i. char_poly A i * x pow i) %% mat 1 +
         sum (0..dimindex (:N)) (\i. char_poly A i * x pow i) %% mat 1 =
         msum (0..dimindex (:N)) (\i. char_poly A i %% A mpow i)) /\
    (exists A' (B :num->real^N^N) n.
         forall x.
             msum (0..n) (\i. x pow i %% (B :num->real^N^N) i) **
             (A' - x %% mat 1) =
             msum (0..dimindex (:N)) (\i. char_poly A i %% A mpow i) -
             sum (0..dimindex (:N)) (\i. char_poly A i * x pow i) %% mat 1 +
             sum (0..dimindex (:N)) (\i. char_poly A i * x pow i) %% mat 1) [sufficient3]
    proof
      thus forall x.
          msum (0..dimindex (:N)) (\i. char_poly A i %% A mpow i) -
          sum (0..dimindex (:N)) (\i. char_poly A i * x pow i) %% mat 1 +
          sum (0..dimindex (:N)) (\i. char_poly A i * x pow i) %% mat 1 =
          msum (0..dimindex (:N)) (\i. char_poly A i %% A mpow i) by REWRITE_TAC [MATRIX_SUB; GSYM MATRIX_ADD_ASSOC; MATRIX_ADD_LNEG; MATRIX_ADD_RID];
      thus exists A' (B :num->real^N^N) n.
          forall x.
              msum (0..n) (\i. x pow i %% (B :num->real^N^N) i) **
              (A' - x %% mat 1) =
              msum (0..dimindex (:N)) (\i. char_poly A i %% A mpow i) -
              sum (0..dimindex (:N)) (\i. char_poly A i * x pow i) %% mat 1 +
              sum (0..dimindex (:N)) (\i. char_poly A i * x pow i) %% mat 1
      proof
        now [sufficient4]
          let B be num->real^N^N;
          thus exists A' (B' :num->real^N^N) n.
              forall x.
                  msum (0..n) (\i. x pow i %% (B' :num->real^N^N) i) **
                  (A' - x %% mat 1) =
                  msum (0..dimindex (:N) - 1) (\i. x pow i %% B i) **
                  (A - x %% mat 1) +
                  sum (0..dimindex (:N)) (\i. char_poly A i * x pow i) %% mat 1
          proof
            now [sufficient9]
              let C be num->real^N^N;
              thus exists A' (B' :num->real^N^N) n.
                  forall x.
                      msum (0..n) (\i. x pow i %% (B' :num->real^N^N) i) **
                      (A' - x %% mat 1) =
                      (msum (0..dimindex (:N) - 1) (\i. x pow i %% B i) +
                       msum (0..dimindex (:N) - 1) (\i. x pow i %% C i)) **
                      (A - x %% mat 1)
              proof
                forall x.
                    msum (0..dimindex (:N) - 1) (\i. x pow i %% (\i. B i + C i) i) **
                    (A - x %% mat 1) =
                    (msum (0..dimindex (:N) - 1) (\i. x pow i %% B i) +
                     msum (0..dimindex (:N) - 1) (\i. x pow i %% C i)) **
                    (A - x %% mat 1) [sufficient10] by SIMP_TAC [GSYM MSUM_ADD; FINITE_NUMSEG; MATRIX_CMUL_ADD_LDISTRIB];
              qed by MAP_EVERY EXISTS_TAC
                [`A:real^N^N`;
                `(\i. B i + C i):num->real^N^N`;
                `dimindex(:N)-1`], sufficient10;
            end;
            exists A' (B' :num->real^N^N) n.
                forall x.
                    msum (0..n) (\i. x pow i %% (B' :num->real^N^N) i) **
                    (A' - x %% mat 1) =
                    (msum (0..dimindex (:N) - 1) (\i. x pow i %% B i) +
                     cofactor (transp A - x %% mat 1)) **
                    (A - x %% mat 1) [sufficient8] by X_CHOOSE_THEN `C:num->real^N^N`
              (fun th -> ONCE_REWRITE_TAC [th])
              (ISPEC `transp A:real^N^N` COFACTOR_AS_MATRIC_POLYNOMIAL), sufficient9;
            exists A' (B' :num->real^N^N) n.
                forall x.
                    msum (0..n) (\i. x pow i %% (B' :num->real^N^N) i) **
                    (A' - x %% mat 1) =
                    (msum (0..dimindex (:N) - 1) (\i. x pow i %% B i) +
                     cofactor (transp A - transp (x %% mat 1))) **
                    (A - x %% mat 1) [sufficient7] by REWRITE_TAC [TRANSP_MATRIX_CMUL; TRANSP_MAT], sufficient8;
            exists A' (B' :num->real^N^N) n.
                forall x.
                    msum (0..n) (\i. x pow i %% (B' :num->real^N^N) i) **
                    (A' - x %% mat 1) =
                    (msum (0..dimindex (:N) - 1) (\i. x pow i %% B i) +
                     transp (cofactor (A - x %% mat 1))) **
                    (A - x %% mat 1) [sufficient6] by REWRITE_TAC [GSYM COFACTOR_TRANSP; TRANSP_MATRIX_SUB], sufficient7;
            exists A' (B' :num->real^N^N) n.
                forall x.
                    msum (0..n) (\i. x pow i %% (B' :num->real^N^N) i) **
                    (A' - x %% mat 1) =
                    msum (0..dimindex (:N) - 1) (\i. x pow i %% B i) **
                    (A - x %% mat 1) +
                    transp (cofactor (A - x %% mat 1)) ** (A - x %% mat 1) [sufficient5] by REWRITE_TAC [GSYM MATRIX_ADD_RDISTRIB], sufficient6;
          qed by REWRITE_TAC [GSYM char_poly; GSYM MATRIX_MUL_LEFT_COFACTOR], sufficient5;
        end;
      qed by X_CHOOSE_THEN `B:num->real^N^N`
        (fun th -> ONCE_REWRITE_TAC [th])
        (ISPEC `A:real^N^N` MATRIC_CHARPOLY_DIFFERENCE), sufficient4;
    end;
  qed by REWRITE_TAC [], sufficient3;
  exists A' (B :num->real^N^N) n.
      forall x.
          msum (0..n) (\i. x pow i %% (B :num->real^N^N) i) **
          (A' - x %% mat 1) =
          msum (0..dimindex (:N)) (\i. char_poly A i %% A mpow i) [sufficient] by MATCH_MP_TAC
    (MESON []
       `!g. (!x. g x = k) /\ (?a b c. !x. f a b c x = g x)
          ==> ?a b c. !x. f a b c x = k`), sufficient2;
qed by MATCH_MP_TAC MATRIC_POLY_LEMMA, sufficient;
|miz}));;

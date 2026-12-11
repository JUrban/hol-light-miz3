(* ========================================================================= *)
(* Sums of matrices over an indexing set.                                    *)
(*                                                                           *)
(* (c) Copyright, Andrea Gabrielli, Marco Maggesi 2016-2017                  *)
(* ========================================================================= *)

needs "Multivariate/vectors.ml";;

let () = prioritize_vector();;
         prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Matrix norm (vector norm of "flattened" form).                            *)
(* ------------------------------------------------------------------------- *)

overload_interface("norm",`matrix_norm:real^M^N->real`);;

let matrix_norm = new_definition
  `matrix_norm (m:real^M^N) = norm(vectorize m)`;;

(* ------------------------------------------------------------------------- *)
(* Sums over matrices.                                                       *)
(* ------------------------------------------------------------------------- *)

let NEUTRAL_MATRIX_ADD = Miz3_inline.prove
 (`neutral(+) = mat 0:real^M^N`,
  ("@binding:Multivariate/msum.ml:25:4:NEUTRAL_MATRIX_ADD:0", {miz|(neutral :(real^M^N->real^M^N->real^M^N)->real^M^N) (+) = mat 0
proof
  forall y.
      (\(x :real^M^N).
           forall y. (x :real^M^N) + y = y /\ y + (x :real^M^N) = y)
      y <=>
      y = mat 0 [sufficient2] by REWRITE_TAC
    [MATRIX_ARITH `x + y = y <=> x = mat 0:real^M^N`;
    MATRIX_ARITH `x + y = x <=> y = mat 0:real^M^N`];
  (@(x :real^M^N).
       forall y. (x :real^M^N) + y = y /\ y + (x :real^M^N) = y) =
  mat 0 [sufficient] by MATCH_MP_TAC SELECT_UNIQUE, sufficient2;
qed by REWRITE_TAC [neutral], sufficient;
|miz}));;

let MONOIDAL_MATRIX_ADD = Miz3_inline.prove
 (`monoidal((+):real^M^N->real^M^N->real^M^N)`,
  ("@binding:Multivariate/msum.ml:31:4:MONOIDAL_MATRIX_ADD:0", {miz|(monoidal :(real^M^N->real^M^N->real^M^N)->bool) (+)
proof
  forall (x :real^M^N) y. (x :real^M^N) + y = y + (x :real^M^N) [branch] by MATRIX_ARITH_TAC;
  forall (x :real^M^N) y z.
      (x :real^M^N) + y + z = ((x :real^M^N) + y) + z [branch2] by MATRIX_ARITH_TAC;
  forall (x :real^M^N). mat 0 + (x :real^M^N) = (x :real^M^N) [branch3] by MATRIX_ARITH_TAC;
  (forall (x :real^M^N) y. (x :real^M^N) + y = y + (x :real^M^N)) /\
  (forall (x :real^M^N) y z.
       (x :real^M^N) + y + z = ((x :real^M^N) + y) + z) /\
  (forall (x :real^M^N). mat 0 + (x :real^M^N) = (x :real^M^N)) [sufficient] by REPEAT CONJ_TAC, branch, branch2, branch3;
qed by REWRITE_TAC [monoidal; NEUTRAL_MATRIX_ADD], sufficient;
|miz}));;

let msum = new_definition
  `msum s (f:A->real^M^N):real^M^N = (lambda i j. sum s (\x. f x$i$j))`;;

let MSUM_COMPONENT = Miz3_inline.prove
 (`!s (f:A->real^M^N) i j. msum s f$i$j = sum s (\x. f x$i$j)`,
  ("@binding:Multivariate/msum.ml:39:4:MSUM_COMPONENT:0", {miz|!s (f:A->real^M^N) i j. (msum s f$i$j = sum s (\x. f x$i$j))
proof
  let s be A->bool;
  let f be A->real^M^N;
  let i j be num;
  (exists h.
       1 <= h /\
       h <= dimindex (:N) /\
       (forall (z :real^M^N). (z :real^M^N)$i = (z :real^M^N)$h)) /\
  (exists k.
       1 <= k /\
       k <= dimindex (:M) /\
       (forall (z :real^M). (z :real^M)$j = (z :real^M)$k)) [first] by REWRITE_TAC [FINITE_INDEX_INRANGE];
  now [second]
    let k h be num;
    assume 1 <= h /\
    h <= dimindex (:N) /\
    (forall (z :real^M^N). (z :real^M^N)$i = (z :real^M^N)$h) [hyp];
    assume 1 <= k /\
    k <= dimindex (:M) /\
    (forall (z :real^M). (z :real^M)$j = (z :real^M)$k) [hyp2];
    thus msum s f$i$j = sum s (\x. f x$i$j) by ASM_SIMP_TAC [msum; LAMBDA_BETA], hyp, hyp2;
  end;
qed by C SUBGOAL_THEN (CONJUNCTS_THEN CHOOSE_TAC)
  `(?h. 1 <= h /\ h <= dimindex(:N) /\ !z:real^M^N. z$i = z$h) /\
     (?k. 1 <= k /\ k <= dimindex(:M) /\ !z:real^M. z$j = z$k)`, first, second;
|miz}));;

let MSUM_ROW = Miz3_inline.prove
 (`!s f:A->real^M^N i. msum s f$i = vsum s (\x. f x$i)`,
  ("@binding:Multivariate/msum.ml:47:4:MSUM_ROW:0", {miz|!s (f:A->real^M^N) i. (msum s f$i = vsum s (\x. f x$i)) by REWRITE_TAC [CART_EQ_FULL; MSUM_COMPONENT; VSUM_COMPONENT];
|miz}));;

let MSUM_CLAUSES = Miz3_inline.prove
 (`(!f:A->real^M^N. msum {} f = mat 0) /\
   (!x:A f s. FINITE s
            ==> msum (x INSERT s) f : real^M^N=
                if x IN s then msum s f else f(x) + msum s f)`,
  ("@binding:Multivariate/msum.ml:51:4:MSUM_CLAUSES:0", {miz|(forall (f :A->real^M^N). msum {} (f :A->real^M^N) = mat 0) /\
(forall x (f :A->real^M^N) s.
     FINITE s
     ==> msum (x INSERT s) (f :A->real^M^N) =
         (if x IN s
          then msum s (f :A->real^M^N)
          else (f :A->real^M^N) x + msum s (f :A->real^M^N)))
proof
  forall x (f :A->real^M^N) s.
      FINITE s
      ==> (forall i.
               1 <= i /\ i <= dimindex (:N)
               ==> (forall i'.
                        1 <= i' /\ i' <= dimindex (:M)
                        ==> (if x IN s
                             then sum s (\x. (f :A->real^M^N) x$i$i')
                             else (f :A->real^M^N) x$i$i' +
                                  sum s (\x. (f :A->real^M^N) x$i$i')) =
                            (if x IN s
                             then lambda i j.
                                      sum s (\x. (f :A->real^M^N) x$i$j)
                             else (f :A->real^M^N) x +
                                  (lambda i j.
                                       sum s (\x. (f :A->real^M^N) x$i$j)))$
                            i$
                            i')) [sufficient2]
  proof
    let x be A;
    let f be A->real^M^N;
    let s be A->bool;
    assume FINITE s [hyp];
    let i be num;
    assume 1 <= i /\ i <= dimindex (:N) [hyp2];
    let i' be num;
    assume 1 <= i' /\ i' <= dimindex (:M) [hyp3];
    cases;
    suppose x IN s [case_hyp];
    qed by ASM_SIMP_TAC [LAMBDA_BETA; MATRIX_ADD_COMPONENT], hyp, hyp2, hyp3, case_hyp;
    suppose ~(x IN s) [case_hyp2];
    qed by ASM_SIMP_TAC [LAMBDA_BETA; MATRIX_ADD_COMPONENT], hyp, hyp2, hyp3, case_hyp2;
  end;
  ((((/\) :bool->bool->bool)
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
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              (i' :num)))
            ((((<=) :num->num->bool) (i' :num))
             ((dimindex :(M->bool)->num) (UNIV :M->bool)))))
          ((((=) :real->real->bool)
            ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
           (((($) :real^M->num->real)
             (((($) :real^M^N->num->real^M)
               ((mat :num->real^M^N) ((NUMERAL :num->num) (_0 :num))))
              (i :num))) (i' :num))))))))))
   (((!) :(A->bool)->bool)
    (\(x :A).
     (((!) :((A->real^M^N)->bool)->bool)
      (\(f :A->real^M^N).
       (((!) :((A->bool)->bool)->bool)
        (\(s :A->bool).
         ((((==>) :bool->bool->bool)
           ((FINITE :(A->bool)->bool) (s :A->bool)))
          (((!) :(num->bool)->bool)
           (\(i :num).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((<=) :num->num->bool)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                 (i :num)))
               ((((<=) :num->num->bool) (i :num))
                ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
             (((!) :(num->bool)->bool)
              (\(i' :num).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((<=) :num->num->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    (i' :num)))
                  ((((<=) :num->num->bool) (i' :num))
                   ((dimindex :(M->bool)->num) (UNIV :M->bool)))))
                ((((=) :real->real->bool)
                  ((((COND :bool->real->real->real)
                     ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))
                    (((sum :(A->bool)->(A->real)->real) (s :A->bool))
                     (\(x :A).
                      (((($) :real^M->num->real)
                        (((($) :real^M^N->num->real^M)
                          ((f :A->real^M^N) (x :A))) (i :num)))
                       (i' :num)))))
                   (((real_add :real->real->real)
                     (((($) :real^M->num->real)
                       (((($) :real^M^N->num->real^M)
                         ((f :A->real^M^N) (x :A))) (i :num))) (i' :num)))
                    (((sum :(A->bool)->(A->real)->real) (s :A->bool))
                     (\(x :A).
                      (((($) :real^M->num->real)
                        (((($) :real^M^N->num->real^M)
                          ((f :A->real^M^N) (x :A))) (i :num)))
                       (i' :num)))))))
                 (((($) :real^M->num->real)
                   (((($) :real^M^N->num->real^M)
                     ((((COND :bool->real^M^N->real^M^N->real^M^N)
                        ((((IN) :A->(A->bool)->bool) (x :A))
                         (s :A->bool)))
                       (((lambda) :(num->real^M)->real^M^N)
                        (\(i :num).
                         (((lambda) :(num->real)->real^M)
                          (\(j :num).
                           (((sum :(A->bool)->(A->real)->real)
                             (s :A->bool))
                            (\(x :A).
                             (((($) :real^M->num->real)
                               (((($) :real^M^N->num->real^M)
                                 ((f :A->real^M^N) (x :A))) (i :num)))
                              (j :num)))))))))
                      (((matrix_add :real^M^N->real^M^N->real^M^N)
                        ((f :A->real^M^N) (x :A)))
                       (((lambda) :(num->real^M)->real^M^N)
                        (\(i :num).
                         (((lambda) :(num->real)->real^M)
                          (\(j :num).
                           (((sum :(A->bool)->(A->real)->real)
                             (s :A->bool))
                            (\(x :A).
                             (((($) :real^M->num->real)
                               (((($) :real^M^N->num->real^M)
                                 ((f :A->real^M^N) (x :A))) (i :num)))
                              (j :num))))))))))) (i :num))) (i' :num))))))))))))))))) [sufficient] by SIMP_TAC [MAT_0_COMPONENT], sufficient2;
qed by SIMP_TAC [msum; CART_EQ; LAMBDA_BETA; MATRIX_ADD_COMPONENT; SUM_CLAUSES], sufficient;
|miz}));;

let MSUM = Miz3_inline.prove
 (`!f:A->real^M^N s. FINITE s ==> msum s f = iterate (+) s f`,
  ("@binding:Multivariate/msum.ml:60:4:MSUM:0", {miz|!(f:A->real^M^N) s. (FINITE s ==> msum s f = iterate (+) s f)
proof
  let f be A->real^M^N;
  (mat :num->real^M^N) 0 = neutral (+) [sufficient2] by REWRITE_TAC [NEUTRAL_MATRIX_ADD];
  msum {} f = iterate (+) {} f /\
  (forall x s.
       msum s f = iterate (+) s f /\ ~(x IN s) /\ FINITE s
       ==> msum (x INSERT s) f = iterate (+) (x INSERT s) f) [sufficient] by ASM_SIMP_TAC [MSUM_CLAUSES; ITERATE_CLAUSES; MONOIDAL_MATRIX_ADD], sufficient2;
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let MSUM_EQ_0 = Miz3_inline.prove
 (`!f:A->real^M^N s. (!x. x IN s ==> (f(x) = mat 0)) ==> (msum s f = mat 0)`,
  ("@binding:Multivariate/msum.ml:66:4:MSUM_EQ_0:0", {miz|!(f:A->real^M^N) s. ((forall x. x IN s ==> f x = mat 0) ==> msum s f = mat 0) by (REWRITE_TAC [CART_EQ_FULL; MSUM_COMPONENT; MAT_0_COMPONENT] THEN SIMP_TAC [SUM_EQ_0]);
|miz}));;

let MSUM_0 = Miz3_inline.prove
 (`msum s (\x:A. mat 0) = mat 0:real^M^N`,
  ("@binding:Multivariate/msum.ml:71:4:MSUM_0:0", {miz|parameter s be A->bool;
(msum :(A->bool)->(A->real^M^N)->real^M^N) s (\x. mat 0) = mat 0 by SIMP_TAC [MSUM_EQ_0];
|miz}));;

let MSUM_LMUL = Miz3_inline.prove
 (`!f:A->real^M^N c s.  msum s (\x. c %% f(x)) = c %% msum s f`,
  ("@binding:Multivariate/msum.ml:75:4:MSUM_LMUL:0", {miz|!(f:A->real^M^N) c s. (msum s (\x. c %% f x) = c %% msum s f) by REWRITE_TAC [CART_EQ_FULL; MSUM_COMPONENT; MATRIX_CMUL_COMPONENT; SUM_LMUL];
|miz}));;

let MSUM_RMUL = Miz3_inline.prove
 (`!c:A->real s v:real^M^N. msum s (\x. c x %% v) = (sum s c) %% v`,
  ("@binding:Multivariate/msum.ml:79:4:MSUM_RMUL:0", {miz|!(c:A->real) s (v:real^M^N). (msum s (\x. c x %% v) = sum s c %% v) by REWRITE_TAC [CART_EQ_FULL; MSUM_COMPONENT; MATRIX_CMUL_COMPONENT; SUM_RMUL];
|miz}));;

let MSUM_ADD = Miz3_inline.prove
 (`!f g:A->real^M^N s.
     FINITE s ==> (msum s (\x. f x + g x) = msum s f + msum s g)`,
  ("@binding:Multivariate/msum.ml:83:4:MSUM_ADD:0", {miz|!(f:A->real^M^N) g s. (FINITE s ==> msum s (\x. f x + g x) = msum s f + msum s g) by (REWRITE_TAC [CART_EQ_FULL; MSUM_COMPONENT; MATRIX_ADD_COMPONENT] THEN SIMP_TAC [SUM_ADD]);
|miz}));;

let MSUM_SUB = Miz3_inline.prove
 (`!f g:A->real^M^N s.
     FINITE s ==> (msum s (\x. f x - g x) = msum s f - msum s g)`,
  ("@binding:Multivariate/msum.ml:89:4:MSUM_SUB:0", {miz|!(f:A->real^M^N) g s. (FINITE s ==> msum s (\x. f x - g x) = msum s f - msum s g) by (REWRITE_TAC [CART_EQ_FULL; MSUM_COMPONENT; MATRIX_SUB_COMPONENT] THEN SIMP_TAC [SUM_SUB]);
|miz}));;

let MSUM_CONST = Miz3_inline.prove
 (`!c:real^M^N s. FINITE s ==> (msum s (\n:A. c) = &(CARD s) %% c)`,
  ("@binding:Multivariate/msum.ml:95:4:MSUM_CONST:0", {miz|!(c:real^M^N) (s:A->bool). (FINITE s ==> msum s (\n. c) = &(CARD s) %% c) by (REWRITE_TAC [CART_EQ_FULL; MSUM_COMPONENT; MATRIX_CMUL_COMPONENT] THEN SIMP_TAC [SUM_CONST]);
|miz}));;

let MSUM_MATRIX_RMUL = Miz3_inline.prove
 (`!(f:A->real^N^M) (A:real^P^N) s.
        FINITE s ==> msum s (\i. f(i) ** A) = msum s f ** A`,
  ("@binding:Multivariate/msum.ml:100:4:MSUM_MATRIX_RMUL:0", {miz|!(f:A->real^N^M) (A:real^P^N) s. (FINITE s ==> msum s (\i. f i ** A) = msum s f ** A)
proof
  let f be A->real^N^M;
  let A be real^P^N;
  msum {} (\i. f i ** A) = msum {} f ** A /\
  (forall x s.
       msum s (\i. f i ** A) = msum s f ** A /\ ~(x IN s) /\ FINITE s
       ==> msum (x INSERT s) (\i. f i ** A) = msum (x INSERT s) f ** A) [sufficient] by SIMP_TAC [MSUM_CLAUSES; MATRIX_MUL_LZERO; MATRIX_ADD_RDISTRIB];
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let MSUM_MATRIX_LMUL = Miz3_inline.prove
 (`!(f:A->real^P^N) (A:real^N^M) s.
        FINITE s ==> msum s (\i. A ** f(i)) = A ** msum s f`,
  ("@binding:Multivariate/msum.ml:106:4:MSUM_MATRIX_LMUL:0", {miz|!(f:A->real^P^N) (A:real^N^M) s. (FINITE s ==> msum s (\i. A ** f i) = A ** msum s f)
proof
  let f be A->real^P^N;
  let A be real^N^M;
  msum {} (\i. A ** f i) = A ** msum {} f /\
  (forall x s.
       msum s (\i. A ** f i) = A ** msum s f /\ ~(x IN s) /\ FINITE s
       ==> msum (x INSERT s) (\i. A ** f i) = A ** msum (x INSERT s) f) [sufficient] by SIMP_TAC [MSUM_CLAUSES; MATRIX_MUL_RZERO; MATRIX_ADD_LDISTRIB];
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let MSUM_IMAGE = Miz3_inline.prove
 (`!(f:A->B) (g:B->real^M^N) s.
        (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
        ==> msum (IMAGE f s) g = msum s (g o f)`,
  ("@binding:Multivariate/msum.ml:112:4:MSUM_IMAGE:0", {miz|!(f:A->B) (g:B->real^M^N) s. ((forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
==> msum (IMAGE f s) g = msum s (g o f))
proof
  let f be A->B;
  let g be B->real^M^N;
  let s be A->bool;
  assume forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y [hyp];
  forall i i'.
      sum (IMAGE f s) (\x. g x$i$i') = sum s (\x. (g o f) x$i$i') [sufficient]
  proof
    let i i' be num;
  qed by (W ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhand rand) SUM_IMAGE)) lhand) snd) THEN ASM_REWRITE_TAC [o_DEF]), hyp;
qed by REWRITE_TAC [CART_EQ_FULL; MSUM_COMPONENT], sufficient;
|miz}));;

let MSUM_UNION = Miz3_inline.prove
 (`!f:A->real^M^N s t.
     FINITE s /\ FINITE t /\ DISJOINT s t
     ==> (msum (s UNION t) f = msum s f + msum t f)`,
  ("@binding:Multivariate/msum.ml:121:4:MSUM_UNION:0", {miz|!(f:A->real^M^N) s t. (FINITE s /\ FINITE t /\ DISJOINT s t
==> msum (s UNION t) f = msum s f + msum t f) by (REWRITE_TAC [CART_EQ_FULL; MATRIX_ADD_COMPONENT; MSUM_COMPONENT] THEN SIMP_TAC [SUM_UNION]);
|miz}));;

let MSUM_DIFF = Miz3_inline.prove
 (`!f:A->real^M^N s t. FINITE s /\ t SUBSET s
           ==> (msum (s DIFF t) f = msum s f - msum t f)`,
  ("@binding:Multivariate/msum.ml:128:4:MSUM_DIFF:0", {miz|!(f:A->real^M^N) s t. (FINITE s /\ t SUBSET s ==> msum (s DIFF t) f = msum s f - msum t f) by (REWRITE_TAC [CART_EQ_FULL; MATRIX_SUB_COMPONENT; MSUM_COMPONENT] THEN SIMP_TAC [SUM_DIFF]);
|miz}));;

let MSUM_DELETE = Miz3_inline.prove
 (`!f:A->real^M^N s a.
     FINITE s /\ a IN s
     ==> msum (s DELETE a) f = msum s f - f a`,
  ("@binding:Multivariate/msum.ml:134:4:MSUM_DELETE:0", {miz|!(f:A->real^M^N) s a. (FINITE s /\ a IN s ==> msum (s DELETE a) f = msum s f - f a) by (REWRITE_TAC [CART_EQ_FULL; MATRIX_SUB_COMPONENT; MSUM_COMPONENT] THEN SIMP_TAC [SUM_DELETE]);
|miz}));;

let MSUM_INCL_EXCL = Miz3_inline.prove
 (`!s t (f:A->real^M^N).
     FINITE s /\ FINITE t
     ==> msum s f + msum t f = msum (s UNION t) f + msum (s INTER t) f`,
  ("@binding:Multivariate/msum.ml:141:4:MSUM_INCL_EXCL:0", {miz|!s t (f:A->real^M^N). (FINITE s /\ FINITE t
==> msum s f + msum t f = msum (s UNION t) f + msum (s INTER t) f) by (REWRITE_TAC [CART_EQ_FULL; MSUM_COMPONENT; MATRIX_ADD_COMPONENT] THEN SIMP_TAC [SUM_INCL_EXCL]);
|miz}));;

let MSUM_NEG = Miz3_inline.prove
 (`!f:A->real^M^N s. msum s (\x. --f x) = --msum s f`,
  ("@binding:Multivariate/msum.ml:148:4:MSUM_NEG:0", {miz|!(f:A->real^M^N) s. (msum s (\x. --f x) = --msum s f) by REWRITE_TAC [CART_EQ_FULL; MSUM_COMPONENT; MATRIX_NEG_COMPONENT; SUM_NEG];
|miz}));;

let MSUM_EQ = Miz3_inline.prove
 (`!f g:A->real^M^N s. (!x. x IN s ==> (f x = g x)) ==> (msum s f = msum s g)`,
  ("@binding:Multivariate/msum.ml:152:4:MSUM_EQ:0", {miz|!(f:A->real^M^N) g s. ((forall x. x IN s ==> f x = g x) ==> msum s f = msum s g) by (REWRITE_TAC [CART_EQ_FULL; MSUM_COMPONENT] THEN SIMP_TAC [SUM_EQ]);
|miz}));;

let MSUM_SUPERSET = Miz3_inline.prove
 (`!f:A->real^M^N u v.
        u SUBSET v /\ (!x. x IN v /\ ~(x IN u) ==> (f(x) = mat 0))
        ==> (msum v f = msum u f)`,
  ("@binding:Multivariate/msum.ml:156:4:MSUM_SUPERSET:0", {miz|!(f:A->real^M^N) u v. (u SUBSET v /\ (forall x. x IN v /\ ~(x IN u) ==> f x = mat 0)
==> msum v f = msum u f) by (REWRITE_TAC [CART_EQ_FULL; MSUM_COMPONENT; MAT_0_COMPONENT] THEN SIMP_TAC [SUM_SUPERSET]);
|miz}));;

let MSUM_SUPPORT_EXPLICIT = Miz3_inline.prove
 (`!f:A->real^M^N s. msum {x | x IN s /\ ~(f x = mat 0)} f = msum s f`,
  ("@binding:Multivariate/msum.ml:163:4:MSUM_SUPPORT_EXPLICIT:0", {miz|!(f:A->real^M^N) s. (msum {x | x IN s /\ ~(f x = mat 0)} f = msum s f)
proof
  let f be A->real^M^N;
  let s be A->bool;
  {x | x IN s /\ ~(f x = mat 0)} SUBSET s /\
  (forall x.
       x IN s /\ ~(x IN {x | x IN s /\ ~(f x = mat 0)}) ==> f x = mat 0) [sufficient2] by SET_TAC [];
  msum s f = msum {x | x IN s /\ ~(f x = mat 0)} f [sufficient] by MATCH_MP_TAC MSUM_SUPERSET, sufficient2;
qed by CONV_TAC SYM_CONV, sufficient;
|miz}));;

let MSUM_SUPPORT = Miz3_inline.prove
 (`!f s. msum (support (+) f s) f = msum s f`,
  ("@binding:Multivariate/msum.ml:168:4:MSUM_SUPPORT:0", {miz|!(f:?285144->real^?285152^?285153) s. (msum (support (+) f s) f = msum s f) by SIMP_TAC [support; NEUTRAL_MATRIX_ADD; MSUM_SUPPORT_EXPLICIT];
|miz}));;

let MSUM_UNIV = Miz3_inline.prove
 (`!f:A->real^M^N s.
     support (+) f (:A) SUBSET s ==> msum s f = msum (:A) f`,
  ("@binding:Multivariate/msum.ml:172:4:MSUM_UNIV:0", {miz|!(f:A->real^M^N) s. (support (+) f (:A) SUBSET s ==> msum s f = msum (:A) f)
proof
  forall (f :A->real^M^N) s.
      {x | x IN (:A) /\ ~((f :A->real^M^N) x = mat 0)} SUBSET s
      ==> msum s (f :A->real^M^N) = msum (:A) (f :A->real^M^N) [sufficient]
  proof
    let f be A->real^M^N;
    let s be A->bool;
    assume {x | x IN (:A) /\ ~(f x = mat 0)} SUBSET s [hyp];
    ((((=) :((A->real^M^N)->real^M^N)->((A->real^M^N)->real^M^N)->bool)
      ((msum :(A->bool)->(A->real^M^N)->real^M^N)
       ((GSPEC :(A->bool)->A->bool)
        (\(v :A).
         (((?) :(A->bool)->bool)
          (\(x :A).
           ((((SETSPEC :A->bool->A->bool) (v :A))
             ((((/\) :bool->bool->bool)
               ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))
              (((~) :bool->bool)
               ((((=) :real^M^N->real^M^N->bool) ((f :A->real^M^N) (x :A)))
                ((mat :num->real^M^N) ((NUMERAL :num->num) (_0 :num)))))))
            (x :A))))))))
     ((msum :(A->bool)->(A->real^M^N)->real^M^N)
      ((GSPEC :(A->bool)->A->bool)
       (\(v :A).
        (((?) :(A->bool)->bool)
         (\(x :A).
          ((((SETSPEC :A->bool->A->bool) (v :A))
            ((((/\) :bool->bool->bool)
              ((((IN) :A->(A->bool)->bool) (x :A)) (UNIV :A->bool)))
             (((~) :bool->bool)
              ((((=) :real^M^N->real^M^N->bool) ((f :A->real^M^N) (x :A)))
               ((mat :num->real^M^N) ((NUMERAL :num->num) (_0 :num)))))))
           (x :A)))))))) [sufficient3] by (AP_TERM_TAC THEN ASM SET_TAC []), hyp;
    msum {x | x IN s /\ ~(f x = mat 0)} f =
    msum {x | x IN (:A) /\ ~(f x = mat 0)} f [sufficient2] by AP_THM_TAC, hyp, sufficient3;
  qed by ONCE_REWRITE_TAC [GSYM MSUM_SUPPORT_EXPLICIT], sufficient2;
qed by REWRITE_TAC [support; NEUTRAL_MATRIX_ADD], sufficient;
|miz}));;

let MSUM_EQ_SUPERSET = Miz3_inline.prove
 (`!(f:A->real^M^N) s t.
        FINITE t /\ t SUBSET s /\
        (!x. x IN t ==> (f x = g x)) /\
        (!x. x IN s /\ ~(x IN t) ==> f(x) = mat 0)
        ==> msum s f = msum t g`,
  ("@binding:Multivariate/msum.ml:179:4:MSUM_EQ_SUPERSET:0", {miz|parameter g be A->real^M^N;
forall f s t.
    FINITE t /\
    t SUBSET s /\
    (forall x. x IN t ==> f x = g x) /\
    (forall x. x IN s /\ ~(x IN t) ==> f x = mat 0)
    ==> msum s f = msum t g by MESON_TAC [MSUM_SUPERSET; MSUM_EQ];
|miz}));;

let MSUM_UNION_RZERO = Miz3_inline.prove
 (`!f:A->real^M^N u v.
        (!x. x IN v /\ ~(x IN u) ==> (f(x) = mat 0))
        ==> (msum (u UNION v) f = msum u f)`,
  ("@binding:Multivariate/msum.ml:187:4:MSUM_UNION_RZERO:0", {miz|!(f:A->real^M^N) u v. ((forall x. x IN v /\ ~(x IN u) ==> f x = mat 0)
==> msum (u UNION v) f = msum u f)
proof
  let f be A->real^M^N;
  let u v be A->bool;
  assume forall x. x IN v /\ ~(x IN u) ==> f x = mat 0 [hyp];
  u SUBSET u UNION v /\
  (forall x. x IN u UNION v /\ ~(x IN u) ==> f x = mat 0) [sufficient] by ASM SET_TAC [], hyp;
qed by MATCH_MP_TAC MSUM_SUPERSET, sufficient;
|miz}));;

let MSUM_UNION_LZERO = Miz3_inline.prove
 (`!f:A->real^M^N u v.
        (!x. x IN u /\ ~(x IN v) ==> (f(x) = mat 0))
        ==> (msum (u UNION v) f = msum v f)`,
  ("@binding:Multivariate/msum.ml:193:4:MSUM_UNION_LZERO:0", {miz|!(f:A->real^M^N) u v. ((forall x. x IN u /\ ~(x IN v) ==> f x = mat 0)
==> msum (u UNION v) f = msum v f)
proof
  let f be A->real^M^N;
  let u v be A->bool;
  assume forall x. x IN u /\ ~(x IN v) ==> f x = mat 0 [hyp];
  v SUBSET u UNION v /\
  (forall x. x IN u UNION v /\ ~(x IN v) ==> f x = mat 0) [sufficient] by ASM SET_TAC [], hyp;
qed by MATCH_MP_TAC MSUM_SUPERSET, sufficient;
|miz}));;

let MSUM_RESTRICT = Miz3_inline.prove
 (`!f:A->real^M^N s. msum s (\x. if x IN s then f(x) else mat 0) = msum s f`,
  ("@binding:Multivariate/msum.ml:199:4:MSUM_RESTRICT:0", {miz|!(f:A->real^M^N) s. (msum s (\x. if x IN s then f x else mat 0) = msum s f)
proof
  let f be A->real^M^N;
  let s be A->bool;
  forall x. x IN s ==> (\x. if x IN s then f x else mat 0) x = f x [sufficient] by SIMP_TAC [];
qed by MATCH_MP_TAC MSUM_EQ, sufficient;
|miz}));;

let MSUM_RESTRICT_SET = Miz3_inline.prove
 (`!P s f:A->real^M^N. msum {x | x IN s /\ P x} f =
                       msum s (\x. if P x then f x else mat 0)`,
  ("@binding:Multivariate/msum.ml:203:4:MSUM_RESTRICT_SET:0", {miz|!P s (f:A->real^M^N). (msum {x | x IN s /\ P x} f = msum s (\x. if P x then f x else mat 0)) by (REWRITE_TAC [CART_EQ_FULL; MSUM_COMPONENT; MAT_0_COMPONENT; COND_COMPONENT] THEN SIMP_TAC [SUM_RESTRICT_SET; COND_COMPONENT]);
|miz}));;

let MSUM_CASES = Miz3_inline.prove
 (`!s P f g. FINITE s
             ==> msum s (\x:A. if P x then (f x):real^M^N else g x) =
                 msum {x | x IN s /\ P x} f + msum {x | x IN s /\ ~P x} g`,
  ("@binding:Multivariate/msum.ml:210:4:MSUM_CASES:0", {miz|!s P (f:A->real^M^N) g. (FINITE s
==> msum s (\x. if P x then f x else g x) =
    msum {x | x IN s /\ P x} f + msum {x | x IN s /\ ~P x} g) by (REWRITE_TAC
  [CART_EQ_FULL; MSUM_COMPONENT; MATRIX_ADD_COMPONENT; COND_COMPONENT] THEN SIMP_TAC [SUM_CASES]);
|miz}));;

let MSUM_SING = Miz3_inline.prove
 (`!f:A->real^M^N x. msum {x} f = f(x)`,
  ("@binding:Multivariate/msum.ml:218:4:MSUM_SING:0", {miz|!(f:A->real^M^N) x. (msum {x} f = f x) by SIMP_TAC [MSUM_CLAUSES; FINITE_RULES; NOT_IN_EMPTY; MATRIX_ADD_RID];
|miz}));;

let VECTORIZE_MSUM = Miz3_inline.prove
 (`!s f:A->real^M^N. vectorize (msum s f) = vsum s (\x. vectorize (f x))`,
  ("@binding:Multivariate/msum.ml:222:4:VECTORIZE_MSUM:0", {miz|!s (f:A->real^M^N). (vectorize (msum s f) = vsum s (\x. vectorize (f x))) by SIMP_TAC
  [CART_EQ;
  VECTORIZE_COMPONENT;
  DIMINDEX_FINITE_PROD;
  VSUM_COMPONENT;
  MSUM_COMPONENT];
|miz}));;

let MSUM_NORM = Miz3_inline.prove
 (`!s f:A->real^M^N. FINITE s ==> norm(msum s f) <= sum s (\x. norm(f x))`,
  ("@binding:Multivariate/msum.ml:227:4:MSUM_NORM:0", {miz|!s (f:A->real^M^N). (FINITE s ==> norm (msum s f) <= sum s (\x. norm (f x))) by (REWRITE_TAC [matrix_norm; VECTORIZE_MSUM] THEN SIMP_TAC [VSUM_NORM]);
|miz}));;

let MSUM_NORM_LE = Miz3_inline.prove
 (`!s f:A->real^M^N g. FINITE s /\ (!x. x IN s ==> norm(f x) <= g(x))
                       ==> norm(msum s f) <= sum s g`,
  ("@binding:Multivariate/msum.ml:231:4:MSUM_NORM_LE:0", {miz|!s (f:A->real^M^N) g. (FINITE s /\ (forall x. x IN s ==> norm (f x) <= g x)
==> norm (msum s f) <= sum s g)
proof
  let s be A->bool;
  let f be A->real^M^N;
  let g be A->real;
  assume FINITE s /\ (forall x. x IN s ==> norm (f x) <= g x) [hyp];
  exists y. norm (msum s f) <= y /\ y <= sum s g [sufficient]
  proof
    take sum s (\x. norm (f x));
  qed by ASM_SIMP_TAC [MSUM_NORM; SUM_LE], hyp;
qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient;
|miz}));;

let MSUM_NORM_TRIANGLE = Miz3_inline.prove
 (`!s f:A->real^M^N b. FINITE s /\ sum s (\a. norm(f a)) <= b
                       ==> norm(msum s f) <= b`,
  ("@binding:Multivariate/msum.ml:238:4:MSUM_NORM_TRIANGLE:0", {miz|!s (f:A->real^M^N) b. (FINITE s /\ sum s (\a. norm (f a)) <= b ==> norm (msum s f) <= b) by MESON_TAC [MSUM_NORM; REAL_LE_TRANS];
|miz}));;

let MSUM_NORM_BOUND = Miz3_inline.prove
 (`!s f:A->real^M^N b. FINITE s /\ (!x. x IN s ==> norm(f(x)) <= b)
                       ==> norm(msum s f) <= &(CARD s) * b`,
  ("@binding:Multivariate/msum.ml:243:4:MSUM_NORM_BOUND:0", {miz|!s (f:A->real^M^N) b. (FINITE s /\ (forall x. x IN s ==> norm (f x) <= b)
==> norm (msum s f) <= &(CARD s) * b) by SIMP_TAC [GSYM SUM_CONST; MSUM_NORM_LE];
|miz}));;

let MSUM_CLAUSES_NUMSEG = Miz3_inline.prove
 (`(!m. msum(m..0) f = if m = 0 then f(0) else mat 0:real^M^N) /\
   (!m n. msum(m..SUC n) f = if m <= SUC n then msum(m..n) f + f(SUC n)
                             else msum(m..n) f)`,
  ("@binding:Multivariate/msum.ml:248:4:MSUM_CLAUSES_NUMSEG:0", {miz|parameter f be num->real^M^N;
(forall m. msum (m..0) f = (if m = 0 then f 0 else mat 0)) /\
(forall m n.
     msum (m..SUC n) f =
     (if m <= SUC n then msum (m..n) f + f (SUC n) else msum (m..n) f))
proof
  now [first]
    let m be num;
    thus msum (if m = 0 then {0} else {}) f = (if m = 0 then f 0 else mat 0)
    proof
      cases;
      suppose m = 0 [case_hyp];
      qed by ASM_SIMP_TAC [MSUM_SING; MSUM_CLAUSES; FINITE_NUMSEG; IN_NUMSEG], case_hyp;
      suppose ~(m = 0) [case_hyp2];
      qed by ASM_SIMP_TAC [MSUM_SING; MSUM_CLAUSES; FINITE_NUMSEG; IN_NUMSEG], case_hyp2;
    end;
  end;
  now [second]
    let m n be num;
    thus msum (if m <= SUC n then SUC n INSERT (m..n) else m..n) f =
    (if m <= SUC n then msum (m..n) f + f (SUC n) else msum (m..n) f)
    proof
      cases;
      suppose m <= SUC n [case_hyp3];
        (if SUC n <= n then msum (m..n) f else f (SUC n) + msum (m..n) f) =
        msum (m..n) f + f (SUC n) [sufficient2] by REWRITE_TAC [ARITH_RULE `~(SUC n <= n)`; MATRIX_ADD_AC];
        msum (SUC n INSERT (m..n)) f =
        (if true then msum (m..n) f + f (SUC n) else msum (m..n) f) [reduced] by ASM_SIMP_TAC [MSUM_SING; MSUM_CLAUSES; FINITE_NUMSEG; IN_NUMSEG], case_hyp3, sufficient2;
      qed by REWRITE_TAC, case_hyp3, reduced;
      suppose ~(m <= SUC n) [case_hyp4];
      qed by REWRITE_TAC, case_hyp4;
    end;
  end;
  (forall m.
       msum (if m = 0 then {0} else {}) f =
       (if m = 0 then f 0 else mat 0)) /\
  (forall m n.
       msum (if m <= SUC n then SUC n INSERT (m..n) else m..n) f =
       (if m <= SUC n then msum (m..n) f + f (SUC n) else msum (m..n) f)) [sufficient] by REPEAT STRIP_TAC, first, second;
qed by REWRITE_TAC [NUMSEG_CLAUSES], sufficient;
|miz}));;

let MSUM_CLAUSES_RIGHT = Miz3_inline.prove
 (`!f m n. 0 < n /\ m <= n ==> msum(m..n) f = msum(m..n-1) f + (f n):real^M^N`,
  ("@binding:Multivariate/msum.ml:257:4:MSUM_CLAUSES_RIGHT:0", {miz|!(f:num->real^M^N) m n. (0 < n /\ m <= n ==> msum (m..n) f = msum (m..n - 1) f + f n)
proof
  let f be num->real^M^N;
  let m be num;
  0 < 0 /\ m <= 0 ==> msum (m..0) f = msum (m..0 - 1) f + f 0 [base] by SIMP_TAC [LT_REFL; MSUM_CLAUSES_NUMSEG; SUC_SUB1];
  now [step]
    let n be num;
    thus 0 < SUC n /\ m <= SUC n
    ==> msum (m..SUC n) f = msum (m..SUC n - 1) f + f (SUC n) by SIMP_TAC [LT_REFL; MSUM_CLAUSES_NUMSEG; SUC_SUB1];
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let MSUM_CMUL_NUMSEG = Miz3_inline.prove
 (`!f c m n. msum (m..n) (\x. c %% f x) = c %% msum (m..n) f:real^M^N`,
  ("@binding:Multivariate/msum.ml:262:4:MSUM_CMUL_NUMSEG:0", {miz|!(f:num->real^M^N) c m n. (msum (m..n) (\x. c %% f x) = c %% msum (m..n) f) by SIMP_TAC [MSUM_LMUL; FINITE_NUMSEG];
|miz}));;

let MSUM_EQ_NUMSEG = Miz3_inline.prove
 (`!f g m n.
         (!x. m <= x /\ x <= n ==> (f x = g x:real^M^N))
         ==> (msum(m .. n) f = msum(m .. n) g)`,
  ("@binding:Multivariate/msum.ml:266:4:MSUM_EQ_NUMSEG:0", {miz|!(f:num->real^M^N) g m n. ((forall x. m <= x /\ x <= n ==> f x = g x)
==> msum (m..n) f = msum (m..n) g)
proof
  let f g be num->real^M^N;
  let m n be num;
  assume forall x. m <= x /\ x <= n ==> f x = g x [hyp];
  forall x. x IN m..n ==> f x = g x [sufficient] by ASM_SIMP_TAC [FINITE_NUMSEG; IN_NUMSEG], hyp;
qed by MATCH_MP_TAC MSUM_EQ, sufficient;
|miz}));;

let MSUM_IMAGE_GEN = Miz3_inline.prove
 (`!f:A->B (g:A->real^M^N) s.
        FINITE s
        ==> (msum s g =
             msum (IMAGE f s) (\y. msum {x | x IN s /\ (f(x) = y)} g))`,
  ("@binding:Multivariate/msum.ml:273:4:MSUM_IMAGE_GEN:0", {miz|!(f:A->B) (g:A->real^M^N) s. (FINITE s
==> msum s g = msum (IMAGE f s) (\y. msum {x | x IN s /\ f x = y} g)) by (REWRITE_TAC [CART_EQ_FULL; MSUM_COMPONENT] THEN SIMP_TAC [SUM_IMAGE_GEN]);
|miz}));;

let MSUM_GROUP = Miz3_inline.prove
 (`!f:A->B (g:A->real^M^N) s t.
        FINITE s /\ IMAGE f s SUBSET t
        ==> msum t (\y. msum {x | x IN s /\ f(x) = y} g) = msum s g`,
  ("@binding:Multivariate/msum.ml:280:4:MSUM_GROUP:0", {miz|!(f:A->B) (g:A->real^M^N) s t. (FINITE s /\ IMAGE f s SUBSET t
==> msum t (\y. msum {x | x IN s /\ f x = y} g) = msum s g) by (REWRITE_TAC [CART_EQ_FULL; MSUM_COMPONENT] THEN SIMP_TAC [SUM_GROUP]);
|miz}));;

let MSUM_GROUP_RELATION = Miz3_inline.prove
 (`!R:A->B->bool (g:A->real^M^N) s t.
         FINITE s /\
         (!x. x IN s ==> ?!y. y IN t /\ R x y)
         ==> msum t (\y. msum {x | x IN s /\ R x y} g) = msum s g`,
  ("@binding:Multivariate/msum.ml:286:4:MSUM_GROUP_RELATION:0", {miz|!(R:A->B->bool) (g:A->real^M^N) s t. (FINITE s /\ (forall x. x IN s ==> (existsunique y. y IN t /\ R x y))
==> msum t (\y. msum {x | x IN s /\ R x y} g) = msum s g) by (REWRITE_TAC [CART_EQ_FULL; MSUM_COMPONENT] THEN SIMP_TAC [SUM_GROUP_RELATION]);
|miz}));;

let MSUM_VMUL = Miz3_inline.prove
 (`!f v:real^M^N s. (sum s f) %% v = msum s (\x:A. f(x) %% v)`,
  ("@binding:Multivariate/msum.ml:294:4:MSUM_VMUL:0", {miz|!(f:A->real) (v:real^M^N) s. (sum s f %% v = msum s (\x. f x %% v)) by REWRITE_TAC [MSUM_RMUL];
|miz}));;

let MSUM_DELTA = Miz3_inline.prove
 (`!s a. msum s (\x:A. if x = a then b else mat 0:real^M^N) =
         if a IN s then b else mat 0`,
  ("@binding:Multivariate/msum.ml:298:4:MSUM_DELTA:0", {miz|parameter b be real^M^N;
!(s:A->bool) a. (msum s (\x. if x = a then b else mat 0) = (if a IN s then b else mat 0)) by (REWRITE_TAC [CART_EQ_FULL; MSUM_COMPONENT; COND_COMPONENT] THEN SIMP_TAC [MAT_0_COMPONENT; SUM_DELTA]);
|miz}));;

let MSUM_ADD_NUMSEG = Miz3_inline.prove
 (`!f g m n.
     msum(m..n) (\i. f i + g i) = msum(m..n) f + msum(m..n) g:real^M^N`,
  ("@binding:Multivariate/msum.ml:304:4:MSUM_ADD_NUMSEG:0", {miz|!(f:num->real^M^N) g m n. (msum (m..n) (\i. f i + g i) = msum (m..n) f + msum (m..n) g) by SIMP_TAC [MSUM_ADD; FINITE_NUMSEG];
|miz}));;

let MSUM_SUB_NUMSEG = Miz3_inline.prove
 (`!f g m n.
     msum(m..n) (\i. f i - g i) = msum(m..n) f - msum(m..n) g:real^M^N`,
  ("@binding:Multivariate/msum.ml:309:4:MSUM_SUB_NUMSEG:0", {miz|!(f:num->real^M^N) g m n. (msum (m..n) (\i. f i - g i) = msum (m..n) f - msum (m..n) g) by SIMP_TAC [MSUM_SUB; FINITE_NUMSEG];
|miz}));;

let MSUM_ADD_SPLIT = Miz3_inline.prove
 (`!f m n p.
       m <= n + 1
       ==> msum(m..n + p) f = msum(m..n) f + msum(n + 1..n + p) f:real^M^N`,
  ("@binding:Multivariate/msum.ml:314:4:MSUM_ADD_SPLIT:0", {miz|!(f:num->real^M^N) m n p. (m <= n + 1
==> msum (m..n + p) f = msum (m..n) f + msum (n + 1..n + p) f) by (REWRITE_TAC [CART_EQ_FULL; MSUM_COMPONENT; MATRIX_ADD_COMPONENT] THEN SIMP_TAC [SUM_ADD_SPLIT]);
|miz}));;

let MSUM_MSUM_PRODUCT = Miz3_inline.prove
 (`!s:A->bool t:A->B->bool x.
        FINITE s /\ (!i. i IN s ==> FINITE(t i))
        ==> msum s (\i. msum (t i) (x i)) =
            msum {i,j | i IN s /\ j IN t i} (\(i,j). x i j):real^M^N`,
  ("@binding:Multivariate/msum.ml:321:4:MSUM_MSUM_PRODUCT:0", {miz|!s t (x:A->B->real^M^N). (FINITE s /\ (forall i. i IN s ==> FINITE (t i))
==> msum s (\i. msum (t i) (x i)) =
    msum {i,j | i IN s /\ j IN t i} (\(i,j). x i j))
proof
  forall s t (x :A->B->real^M^N).
      FINITE s /\ (forall i. i IN s ==> FINITE (t i))
      ==> (forall i i'.
               sum {x,j | x IN s /\ j IN t x}
               (\(x',j). (x :A->B->real^M^N) x' j$i$i') =
               sum {i,j | i IN s /\ j IN t i}
               (\x'. (\(i,j). (x :A->B->real^M^N) i j) x'$i$i')) [sufficient2]
  proof
    let s be A->bool;
    let t be A->B->bool;
    let x be A->B->real^M^N;
    assume FINITE s /\ (forall i. i IN s ==> FINITE (t i)) [hyp];
    let i i' be num;
  qed by (AP_TERM_TAC THEN REWRITE_TAC [FUN_EQ_THM; FORALL_PAIR_THM]), hyp;
  forall s t (x :A->B->real^M^N).
      FINITE s /\ (forall i. i IN s ==> FINITE (t i))
      ==> (forall i i'.
               sum s
               (\x'. sum (t x') (\x''. (x :A->B->real^M^N) x' x''$i$i')) =
               sum {i,j | i IN s /\ j IN t i}
               (\x'. (\(i,j). (x :A->B->real^M^N) i j) x'$i$i')) [sufficient] by SIMP_TAC [SUM_SUM_PRODUCT], sufficient2;
qed by REWRITE_TAC [CART_EQ_FULL; MSUM_COMPONENT; COND_COMPONENT], sufficient;
|miz}));;

let MSUM_IMAGE_NONZERO = Miz3_inline.prove
 (`!d:B->real^M^N i:A->B s.
     FINITE s /\
     (!x y. x IN s /\ y IN s /\ ~(x = y) /\ i x = i y ==> d(i x) = mat 0)
     ==> msum (IMAGE i s) d = msum s (d o i):real^M^N`,
  ("@binding:Multivariate/msum.ml:330:4:MSUM_IMAGE_NONZERO:0", {miz|!(d:B->real^M^N) (i:A->B) s. (FINITE s /\
(forall x y.
     x IN s /\ y IN s /\ ~(x = y) /\ i x = i y ==> d (i x) = mat 0)
==> msum (IMAGE i s) d = msum s (d o i))
proof
  let d be B->real^M^N;
  let i be A->B;
  now [sufficient4]
    let a be A;
    let s be A->bool;
    thus ((forall x y.
          x IN s /\ y IN s /\ ~(x = y) /\ i x = i y ==> d (i y) = mat 0)
     ==> msum (IMAGE i s) d = msum s (d o i)) /\
    ~(a IN s) /\
    FINITE s
    ==> (forall x' y.
             x' IN a INSERT s /\ y IN a INSERT s /\ ~(x' = y) /\ i x' = i y
             ==> d (i y) = mat 0)
    ==> (if i a IN IMAGE i s
         then msum (IMAGE i s) d
         else d (i a) + msum (IMAGE i s) d) =
        (d o i) a + msum s (d o i)
    proof
      ((forall x y.
            x IN s /\ y IN s /\ ~(x = y) /\ i x = i y ==> d (i y) = mat 0)
       ==> msum (IMAGE i s) d = msum s (d o i)) /\
      ~(a IN s) /\
      FINITE s
      ==> (forall x' y.
               (x' = a \/ x' IN s) /\
               (y = a \/ y IN s) /\
               ~(x' = y) /\
               i x' = i y
               ==> d (i y) = mat 0)
      ==> (if i a IN IMAGE i s
           then msum (IMAGE i s) d
           else d (i a) + msum (IMAGE i s) d) =
          (d o i) a + msum s (d o i) [sufficient5]
      proof
        assume ((forall x y.
              x IN s /\ y IN s /\ ~(x = y) /\ i x = i y ==> d (i y) = mat 0)
         ==> msum (IMAGE i s) d = msum s (d o i)) /\
        ~(a IN s) /\
        FINITE s [hyp];
        assume forall x' y.
            (x' = a \/ x' IN s) /\ (y = a \/ y IN s) /\ ~(x' = y) /\ i x' = i y
            ==> d (i y) = mat 0 [hyp2];
        msum s (d o i) = msum (IMAGE i s) d [first] by ASM_MESON_TAC [], hyp, hyp2;
        (if i a IN IMAGE i s
         then msum (IMAGE i s) d
         else d (i a) + msum (IMAGE i s) d) =
        (d o i) a + msum (IMAGE i s) d [second]
        proof
          cases;
          suppose i a IN IMAGE i s [case_hyp];
            msum (IMAGE i s) d = d (i a) + msum (IMAGE i s) d [sufficient6] by (REWRITE_TAC [MATRIX_ARITH `a = x + a <=> x = mat 0:real^M^N`] THEN ASM_MESON_TAC [IN_IMAGE]), hyp, hyp2, case_hyp;
            msum (IMAGE i s) d = (d o i) a + msum (IMAGE i s) d [reduced] by ASM_REWRITE_TAC [o_THM], hyp, hyp2, case_hyp, sufficient6;
          qed by REWRITE_TAC, case_hyp, reduced;
          suppose ~(i a IN IMAGE i s) [case_hyp2];
          qed by ASM_REWRITE_TAC [o_THM], case_hyp2;
        end;
      qed by SUBGOAL_THEN
        `msum s ((d:B->real^M^N) o (i:A->B)) = msum (IMAGE i s) d`
        SUBST1_TAC, hyp, hyp2, first, second;
    qed by REWRITE_TAC [IN_INSERT], sufficient5;
  end;
  forall x s.
      ((forall x y.
            x IN s /\ y IN s /\ ~(x = y) /\ i x = i y ==> d (i y) = mat 0)
       ==> msum (IMAGE i s) d = msum s (d o i)) /\
      ~(x IN s) /\
      FINITE s
      ==> (forall x' y.
               x' IN x INSERT s /\
               y IN x INSERT s /\
               ~(x' = y) /\
               i x' = i y
               ==> d (i y) = mat 0)
      ==> (if i x IN IMAGE i s
           then msum (IMAGE i s) d
           else d (i x) + msum (IMAGE i s) d) =
          (d o i) x + msum s (d o i) [sufficient3] by MAP_EVERY X_GEN_TAC [`a:A`; `s:A->bool`], sufficient4;
  ((forall x y.
        x IN {} /\ y IN {} /\ ~(x = y) /\ i x = i y ==> d (i x) = mat 0)
   ==> msum (IMAGE i {}) d = msum {} (d o i)) /\
  (forall x s.
       ((forall x y.
             x IN s /\ y IN s /\ ~(x = y) /\ i x = i y
             ==> d (i x) = mat 0)
        ==> msum (IMAGE i s) d = msum s (d o i)) /\
       ~(x IN s) /\
       FINITE s
       ==> (forall x' y.
                x' IN x INSERT s /\
                y IN x INSERT s /\
                ~(x' = y) /\
                i x' = i y
                ==> d (i x') = mat 0)
       ==> msum (IMAGE i (x INSERT s)) d = msum (x INSERT s) (d o i)) [sufficient2] by SIMP_TAC [IMAGE_CLAUSES; MSUM_CLAUSES; FINITE_IMAGE], sufficient3;
  forall s.
      FINITE s
      ==> (forall x y.
               x IN s /\ y IN s /\ ~(x = y) /\ i x = i y
               ==> d (i x) = mat 0)
      ==> msum (IMAGE i s) d = msum s (d o i) [sufficient] by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by ONCE_REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let MSUM_UNION_NONZERO = Miz3_inline.prove
 (`!f:A->real^M^N s t.
     FINITE s /\ FINITE t /\ (!x. x IN s INTER t ==> f(x) = mat 0)
     ==> msum (s UNION t) f = msum s f + msum t f`,
  ("@binding:Multivariate/msum.ml:346:4:MSUM_UNION_NONZERO:0", {miz|!(f:A->real^M^N) s t. (FINITE s /\ FINITE t /\ (forall x. x IN s INTER t ==> f x = mat 0)
==> msum (s UNION t) f = msum s f + msum t f) by (REWRITE_TAC
  [CART_EQ_FULL; MSUM_COMPONENT; MATRIX_ADD_COMPONENT; MAT_0_COMPONENT] THEN SIMP_TAC [SUM_UNION_NONZERO]);
|miz}));;

let MSUM_UNIONS_NONZERO = Miz3_inline.prove
 (`!f:A->real^M^N s.
     FINITE s /\ (!t. t IN s ==> FINITE t) /\
     (!t1 t2 x. t1 IN s /\ t2 IN s /\ ~(t1 = t2) /\ x IN t1 /\ x IN t2
                ==> f x = mat 0)
     ==> msum (UNIONS s) f = msum s (\t. msum t f)`,
  ("@binding:Multivariate/msum.ml:354:4:MSUM_UNIONS_NONZERO:0", {miz|!(f:A->real^M^N) s. (FINITE s /\
(forall t. t IN s ==> FINITE t) /\
(forall t1 t2 x.
     t1 IN s /\ t2 IN s /\ ~(t1 = t2) /\ x IN t1 /\ x IN t2
     ==> f x = mat 0)
==> msum (UNIONS s) f = msum s (\t. msum t f))
proof
  let f be A->real^M^N;
  now [sufficient4]
    let t be A->bool;
    let s be (A->bool)->bool;
    thus ((forall t. t IN s ==> FINITE t) /\
     (forall t1 t2 x.
          t1 IN s /\ t2 IN s /\ ~(t1 = t2) /\ x IN t1 /\ x IN t2
          ==> f x = mat 0)
     ==> msum (UNIONS s) f = msum s (\t. msum t f)) /\
    ~(t IN s) /\
    FINITE s
    ==> (forall t'. t' = t \/ t' IN s ==> FINITE t') /\
        (forall t1 t2 x.
             (t1 = t \/ t1 IN s) /\
             (t2 = t \/ t2 IN s) /\
             ~(t1 = t2) /\
             x IN t1 /\
             x IN t2
             ==> f x = mat 0)
    ==> msum (t UNION UNIONS s) f = msum (t INSERT s) (\t. msum t f)
    proof
      now [sufficient5]
        assume forall t'. t' = t \/ t' IN s ==> FINITE t' [hyp];
        assume forall t1 t2 x.
            (t1 = t \/ t1 IN s) /\
            (t2 = t \/ t2 IN s) /\
            ~(t1 = t2) /\
            x IN t1 /\
            x IN t2
            ==> f x = mat 0 [hyp2];
        thus ((forall t. t IN s ==> FINITE t) /\
         (forall t1 t2 x.
              t1 IN s /\ t2 IN s /\ ~(t1 = t2) /\ x IN t1 /\ x IN t2
              ==> f x = mat 0)
         ==> msum (UNIONS s) f = msum s (\t. msum t f)) /\
        ~(t IN s) /\
        FINITE s
        ==> msum (t UNION UNIONS s) f = msum (t INSERT s) (\t. msum t f)
        proof
          forall t1 t2 x.
              t1 IN s /\ t2 IN s /\ ~(t1 = t2) /\ x IN t1 /\ x IN t2
              ==> f x = mat 0 [first] by ASM_MESON_TAC [], hyp, hyp2;
          msum (UNIONS s) f = msum s (\t. msum t f)
          ==> ~(t IN s) /\ FINITE s
          ==> msum (t UNION UNIONS s) f = msum t f + msum s (\t. msum t f) [second]
          proof
            ~(t IN s) /\ FINITE s
            ==> msum (t UNION UNIONS s) f = msum t f + msum (UNIONS s) f [sufficient8]
            proof
              assume ~(t IN s) /\ FINITE s [hyp3];
              FINITE t /\
              FINITE (UNIONS s) /\
              (forall x. x IN t INTER UNIONS s ==> f x = mat 0) [sufficient9] by (ASM_SIMP_TAC [FINITE_UNIONS; IN_INTER; IN_UNIONS] THEN ASM_MESON_TAC []), hyp, hyp2, hyp3;
            qed by MATCH_MP_TAC MSUM_UNION_NONZERO, sufficient9;
          qed by DISCH_THEN ((o) SUBST_ALL_TAC SYM), hyp, hyp2, sufficient8;
          ((forall t1 t2 x.
                t1 IN s /\ t2 IN s /\ ~(t1 = t2) /\ x IN t1 /\ x IN t2
                ==> f x = mat 0)
           ==> msum (UNIONS s) f = msum s (\t. msum t f))
          ==> ~(t IN s) /\ FINITE s
          ==> msum (t UNION UNIONS s) f = msum t f + msum s (\t. msum t f) [sufficient7] by ANTS_TAC, hyp, hyp2, first, second;
          ((forall t. t IN s ==> FINITE t) /\
           (forall t1 t2 x.
                t1 IN s /\ t2 IN s /\ ~(t1 = t2) /\ x IN t1 /\ x IN t2
                ==> f x = mat 0)
           ==> msum (UNIONS s) f = msum s (\t. msum t f))
          ==> ~(t IN s) /\ FINITE s
          ==> msum (t UNION UNIONS s) f = msum (t INSERT s) (\t. msum t f) [sufficient6] by ASM_SIMP_TAC [MSUM_CLAUSES], hyp, hyp2, sufficient7;
        qed by ONCE_REWRITE_TAC [IMP_CONJ], sufficient6;
      end;
    qed by DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th)), sufficient5;
  end;
  forall x s.
      ((forall t. t IN s ==> FINITE t) /\
       (forall t1 t2 x.
            t1 IN s /\ t2 IN s /\ ~(t1 = t2) /\ x IN t1 /\ x IN t2
            ==> f x = mat 0)
       ==> msum (UNIONS s) f = msum s (\t. msum t f)) /\
      ~(x IN s) /\
      FINITE s
      ==> (forall t. t = x \/ t IN s ==> FINITE t) /\
          (forall t1 t2 x'.
               (t1 = x \/ t1 IN s) /\
               (t2 = x \/ t2 IN s) /\
               ~(t1 = t2) /\
               x' IN t1 /\
               x' IN t2
               ==> f x' = mat 0)
      ==> msum (x UNION UNIONS s) f = msum (x INSERT s) (\t. msum t f) [sufficient3] by MAP_EVERY X_GEN_TAC [`t:A->bool`; `s:(A->bool)->bool`], sufficient4;
  ((forall (t :A->bool). (t :A->bool) IN {} ==> FINITE (t :A->bool)) /\
   (forall t1 t2 x.
        t1 IN {} /\ t2 IN {} /\ ~(t1 = t2) /\ x IN t1 /\ x IN t2
        ==> f x = mat 0)
   ==> msum (UNIONS {}) f = msum {} (\(t :A->bool). msum (t :A->bool) f)) /\
  (forall x s.
       ((forall (t :A->bool). (t :A->bool) IN s ==> FINITE (t :A->bool)) /\
        (forall t1 t2 x.
             t1 IN s /\ t2 IN s /\ ~(t1 = t2) /\ x IN t1 /\ x IN t2
             ==> f x = mat 0)
        ==> msum (UNIONS s) f =
            msum s (\(t :A->bool). msum (t :A->bool) f)) /\
       ~(x IN s) /\
       FINITE s
       ==> (forall (t :A->bool).
                (t :A->bool) IN x INSERT s ==> FINITE (t :A->bool)) /\
           (forall t1 t2 x'.
                t1 IN x INSERT s /\
                t2 IN x INSERT s /\
                ~(t1 = t2) /\
                x' IN t1 /\
                x' IN t2
                ==> f x' = mat 0)
       ==> msum (UNIONS (x INSERT s)) f =
           msum (x INSERT s) (\(t :A->bool). msum (t :A->bool) f)) [sufficient2] by REWRITE_TAC [UNIONS_0; UNIONS_INSERT; MSUM_CLAUSES; IN_INSERT], sufficient3;
  forall s.
      FINITE s
      ==> (forall t. t IN s ==> FINITE t) /\
          (forall t1 t2 x.
               t1 IN s /\ t2 IN s /\ ~(t1 = t2) /\ x IN t1 /\ x IN t2
               ==> f x = mat 0)
      ==> msum (UNIONS s) f = msum s (\t. msum t f) [sufficient] by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by ONCE_REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let MSUM_CLAUSES_LEFT = Miz3_inline.prove
 (`!f m n. m <= n ==> msum(m..n) f = f m + msum(m + 1..n) f:real^M^N`,
  ("@binding:Multivariate/msum.ml:370:4:MSUM_CLAUSES_LEFT:0", {miz|!(f:num->real^M^N) m n. (m <= n ==> msum (m..n) f = f m + msum (m + 1..n) f) by SIMP_TAC [msum; CART_EQ; LAMBDA_BETA; MATRIX_ADD_COMPONENT; VEC_COMPONENT; SUM_CLAUSES_LEFT];
|miz}));;

let MSUM_DIFFS = Miz3_inline.prove
 (`!m n. msum(m..n) (\k. f(k) - f(k + 1)) =
          if m <= n then f(m) - f(n + 1) else mat 0:real^M^N`,
  ("@binding:Multivariate/msum.ml:375:4:MSUM_DIFFS:0", {miz|parameter f be num->real^M^N;
!m n. (msum (m..n) (\k. f k - f (k + 1)) =
(if m <= n then f m - f (n + 1) else mat 0))
proof
  let m be num;
  msum (m..0) (\k. f k - f (k + 1)) =
  (if m <= 0 then f m - f (0 + 1) else mat 0) [base] by ASM_SIMP_TAC [MSUM_CLAUSES_NUMSEG; LE];
  now [step]
    let n be num;
    assume msum (m..n) (\k. f k - f (k + 1)) =
    (if m <= n then f m - f (n + 1) else mat 0) [hyp];
    thus msum (m..SUC n) (\k. f k - f (k + 1)) =
    (if m <= SUC n then f m - f (SUC n + 1) else mat 0)
    proof
      (if m = SUC n \/ m <= n
       then (if m <= n then f m - f (n + 1) else mat 0) +
            f (SUC n) - f (SUC n + 1)
       else if m <= n then f m - f (n + 1) else mat 0) =
      (if m = SUC n \/ m <= n then f m - f (SUC n + 1) else mat 0) [sufficient]
      proof
        cases;
        suppose m = SUC n [case_hyp];
        qed by ASM_REWRITE_TAC [ARITH_RULE `~(SUC n <= n)`; MATRIX_ADD_LID], case_hyp;
        suppose ~(m = SUC n) [case_hyp2];
          (if m <= n
           then (if m <= n then f m - f (n + 1) else mat 0) +
                f (SUC n) - f (SUC n + 1)
           else if m <= n then f m - f (n + 1) else mat 0) =
          (if m <= n then f m - f (SUC n + 1) else mat 0) [sufficient2]
          proof
            cases;
            suppose m <= n [case_hyp3];
              f m - f (n + 1) + f (SUC n) - f (SUC n + 1) = f m - f (SUC n + 1) [sufficient3] by (REWRITE_TAC [GSYM ADD1] THEN MATRIX_ARITH_TAC), hyp, case_hyp2, case_hyp3;
              (if true then f m - f (n + 1) else mat 0) + f (SUC n) - f (SUC n + 1) =
              (if true then f m - f (SUC n + 1) else mat 0) [reduced] by ASM_REWRITE_TAC [], hyp, case_hyp2, case_hyp3, sufficient3;
            qed by REWRITE_TAC, case_hyp3, reduced;
            suppose ~(m <= n) [case_hyp4];
            qed by REWRITE_TAC, case_hyp4;
          end;
        qed by ASM_REWRITE_TAC [ARITH_RULE `~(SUC n <= n)`; MATRIX_ADD_LID], hyp, case_hyp2, sufficient2;
      end;
    qed by ASM_SIMP_TAC [MSUM_CLAUSES_NUMSEG; LE], hyp, sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let MSUM_DIFFS_ALT = Miz3_inline.prove
 (`!m n. msum(m..n) (\k. f(k + 1) - f(k)) =
         if m <= n then f(n + 1) - f(m) else mat 0:real^M^N`,
  ("@binding:Multivariate/msum.ml:384:4:MSUM_DIFFS_ALT:0", {miz|parameter f be num->real^M^N;
!m n. (msum (m..n) (\k. f (k + 1) - f k) =
(if m <= n then f (n + 1) - f m else mat 0))
proof
  let m n be num;
  --(if m <= n then f m - f (n + 1) else mat 0) =
  (if m <= n then --(f m - f (n + 1)) else mat 0) [sufficient2]
  proof
    cases;
    suppose m <= n [case_hyp];
    qed by REWRITE_TAC, case_hyp;
    suppose ~(m <= n) [case_hyp2];
    qed by ASM_REWRITE_TAC [MATRIX_NEG_SUB; MATRIX_NEG_0], case_hyp2;
  end;
  msum (m..n) (\k. --(f k - f (k + 1))) =
  (if m <= n then --(f m - f (n + 1)) else mat 0) [sufficient] by SIMP_TAC [MSUM_NEG; MSUM_DIFFS], sufficient2;
qed by ONCE_REWRITE_TAC [GSYM MATRIX_NEG_SUB], sufficient;
|miz}));;

let MSUM_DELETE_CASES = Miz3_inline.prove
 (`!x f:A->real^M^N s.
        FINITE s
        ==> msum(s DELETE x) f = if x IN s then msum s f - f x else msum s f`,
  ("@binding:Multivariate/msum.ml:391:4:MSUM_DELETE_CASES:0", {miz|!x (f:A->real^M^N) s. (FINITE s
==> msum (s DELETE x) f = (if x IN s then msum s f - f x else msum s f))
proof
  let x be A;
  let f be A->real^M^N;
  let s be A->bool;
  assume FINITE s [hyp];
  cases;
  suppose x IN s [case_hyp];
    msum (s DELETE x) f = msum (x INSERT (s DELETE x)) f - f x [sufficient] by (ASM_SIMP_TAC [MSUM_CLAUSES; FINITE_DELETE; IN_DELETE] THEN MATRIX_ARITH_TAC), hyp, case_hyp;
    msum (s DELETE x) f = msum s f - f x [reduced] by FIRST_ASSUM
      (fun th ->
         GEN_REWRITE_TAC ((o) RAND_CONV ONCE_DEPTH_CONV)
           [MATCH_MP
              (SET_RULE `x:A IN s ==> s = x INSERT (s DELETE x)`) th]), hyp, case_hyp, sufficient;
  qed by REWRITE_TAC, case_hyp, reduced;
  suppose ~(x IN s) [case_hyp2];
  qed by ASM_SIMP_TAC [SET_RULE `~(x:A IN s) ==> s DELETE x = s`], case_hyp2;
end;
|miz}));;

let MSUM_EQ_GENERAL = Miz3_inline.prove
  (`!s:A->bool t:B->bool (f:A->real^M^N) g h.
        (!y. y IN t ==> ?!x. x IN s /\ h x = y) /\
        (!x. x IN s ==> h x IN t /\ g(h x) = f x)
        ==> msum s f = msum t g`,
   ("@binding:Multivariate/msum.ml:401:4:MSUM_EQ_GENERAL:0", {miz|!s (t:B->bool) (f:A->real^M^N) g h. ((forall y. y IN t ==> (existsunique x. x IN s /\ h x = y)) /\
(forall x. x IN s ==> h x IN t /\ g (h x) = f x)
==> msum s f = msum t g)
proof
  forall s t (f :A->real^M^N) (g :B->real^M^N) h.
      (forall y. y IN t ==> (existsunique x. x IN s /\ h x = y)) /\
      (forall x.
           x IN s
           ==> h x IN t /\
               (forall i.
                    1 <= i /\ i <= dimindex (:N)
                    ==> (forall i'.
                             1 <= i' /\ i' <= dimindex (:M)
                             ==> (g :B->real^M^N) (h x)$i$i' =
                                 (f :A->real^M^N) x$i$i')))
      ==> (forall i.
               1 <= i /\ i <= dimindex (:N)
               ==> (forall i'.
                        1 <= i' /\ i' <= dimindex (:M)
                        ==> sum s (\x. (f :A->real^M^N) x$i$i') =
                            sum t (\x. (g :B->real^M^N) x$i$i'))) [sufficient]
  proof
    let s be A->bool;
    let t be B->bool;
    let f be A->real^M^N;
    let g be B->real^M^N;
    let h be A->B;
    assume (forall y. y IN t ==> (existsunique x. x IN s /\ h x = y)) /\
    (forall x.
         x IN s
         ==> h x IN t /\
             (forall i.
                  1 <= i /\ i <= dimindex (:N)
                  ==> (forall i'.
                           1 <= i' /\ i' <= dimindex (:M)
                           ==> g (h x)$i$i' = f x$i$i'))) [hyp];
    let i be num;
    assume 1 <= i /\ i <= dimindex (:N) [hyp2];
    let i' be num;
    assume 1 <= i' /\ i' <= dimindex (:M) [hyp3];
    exists h.
        (forall y. y IN t ==> (existsunique x. x IN s /\ h x = y)) /\
        (forall x.
             x IN s ==> h x IN t /\ (\x. g x$i$i') (h x) = (\x. f x$i$i') x) [sufficient2] by (EXISTS_TAC `h:A->B` THEN ASM_MESON_TAC []), hyp, hyp2, hyp3;
  qed by MATCH_MP_TAC SUM_EQ_GENERAL, sufficient2;
qed by SIMP_TAC [msum; CART_EQ; LAMBDA_BETA], sufficient;
|miz}));;

let MSUM_EQ_GENERAL_INVERSES = Miz3_inline.prove
 (`!s t (f:A->real^M^N) (g:B->real^M^N) h k.
        (!y. y IN t ==> k y IN s /\ h (k y) = y) /\
        (!x. x IN s ==> h x IN t /\ k (h x) = x /\ g (h x) = f x)
        ==> msum s f = msum t g`,
  ("@binding:Multivariate/msum.ml:410:4:MSUM_EQ_GENERAL_INVERSES:0", {miz|!s (t:B->bool) (f:A->real^M^N) g h k. ((forall y. y IN t ==> k y IN s /\ h (k y) = y) /\
(forall x. x IN s ==> h x IN t /\ k (h x) = x /\ g (h x) = f x)
==> msum s f = msum t g)
proof
  forall s t (f :A->real^M^N) (g :B->real^M^N) h k.
      (forall y. y IN t ==> k y IN s /\ h (k y) = y) /\
      (forall x.
           x IN s
           ==> h x IN t /\
               k (h x) = x /\
               (forall i.
                    1 <= i /\ i <= dimindex (:N)
                    ==> (forall i'.
                             1 <= i' /\ i' <= dimindex (:M)
                             ==> (g :B->real^M^N) (h x)$i$i' =
                                 (f :A->real^M^N) x$i$i')))
      ==> (forall i.
               1 <= i /\ i <= dimindex (:N)
               ==> (forall i'.
                        1 <= i' /\ i' <= dimindex (:M)
                        ==> sum s (\x. (f :A->real^M^N) x$i$i') =
                            sum t (\x. (g :B->real^M^N) x$i$i'))) [sufficient]
  proof
    let s be A->bool;
    let t be B->bool;
    let f be A->real^M^N;
    let g be B->real^M^N;
    let h be A->B;
    let k be B->A;
    assume (forall y. y IN t ==> k y IN s /\ h (k y) = y) /\
    (forall x.
         x IN s
         ==> h x IN t /\
             k (h x) = x /\
             (forall i.
                  1 <= i /\ i <= dimindex (:N)
                  ==> (forall i'.
                           1 <= i' /\ i' <= dimindex (:M)
                           ==> g (h x)$i$i' = f x$i$i'))) [hyp];
    let i be num;
    assume 1 <= i /\ i <= dimindex (:N) [hyp2];
    let i' be num;
    assume 1 <= i' /\ i' <= dimindex (:M) [hyp3];
    exists h k.
        (forall y. y IN t ==> k y IN s /\ h (k y) = y) /\
        (forall x.
             x IN s
             ==> h x IN t /\
                 k (h x) = x /\
                 (\x. g x$i$i') (h x) = (\x. f x$i$i') x) [sufficient2] by (MAP_EVERY EXISTS_TAC [`h:A->B`; `k:B->A`] THEN ASM_MESON_TAC []), hyp, hyp2, hyp3;
  qed by MATCH_MP_TAC SUM_EQ_GENERAL_INVERSES, sufficient2;
qed by SIMP_TAC [msum; CART_EQ; LAMBDA_BETA], sufficient;
|miz}));;

let MSUM_OFFSET = Miz3_inline.prove
 (`!p f m n. msum(m + p..n + p) f = msum(m..n) (\i. f (i + p)):real^M^N`,
  ("@binding:Multivariate/msum.ml:419:4:MSUM_OFFSET:0", {miz|!p (f:num->real^M^N) m n. (msum (m + p..n + p) f = msum (m..n) (\i. f (i + p))) by (REWRITE_TAC [CART_EQ_FULL; MSUM_COMPONENT] THEN SIMP_TAC [SUM_OFFSET]);
|miz}));;

let MSUM_OFFSET_0 = Miz3_inline.prove
 (`!f m n. m <= n ==> msum(m..n) f = msum(0..n - m) (\i. f (i + m)):real^M^N`,
  ("@binding:Multivariate/msum.ml:423:4:MSUM_OFFSET_0:0", {miz|!(f:num->real^M^N) m n. (m <= n ==> msum (m..n) f = msum (0..n - m) (\i. f (i + m))) by (REWRITE_TAC [CART_EQ_FULL; MSUM_COMPONENT] THEN SIMP_TAC [SUM_OFFSET_0]);
|miz}));;

let MSUM_TRIV_NUMSEG = Miz3_inline.prove
 (`!f m n. n < m ==> msum(m..n) f = mat 0:real^M^N`,
  ("@binding:Multivariate/msum.ml:427:4:MSUM_TRIV_NUMSEG:0", {miz|!(f:num->real^M^N) m n. (n < m ==> msum (m..n) f = mat 0) by SIMP_TAC [GSYM NUMSEG_EMPTY; MSUM_CLAUSES];
|miz}));;

let MSUM_CONST_NUMSEG = Miz3_inline.prove
 (`!c m n. msum(m..n) (\n. c) = &((n + 1) - m) %% c:real^M^N`,
  ("@binding:Multivariate/msum.ml:431:4:MSUM_CONST_NUMSEG:0", {miz|!(c:real^M^N) m n. (msum (m..n) (\n. c) = &((n + 1) - m) %% c) by SIMP_TAC [MSUM_CONST; FINITE_NUMSEG; CARD_NUMSEG];
|miz}));;

let MSUM_SUC = Miz3_inline.prove
 (`!f m n. msum (SUC n..SUC m) f = msum (n..m) (f o SUC):real^M^N`,
  ("@binding:Multivariate/msum.ml:435:4:MSUM_SUC:0", {miz|!(f:num->real^M^N) m n. (msum (SUC n..SUC m) f = msum (n..m) (f o SUC))
proof
  let f be num->real^M^N;
  let m n be num;
  SUC n..SUC m = IMAGE SUC (n..m) [first] by (REWRITE_TAC [ADD1; NUMSEG_OFFSET_IMAGE] THEN REWRITE_TAC [ONE; ADD_SUC; ADD_0; ETA_AX]);
  msum (IMAGE SUC (n..m)) f = msum (n..m) (f o SUC) [second] by SIMP_TAC [MSUM_IMAGE; FINITE_NUMSEG; SUC_INJ];
qed by SUBGOAL_THEN `SUC n..SUC m = IMAGE SUC (n..m)` SUBST1_TAC, first, second;
|miz}));;

let MSUM_BIJECTION = Miz3_inline.prove
 (`!f:A->real^M^N p s:A->bool.
                (!x. x IN s ==> p(x) IN s) /\
                (!y. y IN s ==> ?!x. x IN s /\ p(x) = y)
                ==> msum s f = msum s (f o p)`,
  ("@binding:Multivariate/msum.ml:443:4:MSUM_BIJECTION:0", {miz|!(f:A->real^M^N) p s. ((forall x. x IN s ==> p x IN s) /\
(forall y. y IN s ==> (existsunique x. x IN s /\ p x = y))
==> msum s f = msum s (f o p))
proof
  let f be A->real^M^N;
  let p be A->A;
  let s be A->bool;
  assume (forall x. x IN s ==> p x IN s) /\
  (forall y. y IN s ==> (existsunique x. x IN s /\ p x = y)) [hyp];
  exists h.
      (forall y. y IN s ==> (existsunique x. x IN s /\ h x = y)) /\
      (forall x. x IN s ==> h x IN s /\ f (h x) = (f o p) x) [sufficient2]
  proof
    take p;
  qed by ASM_REWRITE_TAC [o_THM], hyp;
  msum s (f o p) = msum s f [sufficient] by MATCH_MP_TAC MSUM_EQ_GENERAL, sufficient2;
qed by CONV_TAC SYM_CONV, hyp, sufficient;
|miz}));;

let MSUM_PARTIAL_SUC = Miz3_inline.prove
 (`!f g:num->real^M^N m n.
        msum (m..n) (\k. f(k) %% (g(k + 1) - g(k))) =
            if m <= n then f(n + 1) %% g(n + 1) - f(m) %% g(m) -
                           msum (m..n) (\k. (f(k + 1) - f(k)) %% g(k + 1))
            else mat 0`,
  ("@binding:Multivariate/msum.ml:452:4:MSUM_PARTIAL_SUC:0", {miz|!f (g:num->real^M^N) m n. (msum (m..n) (\k. f k %% (g (k + 1) - g k)) =
(if m <= n
 then f (n + 1) %% g (n + 1) -
      f m %% g m -
      msum (m..n) (\k. (f (k + 1) - f k) %% g (k + 1))
 else mat 0))
proof
  let f be num->real;
  let g be num->real^M^N;
  let m be num;
  msum (m..0) (\k. f k %% (g (k + 1) - g k)) =
  (if m <= 0
   then f (0 + 1) %% g (0 + 1) -
        f m %% g m -
        msum (m..0) (\k. (f (k + 1) - f k) %% g (k + 1))
   else mat 0) [base]
  proof
    cases;
    suppose m <= 0 [case_hyp];
      (if m = 0 then f 0 %% (g (0 + 1) - g 0) else mat 0) =
      f (0 + 1) %% g (0 + 1) -
      f m %% g m -
      (if m = 0 then (f (0 + 1) - f 0) %% g (0 + 1) else mat 0) [sufficient]
      proof
        cases;
        suppose m = 0 [case_hyp2];
          f 0 %% (g (0 + 1) - g 0) =
          f (0 + 1) %% g (0 + 1) -
          f m %% g m -
          (if true then (f (0 + 1) - f 0) %% g (0 + 1) else mat 0) [reduced2] by (ASM_SIMP_TAC [ARITH] THEN MATRIX_ARITH_TAC), case_hyp, case_hyp2;
        qed by REWRITE_TAC, case_hyp2, reduced2;
        suppose ~(m = 0) [case_hyp3];
          mat 0 =
          f (0 + 1) %% g (0 + 1) -
          f m %% g m -
          (if false then (f (0 + 1) - f 0) %% g (0 + 1) else mat 0) [reduced3] by (ASM_SIMP_TAC [ARITH] THEN ASM_ARITH_TAC), case_hyp, case_hyp3;
        qed by REWRITE_TAC, case_hyp3, reduced3;
      end;
      msum (m..0) (\k. f k %% (g (k + 1) - g k)) =
      f (0 + 1) %% g (0 + 1) -
      f m %% g m -
      msum (m..0) (\k. (f (k + 1) - f k) %% g (k + 1)) [reduced] by ASM_REWRITE_TAC [MSUM_CLAUSES_NUMSEG], case_hyp, sufficient;
    qed by REWRITE_TAC, case_hyp, reduced;
    suppose ~(m <= 0) [case_hyp4];
    qed by ASM_SIMP_TAC [MSUM_TRIV_NUMSEG; GSYM NOT_LE], case_hyp4;
  end;
  now [step]
    let n be num;
    assume msum (m..n) (\k. f k %% (g (k + 1) - g k)) =
    (if m <= n
     then f (n + 1) %% g (n + 1) -
          f m %% g m -
          msum (m..n) (\k. (f (k + 1) - f k) %% g (k + 1))
     else mat 0) [hyp];
    thus msum (m..SUC n) (\k. f k %% (g (k + 1) - g k)) =
    (if m <= SUC n
     then f (SUC n + 1) %% g (SUC n + 1) -
          f m %% g m -
          msum (m..SUC n) (\k. (f (k + 1) - f k) %% g (k + 1))
     else mat 0)
    proof
      cases;
      suppose m <= SUC n [case_hyp5];
        now [first]
          assume msum (SUC n..n) (\k. f k %% (g (k + 1) - g k)) =
          (if SUC n <= n
           then f (n + 1) %% g (n + 1) -
                f (SUC n) %% g (SUC n) -
                msum (SUC n..n) (\k. (f (k + 1) - f k) %% g (k + 1))
           else mat 0) [hyp2];
          thus (if SUC n <= n
           then f (n + 1) %% g (n + 1) -
                f (SUC n) %% g (SUC n) -
                msum (SUC n..n) (\k. (f (k + 1) - f k) %% g (k + 1))
           else mat 0) +
          f (SUC n) %% (g (SUC n + 1) - g (SUC n)) =
          f (SUC n + 1) %% g (SUC n + 1) -
          f (SUC n) %% g (SUC n) -
          (msum (SUC n..n) (\k. (f (k + 1) - f k) %% g (k + 1)) +
           (f (SUC n + 1) - f (SUC n)) %% g (SUC n + 1))
          proof
            mat 0 + f (SUC n) %% (g (SUC n + 1) - g (SUC n)) =
            f (SUC n + 1) %% g (SUC n + 1) -
            f (SUC n) %% g (SUC n) -
            (mat 0 + (f (SUC n + 1) - f (SUC n)) %% g (SUC n + 1)) [sufficient4] by (ASM_SIMP_TAC [GSYM ADD1; ADD_CLAUSES] THEN MATRIX_ARITH_TAC), hyp2;
          qed by ASM_SIMP_TAC
            [GSYM NOT_LT; MSUM_TRIV_NUMSEG; ARITH_RULE `n < SUC n`], hyp2, sufficient4;
        end;
        now [second]
          assume m <= n [hyp3];
          thus (if m <= n
           then f (n + 1) %% g (n + 1) -
                f m %% g m -
                msum (m..n) (\k. (f (k + 1) - f k) %% g (k + 1))
           else mat 0) +
          f (SUC n) %% (g (SUC n + 1) - g (SUC n)) =
          f (SUC n + 1) %% g (SUC n + 1) -
          f m %% g m -
          (msum (m..n) (\k. (f (k + 1) - f k) %% g (k + 1)) +
           (f (SUC n + 1) - f (SUC n)) %% g (SUC n + 1))
          proof
            f (n + 1) %% g (n + 1) -
            f m %% g m -
            msum (m..n) (\k. (f (k + 1) - f k) %% g (k + 1)) +
            f (SUC n) %% (g (SUC n + 1) - g (SUC n)) =
            f (SUC n + 1) %% g (SUC n + 1) -
            f m %% g m -
            (msum (m..n) (\k. (f (k + 1) - f k) %% g (k + 1)) +
             (f (SUC n + 1) - f (SUC n)) %% g (SUC n + 1)) [sufficient5] by (ASM_SIMP_TAC [GSYM ADD1; ADD_CLAUSES] THEN MATRIX_ARITH_TAC), hyp, hyp3;
          qed by ASM_SIMP_TAC
            [GSYM NOT_LT; MSUM_TRIV_NUMSEG; ARITH_RULE `n < SUC n`], hyp, hyp3, sufficient5;
        end;
        m = SUC n \/ m <= n
        ==> (if m <= n
             then f (n + 1) %% g (n + 1) -
                  f m %% g m -
                  msum (m..n) (\k. (f (k + 1) - f k) %% g (k + 1))
             else mat 0) +
            f (SUC n) %% (g (SUC n + 1) - g (SUC n)) =
            f (SUC n + 1) %% g (SUC n + 1) -
            f m %% g m -
            (msum (m..n) (\k. (f (k + 1) - f k) %% g (k + 1)) +
             (f (SUC n + 1) - f (SUC n)) %% g (SUC n + 1)) [sufficient3] by DISCH_THEN (DISJ_CASES_THEN2 SUBST_ALL_TAC ASSUME_TAC), hyp, first, second;
        (if m <= n
         then f (n + 1) %% g (n + 1) -
              f m %% g m -
              msum (m..n) (\k. (f (k + 1) - f k) %% g (k + 1))
         else mat 0) +
        f (SUC n) %% (g (SUC n + 1) - g (SUC n)) =
        f (SUC n + 1) %% g (SUC n + 1) -
        f m %% g m -
        (msum (m..n) (\k. (f (k + 1) - f k) %% g (k + 1)) +
         (f (SUC n + 1) - f (SUC n)) %% g (SUC n + 1)) [sufficient2] by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [LE])), hyp, case_hyp5, sufficient3;
        msum (m..SUC n) (\k. f k %% (g (k + 1) - g k)) =
        f (SUC n + 1) %% g (SUC n + 1) -
        f m %% g m -
        msum (m..SUC n) (\k. (f (k + 1) - f k) %% g (k + 1)) [reduced4] by ASM_REWRITE_TAC [MSUM_CLAUSES_NUMSEG], hyp, case_hyp5, sufficient2;
      qed by REWRITE_TAC, case_hyp5, reduced4;
      suppose ~(m <= SUC n) [case_hyp6];
      qed by ASM_SIMP_TAC [MSUM_TRIV_NUMSEG; GSYM NOT_LE], case_hyp6;
    end;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let MSUM_PARTIAL_PRE = Miz3_inline.prove
 (`!f g:num->real^M^N m n.
        msum (m..n) (\k. f(k) %% (g(k) - g(k - 1))) =
            if m <= n then f(n + 1) %% g(n) - f(m) %% g(m - 1) -
                           msum (m..n) (\k. (f(k + 1) - f(k)) %% g(k))
            else mat 0`,
  ("@binding:Multivariate/msum.ml:469:4:MSUM_PARTIAL_PRE:0", {miz|!f (g:num->real^M^N) m n. (msum (m..n) (\k. f k %% (g k - g (k - 1))) =
(if m <= n
 then f (n + 1) %% g n -
      f m %% g (m - 1) -
      msum (m..n) (\k. (f (k + 1) - f k) %% g k)
 else mat 0))
proof
  let f be num->real;
  let g be num->real^M^N;
  let m n be num;
  msum (m..n) (\k. f k %% ((\k. g (k - 1)) (k + 1) - (\k. g (k - 1)) k)) =
  (if m <= n
   then f (n + 1) %% (\k. g (k - 1)) (n + 1) -
        f m %% (\k. g (k - 1)) m -
        msum (m..n) (\k. (f (k + 1) - f k) %% (\k. g (k - 1)) (k + 1))
   else mat 0)
  ==> msum (m..n) (\k. f k %% (g k - g (k - 1))) =
      (if m <= n
       then f (n + 1) %% g n -
            f m %% g (m - 1) -
            msum (m..n) (\k. (f (k + 1) - f k) %% g k)
       else mat 0) [sufficient] by REWRITE_TAC [ADD_SUB];
qed by MP_TAC
  (ISPECL
     [`f:num->real`;
     `\k. (g:num->real^M^N)(k - 1)`;
     `m:num`;
     `n:num`] MSUM_PARTIAL_SUC), sufficient;
|miz}));;

let MSUM_COMBINE_L = Miz3_inline.prove
 (`!f m n p.
        0 < n /\ m <= n /\ n <= p + 1
        ==> msum(m..n - 1) f + msum(n..p) f = msum(m..p) f:real^M^N`,
  ("@binding:Multivariate/msum.ml:481:4:MSUM_COMBINE_L:0", {miz|!(f:num->real^M^N) m n p. (0 < n /\ m <= n /\ n <= p + 1
==> msum (m..n - 1) f + msum (n..p) f = msum (m..p) f) by (REWRITE_TAC [CART_EQ_FULL; MSUM_COMPONENT; MATRIX_ADD_COMPONENT] THEN SIMP_TAC [SUM_COMBINE_L]);
|miz}));;

let MSUM_COMBINE_R = Miz3_inline.prove
 (`!f m n p.
        m <= n + 1 /\ n <= p
        ==> msum(m..n) f + msum(n + 1..p) f = msum(m..p) f:real^M^N`,
  ("@binding:Multivariate/msum.ml:488:4:MSUM_COMBINE_R:0", {miz|!(f:num->real^M^N) m n p. (m <= n + 1 /\ n <= p
==> msum (m..n) f + msum (n + 1..p) f = msum (m..p) f) by (REWRITE_TAC [CART_EQ_FULL; MSUM_COMPONENT; MATRIX_ADD_COMPONENT] THEN SIMP_TAC [SUM_COMBINE_R]);
|miz}));;

let MSUM_INJECTION = Miz3_inline.prove
 (`!f:A->real^M^N p:A->A s.
     FINITE s /\
     (!x. x IN s ==> p x IN s) /\
     (!x y. x IN s /\ y IN s /\ p x = p y ==> x = y)
     ==> msum s (f o p) = msum s f`,
  ("@binding:Multivariate/msum.ml:495:4:MSUM_INJECTION:0", {miz|!(f:A->real^M^N) p s. (FINITE s /\
(forall x. x IN s ==> p x IN s) /\
(forall x y. x IN s /\ y IN s /\ p x = p y ==> x = y)
==> msum s (f o p) = msum s f)
proof
  let f be A->real^M^N;
  let p be A->A;
  let s be A->bool;
  (forall f. sum s (f o p) = sum s f) ==> msum s (f o p) = msum s f [sufficient] by (REWRITE_TAC [CART_EQ_FULL; MSUM_COMPONENT; o_DEF] THEN SIMP_TAC []);
qed by DISCH_THEN ((o) MP_TAC (MATCH_MP SUM_INJECTION)), sufficient;
|miz}));;

let MSUM_SWAP = Miz3_inline.prove
 (`!f:A->B->real^M^N s t.
     FINITE s /\ FINITE t
     ==> msum s (\i. msum t (f i)) = msum t (\j. msum s (\i. f i j))`,
   ("@binding:Multivariate/msum.ml:504:4:MSUM_SWAP:0", {miz|!(f:A->B->real^M^N) s t. (FINITE s /\ FINITE t
==> msum s (\i. msum t (f i)) = msum t (\j. msum s (\i. f i j)))
proof
  forall (f :A->B->real^M^N) s t.
      FINITE s /\ FINITE t
      ==> (forall i i'.
               sum s (\x. sum t (\x'. (f :A->B->real^M^N) x x'$i$i')) =
               sum t (\x. sum s (\x'. (f :A->B->real^M^N) x' x$i$i'))) [sufficient]
  proof
    let f be A->B->real^M^N;
    let s be A->bool;
    let t be B->bool;
    assume FINITE s /\ FINITE t [hyp];
    let i i' be num;
  qed by (W ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhs rand) SUM_SWAP)) lhs) snd) THEN ASM_REWRITE_TAC []), hyp;
qed by REWRITE_TAC [CART_EQ_FULL; MSUM_COMPONENT], sufficient;
|miz}));;

let MSUM_SWAP_NUMSEG = Miz3_inline.prove
  (`!a b c d f.
         msum (a..b) (\i. msum (c..d) (f i)) =
         msum (c..d) (\j. msum (a..b) (\i. f i j)):real^M^N`,
  ("@binding:Multivariate/msum.ml:512:4:MSUM_SWAP_NUMSEG:0", {miz|!a b c d (f:num->num->real^M^N). (msum (a..b) (\i. msum (c..d) (f i)) =
msum (c..d) (\j. msum (a..b) (\i. f i j)))
proof
  let a b c d be num;
  let f be num->num->real^M^N;
  FINITE (a..b) /\ FINITE (c..d) [sufficient] by REWRITE_TAC [FINITE_NUMSEG];
qed by MATCH_MP_TAC MSUM_SWAP, sufficient;
|miz}));;

let MSUM_ADD_GEN = Miz3_inline.prove
 (`!f g:A->real^M^N s.
       FINITE {x | x IN s /\ ~(f x = mat 0)} /\
       FINITE {x | x IN s /\ ~(g x = mat 0)}
       ==> msum s (\x. f x + g x) = msum s f + msum s g`,
  ("@binding:Multivariate/msum.ml:518:4:MSUM_ADD_GEN:0", {miz|!(f:A->real^M^N) g s. (FINITE {x | x IN s /\ ~(f x = mat 0)} /\
FINITE {x | x IN s /\ ~(g x = mat 0)}
==> msum s (\x. f x + g x) = msum s f + msum s g)
proof
  let f g be A->real^M^N;
  let s be A->bool;
  assume FINITE {x | x IN s /\ ~(f x = mat 0)} /\
  FINITE {x | x IN s /\ ~(g x = mat 0)} [hyp];
  forall i i'.
      sum s (\x. f x$i$i' + g x$i$i') =
      sum s (\x. f x$i$i') + sum s (\x. g x$i$i') [sufficient]
  proof
    let i i' be num;
    (FINITE {x | x IN s /\ ~(f x = mat 0)}
     ==> FINITE {x | x IN s /\ ~(f x$i$i' = &0)}) /\
    (FINITE {x | x IN s /\ ~(g x = mat 0)}
     ==> FINITE {x | x IN s /\ ~(g x$i$i' = &0)}) [sufficient4]
    proof
      thus FINITE {x | x IN s /\ ~(f x = mat 0)}
      ==> FINITE {x | x IN s /\ ~(f x$i$i' = &0)}
      proof
        forall x. x IN s /\ ~(f x$i$i' = &0) ==> x IN s /\ ~(f x = mat 0) [sufficient10]
        proof
          let x be A;
          now [first2]
            assume ~(x IN s) [hyp4];
            thus ~(x IN s) \/ f x$i$i' = &0 by ASM_REWRITE_TAC [MAT_0_COMPONENT], hyp4;
          end;
          now [second2]
            assume f x = mat 0 [hyp5];
            thus ~(x IN s) \/ f x$i$i' = &0 by ASM_REWRITE_TAC [MAT_0_COMPONENT], hyp5;
          end;
          ~(x IN s) \/ f x = mat 0 ==> ~(x IN s) \/ f x$i$i' = &0 [sufficient12] by STRIP_TAC, first2, second2;
          ~(x IN s /\ ~(f x = mat 0)) ==> ~(x IN s /\ ~(f x$i$i' = &0)) [sufficient11] by REWRITE_TAC [DE_MORGAN_THM], sufficient12;
        qed by ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM], sufficient11;
        {x | x IN s /\ ~(f x$i$i' = &0)} SUBSET {x | x IN s /\ ~(f x = mat 0)} [sufficient9] by REWRITE_TAC [SUBSET; IN_ELIM_THM], sufficient10;
      qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] FINITE_SUBSET), sufficient9;
      thus FINITE {x | x IN s /\ ~(g x = mat 0)}
      ==> FINITE {x | x IN s /\ ~(g x$i$i' = &0)}
      proof
        forall x. x IN s /\ ~(g x$i$i' = &0) ==> x IN s /\ ~(g x = mat 0) [sufficient6]
        proof
          let x be A;
          now [first]
            assume ~(x IN s) [hyp2];
            thus ~(x IN s) \/ g x$i$i' = &0 by ASM_REWRITE_TAC [MAT_0_COMPONENT], hyp2;
          end;
          now [second]
            assume g x = mat 0 [hyp3];
            thus ~(x IN s) \/ g x$i$i' = &0 by ASM_REWRITE_TAC [MAT_0_COMPONENT], hyp3;
          end;
          ~(x IN s) \/ g x = mat 0 ==> ~(x IN s) \/ g x$i$i' = &0 [sufficient8] by STRIP_TAC, first, second;
          ~(x IN s /\ ~(g x = mat 0)) ==> ~(x IN s /\ ~(g x$i$i' = &0)) [sufficient7] by REWRITE_TAC [DE_MORGAN_THM], sufficient8;
        qed by ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM], sufficient7;
        {x | x IN s /\ ~(g x$i$i' = &0)} SUBSET {x | x IN s /\ ~(g x = mat 0)} [sufficient5] by REWRITE_TAC [SUBSET; IN_ELIM_THM], sufficient6;
      qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] FINITE_SUBSET), sufficient5;
    end;
    FINITE {x | x IN s /\ ~(f x = mat 0)} /\
    FINITE {x | x IN s /\ ~(g x = mat 0)}
    ==> FINITE {x | x IN s /\ ~(f x$i$i' = &0)} /\
        FINITE {x | x IN s /\ ~(g x$i$i' = &0)} [sufficient3] by MATCH_MP_TAC MONO_AND, sufficient4;
    FINITE {x | x IN s /\ ~(f x$i$i' = &0)} /\
    FINITE {x | x IN s /\ ~(g x$i$i' = &0)} [sufficient2] by MATCH_MP_TAC, sufficient3, hyp;
  qed by MATCH_MP_TAC SUM_ADD_GEN, sufficient2;
qed by REWRITE_TAC [CART_EQ_FULL; MSUM_COMPONENT; MATRIX_ADD_COMPONENT], sufficient;
|miz}));;

let MSUM_CASES_1 = Miz3_inline.prove
 (`!s a:A. FINITE s /\ a IN s
           ==> msum s (\x. if x = a then y else f(x)) =
               msum s f + (y - f a):real^M^N`,
  ("@binding:Multivariate/msum.ml:533:4:MSUM_CASES_1:0", {miz|parameter y be real^M^N;
parameter f be A->real^M^N;
forall s a.
    FINITE s /\ a IN s
    ==> msum s (\x. if x = a then y else f x) = msum s f + y - f a
proof
  let s be A->bool;
  let a be A;
  assume FINITE s /\ a IN s [hyp];
  msum {a} (\x. y) + msum s f - f a = msum s f + y - f a [sufficient3] by (REWRITE_TAC [MSUM_SING] THEN MATRIX_ARITH_TAC), hyp;
  msum {x | x IN s /\ x = a} (\x. y) + msum s f - f a =
  msum s f + y - f a [sufficient2] by ASM_SIMP_TAC
    [SET_RULE `a:A IN s ==> {x | x IN s /\ x = a} = {a}`], hyp, sufficient3;
  msum {x | x IN s /\ x = a} (\x. y) + msum {x | x IN s /\ ~(x = a)} f =
  msum s f + y - f a [sufficient] by ASM_SIMP_TAC [GSYM DELETE; MSUM_DELETE], hyp, sufficient2;
qed by ASM_SIMP_TAC [MSUM_CASES], hyp, sufficient;
|miz}));;

let MSUM_SING_NUMSEG = Miz3_inline.prove
 (`msum(n..n) f = f n:real^M^N`,
  ("@binding:Multivariate/msum.ml:542:4:MSUM_SING_NUMSEG:0", {miz|parameter f be num->real^M^N;
parameter n be num;
msum (n..n) f = f n by REWRITE_TAC [NUMSEG_SING; MSUM_SING];
|miz}));;

let MSUM_1 = Miz3_inline.prove
 (`msum(1..1) f = f(1):real^M^N`,
  ("@binding:Multivariate/msum.ml:546:4:MSUM_1:0", {miz|parameter f be num->real^M^N;
msum (1..1) f = f 1 by REWRITE_TAC [MSUM_SING_NUMSEG];
|miz}));;

let MSUM_2 = Miz3_inline.prove
 (`!t. msum(1..2) t = t(1) + t(2):real^M^N`,
  ("@binding:Multivariate/msum.ml:550:4:MSUM_2:0", {miz|!(t:num->real^M^N). (msum (1..2) t = t 1 + t 2) by (REWRITE_TAC [num_CONV `2`; MSUM_CLAUSES_NUMSEG] THEN REWRITE_TAC [MSUM_SING_NUMSEG; ARITH; REAL_ADD_ASSOC]);
|miz}));;

let MSUM_3 = Miz3_inline.prove
 (`!t. msum(1..3) t = t(1) + t(2) + t(3):real^M^N`,
  ("@binding:Multivariate/msum.ml:555:4:MSUM_3:0", {miz|!(t:num->real^M^N). (msum (1..3) t = t 1 + t 2 + t 3)
proof
  forall (t :num->real^M^N).
      (if 1 <= SUC (SUC 1)
       then (if 1 <= SUC 1
             then msum (1..1) (t :num->real^M^N) +
                  (t :num->real^M^N) (SUC 1)
             else msum (1..1) (t :num->real^M^N)) +
            (t :num->real^M^N) (SUC (SUC 1))
       else if 1 <= SUC 1
            then msum (1..1) (t :num->real^M^N) +
                 (t :num->real^M^N) (SUC 1)
            else msum (1..1) (t :num->real^M^N)) =
      (t :num->real^M^N) 1 +
      (t :num->real^M^N) (SUC 1) +
      (t :num->real^M^N) (SUC (SUC 1)) [sufficient] by REWRITE_TAC [MSUM_SING_NUMSEG; ARITH; MATRIX_ADD_ASSOC];
qed by REWRITE_TAC
  [num_CONV `3`; num_CONV `2`; MSUM_CLAUSES_NUMSEG], sufficient;
|miz}));;

let MSUM_4 = Miz3_inline.prove
 (`!t. msum(1..4) t = t(1) + t(2) + t(3) + t(4):real^M^N`,
  ("@binding:Multivariate/msum.ml:560:4:MSUM_4:0", {miz|!(t:num->real^M^N). (msum (1..4) t = t 1 + t 2 + t 3 + t 4)
proof
  forall (t :num->real^M^N).
      (if 1 <= SUC (SUC (SUC 1))
       then (if 1 <= SUC (SUC 1)
             then (if 1 <= SUC 1
                   then msum (1..1) (t :num->real^M^N) +
                        (t :num->real^M^N) (SUC 1)
                   else msum (1..1) (t :num->real^M^N)) +
                  (t :num->real^M^N) (SUC (SUC 1))
             else if 1 <= SUC 1
                  then msum (1..1) (t :num->real^M^N) +
                       (t :num->real^M^N) (SUC 1)
                  else msum (1..1) (t :num->real^M^N)) +
            (t :num->real^M^N) (SUC (SUC (SUC 1)))
       else if 1 <= SUC (SUC 1)
            then (if 1 <= SUC 1
                  then msum (1..1) (t :num->real^M^N) +
                       (t :num->real^M^N) (SUC 1)
                  else msum (1..1) (t :num->real^M^N)) +
                 (t :num->real^M^N) (SUC (SUC 1))
            else if 1 <= SUC 1
                 then msum (1..1) (t :num->real^M^N) +
                      (t :num->real^M^N) (SUC 1)
                 else msum (1..1) (t :num->real^M^N)) =
      (t :num->real^M^N) 1 +
      (t :num->real^M^N) (SUC 1) +
      (t :num->real^M^N) (SUC (SUC 1)) +
      (t :num->real^M^N) (SUC (SUC (SUC 1))) [sufficient] by REWRITE_TAC [MSUM_SING_NUMSEG; ARITH; MATRIX_ADD_ASSOC];
qed by SIMP_TAC
  [num_CONV `4`;
  num_CONV `3`;
  num_CONV `2`;
  MSUM_CLAUSES_NUMSEG], sufficient;
|miz}));;

let MSUM_PAIR = Miz3_inline.prove
 (`!f:num->real^M^N m n.
        msum(2*m..2*n+1) f = msum(m..n) (\i. f(2*i) + f(2*i+1))`,
  ("@binding:Multivariate/msum.ml:565:4:MSUM_PAIR:0", {miz|!(f:num->real^M^N) m n. (msum (2 * m..2 * n + 1) f = msum (m..n) (\i. f (2 * i) + f (2 * i + 1))) by REWRITE_TAC [CART_EQ_FULL; MSUM_COMPONENT; MATRIX_ADD_COMPONENT; SUM_PAIR];
|miz}));;

let MSUM_PAIR_0 = Miz3_inline.prove
 (`!f:num->real^M^N n. msum(0..2*n+1) f = msum(0..n) (\i. f(2*i) + f(2*i+1))`,
  ("@binding:Multivariate/msum.ml:570:4:MSUM_PAIR_0:0", {miz|!(f:num->real^M^N) n. (msum (0..2 * n + 1) f = msum (0..n) (\i. f (2 * i) + f (2 * i + 1)))
proof
  let f be num->real^M^N;
  let n be num;
qed by (MP_TAC
  (ISPECL [`f:num->real^M^N`; `0`; `n:num`]
     MSUM_PAIR) THEN ASM_REWRITE_TAC [ARITH]);
|miz}));;

let MSUM_REFLECT = Miz3_inline.prove
 (`!x m n. msum(m..n) x =
           if n < m then mat 0 else msum(0..n-m) (\i. x(n - i)):real^M^N`,
  ("@binding:Multivariate/msum.ml:576:4:MSUM_REFLECT:0", {miz|!(x:num->real^M^N) m n. (msum (m..n) x =
(if n < m then mat 0 else msum (0..n - m) (\i. x (n - i))))
proof
  let x be num->real^M^N;
  let m n be num;
  iterate (+) (m..n) x =
  (if n < m then mat 0 else iterate (+) (0..n - m) (\i. x (n - i))) [sufficient] by (GEN_REWRITE_TAC LAND_CONV [MATCH_MP ITERATE_REFLECT MONOIDAL_MATRIX_ADD] THEN REWRITE_TAC [NEUTRAL_MATRIX_ADD]);
qed by SIMP_TAC [MSUM; FINITE_NUMSEG], sufficient;
|miz}));;

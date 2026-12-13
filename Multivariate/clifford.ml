(* ========================================================================= *)
(* Geometric algebra.                                                        *)
(*                                                                           *)
(*              (c) Copyright, John Harrison 1998-2008                       *)
(* ========================================================================= *)

needs "Multivariate/vectors.ml";;
needs "Library/binary.ml";;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Some basic lemmas, mostly set theory.                                     *)
(* ------------------------------------------------------------------------- *)

let CARD_UNION_LEMMA = Miz3_inline.prove
 (`FINITE s /\ FINITE t /\ FINITE u /\ FINITE v /\
   s INTER t = {} /\ u INTER v = {} /\ s UNION t = u UNION v
   ==> CARD(s) + CARD(t) = CARD(u) + CARD(v)`,
  ("@binding:Multivariate/clifford.ml:16:4:CARD_UNION_LEMMA:0", {miz|parameter s t u v be ?284787->bool;
FINITE s /\
FINITE t /\
FINITE u /\
FINITE v /\
s INTER t = {} /\
u INTER v = {} /\
s UNION t = u UNION v
==> CARD s + CARD t = CARD u + CARD v by MESON_TAC [CARD_UNION];
|miz}));;

let CARD_DIFF_INTER = Miz3_inline.prove
 (`!s t. FINITE s ==> CARD s = CARD(s DIFF t) + CARD(s INTER t)`,
  ("@binding:Multivariate/clifford.ml:22:4:CARD_DIFF_INTER:0", {miz|!(s:?284838->bool) t. (FINITE s ==> CARD s = CARD (s DIFF t) + CARD (s INTER t))
proof
  let s t be ?284838->bool;
  assume FINITE s [hyp];
  FINITE s /\
  (s DIFF t) INTER s INTER t = {} /\
  s DIFF t UNION s INTER t = s [sufficient2] by (ASM_REWRITE_TAC [] THEN SET_TAC []), hyp;
  CARD (s DIFF t) + CARD (s INTER t) = CARD s [sufficient] by MATCH_MP_TAC CARD_UNION_EQ, sufficient2;
qed by CONV_TAC SYM_CONV, hyp, sufficient;
|miz}));;

let CARD_ADD_SYMDIFF_INTER = Miz3_inline.prove
 (`!s t:A->bool.
        FINITE s /\ FINITE t
        ==> CARD s + CARD t =
            CARD((s DIFF t) UNION (t DIFF s)) + 2 * CARD(s INTER t)`,
  ("@binding:Multivariate/clifford.ml:27:4:CARD_ADD_SYMDIFF_INTER:0", {miz|!(s:A->bool) t. (FINITE s /\ FINITE t
==> CARD s + CARD t =
    CARD (s DIFF t UNION t DIFF s) + 2 * CARD (s INTER t))
proof
  let s t be A->bool;
  assume FINITE s /\ FINITE t [hyp];
  FINITE s [part] by MESON_TAC, hyp;
  FINITE t [part2] by MESON_TAC, hyp;
  FINITE (s DIFF t) /\
  FINITE (t DIFF s) /\
  (s DIFF t) INTER (t DIFF s) = {} [sufficient5] by (ASM_SIMP_TAC [FINITE_DIFF] THEN SET_TAC []), part, part2;
  CARD (s DIFF t UNION t DIFF s) = CARD (s DIFF t) + CARD (t DIFF s) [sufficient4] by MATCH_MP_TAC CARD_UNION, sufficient5;
  (CARD (s DIFF t) + CARD (s INTER t)) +
  CARD (t DIFF s) +
  CARD (s INTER t) =
  CARD (s DIFF t UNION t DIFF s) + 2 * CARD (s INTER t) [sufficient3] by MATCH_MP_TAC
    (ARITH_RULE `c = a + b ==> (a + x) + (b + x) = c + 2 * x`), sufficient4;
  (CARD (s DIFF t) + CARD (s INTER t)) +
  CARD (t DIFF s) +
  CARD (t INTER s) =
  CARD (s DIFF t UNION t DIFF s) + 2 * CARD (s INTER t) [sufficient2] by REWRITE_TAC [INTER_ACI], sufficient3;
  (CARD (s DIFF t) + CARD (s INTER t)) + CARD t =
  CARD (s DIFF t UNION t DIFF s) + 2 * CARD (s INTER t) [sufficient] by SUBST1_TAC
    (SPEC `s:A->bool`
       (MATCH_MP CARD_DIFF_INTER (ASSUME `FINITE(t:A->bool)`))), part, part2, sufficient2;
qed by SUBST1_TAC
  (SPEC `t:A->bool`
     (MATCH_MP CARD_DIFF_INTER (ASSUME `FINITE(s:A->bool)`))), part, part2, sufficient;
|miz}));;

let SYMDIFF_PARITY_LEMMA = Miz3_inline.prove
 (`!s t u. FINITE s /\ FINITE t /\ (s DIFF t) UNION (t DIFF s) = u
           ==> EVEN(CARD u) = (EVEN(CARD s) <=> EVEN(CARD t))`,
  ("@binding:Multivariate/clifford.ml:41:4:SYMDIFF_PARITY_LEMMA:0", {miz|!(s:?285023->bool) t u. (FINITE s /\ FINITE t /\ s DIFF t UNION t DIFF s = u
==> (EVEN (CARD u) <=> EVEN (CARD s) <=> EVEN (CARD t)))
proof
  forall (s :?285023->bool) t u.
      FINITE (s :?285023->bool) /\
      FINITE t /\
      (s :?285023->bool) DIFF t UNION t DIFF (s :?285023->bool) = u
      ==> (EVEN (CARD u) <=> EVEN (CARD (s :?285023->bool) + CARD t)) [sufficient] by (SIMP_TAC [CARD_ADD_SYMDIFF_INTER] THEN REWRITE_TAC [EVEN_ADD; EVEN_MULT; ARITH]);
qed by ONCE_REWRITE_TAC [GSYM EVEN_ADD], sufficient;
|miz}));;

let FINITE_CART_SUBSET_LEMMA = Miz3_inline.prove
 (`!P m n. FINITE {i,j | i IN 1..m /\ j IN 1..n /\ P i j}`,
  ("@binding:Multivariate/clifford.ml:48:4:FINITE_CART_SUBSET_LEMMA:0", {miz|forall P m n. FINITE {i,j | i IN 1..m /\ j IN 1..n /\ P i j}
proof
  let P be num->num->bool;
  let m n be num;
  exists t. FINITE t /\ {i,j | i IN 1..m /\ j IN 1..n /\ P i j} SUBSET t [sufficient]
  proof
    take {i,j | i IN 1..m /\ j IN 1..n};
  qed by SIMP_TAC [SUBSET; FINITE_PRODUCT; FINITE_NUMSEG; FORALL_PAIR_THM; IN_ELIM_PAIR_THM];
qed by MATCH_MP_TAC FINITE_SUBSET, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Index type for "multivectors" (k-vectors for all k <= N).                 *)
(* ------------------------------------------------------------------------- *)

let multivector_tybij_th = Miz3_inline.prove
 (`?s. s SUBSET (1..dimindex(:N))`,
  ("@binding:Multivariate/clifford.ml:59:4:multivector_tybij_th:0", {miz|exists s. s SUBSET 1..dimindex (:N) by MESON_TAC [EMPTY_SUBSET];
|miz}));;

let multivector_tybij =
  new_type_definition "multivector" ("mk_multivector","dest_multivector")
    multivector_tybij_th;;

let MULTIVECTOR_IMAGE = Miz3_inline.prove
 (`(:(N)multivector) = IMAGE mk_multivector {s | s SUBSET 1..dimindex(:N)}`,
  ("@binding:Multivariate/clifford.ml:67:4:MULTIVECTOR_IMAGE:0", {miz|(:(N)multivector) =
IMAGE mk_multivector {s | s SUBSET 1..dimindex (:N)} by (REWRITE_TAC [EXTENSION; IN_UNIV; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC [multivector_tybij]);
|miz}));;

let HAS_SIZE_MULTIVECTOR = Miz3_inline.prove
 (`(:(N)multivector) HAS_SIZE (2 EXP dimindex(:N))`,
  ("@binding:Multivariate/clifford.ml:72:4:HAS_SIZE_MULTIVECTOR:0", {miz|(:(N)multivector) HAS_SIZE 2 EXP dimindex (:N)
proof
  (forall x y.
       x IN {s | s SUBSET 1..dimindex (:N)} /\
       y IN {s | s SUBSET 1..dimindex (:N)} /\
       (mk_multivector :(num->bool)->(N)multivector) x =
       (mk_multivector :(num->bool)->(N)multivector) y
       ==> x = y) /\
  {s | s SUBSET 1..dimindex (:N)} HAS_SIZE 2 EXP dimindex (:N) [sufficient2] by (SIMP_TAC [HAS_SIZE_POWERSET; HAS_SIZE_NUMSEG_1; IN_ELIM_THM] THEN MESON_TAC [multivector_tybij]);
  (IMAGE :((num->bool)->(N)multivector)->((num->bool)->bool)->(N)multivector->bool)
  mk_multivector
  {s | s SUBSET 1..dimindex (:N)} HAS_SIZE
  2 EXP dimindex (:N) [sufficient] by MATCH_MP_TAC HAS_SIZE_IMAGE_INJ, sufficient2;
qed by REWRITE_TAC [MULTIVECTOR_IMAGE], sufficient;
|miz}));;

let FINITE_MULTIVECTOR = Miz3_inline.prove
 (`FINITE(:(N)multivector)`,
  ("@binding:Multivariate/clifford.ml:78:4:FINITE_MULTIVECTOR:0", {miz|FINITE (:(N)multivector) by MESON_TAC [HAS_SIZE; HAS_SIZE_MULTIVECTOR];
|miz}));;

let DIMINDEX_MULTIVECTOR = Miz3_inline.prove
 (`dimindex(:(N)multivector) = 2 EXP dimindex(:N)`,
  ("@binding:Multivariate/clifford.ml:82:4:DIMINDEX_MULTIVECTOR:0", {miz|dimindex (:(N)multivector) = 2 EXP dimindex (:N) by MESON_TAC [DIMINDEX_UNIQUE; HAS_SIZE_MULTIVECTOR];
|miz}));;

let DEST_MK_MULTIVECTOR = Miz3_inline.prove
 (`!s. s SUBSET 1..dimindex(:N)
         ==> dest_multivector(mk_multivector s :(N)multivector) = s`,
  ("@binding:Multivariate/clifford.ml:86:4:DEST_MK_MULTIVECTOR:0", {miz|!s. (s SUBSET 1..dimindex (:N)
==> (dest_multivector :(N)multivector->num->bool) (mk_multivector s) =
    s)
proof
  let s be num->bool;
  assume s SUBSET 1..dimindex (:N) [hyp];
qed by (GEN_REWRITE_TAC I [GSYM multivector_tybij] THEN ASM_REWRITE_TAC []), hyp;
|miz}));;

let FORALL_MULTIVECTOR = Miz3_inline.prove
 (`(!s. s SUBSET 1..dimindex(:N) ==> P(mk_multivector s)) <=>
   (!m:(N)multivector. P m)`,
  ("@binding:Multivariate/clifford.ml:92:4:FORALL_MULTIVECTOR:0", {miz|parameter P be (N)multivector->bool;
(forall s. s SUBSET 1..dimindex (:N) ==> P (mk_multivector s)) <=>
(forall m. P m)
proof
  (forall s. s SUBSET 1..dimindex (:N) ==> P (mk_multivector s))
  ==> (forall m. P m) [forward]
  proof
    assume forall s. s SUBSET 1..dimindex (:N) ==> P (mk_multivector s) [hyp];
    let m be (N)multivector;
    (m IN (:(N)multivector) <=>
     m IN IMAGE mk_multivector {s | s SUBSET 1..dimindex (:N)})
    ==> P m [sufficient] by (REWRITE_TAC [IN_UNIV; IN_IMAGE; EXISTS_PAIR_THM; IN_ELIM_THM] THEN ASM_MESON_TAC []), hyp;
  qed by MP_TAC
    (ISPEC `m:(N)multivector`
       (REWRITE_RULE [EXTENSION] MULTIVECTOR_IMAGE)), hyp, sufficient;
  (forall m. P m)
  ==> (forall s. s SUBSET 1..dimindex (:N) ==> P (mk_multivector s)) [backward] by SIMP_TAC [];
qed by EQ_TAC, forward, backward;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The bijections we use for indexing.                                       *)
(*                                                                           *)
(* Note that we need a *single* bijection over the entire space that also    *)
(* works for the various subsets. Hence the tedious explicit construction.   *)
(* ------------------------------------------------------------------------- *)

let setcode = new_definition
 `setcode s = 1 + binarysum (IMAGE PRE s)`;;

let codeset = new_definition
 `codeset n = IMAGE SUC (bitset(n - 1))`;;

let CODESET_SETCODE_BIJECTIONS = Miz3_inline.prove
 (`(!i. i IN 1..(2 EXP n)
        ==> codeset i SUBSET 1..n /\ setcode(codeset i) = i) /\
   (!s. s SUBSET (1..n)
        ==> (setcode s) IN 1..(2 EXP n) /\ codeset(setcode s) = s)`,
  ("@binding:Multivariate/clifford.ml:114:4:CODESET_SETCODE_BIJECTIONS:0", {miz|parameter n be num;
(!(i:num).
     (i:num) IN 1..2 EXP (n:num)
     ==> (codeset:num->num->bool) (i:num) SUBSET 1..(n:num) /\
         (setcode:(num->bool)->num) ((codeset:num->num->bool) (i:num)) =
         (i:num)) /\
(!(s:num->bool).
     (s:num->bool) SUBSET 1..(n:num)
     ==> (setcode:(num->bool)->num) (s:num->bool) IN 1..2 EXP (n:num) /\
         (codeset:num->num->bool)
         ((setcode:(num->bool)->num) (s:num->bool)) =
         (s:num->bool)) [1]
proof
  !(i:num).
      (i:num) IN 1..2 EXP (n:num)
      ==> (IMAGE:(num->num)->(num->bool)->num->bool) (SUC:num->num)
          ((bitset:num->num->bool) ((i:num) - 1)) SUBSET
          1..(n:num) /\
          1 +
          (binarysum:(num->bool)->num)
          ((bitset:num->num->bool) ((i:num) - 1)) =
          (i:num) [2]
  proof
    let i be num;
    (i:num) - 1 < 2 EXP (n:num)
    ==> (!(x:num).
    (x:num) IN (bitset:num->num->bool) ((i:num) - 1)
    ==> (x:num) < (n:num)) /\
    (binarysum:(num->bool)->num) ((bitset:num->num->bool) ((i:num) - 1)) =
    (i:num) - 1 [3] by MESON_TAC [BITSET_BOUND; BINARYSUM_BITSET];
    1 <= (i:num) /\ (i:num) <= 2 EXP (n:num)
    ==> (!(x:num).
    (x:num) IN (bitset:num->num->bool) ((i:num) - 1)
    ==> (x:num) < (n:num)) /\
    (binarysum:(num->bool)->num) ((bitset:num->num->bool) ((i:num) - 1)) =
    (i:num) - 1 [4]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP (ARITH_RULE (parse_term "1 <= i /\\ i <= t ==> i - 1 < t"))))),3;
    1 <= (i:num) /\ (i:num) <= 2 EXP (n:num)
    ==> (!(x:num).
    (x:num) IN (bitset:num->num->bool) ((i:num) - 1)
    ==> 1 <= (SUC:num->num) (x:num) /\ (SUC:num->num) (x:num) <= (n:num)) /\
    (binarysum:(num->bool)->num) ((bitset:num->num->bool) ((i:num) - 1)) =
    (i:num) - 1 [5]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ARITH_RULE (parse_term "1 <= SUC n /\\ SUC n <= k <=> n < k")]),4;
    1 <= (i:num) /\ (i:num) <= 2 EXP (n:num)
    ==> (!(x:num).
    (x:num) IN (bitset:num->num->bool) ((i:num) - 1)
    ==> 1 <= (SUC:num->num) (x:num) /\ (SUC:num->num) (x:num) <= (n:num)) /\
    1 + (binarysum:(num->bool)->num) ((bitset:num->num->bool) ((i:num) - 1)) =
    (i:num) [6]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [ARITH_RULE (parse_term "1 <= i ==> (1 + b = i <=> b = i - 1)")]),5;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUBSET; FORALL_IN_IMAGE; IN_NUMSEG]),6;
  !(s:num->bool).
      (s:num->bool) SUBSET 1..(n:num)
      ==> 1 +
          (binarysum:(num->bool)->num)
          ((IMAGE:(num->num)->(num->bool)->num->bool) (PRE:num->num)
          (s:num->bool)) IN
          1..2 EXP (n:num) /\
          (IMAGE:(num->num)->(num->bool)->num->bool) (SUC:num->num)
          ((bitset:num->num->bool)
          ((binarysum:(num->bool)->num)
          ((IMAGE:(num->num)->(num->bool)->num->bool) (PRE:num->num)
          (s:num->bool)))) =
          (s:num->bool) [7]
  proof
    let s be num->bool;
    (s:num->bool) SUBSET 1..(n:num)
    ==> 1 +
    (binarysum:(num->bool)->num)
    ((IMAGE:(num->num)->(num->bool)->num->bool) (PRE:num->num) (s:num->bool)) IN
    1..2 EXP (n:num) /\
    (IMAGE:(num->num)->(num->bool)->num->bool) (SUC:num->num)
    ((bitset:num->num->bool)
    ((binarysum:(num->bool)->num)
    ((IMAGE:(num->num)->(num->bool)->num->bool) (PRE:num->num) (s:num->bool)))) =
    (s:num->bool) [8]
    proof
      assume (s:num->bool) SUBSET 1..(n:num) [9];
      (!(x:num).
           (x:num) IN
           (IMAGE:(num->num)->(num->bool)->num->bool) (PRE:num->num)
           (s:num->bool)
           ==> (x:num) IN
               (IMAGE:(num->num)->(num->bool)->num->bool)
               (PRE:num->num)
               (1..(n:num)))
      ==> (1 <=
           1 +
           (binarysum:(num->bool)->num)
           ((IMAGE:(num->num)->(num->bool)->num->bool) (PRE:num->num)
           (s:num->bool)) /\
           1 +
           (binarysum:(num->bool)->num)
           ((IMAGE:(num->num)->(num->bool)->num->bool) (PRE:num->num)
           (s:num->bool)) <=
           2 EXP (n:num)) /\
          (IMAGE:(num->num)->(num->bool)->num->bool) (SUC:num->num)
          ((bitset:num->num->bool)
          ((binarysum:(num->bool)->num)
          ((IMAGE:(num->num)->(num->bool)->num->bool) (PRE:num->num)
          (s:num->bool)))) =
          (s:num->bool) [10]
      proof
        assume !(x:num).
                   (x:num) IN
                   (IMAGE:(num->num)->(num->bool)->num->bool)
                   (PRE:num->num)
                   (s:num->bool)
                   ==> (x:num) IN
                       (IMAGE:(num->num)->(num->bool)->num->bool)
                       (PRE:num->num)
                       (1..(n:num)) [11];
        !(i:num).
            (i:num) IN
            (IMAGE:(num->num)->(num->bool)->num->bool) (PRE:num->num)
            (s:num->bool)
            ==> (i:num) < (n:num) [12]
        proof
          let i be num;
          (i:num) IN
          (IMAGE:(num->num)->(num->bool)->num->bool) (PRE:num->num)
          (s:num->bool)
          ==> (i:num) < (n:num) [13]
          proof
            assume (i:num) IN
                   (IMAGE:(num->num)->(num->bool)->num->bool)
                   (PRE:num->num)
                   (s:num->bool) [14];
            (?(x:num).
                 (i:num) = (PRE:num->num) (x:num) /\
                 1 <= (x:num) /\
                 (x:num) <= (n:num))
            ==> (i:num) < (n:num) [15]
              by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),9,14;
            ((i:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool) (PRE:num->num)
             (s:num->bool)
             ==> (i:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (PRE:num->num)
                 (1..(n:num)))
            ==> (i:num) < (n:num) [16]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [IN_IMAGE; IN_NUMSEG]),9,14,15;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "i:num")))),9,11,14,16;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),9,11,13;
        (binarysum:(num->bool)->num)
        ((IMAGE:(num->num)->(num->bool)->num->bool) (PRE:num->num)
        (s:num->bool)) <
        2 EXP (n:num) [17]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC BINARYSUM_BOUND),9,11,12;
        1 <=
        1 +
        (binarysum:(num->bool)->num)
        ((IMAGE:(num->num)->(num->bool)->num->bool) (PRE:num->num)
        (s:num->bool)) /\
        1 +
        (binarysum:(num->bool)->num)
        ((IMAGE:(num->num)->(num->bool)->num->bool) (PRE:num->num)
        (s:num->bool)) <=
        2 EXP (n:num) [18]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "x < n ==> 1 <= 1 + x /\\ 1 + x <= n"))),9,11,17;
        (IMAGE:(num->num)->(num->bool)->num->bool) (SUC:num->num)
        ((bitset:num->num->bool)
        ((binarysum:(num->bool)->num)
        ((IMAGE:(num->num)->(num->bool)->num->bool) (PRE:num->num)
        (s:num->bool)))) =
        (IMAGE:(num->num)->(num->bool)->num->bool) (SUC:num->num)
        ((IMAGE:(num->num)->(num->bool)->num->bool) (PRE:num->num)
        (s:num->bool)) [19]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [FINITE_IMAGE; FINITE_SUBSET; FINITE_NUMSEG; BITSET_BINARYSUM]),9,11;
        (!(x:num).
             (x:num) IN (s:num->bool)
             ==> 1 <= (x:num) /\ (x:num) <= (n:num))
        ==> (!(x:num).
                 (?(x':num).
                      (x:num) = (SUC:num->num) (x':num) /\
                      (?(x:num).
                           (x':num) = (PRE:num->num) (x:num) /\
                           (x:num) IN (s:num->bool))) =
                 ((x:num) IN (s:num->bool))) [20]
          by MIZ3_HOL_CONTEXT [""] (MESON_TAC [ARITH_RULE (parse_term "1 <= n ==> SUC(PRE n) = n")]),11;
        (s:num->bool) SUBSET 1..(n:num)
        ==> (IMAGE:(num->num)->(num->bool)->num->bool) (SUC:num->num)
            ((IMAGE:(num->num)->(num->bool)->num->bool) (PRE:num->num)
            (s:num->bool)) =
            (s:num->bool) [21]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [SUBSET; EXTENSION; IN_IMAGE; IN_NUMSEG]),11,20;
        (IMAGE:(num->num)->(num->bool)->num->bool) (SUC:num->num)
        ((IMAGE:(num->num)->(num->bool)->num->bool) (PRE:num->num)
        (s:num->bool)) =
        (s:num->bool) [22]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "s SUBSET 1..n")),9,11,21;
        (IMAGE:(num->num)->(num->bool)->num->bool) (SUC:num->num)
        ((bitset:num->num->bool)
        ((binarysum:(num->bool)->num)
        ((IMAGE:(num->num)->(num->bool)->num->bool) (PRE:num->num)
        (s:num->bool)))) =
        (IMAGE:(num->num)->(num->bool)->num->bool) (SUC:num->num)
        ((IMAGE:(num->num)->(num->bool)->num->bool) (PRE:num->num)
        (s:num->bool)) /\
        (IMAGE:(num->num)->(num->bool)->num->bool) (SUC:num->num)
        ((IMAGE:(num->num)->(num->bool)->num->bool) (PRE:num->num)
        (s:num->bool)) =
        (s:num->bool) [23]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),9,11,19,22;
        ?(y:num->bool).
            (IMAGE:(num->num)->(num->bool)->num->bool) (SUC:num->num)
            ((bitset:num->num->bool)
            ((binarysum:(num->bool)->num)
            ((IMAGE:(num->num)->(num->bool)->num->bool) (PRE:num->num)
            (s:num->bool)))) =
            (y:num->bool) /\
            (y:num->bool) = (s:num->bool) [24]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "IMAGE SUC (IMAGE PRE s)")),9,11,23;
        (IMAGE:(num->num)->(num->bool)->num->bool) (SUC:num->num)
        ((bitset:num->num->bool)
        ((binarysum:(num->bool)->num)
        ((IMAGE:(num->num)->(num->bool)->num->bool) (PRE:num->num)
        (s:num->bool)))) =
        (s:num->bool) [25]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC EQ_TRANS),9,11,24;
      qed by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),9,11,18,25;
      (IMAGE:(num->num)->(num->bool)->num->bool) (PRE:num->num)
      (s:num->bool) SUBSET
      (IMAGE:(num->num)->(num->bool)->num->bool) (PRE:num->num)
      (1..(n:num))
      ==> 1 +
          (binarysum:(num->bool)->num)
          ((IMAGE:(num->num)->(num->bool)->num->bool) (PRE:num->num)
          (s:num->bool)) IN
          1..2 EXP (n:num) /\
          (IMAGE:(num->num)->(num->bool)->num->bool) (SUC:num->num)
          ((bitset:num->num->bool)
          ((binarysum:(num->bool)->num)
          ((IMAGE:(num->num)->(num->bool)->num->bool) (PRE:num->num)
          (s:num->bool)))) =
          (s:num->bool) [26]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_NUMSEG; SUBSET]),9,10;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (ISPEC (parse_term "PRE"))) (MATCH_MP IMAGE_SUBSET))),9,26;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),8;
  (!(i:num).
       (i:num) IN 1..2 EXP (n:num)
       ==> (IMAGE:(num->num)->(num->bool)->num->bool) (SUC:num->num)
           ((bitset:num->num->bool) ((i:num) - 1)) SUBSET
           1..(n:num) /\
           1 +
           (binarysum:(num->bool)->num)
           ((bitset:num->num->bool) ((i:num) - 1)) =
           (i:num)) /\
  (!(s:num->bool).
       (s:num->bool) SUBSET 1..(n:num)
       ==> 1 +
           (binarysum:(num->bool)->num)
           ((IMAGE:(num->num)->(num->bool)->num->bool) (PRE:num->num)
           (s:num->bool)) IN
           1..2 EXP (n:num) /\
           (IMAGE:(num->num)->(num->bool)->num->bool) (SUC:num->num)
           ((bitset:num->num->bool)
           ((binarysum:(num->bool)->num)
           ((IMAGE:(num->num)->(num->bool)->num->bool) (PRE:num->num)
           (s:num->bool)))) =
           (s:num->bool)) [27] by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,7;
  (!(i:num).
       (i:num) IN 1..2 EXP (n:num)
       ==> (IMAGE:(num->num)->(num->bool)->num->bool) (SUC:num->num)
           ((bitset:num->num->bool) ((i:num) - 1)) SUBSET
           1..(n:num) /\
           1 +
           (binarysum:(num->bool)->num)
           ((IMAGE:(num->num)->(num->bool)->num->bool)
            (\(x:num). (x:num))
           ((bitset:num->num->bool) ((i:num) - 1))) =
           (i:num)) /\
  (!(s:num->bool).
       (s:num->bool) SUBSET 1..(n:num)
       ==> 1 +
           (binarysum:(num->bool)->num)
           ((IMAGE:(num->num)->(num->bool)->num->bool) (PRE:num->num)
           (s:num->bool)) IN
           1..2 EXP (n:num) /\
           (IMAGE:(num->num)->(num->bool)->num->bool) (SUC:num->num)
           ((bitset:num->num->bool)
           ((binarysum:(num->bool)->num)
           ((IMAGE:(num->num)->(num->bool)->num->bool) (PRE:num->num)
           (s:num->bool)))) =
           (s:num->bool)) [28]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SET_RULE (parse_term "IMAGE (\\x. x) s = s")]),27;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [codeset; setcode; ADD_SUB2; GSYM IMAGE_o; o_DEF; PRE]),28;
|miz}));;

let FORALL_SETCODE = Miz3_inline.prove
 (`(!s. s SUBSET (1..n) ==> P(setcode s)) <=> (!i. i IN 1..(2 EXP n) ==> P i)`,
  ("@binding:Multivariate/clifford.ml:144:4:FORALL_SETCODE:0", {miz|parameter n be num;
parameter P be num->bool;
(forall s. s SUBSET 1..n ==> P (setcode s)) <=>
(forall i. i IN 1..2 EXP n ==> P i) by MESON_TAC [CODESET_SETCODE_BIJECTIONS; SUBSET];
|miz}));;

let SETCODE_BOUNDS = Miz3_inline.prove
 (`!s n. s SUBSET 1..n ==> setcode s IN (1..(2 EXP n))`,
  ("@binding:Multivariate/clifford.ml:148:4:SETCODE_BOUNDS:0", {miz|forall s n. s SUBSET 1..n ==> setcode s IN 1..2 EXP n by MESON_TAC [CODESET_SETCODE_BIJECTIONS];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Indexing directly via subsets.                                            *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("$$",(25,"left"));;

let sindex = new_definition
  `(x:real^(N)multivector)$$s = x$(setcode s)`;;

parse_as_binder "lambdas";;

let lambdas = new_definition
 `(lambdas) (g:(num->bool)->real) =
    (lambda i. g(codeset i)):real^(N)multivector`;;

(* ------------------------------------------------------------------------- *)
(* Crucial properties.                                                       *)
(* ------------------------------------------------------------------------- *)

let MULTIVECTOR_EQ = Miz3_inline.prove
 (`!x y:real^(N)multivector.
        x = y <=> !s. s SUBSET 1..dimindex(:N) ==> x$$s = y$$s`,
  ("@binding:Multivariate/clifford.ml:171:4:MULTIVECTOR_EQ:0", {miz|!(x:real^(N)multivector) y. (x = y <=> (forall s. s SUBSET 1..dimindex (:N) ==> x $$ s = y $$ s)) by SIMP_TAC
  [CART_EQ; sindex; FORALL_SETCODE; GSYM IN_NUMSEG; DIMINDEX_MULTIVECTOR];
|miz}));;

let MULTIVECTOR_BETA = Miz3_inline.prove
 (`!s. s SUBSET 1..dimindex(:N)
         ==> ((lambdas) g :real^(N)multivector)$$s = g s`,
  ("@binding:Multivariate/clifford.ml:177:4:MULTIVECTOR_BETA:0", {miz|parameter g be (num->bool)->real;
!s. (s SUBSET 1..dimindex (:N)
==> ((lambdas) :((num->bool)->real)->real^(N)multivector) g $$ s = g s)
proof
  forall s. s SUBSET 1..dimindex (:N) ==> g (codeset (setcode s)) = g s [sufficient] by MESON_TAC [CODESET_SETCODE_BIJECTIONS];
qed by SIMP_TAC
  [sindex;
  lambdas;
  LAMBDA_BETA;
  SETCODE_BOUNDS;
  DIMINDEX_MULTIVECTOR;
  GSYM IN_NUMSEG], sufficient;
|miz}));;

let MULTIVECTOR_UNIQUE = Miz3_inline.prove
 (`!m:real^(N)multivector g.
        (!s. s SUBSET 1..dimindex(:N) ==> m$$s = g s)
        ==> (lambdas) g = m`,
  ("@binding:Multivariate/clifford.ml:184:4:MULTIVECTOR_UNIQUE:0", {miz|!(m:real^(N)multivector) g. ((forall s. s SUBSET 1..dimindex (:N) ==> m $$ s = g s)
==> (lambdas) g = m) by SIMP_TAC [MULTIVECTOR_EQ; MULTIVECTOR_BETA];
|miz}));;

let MULTIVECTOR_ETA = Miz3_inline.prove
 (`(lambdas s. m$$s) = m`,
  ("@binding:Multivariate/clifford.ml:190:4:MULTIVECTOR_ETA:0", {miz|parameter m be real^(?285659)multivector;
(lambdas s. m $$ s) = m by SIMP_TAC [MULTIVECTOR_EQ; MULTIVECTOR_BETA];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Also componentwise operations; they all work in this style.               *)
(* ------------------------------------------------------------------------- *)

let MULTIVECTOR_ADD_COMPONENT = Miz3_inline.prove
 (`!x y:real^(N)multivector s.
      s SUBSET (1..dimindex(:N)) ==> (x + y)$$s = x$$s + y$$s`,
  ("@binding:Multivariate/clifford.ml:198:4:MULTIVECTOR_ADD_COMPONENT:0", {miz|!(x:real^(N)multivector) y s. (s SUBSET 1..dimindex (:N) ==> (x + y) $$ s = x $$ s + y $$ s) by SIMP_TAC
  [sindex;
  SETCODE_BOUNDS;
  DIMINDEX_MULTIVECTOR;
  GSYM IN_NUMSEG;
  VECTOR_ADD_COMPONENT];
|miz}));;

let MULTIVECTOR_MUL_COMPONENT = Miz3_inline.prove
 (`!c x:real^(N)multivector s.
      s SUBSET (1..dimindex(:N)) ==> (c % x)$$s = c * x$$s`,
  ("@binding:Multivariate/clifford.ml:204:4:MULTIVECTOR_MUL_COMPONENT:0", {miz|!c (x:real^(N)multivector) s. (s SUBSET 1..dimindex (:N) ==> (c % x) $$ s = c * x $$ s) by SIMP_TAC
  [sindex;
  SETCODE_BOUNDS;
  DIMINDEX_MULTIVECTOR;
  GSYM IN_NUMSEG;
  VECTOR_MUL_COMPONENT];
|miz}));;

let MULTIVECTOR_VEC_COMPONENT = Miz3_inline.prove
 (`!k s. s SUBSET (1..dimindex(:N)) ==> (vec k :real^(N)multivector)$$s = &k`,
  ("@binding:Multivariate/clifford.ml:210:4:MULTIVECTOR_VEC_COMPONENT:0", {miz|!k s. (s SUBSET 1..dimindex (:N)
==> (vec :num->real^(N)multivector) k $$ s = &k) by SIMP_TAC
  [sindex;
  SETCODE_BOUNDS;
  DIMINDEX_MULTIVECTOR;
  GSYM IN_NUMSEG;
  VEC_COMPONENT];
|miz}));;

let MULTIVECTOR_VSUM_COMPONENT = Miz3_inline.prove
 (`!f:A->real^(N)multivector t s.
        s SUBSET (1..dimindex(:N))
        ==> (vsum t f)$$s = sum t (\x. (f x)$$s)`,
  ("@binding:Multivariate/clifford.ml:215:4:MULTIVECTOR_VSUM_COMPONENT:0", {miz|!(f:A->real^(N)multivector) t s. (s SUBSET 1..dimindex (:N) ==> vsum t f $$ s = sum t (\x. f x $$ s)) by SIMP_TAC
  [vsum;
  sindex;
  LAMBDA_BETA;
  SETCODE_BOUNDS;
  GSYM IN_NUMSEG;
  DIMINDEX_MULTIVECTOR];
|miz}));;

let MULTIVECTOR_VSUM = Miz3_inline.prove
 (`!t f. vsum t f = lambdas s. sum t (\x. (f x)$$s)`,
  ("@binding:Multivariate/clifford.ml:222:4:MULTIVECTOR_VSUM:0", {miz|!t (f:?285844->real^(?285843)multivector). (vsum t f = (lambdas s. sum t (\x. f x $$ s))) by SIMP_TAC [MULTIVECTOR_EQ; MULTIVECTOR_BETA; MULTIVECTOR_VSUM_COMPONENT];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Basis vectors indexed by subsets of 1..N.                                 *)
(* ------------------------------------------------------------------------- *)

let mbasis = new_definition
 `mbasis i = lambdas s. if i = s then &1 else &0`;;

let MBASIS_COMPONENT = Miz3_inline.prove
 (`!s t. s SUBSET (1..dimindex(:N))
         ==> (mbasis t :real^(N)multivector)$$s = if s = t then &1 else &0`,
  ("@binding:Multivariate/clifford.ml:233:4:MBASIS_COMPONENT:0", {miz|!s t. (s SUBSET 1..dimindex (:N)
==> (mbasis :(num->bool)->real^(N)multivector) t $$ s =
    (if s = t then &1 else &0)) by (SIMP_TAC [mbasis; IN_ELIM_THM; MULTIVECTOR_BETA] THEN MESON_TAC []);
|miz}));;

let MBASIS_EQ_0 = Miz3_inline.prove
 (`!s. (mbasis s :real^(N)multivector = vec 0) <=>
       ~(s SUBSET 1..dimindex(:N))`,
  ("@binding:Multivariate/clifford.ml:238:4:MBASIS_EQ_0:0", {miz|!s. ((mbasis :(num->bool)->real^(N)multivector) s = vec 0 <=>
~(s SUBSET 1..dimindex (:N))) by (SIMP_TAC [MULTIVECTOR_EQ; MBASIS_COMPONENT; MULTIVECTOR_VEC_COMPONENT] THEN MESON_TAC [REAL_ARITH `~(&1 = &0)`]);
|miz}));;

let MBASIS_NONZERO = Miz3_inline.prove
 (`!s. s SUBSET 1..dimindex(:N) ==> ~(mbasis s :real^(N)multivector = vec 0)`,
  ("@binding:Multivariate/clifford.ml:244:4:MBASIS_NONZERO:0", {miz|!s. (s SUBSET 1..dimindex (:N)
==> ~((mbasis :(num->bool)->real^(N)multivector) s = vec 0)) by REWRITE_TAC [MBASIS_EQ_0];
|miz}));;

let MBASIS_EXPANSION = Miz3_inline.prove
 (`!x:real^(N)multivector.
        vsum {s | s SUBSET 1..dimindex(:N)} (\s. x$$s % mbasis s) = x`,
  ("@binding:Multivariate/clifford.ml:248:4:MBASIS_EXPANSION:0", {miz|!(x:real^(N)multivector). (vsum {s | s SUBSET 1..dimindex (:N)} (\s. x $$ s % mbasis s) = x)
proof
  forall (x :real^(N)multivector) s.
      s SUBSET 1..dimindex (:N)
      ==> sum {s | s SUBSET 1..dimindex (:N)}
          (\x'.
               (x :real^(N)multivector) $$ x' *
               (if s = x' then &1 else &0)) =
          (x :real^(N)multivector) $$ s [sufficient]
  proof
    let x be real^(N)multivector;
    let s be num->bool;
    assume s SUBSET 1..dimindex (:N) [hyp];
    sum {s | s SUBSET 1..dimindex (:N)}
    (\x'. x $$ x' * (if x' = s then &1 else &0)) =
    x $$ s [sufficient2] by ASM_SIMP_TAC
      [REAL_ARITH `x * (if p then &1 else &0) = if p then x else &0`;
      SUM_DELTA;
      IN_ELIM_THM], hyp;
  qed by GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [EQ_SYM_EQ], hyp, sufficient2;
qed by SIMP_TAC
  [MULTIVECTOR_EQ;
  MULTIVECTOR_VSUM_COMPONENT;
  MULTIVECTOR_MUL_COMPONENT;
  MBASIS_COMPONENT], sufficient;
|miz}));;

let SPAN_MBASIS = Miz3_inline.prove
 (`span {mbasis s :real^(N)multivector | s SUBSET 1..dimindex(:N)} = UNIV`,
  ("@binding:Multivariate/clifford.ml:258:4:SPAN_MBASIS:0", {miz|span {mbasis s | s SUBSET 1..dimindex (:N)} = (:real^(N)multivector)
proof
  forall (x :real^(N)multivector).
      (x :real^(N)multivector) IN
      span {mbasis s | s SUBSET 1..dimindex (:N)} [sufficient]
  proof
    let x be real^(N)multivector;
    now [sufficient5]
      let x' be num->bool;
      assume x' SUBSET 1..dimindex (:N) [hyp];
      thus ((((IN) :real^(N)multivector->(real^(N)multivector->bool)->bool)
        ((((%) :real->real^(N)multivector->real^(N)multivector)
          (((($$) :real^(N)multivector->(num->bool)->real)
            (x :real^(N)multivector)) (x' :num->bool)))
         ((mbasis :(num->bool)->real^(N)multivector) (x' :num->bool))))
       ((span :(real^(N)multivector->bool)->real^(N)multivector->bool)
        ((GSPEC :(real^(N)multivector->bool)->real^(N)multivector->bool)
         (\(v :real^(N)multivector).
          (((?) :((num->bool)->bool)->bool)
           (\(s :num->bool).
            ((((SETSPEC :real^(N)multivector->bool->real^(N)multivector->bool)
               (v :real^(N)multivector))
              ((((SUBSET) :(num->bool)->(num->bool)->bool) (s :num->bool))
               ((((..) :num->num->num->bool)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
             ((mbasis :(num->bool)->real^(N)multivector) (s :num->bool)))))))))
      proof
        (mbasis :(num->bool)->real^(N)multivector) x' IN
        {(mbasis :(num->bool)->real^(N)multivector) s | s SUBSET
                                                        1..dimindex (:N)} [sufficient7] by (REWRITE_TAC [IN_ELIM_THM] THEN ASM_MESON_TAC []), hyp;
        (mbasis :(num->bool)->real^(N)multivector) x' IN
        span
        {(mbasis :(num->bool)->real^(N)multivector) s | s SUBSET
                                                        1..dimindex (:N)} [sufficient6] by MATCH_MP_TAC SPAN_SUPERSET, sufficient7;
      qed by MATCH_MP_TAC SPAN_MUL, sufficient6;
    end;
    (((!) :((num->bool)->bool)->bool)
     (\(x' :num->bool).
      ((((==>) :bool->bool->bool)
        ((((SUBSET) :(num->bool)->(num->bool)->bool) (x' :num->bool))
         ((((..) :num->num->num->bool)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
       ((((IN) :real^(N)multivector->(real^(N)multivector->bool)->bool)
         ((((%) :real->real^(N)multivector->real^(N)multivector)
           (((($$) :real^(N)multivector->(num->bool)->real)
             (x :real^(N)multivector)) (x' :num->bool)))
          ((mbasis :(num->bool)->real^(N)multivector) (x' :num->bool))))
        ((span :(real^(N)multivector->bool)->real^(N)multivector->bool)
         ((GSPEC :(real^(N)multivector->bool)->real^(N)multivector->bool)
          (\(v :real^(N)multivector).
           (((?) :((num->bool)->bool)->bool)
            (\(s :num->bool).
             ((((SETSPEC :real^(N)multivector->bool->real^(N)multivector->bool)
                (v :real^(N)multivector))
               ((((SUBSET) :(num->bool)->(num->bool)->bool) (s :num->bool))
                ((((..) :num->num->num->bool)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                 ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
              ((mbasis :(num->bool)->real^(N)multivector) (s :num->bool)))))))))))) [sufficient4] by REPEAT STRIP_TAC, sufficient5;
    ((((/\) :bool->bool->bool)
      ((FINITE :((num->bool)->bool)->bool)
       ((GSPEC :((num->bool)->bool)->(num->bool)->bool)
        (\(v :num->bool).
         (((?) :((num->bool)->bool)->bool)
          (\(s :num->bool).
           ((((SETSPEC :(num->bool)->bool->(num->bool)->bool)
              (v :num->bool))
             ((((SUBSET) :(num->bool)->(num->bool)->bool) (s :num->bool))
              ((((..) :num->num->num->bool)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
               ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
            (s :num->bool))))))))
     (((!) :((num->bool)->bool)->bool)
      (\(x' :num->bool).
       ((((==>) :bool->bool->bool)
         ((((IN) :(num->bool)->((num->bool)->bool)->bool) (x' :num->bool))
          ((GSPEC :((num->bool)->bool)->(num->bool)->bool)
           (\(v :num->bool).
            (((?) :((num->bool)->bool)->bool)
             (\(s :num->bool).
              ((((SETSPEC :(num->bool)->bool->(num->bool)->bool)
                 (v :num->bool))
                ((((SUBSET) :(num->bool)->(num->bool)->bool)
                  (s :num->bool))
                 ((((..) :num->num->num->bool)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                  ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
               (s :num->bool))))))))
        ((((IN) :real^(N)multivector->(real^(N)multivector->bool)->bool)
          ((\(s :num->bool).
            ((((%) :real->real^(N)multivector->real^(N)multivector)
              (((($$) :real^(N)multivector->(num->bool)->real)
                (x :real^(N)multivector)) (s :num->bool)))
             ((mbasis :(num->bool)->real^(N)multivector) (s :num->bool))))
           (x' :num->bool)))
         ((span :(real^(N)multivector->bool)->real^(N)multivector->bool)
          ((GSPEC :(real^(N)multivector->bool)->real^(N)multivector->bool)
           (\(v :real^(N)multivector).
            (((?) :((num->bool)->bool)->bool)
             (\(s :num->bool).
              ((((SETSPEC :real^(N)multivector->bool->real^(N)multivector->bool)
                 (v :real^(N)multivector))
                ((((SUBSET) :(num->bool)->(num->bool)->bool)
                  (s :num->bool))
                 ((((..) :num->num->num->bool)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                  ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
               ((mbasis :(num->bool)->real^(N)multivector) (s :num->bool))))))))))))) [sufficient3] by SIMP_TAC [FINITE_NUMSEG; FINITE_POWERSET; IN_ELIM_THM], sufficient4;
    ((((IN) :real^(N)multivector->(real^(N)multivector->bool)->bool)
      (((vsum :((num->bool)->bool)->((num->bool)->real^(N)multivector)->real^(N)multivector)
        ((GSPEC :((num->bool)->bool)->(num->bool)->bool)
         (\(v :num->bool).
          (((?) :((num->bool)->bool)->bool)
           (\(s :num->bool).
            ((((SETSPEC :(num->bool)->bool->(num->bool)->bool)
               (v :num->bool))
              ((((SUBSET) :(num->bool)->(num->bool)->bool) (s :num->bool))
               ((((..) :num->num->num->bool)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
             (s :num->bool)))))))
       (\(s :num->bool).
        ((((%) :real->real^(N)multivector->real^(N)multivector)
          (((($$) :real^(N)multivector->(num->bool)->real)
            (x :real^(N)multivector)) (s :num->bool)))
         ((mbasis :(num->bool)->real^(N)multivector) (s :num->bool))))))
     ((span :(real^(N)multivector->bool)->real^(N)multivector->bool)
      ((GSPEC :(real^(N)multivector->bool)->real^(N)multivector->bool)
       (\(v :real^(N)multivector).
        (((?) :((num->bool)->bool)->bool)
         (\(s :num->bool).
          ((((SETSPEC :real^(N)multivector->bool->real^(N)multivector->bool)
             (v :real^(N)multivector))
            ((((SUBSET) :(num->bool)->(num->bool)->bool) (s :num->bool))
             ((((..) :num->num->num->bool)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
           ((mbasis :(num->bool)->real^(N)multivector) (s :num->bool))))))))) [sufficient2] by MATCH_MP_TAC SPAN_VSUM, sufficient3;
  qed by GEN_REWRITE_TAC LAND_CONV [GSYM MBASIS_EXPANSION], sufficient2;
qed by REWRITE_TAC [EXTENSION; IN_UNIV], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Linear and bilinear functions are determined by their effect on basis.    *)
(* ------------------------------------------------------------------------- *)

let LINEAR_EQ_MBASIS = Miz3_inline.prove
 (`!f:real^(M)multivector->real^N g s.
        linear f /\ linear g /\
        (!s. s SUBSET 1..dimindex(:M) ==> f(mbasis s) = g(mbasis s))
        ==> f = g`,
  ("@binding:Multivariate/clifford.ml:272:4:LINEAR_EQ_MBASIS:0", {miz|!(f:real^(M)multivector->real^N) g (s:?286102). (linear f /\
linear g /\
(forall s. s SUBSET 1..dimindex (:M) ==> f (mbasis s) = g (mbasis s))
==> f = g)
proof
  let f g be real^(M)multivector->real^N;
  let s be ?286102;
  assume linear f /\
  linear g /\
  (forall s. s SUBSET 1..dimindex (:M) ==> f (mbasis s) = g (mbasis s)) [hyp];
  exists b.
      linear f /\
      linear g /\
      (:real^(M)multivector) SUBSET span b /\
      (forall x. x IN b ==> f x = g x) [sufficient2]
  proof
    take {(mbasis :(num->bool)->real^(M)multivector) s | s SUBSET
                                                    1..dimindex (:M)};
  qed by (ASM_REWRITE_TAC [SPAN_MBASIS; SUBSET_REFL; IN_ELIM_THM] THEN ASM_MESON_TAC []), hyp;
  forall x. x IN (:real^(M)multivector) ==> f x = g x [sufficient] by MATCH_MP_TAC LINEAR_EQ, sufficient2;
qed by SUBGOAL_THEN
  `!x. x IN UNIV ==> (f:real^(M)multivector->real^N) x = g x`
  (fun th -> then_ (MP_TAC th) (REWRITE_TAC [FUN_EQ_THM; IN_UNIV])), hyp, sufficient;
|miz}));;

let BILINEAR_EQ_MBASIS = Miz3_inline.prove
 (`!f:real^(M)multivector->real^(N)multivector->real^P g s.
        bilinear f /\ bilinear g /\
        (!s t.  s SUBSET 1..dimindex(:M) /\ t SUBSET 1..dimindex(:N)
                ==> f (mbasis s) (mbasis t) = g (mbasis s) (mbasis t))
        ==> f = g`,
  ("@binding:Multivariate/clifford.ml:285:4:BILINEAR_EQ_MBASIS:0", {miz|!(f:real^(M)multivector->real^(N)multivector->real^P) g (s:?286227). (bilinear f /\
bilinear g /\
(forall s t.
     s SUBSET 1..dimindex (:M) /\ t SUBSET 1..dimindex (:N)
     ==> f (mbasis s) (mbasis t) = g (mbasis s) (mbasis t))
==> f = g)
proof
  let f g be real^(M)multivector->real^(N)multivector->real^P;
  let s be ?286227;
  assume bilinear f /\
  bilinear g /\
  (forall s t.
       s SUBSET 1..dimindex (:M) /\ t SUBSET 1..dimindex (:N)
       ==> f (mbasis s) (mbasis t) = g (mbasis s) (mbasis t)) [hyp];
  exists b c.
      bilinear f /\
      bilinear g /\
      (:real^(M)multivector) SUBSET span b /\
      (:real^(N)multivector) SUBSET span c /\
      (forall x y. x IN b /\ y IN c ==> f x y = g x y) [sufficient2]
  proof
    take {(mbasis :(num->bool)->real^(M)multivector) s | s SUBSET
                                                    1..dimindex (:M)};
    take {(mbasis :(num->bool)->real^(N)multivector) t | t SUBSET
                                                    1..dimindex (:N)};
  qed by (ASM_REWRITE_TAC [SPAN_MBASIS; SUBSET_REFL; IN_ELIM_THM] THEN ASM_MESON_TAC []), hyp;
  forall x y.
      x IN (:real^(M)multivector) /\ y IN (:real^(N)multivector)
      ==> f x y = g x y [sufficient] by MATCH_MP_TAC BILINEAR_EQ, sufficient2;
qed by SUBGOAL_THEN
  `!x y. x IN UNIV /\ y IN UNIV
          ==> (f:real^(M)multivector->real^(N)multivector->real^P) x y = g x y`
  (fun th -> then_ (MP_TAC th) (REWRITE_TAC [FUN_EQ_THM; IN_UNIV])), hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A way of proving linear properties by extension from basis.               *)
(* ------------------------------------------------------------------------- *)

let LINEAR_PROPERTY = Miz3_inline.prove
 (`!P. P(vec 0) /\ (!x y. P x /\ P y ==> P(x + y))
       ==> !f s. FINITE s /\ (!i. i IN s ==> P(f i)) ==> P(vsum s f)`,
  ("@binding:Multivariate/clifford.ml:305:4:LINEAR_PROPERTY:0", {miz|!(P:real^?286350->bool). (P (vec 0) /\ (forall x y. P x /\ P y ==> P (x + y))
==> (forall f (s :?286342->bool).
         FINITE (s :?286342->bool) /\
         (forall i. i IN (s :?286342->bool) ==> P (f i))
         ==> P (vsum (s :?286342->bool) f)))
proof
  let P be real^?286350->bool;
  assume P (vec 0) /\ (forall x y. P x /\ P y ==> P (x + y)) [hyp];
  let f be ?286342->real^?286350;
  ((forall i. i IN {} ==> P (f i)) ==> P (vsum {} f)) /\
  (forall x s.
       ((forall i. i IN s ==> P (f i)) ==> P (vsum s f)) /\
       ~(x IN s) /\
       FINITE s
       ==> (forall i. i IN x INSERT s ==> P (f i))
       ==> P (vsum (x INSERT s) f)) [sufficient2] by ASM_SIMP_TAC [VSUM_CLAUSES; IN_INSERT], hyp;
  forall s. FINITE s ==> (forall i. i IN s ==> P (f i)) ==> P (vsum s f) [sufficient] by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by ONCE_REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let MBASIS_EXTENSION = Miz3_inline.prove
 (`!P. (!s. s SUBSET 1..dimindex(:N) ==> P(mbasis s)) /\
       (!c x. P x ==> P(c % x)) /\ (!x y. P x /\ P y ==> P(x + y))
       ==> !x:real^(N)multivector. P x`,
  ("@binding:Multivariate/clifford.ml:312:4:MBASIS_EXTENSION:0", {miz|!(P:real^(N)multivector->bool). ((forall s. s SUBSET 1..dimindex (:N) ==> P (mbasis s)) /\
(forall c x. P x ==> P (c % x)) /\
(forall x y. P x /\ P y ==> P (x + y))
==> (forall x. P x))
proof
  let P be real^(N)multivector->bool;
  assume (forall s. s SUBSET 1..dimindex (:N) ==> P (mbasis s)) /\
  (forall c x. P x ==> P (c % x)) /\
  (forall x y. P x /\ P y ==> P (x + y)) [hyp];
  let x be real^(N)multivector;
  P (vec 0) [sufficient3] by ASM_MESON_TAC [EMPTY_SUBSET; VECTOR_MUL_LZERO], hyp;
  (P (vec 0) /\ (forall x y. P x /\ P y ==> P (x + y))) /\
  FINITE {s | s SUBSET 1..dimindex (:N)} /\
  (forall i.
       i IN {s | s SUBSET 1..dimindex (:N)}
       ==> P ((\s. x $$ s % mbasis s) i)) [sufficient2] by ASM_SIMP_TAC [FINITE_POWERSET; FINITE_NUMSEG; IN_ELIM_THM], hyp, sufficient3;
  P (vsum {s | s SUBSET 1..dimindex (:N)} (\s. x $$ s % mbasis s)) [sufficient] by MATCH_MP_TAC (SIMP_RULE [RIGHT_IMP_FORALL_THM; IMP_IMP] LINEAR_PROPERTY), sufficient2;
qed by GEN_REWRITE_TAC RAND_CONV [GSYM MBASIS_EXPANSION], hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Injection from regular vectors.                                           *)
(* ------------------------------------------------------------------------- *)

let multivec = new_definition
 `(multivec:real^N->real^(N)multivector) x =
      vsum(1..dimindex(:N)) (\i. x$i % mbasis{i})`;;

(* ------------------------------------------------------------------------- *)
(* Subspace of k-vectors.                                                    *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("multivector",(12,"right"));;

let multivector = new_definition
 `k multivector (p:real^(N)multivector) <=>
        !s. s SUBSET (1..dimindex(:N)) /\ ~(p$$s = &0) ==> s HAS_SIZE k`;;

(* ------------------------------------------------------------------------- *)
(* k-grade part of a multivector.                                            *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("grade",(22,"right"));;

let grade = new_definition
 `k grade (p:real^(N)multivector) =
     (lambdas s. if s HAS_SIZE k then p$$s else &0):real^(N)multivector`;;

let MULTIVECTOR_GRADE = Miz3_inline.prove
 (`!k x. k multivector (k grade x)`,
  ("@binding:Multivariate/clifford.ml:349:4:MULTIVECTOR_GRADE:0", {miz|!k (x:real^(?286524)multivector). (k multivector k grade x) by (SIMP_TAC [multivector; grade; MULTIVECTOR_BETA; IMP_CONJ] THEN MESON_TAC []);
|miz}));;

let GRADE_ADD = Miz3_inline.prove
 (`!x y k. k grade (x + y) = (k grade x) + (k grade y)`,
  ("@binding:Multivariate/clifford.ml:354:4:GRADE_ADD:0", {miz|!(x:real^(?286555)multivector) y k. (k grade (x + y) = k grade x + k grade y) by (SIMP_TAC
  [grade;
  MULTIVECTOR_EQ;
  MULTIVECTOR_ADD_COMPONENT;
  MULTIVECTOR_BETA;
  COND_COMPONENT] THEN REAL_ARITH_TAC);
|miz}));;

let GRADE_CMUL = Miz3_inline.prove
 (`!c x k. k grade (c % x) = c % (k grade x)`,
  ("@binding:Multivariate/clifford.ml:360:4:GRADE_CMUL:0", {miz|!c (x:real^(?286595)multivector) k. (k grade (c % x) = c % k grade x) by (SIMP_TAC
  [grade;
  MULTIVECTOR_EQ;
  MULTIVECTOR_MUL_COMPONENT;
  MULTIVECTOR_BETA;
  COND_COMPONENT] THEN REAL_ARITH_TAC);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* General product construct.                                                *)
(* ------------------------------------------------------------------------- *)

let Product_DEF = new_definition
 `(Product mult op
     :real^(N)multivector->real^(N)multivector->real^(N)multivector) x y =
        vsum {s | s SUBSET 1..dimindex(:N)}
         (\s. vsum {s | s SUBSET 1..dimindex(:N)}
                (\t. (x$$s * y$$t * mult s t) % mbasis (op s t)))`;;

(* ------------------------------------------------------------------------- *)
(* This is always bilinear.                                                  *)
(* ------------------------------------------------------------------------- *)

let BILINEAR_PRODUCT = Miz3_inline.prove
 (`!mult op. bilinear(Product mult op)`,
  ("@binding:Multivariate/clifford.ml:381:4:BILINEAR_PRODUCT:0", {miz|!mult op. ((bilinear :(real^(?286692)multivector->real^(?286692)multivector->real^(?286692)multivector)->bool)
(Product mult op))
proof
  now [first]
    let x' x y be real^(?286692)multivector;
    let mult be (num->bool)->(num->bool)->real;
    let op be (num->bool)->(num->bool)->num->bool;
    thus (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
    {s | s SUBSET 1..(dimindex:(?286692->bool)->num) (:?286692)}
    (\s.
         (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
         {s | s SUBSET 1..(dimindex:(?286692->bool)->num) (:?286692)}
         (\t.
              (mult s t *
               (x:real^(?286692)multivector) $$ s *
               ((x':real^(?286692)multivector) +
                (y:real^(?286692)multivector)) $$
               t) %
              (mbasis:(num->bool)->real^(?286692)multivector) (op s t))) =
    (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
    {s | s SUBSET 1..(dimindex:(?286692->bool)->num) (:?286692)}
    (\s.
         (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
         {s | s SUBSET 1..(dimindex:(?286692->bool)->num) (:?286692)}
         (\t.
              (mult s t *
               (x:real^(?286692)multivector) $$ s *
               (x':real^(?286692)multivector) $$ t) %
              (mbasis:(num->bool)->real^(?286692)multivector) (op s t))) +
    (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
    {s | s SUBSET 1..(dimindex:(?286692->bool)->num) (:?286692)}
    (\s.
         (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
         {s | s SUBSET 1..(dimindex:(?286692->bool)->num) (:?286692)}
         (\t.
              (mult s t *
               (x:real^(?286692)multivector) $$ s *
               (y:real^(?286692)multivector) $$ t) %
              (mbasis:(num->bool)->real^(?286692)multivector) (op s t)))
    proof
      now [sufficient5]
        let x'' x''' be num->bool;
        assume x'' SUBSET 1..dimindex (:?286692) [hyp];
        assume x''' SUBSET 1..dimindex (:?286692) [hyp2];
        thus (mult x'' x''' * x $$ x'' * (x' + y) $$ x''') %
        (mbasis :(num->bool)->real^(?286692)multivector) (op x'' x''') =
        (mult x'' x''' * x $$ x'' * x' $$ x''') %
        (mbasis :(num->bool)->real^(?286692)multivector) (op x'' x''') +
        (mult x'' x''' * x $$ x'' * y $$ x''') %
        (mbasis :(num->bool)->real^(?286692)multivector) (op x'' x''') by (ASM_SIMP_TAC [MULTIVECTOR_ADD_COMPONENT] THEN VECTOR_ARITH_TAC), hyp, hyp2;
      end;
      (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
      {s | s SUBSET 1..(dimindex:(?286692->bool)->num) (:?286692)}
      (\s.
           (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
           {s | s SUBSET 1..(dimindex:(?286692->bool)->num) (:?286692)}
           (\t.
                (mult s t *
                 (x:real^(?286692)multivector) $$ s *
                 ((x':real^(?286692)multivector) +
                  (y:real^(?286692)multivector)) $$
                 t) %
                (mbasis:(num->bool)->real^(?286692)multivector) (op s t))) =
      (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
      {s | s SUBSET 1..(dimindex:(?286692->bool)->num) (:?286692)}
      (\x''.
           (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
           {s | s SUBSET 1..(dimindex:(?286692->bool)->num) (:?286692)}
           (\x'''.
                (mult x'' x''' *
                 (x:real^(?286692)multivector) $$ x'' *
                 (x':real^(?286692)multivector) $$ x''') %
                (mbasis:(num->bool)->real^(?286692)multivector) (op x'' x''') +
                (mult x'' x''' *
                 (x:real^(?286692)multivector) $$ x'' *
                 (y:real^(?286692)multivector) $$ x''') %
                (mbasis:(num->bool)->real^(?286692)multivector) (op x'' x'''))) [sufficient4] by REPEAT
        (then_ (then_ (MATCH_MP_TAC VSUM_EQ) (REWRITE_TAC [IN_ELIM_THM]))
           (REPEAT STRIP_TAC)), sufficient5;
    qed by SIMP_TAC [GSYM VSUM_ADD; FINITE_POWERSET; FINITE_NUMSEG], sufficient4;
  end;
  now [second]
    let x y y' be real^(?286692)multivector;
    let mult be (num->bool)->(num->bool)->real;
    let op be (num->bool)->(num->bool)->num->bool;
    thus (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
    {s | s SUBSET 1..(dimindex:(?286692->bool)->num) (:?286692)}
    (\s.
         (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
         {s | s SUBSET 1..(dimindex:(?286692->bool)->num) (:?286692)}
         (\t.
              (mult s t *
               (y:real^(?286692)multivector) $$ t *
               ((x:real^(?286692)multivector) +
                (y':real^(?286692)multivector)) $$
               s) %
              (mbasis:(num->bool)->real^(?286692)multivector) (op s t))) =
    (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
    {s | s SUBSET 1..(dimindex:(?286692->bool)->num) (:?286692)}
    (\s.
         (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
         {s | s SUBSET 1..(dimindex:(?286692->bool)->num) (:?286692)}
         (\t.
              (mult s t *
               (x:real^(?286692)multivector) $$ s *
               (y:real^(?286692)multivector) $$ t) %
              (mbasis:(num->bool)->real^(?286692)multivector) (op s t))) +
    (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
    {s | s SUBSET 1..(dimindex:(?286692->bool)->num) (:?286692)}
    (\s.
         (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
         {s | s SUBSET 1..(dimindex:(?286692->bool)->num) (:?286692)}
         (\t.
              (mult s t *
               (y:real^(?286692)multivector) $$ t *
               (y':real^(?286692)multivector) $$ s) %
              (mbasis:(num->bool)->real^(?286692)multivector) (op s t)))
    proof
      now [sufficient7]
        let x' x'' be num->bool;
        assume x' SUBSET 1..dimindex (:?286692) [hyp3];
        assume x'' SUBSET 1..dimindex (:?286692) [hyp4];
        thus (mult x' x'' * y $$ x'' * (x + y') $$ x') %
        (mbasis :(num->bool)->real^(?286692)multivector) (op x' x'') =
        (mult x' x'' * x $$ x' * y $$ x'') %
        (mbasis :(num->bool)->real^(?286692)multivector) (op x' x'') +
        (mult x' x'' * y $$ x'' * y' $$ x') %
        (mbasis :(num->bool)->real^(?286692)multivector) (op x' x'') by (ASM_SIMP_TAC [MULTIVECTOR_ADD_COMPONENT] THEN VECTOR_ARITH_TAC), hyp3, hyp4;
      end;
      (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
      {s | s SUBSET 1..(dimindex:(?286692->bool)->num) (:?286692)}
      (\s.
           (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
           {s | s SUBSET 1..(dimindex:(?286692->bool)->num) (:?286692)}
           (\t.
                (mult s t *
                 (y:real^(?286692)multivector) $$ t *
                 ((x:real^(?286692)multivector) +
                  (y':real^(?286692)multivector)) $$
                 s) %
                (mbasis:(num->bool)->real^(?286692)multivector) (op s t))) =
      (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
      {s | s SUBSET 1..(dimindex:(?286692->bool)->num) (:?286692)}
      (\x'.
           (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
           {s | s SUBSET 1..(dimindex:(?286692->bool)->num) (:?286692)}
           (\x''.
                (mult x' x'' *
                 (x:real^(?286692)multivector) $$ x' *
                 (y:real^(?286692)multivector) $$ x'') %
                (mbasis:(num->bool)->real^(?286692)multivector) (op x' x'') +
                (mult x' x'' *
                 (y:real^(?286692)multivector) $$ x'' *
                 (y':real^(?286692)multivector) $$ x') %
                (mbasis:(num->bool)->real^(?286692)multivector) (op x' x''))) [sufficient6] by REPEAT
        (then_ (then_ (MATCH_MP_TAC VSUM_EQ) (REWRITE_TAC [IN_ELIM_THM]))
           (REPEAT STRIP_TAC)), sufficient7;
    qed by SIMP_TAC [GSYM VSUM_ADD; FINITE_POWERSET; FINITE_NUMSEG], sufficient6;
  end;
  forall mult op.
      (forall (x:real^(?286692)multivector) (x':real^(?286692)multivector) 
           (y:real^(?286692)multivector).
           (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
           {s | s SUBSET 1..(dimindex:(?286692->bool)->num) (:?286692)}
           (\s.
                (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                {s | s SUBSET
                     1..(dimindex:(?286692->bool)->num) (:?286692)}
                (\t.
                     (mult s t *
                      (x:real^(?286692)multivector) $$ s *
                      ((x':real^(?286692)multivector) +
                       (y:real^(?286692)multivector)) $$
                      t) %
                     (mbasis:(num->bool)->real^(?286692)multivector)
                     (op s t))) =
           (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
           {s | s SUBSET 1..(dimindex:(?286692->bool)->num) (:?286692)}
           (\s.
                (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                {s | s SUBSET
                     1..(dimindex:(?286692->bool)->num) (:?286692)}
                (\t.
                     (mult s t *
                      (x:real^(?286692)multivector) $$ s *
                      (x':real^(?286692)multivector) $$ t) %
                     (mbasis:(num->bool)->real^(?286692)multivector)
                     (op s t))) +
           (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
           {s | s SUBSET 1..(dimindex:(?286692->bool)->num) (:?286692)}
           (\s.
                (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                {s | s SUBSET
                     1..(dimindex:(?286692->bool)->num) (:?286692)}
                (\t.
                     (mult s t *
                      (x:real^(?286692)multivector) $$ s *
                      (y:real^(?286692)multivector) $$ t) %
                     (mbasis:(num->bool)->real^(?286692)multivector)
                     (op s t)))) /\
      (forall (y:real^(?286692)multivector) (x:real^(?286692)multivector) 
           (y':real^(?286692)multivector).
           (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
           {s | s SUBSET 1..(dimindex:(?286692->bool)->num) (:?286692)}
           (\s.
                (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                {s | s SUBSET
                     1..(dimindex:(?286692->bool)->num) (:?286692)}
                (\t.
                     (mult s t *
                      (y:real^(?286692)multivector) $$ t *
                      ((x:real^(?286692)multivector) +
                       (y':real^(?286692)multivector)) $$
                      s) %
                     (mbasis:(num->bool)->real^(?286692)multivector)
                     (op s t))) =
           (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
           {s | s SUBSET 1..(dimindex:(?286692->bool)->num) (:?286692)}
           (\s.
                (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                {s | s SUBSET
                     1..(dimindex:(?286692->bool)->num) (:?286692)}
                (\t.
                     (mult s t *
                      (x:real^(?286692)multivector) $$ s *
                      (y:real^(?286692)multivector) $$ t) %
                     (mbasis:(num->bool)->real^(?286692)multivector)
                     (op s t))) +
           (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
           {s | s SUBSET 1..(dimindex:(?286692->bool)->num) (:?286692)}
           (\s.
                (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                {s | s SUBSET
                     1..(dimindex:(?286692->bool)->num) (:?286692)}
                (\t.
                     (mult s t *
                      (y:real^(?286692)multivector) $$ t *
                      (y':real^(?286692)multivector) $$ s) %
                     (mbasis:(num->bool)->real^(?286692)multivector)
                     (op s t)))) [sufficient3] by REPEAT STRIP_TAC, first, second;
  forall mult op.
      (forall (x:real^(?286692)multivector).
           (forall (x':real^(?286692)multivector) (y:real^(?286692)multivector).
                (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                {s | s SUBSET
                     1..(dimindex:(?286692->bool)->num) (:?286692)}
                (\s.
                     (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                     {s | s SUBSET
                          1..(dimindex:(?286692->bool)->num) (:?286692)}
                     (\t.
                          ((x:real^(?286692)multivector) $$ s *
                           ((x':real^(?286692)multivector) +
                            (y:real^(?286692)multivector)) $$
                           t *
                           mult s t) %
                          (mbasis:(num->bool)->real^(?286692)multivector)
                          (op s t))) =
                (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                {s | s SUBSET
                     1..(dimindex:(?286692->bool)->num) (:?286692)}
                (\s.
                     (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                     {s | s SUBSET
                          1..(dimindex:(?286692->bool)->num) (:?286692)}
                     (\t.
                          ((x:real^(?286692)multivector) $$ s *
                           (x':real^(?286692)multivector) $$ t *
                           mult s t) %
                          (mbasis:(num->bool)->real^(?286692)multivector)
                          (op s t))) +
                (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                {s | s SUBSET
                     1..(dimindex:(?286692->bool)->num) (:?286692)}
                (\s.
                     (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                     {s | s SUBSET
                          1..(dimindex:(?286692->bool)->num) (:?286692)}
                     (\t.
                          ((x:real^(?286692)multivector) $$ s *
                           (y:real^(?286692)multivector) $$ t *
                           mult s t) %
                          (mbasis:(num->bool)->real^(?286692)multivector)
                          (op s t)))) /\
           (forall c (x':real^(?286692)multivector).
                (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                {s | s SUBSET
                     1..(dimindex:(?286692->bool)->num) (:?286692)}
                (\x''.
                     (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                     {s | s SUBSET
                          1..(dimindex:(?286692->bool)->num) (:?286692)}
                     (\x'''.
                          ((x:real^(?286692)multivector) $$ x'' *
                           (c * (x':real^(?286692)multivector) $$ x''') *
                           mult x'' x''') %
                          (mbasis:(num->bool)->real^(?286692)multivector)
                          (op x'' x'''))) =
                (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                {s | s SUBSET
                     1..(dimindex:(?286692->bool)->num) (:?286692)}
                (\x''.
                     (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                     {s | s SUBSET
                          1..(dimindex:(?286692->bool)->num) (:?286692)}
                     (\x'''.
                          c %
                          ((x:real^(?286692)multivector) $$ x'' *
                           (x':real^(?286692)multivector) $$ x''' *
                           mult x'' x''') %
                          (mbasis:(num->bool)->real^(?286692)multivector)
                          (op x'' x'''))))) /\
      (forall (y:real^(?286692)multivector).
           (forall (x:real^(?286692)multivector) (y':real^(?286692)multivector).
                (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                {s | s SUBSET
                     1..(dimindex:(?286692->bool)->num) (:?286692)}
                (\s.
                     (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                     {s | s SUBSET
                          1..(dimindex:(?286692->bool)->num) (:?286692)}
                     (\t.
                          (((x:real^(?286692)multivector) +
                            (y':real^(?286692)multivector)) $$
                           s *
                           (y:real^(?286692)multivector) $$ t *
                           mult s t) %
                          (mbasis:(num->bool)->real^(?286692)multivector)
                          (op s t))) =
                (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                {s | s SUBSET
                     1..(dimindex:(?286692->bool)->num) (:?286692)}
                (\s.
                     (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                     {s | s SUBSET
                          1..(dimindex:(?286692->bool)->num) (:?286692)}
                     (\t.
                          ((x:real^(?286692)multivector) $$ s *
                           (y:real^(?286692)multivector) $$ t *
                           mult s t) %
                          (mbasis:(num->bool)->real^(?286692)multivector)
                          (op s t))) +
                (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                {s | s SUBSET
                     1..(dimindex:(?286692->bool)->num) (:?286692)}
                (\s.
                     (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                     {s | s SUBSET
                          1..(dimindex:(?286692->bool)->num) (:?286692)}
                     (\t.
                          ((y':real^(?286692)multivector) $$ s *
                           (y:real^(?286692)multivector) $$ t *
                           mult s t) %
                          (mbasis:(num->bool)->real^(?286692)multivector)
                          (op s t)))) /\
           (forall c (x:real^(?286692)multivector).
                (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                {s | s SUBSET
                     1..(dimindex:(?286692->bool)->num) (:?286692)}
                (\x'.
                     (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                     {s | s SUBSET
                          1..(dimindex:(?286692->bool)->num) (:?286692)}
                     (\x''.
                          ((c * (x:real^(?286692)multivector) $$ x') *
                           (y:real^(?286692)multivector) $$ x'' *
                           mult x' x'') %
                          (mbasis:(num->bool)->real^(?286692)multivector)
                          (op x' x''))) =
                (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                {s | s SUBSET
                     1..(dimindex:(?286692->bool)->num) (:?286692)}
                (\x'.
                     (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                     {s | s SUBSET
                          1..(dimindex:(?286692->bool)->num) (:?286692)}
                     (\x''.
                          c %
                          ((x:real^(?286692)multivector) $$ x' *
                           (y:real^(?286692)multivector) $$ x'' *
                           mult x' x'') %
                          (mbasis:(num->bool)->real^(?286692)multivector)
                          (op x' x''))))) [sufficient2] by REWRITE_TAC [VECTOR_MUL_ASSOC; REAL_MUL_AC], sufficient3;
  forall mult op.
      (forall (x:real^(?286692)multivector).
           (forall (x':real^(?286692)multivector) (y:real^(?286692)multivector).
                (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                {s | s SUBSET
                     1..(dimindex:(?286692->bool)->num) (:?286692)}
                (\s.
                     (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                     {s | s SUBSET
                          1..(dimindex:(?286692->bool)->num) (:?286692)}
                     (\t.
                          ((x:real^(?286692)multivector) $$ s *
                           ((x':real^(?286692)multivector) +
                            (y:real^(?286692)multivector)) $$
                           t *
                           mult s t) %
                          (mbasis:(num->bool)->real^(?286692)multivector)
                          (op s t))) =
                (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                {s | s SUBSET
                     1..(dimindex:(?286692->bool)->num) (:?286692)}
                (\s.
                     (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                     {s | s SUBSET
                          1..(dimindex:(?286692->bool)->num) (:?286692)}
                     (\t.
                          ((x:real^(?286692)multivector) $$ s *
                           (x':real^(?286692)multivector) $$ t *
                           mult s t) %
                          (mbasis:(num->bool)->real^(?286692)multivector)
                          (op s t))) +
                (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                {s | s SUBSET
                     1..(dimindex:(?286692->bool)->num) (:?286692)}
                (\s.
                     (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                     {s | s SUBSET
                          1..(dimindex:(?286692->bool)->num) (:?286692)}
                     (\t.
                          ((x:real^(?286692)multivector) $$ s *
                           (y:real^(?286692)multivector) $$ t *
                           mult s t) %
                          (mbasis:(num->bool)->real^(?286692)multivector)
                          (op s t)))) /\
           (forall c (x':real^(?286692)multivector).
                (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                {s | s SUBSET
                     1..(dimindex:(?286692->bool)->num) (:?286692)}
                (\s.
                     (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                     {s | s SUBSET
                          1..(dimindex:(?286692->bool)->num) (:?286692)}
                     (\t.
                          ((x:real^(?286692)multivector) $$ s *
                           (c % (x':real^(?286692)multivector)) $$ t *
                           mult s t) %
                          (mbasis:(num->bool)->real^(?286692)multivector)
                          (op s t))) =
                c %
                (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                {s | s SUBSET
                     1..(dimindex:(?286692->bool)->num) (:?286692)}
                (\s.
                     (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                     {s | s SUBSET
                          1..(dimindex:(?286692->bool)->num) (:?286692)}
                     (\t.
                          ((x:real^(?286692)multivector) $$ s *
                           (x':real^(?286692)multivector) $$ t *
                           mult s t) %
                          (mbasis:(num->bool)->real^(?286692)multivector)
                          (op s t))))) /\
      (forall (y:real^(?286692)multivector).
           (forall (x:real^(?286692)multivector) (y':real^(?286692)multivector).
                (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                {s | s SUBSET
                     1..(dimindex:(?286692->bool)->num) (:?286692)}
                (\s.
                     (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                     {s | s SUBSET
                          1..(dimindex:(?286692->bool)->num) (:?286692)}
                     (\t.
                          (((x:real^(?286692)multivector) +
                            (y':real^(?286692)multivector)) $$
                           s *
                           (y:real^(?286692)multivector) $$ t *
                           mult s t) %
                          (mbasis:(num->bool)->real^(?286692)multivector)
                          (op s t))) =
                (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                {s | s SUBSET
                     1..(dimindex:(?286692->bool)->num) (:?286692)}
                (\s.
                     (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                     {s | s SUBSET
                          1..(dimindex:(?286692->bool)->num) (:?286692)}
                     (\t.
                          ((x:real^(?286692)multivector) $$ s *
                           (y:real^(?286692)multivector) $$ t *
                           mult s t) %
                          (mbasis:(num->bool)->real^(?286692)multivector)
                          (op s t))) +
                (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                {s | s SUBSET
                     1..(dimindex:(?286692->bool)->num) (:?286692)}
                (\s.
                     (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                     {s | s SUBSET
                          1..(dimindex:(?286692->bool)->num) (:?286692)}
                     (\t.
                          ((y':real^(?286692)multivector) $$ s *
                           (y:real^(?286692)multivector) $$ t *
                           mult s t) %
                          (mbasis:(num->bool)->real^(?286692)multivector)
                          (op s t)))) /\
           (forall c (x:real^(?286692)multivector).
                (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                {s | s SUBSET
                     1..(dimindex:(?286692->bool)->num) (:?286692)}
                (\s.
                     (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                     {s | s SUBSET
                          1..(dimindex:(?286692->bool)->num) (:?286692)}
                     (\t.
                          ((c % (x:real^(?286692)multivector)) $$ s *
                           (y:real^(?286692)multivector) $$ t *
                           mult s t) %
                          (mbasis:(num->bool)->real^(?286692)multivector)
                          (op s t))) =
                c %
                (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                {s | s SUBSET
                     1..(dimindex:(?286692->bool)->num) (:?286692)}
                (\s.
                     (vsum:((num->bool)->bool)->((num->bool)->real^(?286692)multivector)->real^(?286692)multivector)
                     {s | s SUBSET
                          1..(dimindex:(?286692->bool)->num) (:?286692)}
                     (\t.
                          ((x:real^(?286692)multivector) $$ s *
                           (y:real^(?286692)multivector) $$ t *
                           mult s t) %
                          (mbasis:(num->bool)->real^(?286692)multivector)
                          (op s t))))) [sufficient] by SIMP_TAC [GSYM VSUM_LMUL; MULTIVECTOR_MUL_COMPONENT], sufficient2;
qed by REWRITE_TAC [bilinear; linear; Product_DEF], sufficient;
|miz}));;

let PRODUCT_LADD = (Miz3_inline.theorem "@binding:Multivariate/clifford.ml:392:4:PRODUCT_LADD:0" {miz|parameter mult be (num->bool)->(num->bool)->real;
parameter op be (num->bool)->(num->bool)->num->bool;
(!(x :real^(?286692)multivector).
 !y z.
     Product mult op (vector_add x y) z =
     vector_add (Product mult op x z) (Product mult op y z)) [1] by exec_tactic "MIZ3_HOL_RULE ((MATCH_MP BILINEAR_LADD) (SPEC_ALL BILINEAR_PRODUCT))";
|miz});;
let PRODUCT_RADD = (Miz3_inline.theorem "@binding:Multivariate/clifford.ml:393:4:PRODUCT_RADD:0" {miz|parameter mult be (num->bool)->(num->bool)->real;
parameter op be (num->bool)->(num->bool)->num->bool;
(!(x :real^(?286692)multivector).
 !y z.
     Product mult op x (vector_add y z) =
     vector_add (Product mult op x y) (Product mult op x z)) [1] by exec_tactic "MIZ3_HOL_RULE ((MATCH_MP BILINEAR_RADD) (SPEC_ALL BILINEAR_PRODUCT))";
|miz});;
let PRODUCT_LMUL = (Miz3_inline.theorem "@binding:Multivariate/clifford.ml:394:4:PRODUCT_LMUL:0" {miz|parameter mult be (num->bool)->(num->bool)->real;
parameter op be (num->bool)->(num->bool)->num->bool;
!c (x :real^(?286692)multivector) y.
    Product mult op (c % (x :real^(?286692)multivector)) y =
    c % Product mult op (x :real^(?286692)multivector) y [1] by exec_tactic "MIZ3_HOL_RULE ((MATCH_MP BILINEAR_LMUL) (SPEC_ALL BILINEAR_PRODUCT))";
|miz});;
let PRODUCT_RMUL = (Miz3_inline.theorem "@binding:Multivariate/clifford.ml:395:4:PRODUCT_RMUL:0" {miz|parameter mult be (num->bool)->(num->bool)->real;
parameter op be (num->bool)->(num->bool)->num->bool;
!c (x :real^(?286692)multivector) y.
    Product mult op (x :real^(?286692)multivector) (c % y) =
    c % Product mult op (x :real^(?286692)multivector) y [1] by exec_tactic "MIZ3_HOL_RULE ((MATCH_MP BILINEAR_RMUL) (SPEC_ALL BILINEAR_PRODUCT))";
|miz});;
let PRODUCT_LNEG = (Miz3_inline.theorem "@binding:Multivariate/clifford.ml:396:4:PRODUCT_LNEG:0" {miz|parameter mult be (num->bool)->(num->bool)->real;
parameter op be (num->bool)->(num->bool)->num->bool;
(!(x :real^(?286692)multivector).
 !y.
     Product mult op (vector_neg x) y =
     vector_neg (Product mult op x y)) [1] by exec_tactic "MIZ3_HOL_RULE ((MATCH_MP BILINEAR_LNEG) (SPEC_ALL BILINEAR_PRODUCT))";
|miz});;
let PRODUCT_RNEG = (Miz3_inline.theorem "@binding:Multivariate/clifford.ml:397:4:PRODUCT_RNEG:0" {miz|parameter mult be (num->bool)->(num->bool)->real;
parameter op be (num->bool)->(num->bool)->num->bool;
(!(x :real^(?286692)multivector).
 !y.
     Product mult op x (vector_neg y) =
     vector_neg (Product mult op x y)) [1] by exec_tactic "MIZ3_HOL_RULE ((MATCH_MP BILINEAR_RNEG) (SPEC_ALL BILINEAR_PRODUCT))";
|miz});;
let PRODUCT_LZERO = (Miz3_inline.theorem "@binding:Multivariate/clifford.ml:398:4:PRODUCT_LZERO:0" {miz|parameter mult be (num->bool)->(num->bool)->real;
parameter op be (num->bool)->(num->bool)->num->bool;
(!(x :real^(?286692)multivector). Product mult op (vec 0) x = vec 0) [1] by exec_tactic "MIZ3_HOL_RULE ((MATCH_MP BILINEAR_LZERO) (SPEC_ALL BILINEAR_PRODUCT))";
|miz});;
let PRODUCT_RZERO = (Miz3_inline.theorem "@binding:Multivariate/clifford.ml:399:4:PRODUCT_RZERO:0" {miz|parameter mult be (num->bool)->(num->bool)->real;
parameter op be (num->bool)->(num->bool)->num->bool;
(!(x :real^(?286692)multivector). Product mult op x (vec 0) = vec 0) [1] by exec_tactic "MIZ3_HOL_RULE ((MATCH_MP BILINEAR_RZERO) (SPEC_ALL BILINEAR_PRODUCT))";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Under suitable conditions, it's also associative.                         *)
(* ------------------------------------------------------------------------- *)

let PRODUCT_ASSOCIATIVE = Miz3_inline.prove
 (`!op mult. (!s t. s SUBSET 1..dimindex(:N) /\ t SUBSET 1..dimindex(:N)
                    ==> (op s t) SUBSET 1..dimindex(:N)) /\
             (!s t u. op s (op t u) = op (op s t) u) /\
             (!s t u. mult t u * mult s (op t u) = mult s t * mult (op s t) u)
             ==> !x y z:real^(N)multivector.
                        Product mult op x (Product mult op y z) =
                        Product mult op (Product mult op x y) z`,
  ("@binding:Multivariate/clifford.ml:405:4:PRODUCT_ASSOCIATIVE:0", {miz|!op mult. ((forall s t.
     s SUBSET 1..dimindex (:N) /\ t SUBSET 1..dimindex (:N)
     ==> op s t SUBSET 1..dimindex (:N)) /\
(forall s t u. op s (op t u) = op (op s t) u) /\
(forall s t u. mult t u * mult s (op t u) = mult s t * mult (op s t) u)
==> (forall (x :real^(N)multivector) y z.
         Product mult op (x :real^(N)multivector) (Product mult op y z) =
         Product mult op (Product mult op (x :real^(N)multivector) y) z))
proof
  (((!) :(((num->bool)->(num->bool)->num->bool)->bool)->bool)
   (\(op :(num->bool)->(num->bool)->num->bool).
    (((!) :(((num->bool)->(num->bool)->real)->bool)->bool)
     (\(mult :(num->bool)->(num->bool)->real).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((!) :((num->bool)->bool)->bool)
           (\(s :num->bool).
            (((!) :((num->bool)->bool)->bool)
             (\(t :num->bool).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((SUBSET) :(num->bool)->(num->bool)->bool)
                    (s :num->bool))
                   ((((..) :num->num->num->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                 ((((SUBSET) :(num->bool)->(num->bool)->bool)
                   (t :num->bool))
                  ((((..) :num->num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   ((dimindex :(N->bool)->num) (UNIV :N->bool))))))
               ((((SUBSET) :(num->bool)->(num->bool)->bool)
                 (((op :(num->bool)->(num->bool)->num->bool)
                   (s :num->bool)) (t :num->bool)))
                ((((..) :num->num->num->bool)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                 ((dimindex :(N->bool)->num) (UNIV :N->bool))))))))))
         ((((/\) :bool->bool->bool)
           (((!) :((num->bool)->bool)->bool)
            (\(s :num->bool).
             (((!) :((num->bool)->bool)->bool)
              (\(t :num->bool).
               (((!) :((num->bool)->bool)->bool)
                (\(u :num->bool).
                 ((((=) :(num->bool)->(num->bool)->bool)
                   (((op :(num->bool)->(num->bool)->num->bool)
                     (s :num->bool))
                    (((op :(num->bool)->(num->bool)->num->bool)
                      (t :num->bool)) (u :num->bool))))
                  (((op :(num->bool)->(num->bool)->num->bool)
                    (((op :(num->bool)->(num->bool)->num->bool)
                      (s :num->bool)) (t :num->bool))) (u :num->bool))))))))))
          (((!) :((num->bool)->bool)->bool)
           (\(s :num->bool).
            (((!) :((num->bool)->bool)->bool)
             (\(t :num->bool).
              (((!) :((num->bool)->bool)->bool)
               (\(u :num->bool).
                ((((=) :real->real->bool)
                  (((real_mul :real->real->real)
                    (((mult :(num->bool)->(num->bool)->real)
                      (t :num->bool)) (u :num->bool)))
                   (((mult :(num->bool)->(num->bool)->real)
                     (s :num->bool))
                    (((op :(num->bool)->(num->bool)->num->bool)
                      (t :num->bool)) (u :num->bool)))))
                 (((real_mul :real->real->real)
                   (((mult :(num->bool)->(num->bool)->real)
                     (s :num->bool)) (t :num->bool)))
                  (((mult :(num->bool)->(num->bool)->real)
                    (((op :(num->bool)->(num->bool)->num->bool)
                      (s :num->bool)) (t :num->bool))) (u :num->bool)))))))))))))
       (((!) :(real^(N)multivector->bool)->bool)
        (\(x :real^(N)multivector).
         (((!) :(real^(N)multivector->bool)->bool)
          (\(y :real^(N)multivector).
           (((!) :(real^(N)multivector->bool)->bool)
            (\(z :real^(N)multivector).
             ((((=) :real^(N)multivector->real^(N)multivector->bool)
               (((vsum :((num->bool)->bool)->((num->bool)->real^(N)multivector)->real^(N)multivector)
                 ((GSPEC :((num->bool)->bool)->(num->bool)->bool)
                  (\(v :num->bool).
                   (((?) :((num->bool)->bool)->bool)
                    (\(s :num->bool).
                     ((((SETSPEC :(num->bool)->bool->(num->bool)->bool)
                        (v :num->bool))
                       ((((SUBSET) :(num->bool)->(num->bool)->bool)
                         (s :num->bool))
                        ((((..) :num->num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num))))
                         ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                      (s :num->bool)))))))
                (\(s :num->bool).
                 (((vsum :((num->bool)->bool)->((num->bool)->real^(N)multivector)->real^(N)multivector)
                   ((GSPEC :((num->bool)->bool)->(num->bool)->bool)
                    (\(v :num->bool).
                     (((?) :((num->bool)->bool)->bool)
                      (\(s :num->bool).
                       ((((SETSPEC :(num->bool)->bool->(num->bool)->bool)
                          (v :num->bool))
                         ((((SUBSET) :(num->bool)->(num->bool)->bool)
                           (s :num->bool))
                          ((((..) :num->num->num->bool)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num))))
                           ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                        (s :num->bool)))))))
                  (\(t :num->bool).
                   ((((%) :real->real^(N)multivector->real^(N)multivector)
                     (((real_mul :real->real->real)
                       (((($$) :real^(N)multivector->(num->bool)->real)
                         (x :real^(N)multivector)) (s :num->bool)))
                      (((real_mul :real->real->real)
                        (((($$) :real^(N)multivector->(num->bool)->real)
                          (((vsum :((num->bool)->bool)->((num->bool)->real^(N)multivector)->real^(N)multivector)
                            ((GSPEC :((num->bool)->bool)->(num->bool)->bool)
                             (\(v :num->bool).
                              (((?) :((num->bool)->bool)->bool)
                               (\(s :num->bool).
                                ((((SETSPEC :(num->bool)->bool->(num->bool)->bool)
                                   (v :num->bool))
                                  ((((SUBSET) :(num->bool)->(num->bool)->bool)
                                    (s :num->bool))
                                   ((((..) :num->num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))
                                    ((dimindex :(N->bool)->num)
                                     (UNIV :N->bool))))) (s :num->bool)))))))
                           (\(s :num->bool).
                            (((vsum :((num->bool)->bool)->((num->bool)->real^(N)multivector)->real^(N)multivector)
                              ((GSPEC :((num->bool)->bool)->(num->bool)->bool)
                               (\(v :num->bool).
                                (((?) :((num->bool)->bool)->bool)
                                 (\(s :num->bool).
                                  ((((SETSPEC :(num->bool)->bool->(num->bool)->bool)
                                     (v :num->bool))
                                    ((((SUBSET) :(num->bool)->(num->bool)->bool)
                                      (s :num->bool))
                                     ((((..) :num->num->num->bool)
                                       ((NUMERAL :num->num)
                                        ((BIT1 :num->num) (_0 :num))))
                                      ((dimindex :(N->bool)->num)
                                       (UNIV :N->bool)))))
                                   (s :num->bool)))))))
                             (\(t :num->bool).
                              ((((%) :real->real^(N)multivector->real^(N)multivector)
                                (((real_mul :real->real->real)
                                  (((($$) :real^(N)multivector->(num->bool)->real)
                                    (y :real^(N)multivector))
                                   (s :num->bool)))
                                 (((real_mul :real->real->real)
                                   (((($$) :real^(N)multivector->(num->bool)->real)
                                     (z :real^(N)multivector))
                                    (t :num->bool)))
                                  (((mult :(num->bool)->(num->bool)->real)
                                    (s :num->bool)) (t :num->bool)))))
                               ((mbasis :(num->bool)->real^(N)multivector)
                                (((op :(num->bool)->(num->bool)->num->bool)
                                  (s :num->bool)) (t :num->bool)))))))))
                         (t :num->bool)))
                       (((mult :(num->bool)->(num->bool)->real)
                         (s :num->bool)) (t :num->bool)))))
                    ((mbasis :(num->bool)->real^(N)multivector)
                     (((op :(num->bool)->(num->bool)->num->bool)
                       (s :num->bool)) (t :num->bool)))))))))
              (((vsum :((num->bool)->bool)->((num->bool)->real^(N)multivector)->real^(N)multivector)
                ((GSPEC :((num->bool)->bool)->(num->bool)->bool)
                 (\(v :num->bool).
                  (((?) :((num->bool)->bool)->bool)
                   (\(s :num->bool).
                    ((((SETSPEC :(num->bool)->bool->(num->bool)->bool)
                       (v :num->bool))
                      ((((SUBSET) :(num->bool)->(num->bool)->bool)
                        (s :num->bool))
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num))))
                        ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                     (s :num->bool)))))))
               (\(s :num->bool).
                (((vsum :((num->bool)->bool)->((num->bool)->real^(N)multivector)->real^(N)multivector)
                  ((GSPEC :((num->bool)->bool)->(num->bool)->bool)
                   (\(v :num->bool).
                    (((?) :((num->bool)->bool)->bool)
                     (\(s :num->bool).
                      ((((SETSPEC :(num->bool)->bool->(num->bool)->bool)
                         (v :num->bool))
                        ((((SUBSET) :(num->bool)->(num->bool)->bool)
                          (s :num->bool))
                         ((((..) :num->num->num->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num))))
                          ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                       (s :num->bool)))))))
                 (\(t :num->bool).
                  ((((%) :real->real^(N)multivector->real^(N)multivector)
                    (((real_mul :real->real->real)
                      (((($$) :real^(N)multivector->(num->bool)->real)
                        (((vsum :((num->bool)->bool)->((num->bool)->real^(N)multivector)->real^(N)multivector)
                          ((GSPEC :((num->bool)->bool)->(num->bool)->bool)
                           (\(v :num->bool).
                            (((?) :((num->bool)->bool)->bool)
                             (\(s :num->bool).
                              ((((SETSPEC :(num->bool)->bool->(num->bool)->bool)
                                 (v :num->bool))
                                ((((SUBSET) :(num->bool)->(num->bool)->bool)
                                  (s :num->bool))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  ((dimindex :(N->bool)->num)
                                   (UNIV :N->bool))))) (s :num->bool)))))))
                         (\(s :num->bool).
                          (((vsum :((num->bool)->bool)->((num->bool)->real^(N)multivector)->real^(N)multivector)
                            ((GSPEC :((num->bool)->bool)->(num->bool)->bool)
                             (\(v :num->bool).
                              (((?) :((num->bool)->bool)->bool)
                               (\(s :num->bool).
                                ((((SETSPEC :(num->bool)->bool->(num->bool)->bool)
                                   (v :num->bool))
                                  ((((SUBSET) :(num->bool)->(num->bool)->bool)
                                    (s :num->bool))
                                   ((((..) :num->num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))
                                    ((dimindex :(N->bool)->num)
                                     (UNIV :N->bool))))) (s :num->bool)))))))
                           (\(t :num->bool).
                            ((((%) :real->real^(N)multivector->real^(N)multivector)
                              (((real_mul :real->real->real)
                                (((($$) :real^(N)multivector->(num->bool)->real)
                                  (x :real^(N)multivector))
                                 (s :num->bool)))
                               (((real_mul :real->real->real)
                                 (((($$) :real^(N)multivector->(num->bool)->real)
                                   (y :real^(N)multivector))
                                  (t :num->bool)))
                                (((mult :(num->bool)->(num->bool)->real)
                                  (s :num->bool)) (t :num->bool)))))
                             ((mbasis :(num->bool)->real^(N)multivector)
                              (((op :(num->bool)->(num->bool)->num->bool)
                                (s :num->bool)) (t :num->bool)))))))))
                       (s :num->bool)))
                     (((real_mul :real->real->real)
                       (((($$) :real^(N)multivector->(num->bool)->real)
                         (z :real^(N)multivector)) (t :num->bool)))
                      (((mult :(num->bool)->(num->bool)->real)
                        (s :num->bool)) (t :num->bool)))))
                   ((mbasis :(num->bool)->real^(N)multivector)
                    (((op :(num->bool)->(num->bool)->num->bool)
                      (s :num->bool)) (t :num->bool)))))))))))))))))))) [sufficient]
  proof
    let op be (num->bool)->(num->bool)->num->bool;
    let mult be (num->bool)->(num->bool)->real;
    assume (forall s t.
         s SUBSET 1..dimindex (:N) /\ t SUBSET 1..dimindex (:N)
         ==> op s t SUBSET 1..dimindex (:N)) /\
    (forall s t u. op s (op t u) = op (op s t) u) /\
    (forall s t u. mult t u * mult s (op t u) = mult s t * mult (op s t) u) [hyp];
    let x y z be real^(N)multivector;
    now [sufficient4]
      let r be num->bool;
      thus r SUBSET 1..dimindex (:N)
      ==> sum {s | s SUBSET 1..dimindex (:N)}
          (\x'.
               sum {s | s SUBSET 1..dimindex (:N)}
               (\x''.
                    sum {s | s SUBSET 1..dimindex (:N)}
                    (\x'''.
                         sum {s | s SUBSET 1..dimindex (:N)}
                         (\x''''.
                              (x $$ x' *
                               ((y $$ x''' * z $$ x'''' * mult x''' x'''') *
                                (if x'' = op x''' x'''' then &1 else &0)) *
                               mult x' x'') *
                              (if r = op x' x'' then &1 else &0))))) =
          sum {s | s SUBSET 1..dimindex (:N)}
          (\x'.
               sum {s | s SUBSET 1..dimindex (:N)}
               (\x''.
                    sum {s | s SUBSET 1..dimindex (:N)}
                    (\x'''.
                         sum {s | s SUBSET 1..dimindex (:N)}
                         (\x''''.
                              (((x $$ x''' * y $$ x'''' * mult x''' x'''') *
                                (if x' = op x''' x'''' then &1 else &0)) *
                               z $$ x'' *
                               mult x' x'') *
                              (if r = op x' x'' then &1 else &0)))))
      proof
        assume r SUBSET 1..dimindex (:N) [hyp2];
        now [sufficient5]
          let s be num->bool;
          assume s SUBSET 1..dimindex (:N) [hyp3];
          thus sum {s | s SUBSET 1..dimindex (:N)}
          (\x'.
               sum {s | s SUBSET 1..dimindex (:N)}
               (\x''.
                    sum {s | s SUBSET 1..dimindex (:N)}
                    (\x'''.
                         (x $$ s *
                          ((y $$ x'' * z $$ x''' * mult x'' x''') *
                           (if x' = op x'' x''' then &1 else &0)) *
                          mult s x') *
                         (if r = op s x' then &1 else &0)))) =
          sum {s | s SUBSET 1..dimindex (:N)}
          (\x'.
               sum {s | s SUBSET 1..dimindex (:N)}
               (\x''.
                    sum {s | s SUBSET 1..dimindex (:N)}
                    (\x'''.
                         (((x $$ s * y $$ x''' * mult s x''') *
                           (if x' = op s x''' then &1 else &0)) *
                          z $$ x'' *
                          mult x' x'') *
                         (if r = op x' x'' then &1 else &0))))
          proof
            now [sufficient7]
              let t be num->bool;
              assume t SUBSET 1..dimindex (:N) [hyp4];
              thus sum {s | s SUBSET 1..dimindex (:N)}
              (\x'.
                   sum {s | s SUBSET 1..dimindex (:N)}
                   (\x'''.
                        (x $$ s *
                         ((y $$ t * z $$ x''' * mult t x''') *
                          (if x' = op t x''' then &1 else &0)) *
                         mult s x') *
                        (if r = op s x' then &1 else &0))) =
              sum {s | s SUBSET 1..dimindex (:N)}
              (\x'.
                   sum {s | s SUBSET 1..dimindex (:N)}
                   (\x''.
                        (((x $$ s * y $$ t * mult s t) *
                          (if x' = op s t then &1 else &0)) *
                         z $$ x'' *
                         mult x' x'') *
                        (if r = op x' x'' then &1 else &0)))
              proof
                now [sufficient9]
                  let u be num->bool;
                  assume u SUBSET 1..dimindex (:N) [hyp5];
                  thus sum {s | s SUBSET 1..dimindex (:N)}
                  (\x'.
                       (x $$ s *
                        ((y $$ t * z $$ u * mult t u) * (if x' = op t u then &1 else &0)) *
                        mult s x') *
                       (if r = op s x' then &1 else &0)) =
                  sum {s | s SUBSET 1..dimindex (:N)}
                  (\x'.
                       (((x $$ s * y $$ t * mult s t) * (if x' = op s t then &1 else &0)) *
                        z $$ u *
                        mult x' u) *
                       (if r = op x' u then &1 else &0))
                  proof
                    (if r = op (op s t) u
                     then x $$ s * y $$ t * z $$ u * mult t u * &1 * mult s (op t u) * &1
                     else &0) =
                    (if r = op (op s t) u
                     then x $$ s * y $$ t * mult s t * &1 * z $$ u * mult (op s t) u * &1
                     else &0) [sufficient12]
                    proof
                      cases;
                      suppose r = op (op s t) u [case_hyp];
                        x $$ s * y $$ t * z $$ u * mult s t * mult (op s t) u =
                        x $$ s * y $$ t * mult s t * z $$ u * mult (op s t) u [sufficient13] by REWRITE_TAC [REAL_MUL_AC];
                        x $$ s * y $$ t * z $$ u * mult t u * &1 * mult s (op t u) * &1 =
                        (if true
                         then x $$ s * y $$ t * mult s t * &1 * z $$ u * mult (op s t) u * &1
                         else &0) [reduced] by ASM_REWRITE_TAC [REAL_MUL_LID; REAL_MUL_RID], hyp, hyp2, hyp3, hyp4, hyp5, case_hyp, sufficient13;
                      qed by REWRITE_TAC, case_hyp, reduced;
                      suppose ~(r = op (op s t) u) [case_hyp2];
                      qed by REWRITE_TAC, case_hyp2;
                    end;
                    (if op t u IN {s | s SUBSET 1..dimindex (:N)}
                     then if r = op s (op t u)
                          then x $$ s *
                               y $$ t *
                               z $$ u *
                               mult t u *
                               &1 *
                               mult s (op t u) *
                               &1
                          else &0
                     else &0) =
                    (if op s t IN {s | s SUBSET 1..dimindex (:N)}
                     then if r = op (op s t) u
                          then x $$ s *
                               y $$ t *
                               mult s t *
                               &1 *
                               z $$ u *
                               mult (op s t) u *
                               &1
                          else &0
                     else &0) [sufficient11] by ASM_SIMP_TAC [IN_ELIM_THM], hyp, hyp2, hyp3, hyp4, hyp5, sufficient12;
                    sum {s | s SUBSET 1..dimindex (:N)}
                    (\x'.
                         if x' = op t u
                         then if r = op s x'
                              then x $$ s *
                                   y $$ t *
                                   z $$ u *
                                   mult t u *
                                   &1 *
                                   mult s x' *
                                   &1
                              else &0
                         else &0) =
                    sum {s | s SUBSET 1..dimindex (:N)}
                    (\x'.
                         if x' = op s t
                         then if r = op x' u
                              then x $$ s *
                                   y $$ t *
                                   mult s t *
                                   &1 *
                                   z $$ u *
                                   mult x' u *
                                   &1
                              else &0
                         else &0) [sufficient10] by SIMP_TAC [SUM_DELTA], hyp, hyp2, hyp3, hyp4, hyp5, sufficient11;
                  qed by REWRITE_TAC
                    [GSYM REAL_MUL_ASSOC;
                    REAL_ARITH
                      `(if p then a else &0) * b = if p then a * b else &0`;
                    REAL_ARITH
                      `a * (if p then b else &0) = if p then a * b else &0`], sufficient10;
                end;
                sum {s | s SUBSET 1..dimindex (:N)}
                (\x'.
                     sum {s | s SUBSET 1..dimindex (:N)}
                     (\x'''.
                          (x $$ s *
                           ((y $$ t * z $$ x''' * mult t x''') *
                            (if x' = op t x''' then &1 else &0)) *
                           mult s x') *
                          (if r = op s x' then &1 else &0))) =
                sum {s | s SUBSET 1..dimindex (:N)}
                (\j.
                     sum {s | s SUBSET 1..dimindex (:N)}
                     (\x'.
                          (((x $$ s * y $$ t * mult s t) *
                            (if x' = op s t then &1 else &0)) *
                           z $$ j *
                           mult x' j) *
                          (if r = op x' j then &1 else &0))) [sufficient8] by exec_tactic "let SUM_SWAP_POWERSET =\n  SIMP_RULE [FINITE_POWERSET; FINITE_NUMSEG]\n    (repeat (SPEC (parse_term \"{s | s SUBSET 1..dimindex(:N)}\"))\n       (ISPEC (parse_term \"f:(num->bool)->(num->bool)->real\") SUM_SWAP)) in\nlet SWAP_TAC cnv n =\n  then_\n    (GEN_REWRITE_TAC ((o) cnv (funpow n BINDER_CONV)) [SUM_SWAP_POWERSET])\n    (REWRITE_TAC []) in\nlet SWAPS_TAC cnv ns x =\n  then_\n    (then_\n       (then_ (then_ (MAP_EVERY (SWAP_TAC cnv) ns) (MATCH_MP_TAC SUM_EQ))\n          (X_GEN_TAC x)) (REWRITE_TAC [IN_ELIM_THM])) STRIP_TAC in\nSWAPS_TAC LAND_CONV [0] (parse_term \"u:num->bool\")", hyp, hyp2, hyp3, hyp4, sufficient9;
              qed by exec_tactic "let SUM_SWAP_POWERSET =\n  SIMP_RULE [FINITE_POWERSET; FINITE_NUMSEG]\n    (repeat (SPEC (parse_term \"{s | s SUBSET 1..dimindex(:N)}\"))\n       (ISPEC (parse_term \"f:(num->bool)->(num->bool)->real\") SUM_SWAP)) in\nlet SWAP_TAC cnv n =\n  then_\n    (GEN_REWRITE_TAC ((o) cnv (funpow n BINDER_CONV)) [SUM_SWAP_POWERSET])\n    (REWRITE_TAC []) in\nSWAP_TAC RAND_CONV 0", hyp, hyp2, hyp3, hyp4, sufficient8;
            end;
            sum {s | s SUBSET 1..dimindex (:N)}
            (\j.
                 sum {s | s SUBSET 1..dimindex (:N)}
                 (\x'.
                      sum {s | s SUBSET 1..dimindex (:N)}
                      (\x'''.
                           (x $$ s *
                            ((y $$ j * z $$ x''' * mult j x''') *
                             (if x' = op j x''' then &1 else &0)) *
                            mult s x') *
                           (if r = op s x' then &1 else &0)))) =
            sum {s | s SUBSET 1..dimindex (:N)}
            (\x'.
                 sum {s | s SUBSET 1..dimindex (:N)}
                 (\x''.
                      sum {s | s SUBSET 1..dimindex (:N)}
                      (\x'''.
                           (((x $$ s * y $$ x''' * mult s x''') *
                             (if x' = op s x''' then &1 else &0)) *
                            z $$ x'' *
                            mult x' x'') *
                           (if r = op x' x'' then &1 else &0)))) [sufficient6] by exec_tactic "let SUM_SWAP_POWERSET =\n  SIMP_RULE [FINITE_POWERSET; FINITE_NUMSEG]\n    (repeat (SPEC (parse_term \"{s | s SUBSET 1..dimindex(:N)}\"))\n       (ISPEC (parse_term \"f:(num->bool)->(num->bool)->real\") SUM_SWAP)) in\nlet SWAP_TAC cnv n =\n  then_\n    (GEN_REWRITE_TAC ((o) cnv (funpow n BINDER_CONV)) [SUM_SWAP_POWERSET])\n    (REWRITE_TAC []) in\nlet SWAPS_TAC cnv ns x =\n  then_\n    (then_\n       (then_ (then_ (MAP_EVERY (SWAP_TAC cnv) ns) (MATCH_MP_TAC SUM_EQ))\n          (X_GEN_TAC x)) (REWRITE_TAC [IN_ELIM_THM])) STRIP_TAC in\nSWAPS_TAC RAND_CONV [1; 0] (parse_term \"t:num->bool\")", hyp, hyp2, hyp3, sufficient7;
          qed by exec_tactic "let SUM_SWAP_POWERSET =\n  SIMP_RULE [FINITE_POWERSET; FINITE_NUMSEG]\n    (repeat (SPEC (parse_term \"{s | s SUBSET 1..dimindex(:N)}\"))\n       (ISPEC (parse_term \"f:(num->bool)->(num->bool)->real\") SUM_SWAP)) in\nlet SWAP_TAC cnv n =\n  then_\n    (GEN_REWRITE_TAC ((o) cnv (funpow n BINDER_CONV)) [SUM_SWAP_POWERSET])\n    (REWRITE_TAC []) in\nSWAP_TAC LAND_CONV 0", hyp, hyp2, hyp3, sufficient6;
        end;
      qed by exec_tactic "let SUM_SWAP_POWERSET =\n  SIMP_RULE [FINITE_POWERSET; FINITE_NUMSEG]\n    (repeat (SPEC (parse_term \"{s | s SUBSET 1..dimindex(:N)}\"))\n       (ISPEC (parse_term \"f:(num->bool)->(num->bool)->real\") SUM_SWAP)) in\nlet SWAP_TAC cnv n =\n  then_\n    (GEN_REWRITE_TAC ((o) cnv (funpow n BINDER_CONV)) [SUM_SWAP_POWERSET])\n    (REWRITE_TAC []) in\nlet SWAPS_TAC cnv ns x =\n  then_\n    (then_\n       (then_ (then_ (MAP_EVERY (SWAP_TAC cnv) ns) (MATCH_MP_TAC SUM_EQ))\n          (X_GEN_TAC x)) (REWRITE_TAC [IN_ELIM_THM])) STRIP_TAC in\nSWAPS_TAC RAND_CONV [1; 0] (parse_term \"s:num->bool\")", hyp, hyp2, sufficient5;
    end;
    forall s.
        s SUBSET 1..dimindex (:N)
        ==> sum {s | s SUBSET 1..dimindex (:N)}
            (\x'.
                 sum {s | s SUBSET 1..dimindex (:N)}
                 (\x''.
                      sum {s | s SUBSET 1..dimindex (:N)}
                      (\x'''.
                           sum {s | s SUBSET 1..dimindex (:N)}
                           (\x''''.
                                (x $$ x' *
                                 ((y $$ x''' *
                                   z $$ x'''' *
                                   mult x''' x'''') *
                                  (if x'' = op x''' x'''' then &1 else &0)) *
                                 mult x' x'') *
                                (if s = op x' x'' then &1 else &0))))) =
            sum {s | s SUBSET 1..dimindex (:N)}
            (\x'.
                 sum {s | s SUBSET 1..dimindex (:N)}
                 (\x''.
                      sum {s | s SUBSET 1..dimindex (:N)}
                      (\x'''.
                           sum {s | s SUBSET 1..dimindex (:N)}
                           (\x''''.
                                (((x $$ x''' *
                                   y $$ x'''' *
                                   mult x''' x'''') *
                                  (if x' = op x''' x'''' then &1 else &0)) *
                                 z $$ x'' *
                                 mult x' x'') *
                                (if s = op x' x'' then &1 else &0))))) [sufficient3] by X_GEN_TAC `r:num->bool`, hyp, sufficient4;
    forall s.
        s SUBSET 1..dimindex (:N)
        ==> sum {s | s SUBSET 1..dimindex (:N)}
            (\x'.
                 sum {s | s SUBSET 1..dimindex (:N)}
                 (\x''.
                      (x $$ x' *
                       sum {s | s SUBSET 1..dimindex (:N)}
                       (\x.
                            sum {s | s SUBSET 1..dimindex (:N)}
                            (\x'''.
                                 (y $$ x * z $$ x''' * mult x x''') *
                                 (if x'' = op x x''' then &1 else &0))) *
                       mult x' x'') *
                      (if s = op x' x'' then &1 else &0))) =
            sum {s | s SUBSET 1..dimindex (:N)}
            (\x'.
                 sum {s | s SUBSET 1..dimindex (:N)}
                 (\x''.
                      (sum {s | s SUBSET 1..dimindex (:N)}
                       (\x''.
                            sum {s | s SUBSET 1..dimindex (:N)}
                            (\x'''.
                                 (x $$ x'' * y $$ x''' * mult x'' x''') *
                                 (if x' = op x'' x''' then &1 else &0))) *
                       z $$ x'' *
                       mult x' x'') *
                      (if s = op x' x'' then &1 else &0))) [sufficient2] by SIMP_TAC [GSYM SUM_LMUL; GSYM SUM_RMUL], hyp, sufficient3;
  qed by SIMP_TAC
    [MULTIVECTOR_EQ;
    MULTIVECTOR_VSUM_COMPONENT;
    MBASIS_COMPONENT;
    MULTIVECTOR_MUL_COMPONENT], hyp, sufficient2;
qed by REWRITE_TAC [Product_DEF], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Geometric product.                                                        *)
(* ------------------------------------------------------------------------- *)

overload_interface
 ("*",
  `geom_mul:real^(N)multivector->real^(N)multivector->real^(N)multivector`);;

let geom_mul = new_definition
 `(x:real^(N)multivector) * y =
        Product (\s t. --(&1) pow CARD {i,j | i IN 1..dimindex(:N) /\
                                              j IN 1..dimindex(:N) /\
                                              i IN s /\ j IN t /\ i > j})
                (\s t. (s DIFF t) UNION (t DIFF s))
                x y`;;

let BILINEAR_GEOM = Miz3_inline.prove
 (`bilinear(geom_mul)`,
  ("@binding:Multivariate/clifford.ml:454:4:BILINEAR_GEOM:0", {miz|(bilinear :(real^(?287006)multivector->real^(?287006)multivector->real^(?287006)multivector)->bool)
(*) by (REWRITE_TAC [REWRITE_RULE [GSYM FUN_EQ_THM; ETA_AX] geom_mul] THEN MATCH_ACCEPT_TAC BILINEAR_PRODUCT);
|miz}));;

let GEOM_LADD = (Miz3_inline.theorem "@binding:Multivariate/clifford.ml:459:4:GEOM_LADD:0" {miz|(!(x :real^(?287006)multivector).
 !y z.
     geom_mul (vector_add x y) z =
     vector_add (geom_mul x z) (geom_mul y z)) [1] by exec_tactic "MIZ3_HOL_RULE ((MATCH_MP BILINEAR_LADD) (SPEC_ALL BILINEAR_GEOM))";
|miz});;
let GEOM_RADD = (Miz3_inline.theorem "@binding:Multivariate/clifford.ml:460:4:GEOM_RADD:0" {miz|(!(x :real^(?287006)multivector).
 !y z.
     geom_mul x (vector_add y z) =
     vector_add (geom_mul x y) (geom_mul x z)) [1] by exec_tactic "MIZ3_HOL_RULE ((MATCH_MP BILINEAR_RADD) (SPEC_ALL BILINEAR_GEOM))";
|miz});;
let GEOM_LMUL = (Miz3_inline.theorem "@binding:Multivariate/clifford.ml:461:4:GEOM_LMUL:0" {miz|!c (x :real^(?287006)multivector) y.
    geom_mul (c % (x :real^(?287006)multivector)) y =
    c % geom_mul (x :real^(?287006)multivector) y [1] by exec_tactic "MIZ3_HOL_RULE ((MATCH_MP BILINEAR_LMUL) (SPEC_ALL BILINEAR_GEOM))";
|miz});;
let GEOM_RMUL = (Miz3_inline.theorem "@binding:Multivariate/clifford.ml:462:4:GEOM_RMUL:0" {miz|!c (x :real^(?287006)multivector) y.
    geom_mul (x :real^(?287006)multivector) (c % y) =
    c % geom_mul (x :real^(?287006)multivector) y [1] by exec_tactic "MIZ3_HOL_RULE ((MATCH_MP BILINEAR_RMUL) (SPEC_ALL BILINEAR_GEOM))";
|miz});;
let GEOM_LNEG = (Miz3_inline.theorem "@binding:Multivariate/clifford.ml:463:4:GEOM_LNEG:0" {miz|(!(x :real^(?287006)multivector).
 !y. geom_mul (vector_neg x) y = vector_neg (geom_mul x y)) [1] by exec_tactic "MIZ3_HOL_RULE ((MATCH_MP BILINEAR_LNEG) (SPEC_ALL BILINEAR_GEOM))";
|miz});;
let GEOM_RNEG = (Miz3_inline.theorem "@binding:Multivariate/clifford.ml:464:4:GEOM_RNEG:0" {miz|(!(x :real^(?287006)multivector).
 !y. geom_mul x (vector_neg y) = vector_neg (geom_mul x y)) [1] by exec_tactic "MIZ3_HOL_RULE ((MATCH_MP BILINEAR_RNEG) (SPEC_ALL BILINEAR_GEOM))";
|miz});;
let GEOM_LZERO = (Miz3_inline.theorem "@binding:Multivariate/clifford.ml:465:4:GEOM_LZERO:0" {miz|(!(x :real^(?287006)multivector). geom_mul (vec 0) x = vec 0) [1] by exec_tactic "MIZ3_HOL_RULE ((MATCH_MP BILINEAR_LZERO) (SPEC_ALL BILINEAR_GEOM))";
|miz});;
let GEOM_RZERO = (Miz3_inline.theorem "@binding:Multivariate/clifford.ml:466:4:GEOM_RZERO:0" {miz|(!(x :real^(?287006)multivector). geom_mul x (vec 0) = vec 0) [1] by exec_tactic "MIZ3_HOL_RULE ((MATCH_MP BILINEAR_RZERO) (SPEC_ALL BILINEAR_GEOM))";
|miz});;

let GEOM_ASSOC = Miz3_inline.prove
 (`!x y z:real^(N)multivector. x * (y * z) = (x * y) * z`,
  ("@binding:Multivariate/clifford.ml:468:4:GEOM_ASSOC:0", {miz|!(x:real^(N)multivector) y z. (x * y * z = (x * y) * z)
proof
  forall s t u.
      (\s t.
           -- &1 pow
           CARD
           {i,j | i IN 1..dimindex (:N) /\
                  j IN 1..dimindex (:N) /\
                  i IN s /\
                  j IN t /\
                  i > j})
      t
      u *
      (\s t.
           -- &1 pow
           CARD
           {i,j | i IN 1..dimindex (:N) /\
                  j IN 1..dimindex (:N) /\
                  i IN s /\
                  j IN t /\
                  i > j})
      s
      ((\s t. s DIFF t UNION t DIFF s) t u) =
      (\s t.
           -- &1 pow
           CARD
           {i,j | i IN 1..dimindex (:N) /\
                  j IN 1..dimindex (:N) /\
                  i IN s /\
                  j IN t /\
                  i > j})
      s
      t *
      (\s t.
           -- &1 pow
           CARD
           {i,j | i IN 1..dimindex (:N) /\
                  j IN 1..dimindex (:N) /\
                  i IN s /\
                  j IN t /\
                  i > j})
      ((\s t. s DIFF t UNION t DIFF s) s t)
      u [sufficient3]
  proof
    let s t u be num->bool;
    ((EVEN
      (CARD
      {i,j | i IN 1..dimindex (:N) /\
             j IN 1..dimindex (:N) /\
             i IN t /\
             j IN u /\
             i > j}) <=>
      EVEN
      (CARD
      {i,j | i IN 1..dimindex (:N) /\
             j IN 1..dimindex (:N) /\
             i IN s /\
             j IN t DIFF u UNION u DIFF t /\
             i > j})) <=>
     EVEN
     (CARD
     {i,j | i IN 1..dimindex (:N) /\
            j IN 1..dimindex (:N) /\
            i IN s /\
            j IN t /\
            i > j}) <=>
     EVEN
     (CARD
     {i,j | i IN 1..dimindex (:N) /\
            j IN 1..dimindex (:N) /\
            i IN s /\
            j IN u /\
            i > j}) <=>
     EVEN
     (CARD
     {i,j | i IN 1..dimindex (:N) /\
            j IN 1..dimindex (:N) /\
            i IN t /\
            j IN u /\
            i > j})) /\
    ((EVEN
      (CARD
      {i,j | i IN 1..dimindex (:N) /\
             j IN 1..dimindex (:N) /\
             i IN s /\
             j IN t /\
             i > j}) <=>
      EVEN
      (CARD
      {i,j | i IN 1..dimindex (:N) /\
             j IN 1..dimindex (:N) /\
             i IN s /\
             j IN u /\
             i > j}) <=>
      EVEN
      (CARD
      {i,j | i IN 1..dimindex (:N) /\
             j IN 1..dimindex (:N) /\
             i IN t /\
             j IN u /\
             i > j})) <=>
     EVEN
     (CARD
     {i,j | i IN 1..dimindex (:N) /\
            j IN 1..dimindex (:N) /\
            i IN s /\
            j IN t /\
            i > j}) <=>
     EVEN
     (CARD
     {i,j | i IN 1..dimindex (:N) /\
            j IN 1..dimindex (:N) /\
            i IN s DIFF t UNION t DIFF s /\
            j IN u /\
            i > j})) [sufficient10]
    proof
      thus (EVEN
       (CARD
       {i,j | i IN 1..dimindex (:N) /\
              j IN 1..dimindex (:N) /\
              i IN t /\
              j IN u /\
              i > j}) <=>
       EVEN
       (CARD
       {i,j | i IN 1..dimindex (:N) /\
              j IN 1..dimindex (:N) /\
              i IN s /\
              j IN t DIFF u UNION u DIFF t /\
              i > j})) <=>
      EVEN
      (CARD
      {i,j | i IN 1..dimindex (:N) /\
             j IN 1..dimindex (:N) /\
             i IN s /\
             j IN t /\
             i > j}) <=>
      EVEN
      (CARD
      {i,j | i IN 1..dimindex (:N) /\
             j IN 1..dimindex (:N) /\
             i IN s /\
             j IN u /\
             i > j}) <=>
      EVEN
      (CARD
      {i,j | i IN 1..dimindex (:N) /\
             j IN 1..dimindex (:N) /\
             i IN t /\
             j IN u /\
             i > j})
      proof
        {i,j | i IN 1..dimindex (:N) /\
               j IN 1..dimindex (:N) /\
               i IN s /\
               j IN t /\
               i > j} DIFF
        {i,j | i IN 1..dimindex (:N) /\
               j IN 1..dimindex (:N) /\
               i IN s /\
               j IN u /\
               i > j} UNION
        {i,j | i IN 1..dimindex (:N) /\
               j IN 1..dimindex (:N) /\
               i IN s /\
               j IN u /\
               i > j} DIFF
        {i,j | i IN 1..dimindex (:N) /\
               j IN 1..dimindex (:N) /\
               i IN s /\
               j IN t /\
               i > j} =
        {i,j | i IN 1..dimindex (:N) /\
               j IN 1..dimindex (:N) /\
               i IN s /\
               j IN t DIFF u UNION u DIFF t /\
               i > j} [sufficient17] by (REWRITE_TAC [EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_UNION; IN_DIFF] THEN CONV_TAC TAUT);
        FINITE
        {i,j | i IN 1..dimindex (:N) /\
               j IN 1..dimindex (:N) /\
               i IN s /\
               j IN t /\
               i > j} /\
        FINITE
        {i,j | i IN 1..dimindex (:N) /\
               j IN 1..dimindex (:N) /\
               i IN s /\
               j IN u /\
               i > j} /\
        {i,j | i IN 1..dimindex (:N) /\
               j IN 1..dimindex (:N) /\
               i IN s /\
               j IN t /\
               i > j} DIFF
        {i,j | i IN 1..dimindex (:N) /\
               j IN 1..dimindex (:N) /\
               i IN s /\
               j IN u /\
               i > j} UNION
        {i,j | i IN 1..dimindex (:N) /\
               j IN 1..dimindex (:N) /\
               i IN s /\
               j IN u /\
               i > j} DIFF
        {i,j | i IN 1..dimindex (:N) /\
               j IN 1..dimindex (:N) /\
               i IN s /\
               j IN t /\
               i > j} =
        {i,j | i IN 1..dimindex (:N) /\
               j IN 1..dimindex (:N) /\
               i IN s /\
               j IN t DIFF u UNION u DIFF t /\
               i > j} [sufficient16] by REWRITE_TAC [FINITE_CART_SUBSET_LEMMA], sufficient17;
        EVEN
        (CARD
        {i,j | i IN 1..dimindex (:N) /\
               j IN 1..dimindex (:N) /\
               i IN s /\
               j IN t DIFF u UNION u DIFF t /\
               i > j}) <=>
        EVEN
        (CARD
        {i,j | i IN 1..dimindex (:N) /\
               j IN 1..dimindex (:N) /\
               i IN s /\
               j IN t /\
               i > j}) <=>
        EVEN
        (CARD
        {i,j | i IN 1..dimindex (:N) /\
               j IN 1..dimindex (:N) /\
               i IN s /\
               j IN u /\
               i > j}) [sufficient15] by MATCH_MP_TAC SYMDIFF_PARITY_LEMMA, sufficient16;
      qed by MATCH_MP_TAC
        (TAUT `(x <=> y <=> z) ==> ((a <=> x) <=> (y <=> z <=> a))`), sufficient15;
      thus (EVEN
       (CARD
       {i,j | i IN 1..dimindex (:N) /\
              j IN 1..dimindex (:N) /\
              i IN s /\
              j IN t /\
              i > j}) <=>
       EVEN
       (CARD
       {i,j | i IN 1..dimindex (:N) /\
              j IN 1..dimindex (:N) /\
              i IN s /\
              j IN u /\
              i > j}) <=>
       EVEN
       (CARD
       {i,j | i IN 1..dimindex (:N) /\
              j IN 1..dimindex (:N) /\
              i IN t /\
              j IN u /\
              i > j})) <=>
      EVEN
      (CARD
      {i,j | i IN 1..dimindex (:N) /\
             j IN 1..dimindex (:N) /\
             i IN s /\
             j IN t /\
             i > j}) <=>
      EVEN
      (CARD
      {i,j | i IN 1..dimindex (:N) /\
             j IN 1..dimindex (:N) /\
             i IN s DIFF t UNION t DIFF s /\
             j IN u /\
             i > j})
      proof
        {i,j | i IN 1..dimindex (:N) /\
               j IN 1..dimindex (:N) /\
               i IN s /\
               j IN u /\
               i > j} DIFF
        {i,j | i IN 1..dimindex (:N) /\
               j IN 1..dimindex (:N) /\
               i IN t /\
               j IN u /\
               i > j} UNION
        {i,j | i IN 1..dimindex (:N) /\
               j IN 1..dimindex (:N) /\
               i IN t /\
               j IN u /\
               i > j} DIFF
        {i,j | i IN 1..dimindex (:N) /\
               j IN 1..dimindex (:N) /\
               i IN s /\
               j IN u /\
               i > j} =
        {i,j | i IN 1..dimindex (:N) /\
               j IN 1..dimindex (:N) /\
               i IN s DIFF t UNION t DIFF s /\
               j IN u /\
               i > j} [sufficient14] by (REWRITE_TAC [EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_UNION; IN_DIFF] THEN CONV_TAC TAUT);
        FINITE
        {i,j | i IN 1..dimindex (:N) /\
               j IN 1..dimindex (:N) /\
               i IN s /\
               j IN u /\
               i > j} /\
        FINITE
        {i,j | i IN 1..dimindex (:N) /\
               j IN 1..dimindex (:N) /\
               i IN t /\
               j IN u /\
               i > j} /\
        {i,j | i IN 1..dimindex (:N) /\
               j IN 1..dimindex (:N) /\
               i IN s /\
               j IN u /\
               i > j} DIFF
        {i,j | i IN 1..dimindex (:N) /\
               j IN 1..dimindex (:N) /\
               i IN t /\
               j IN u /\
               i > j} UNION
        {i,j | i IN 1..dimindex (:N) /\
               j IN 1..dimindex (:N) /\
               i IN t /\
               j IN u /\
               i > j} DIFF
        {i,j | i IN 1..dimindex (:N) /\
               j IN 1..dimindex (:N) /\
               i IN s /\
               j IN u /\
               i > j} =
        {i,j | i IN 1..dimindex (:N) /\
               j IN 1..dimindex (:N) /\
               i IN s DIFF t UNION t DIFF s /\
               j IN u /\
               i > j} [sufficient13] by REWRITE_TAC [FINITE_CART_SUBSET_LEMMA], sufficient14;
        EVEN
        (CARD
        {i,j | i IN 1..dimindex (:N) /\
               j IN 1..dimindex (:N) /\
               i IN s DIFF t UNION t DIFF s /\
               j IN u /\
               i > j}) <=>
        EVEN
        (CARD
        {i,j | i IN 1..dimindex (:N) /\
               j IN 1..dimindex (:N) /\
               i IN s /\
               j IN u /\
               i > j}) <=>
        EVEN
        (CARD
        {i,j | i IN 1..dimindex (:N) /\
               j IN 1..dimindex (:N) /\
               i IN t /\
               j IN u /\
               i > j}) [sufficient12] by MATCH_MP_TAC SYMDIFF_PARITY_LEMMA, sufficient13;
        (EVEN
         (CARD
         {i,j | i IN 1..dimindex (:N) /\
                j IN 1..dimindex (:N) /\
                i IN s /\
                j IN u /\
                i > j}) <=>
         EVEN
         (CARD
         {i,j | i IN 1..dimindex (:N) /\
                j IN 1..dimindex (:N) /\
                i IN t /\
                j IN u /\
                i > j})) <=>
        EVEN
        (CARD
        {i,j | i IN 1..dimindex (:N) /\
               j IN 1..dimindex (:N) /\
               i IN s DIFF t UNION t DIFF s /\
               j IN u /\
               i > j}) [sufficient11] by CONV_TAC SYM_CONV, sufficient12;
      qed by AP_TERM_TAC, sufficient11;
    end;
    (EVEN
     (CARD
     {i,j | i IN 1..dimindex (:N) /\
            j IN 1..dimindex (:N) /\
            i IN t /\
            j IN u /\
            i > j}) <=>
     EVEN
     (CARD
     {i,j | i IN 1..dimindex (:N) /\
            j IN 1..dimindex (:N) /\
            i IN s /\
            j IN t DIFF u UNION u DIFF t /\
            i > j})) <=>
    EVEN
    (CARD
    {i,j | i IN 1..dimindex (:N) /\
           j IN 1..dimindex (:N) /\
           i IN s /\
           j IN t /\
           i > j}) <=>
    EVEN
    (CARD
    {i,j | i IN 1..dimindex (:N) /\
           j IN 1..dimindex (:N) /\
           i IN s DIFF t UNION t DIFF s /\
           j IN u /\
           i > j}) [sufficient9] by exec_tactic "W\n  (fun (_, w) ->\n     let tu = funpow 2 lhand w in\n     let su =\n       vsubst [((parse_term \"s:num->bool\"), (parse_term \"t:num->bool\"))] tu in\n     let st =\n       vsubst [((parse_term \"t:num->bool\"), (parse_term \"u:num->bool\"))] su in\n     then_ (MATCH_MP_TAC EQ_TRANS)\n       (EXISTS_TAC (end_itlist (curry mk_eq) [st; su; tu])))", sufficient10;
    EVEN
    (CARD
     {i,j | i IN 1..dimindex (:N) /\
            j IN 1..dimindex (:N) /\
            i IN t /\
            j IN u /\
            i > j} +
     CARD
     {i,j | i IN 1..dimindex (:N) /\
            j IN 1..dimindex (:N) /\
            i IN s /\
            j IN t DIFF u UNION u DIFF t /\
            i > j}) <=>
    EVEN
    (CARD
     {i,j | i IN 1..dimindex (:N) /\
            j IN 1..dimindex (:N) /\
            i IN s /\
            j IN t /\
            i > j} +
     CARD
     {i,j | i IN 1..dimindex (:N) /\
            j IN 1..dimindex (:N) /\
            i IN s DIFF t UNION t DIFF s /\
            j IN u /\
            i > j}) [sufficient8] by REWRITE_TAC [EVEN_ADD], sufficient9;
    (COND :bool->real->real->real)
    (EVEN
    (CARD
     {i,j | i IN 1..dimindex (:N) /\
            j IN 1..dimindex (:N) /\
            i IN t /\
            j IN u /\
            i > j} +
     CARD
     {i,j | i IN 1..dimindex (:N) /\
            j IN 1..dimindex (:N) /\
            i IN s /\
            j IN t DIFF u UNION u DIFF t /\
            i > j})) =
    (COND :bool->real->real->real)
    (EVEN
    (CARD
     {i,j | i IN 1..dimindex (:N) /\
            j IN 1..dimindex (:N) /\
            i IN s /\
            j IN t /\
            i > j} +
     CARD
     {i,j | i IN 1..dimindex (:N) /\
            j IN 1..dimindex (:N) /\
            i IN s DIFF t UNION t DIFF s /\
            j IN u /\
            i > j})) [sufficient7] by AP_TERM_TAC, sufficient8;
    COND
    (EVEN
    (CARD
     {i,j | i IN 1..dimindex (:N) /\
            j IN 1..dimindex (:N) /\
            i IN t /\
            j IN u /\
            i > j} +
     CARD
     {i,j | i IN 1..dimindex (:N) /\
            j IN 1..dimindex (:N) /\
            i IN s /\
            j IN t DIFF u UNION u DIFF t /\
            i > j}))
    (&1) =
    COND
    (EVEN
    (CARD
     {i,j | i IN 1..dimindex (:N) /\
            j IN 1..dimindex (:N) /\
            i IN s /\
            j IN t /\
            i > j} +
     CARD
     {i,j | i IN 1..dimindex (:N) /\
            j IN 1..dimindex (:N) /\
            i IN s DIFF t UNION t DIFF s /\
            j IN u /\
            i > j}))
    (&1) [sufficient6] by AP_THM_TAC, sufficient7;
    (if EVEN
        (CARD
         {i,j | i IN 1..dimindex (:N) /\
                j IN 1..dimindex (:N) /\
                i IN t /\
                j IN u /\
                i > j} +
         CARD
         {i,j | i IN 1..dimindex (:N) /\
                j IN 1..dimindex (:N) /\
                i IN s /\
                j IN t DIFF u UNION u DIFF t /\
                i > j})
     then &1
     else -- &1) =
    (if EVEN
        (CARD
         {i,j | i IN 1..dimindex (:N) /\
                j IN 1..dimindex (:N) /\
                i IN s /\
                j IN t /\
                i > j} +
         CARD
         {i,j | i IN 1..dimindex (:N) /\
                j IN 1..dimindex (:N) /\
                i IN s DIFF t UNION t DIFF s /\
                j IN u /\
                i > j})
     then &1
     else -- &1) [sufficient5] by AP_THM_TAC, sufficient6;
    -- &1 pow
    (CARD
     {i,j | i IN 1..dimindex (:N) /\
            j IN 1..dimindex (:N) /\
            i IN t /\
            j IN u /\
            i > j} +
     CARD
     {i,j | i IN 1..dimindex (:N) /\
            j IN 1..dimindex (:N) /\
            i IN s /\
            j IN t DIFF u UNION u DIFF t /\
            i > j}) =
    -- &1 pow
    (CARD
     {i,j | i IN 1..dimindex (:N) /\
            j IN 1..dimindex (:N) /\
            i IN s /\
            j IN t /\
            i > j} +
     CARD
     {i,j | i IN 1..dimindex (:N) /\
            j IN 1..dimindex (:N) /\
            i IN s DIFF t UNION t DIFF s /\
            j IN u /\
            i > j}) [sufficient4] by REWRITE_TAC [REAL_POW_NEG; REAL_POW_ONE], sufficient5;
  qed by REWRITE_TAC [GSYM REAL_POW_ADD], sufficient4;
  ((((/\) :bool->bool->bool)
    (((!) :((num->bool)->bool)->bool)
     (\(s :num->bool).
      (((!) :((num->bool)->bool)->bool)
       (\(t :num->bool).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((SUBSET) :(num->bool)->(num->bool)->bool) (s :num->bool))
             ((((..) :num->num->num->bool)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
           ((((SUBSET) :(num->bool)->(num->bool)->bool) (t :num->bool))
            ((((..) :num->num->num->bool)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
             ((dimindex :(N->bool)->num) (UNIV :N->bool))))))
         ((((SUBSET) :(num->bool)->(num->bool)->bool)
           (((\(s :num->bool).
              (\(t :num->bool).
               ((((UNION) :(num->bool)->(num->bool)->num->bool)
                 ((((DIFF) :(num->bool)->(num->bool)->num->bool)
                   (s :num->bool)) (t :num->bool)))
                ((((DIFF) :(num->bool)->(num->bool)->num->bool)
                  (t :num->bool)) (s :num->bool))))) (s :num->bool))
            (t :num->bool)))
          ((((..) :num->num->num->bool)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
           ((dimindex :(N->bool)->num) (UNIV :N->bool))))))))))
   ((((/\) :bool->bool->bool)
     (((!) :((num->bool)->bool)->bool)
      (\(s :num->bool).
       (((!) :((num->bool)->bool)->bool)
        (\(t :num->bool).
         (((!) :((num->bool)->bool)->bool)
          (\(u :num->bool).
           ((((=) :(num->bool)->(num->bool)->bool)
             (((\(s :num->bool).
                (\(t :num->bool).
                 ((((UNION) :(num->bool)->(num->bool)->num->bool)
                   ((((DIFF) :(num->bool)->(num->bool)->num->bool)
                     (s :num->bool)) (t :num->bool)))
                  ((((DIFF) :(num->bool)->(num->bool)->num->bool)
                    (t :num->bool)) (s :num->bool))))) (s :num->bool))
              (((\(s :num->bool).
                 (\(t :num->bool).
                  ((((UNION) :(num->bool)->(num->bool)->num->bool)
                    ((((DIFF) :(num->bool)->(num->bool)->num->bool)
                      (s :num->bool)) (t :num->bool)))
                   ((((DIFF) :(num->bool)->(num->bool)->num->bool)
                     (t :num->bool)) (s :num->bool))))) (t :num->bool))
               (u :num->bool))))
            (((\(s :num->bool).
               (\(t :num->bool).
                ((((UNION) :(num->bool)->(num->bool)->num->bool)
                  ((((DIFF) :(num->bool)->(num->bool)->num->bool)
                    (s :num->bool)) (t :num->bool)))
                 ((((DIFF) :(num->bool)->(num->bool)->num->bool)
                   (t :num->bool)) (s :num->bool)))))
              (((\(s :num->bool).
                 (\(t :num->bool).
                  ((((UNION) :(num->bool)->(num->bool)->num->bool)
                    ((((DIFF) :(num->bool)->(num->bool)->num->bool)
                      (s :num->bool)) (t :num->bool)))
                   ((((DIFF) :(num->bool)->(num->bool)->num->bool)
                     (t :num->bool)) (s :num->bool))))) (s :num->bool))
               (t :num->bool))) (u :num->bool))))))))))
    (((!) :((num->bool)->bool)->bool)
     (\(s :num->bool).
      (((!) :((num->bool)->bool)->bool)
       (\(t :num->bool).
        (((!) :((num->bool)->bool)->bool)
         (\(u :num->bool).
          ((((=) :real->real->bool)
            (((real_mul :real->real->real)
              (((\(s :num->bool).
                 (\(t :num->bool).
                  (((real_pow :real->num->real)
                    ((real_neg :real->real)
                     ((real_of_num :num->real)
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                   ((CARD :(num#num->bool)->num)
                    ((GSPEC :(num#num->bool)->num#num->bool)
                     (\(v :num#num).
                      (((?) :(num->bool)->bool)
                       (\(i :num).
                        (((?) :(num->bool)->bool)
                         (\(j :num).
                          ((((SETSPEC :num#num->bool->num#num->bool)
                             (v :num#num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool) (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                ((dimindex :(N->bool)->num)
                                 (UNIV :N->bool)))))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool) (j :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 ((dimindex :(N->bool)->num)
                                  (UNIV :N->bool)))))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num)) (s :num->bool)))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (j :num)) (t :num->bool)))
                                ((((>) :num->num->bool) (i :num))
                                 (j :num)))))))
                           ((((,) :num->num->num#num) (i :num)) (j :num)))))))))))))
                (t :num->bool)) (u :num->bool)))
             (((\(s :num->bool).
                (\(t :num->bool).
                 (((real_pow :real->num->real)
                   ((real_neg :real->real)
                    ((real_of_num :num->real)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((CARD :(num#num->bool)->num)
                   ((GSPEC :(num#num->bool)->num#num->bool)
                    (\(v :num#num).
                     (((?) :(num->bool)->bool)
                      (\(i :num).
                       (((?) :(num->bool)->bool)
                        (\(j :num).
                         ((((SETSPEC :num#num->bool->num#num->bool)
                            (v :num#num))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (i :num))
                              ((((..) :num->num->num->bool)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))
                               ((dimindex :(N->bool)->num)
                                (UNIV :N->bool)))))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool) (j :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                ((dimindex :(N->bool)->num)
                                 (UNIV :N->bool)))))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool) (i :num))
                                (s :num->bool)))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (j :num)) (t :num->bool)))
                               ((((>) :num->num->bool) (i :num))
                                (j :num)))))))
                          ((((,) :num->num->num#num) (i :num)) (j :num)))))))))))))
               (s :num->bool))
              (((\(s :num->bool).
                 (\(t :num->bool).
                  ((((UNION) :(num->bool)->(num->bool)->num->bool)
                    ((((DIFF) :(num->bool)->(num->bool)->num->bool)
                      (s :num->bool)) (t :num->bool)))
                   ((((DIFF) :(num->bool)->(num->bool)->num->bool)
                     (t :num->bool)) (s :num->bool))))) (t :num->bool))
               (u :num->bool)))))
           (((real_mul :real->real->real)
             (((\(s :num->bool).
                (\(t :num->bool).
                 (((real_pow :real->num->real)
                   ((real_neg :real->real)
                    ((real_of_num :num->real)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((CARD :(num#num->bool)->num)
                   ((GSPEC :(num#num->bool)->num#num->bool)
                    (\(v :num#num).
                     (((?) :(num->bool)->bool)
                      (\(i :num).
                       (((?) :(num->bool)->bool)
                        (\(j :num).
                         ((((SETSPEC :num#num->bool->num#num->bool)
                            (v :num#num))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (i :num))
                              ((((..) :num->num->num->bool)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))
                               ((dimindex :(N->bool)->num)
                                (UNIV :N->bool)))))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool) (j :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                ((dimindex :(N->bool)->num)
                                 (UNIV :N->bool)))))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool) (i :num))
                                (s :num->bool)))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (j :num)) (t :num->bool)))
                               ((((>) :num->num->bool) (i :num))
                                (j :num)))))))
                          ((((,) :num->num->num#num) (i :num)) (j :num)))))))))))))
               (s :num->bool)) (t :num->bool)))
            (((\(s :num->bool).
               (\(t :num->bool).
                (((real_pow :real->num->real)
                  ((real_neg :real->real)
                   ((real_of_num :num->real)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((CARD :(num#num->bool)->num)
                  ((GSPEC :(num#num->bool)->num#num->bool)
                   (\(v :num#num).
                    (((?) :(num->bool)->bool)
                     (\(i :num).
                      (((?) :(num->bool)->bool)
                       (\(j :num).
                        ((((SETSPEC :num#num->bool->num#num->bool)
                           (v :num#num))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (i :num))
                             ((((..) :num->num->num->bool)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))
                              ((dimindex :(N->bool)->num)
                               (UNIV :N->bool)))))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (j :num))
                              ((((..) :num->num->num->bool)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))
                               ((dimindex :(N->bool)->num)
                                (UNIV :N->bool)))))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool) (i :num))
                               (s :num->bool)))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool) (j :num))
                                (t :num->bool)))
                              ((((>) :num->num->bool) (i :num)) (j :num)))))))
                         ((((,) :num->num->num#num) (i :num)) (j :num)))))))))))))
              (((\(s :num->bool).
                 (\(t :num->bool).
                  ((((UNION) :(num->bool)->(num->bool)->num->bool)
                    ((((DIFF) :(num->bool)->(num->bool)->num->bool)
                      (s :num->bool)) (t :num->bool)))
                   ((((DIFF) :(num->bool)->(num->bool)->num->bool)
                     (t :num->bool)) (s :num->bool))))) (s :num->bool))
               (t :num->bool))) (u :num->bool)))))))))))) [sufficient2] by REPEAT (thenl_ CONJ_TAC [SET_TAC []; ALL_TAC]), sufficient3;
  forall (x :real^(N)multivector) y z.
      Product
      (\s t.
           -- &1 pow
           CARD
           {i,j | i IN 1..dimindex (:N) /\
                  j IN 1..dimindex (:N) /\
                  i IN s /\
                  j IN t /\
                  i > j})
      (\s t. s DIFF t UNION t DIFF s)
      (x :real^(N)multivector)
      (Product
       (\s t.
            -- &1 pow
            CARD
            {i,j | i IN 1..dimindex (:N) /\
                   j IN 1..dimindex (:N) /\
                   i IN s /\
                   j IN t /\
                   i > j})
       (\s t. s DIFF t UNION t DIFF s)
       y
      z) =
      Product
      (\s t.
           -- &1 pow
           CARD
           {i,j | i IN 1..dimindex (:N) /\
                  j IN 1..dimindex (:N) /\
                  i IN s /\
                  j IN t /\
                  i > j})
      (\s t. s DIFF t UNION t DIFF s)
      (Product
       (\s t.
            -- &1 pow
            CARD
            {i,j | i IN 1..dimindex (:N) /\
                   j IN 1..dimindex (:N) /\
                   i IN s /\
                   j IN t /\
                   i > j})
       (\s t. s DIFF t UNION t DIFF s)
       (x :real^(N)multivector)
      y)
      z [sufficient] by MATCH_MP_TAC PRODUCT_ASSOCIATIVE, sufficient2;
qed by REWRITE_TAC [geom_mul], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Outer product.                                                            *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("outer",(20,"right"));;

let outer = new_definition
 `!x y:real^(N)multivector.
    x outer y =
        Product (\s t. if ~(s INTER t = {}) then &0
                       else --(&1) pow CARD {i,j | i IN 1..dimindex(:N) /\
                                                   j IN 1..dimindex(:N) /\
                                                   i IN s /\ j IN t /\ i > j})
                (\s t. (s DIFF t) UNION (t DIFF s))
                x y`;;

let OUTER = Miz3_inline.prove
 (`!x y:real^(N)multivector.
    x outer y =
        Product (\s t. if ~(s INTER t = {}) then &0
                       else --(&1) pow CARD {i,j | i IN 1..dimindex(:N) /\
                                                   j IN 1..dimindex(:N) /\
                                                   i IN s /\ j IN t /\ i > j})
                (UNION)
                x y`,
  ("@binding:Multivariate/clifford.ml:506:4:OUTER:0", {miz|!(x:real^(N)multivector) y. (x outer y =
Product
(\s t.
     if ~(s INTER t = {})
     then &0
     else -- &1 pow
          CARD
          {i,j | i IN 1..dimindex (:N) /\
                 j IN 1..dimindex (:N) /\
                 i IN s /\
                 j IN t /\
                 i > j})
(UNION)
x
y)
proof
  let x y be real^(N)multivector;
  now [sufficient2]
    let s t be num->bool;
    thus ((((=) :real^(N)multivector->real^(N)multivector->bool)
      ((((%) :real->real^(N)multivector->real^(N)multivector)
        (((real_mul :real->real->real)
          (((($$) :real^(N)multivector->(num->bool)->real)
            (x :real^(N)multivector)) (s :num->bool)))
         (((real_mul :real->real->real)
           (((($$) :real^(N)multivector->(num->bool)->real)
             (y :real^(N)multivector)) (t :num->bool)))
          ((((COND :bool->real->real->real)
             (((~) :bool->bool)
              ((((=) :(num->bool)->(num->bool)->bool)
                ((((INTER) :(num->bool)->(num->bool)->num->bool)
                  (s :num->bool)) (t :num->bool))) (EMPTY :num->bool))))
            ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
           (((real_pow :real->num->real)
             ((real_neg :real->real)
              ((real_of_num :num->real)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            ((CARD :(num#num->bool)->num)
             ((GSPEC :(num#num->bool)->num#num->bool)
              (\(v :num#num).
               (((?) :(num->bool)->bool)
                (\(i :num).
                 (((?) :(num->bool)->bool)
                  (\(j :num).
                   ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (i :num))
                        ((((..) :num->num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num))))
                         ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (j :num))
                         ((((..) :num->num->num->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num))))
                          ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (i :num))
                          (s :num->bool)))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (j :num))
                           (t :num->bool)))
                         ((((>) :num->num->bool) (i :num)) (j :num)))))))
                    ((((,) :num->num->num#num) (i :num)) (j :num)))))))))))))))
       ((mbasis :(num->bool)->real^(N)multivector)
        ((((UNION) :(num->bool)->(num->bool)->num->bool)
          ((((DIFF) :(num->bool)->(num->bool)->num->bool) (s :num->bool))
           (t :num->bool)))
         ((((DIFF) :(num->bool)->(num->bool)->num->bool) (t :num->bool))
          (s :num->bool))))))
     ((((%) :real->real^(N)multivector->real^(N)multivector)
       (((real_mul :real->real->real)
         (((($$) :real^(N)multivector->(num->bool)->real)
           (x :real^(N)multivector)) (s :num->bool)))
        (((real_mul :real->real->real)
          (((($$) :real^(N)multivector->(num->bool)->real)
            (y :real^(N)multivector)) (t :num->bool)))
         ((((COND :bool->real->real->real)
            (((~) :bool->bool)
             ((((=) :(num->bool)->(num->bool)->bool)
               ((((INTER) :(num->bool)->(num->bool)->num->bool)
                 (s :num->bool)) (t :num->bool))) (EMPTY :num->bool))))
           ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
          (((real_pow :real->num->real)
            ((real_neg :real->real)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((CARD :(num#num->bool)->num)
            ((GSPEC :(num#num->bool)->num#num->bool)
             (\(v :num#num).
              (((?) :(num->bool)->bool)
               (\(i :num).
                (((?) :(num->bool)->bool)
                 (\(j :num).
                  ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (i :num))
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                        ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (j :num))
                        ((((..) :num->num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num))))
                         ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (i :num))
                         (s :num->bool)))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (j :num))
                          (t :num->bool)))
                        ((((>) :num->num->bool) (i :num)) (j :num)))))))
                   ((((,) :num->num->num#num) (i :num)) (j :num)))))))))))))))
      ((mbasis :(num->bool)->real^(N)multivector)
       ((((UNION) :(num->bool)->(num->bool)->num->bool) (s :num->bool))
        (t :num->bool)))))
    proof
      cases;
      suppose s INTER t = {} [case_hyp];
        ((((=) :real^(N)multivector->real^(N)multivector->bool)
          ((((%) :real->real^(N)multivector->real^(N)multivector)
            (((real_mul :real->real->real)
              (((($$) :real^(N)multivector->(num->bool)->real)
                (x :real^(N)multivector)) (s :num->bool)))
             (((real_mul :real->real->real)
               (((($$) :real^(N)multivector->(num->bool)->real)
                 (y :real^(N)multivector)) (t :num->bool)))
              (((real_pow :real->num->real)
                ((real_neg :real->real)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((CARD :(num#num->bool)->num)
                ((GSPEC :(num#num->bool)->num#num->bool)
                 (\(v :num#num).
                  (((?) :(num->bool)->bool)
                   (\(i :num).
                    (((?) :(num->bool)->bool)
                     (\(j :num).
                      ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (i :num))
                           ((((..) :num->num->num->bool)
                             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                            ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (j :num))
                            ((((..) :num->num->num->bool)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))
                             ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (i :num))
                             (s :num->bool)))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (j :num))
                              (t :num->bool)))
                            ((((>) :num->num->bool) (i :num)) (j :num)))))))
                       ((((,) :num->num->num#num) (i :num)) (j :num))))))))))))))
           ((mbasis :(num->bool)->real^(N)multivector)
            ((((UNION) :(num->bool)->(num->bool)->num->bool)
              ((((DIFF) :(num->bool)->(num->bool)->num->bool) (s :num->bool))
               (t :num->bool)))
             ((((DIFF) :(num->bool)->(num->bool)->num->bool) (t :num->bool))
              (s :num->bool))))))
         ((((%) :real->real^(N)multivector->real^(N)multivector)
           (((real_mul :real->real->real)
             (((($$) :real^(N)multivector->(num->bool)->real)
               (x :real^(N)multivector)) (s :num->bool)))
            (((real_mul :real->real->real)
              (((($$) :real^(N)multivector->(num->bool)->real)
                (y :real^(N)multivector)) (t :num->bool)))
             (((real_pow :real->num->real)
               ((real_neg :real->real)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((CARD :(num#num->bool)->num)
               ((GSPEC :(num#num->bool)->num#num->bool)
                (\(v :num#num).
                 (((?) :(num->bool)->bool)
                  (\(i :num).
                   (((?) :(num->bool)->bool)
                    (\(j :num).
                     ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (i :num))
                          ((((..) :num->num->num->bool)
                            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                           ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (j :num))
                           ((((..) :num->num->num->bool)
                             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                            ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (i :num))
                            (s :num->bool)))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (j :num))
                             (t :num->bool)))
                           ((((>) :num->num->bool) (i :num)) (j :num)))))))
                      ((((,) :num->num->num#num) (i :num)) (j :num))))))))))))))
          ((mbasis :(num->bool)->real^(N)multivector)
           ((((UNION) :(num->bool)->(num->bool)->num->bool) (s :num->bool))
            (t :num->bool))))) [sufficient3] by ASM_SIMP_TAC
          [SET_RULE
             `(s INTER t = {}) ==> (s DIFF t) UNION (t DIFF s) = s UNION t`], case_hyp;
      qed by ASM_REWRITE_TAC [REAL_MUL_RZERO; VECTOR_MUL_LZERO], case_hyp, sufficient3;
      suppose ~(s INTER t = {}) [case_hyp2];
      qed by ASM_REWRITE_TAC [REAL_MUL_RZERO; VECTOR_MUL_LZERO], case_hyp2;
    end;
  end;
  ((((=) :real^(N)multivector->real^(N)multivector->bool)
    (((vsum :((num->bool)->bool)->((num->bool)->real^(N)multivector)->real^(N)multivector)
      ((GSPEC :((num->bool)->bool)->(num->bool)->bool)
       (\(v :num->bool).
        (((?) :((num->bool)->bool)->bool)
         (\(s :num->bool).
          ((((SETSPEC :(num->bool)->bool->(num->bool)->bool)
             (v :num->bool))
            ((((SUBSET) :(num->bool)->(num->bool)->bool) (s :num->bool))
             ((((..) :num->num->num->bool)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
           (s :num->bool)))))))
     (\(s :num->bool).
      (((vsum :((num->bool)->bool)->((num->bool)->real^(N)multivector)->real^(N)multivector)
        ((GSPEC :((num->bool)->bool)->(num->bool)->bool)
         (\(v :num->bool).
          (((?) :((num->bool)->bool)->bool)
           (\(s :num->bool).
            ((((SETSPEC :(num->bool)->bool->(num->bool)->bool)
               (v :num->bool))
              ((((SUBSET) :(num->bool)->(num->bool)->bool)
                (s :num->bool))
               ((((..) :num->num->num->bool)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
             (s :num->bool)))))))
       (\(t :num->bool).
        ((((%) :real->real^(N)multivector->real^(N)multivector)
          (((real_mul :real->real->real)
            (((($$) :real^(N)multivector->(num->bool)->real)
              (x :real^(N)multivector)) (s :num->bool)))
           (((real_mul :real->real->real)
             (((($$) :real^(N)multivector->(num->bool)->real)
               (y :real^(N)multivector)) (t :num->bool)))
            ((((COND :bool->real->real->real)
               (((~) :bool->bool)
                ((((=) :(num->bool)->(num->bool)->bool)
                  ((((INTER) :(num->bool)->(num->bool)->num->bool)
                    (s :num->bool)) (t :num->bool))) (EMPTY :num->bool))))
              ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
             (((real_pow :real->num->real)
               ((real_neg :real->real)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((CARD :(num#num->bool)->num)
               ((GSPEC :(num#num->bool)->num#num->bool)
                (\(v :num#num).
                 (((?) :(num->bool)->bool)
                  (\(i :num).
                   (((?) :(num->bool)->bool)
                    (\(j :num).
                     ((((SETSPEC :num#num->bool->num#num->bool)
                        (v :num#num))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (i :num))
                          ((((..) :num->num->num->bool)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num))))
                           ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (j :num))
                           ((((..) :num->num->num->bool)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num))))
                            ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (i :num))
                            (s :num->bool)))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (j :num))
                             (t :num->bool)))
                           ((((>) :num->num->bool) (i :num)) (j :num)))))))
                      ((((,) :num->num->num#num) (i :num)) (j :num)))))))))))))))
         ((mbasis :(num->bool)->real^(N)multivector)
          ((((UNION) :(num->bool)->(num->bool)->num->bool)
            ((((DIFF) :(num->bool)->(num->bool)->num->bool)
              (s :num->bool)) (t :num->bool)))
           ((((DIFF) :(num->bool)->(num->bool)->num->bool)
             (t :num->bool)) (s :num->bool))))))))))
   (((vsum :((num->bool)->bool)->((num->bool)->real^(N)multivector)->real^(N)multivector)
     ((GSPEC :((num->bool)->bool)->(num->bool)->bool)
      (\(v :num->bool).
       (((?) :((num->bool)->bool)->bool)
        (\(s :num->bool).
         ((((SETSPEC :(num->bool)->bool->(num->bool)->bool)
            (v :num->bool))
           ((((SUBSET) :(num->bool)->(num->bool)->bool) (s :num->bool))
            ((((..) :num->num->num->bool)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
             ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
          (s :num->bool)))))))
    (\(s :num->bool).
     (((vsum :((num->bool)->bool)->((num->bool)->real^(N)multivector)->real^(N)multivector)
       ((GSPEC :((num->bool)->bool)->(num->bool)->bool)
        (\(v :num->bool).
         (((?) :((num->bool)->bool)->bool)
          (\(s :num->bool).
           ((((SETSPEC :(num->bool)->bool->(num->bool)->bool)
              (v :num->bool))
             ((((SUBSET) :(num->bool)->(num->bool)->bool) (s :num->bool))
              ((((..) :num->num->num->bool)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
               ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
            (s :num->bool)))))))
      (\(t :num->bool).
       ((((%) :real->real^(N)multivector->real^(N)multivector)
         (((real_mul :real->real->real)
           (((($$) :real^(N)multivector->(num->bool)->real)
             (x :real^(N)multivector)) (s :num->bool)))
          (((real_mul :real->real->real)
            (((($$) :real^(N)multivector->(num->bool)->real)
              (y :real^(N)multivector)) (t :num->bool)))
           ((((COND :bool->real->real->real)
              (((~) :bool->bool)
               ((((=) :(num->bool)->(num->bool)->bool)
                 ((((INTER) :(num->bool)->(num->bool)->num->bool)
                   (s :num->bool)) (t :num->bool))) (EMPTY :num->bool))))
             ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
            (((real_pow :real->num->real)
              ((real_neg :real->real)
               ((real_of_num :num->real)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
             ((CARD :(num#num->bool)->num)
              ((GSPEC :(num#num->bool)->num#num->bool)
               (\(v :num#num).
                (((?) :(num->bool)->bool)
                 (\(i :num).
                  (((?) :(num->bool)->bool)
                   (\(j :num).
                    ((((SETSPEC :num#num->bool->num#num->bool)
                       (v :num#num))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (i :num))
                         ((((..) :num->num->num->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num))))
                          ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (j :num))
                          ((((..) :num->num->num->bool)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num))))
                           ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (i :num))
                           (s :num->bool)))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (j :num))
                            (t :num->bool)))
                          ((((>) :num->num->bool) (i :num)) (j :num)))))))
                     ((((,) :num->num->num#num) (i :num)) (j :num)))))))))))))))
        ((mbasis :(num->bool)->real^(N)multivector)
         ((((UNION) :(num->bool)->(num->bool)->num->bool) (s :num->bool))
          (t :num->bool))))))))) [sufficient] by REPEAT (then_ AP_TERM_TAC ABS_TAC), sufficient2;
qed by REWRITE_TAC [outer; Product_DEF], sufficient;
|miz}));;

let BILINEAR_OUTER = Miz3_inline.prove
 (`bilinear(outer)`,
  ("@binding:Multivariate/clifford.ml:522:4:BILINEAR_OUTER:0", {miz|(bilinear :(real^(?287313)multivector->real^(?287313)multivector->real^(?287313)multivector)->bool)
(outer) by (REWRITE_TAC [REWRITE_RULE [GSYM FUN_EQ_THM; ETA_AX] outer] THEN MATCH_ACCEPT_TAC BILINEAR_PRODUCT);
|miz}));;

let OUTER_LADD = (Miz3_inline.theorem "@binding:Multivariate/clifford.ml:527:4:OUTER_LADD:0" {miz|(!(x :real^(?287313)multivector).
 !y z. vector_add x y outer z = vector_add (x outer z) (y outer z)) [1] by exec_tactic "MIZ3_HOL_RULE ((MATCH_MP BILINEAR_LADD) (SPEC_ALL BILINEAR_OUTER))";
|miz});;
let OUTER_RADD = (Miz3_inline.theorem "@binding:Multivariate/clifford.ml:528:4:OUTER_RADD:0" {miz|(!(x :real^(?287313)multivector).
 !y z. x outer vector_add y z = vector_add (x outer y) (x outer z)) [1] by exec_tactic "MIZ3_HOL_RULE ((MATCH_MP BILINEAR_RADD) (SPEC_ALL BILINEAR_OUTER))";
|miz});;
let OUTER_LMUL = (Miz3_inline.theorem "@binding:Multivariate/clifford.ml:529:4:OUTER_LMUL:0" {miz|!c (x :real^(?287313)multivector) y.
    c % (x :real^(?287313)multivector) outer y =
    c % ((x :real^(?287313)multivector) outer y) [1] by exec_tactic "MIZ3_HOL_RULE ((MATCH_MP BILINEAR_LMUL) (SPEC_ALL BILINEAR_OUTER))";
|miz});;
let OUTER_RMUL = (Miz3_inline.theorem "@binding:Multivariate/clifford.ml:530:4:OUTER_RMUL:0" {miz|!c (x :real^(?287313)multivector) y.
    (x :real^(?287313)multivector) outer c % y =
    c % ((x :real^(?287313)multivector) outer y) [1] by exec_tactic "MIZ3_HOL_RULE ((MATCH_MP BILINEAR_RMUL) (SPEC_ALL BILINEAR_OUTER))";
|miz});;
let OUTER_LNEG = (Miz3_inline.theorem "@binding:Multivariate/clifford.ml:531:4:OUTER_LNEG:0" {miz|(!(x :real^(?287313)multivector).
 !y. vector_neg x outer y = vector_neg (x outer y)) [1] by exec_tactic "MIZ3_HOL_RULE ((MATCH_MP BILINEAR_LNEG) (SPEC_ALL BILINEAR_OUTER))";
|miz});;
let OUTER_RNEG = (Miz3_inline.theorem "@binding:Multivariate/clifford.ml:532:4:OUTER_RNEG:0" {miz|(!(x :real^(?287313)multivector).
 !y. x outer vector_neg y = vector_neg (x outer y)) [1] by exec_tactic "MIZ3_HOL_RULE ((MATCH_MP BILINEAR_RNEG) (SPEC_ALL BILINEAR_OUTER))";
|miz});;
let OUTER_LZERO = (Miz3_inline.theorem "@binding:Multivariate/clifford.ml:533:4:OUTER_LZERO:0" {miz|(!(x :real^(?287313)multivector). vec 0 outer x = vec 0) [1] by exec_tactic "MIZ3_HOL_RULE ((MATCH_MP BILINEAR_LZERO) (SPEC_ALL BILINEAR_OUTER))";
|miz});;
let OUTER_RZERO = (Miz3_inline.theorem "@binding:Multivariate/clifford.ml:534:4:OUTER_RZERO:0" {miz|(!(x :real^(?287313)multivector). x outer vec 0 = vec 0) [1] by exec_tactic "MIZ3_HOL_RULE ((MATCH_MP BILINEAR_RZERO) (SPEC_ALL BILINEAR_OUTER))";
|miz});;

let OUTER_ASSOC = Miz3_inline.prove
 (`!x y z:real^(N)multivector. x outer (y outer z) = (x outer y) outer z`,
  ("@binding:Multivariate/clifford.ml:536:4:OUTER_ASSOC:0", {miz|!(x:real^(N)multivector) y z. (x outer y outer z = (x outer y) outer z)
proof
  forall s t u.
      (if ~(t INTER u = {})
       then &0
       else -- &1 pow
            CARD
            {i,j | i IN 1..dimindex (:N) /\
                   j IN 1..dimindex (:N) /\
                   i IN t /\
                   j IN u /\
                   i > j}) *
      (if ~(s INTER t = {} /\ s INTER u = {})
       then &0
       else -- &1 pow
            CARD
            {i,j | i IN 1..dimindex (:N) /\
                   j IN 1..dimindex (:N) /\
                   i IN s /\
                   j IN t UNION u /\
                   i > j}) =
      (if ~(s INTER t = {})
       then &0
       else -- &1 pow
            CARD
            {i,j | i IN 1..dimindex (:N) /\
                   j IN 1..dimindex (:N) /\
                   i IN s /\
                   j IN t /\
                   i > j}) *
      (if ~(s INTER u = {} /\ t INTER u = {})
       then &0
       else -- &1 pow
            CARD
            {i,j | i IN 1..dimindex (:N) /\
                   j IN 1..dimindex (:N) /\
                   i IN s UNION t /\
                   j IN u /\
                   i > j}) [sufficient4]
  proof
    let s t u be num->bool;
    cases;
    suppose s INTER t = {} [case_hyp];
      cases;
      suppose s INTER u = {} [case_hyp2];
        cases;
        suppose t INTER u = {} [case_hyp3];
          (forall p1 p2.
               ~(p1,p2 IN
                 {i,j | i IN 1..dimindex (:N) /\
                        j IN 1..dimindex (:N) /\
                        i IN t /\
                        j IN u /\
                        i > j} /\
                 p1,p2 IN
                 {i,j | i IN 1..dimindex (:N) /\
                        j IN 1..dimindex (:N) /\
                        i IN s /\
                        (j IN t \/ j IN u) /\
                        i > j})) /\
          (forall p1 p2.
               ~(p1,p2 IN
                 {i,j | i IN 1..dimindex (:N) /\
                        j IN 1..dimindex (:N) /\
                        i IN s /\
                        j IN t /\
                        i > j} /\
                 p1,p2 IN
                 {i,j | i IN 1..dimindex (:N) /\
                        j IN 1..dimindex (:N) /\
                        (i IN s \/ i IN t) /\
                        j IN u /\
                        i > j})) /\
          (forall p1 p2.
               p1,p2 IN
               {i,j | i IN 1..dimindex (:N) /\
                      j IN 1..dimindex (:N) /\
                      i IN t /\
                      j IN u /\
                      i > j} \/
               p1,p2 IN
               {i,j | i IN 1..dimindex (:N) /\
                      j IN 1..dimindex (:N) /\
                      i IN s /\
                      (j IN t \/ j IN u) /\
                      i > j} <=>
               p1,p2 IN
               {i,j | i IN 1..dimindex (:N) /\
                      j IN 1..dimindex (:N) /\
                      i IN s /\
                      j IN t /\
                      i > j} \/
               p1,p2 IN
               {i,j | i IN 1..dimindex (:N) /\
                      j IN 1..dimindex (:N) /\
                      (i IN s \/ i IN t) /\
                      j IN u /\
                      i > j}) [sufficient10] by (REWRITE_TAC [IN_ELIM_PAIR_THM] THEN ASM SET_TAC []), case_hyp, case_hyp2, case_hyp3;
          {i,j | i IN 1..dimindex (:N) /\
                 j IN 1..dimindex (:N) /\
                 i IN t /\
                 j IN u /\
                 i > j} INTER
          {i,j | i IN 1..dimindex (:N) /\
                 j IN 1..dimindex (:N) /\
                 i IN s /\
                 j IN t UNION u /\
                 i > j} =
          {} /\
          {i,j | i IN 1..dimindex (:N) /\
                 j IN 1..dimindex (:N) /\
                 i IN s /\
                 j IN t /\
                 i > j} INTER
          {i,j | i IN 1..dimindex (:N) /\
                 j IN 1..dimindex (:N) /\
                 i IN s UNION t /\
                 j IN u /\
                 i > j} =
          {} /\
          {i,j | i IN 1..dimindex (:N) /\
                 j IN 1..dimindex (:N) /\
                 i IN t /\
                 j IN u /\
                 i > j} UNION
          {i,j | i IN 1..dimindex (:N) /\
                 j IN 1..dimindex (:N) /\
                 i IN s /\
                 j IN t UNION u /\
                 i > j} =
          {i,j | i IN 1..dimindex (:N) /\
                 j IN 1..dimindex (:N) /\
                 i IN s /\
                 j IN t /\
                 i > j} UNION
          {i,j | i IN 1..dimindex (:N) /\
                 j IN 1..dimindex (:N) /\
                 i IN s UNION t /\
                 j IN u /\
                 i > j} [sufficient9] by SIMP_TAC [EXTENSION; FORALL_PAIR_THM; NOT_IN_EMPTY; IN_UNION; IN_INTER], case_hyp, case_hyp2, case_hyp3, sufficient10;
          FINITE
          {i,j | i IN 1..dimindex (:N) /\
                 j IN 1..dimindex (:N) /\
                 i IN t /\
                 j IN u /\
                 i > j} /\
          FINITE
          {i,j | i IN 1..dimindex (:N) /\
                 j IN 1..dimindex (:N) /\
                 i IN s /\
                 j IN t UNION u /\
                 i > j} /\
          FINITE
          {i,j | i IN 1..dimindex (:N) /\
                 j IN 1..dimindex (:N) /\
                 i IN s /\
                 j IN t /\
                 i > j} /\
          FINITE
          {i,j | i IN 1..dimindex (:N) /\
                 j IN 1..dimindex (:N) /\
                 i IN s UNION t /\
                 j IN u /\
                 i > j} /\
          {i,j | i IN 1..dimindex (:N) /\
                 j IN 1..dimindex (:N) /\
                 i IN t /\
                 j IN u /\
                 i > j} INTER
          {i,j | i IN 1..dimindex (:N) /\
                 j IN 1..dimindex (:N) /\
                 i IN s /\
                 j IN t UNION u /\
                 i > j} =
          {} /\
          {i,j | i IN 1..dimindex (:N) /\
                 j IN 1..dimindex (:N) /\
                 i IN s /\
                 j IN t /\
                 i > j} INTER
          {i,j | i IN 1..dimindex (:N) /\
                 j IN 1..dimindex (:N) /\
                 i IN s UNION t /\
                 j IN u /\
                 i > j} =
          {} /\
          {i,j | i IN 1..dimindex (:N) /\
                 j IN 1..dimindex (:N) /\
                 i IN t /\
                 j IN u /\
                 i > j} UNION
          {i,j | i IN 1..dimindex (:N) /\
                 j IN 1..dimindex (:N) /\
                 i IN s /\
                 j IN t UNION u /\
                 i > j} =
          {i,j | i IN 1..dimindex (:N) /\
                 j IN 1..dimindex (:N) /\
                 i IN s /\
                 j IN t /\
                 i > j} UNION
          {i,j | i IN 1..dimindex (:N) /\
                 j IN 1..dimindex (:N) /\
                 i IN s UNION t /\
                 j IN u /\
                 i > j} [sufficient8] by REWRITE_TAC [FINITE_CART_SUBSET_LEMMA], sufficient9;
          CARD
          {i,j | i IN 1..dimindex (:N) /\
                 j IN 1..dimindex (:N) /\
                 i IN t /\
                 j IN u /\
                 i > j} +
          CARD
          {i,j | i IN 1..dimindex (:N) /\
                 j IN 1..dimindex (:N) /\
                 i IN s /\
                 j IN t UNION u /\
                 i > j} =
          CARD
          {i,j | i IN 1..dimindex (:N) /\
                 j IN 1..dimindex (:N) /\
                 i IN s /\
                 j IN t /\
                 i > j} +
          CARD
          {i,j | i IN 1..dimindex (:N) /\
                 j IN 1..dimindex (:N) /\
                 i IN s UNION t /\
                 j IN u /\
                 i > j} [sufficient7] by MATCH_MP_TAC CARD_UNION_LEMMA, sufficient8;
          -- &1 pow
          (CARD
           {i,j | i IN 1..dimindex (:N) /\
                  j IN 1..dimindex (:N) /\
                  i IN t /\
                  j IN u /\
                  i > j} +
           CARD
           {i,j | i IN 1..dimindex (:N) /\
                  j IN 1..dimindex (:N) /\
                  i IN s /\
                  j IN t UNION u /\
                  i > j}) =
          -- &1 pow
          (CARD
           {i,j | i IN 1..dimindex (:N) /\
                  j IN 1..dimindex (:N) /\
                  i IN s /\
                  j IN t /\
                  i > j} +
           CARD
           {i,j | i IN 1..dimindex (:N) /\
                  j IN 1..dimindex (:N) /\
                  i IN s UNION t /\
                  j IN u /\
                  i > j}) [sufficient6] by AP_TERM_TAC, sufficient7;
          -- &1 pow
          CARD
          {i,j | i IN 1..dimindex (:N) /\
                 j IN 1..dimindex (:N) /\
                 i IN t /\
                 j IN u /\
                 i > j} *
          -- &1 pow
          CARD
          {i,j | i IN 1..dimindex (:N) /\
                 j IN 1..dimindex (:N) /\
                 i IN s /\
                 j IN t UNION u /\
                 i > j} =
          -- &1 pow
          CARD
          {i,j | i IN 1..dimindex (:N) /\
                 j IN 1..dimindex (:N) /\
                 i IN s /\
                 j IN t /\
                 i > j} *
          -- &1 pow
          CARD
          {i,j | i IN 1..dimindex (:N) /\
                 j IN 1..dimindex (:N) /\
                 i IN s UNION t /\
                 j IN u /\
                 i > j} [sufficient5] by REWRITE_TAC [GSYM REAL_POW_ADD], sufficient6;
        qed by ASM_REWRITE_TAC [REAL_MUL_LZERO; REAL_MUL_RZERO], case_hyp, case_hyp2, case_hyp3, sufficient5;
        suppose ~(t INTER u = {}) [case_hyp4];
        qed by ASM_REWRITE_TAC [REAL_MUL_LZERO; REAL_MUL_RZERO], case_hyp4;
      end;
      suppose ~(s INTER u = {}) [case_hyp5];
      qed by ASM_REWRITE_TAC [REAL_MUL_LZERO; REAL_MUL_RZERO], case_hyp5;
    end;
    suppose ~(s INTER t = {}) [case_hyp6];
    qed by ASM_REWRITE_TAC [REAL_MUL_LZERO; REAL_MUL_RZERO], case_hyp6;
  end;
  forall s t u.
      (if ~(t INTER u = {})
       then &0
       else -- &1 pow
            CARD
            {i,j | i IN 1..dimindex (:N) /\
                   j IN 1..dimindex (:N) /\
                   i IN t /\
                   j IN u /\
                   i > j}) *
      (if ~(s INTER t UNION s INTER u = {})
       then &0
       else -- &1 pow
            CARD
            {i,j | i IN 1..dimindex (:N) /\
                   j IN 1..dimindex (:N) /\
                   i IN s /\
                   j IN t UNION u /\
                   i > j}) =
      (if ~(s INTER t = {})
       then &0
       else -- &1 pow
            CARD
            {i,j | i IN 1..dimindex (:N) /\
                   j IN 1..dimindex (:N) /\
                   i IN s /\
                   j IN t /\
                   i > j}) *
      (if ~(s INTER u UNION t INTER u = {})
       then &0
       else -- &1 pow
            CARD
            {i,j | i IN 1..dimindex (:N) /\
                   j IN 1..dimindex (:N) /\
                   i IN s UNION t /\
                   j IN u /\
                   i > j}) [sufficient3] by REWRITE_TAC [EMPTY_UNION], sufficient4;
  ((((/\) :bool->bool->bool)
    (((!) :((num->bool)->bool)->bool)
     (\(s :num->bool).
      (((!) :((num->bool)->bool)->bool)
       (\(t :num->bool).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((SUBSET) :(num->bool)->(num->bool)->bool) (s :num->bool))
             ((((..) :num->num->num->bool)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
           ((((SUBSET) :(num->bool)->(num->bool)->bool) (t :num->bool))
            ((((..) :num->num->num->bool)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
             ((dimindex :(N->bool)->num) (UNIV :N->bool))))))
         ((((SUBSET) :(num->bool)->(num->bool)->bool)
           ((((UNION) :(num->bool)->(num->bool)->num->bool)
             (s :num->bool)) (t :num->bool)))
          ((((..) :num->num->num->bool)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
           ((dimindex :(N->bool)->num) (UNIV :N->bool))))))))))
   ((((/\) :bool->bool->bool)
     (((!) :((num->bool)->bool)->bool)
      (\(s :num->bool).
       (((!) :((num->bool)->bool)->bool)
        (\(t :num->bool).
         (((!) :((num->bool)->bool)->bool)
          (\(u :num->bool).
           ((((=) :(num->bool)->(num->bool)->bool)
             ((((UNION) :(num->bool)->(num->bool)->num->bool)
               (s :num->bool))
              ((((UNION) :(num->bool)->(num->bool)->num->bool)
                (t :num->bool)) (u :num->bool))))
            ((((UNION) :(num->bool)->(num->bool)->num->bool)
              ((((UNION) :(num->bool)->(num->bool)->num->bool)
                (s :num->bool)) (t :num->bool))) (u :num->bool))))))))))
    (((!) :((num->bool)->bool)->bool)
     (\(s :num->bool).
      (((!) :((num->bool)->bool)->bool)
       (\(t :num->bool).
        (((!) :((num->bool)->bool)->bool)
         (\(u :num->bool).
          ((((=) :real->real->bool)
            (((real_mul :real->real->real)
              (((\(s :num->bool).
                 (\(t :num->bool).
                  ((((COND :bool->real->real->real)
                     (((~) :bool->bool)
                      ((((=) :(num->bool)->(num->bool)->bool)
                        ((((INTER) :(num->bool)->(num->bool)->num->bool)
                          (s :num->bool)) (t :num->bool)))
                       (EMPTY :num->bool))))
                    ((real_of_num :num->real)
                     ((NUMERAL :num->num) (_0 :num))))
                   (((real_pow :real->num->real)
                     ((real_neg :real->real)
                      ((real_of_num :num->real)
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                    ((CARD :(num#num->bool)->num)
                     ((GSPEC :(num#num->bool)->num#num->bool)
                      (\(v :num#num).
                       (((?) :(num->bool)->bool)
                        (\(i :num).
                         (((?) :(num->bool)->bool)
                          (\(j :num).
                           ((((SETSPEC :num#num->bool->num#num->bool)
                              (v :num#num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool) (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 ((dimindex :(N->bool)->num)
                                  (UNIV :N->bool)))))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (j :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  ((dimindex :(N->bool)->num)
                                   (UNIV :N->bool)))))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num)) (s :num->bool)))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (j :num)) (t :num->bool)))
                                 ((((>) :num->num->bool) (i :num))
                                  (j :num)))))))
                            ((((,) :num->num->num#num) (i :num))
                             (j :num)))))))))))))) (t :num->bool))
               (u :num->bool)))
             (((\(s :num->bool).
                (\(t :num->bool).
                 ((((COND :bool->real->real->real)
                    (((~) :bool->bool)
                     ((((=) :(num->bool)->(num->bool)->bool)
                       ((((INTER) :(num->bool)->(num->bool)->num->bool)
                         (s :num->bool)) (t :num->bool)))
                      (EMPTY :num->bool))))
                   ((real_of_num :num->real)
                    ((NUMERAL :num->num) (_0 :num))))
                  (((real_pow :real->num->real)
                    ((real_neg :real->real)
                     ((real_of_num :num->real)
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                   ((CARD :(num#num->bool)->num)
                    ((GSPEC :(num#num->bool)->num#num->bool)
                     (\(v :num#num).
                      (((?) :(num->bool)->bool)
                       (\(i :num).
                        (((?) :(num->bool)->bool)
                         (\(j :num).
                          ((((SETSPEC :num#num->bool->num#num->bool)
                             (v :num#num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool) (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                ((dimindex :(N->bool)->num)
                                 (UNIV :N->bool)))))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool) (j :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 ((dimindex :(N->bool)->num)
                                  (UNIV :N->bool)))))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num)) (s :num->bool)))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (j :num)) (t :num->bool)))
                                ((((>) :num->num->bool) (i :num))
                                 (j :num)))))))
                           ((((,) :num->num->num#num) (i :num)) (j :num))))))))))))))
               (s :num->bool))
              ((((UNION) :(num->bool)->(num->bool)->num->bool)
                (t :num->bool)) (u :num->bool)))))
           (((real_mul :real->real->real)
             (((\(s :num->bool).
                (\(t :num->bool).
                 ((((COND :bool->real->real->real)
                    (((~) :bool->bool)
                     ((((=) :(num->bool)->(num->bool)->bool)
                       ((((INTER) :(num->bool)->(num->bool)->num->bool)
                         (s :num->bool)) (t :num->bool)))
                      (EMPTY :num->bool))))
                   ((real_of_num :num->real)
                    ((NUMERAL :num->num) (_0 :num))))
                  (((real_pow :real->num->real)
                    ((real_neg :real->real)
                     ((real_of_num :num->real)
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                   ((CARD :(num#num->bool)->num)
                    ((GSPEC :(num#num->bool)->num#num->bool)
                     (\(v :num#num).
                      (((?) :(num->bool)->bool)
                       (\(i :num).
                        (((?) :(num->bool)->bool)
                         (\(j :num).
                          ((((SETSPEC :num#num->bool->num#num->bool)
                             (v :num#num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool) (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                ((dimindex :(N->bool)->num)
                                 (UNIV :N->bool)))))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool) (j :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 ((dimindex :(N->bool)->num)
                                  (UNIV :N->bool)))))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num)) (s :num->bool)))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (j :num)) (t :num->bool)))
                                ((((>) :num->num->bool) (i :num))
                                 (j :num)))))))
                           ((((,) :num->num->num#num) (i :num)) (j :num))))))))))))))
               (s :num->bool)) (t :num->bool)))
            (((\(s :num->bool).
               (\(t :num->bool).
                ((((COND :bool->real->real->real)
                   (((~) :bool->bool)
                    ((((=) :(num->bool)->(num->bool)->bool)
                      ((((INTER) :(num->bool)->(num->bool)->num->bool)
                        (s :num->bool)) (t :num->bool)))
                     (EMPTY :num->bool))))
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) (_0 :num))))
                 (((real_pow :real->num->real)
                   ((real_neg :real->real)
                    ((real_of_num :num->real)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((CARD :(num#num->bool)->num)
                   ((GSPEC :(num#num->bool)->num#num->bool)
                    (\(v :num#num).
                     (((?) :(num->bool)->bool)
                      (\(i :num).
                       (((?) :(num->bool)->bool)
                        (\(j :num).
                         ((((SETSPEC :num#num->bool->num#num->bool)
                            (v :num#num))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (i :num))
                              ((((..) :num->num->num->bool)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))
                               ((dimindex :(N->bool)->num)
                                (UNIV :N->bool)))))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool) (j :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                ((dimindex :(N->bool)->num)
                                 (UNIV :N->bool)))))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool) (i :num))
                                (s :num->bool)))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (j :num)) (t :num->bool)))
                               ((((>) :num->num->bool) (i :num))
                                (j :num)))))))
                          ((((,) :num->num->num#num) (i :num)) (j :num))))))))))))))
              ((((UNION) :(num->bool)->(num->bool)->num->bool)
                (s :num->bool)) (t :num->bool))) (u :num->bool)))))))))))) [sufficient2] by SIMP_TAC
    [UNION_SUBSET;
    UNION_ASSOC;
    SET_RULE `s INTER (t UNION u) = (s INTER t) UNION (s INTER u)`;
    SET_RULE `(t UNION u) INTER s = (t INTER s) UNION (u INTER s)`], sufficient3;
  forall (x :real^(N)multivector) y z.
      Product
      (\s t.
           if ~(s INTER t = {})
           then &0
           else -- &1 pow
                CARD
                {i,j | i IN 1..dimindex (:N) /\
                       j IN 1..dimindex (:N) /\
                       i IN s /\
                       j IN t /\
                       i > j})
      (UNION)
      (x :real^(N)multivector)
      (Product
       (\s t.
            if ~(s INTER t = {})
            then &0
            else -- &1 pow
                 CARD
                 {i,j | i IN 1..dimindex (:N) /\
                        j IN 1..dimindex (:N) /\
                        i IN s /\
                        j IN t /\
                        i > j})
       (UNION)
       y
      z) =
      Product
      (\s t.
           if ~(s INTER t = {})
           then &0
           else -- &1 pow
                CARD
                {i,j | i IN 1..dimindex (:N) /\
                       j IN 1..dimindex (:N) /\
                       i IN s /\
                       j IN t /\
                       i > j})
      (UNION)
      (Product
       (\s t.
            if ~(s INTER t = {})
            then &0
            else -- &1 pow
                 CARD
                 {i,j | i IN 1..dimindex (:N) /\
                        j IN 1..dimindex (:N) /\
                        i IN s /\
                        j IN t /\
                        i > j})
       (UNION)
       (x :real^(N)multivector)
      y)
      z [sufficient] by MATCH_MP_TAC PRODUCT_ASSOCIATIVE, sufficient2;
qed by REWRITE_TAC [OUTER], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Inner product.                                                            *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("inner",(20,"right"));;

let inner = new_definition
 `!x y:real^(N)multivector.
    x inner y =
        Product (\s t. if s = {} \/ t = {} \/
                          ~((s DIFF t) = {} /\ ~(t DIFF s = {}))
                       then &0
                       else --(&1) pow CARD {i,j | i IN 1..dimindex(:N) /\
                                                   j IN 1..dimindex(:N) /\
                                                   i IN s /\ j IN t /\ i > j})
                (\s t. (s DIFF t) UNION (t DIFF s))
                x y`;;

let BILINEAR_INNER = Miz3_inline.prove
 (`bilinear(inner)`,
  ("@binding:Multivariate/clifford.ml:571:4:BILINEAR_INNER:0", {miz|(bilinear :(real^(?287543)multivector->real^(?287543)multivector->real^(?287543)multivector)->bool)
(inner) by (REWRITE_TAC [REWRITE_RULE [GSYM FUN_EQ_THM; ETA_AX] inner] THEN MATCH_ACCEPT_TAC BILINEAR_PRODUCT);
|miz}));;

let INNER_LADD = (Miz3_inline.theorem "@binding:Multivariate/clifford.ml:576:4:INNER_LADD:0" {miz|(!(x :real^(?287543)multivector).
 !y z. vector_add x y inner z = vector_add (x inner z) (y inner z)) [1] by exec_tactic "MIZ3_HOL_RULE ((MATCH_MP BILINEAR_LADD) (SPEC_ALL BILINEAR_INNER))";
|miz});;
let INNER_RADD = (Miz3_inline.theorem "@binding:Multivariate/clifford.ml:577:4:INNER_RADD:0" {miz|(!(x :real^(?287543)multivector).
 !y z. x inner vector_add y z = vector_add (x inner y) (x inner z)) [1] by exec_tactic "MIZ3_HOL_RULE ((MATCH_MP BILINEAR_RADD) (SPEC_ALL BILINEAR_INNER))";
|miz});;
let INNER_LMUL = (Miz3_inline.theorem "@binding:Multivariate/clifford.ml:578:4:INNER_LMUL:0" {miz|!c (x :real^(?287543)multivector) y.
    c % (x :real^(?287543)multivector) inner y =
    c % ((x :real^(?287543)multivector) inner y) [1] by exec_tactic "MIZ3_HOL_RULE ((MATCH_MP BILINEAR_LMUL) (SPEC_ALL BILINEAR_INNER))";
|miz});;
let INNER_RMUL = (Miz3_inline.theorem "@binding:Multivariate/clifford.ml:579:4:INNER_RMUL:0" {miz|!c (x :real^(?287543)multivector) y.
    (x :real^(?287543)multivector) inner c % y =
    c % ((x :real^(?287543)multivector) inner y) [1] by exec_tactic "MIZ3_HOL_RULE ((MATCH_MP BILINEAR_RMUL) (SPEC_ALL BILINEAR_INNER))";
|miz});;
let INNER_LNEG = (Miz3_inline.theorem "@binding:Multivariate/clifford.ml:580:4:INNER_LNEG:0" {miz|(!(x :real^(?287543)multivector).
 !y. vector_neg x inner y = vector_neg (x inner y)) [1] by exec_tactic "MIZ3_HOL_RULE ((MATCH_MP BILINEAR_LNEG) (SPEC_ALL BILINEAR_INNER))";
|miz});;
let INNER_RNEG = (Miz3_inline.theorem "@binding:Multivariate/clifford.ml:581:4:INNER_RNEG:0" {miz|(!(x :real^(?287543)multivector).
 !y. x inner vector_neg y = vector_neg (x inner y)) [1] by exec_tactic "MIZ3_HOL_RULE ((MATCH_MP BILINEAR_RNEG) (SPEC_ALL BILINEAR_INNER))";
|miz});;
let INNER_LZERO = (Miz3_inline.theorem "@binding:Multivariate/clifford.ml:582:4:INNER_LZERO:0" {miz|(!(x :real^(?287543)multivector). vec 0 inner x = vec 0) [1] by exec_tactic "MIZ3_HOL_RULE ((MATCH_MP BILINEAR_LZERO) (SPEC_ALL BILINEAR_INNER))";
|miz});;
let INNER_RZERO = (Miz3_inline.theorem "@binding:Multivariate/clifford.ml:583:4:INNER_RZERO:0" {miz|(!(x :real^(?287543)multivector). x inner vec 0 = vec 0) [1] by exec_tactic "MIZ3_HOL_RULE ((MATCH_MP BILINEAR_RZERO) (SPEC_ALL BILINEAR_INNER))";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Actions of products on basis and singleton basis.                         *)
(* ------------------------------------------------------------------------- *)

let PRODUCT_MBASIS = Miz3_inline.prove
 (`!s t. Product mult op (mbasis s) (mbasis t) :real^(N)multivector =
            if s SUBSET 1..dimindex(:N) /\ t SUBSET 1..dimindex(:N)
            then mult s t % mbasis(op s t)
            else vec 0`,
  ("@binding:Multivariate/clifford.ml:589:4:PRODUCT_MBASIS:0", {miz|parameter mult be (num->bool)->(num->bool)->real;
parameter op be (num->bool)->(num->bool)->num->bool;
!s t. ((Product :((num->bool)->(num->bool)->real)->((num->bool)->(num->bool)->num->bool)->real^(N)multivector->real^(N)multivector->real^(N)multivector)
mult
op
(mbasis s)
(mbasis t) =
(if s SUBSET 1..dimindex (:N) /\ t SUBSET 1..dimindex (:N)
 then mult s t % mbasis (op s t)
 else vec 0))
proof
  let s t be num->bool;
  ((((=) :real^(N)multivector->real^(N)multivector->bool)
    (((vsum :((num->bool)->bool)->((num->bool)->real^(N)multivector)->real^(N)multivector)
      ((GSPEC :((num->bool)->bool)->(num->bool)->bool)
       (\(v :num->bool).
        (((?) :((num->bool)->bool)->bool)
         (\(s :num->bool).
          ((((SETSPEC :(num->bool)->bool->(num->bool)->bool)
             (v :num->bool))
            ((((SUBSET) :(num->bool)->(num->bool)->bool) (s :num->bool))
             ((((..) :num->num->num->bool)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
           (s :num->bool)))))))
     (\(x :num->bool).
      (((vsum :((num->bool)->bool)->((num->bool)->real^(N)multivector)->real^(N)multivector)
        ((GSPEC :((num->bool)->bool)->(num->bool)->bool)
         (\(v :num->bool).
          (((?) :((num->bool)->bool)->bool)
           (\(s :num->bool).
            ((((SETSPEC :(num->bool)->bool->(num->bool)->bool)
               (v :num->bool))
              ((((SUBSET) :(num->bool)->(num->bool)->bool)
                (s :num->bool))
               ((((..) :num->num->num->bool)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
             (s :num->bool)))))))
       (\(x' :num->bool).
        ((((%) :real->real^(N)multivector->real^(N)multivector)
          ((((COND :bool->real->real->real)
             ((((=) :(num->bool)->(num->bool)->bool) (x' :num->bool))
              (t :num->bool)))
            ((((COND :bool->real->real->real)
               ((((=) :(num->bool)->(num->bool)->bool) (x :num->bool))
                (s :num->bool)))
              (((mult :(num->bool)->(num->bool)->real) (x :num->bool))
               (x' :num->bool)))
             ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))
           ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))
         ((mbasis :(num->bool)->real^(N)multivector)
          (((op :(num->bool)->(num->bool)->num->bool) (x :num->bool))
           (x' :num->bool)))))))))
   ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
      ((((/\) :bool->bool->bool)
        ((((SUBSET) :(num->bool)->(num->bool)->bool) (s :num->bool))
         ((((..) :num->num->num->bool)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
       ((((SUBSET) :(num->bool)->(num->bool)->bool) (t :num->bool))
        ((((..) :num->num->num->bool)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
         ((dimindex :(N->bool)->num) (UNIV :N->bool))))))
     ((((%) :real->real^(N)multivector->real^(N)multivector)
       (((mult :(num->bool)->(num->bool)->real) (s :num->bool))
        (t :num->bool)))
      ((mbasis :(num->bool)->real^(N)multivector)
       (((op :(num->bool)->(num->bool)->num->bool) (s :num->bool))
        (t :num->bool)))))
    ((vec :num->real^(N)multivector) ((NUMERAL :num->num) (_0 :num))))) [sufficient3] by REPEAT
    (then_
       (then_
          (then_
             (then_
                (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [COND_RAND])
                (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [COND_RATOR]))
             (SIMP_TAC
                [VECTOR_MUL_LZERO; COND_ID; VSUM_DELTA; IN_ELIM_THM; VSUM_0]))
          (ASM_CASES_TAC `t SUBSET 1..dimindex(:N)`))
       (ASM_REWRITE_TAC []));
  ((((=) :real^(N)multivector->real^(N)multivector->bool)
    (((vsum :((num->bool)->bool)->((num->bool)->real^(N)multivector)->real^(N)multivector)
      ((GSPEC :((num->bool)->bool)->(num->bool)->bool)
       (\(v :num->bool).
        (((?) :((num->bool)->bool)->bool)
         (\(s :num->bool).
          ((((SETSPEC :(num->bool)->bool->(num->bool)->bool)
             (v :num->bool))
            ((((SUBSET) :(num->bool)->(num->bool)->bool) (s :num->bool))
             ((((..) :num->num->num->bool)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
           (s :num->bool)))))))
     (\(x :num->bool).
      (((vsum :((num->bool)->bool)->((num->bool)->real^(N)multivector)->real^(N)multivector)
        ((GSPEC :((num->bool)->bool)->(num->bool)->bool)
         (\(v :num->bool).
          (((?) :((num->bool)->bool)->bool)
           (\(s :num->bool).
            ((((SETSPEC :(num->bool)->bool->(num->bool)->bool)
               (v :num->bool))
              ((((SUBSET) :(num->bool)->(num->bool)->bool)
                (s :num->bool))
               ((((..) :num->num->num->bool)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
             (s :num->bool)))))))
       (\(x' :num->bool).
        ((((%) :real->real^(N)multivector->real^(N)multivector)
          (((real_mul :real->real->real)
            ((((COND :bool->real->real->real)
               ((((=) :(num->bool)->(num->bool)->bool) (x :num->bool))
                (s :num->bool)))
              ((real_of_num :num->real)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
             ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))
           (((real_mul :real->real->real)
             ((((COND :bool->real->real->real)
                ((((=) :(num->bool)->(num->bool)->bool) (x' :num->bool))
                 (t :num->bool)))
               ((real_of_num :num->real)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))
            (((mult :(num->bool)->(num->bool)->real) (x :num->bool))
             (x' :num->bool)))))
         ((mbasis :(num->bool)->real^(N)multivector)
          (((op :(num->bool)->(num->bool)->num->bool) (x :num->bool))
           (x' :num->bool)))))))))
   ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
      ((((/\) :bool->bool->bool)
        ((((SUBSET) :(num->bool)->(num->bool)->bool) (s :num->bool))
         ((((..) :num->num->num->bool)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
       ((((SUBSET) :(num->bool)->(num->bool)->bool) (t :num->bool))
        ((((..) :num->num->num->bool)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
         ((dimindex :(N->bool)->num) (UNIV :N->bool))))))
     ((((%) :real->real^(N)multivector->real^(N)multivector)
       (((mult :(num->bool)->(num->bool)->real) (s :num->bool))
        (t :num->bool)))
      ((mbasis :(num->bool)->real^(N)multivector)
       (((op :(num->bool)->(num->bool)->num->bool) (s :num->bool))
        (t :num->bool)))))
    ((vec :num->real^(N)multivector) ((NUMERAL :num->num) (_0 :num))))) [sufficient2] by REWRITE_TAC
    [REAL_ARITH
       `(if p then &1 else &0) * (if q then &1 else &0) * x =
      if q then if p then x else &0 else &0`], sufficient3;
  ((((=) :real^(N)multivector->real^(N)multivector->bool)
    (((vsum :((num->bool)->bool)->((num->bool)->real^(N)multivector)->real^(N)multivector)
      ((GSPEC :((num->bool)->bool)->(num->bool)->bool)
       (\(v :num->bool).
        (((?) :((num->bool)->bool)->bool)
         (\(s :num->bool).
          ((((SETSPEC :(num->bool)->bool->(num->bool)->bool)
             (v :num->bool))
            ((((SUBSET) :(num->bool)->(num->bool)->bool) (s :num->bool))
             ((((..) :num->num->num->bool)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
           (s :num->bool)))))))
     (\(s' :num->bool).
      (((vsum :((num->bool)->bool)->((num->bool)->real^(N)multivector)->real^(N)multivector)
        ((GSPEC :((num->bool)->bool)->(num->bool)->bool)
         (\(v :num->bool).
          (((?) :((num->bool)->bool)->bool)
           (\(s :num->bool).
            ((((SETSPEC :(num->bool)->bool->(num->bool)->bool)
               (v :num->bool))
              ((((SUBSET) :(num->bool)->(num->bool)->bool)
                (s :num->bool))
               ((((..) :num->num->num->bool)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
             (s :num->bool)))))))
       (\(t' :num->bool).
        ((((%) :real->real^(N)multivector->real^(N)multivector)
          (((real_mul :real->real->real)
            (((($$) :real^(N)multivector->(num->bool)->real)
              ((mbasis :(num->bool)->real^(N)multivector) (s :num->bool)))
             (s' :num->bool)))
           (((real_mul :real->real->real)
             (((($$) :real^(N)multivector->(num->bool)->real)
               ((mbasis :(num->bool)->real^(N)multivector)
                (t :num->bool))) (t' :num->bool)))
            (((mult :(num->bool)->(num->bool)->real) (s' :num->bool))
             (t' :num->bool)))))
         ((mbasis :(num->bool)->real^(N)multivector)
          (((op :(num->bool)->(num->bool)->num->bool) (s' :num->bool))
           (t' :num->bool)))))))))
   ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
      ((((/\) :bool->bool->bool)
        ((((SUBSET) :(num->bool)->(num->bool)->bool) (s :num->bool))
         ((((..) :num->num->num->bool)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
       ((((SUBSET) :(num->bool)->(num->bool)->bool) (t :num->bool))
        ((((..) :num->num->num->bool)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
         ((dimindex :(N->bool)->num) (UNIV :N->bool))))))
     ((((%) :real->real^(N)multivector->real^(N)multivector)
       (((mult :(num->bool)->(num->bool)->real) (s :num->bool))
        (t :num->bool)))
      ((mbasis :(num->bool)->real^(N)multivector)
       (((op :(num->bool)->(num->bool)->num->bool) (s :num->bool))
        (t :num->bool)))))
    ((vec :num->real^(N)multivector) ((NUMERAL :num->num) (_0 :num))))) [sufficient] by SIMP_TAC [MULTIVECTOR_MUL_COMPONENT; MBASIS_COMPONENT], sufficient2;
qed by REWRITE_TAC [Product_DEF], sufficient;
|miz}));;

let PRODUCT_MBASIS_SING = Miz3_inline.prove
 (`!i j. Product mult op (mbasis{i}) (mbasis{j}) :real^(N)multivector =
            if i IN 1..dimindex(:N) /\ j IN 1..dimindex(:N)
            then mult {i} {j} % mbasis(op {i} {j})
            else vec 0`,
  ("@binding:Multivariate/clifford.ml:605:4:PRODUCT_MBASIS_SING:0", {miz|parameter mult be (num->bool)->(num->bool)->real;
parameter op be (num->bool)->(num->bool)->num->bool;
!i j. ((Product :((num->bool)->(num->bool)->real)->((num->bool)->(num->bool)->num->bool)->real^(N)multivector->real^(N)multivector->real^(N)multivector)
mult
op
(mbasis {i})
(mbasis {j}) =
(if i IN 1..dimindex (:N) /\ j IN 1..dimindex (:N)
 then mult {i} {j} % mbasis (op {i} {j})
 else vec 0)) by REWRITE_TAC [PRODUCT_MBASIS; SET_RULE `{x} SUBSET s <=> x IN s`];
|miz}));;

let GEOM_MBASIS = Miz3_inline.prove
 (`!s t. mbasis s * mbasis t :real^(N)multivector =
                if s SUBSET 1..dimindex(:N) /\ t SUBSET 1..dimindex(:N)
                then --(&1) pow CARD {i,j | i IN s /\ j IN t /\ i > j} %
                     mbasis((s DIFF t) UNION (t DIFF s))
                else vec 0`,
  ("@binding:Multivariate/clifford.ml:612:4:GEOM_MBASIS:0", {miz|!s t. (((((=) :real^(N)multivector->real^(N)multivector->bool)
  (((geom_mul :real^(N)multivector->real^(N)multivector->real^(N)multivector)
    ((mbasis :(num->bool)->real^(N)multivector) (s :num->bool)))
   ((mbasis :(num->bool)->real^(N)multivector) (t :num->bool))))
 ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
    ((((/\) :bool->bool->bool)
      ((((SUBSET) :(num->bool)->(num->bool)->bool) (s :num->bool))
       ((((..) :num->num->num->bool)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
        ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
     ((((SUBSET) :(num->bool)->(num->bool)->bool) (t :num->bool))
      ((((..) :num->num->num->bool)
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
       ((dimindex :(N->bool)->num) (UNIV :N->bool))))))
   ((((%) :real->real^(N)multivector->real^(N)multivector)
     (((real_pow :real->num->real)
       ((real_neg :real->real)
        ((real_of_num :num->real)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
      ((CARD :(num#num->bool)->num)
       ((GSPEC :(num#num->bool)->num#num->bool)
        (\(v :num#num).
         (((?) :(num->bool)->bool)
          (\(i :num).
           (((?) :(num->bool)->bool)
            (\(j :num).
             ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
               ((((/\) :bool->bool->bool)
                 ((((IN) :num->(num->bool)->bool) (i :num))
                  (s :num->bool)))
                ((((/\) :bool->bool->bool)
                  ((((IN) :num->(num->bool)->bool) (j :num))
                   (t :num->bool)))
                 ((((>) :num->num->bool) (i :num)) (j :num)))))
              ((((,) :num->num->num#num) (i :num)) (j :num))))))))))))
    ((mbasis :(num->bool)->real^(N)multivector)
     ((((UNION) :(num->bool)->(num->bool)->num->bool)
       ((((DIFF) :(num->bool)->(num->bool)->num->bool) (s :num->bool))
        (t :num->bool)))
      ((((DIFF) :(num->bool)->(num->bool)->num->bool) (t :num->bool))
       (s :num->bool))))))
  ((vec :num->real^(N)multivector) ((NUMERAL :num->num) (_0 :num))))))
proof
  let s t be num->bool;
  ((((=) :real^(N)multivector->real^(N)multivector->bool)
    ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
       ((((/\) :bool->bool->bool)
         ((((SUBSET) :(num->bool)->(num->bool)->bool) (s :num->bool))
          ((((..) :num->num->num->bool)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
           ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
        ((((SUBSET) :(num->bool)->(num->bool)->bool) (t :num->bool))
         ((((..) :num->num->num->bool)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          ((dimindex :(N->bool)->num) (UNIV :N->bool))))))
      ((((%) :real->real^(N)multivector->real^(N)multivector)
        (((real_pow :real->num->real)
          ((real_neg :real->real)
           ((real_of_num :num->real)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
         ((CARD :(num#num->bool)->num)
          ((GSPEC :(num#num->bool)->num#num->bool)
           (\(v :num#num).
            (((?) :(num->bool)->bool)
             (\(i :num).
              (((?) :(num->bool)->bool)
               (\(j :num).
                ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (i :num))
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                      ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (j :num))
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))
                       ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (i :num))
                       (s :num->bool)))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (j :num))
                        (t :num->bool)))
                      ((((>) :num->num->bool) (i :num)) (j :num)))))))
                 ((((,) :num->num->num#num) (i :num)) (j :num))))))))))))
       ((mbasis :(num->bool)->real^(N)multivector)
        ((((UNION) :(num->bool)->(num->bool)->num->bool)
          ((((DIFF) :(num->bool)->(num->bool)->num->bool) (s :num->bool))
           (t :num->bool)))
         ((((DIFF) :(num->bool)->(num->bool)->num->bool) (t :num->bool))
          (s :num->bool))))))
     ((vec :num->real^(N)multivector) ((NUMERAL :num->num) (_0 :num)))))
   ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
      ((((/\) :bool->bool->bool)
        ((((SUBSET) :(num->bool)->(num->bool)->bool) (s :num->bool))
         ((((..) :num->num->num->bool)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
       ((((SUBSET) :(num->bool)->(num->bool)->bool) (t :num->bool))
        ((((..) :num->num->num->bool)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
         ((dimindex :(N->bool)->num) (UNIV :N->bool))))))
     ((((%) :real->real^(N)multivector->real^(N)multivector)
       (((real_pow :real->num->real)
         ((real_neg :real->real)
          ((real_of_num :num->real)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
        ((CARD :(num#num->bool)->num)
         ((GSPEC :(num#num->bool)->num#num->bool)
          (\(v :num#num).
           (((?) :(num->bool)->bool)
            (\(i :num).
             (((?) :(num->bool)->bool)
              (\(j :num).
               ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (i :num))
                    (s :num->bool)))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (j :num))
                     (t :num->bool)))
                   ((((>) :num->num->bool) (i :num)) (j :num)))))
                ((((,) :num->num->num#num) (i :num)) (j :num))))))))))))
      ((mbasis :(num->bool)->real^(N)multivector)
       ((((UNION) :(num->bool)->(num->bool)->num->bool)
         ((((DIFF) :(num->bool)->(num->bool)->num->bool) (s :num->bool))
          (t :num->bool)))
        ((((DIFF) :(num->bool)->(num->bool)->num->bool) (t :num->bool))
         (s :num->bool))))))
    ((vec :num->real^(N)multivector) ((NUMERAL :num->num) (_0 :num))))) [sufficient]
  proof
    cases;
    suppose s SUBSET 1..dimindex (:N) /\ t SUBSET 1..dimindex (:N) [case_hyp];
      {i,j | i IN 1..dimindex (:N) /\
             j IN 1..dimindex (:N) /\
             i IN s /\
             j IN t /\
             i > j} =
      {i,j | i IN s /\ j IN t /\ i > j} [sufficient6] by (REWRITE_TAC [EXTENSION; IN_ELIM_PAIR_THM; FORALL_PAIR_THM] THEN ASM_MESON_TAC [SUBSET]), case_hyp;
      CARD
      {i,j | i IN 1..dimindex (:N) /\
             j IN 1..dimindex (:N) /\
             i IN s /\
             j IN t /\
             i > j} =
      CARD {i,j | i IN s /\ j IN t /\ i > j} [sufficient5] by AP_TERM_TAC, sufficient6;
      -- &1 pow
      CARD
      {i,j | i IN 1..dimindex (:N) /\
             j IN 1..dimindex (:N) /\
             i IN s /\
             j IN t /\
             i > j} =
      -- &1 pow CARD {i,j | i IN s /\ j IN t /\ i > j} [sufficient4] by AP_TERM_TAC, sufficient5;
      ((%) :real->real^(N)multivector->real^(N)multivector)
      (-- &1 pow
       CARD
       {i,j | i IN 1..dimindex (:N) /\
              j IN 1..dimindex (:N) /\
              i IN s /\
              j IN t /\
              i > j}) =
      ((%) :real->real^(N)multivector->real^(N)multivector)
      (-- &1 pow CARD {i,j | i IN s /\ j IN t /\ i > j}) [sufficient3] by AP_TERM_TAC, sufficient4;
      ((((=) :real^(N)multivector->real^(N)multivector->bool)
        ((((%) :real->real^(N)multivector->real^(N)multivector)
          (((real_pow :real->num->real)
            ((real_neg :real->real)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((CARD :(num#num->bool)->num)
            ((GSPEC :(num#num->bool)->num#num->bool)
             (\(v :num#num).
              (((?) :(num->bool)->bool)
               (\(i :num).
                (((?) :(num->bool)->bool)
                 (\(j :num).
                  ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (i :num))
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                        ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (j :num))
                        ((((..) :num->num->num->bool)
                          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                         ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (i :num))
                         (s :num->bool)))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (j :num))
                          (t :num->bool)))
                        ((((>) :num->num->bool) (i :num)) (j :num)))))))
                   ((((,) :num->num->num#num) (i :num)) (j :num))))))))))))
         ((mbasis :(num->bool)->real^(N)multivector)
          ((((UNION) :(num->bool)->(num->bool)->num->bool)
            ((((DIFF) :(num->bool)->(num->bool)->num->bool) (s :num->bool))
             (t :num->bool)))
           ((((DIFF) :(num->bool)->(num->bool)->num->bool) (t :num->bool))
            (s :num->bool))))))
       ((((%) :real->real^(N)multivector->real^(N)multivector)
         (((real_pow :real->num->real)
           ((real_neg :real->real)
            ((real_of_num :num->real)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          ((CARD :(num#num->bool)->num)
           ((GSPEC :(num#num->bool)->num#num->bool)
            (\(v :num#num).
             (((?) :(num->bool)->bool)
              (\(i :num).
               (((?) :(num->bool)->bool)
                (\(j :num).
                 ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (i :num))
                      (s :num->bool)))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (j :num))
                       (t :num->bool)))
                     ((((>) :num->num->bool) (i :num)) (j :num)))))
                  ((((,) :num->num->num#num) (i :num)) (j :num))))))))))))
        ((mbasis :(num->bool)->real^(N)multivector)
         ((((UNION) :(num->bool)->(num->bool)->num->bool)
           ((((DIFF) :(num->bool)->(num->bool)->num->bool) (s :num->bool))
            (t :num->bool)))
          ((((DIFF) :(num->bool)->(num->bool)->num->bool) (t :num->bool))
           (s :num->bool)))))) [sufficient2] by AP_THM_TAC, case_hyp, sufficient3;
      ((((=) :real^(N)multivector->real^(N)multivector->bool)
        ((((%) :real->real^(N)multivector->real^(N)multivector)
          (((real_pow :real->num->real)
            ((real_neg :real->real)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((CARD :(num#num->bool)->num)
            ((GSPEC :(num#num->bool)->num#num->bool)
             (\(v :num#num).
              (((?) :(num->bool)->bool)
               (\(i :num).
                (((?) :(num->bool)->bool)
                 (\(j :num).
                  ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (i :num))
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                        ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (j :num))
                        ((((..) :num->num->num->bool)
                          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                         ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (i :num))
                         (s :num->bool)))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (j :num))
                          (t :num->bool)))
                        ((((>) :num->num->bool) (i :num)) (j :num)))))))
                   ((((,) :num->num->num#num) (i :num)) (j :num))))))))))))
         ((mbasis :(num->bool)->real^(N)multivector)
          ((((UNION) :(num->bool)->(num->bool)->num->bool)
            ((((DIFF) :(num->bool)->(num->bool)->num->bool) (s :num->bool))
             (t :num->bool)))
           ((((DIFF) :(num->bool)->(num->bool)->num->bool) (t :num->bool))
            (s :num->bool))))))
       ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
          (T :bool))
         ((((%) :real->real^(N)multivector->real^(N)multivector)
           (((real_pow :real->num->real)
             ((real_neg :real->real)
              ((real_of_num :num->real)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            ((CARD :(num#num->bool)->num)
             ((GSPEC :(num#num->bool)->num#num->bool)
              (\(v :num#num).
               (((?) :(num->bool)->bool)
                (\(i :num).
                 (((?) :(num->bool)->bool)
                  (\(j :num).
                   ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (i :num))
                        (s :num->bool)))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (j :num))
                         (t :num->bool)))
                       ((((>) :num->num->bool) (i :num)) (j :num)))))
                    ((((,) :num->num->num#num) (i :num)) (j :num))))))))))))
          ((mbasis :(num->bool)->real^(N)multivector)
           ((((UNION) :(num->bool)->(num->bool)->num->bool)
             ((((DIFF) :(num->bool)->(num->bool)->num->bool) (s :num->bool))
              (t :num->bool)))
            ((((DIFF) :(num->bool)->(num->bool)->num->bool) (t :num->bool))
             (s :num->bool))))))
        ((vec :num->real^(N)multivector) ((NUMERAL :num->num) (_0 :num))))) [reduced] by ASM_REWRITE_TAC [], case_hyp, sufficient2;
    qed by REWRITE_TAC, case_hyp, reduced;
    suppose ~(s SUBSET 1..dimindex (:N) /\ t SUBSET 1..dimindex (:N)) [case_hyp2];
    qed by REWRITE_TAC, case_hyp2;
  end;
qed by REWRITE_TAC [geom_mul; PRODUCT_MBASIS], sufficient;
|miz}));;

let GEOM_MBASIS_SING = Miz3_inline.prove
 (`!i j. mbasis{i} * mbasis{j} :real^(N)multivector =
                if i IN 1..dimindex(:N) /\ j IN 1..dimindex(:N)
                then if i = j then mbasis{}
                     else if i < j then mbasis{i,j}
                     else --(mbasis{i,j})
                else vec 0`,
  ("@binding:Multivariate/clifford.ml:624:4:GEOM_MBASIS_SING:0", {miz|!i j. ((mbasis :(num->bool)->real^(N)multivector) {i} *
(mbasis :(num->bool)->real^(N)multivector) {j} =
(if i IN 1..dimindex (:N) /\ j IN 1..dimindex (:N)
 then if i = j
      then (mbasis :(num->bool)->real^(N)multivector) {}
      else if i < j
           then (mbasis :(num->bool)->real^(N)multivector) {i, j}
           else --(mbasis :(num->bool)->real^(N)multivector) {i, j}
 else vec 0))
proof
  let i j be num;
  ((((=) :real^(N)multivector->real^(N)multivector->bool)
    ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
       ((((/\) :bool->bool->bool)
         ((((IN) :num->(num->bool)->bool) (i :num))
          ((((..) :num->num->num->bool)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
           ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
        ((((IN) :num->(num->bool)->bool) (j :num))
         ((((..) :num->num->num->bool)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          ((dimindex :(N->bool)->num) (UNIV :N->bool))))))
      ((((%) :real->real^(N)multivector->real^(N)multivector)
        (((real_pow :real->num->real)
          ((real_neg :real->real)
           ((real_of_num :num->real)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
         ((CARD :(num#num->bool)->num)
          ((GSPEC :(num#num->bool)->num#num->bool)
           (\(v :num#num).
            (((?) :(num->bool)->bool)
             (\(i' :num).
              (((?) :(num->bool)->bool)
               (\(j' :num).
                ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (i' :num))
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                      ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (j' :num))
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))
                       ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (i' :num))
                       ((((INSERT) :num->(num->bool)->num->bool)
                         (i :num)) (EMPTY :num->bool))))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (j' :num))
                        ((((INSERT) :num->(num->bool)->num->bool)
                          (j :num)) (EMPTY :num->bool))))
                      ((((>) :num->num->bool) (i' :num)) (j' :num)))))))
                 ((((,) :num->num->num#num) (i' :num)) (j' :num))))))))))))
       ((mbasis :(num->bool)->real^(N)multivector)
        ((((UNION) :(num->bool)->(num->bool)->num->bool)
          ((((DIFF) :(num->bool)->(num->bool)->num->bool)
            ((((INSERT) :num->(num->bool)->num->bool) (i :num))
             (EMPTY :num->bool)))
           ((((INSERT) :num->(num->bool)->num->bool) (j :num))
            (EMPTY :num->bool))))
         ((((DIFF) :(num->bool)->(num->bool)->num->bool)
           ((((INSERT) :num->(num->bool)->num->bool) (j :num))
            (EMPTY :num->bool)))
          ((((INSERT) :num->(num->bool)->num->bool) (i :num))
           (EMPTY :num->bool)))))))
     ((vec :num->real^(N)multivector) ((NUMERAL :num->num) (_0 :num)))))
   ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
      ((((/\) :bool->bool->bool)
        ((((IN) :num->(num->bool)->bool) (i :num))
         ((((..) :num->num->num->bool)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
       ((((IN) :num->(num->bool)->bool) (j :num))
        ((((..) :num->num->num->bool)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
         ((dimindex :(N->bool)->num) (UNIV :N->bool))))))
     ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
        ((((=) :num->num->bool) (i :num)) (j :num)))
       ((mbasis :(num->bool)->real^(N)multivector) (EMPTY :num->bool)))
      ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
         ((((<) :num->num->bool) (i :num)) (j :num)))
        ((mbasis :(num->bool)->real^(N)multivector)
         ((((INSERT) :num->(num->bool)->num->bool) (i :num))
          ((((INSERT) :num->(num->bool)->num->bool) (j :num))
           (EMPTY :num->bool)))))
       ((vector_neg :real^(N)multivector->real^(N)multivector)
        ((mbasis :(num->bool)->real^(N)multivector)
         ((((INSERT) :num->(num->bool)->num->bool) (i :num))
          ((((INSERT) :num->(num->bool)->num->bool) (j :num))
           (EMPTY :num->bool))))))))
    ((vec :num->real^(N)multivector) ((NUMERAL :num->num) (_0 :num))))) [sufficient]
  proof
    cases;
    suppose i IN 1..dimindex (:N) /\ j IN 1..dimindex (:N) [case_hyp];
      {i',j' | i' IN 1..dimindex (:N) /\
               j' IN 1..dimindex (:N) /\
               i' = i /\
               j' = j /\
               i' > j'} =
      (if i > j then {(i,j)} else {}) [first]
      proof
        forall p1 p2.
            p1 IN 1..dimindex (:N) /\
            p2 IN 1..dimindex (:N) /\
            p1 = i /\
            p2 = j /\
            p1 > p2 <=>
            p1,p2 IN (if i > j then {(i,j)} else {}) [sufficient3]
        proof
          cases;
          suppose i > j [case_hyp2];
            forall p1 p2.
                p1 IN 1..dimindex (:N) /\
                p2 IN 1..dimindex (:N) /\
                p1 = i /\
                p2 = j /\
                p1 > p2 <=>
                p1,p2 IN {(i,j)} [reduced2] by (ASM_REWRITE_TAC [IN_SING; NOT_IN_EMPTY; PAIR_EQ] THEN ASM_MESON_TAC [LT_REFL]), case_hyp, case_hyp2;
          qed by REWRITE_TAC, case_hyp2, reduced2;
          suppose ~(i > j) [case_hyp3];
            forall p1 p2.
                p1 IN 1..dimindex (:N) /\
                p2 IN 1..dimindex (:N) /\
                p1 = i /\
                p2 = j /\
                p1 > p2 <=>
                p1,p2 IN {} [reduced3] by (ASM_REWRITE_TAC [IN_SING; NOT_IN_EMPTY; PAIR_EQ] THEN ASM_MESON_TAC [LT_REFL]), case_hyp, case_hyp3;
          qed by REWRITE_TAC, case_hyp3, reduced3;
        end;
      qed by REWRITE_TAC [EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_SING], sufficient3;
      ((((=) :real^(N)multivector->real^(N)multivector->bool)
        ((((%) :real->real^(N)multivector->real^(N)multivector)
          (((real_pow :real->num->real)
            ((real_neg :real->real)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((CARD :(num#num->bool)->num)
            ((((COND :bool->(num#num->bool)->(num#num->bool)->num#num->bool)
               ((((>) :num->num->bool) (i :num)) (j :num)))
              ((((INSERT) :num#num->(num#num->bool)->num#num->bool)
                ((((,) :num->num->num#num) (i :num)) (j :num)))
               (EMPTY :num#num->bool))) (EMPTY :num#num->bool)))))
         ((mbasis :(num->bool)->real^(N)multivector)
          ((((UNION) :(num->bool)->(num->bool)->num->bool)
            ((((DIFF) :(num->bool)->(num->bool)->num->bool)
              ((((INSERT) :num->(num->bool)->num->bool) (i :num))
               (EMPTY :num->bool)))
             ((((INSERT) :num->(num->bool)->num->bool) (j :num))
              (EMPTY :num->bool))))
           ((((DIFF) :(num->bool)->(num->bool)->num->bool)
             ((((INSERT) :num->(num->bool)->num->bool) (j :num))
              (EMPTY :num->bool)))
            ((((INSERT) :num->(num->bool)->num->bool) (i :num))
             (EMPTY :num->bool)))))))
       ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
          ((((=) :num->num->bool) (i :num)) (j :num)))
         ((mbasis :(num->bool)->real^(N)multivector) (EMPTY :num->bool)))
        ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
           ((((<) :num->num->bool) (i :num)) (j :num)))
          ((mbasis :(num->bool)->real^(N)multivector)
           ((((INSERT) :num->(num->bool)->num->bool) (i :num))
            ((((INSERT) :num->(num->bool)->num->bool) (j :num))
             (EMPTY :num->bool)))))
         ((vector_neg :real^(N)multivector->real^(N)multivector)
          ((mbasis :(num->bool)->real^(N)multivector)
           ((((INSERT) :num->(num->bool)->num->bool) (i :num))
            ((((INSERT) :num->(num->bool)->num->bool) (j :num))
             (EMPTY :num->bool)))))))) [second]
      proof
        cases;
        suppose i = j [case_hyp4];
          (mbasis :(num->bool)->real^(N)multivector)
          ({j} DIFF {j} UNION {j} DIFF {j}) =
          (mbasis :(num->bool)->real^(N)multivector) {} [sufficient5] by (AP_TERM_TAC THEN SET_TAC []), case_hyp, case_hyp4;
          -- &1 pow (CARD :(num#num->bool)->num) {} %
          (mbasis :(num->bool)->real^(N)multivector)
          ({j} DIFF {j} UNION {j} DIFF {j}) =
          (mbasis :(num->bool)->real^(N)multivector) {} [sufficient4] by REWRITE_TAC [CARD_CLAUSES; real_pow; VECTOR_MUL_LID], sufficient5;
        qed by ASM_REWRITE_TAC [GT; LT_REFL], case_hyp, case_hyp4, sufficient4;
        suppose ~(i = j) [case_hyp5];
          ((((=) :real^(N)multivector->real^(N)multivector->bool)
            ((((%) :real->real^(N)multivector->real^(N)multivector)
              (((real_pow :real->num->real)
                ((real_neg :real->real)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((CARD :(num#num->bool)->num)
                ((((COND :bool->(num#num->bool)->(num#num->bool)->num#num->bool)
                   (((~) :bool->bool)
                    ((((<) :num->num->bool) (i :num)) (j :num))))
                  ((((INSERT) :num#num->(num#num->bool)->num#num->bool)
                    ((((,) :num->num->num#num) (i :num)) (j :num)))
                   (EMPTY :num#num->bool))) (EMPTY :num#num->bool)))))
             ((mbasis :(num->bool)->real^(N)multivector)
              ((((INSERT) :num->(num->bool)->num->bool) (i :num))
               ((((INSERT) :num->(num->bool)->num->bool) (j :num))
                (EMPTY :num->bool))))))
           ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
              ((((<) :num->num->bool) (i :num)) (j :num)))
             ((mbasis :(num->bool)->real^(N)multivector)
              ((((INSERT) :num->(num->bool)->num->bool) (i :num))
               ((((INSERT) :num->(num->bool)->num->bool) (j :num))
                (EMPTY :num->bool)))))
            ((vector_neg :real^(N)multivector->real^(N)multivector)
             ((mbasis :(num->bool)->real^(N)multivector)
              ((((INSERT) :num->(num->bool)->num->bool) (i :num))
               ((((INSERT) :num->(num->bool)->num->bool) (j :num))
                (EMPTY :num->bool))))))) [sufficient8]
          proof
            cases;
            suppose i < j [case_hyp6];
            qed by ASM_SIMP_TAC
              [CARD_CLAUSES; real_pow; VECTOR_MUL_LID; FINITE_RULES; NOT_IN_EMPTY], case_hyp6;
            suppose ~(i < j) [case_hyp7];
            qed by (ASM_SIMP_TAC
              [CARD_CLAUSES; real_pow; VECTOR_MUL_LID; FINITE_RULES; NOT_IN_EMPTY] THEN VECTOR_ARITH_TAC), case_hyp, case_hyp5, case_hyp7;
          end;
          ((((=) :real^(N)multivector->real^(N)multivector->bool)
            ((((%) :real->real^(N)multivector->real^(N)multivector)
              (((real_pow :real->num->real)
                ((real_neg :real->real)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((CARD :(num#num->bool)->num)
                ((((COND :bool->(num#num->bool)->(num#num->bool)->num#num->bool)
                   ((((<) :num->num->bool) (j :num)) (i :num)))
                  ((((INSERT) :num#num->(num#num->bool)->num#num->bool)
                    ((((,) :num->num->num#num) (i :num)) (j :num)))
                   (EMPTY :num#num->bool))) (EMPTY :num#num->bool)))))
             ((mbasis :(num->bool)->real^(N)multivector)
              ((((INSERT) :num->(num->bool)->num->bool) (i :num))
               ((((INSERT) :num->(num->bool)->num->bool) (j :num))
                (EMPTY :num->bool))))))
           ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
              ((((<) :num->num->bool) (i :num)) (j :num)))
             ((mbasis :(num->bool)->real^(N)multivector)
              ((((INSERT) :num->(num->bool)->num->bool) (i :num))
               ((((INSERT) :num->(num->bool)->num->bool) (j :num))
                (EMPTY :num->bool)))))
            ((vector_neg :real^(N)multivector->real^(N)multivector)
             ((mbasis :(num->bool)->real^(N)multivector)
              ((((INSERT) :num->(num->bool)->num->bool) (i :num))
               ((((INSERT) :num->(num->bool)->num->bool) (j :num))
                (EMPTY :num->bool))))))) [sufficient7] by FIRST_ASSUM
            ((o) SUBST1_TAC
               (MATCH_MP
                  (ARITH_RULE (parse_term "~(i:num = j) ==> (j < i <=> ~(i < j))")))), case_hyp, case_hyp5, sufficient8;
          ((((=) :real^(N)multivector->real^(N)multivector->bool)
            ((((%) :real->real^(N)multivector->real^(N)multivector)
              (((real_pow :real->num->real)
                ((real_neg :real->real)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((CARD :(num#num->bool)->num)
                ((((COND :bool->(num#num->bool)->(num#num->bool)->num#num->bool)
                   ((((<) :num->num->bool) (j :num)) (i :num)))
                  ((((INSERT) :num#num->(num#num->bool)->num#num->bool)
                    ((((,) :num->num->num#num) (i :num)) (j :num)))
                   (EMPTY :num#num->bool))) (EMPTY :num#num->bool)))))
             ((mbasis :(num->bool)->real^(N)multivector)
              ((((UNION) :(num->bool)->(num->bool)->num->bool)
                ((((DIFF) :(num->bool)->(num->bool)->num->bool)
                  ((((INSERT) :num->(num->bool)->num->bool) (i :num))
                   (EMPTY :num->bool)))
                 ((((INSERT) :num->(num->bool)->num->bool) (j :num))
                  (EMPTY :num->bool))))
               ((((DIFF) :(num->bool)->(num->bool)->num->bool)
                 ((((INSERT) :num->(num->bool)->num->bool) (j :num))
                  (EMPTY :num->bool)))
                ((((INSERT) :num->(num->bool)->num->bool) (i :num))
                 (EMPTY :num->bool)))))))
           ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
              ((((<) :num->num->bool) (i :num)) (j :num)))
             ((mbasis :(num->bool)->real^(N)multivector)
              ((((INSERT) :num->(num->bool)->num->bool) (i :num))
               ((((INSERT) :num->(num->bool)->num->bool) (j :num))
                (EMPTY :num->bool)))))
            ((vector_neg :real^(N)multivector->real^(N)multivector)
             ((mbasis :(num->bool)->real^(N)multivector)
              ((((INSERT) :num->(num->bool)->num->bool) (i :num))
               ((((INSERT) :num->(num->bool)->num->bool) (j :num))
                (EMPTY :num->bool))))))) [sufficient6] by ASM_SIMP_TAC
            [SET_RULE
               (parse_term "~(i = j) ==> ({i} DIFF {j}) UNION ({j} DIFF {i}) = {i,j}")], case_hyp, case_hyp5, sufficient7;
        qed by ASM_REWRITE_TAC [GT; LT_REFL], case_hyp, case_hyp5, sufficient6;
      end;
      ((((=) :real^(N)multivector->real^(N)multivector->bool)
        ((((%) :real->real^(N)multivector->real^(N)multivector)
          (((real_pow :real->num->real)
            ((real_neg :real->real)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((CARD :(num#num->bool)->num)
            ((GSPEC :(num#num->bool)->num#num->bool)
             (\(v :num#num).
              (((?) :(num->bool)->bool)
               (\(i' :num).
                (((?) :(num->bool)->bool)
                 (\(j' :num).
                  ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (i' :num))
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                        ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (j' :num))
                        ((((..) :num->num->num->bool)
                          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                         ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                      ((((/\) :bool->bool->bool)
                        ((((=) :num->num->bool) (i' :num)) (i :num)))
                       ((((/\) :bool->bool->bool)
                         ((((=) :num->num->bool) (j' :num)) (j :num)))
                        ((((>) :num->num->bool) (i' :num)) (j' :num)))))))
                   ((((,) :num->num->num#num) (i' :num)) (j' :num))))))))))))
         ((mbasis :(num->bool)->real^(N)multivector)
          ((((UNION) :(num->bool)->(num->bool)->num->bool)
            ((((DIFF) :(num->bool)->(num->bool)->num->bool)
              ((((INSERT) :num->(num->bool)->num->bool) (i :num))
               (EMPTY :num->bool)))
             ((((INSERT) :num->(num->bool)->num->bool) (j :num))
              (EMPTY :num->bool))))
           ((((DIFF) :(num->bool)->(num->bool)->num->bool)
             ((((INSERT) :num->(num->bool)->num->bool) (j :num))
              (EMPTY :num->bool)))
            ((((INSERT) :num->(num->bool)->num->bool) (i :num))
             (EMPTY :num->bool)))))))
       ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
          ((((=) :num->num->bool) (i :num)) (j :num)))
         ((mbasis :(num->bool)->real^(N)multivector) (EMPTY :num->bool)))
        ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
           ((((<) :num->num->bool) (i :num)) (j :num)))
          ((mbasis :(num->bool)->real^(N)multivector)
           ((((INSERT) :num->(num->bool)->num->bool) (i :num))
            ((((INSERT) :num->(num->bool)->num->bool) (j :num))
             (EMPTY :num->bool)))))
         ((vector_neg :real^(N)multivector->real^(N)multivector)
          ((mbasis :(num->bool)->real^(N)multivector)
           ((((INSERT) :num->(num->bool)->num->bool) (i :num))
            ((((INSERT) :num->(num->bool)->num->bool) (j :num))
             (EMPTY :num->bool)))))))) [sufficient2] by SUBGOAL_THEN
        (parse_term
           "{i',j' | i' IN 1 .. dimindex (:N) /\\\n             j' IN 1 .. dimindex (:N) /\\\n             i' = i /\\\n             j' = j /\\\n             i' > j'} =\n    if i > j then {(i,j)} else {}")
        SUBST1_TAC, case_hyp, first, second;
      ((((=) :real^(N)multivector->real^(N)multivector->bool)
        ((((%) :real->real^(N)multivector->real^(N)multivector)
          (((real_pow :real->num->real)
            ((real_neg :real->real)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((CARD :(num#num->bool)->num)
            ((GSPEC :(num#num->bool)->num#num->bool)
             (\(v :num#num).
              (((?) :(num->bool)->bool)
               (\(i' :num).
                (((?) :(num->bool)->bool)
                 (\(j' :num).
                  ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (i' :num))
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                        ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (j' :num))
                        ((((..) :num->num->num->bool)
                          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                         ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (i' :num))
                         ((((INSERT) :num->(num->bool)->num->bool) (i :num))
                          (EMPTY :num->bool))))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (j' :num))
                          ((((INSERT) :num->(num->bool)->num->bool) (j :num))
                           (EMPTY :num->bool))))
                        ((((>) :num->num->bool) (i' :num)) (j' :num)))))))
                   ((((,) :num->num->num#num) (i' :num)) (j' :num))))))))))))
         ((mbasis :(num->bool)->real^(N)multivector)
          ((((UNION) :(num->bool)->(num->bool)->num->bool)
            ((((DIFF) :(num->bool)->(num->bool)->num->bool)
              ((((INSERT) :num->(num->bool)->num->bool) (i :num))
               (EMPTY :num->bool)))
             ((((INSERT) :num->(num->bool)->num->bool) (j :num))
              (EMPTY :num->bool))))
           ((((DIFF) :(num->bool)->(num->bool)->num->bool)
             ((((INSERT) :num->(num->bool)->num->bool) (j :num))
              (EMPTY :num->bool)))
            ((((INSERT) :num->(num->bool)->num->bool) (i :num))
             (EMPTY :num->bool)))))))
       ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
          (T :bool))
         ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
            ((((=) :num->num->bool) (i :num)) (j :num)))
           ((mbasis :(num->bool)->real^(N)multivector) (EMPTY :num->bool)))
          ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
             ((((<) :num->num->bool) (i :num)) (j :num)))
            ((mbasis :(num->bool)->real^(N)multivector)
             ((((INSERT) :num->(num->bool)->num->bool) (i :num))
              ((((INSERT) :num->(num->bool)->num->bool) (j :num))
               (EMPTY :num->bool)))))
           ((vector_neg :real^(N)multivector->real^(N)multivector)
            ((mbasis :(num->bool)->real^(N)multivector)
             ((((INSERT) :num->(num->bool)->num->bool) (i :num))
              ((((INSERT) :num->(num->bool)->num->bool) (j :num))
               (EMPTY :num->bool))))))))
        ((vec :num->real^(N)multivector) ((NUMERAL :num->num) (_0 :num))))) [reduced] by ASM_REWRITE_TAC [IN_SING], case_hyp, sufficient2;
    qed by REWRITE_TAC, case_hyp, reduced;
    suppose ~(i IN 1..dimindex (:N) /\ j IN 1..dimindex (:N)) [case_hyp8];
    qed by REWRITE_TAC, case_hyp8;
  end;
qed by REWRITE_TAC [geom_mul; PRODUCT_MBASIS_SING], sufficient;
|miz}));;

let OUTER_MBASIS = Miz3_inline.prove
 (`!s t. (mbasis s) outer (mbasis t) :real^(N)multivector =
                if s SUBSET 1..dimindex(:N) /\ t SUBSET 1..dimindex(:N) /\
                   s INTER t = {}
                then --(&1) pow CARD {i,j | i IN s /\ j IN t /\ i > j} %
                     mbasis(s UNION t)
                else vec 0`,
  ("@binding:Multivariate/clifford.ml:658:4:OUTER_MBASIS:0", {miz|!s t. (((((=) :real^(N)multivector->real^(N)multivector->bool)
  ((((outer) :real^(N)multivector->real^(N)multivector->real^(N)multivector)
    ((mbasis :(num->bool)->real^(N)multivector) (s :num->bool)))
   ((mbasis :(num->bool)->real^(N)multivector) (t :num->bool))))
 ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
    ((((/\) :bool->bool->bool)
      ((((SUBSET) :(num->bool)->(num->bool)->bool) (s :num->bool))
       ((((..) :num->num->num->bool)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
        ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
     ((((/\) :bool->bool->bool)
       ((((SUBSET) :(num->bool)->(num->bool)->bool) (t :num->bool))
        ((((..) :num->num->num->bool)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
         ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
      ((((=) :(num->bool)->(num->bool)->bool)
        ((((INTER) :(num->bool)->(num->bool)->num->bool)
          (s :num->bool)) (t :num->bool))) (EMPTY :num->bool)))))
   ((((%) :real->real^(N)multivector->real^(N)multivector)
     (((real_pow :real->num->real)
       ((real_neg :real->real)
        ((real_of_num :num->real)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
      ((CARD :(num#num->bool)->num)
       ((GSPEC :(num#num->bool)->num#num->bool)
        (\(v :num#num).
         (((?) :(num->bool)->bool)
          (\(i :num).
           (((?) :(num->bool)->bool)
            (\(j :num).
             ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
               ((((/\) :bool->bool->bool)
                 ((((IN) :num->(num->bool)->bool) (i :num))
                  (s :num->bool)))
                ((((/\) :bool->bool->bool)
                  ((((IN) :num->(num->bool)->bool) (j :num))
                   (t :num->bool)))
                 ((((>) :num->num->bool) (i :num)) (j :num)))))
              ((((,) :num->num->num#num) (i :num)) (j :num))))))))))))
    ((mbasis :(num->bool)->real^(N)multivector)
     ((((UNION) :(num->bool)->(num->bool)->num->bool) (s :num->bool))
      (t :num->bool)))))
  ((vec :num->real^(N)multivector) ((NUMERAL :num->num) (_0 :num))))))
proof
  let s t be num->bool;
  ((((=) :real^(N)multivector->real^(N)multivector->bool)
    ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
       ((((/\) :bool->bool->bool)
         ((((SUBSET) :(num->bool)->(num->bool)->bool) (s :num->bool))
          ((((..) :num->num->num->bool)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
           ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
        ((((SUBSET) :(num->bool)->(num->bool)->bool) (t :num->bool))
         ((((..) :num->num->num->bool)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          ((dimindex :(N->bool)->num) (UNIV :N->bool))))))
      ((((%) :real->real^(N)multivector->real^(N)multivector)
        ((((COND :bool->real->real->real)
           (((~) :bool->bool)
            ((((=) :(num->bool)->(num->bool)->bool)
              ((((INTER) :(num->bool)->(num->bool)->num->bool)
                (s :num->bool)) (t :num->bool))) (EMPTY :num->bool))))
          ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
         (((real_pow :real->num->real)
           ((real_neg :real->real)
            ((real_of_num :num->real)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          ((CARD :(num#num->bool)->num)
           ((GSPEC :(num#num->bool)->num#num->bool)
            (\(v :num#num).
             (((?) :(num->bool)->bool)
              (\(i :num).
               (((?) :(num->bool)->bool)
                (\(j :num).
                 ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (i :num))
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))
                       ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (j :num))
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num))))
                        ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (i :num))
                        (s :num->bool)))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (j :num))
                         (t :num->bool)))
                       ((((>) :num->num->bool) (i :num)) (j :num)))))))
                  ((((,) :num->num->num#num) (i :num)) (j :num)))))))))))))
       ((mbasis :(num->bool)->real^(N)multivector)
        ((((UNION) :(num->bool)->(num->bool)->num->bool) (s :num->bool))
         (t :num->bool)))))
     ((vec :num->real^(N)multivector) ((NUMERAL :num->num) (_0 :num)))))
   ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
      ((((/\) :bool->bool->bool)
        ((((SUBSET) :(num->bool)->(num->bool)->bool) (s :num->bool))
         ((((..) :num->num->num->bool)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
       ((((/\) :bool->bool->bool)
         ((((SUBSET) :(num->bool)->(num->bool)->bool) (t :num->bool))
          ((((..) :num->num->num->bool)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
           ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
        ((((=) :(num->bool)->(num->bool)->bool)
          ((((INTER) :(num->bool)->(num->bool)->num->bool)
            (s :num->bool)) (t :num->bool))) (EMPTY :num->bool)))))
     ((((%) :real->real^(N)multivector->real^(N)multivector)
       (((real_pow :real->num->real)
         ((real_neg :real->real)
          ((real_of_num :num->real)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
        ((CARD :(num#num->bool)->num)
         ((GSPEC :(num#num->bool)->num#num->bool)
          (\(v :num#num).
           (((?) :(num->bool)->bool)
            (\(i :num).
             (((?) :(num->bool)->bool)
              (\(j :num).
               ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (i :num))
                    (s :num->bool)))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (j :num))
                     (t :num->bool)))
                   ((((>) :num->num->bool) (i :num)) (j :num)))))
                ((((,) :num->num->num#num) (i :num)) (j :num))))))))))))
      ((mbasis :(num->bool)->real^(N)multivector)
       ((((UNION) :(num->bool)->(num->bool)->num->bool) (s :num->bool))
        (t :num->bool)))))
    ((vec :num->real^(N)multivector) ((NUMERAL :num->num) (_0 :num))))) [sufficient]
  proof
    cases;
    suppose s INTER t = {} [case_hyp];
      ((((=) :real^(N)multivector->real^(N)multivector->bool)
        ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
           ((((/\) :bool->bool->bool)
             ((((SUBSET) :(num->bool)->(num->bool)->bool) (s :num->bool))
              ((((..) :num->num->num->bool)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
               ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
            ((((SUBSET) :(num->bool)->(num->bool)->bool) (t :num->bool))
             ((((..) :num->num->num->bool)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              ((dimindex :(N->bool)->num) (UNIV :N->bool))))))
          ((((%) :real->real^(N)multivector->real^(N)multivector)
            (((real_pow :real->num->real)
              ((real_neg :real->real)
               ((real_of_num :num->real)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
             ((CARD :(num#num->bool)->num)
              ((GSPEC :(num#num->bool)->num#num->bool)
               (\(v :num#num).
                (((?) :(num->bool)->bool)
                 (\(i :num).
                  (((?) :(num->bool)->bool)
                   (\(j :num).
                    ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (i :num))
                         ((((..) :num->num->num->bool)
                           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                          ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (j :num))
                          ((((..) :num->num->num->bool)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num))))
                           ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (i :num))
                           (s :num->bool)))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (j :num))
                            (t :num->bool)))
                          ((((>) :num->num->bool) (i :num)) (j :num)))))))
                     ((((,) :num->num->num#num) (i :num)) (j :num))))))))))))
           ((mbasis :(num->bool)->real^(N)multivector)
            ((((UNION) :(num->bool)->(num->bool)->num->bool) (s :num->bool))
             (t :num->bool)))))
         ((vec :num->real^(N)multivector) ((NUMERAL :num->num) (_0 :num)))))
       ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
          ((((/\) :bool->bool->bool)
            ((((SUBSET) :(num->bool)->(num->bool)->bool) (s :num->bool))
             ((((..) :num->num->num->bool)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
           ((((SUBSET) :(num->bool)->(num->bool)->bool) (t :num->bool))
            ((((..) :num->num->num->bool)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
             ((dimindex :(N->bool)->num) (UNIV :N->bool))))))
         ((((%) :real->real^(N)multivector->real^(N)multivector)
           (((real_pow :real->num->real)
             ((real_neg :real->real)
              ((real_of_num :num->real)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            ((CARD :(num#num->bool)->num)
             ((GSPEC :(num#num->bool)->num#num->bool)
              (\(v :num#num).
               (((?) :(num->bool)->bool)
                (\(i :num).
                 (((?) :(num->bool)->bool)
                  (\(j :num).
                   ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (i :num))
                        (s :num->bool)))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (j :num))
                         (t :num->bool)))
                       ((((>) :num->num->bool) (i :num)) (j :num)))))
                    ((((,) :num->num->num#num) (i :num)) (j :num))))))))))))
          ((mbasis :(num->bool)->real^(N)multivector)
           ((((UNION) :(num->bool)->(num->bool)->num->bool) (s :num->bool))
            (t :num->bool)))))
        ((vec :num->real^(N)multivector) ((NUMERAL :num->num) (_0 :num))))) [sufficient2]
      proof
        cases;
        suppose s SUBSET 1..dimindex (:N) /\ t SUBSET 1..dimindex (:N) [case_hyp2];
          {i,j | i IN 1..dimindex (:N) /\
                 j IN 1..dimindex (:N) /\
                 i IN s /\
                 j IN t /\
                 i > j} =
          {i,j | i IN s /\ j IN t /\ i > j} [sufficient7] by (REWRITE_TAC [EXTENSION; IN_ELIM_PAIR_THM; FORALL_PAIR_THM] THEN ASM_MESON_TAC [SUBSET]), case_hyp, case_hyp2;
          CARD
          {i,j | i IN 1..dimindex (:N) /\
                 j IN 1..dimindex (:N) /\
                 i IN s /\
                 j IN t /\
                 i > j} =
          CARD {i,j | i IN s /\ j IN t /\ i > j} [sufficient6] by AP_TERM_TAC, sufficient7;
          -- &1 pow
          CARD
          {i,j | i IN 1..dimindex (:N) /\
                 j IN 1..dimindex (:N) /\
                 i IN s /\
                 j IN t /\
                 i > j} =
          -- &1 pow CARD {i,j | i IN s /\ j IN t /\ i > j} [sufficient5] by AP_TERM_TAC, sufficient6;
          ((%) :real->real^(N)multivector->real^(N)multivector)
          (-- &1 pow
           CARD
           {i,j | i IN 1..dimindex (:N) /\
                  j IN 1..dimindex (:N) /\
                  i IN s /\
                  j IN t /\
                  i > j}) =
          ((%) :real->real^(N)multivector->real^(N)multivector)
          (-- &1 pow CARD {i,j | i IN s /\ j IN t /\ i > j}) [sufficient4] by AP_TERM_TAC, sufficient5;
          ((((=) :real^(N)multivector->real^(N)multivector->bool)
            ((((%) :real->real^(N)multivector->real^(N)multivector)
              (((real_pow :real->num->real)
                ((real_neg :real->real)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((CARD :(num#num->bool)->num)
                ((GSPEC :(num#num->bool)->num#num->bool)
                 (\(v :num#num).
                  (((?) :(num->bool)->bool)
                   (\(i :num).
                    (((?) :(num->bool)->bool)
                     (\(j :num).
                      ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (i :num))
                           ((((..) :num->num->num->bool)
                             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                            ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (j :num))
                            ((((..) :num->num->num->bool)
                              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                             ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (i :num))
                             (s :num->bool)))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (j :num))
                              (t :num->bool)))
                            ((((>) :num->num->bool) (i :num)) (j :num)))))))
                       ((((,) :num->num->num#num) (i :num)) (j :num))))))))))))
             ((mbasis :(num->bool)->real^(N)multivector)
              ((((UNION) :(num->bool)->(num->bool)->num->bool) (s :num->bool))
               (t :num->bool)))))
           ((((%) :real->real^(N)multivector->real^(N)multivector)
             (((real_pow :real->num->real)
               ((real_neg :real->real)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((CARD :(num#num->bool)->num)
               ((GSPEC :(num#num->bool)->num#num->bool)
                (\(v :num#num).
                 (((?) :(num->bool)->bool)
                  (\(i :num).
                   (((?) :(num->bool)->bool)
                    (\(j :num).
                     ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (i :num))
                          (s :num->bool)))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (j :num))
                           (t :num->bool)))
                         ((((>) :num->num->bool) (i :num)) (j :num)))))
                      ((((,) :num->num->num#num) (i :num)) (j :num))))))))))))
            ((mbasis :(num->bool)->real^(N)multivector)
             ((((UNION) :(num->bool)->(num->bool)->num->bool) (s :num->bool))
              (t :num->bool))))) [sufficient3] by AP_THM_TAC, case_hyp, case_hyp2, sufficient4;
          ((((=) :real^(N)multivector->real^(N)multivector->bool)
            ((((%) :real->real^(N)multivector->real^(N)multivector)
              (((real_pow :real->num->real)
                ((real_neg :real->real)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((CARD :(num#num->bool)->num)
                ((GSPEC :(num#num->bool)->num#num->bool)
                 (\(v :num#num).
                  (((?) :(num->bool)->bool)
                   (\(i :num).
                    (((?) :(num->bool)->bool)
                     (\(j :num).
                      ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (i :num))
                           ((((..) :num->num->num->bool)
                             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                            ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (j :num))
                            ((((..) :num->num->num->bool)
                              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                             ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (i :num))
                             (s :num->bool)))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (j :num))
                              (t :num->bool)))
                            ((((>) :num->num->bool) (i :num)) (j :num)))))))
                       ((((,) :num->num->num#num) (i :num)) (j :num))))))))))))
             ((mbasis :(num->bool)->real^(N)multivector)
              ((((UNION) :(num->bool)->(num->bool)->num->bool) (s :num->bool))
               (t :num->bool)))))
           ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
              (T :bool))
             ((((%) :real->real^(N)multivector->real^(N)multivector)
               (((real_pow :real->num->real)
                 ((real_neg :real->real)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                ((CARD :(num#num->bool)->num)
                 ((GSPEC :(num#num->bool)->num#num->bool)
                  (\(v :num#num).
                   (((?) :(num->bool)->bool)
                    (\(i :num).
                     (((?) :(num->bool)->bool)
                      (\(j :num).
                       ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (i :num))
                            (s :num->bool)))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (j :num))
                             (t :num->bool)))
                           ((((>) :num->num->bool) (i :num)) (j :num)))))
                        ((((,) :num->num->num#num) (i :num)) (j :num))))))))))))
              ((mbasis :(num->bool)->real^(N)multivector)
               ((((UNION) :(num->bool)->(num->bool)->num->bool) (s :num->bool))
                (t :num->bool)))))
            ((vec :num->real^(N)multivector) ((NUMERAL :num->num) (_0 :num))))) [reduced] by ASM_REWRITE_TAC [], case_hyp, case_hyp2, sufficient3;
        qed by REWRITE_TAC, case_hyp2, reduced;
        suppose ~(s SUBSET 1..dimindex (:N) /\ t SUBSET 1..dimindex (:N)) [case_hyp3];
        qed by REWRITE_TAC, case_hyp3;
      end;
    qed by ASM_REWRITE_TAC [VECTOR_MUL_LZERO; COND_ID], case_hyp, sufficient2;
    suppose ~(s INTER t = {}) [case_hyp4];
    qed by ASM_REWRITE_TAC [VECTOR_MUL_LZERO; COND_ID], case_hyp4;
  end;
qed by REWRITE_TAC [OUTER; PRODUCT_MBASIS], sufficient;
|miz}));;

let OUTER_MBASIS_SING = Miz3_inline.prove
 (`!i j. mbasis{i} outer mbasis{j} :real^(N)multivector =
                if i IN 1..dimindex(:N) /\ j IN 1..dimindex(:N) /\ ~(i = j)
                then if i < j then mbasis{i,j} else --(mbasis{i,j})
                else vec 0`,
  ("@binding:Multivariate/clifford.ml:673:4:OUTER_MBASIS_SING:0", {miz|!i j. ((mbasis :(num->bool)->real^(N)multivector) {i} outer
(mbasis :(num->bool)->real^(N)multivector) {j} =
(if i IN 1..dimindex (:N) /\ j IN 1..dimindex (:N) /\ ~(i = j)
 then if i < j
      then (mbasis :(num->bool)->real^(N)multivector) {i, j}
      else --(mbasis :(num->bool)->real^(N)multivector) {i, j}
 else vec 0))
proof
  let i j be num;
  ((((=) :real^(N)multivector->real^(N)multivector->bool)
    ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
       ((((/\) :bool->bool->bool)
         ((((IN) :num->(num->bool)->bool) (i :num))
          ((((..) :num->num->num->bool)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
           ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
        ((((IN) :num->(num->bool)->bool) (j :num))
         ((((..) :num->num->num->bool)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          ((dimindex :(N->bool)->num) (UNIV :N->bool))))))
      ((((%) :real->real^(N)multivector->real^(N)multivector)
        ((((COND :bool->real->real->real)
           ((((=) :num->num->bool) (i :num)) (j :num)))
          ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
         (((real_pow :real->num->real)
           ((real_neg :real->real)
            ((real_of_num :num->real)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          ((CARD :(num#num->bool)->num)
           ((GSPEC :(num#num->bool)->num#num->bool)
            (\(v :num#num).
             (((?) :(num->bool)->bool)
              (\(i' :num).
               (((?) :(num->bool)->bool)
                (\(j' :num).
                 ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (i' :num))
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))
                       ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (j' :num))
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num))))
                        ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (i' :num))
                        ((((INSERT) :num->(num->bool)->num->bool)
                          (i :num)) (EMPTY :num->bool))))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (j' :num))
                         ((((INSERT) :num->(num->bool)->num->bool)
                           (j :num)) (EMPTY :num->bool))))
                       ((((>) :num->num->bool) (i' :num)) (j' :num)))))))
                  ((((,) :num->num->num#num) (i' :num)) (j' :num)))))))))))))
       ((mbasis :(num->bool)->real^(N)multivector)
        ((((UNION) :(num->bool)->(num->bool)->num->bool)
          ((((INSERT) :num->(num->bool)->num->bool) (i :num))
           (EMPTY :num->bool)))
         ((((INSERT) :num->(num->bool)->num->bool) (j :num))
          (EMPTY :num->bool))))))
     ((vec :num->real^(N)multivector) ((NUMERAL :num->num) (_0 :num)))))
   ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
      ((((/\) :bool->bool->bool)
        ((((IN) :num->(num->bool)->bool) (i :num))
         ((((..) :num->num->num->bool)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
       ((((/\) :bool->bool->bool)
         ((((IN) :num->(num->bool)->bool) (j :num))
          ((((..) :num->num->num->bool)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
           ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
        (((~) :bool->bool) ((((=) :num->num->bool) (i :num)) (j :num))))))
     ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
        ((((<) :num->num->bool) (i :num)) (j :num)))
       ((mbasis :(num->bool)->real^(N)multivector)
        ((((INSERT) :num->(num->bool)->num->bool) (i :num))
         ((((INSERT) :num->(num->bool)->num->bool) (j :num))
          (EMPTY :num->bool)))))
      ((vector_neg :real^(N)multivector->real^(N)multivector)
       ((mbasis :(num->bool)->real^(N)multivector)
        ((((INSERT) :num->(num->bool)->num->bool) (i :num))
         ((((INSERT) :num->(num->bool)->num->bool) (j :num))
          (EMPTY :num->bool)))))))
    ((vec :num->real^(N)multivector) ((NUMERAL :num->num) (_0 :num))))) [sufficient2]
  proof
    cases;
    suppose i = j [case_hyp];
    qed by ASM_REWRITE_TAC [VECTOR_MUL_LZERO; COND_ID], case_hyp;
    suppose ~(i = j) [case_hyp2];
      ((((=) :real^(N)multivector->real^(N)multivector->bool)
        ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
           ((((/\) :bool->bool->bool)
             ((((IN) :num->(num->bool)->bool) (i :num))
              ((((..) :num->num->num->bool)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
               ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
            ((((IN) :num->(num->bool)->bool) (j :num))
             ((((..) :num->num->num->bool)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              ((dimindex :(N->bool)->num) (UNIV :N->bool))))))
          ((((%) :real->real^(N)multivector->real^(N)multivector)
            (((real_pow :real->num->real)
              ((real_neg :real->real)
               ((real_of_num :num->real)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
             ((CARD :(num#num->bool)->num)
              ((GSPEC :(num#num->bool)->num#num->bool)
               (\(v :num#num).
                (((?) :(num->bool)->bool)
                 (\(i' :num).
                  (((?) :(num->bool)->bool)
                   (\(j' :num).
                    ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (i' :num))
                         ((((..) :num->num->num->bool)
                           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                          ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (j' :num))
                          ((((..) :num->num->num->bool)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num))))
                           ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (i' :num))
                           ((((INSERT) :num->(num->bool)->num->bool)
                             (i :num)) (EMPTY :num->bool))))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (j' :num))
                            ((((INSERT) :num->(num->bool)->num->bool)
                              (j :num)) (EMPTY :num->bool))))
                          ((((>) :num->num->bool) (i' :num)) (j' :num)))))))
                     ((((,) :num->num->num#num) (i' :num)) (j' :num))))))))))))
           ((mbasis :(num->bool)->real^(N)multivector)
            ((((UNION) :(num->bool)->(num->bool)->num->bool)
              ((((INSERT) :num->(num->bool)->num->bool) (i :num))
               (EMPTY :num->bool)))
             ((((INSERT) :num->(num->bool)->num->bool) (j :num))
              (EMPTY :num->bool))))))
         ((vec :num->real^(N)multivector) ((NUMERAL :num->num) (_0 :num)))))
       ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
          ((((/\) :bool->bool->bool)
            ((((IN) :num->(num->bool)->bool) (i :num))
             ((((..) :num->num->num->bool)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
           ((((IN) :num->(num->bool)->bool) (j :num))
            ((((..) :num->num->num->bool)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
             ((dimindex :(N->bool)->num) (UNIV :N->bool))))))
         ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
            ((((<) :num->num->bool) (i :num)) (j :num)))
           ((mbasis :(num->bool)->real^(N)multivector)
            ((((INSERT) :num->(num->bool)->num->bool) (i :num))
             ((((INSERT) :num->(num->bool)->num->bool) (j :num))
              (EMPTY :num->bool)))))
          ((vector_neg :real^(N)multivector->real^(N)multivector)
           ((mbasis :(num->bool)->real^(N)multivector)
            ((((INSERT) :num->(num->bool)->num->bool) (i :num))
             ((((INSERT) :num->(num->bool)->num->bool) (j :num))
              (EMPTY :num->bool)))))))
        ((vec :num->real^(N)multivector) ((NUMERAL :num->num) (_0 :num))))) [sufficient3]
      proof
        cases;
        suppose i IN 1..dimindex (:N) /\ j IN 1..dimindex (:N) [case_hyp3];
          {i',j' | i' IN 1..dimindex (:N) /\
                   j' IN 1..dimindex (:N) /\
                   i' = i /\
                   j' = j /\
                   i' > j'} =
          (if i > j then {(i,j)} else {}) [first]
          proof
            forall p1 p2.
                p1 IN 1..dimindex (:N) /\
                p2 IN 1..dimindex (:N) /\
                p1 = i /\
                p2 = j /\
                p1 > p2 <=>
                p1,p2 IN (if i > j then {(i,j)} else {}) [sufficient5]
            proof
              cases;
              suppose i > j [case_hyp4];
                forall p1 p2.
                    p1 IN 1..dimindex (:N) /\
                    p2 IN 1..dimindex (:N) /\
                    p1 = i /\
                    p2 = j /\
                    p1 > p2 <=>
                    p1,p2 IN {(i,j)} [reduced2] by (ASM_REWRITE_TAC [IN_SING; NOT_IN_EMPTY; PAIR_EQ] THEN ASM_MESON_TAC [LT_REFL]), case_hyp2, case_hyp3, case_hyp4;
              qed by REWRITE_TAC, case_hyp4, reduced2;
              suppose ~(i > j) [case_hyp5];
                forall p1 p2.
                    p1 IN 1..dimindex (:N) /\
                    p2 IN 1..dimindex (:N) /\
                    p1 = i /\
                    p2 = j /\
                    p1 > p2 <=>
                    p1,p2 IN {} [reduced3] by (ASM_REWRITE_TAC [IN_SING; NOT_IN_EMPTY; PAIR_EQ] THEN ASM_MESON_TAC [LT_REFL]), case_hyp2, case_hyp3, case_hyp5;
              qed by REWRITE_TAC, case_hyp5, reduced3;
            end;
          qed by REWRITE_TAC [EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_SING], sufficient5;
          ((((=) :real^(N)multivector->real^(N)multivector->bool)
            ((((%) :real->real^(N)multivector->real^(N)multivector)
              (((real_pow :real->num->real)
                ((real_neg :real->real)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((CARD :(num#num->bool)->num)
                ((((COND :bool->(num#num->bool)->(num#num->bool)->num#num->bool)
                   ((((>) :num->num->bool) (i :num)) (j :num)))
                  ((((INSERT) :num#num->(num#num->bool)->num#num->bool)
                    ((((,) :num->num->num#num) (i :num)) (j :num)))
                   (EMPTY :num#num->bool))) (EMPTY :num#num->bool)))))
             ((mbasis :(num->bool)->real^(N)multivector)
              ((((UNION) :(num->bool)->(num->bool)->num->bool)
                ((((INSERT) :num->(num->bool)->num->bool) (i :num))
                 (EMPTY :num->bool)))
               ((((INSERT) :num->(num->bool)->num->bool) (j :num))
                (EMPTY :num->bool))))))
           ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
              ((((<) :num->num->bool) (i :num)) (j :num)))
             ((mbasis :(num->bool)->real^(N)multivector)
              ((((INSERT) :num->(num->bool)->num->bool) (i :num))
               ((((INSERT) :num->(num->bool)->num->bool) (j :num))
                (EMPTY :num->bool)))))
            ((vector_neg :real^(N)multivector->real^(N)multivector)
             ((mbasis :(num->bool)->real^(N)multivector)
              ((((INSERT) :num->(num->bool)->num->bool) (i :num))
               ((((INSERT) :num->(num->bool)->num->bool) (j :num))
                (EMPTY :num->bool))))))) [second]
          proof
            ((((=) :real^(N)multivector->real^(N)multivector->bool)
              ((((%) :real->real^(N)multivector->real^(N)multivector)
                (((real_pow :real->num->real)
                  ((real_neg :real->real)
                   ((real_of_num :num->real)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((CARD :(num#num->bool)->num)
                  ((((COND :bool->(num#num->bool)->(num#num->bool)->num#num->bool)
                     (((~) :bool->bool)
                      ((((<) :num->num->bool) (i :num)) (j :num))))
                    ((((INSERT) :num#num->(num#num->bool)->num#num->bool)
                      ((((,) :num->num->num#num) (i :num)) (j :num)))
                     (EMPTY :num#num->bool))) (EMPTY :num#num->bool)))))
               ((mbasis :(num->bool)->real^(N)multivector)
                ((((INSERT) :num->(num->bool)->num->bool) (i :num))
                 ((((INSERT) :num->(num->bool)->num->bool) (j :num))
                  (EMPTY :num->bool))))))
             ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
                ((((<) :num->num->bool) (i :num)) (j :num)))
               ((mbasis :(num->bool)->real^(N)multivector)
                ((((INSERT) :num->(num->bool)->num->bool) (i :num))
                 ((((INSERT) :num->(num->bool)->num->bool) (j :num))
                  (EMPTY :num->bool)))))
              ((vector_neg :real^(N)multivector->real^(N)multivector)
               ((mbasis :(num->bool)->real^(N)multivector)
                ((((INSERT) :num->(num->bool)->num->bool) (i :num))
                 ((((INSERT) :num->(num->bool)->num->bool) (j :num))
                  (EMPTY :num->bool))))))) [sufficient7]
            proof
              cases;
              suppose i < j [case_hyp6];
              qed by ASM_SIMP_TAC
                [CARD_CLAUSES; real_pow; VECTOR_MUL_LID; FINITE_RULES; NOT_IN_EMPTY], case_hyp6;
              suppose ~(i < j) [case_hyp7];
              qed by (ASM_SIMP_TAC
                [CARD_CLAUSES; real_pow; VECTOR_MUL_LID; FINITE_RULES; NOT_IN_EMPTY] THEN VECTOR_ARITH_TAC), case_hyp2, case_hyp3, case_hyp7;
            end;
            ((((=) :real^(N)multivector->real^(N)multivector->bool)
              ((((%) :real->real^(N)multivector->real^(N)multivector)
                (((real_pow :real->num->real)
                  ((real_neg :real->real)
                   ((real_of_num :num->real)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((CARD :(num#num->bool)->num)
                  ((((COND :bool->(num#num->bool)->(num#num->bool)->num#num->bool)
                     ((((<) :num->num->bool) (j :num)) (i :num)))
                    ((((INSERT) :num#num->(num#num->bool)->num#num->bool)
                      ((((,) :num->num->num#num) (i :num)) (j :num)))
                     (EMPTY :num#num->bool))) (EMPTY :num#num->bool)))))
               ((mbasis :(num->bool)->real^(N)multivector)
                ((((INSERT) :num->(num->bool)->num->bool) (i :num))
                 ((((INSERT) :num->(num->bool)->num->bool) (j :num))
                  (EMPTY :num->bool))))))
             ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
                ((((<) :num->num->bool) (i :num)) (j :num)))
               ((mbasis :(num->bool)->real^(N)multivector)
                ((((INSERT) :num->(num->bool)->num->bool) (i :num))
                 ((((INSERT) :num->(num->bool)->num->bool) (j :num))
                  (EMPTY :num->bool)))))
              ((vector_neg :real^(N)multivector->real^(N)multivector)
               ((mbasis :(num->bool)->real^(N)multivector)
                ((((INSERT) :num->(num->bool)->num->bool) (i :num))
                 ((((INSERT) :num->(num->bool)->num->bool) (j :num))
                  (EMPTY :num->bool))))))) [sufficient6] by FIRST_ASSUM
              ((o) SUBST1_TAC
                 (MATCH_MP
                    (ARITH_RULE (parse_term "~(i:num = j) ==> (j < i <=> ~(i < j))")))), case_hyp2, case_hyp3, sufficient7;
          qed by ASM_SIMP_TAC [GT; SET_RULE (parse_term "{i} UNION {j} = {i,j}")], case_hyp2, case_hyp3, sufficient6;
          ((((=) :real^(N)multivector->real^(N)multivector->bool)
            ((((%) :real->real^(N)multivector->real^(N)multivector)
              (((real_pow :real->num->real)
                ((real_neg :real->real)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((CARD :(num#num->bool)->num)
                ((GSPEC :(num#num->bool)->num#num->bool)
                 (\(v :num#num).
                  (((?) :(num->bool)->bool)
                   (\(i' :num).
                    (((?) :(num->bool)->bool)
                     (\(j' :num).
                      ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (i' :num))
                           ((((..) :num->num->num->bool)
                             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                            ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (j' :num))
                            ((((..) :num->num->num->bool)
                              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                             ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                          ((((/\) :bool->bool->bool)
                            ((((=) :num->num->bool) (i' :num)) (i :num)))
                           ((((/\) :bool->bool->bool)
                             ((((=) :num->num->bool) (j' :num)) (j :num)))
                            ((((>) :num->num->bool) (i' :num)) (j' :num)))))))
                       ((((,) :num->num->num#num) (i' :num)) (j' :num))))))))))))
             ((mbasis :(num->bool)->real^(N)multivector)
              ((((UNION) :(num->bool)->(num->bool)->num->bool)
                ((((INSERT) :num->(num->bool)->num->bool) (i :num))
                 (EMPTY :num->bool)))
               ((((INSERT) :num->(num->bool)->num->bool) (j :num))
                (EMPTY :num->bool))))))
           ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
              ((((<) :num->num->bool) (i :num)) (j :num)))
             ((mbasis :(num->bool)->real^(N)multivector)
              ((((INSERT) :num->(num->bool)->num->bool) (i :num))
               ((((INSERT) :num->(num->bool)->num->bool) (j :num))
                (EMPTY :num->bool)))))
            ((vector_neg :real^(N)multivector->real^(N)multivector)
             ((mbasis :(num->bool)->real^(N)multivector)
              ((((INSERT) :num->(num->bool)->num->bool) (i :num))
               ((((INSERT) :num->(num->bool)->num->bool) (j :num))
                (EMPTY :num->bool))))))) [sufficient4] by SUBGOAL_THEN
            (parse_term
               "{i',j' | i' IN 1 .. dimindex (:N) /\\\n             j' IN 1 .. dimindex (:N) /\\\n             i' = i /\\\n             j' = j /\\\n             i' > j'} =\n    if i > j then {(i,j)} else {}")
            SUBST1_TAC, case_hyp2, case_hyp3, first, second;
          ((((=) :real^(N)multivector->real^(N)multivector->bool)
            ((((%) :real->real^(N)multivector->real^(N)multivector)
              (((real_pow :real->num->real)
                ((real_neg :real->real)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((CARD :(num#num->bool)->num)
                ((GSPEC :(num#num->bool)->num#num->bool)
                 (\(v :num#num).
                  (((?) :(num->bool)->bool)
                   (\(i' :num).
                    (((?) :(num->bool)->bool)
                     (\(j' :num).
                      ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (i' :num))
                           ((((..) :num->num->num->bool)
                             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                            ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (j' :num))
                            ((((..) :num->num->num->bool)
                              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                             ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (i' :num))
                             ((((INSERT) :num->(num->bool)->num->bool) (i :num))
                              (EMPTY :num->bool))))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (j' :num))
                              ((((INSERT) :num->(num->bool)->num->bool) (j :num))
                               (EMPTY :num->bool))))
                            ((((>) :num->num->bool) (i' :num)) (j' :num)))))))
                       ((((,) :num->num->num#num) (i' :num)) (j' :num))))))))))))
             ((mbasis :(num->bool)->real^(N)multivector)
              ((((UNION) :(num->bool)->(num->bool)->num->bool)
                ((((INSERT) :num->(num->bool)->num->bool) (i :num))
                 (EMPTY :num->bool)))
               ((((INSERT) :num->(num->bool)->num->bool) (j :num))
                (EMPTY :num->bool))))))
           ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
              (T :bool))
             ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
                ((((<) :num->num->bool) (i :num)) (j :num)))
               ((mbasis :(num->bool)->real^(N)multivector)
                ((((INSERT) :num->(num->bool)->num->bool) (i :num))
                 ((((INSERT) :num->(num->bool)->num->bool) (j :num))
                  (EMPTY :num->bool)))))
              ((vector_neg :real^(N)multivector->real^(N)multivector)
               ((mbasis :(num->bool)->real^(N)multivector)
                ((((INSERT) :num->(num->bool)->num->bool) (i :num))
                 ((((INSERT) :num->(num->bool)->num->bool) (j :num))
                  (EMPTY :num->bool)))))))
            ((vec :num->real^(N)multivector) ((NUMERAL :num->num) (_0 :num))))) [reduced] by ASM_REWRITE_TAC [IN_SING], case_hyp2, case_hyp3, sufficient4;
        qed by REWRITE_TAC, case_hyp3, reduced;
        suppose ~(i IN 1..dimindex (:N) /\ j IN 1..dimindex (:N)) [case_hyp8];
        qed by REWRITE_TAC, case_hyp8;
      end;
    qed by ASM_REWRITE_TAC [VECTOR_MUL_LZERO; COND_ID], case_hyp2, sufficient3;
  end;
  ((((=) :real^(N)multivector->real^(N)multivector->bool)
    ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
       ((((/\) :bool->bool->bool)
         ((((IN) :num->(num->bool)->bool) (i :num))
          ((((..) :num->num->num->bool)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
           ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
        ((((IN) :num->(num->bool)->bool) (j :num))
         ((((..) :num->num->num->bool)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          ((dimindex :(N->bool)->num) (UNIV :N->bool))))))
      ((((%) :real->real^(N)multivector->real^(N)multivector)
        ((((COND :bool->real->real->real)
           (((~) :bool->bool)
            ((((=) :(num->bool)->(num->bool)->bool)
              ((((INTER) :(num->bool)->(num->bool)->num->bool)
                ((((INSERT) :num->(num->bool)->num->bool) (i :num))
                 (EMPTY :num->bool)))
               ((((INSERT) :num->(num->bool)->num->bool) (j :num))
                (EMPTY :num->bool)))) (EMPTY :num->bool))))
          ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
         (((real_pow :real->num->real)
           ((real_neg :real->real)
            ((real_of_num :num->real)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          ((CARD :(num#num->bool)->num)
           ((GSPEC :(num#num->bool)->num#num->bool)
            (\(v :num#num).
             (((?) :(num->bool)->bool)
              (\(i' :num).
               (((?) :(num->bool)->bool)
                (\(j' :num).
                 ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (i' :num))
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))
                       ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (j' :num))
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num))))
                        ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (i' :num))
                        ((((INSERT) :num->(num->bool)->num->bool)
                          (i :num)) (EMPTY :num->bool))))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (j' :num))
                         ((((INSERT) :num->(num->bool)->num->bool)
                           (j :num)) (EMPTY :num->bool))))
                       ((((>) :num->num->bool) (i' :num)) (j' :num)))))))
                  ((((,) :num->num->num#num) (i' :num)) (j' :num)))))))))))))
       ((mbasis :(num->bool)->real^(N)multivector)
        ((((UNION) :(num->bool)->(num->bool)->num->bool)
          ((((INSERT) :num->(num->bool)->num->bool) (i :num))
           (EMPTY :num->bool)))
         ((((INSERT) :num->(num->bool)->num->bool) (j :num))
          (EMPTY :num->bool))))))
     ((vec :num->real^(N)multivector) ((NUMERAL :num->num) (_0 :num)))))
   ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
      ((((/\) :bool->bool->bool)
        ((((IN) :num->(num->bool)->bool) (i :num))
         ((((..) :num->num->num->bool)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
       ((((/\) :bool->bool->bool)
         ((((IN) :num->(num->bool)->bool) (j :num))
          ((((..) :num->num->num->bool)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
           ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
        (((~) :bool->bool) ((((=) :num->num->bool) (i :num)) (j :num))))))
     ((((COND :bool->real^(N)multivector->real^(N)multivector->real^(N)multivector)
        ((((<) :num->num->bool) (i :num)) (j :num)))
       ((mbasis :(num->bool)->real^(N)multivector)
        ((((INSERT) :num->(num->bool)->num->bool) (i :num))
         ((((INSERT) :num->(num->bool)->num->bool) (j :num))
          (EMPTY :num->bool)))))
      ((vector_neg :real^(N)multivector->real^(N)multivector)
       ((mbasis :(num->bool)->real^(N)multivector)
        ((((INSERT) :num->(num->bool)->num->bool) (i :num))
         ((((INSERT) :num->(num->bool)->num->bool) (j :num))
          (EMPTY :num->bool)))))))
    ((vec :num->real^(N)multivector) ((NUMERAL :num->num) (_0 :num))))) [sufficient] by REWRITE_TAC [SET_RULE (parse_term "{i} INTER {j} = {} <=> ~(i = j)")], sufficient2;
qed by REWRITE_TAC [OUTER; PRODUCT_MBASIS_SING], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Some simple consequences.                                                 *)
(* ------------------------------------------------------------------------- *)

let OUTER_MBASIS_SKEWSYM = Miz3_inline.prove
 (`!i j. mbasis{i} outer mbasis{j} = --(mbasis{j} outer mbasis{i})`,
  ("@binding:Multivariate/clifford.ml:707:4:OUTER_MBASIS_SKEWSYM:0", {miz|!(i:num) (j:num).
    (mbasis:(num->bool)->real^(?288487)multivector) {(i:num)} outer
    (mbasis:(num->bool)->real^(?288487)multivector) {(j:num)} =
    (vector_neg:real^(?288487)multivector->real^(?288487)multivector)
    ((mbasis:(num->bool)->real^(?288487)multivector) {(j:num)} outer
     (mbasis:(num->bool)->real^(?288487)multivector) {(i:num)}) [1]
proof
  !(j:num) (i:num).
      (mbasis:(num->bool)->real^(?288487)multivector) {(i:num)} outer
      (mbasis:(num->bool)->real^(?288487)multivector) {(j:num)} =
      (vector_neg:real^(?288487)multivector->real^(?288487)multivector)
      ((mbasis:(num->bool)->real^(?288487)multivector) {(j:num)} outer
       (mbasis:(num->bool)->real^(?288487)multivector) {(i:num)}) [2]
  proof
    let j i be num;
    (i:num) = (j:num)
    ==> (if (i:num) IN 1..(dimindex:(?288487->bool)->num) (:?288487) /\
    (j:num) IN 1..(dimindex:(?288487->bool)->num) (:?288487) /\
    ~((i:num) = (j:num))
     then if (i:num) < (j:num)
     then (mbasis:(num->bool)->real^(?288487)multivector)
         {(i:num), (j:num)}
     else (vector_neg:real^(?288487)multivector->real^(?288487)multivector)
         ((mbasis:(num->bool)->real^(?288487)multivector)
         {(i:num), (j:num)})
     else (vec:num->real^(?288487)multivector) 0) =
    (vector_neg:real^(?288487)multivector->real^(?288487)multivector)
    (if (j:num) IN 1..(dimindex:(?288487->bool)->num) (:?288487) /\
    (i:num) IN 1..(dimindex:(?288487->bool)->num) (:?288487) /\
    ~((j:num) = (i:num))
     then if (j:num) < (i:num)
     then (mbasis:(num->bool)->real^(?288487)multivector)
         {(j:num), (i:num)}
     else (vector_neg:real^(?288487)multivector->real^(?288487)multivector)
         ((mbasis:(num->bool)->real^(?288487)multivector)
         {(j:num), (i:num)})
     else (vec:num->real^(?288487)multivector) 0) [3]
    proof
      assume (i:num) = (j:num) [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [VECTOR_NEG_0]),4;
    ~((i:num) = (j:num))
    ==> (if (i:num) IN 1..(dimindex:(?288487->bool)->num) (:?288487) /\
    (j:num) IN 1..(dimindex:(?288487->bool)->num) (:?288487) /\
    ~((i:num) = (j:num))
     then if (i:num) < (j:num)
     then (mbasis:(num->bool)->real^(?288487)multivector)
         {(i:num), (j:num)}
     else (vector_neg:real^(?288487)multivector->real^(?288487)multivector)
         ((mbasis:(num->bool)->real^(?288487)multivector)
         {(i:num), (j:num)})
     else (vec:num->real^(?288487)multivector) 0) =
    (vector_neg:real^(?288487)multivector->real^(?288487)multivector)
    (if (j:num) IN 1..(dimindex:(?288487->bool)->num) (:?288487) /\
    (i:num) IN 1..(dimindex:(?288487->bool)->num) (:?288487) /\
    ~((j:num) = (i:num))
     then if (j:num) < (i:num)
     then (mbasis:(num->bool)->real^(?288487)multivector)
         {(j:num), (i:num)}
     else (vector_neg:real^(?288487)multivector->real^(?288487)multivector)
         ((mbasis:(num->bool)->real^(?288487)multivector)
         {(j:num), (i:num)})
     else (vec:num->real^(?288487)multivector) 0) [5]
    proof
      assume ~((i:num) = (j:num)) [6];
      (i:num) < (j:num) /\ ~((j:num) < (i:num))
      ==> (if (i:num) IN 1..(dimindex:(?288487->bool)->num) (:?288487) /\
              (j:num) IN 1..(dimindex:(?288487->bool)->num) (:?288487)
           then if (i:num) < (j:num)
                then (mbasis:(num->bool)->real^(?288487)multivector)
                     {(i:num), (j:num)}
                else (vector_neg:real^(?288487)multivector->real^(?288487)multivector)
                     ((mbasis:(num->bool)->real^(?288487)multivector)
                     {(i:num), (j:num)})
           else (vec:num->real^(?288487)multivector) 0) =
          (vector_neg:real^(?288487)multivector->real^(?288487)multivector)
          (if (j:num) IN 1..(dimindex:(?288487->bool)->num) (:?288487) /\
              (i:num) IN 1..(dimindex:(?288487->bool)->num) (:?288487)
           then if (j:num) < (i:num)
                then (mbasis:(num->bool)->real^(?288487)multivector)
                     {(j:num), (i:num)}
                else (vector_neg:real^(?288487)multivector->real^(?288487)multivector)
                     ((mbasis:(num->bool)->real^(?288487)multivector)
                     {(j:num), (i:num)})
           else (vec:num->real^(?288487)multivector) 0) [7]
      proof
        assume (i:num) < (j:num) /\ ~((j:num) < (i:num)) [8];
        (i:num) IN 1..(dimindex:(?288487->bool)->num) (:?288487) /\
        (j:num) IN 1..(dimindex:(?288487->bool)->num) (:?288487)
        ==> (mbasis:(num->bool)->real^(?288487)multivector)
            {(i:num), (j:num)} =
            (vector_neg:real^(?288487)multivector->real^(?288487)multivector)
            (if (T:bool)
             then (vector_neg:real^(?288487)multivector->real^(?288487)multivector)
                  ((mbasis:(num->bool)->real^(?288487)multivector)
                  {(j:num), (i:num)})
             else (vec:num->real^(?288487)multivector) 0) [9]
        proof
          assume (i:num) IN
                 1..(dimindex:(?288487->bool)->num) (:?288487) /\
                 (j:num) IN
                 1..(dimindex:(?288487->bool)->num) (:?288487) [10];
          {(i:num), (j:num)} = {(j:num), (i:num)} [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (SET_TAC []),6,8,10;
          (mbasis:(num->bool)->real^(?288487)multivector)
          {(i:num), (j:num)} =
          (mbasis:(num->bool)->real^(?288487)multivector)
          {(j:num), (i:num)} [12]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT AP_TERM_TAC),6,8,10,11;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [VECTOR_NEG_NEG; VECTOR_NEG_0]),6,8,10,12;
        ~((i:num) IN 1..(dimindex:(?288487->bool)->num) (:?288487) /\
          (j:num) IN 1..(dimindex:(?288487->bool)->num) (:?288487))
        ==> (vec:num->real^(?288487)multivector) 0 =
            (vector_neg:real^(?288487)multivector->real^(?288487)multivector)
            (if (F:bool)
             then (vector_neg:real^(?288487)multivector->real^(?288487)multivector)
                  ((mbasis:(num->bool)->real^(?288487)multivector)
                  {(j:num), (i:num)})
             else (vec:num->real^(?288487)multivector) 0) [13]
        proof
          assume ~((i:num) IN
                   1..(dimindex:(?288487->bool)->num) (:?288487) /\
                   (j:num) IN
                   1..(dimindex:(?288487->bool)->num) (:?288487)) [14];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [VECTOR_NEG_NEG; VECTOR_NEG_0]),6,8,14;
        (if (i:num) IN 1..(dimindex:(?288487->bool)->num) (:?288487) /\
            (j:num) IN 1..(dimindex:(?288487->bool)->num) (:?288487)
         then (mbasis:(num->bool)->real^(?288487)multivector)
              {(i:num), (j:num)}
         else (vec:num->real^(?288487)multivector) 0) =
        (vector_neg:real^(?288487)multivector->real^(?288487)multivector)
        (if (i:num) IN 1..(dimindex:(?288487->bool)->num) (:?288487) /\
            (j:num) IN 1..(dimindex:(?288487->bool)->num) (:?288487)
         then (vector_neg:real^(?288487)multivector->real^(?288487)multivector)
              ((mbasis:(num->bool)->real^(?288487)multivector)
              {(j:num), (i:num)})
         else (vec:num->real^(?288487)multivector) 0) [15]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),6,8,9,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [CONJ_ACI]),6,8,15;
      (j:num) < (i:num) /\ ~((i:num) < (j:num))
      ==> (if (i:num) IN 1..(dimindex:(?288487->bool)->num) (:?288487) /\
              (j:num) IN 1..(dimindex:(?288487->bool)->num) (:?288487)
           then if (i:num) < (j:num)
                then (mbasis:(num->bool)->real^(?288487)multivector)
                     {(i:num), (j:num)}
                else (vector_neg:real^(?288487)multivector->real^(?288487)multivector)
                     ((mbasis:(num->bool)->real^(?288487)multivector)
                     {(i:num), (j:num)})
           else (vec:num->real^(?288487)multivector) 0) =
          (vector_neg:real^(?288487)multivector->real^(?288487)multivector)
          (if (j:num) IN 1..(dimindex:(?288487->bool)->num) (:?288487) /\
              (i:num) IN 1..(dimindex:(?288487->bool)->num) (:?288487)
           then if (j:num) < (i:num)
                then (mbasis:(num->bool)->real^(?288487)multivector)
                     {(j:num), (i:num)}
                else (vector_neg:real^(?288487)multivector->real^(?288487)multivector)
                     ((mbasis:(num->bool)->real^(?288487)multivector)
                     {(j:num), (i:num)})
           else (vec:num->real^(?288487)multivector) 0) [16]
      proof
        assume (j:num) < (i:num) /\ ~((i:num) < (j:num)) [17];
        (i:num) IN 1..(dimindex:(?288487->bool)->num) (:?288487) /\
        (j:num) IN 1..(dimindex:(?288487->bool)->num) (:?288487)
        ==> (vector_neg:real^(?288487)multivector->real^(?288487)multivector)
            ((mbasis:(num->bool)->real^(?288487)multivector)
            {(i:num), (j:num)}) =
            (vector_neg:real^(?288487)multivector->real^(?288487)multivector)
            (if (T:bool)
             then (mbasis:(num->bool)->real^(?288487)multivector)
                  {(j:num), (i:num)}
             else (vec:num->real^(?288487)multivector) 0) [18]
        proof
          assume (i:num) IN
                 1..(dimindex:(?288487->bool)->num) (:?288487) /\
                 (j:num) IN
                 1..(dimindex:(?288487->bool)->num) (:?288487) [19];
          {(i:num), (j:num)} = {(j:num), (i:num)} [20]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (SET_TAC []),6,17,19;
          (vector_neg:real^(?288487)multivector->real^(?288487)multivector)
          ((mbasis:(num->bool)->real^(?288487)multivector)
          {(i:num), (j:num)}) =
          (vector_neg:real^(?288487)multivector->real^(?288487)multivector)
          ((mbasis:(num->bool)->real^(?288487)multivector)
          {(j:num), (i:num)}) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT AP_TERM_TAC),6,17,19,20;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [VECTOR_NEG_NEG; VECTOR_NEG_0]),6,17,19,21;
        ~((i:num) IN 1..(dimindex:(?288487->bool)->num) (:?288487) /\
          (j:num) IN 1..(dimindex:(?288487->bool)->num) (:?288487))
        ==> (vec:num->real^(?288487)multivector) 0 =
            (vector_neg:real^(?288487)multivector->real^(?288487)multivector)
            (if (F:bool)
             then (mbasis:(num->bool)->real^(?288487)multivector)
                  {(j:num), (i:num)}
             else (vec:num->real^(?288487)multivector) 0) [22]
        proof
          assume ~((i:num) IN
                   1..(dimindex:(?288487->bool)->num) (:?288487) /\
                   (j:num) IN
                   1..(dimindex:(?288487->bool)->num) (:?288487)) [23];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [VECTOR_NEG_NEG; VECTOR_NEG_0]),6,17,23;
        (if (i:num) IN 1..(dimindex:(?288487->bool)->num) (:?288487) /\
            (j:num) IN 1..(dimindex:(?288487->bool)->num) (:?288487)
         then (vector_neg:real^(?288487)multivector->real^(?288487)multivector)
              ((mbasis:(num->bool)->real^(?288487)multivector)
              {(i:num), (j:num)})
         else (vec:num->real^(?288487)multivector) 0) =
        (vector_neg:real^(?288487)multivector->real^(?288487)multivector)
        (if (i:num) IN 1..(dimindex:(?288487->bool)->num) (:?288487) /\
            (j:num) IN 1..(dimindex:(?288487->bool)->num) (:?288487)
         then (mbasis:(num->bool)->real^(?288487)multivector)
              {(j:num), (i:num)}
         else (vec:num->real^(?288487)multivector) 0) [24]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),6,17,18,22;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [CONJ_ACI]),6,17,24;
      (if (i:num) IN 1..(dimindex:(?288487->bool)->num) (:?288487) /\
          (j:num) IN 1..(dimindex:(?288487->bool)->num) (:?288487)
       then if (i:num) < (j:num)
            then (mbasis:(num->bool)->real^(?288487)multivector)
                 {(i:num), (j:num)}
            else (vector_neg:real^(?288487)multivector->real^(?288487)multivector)
                 ((mbasis:(num->bool)->real^(?288487)multivector)
                 {(i:num), (j:num)})
       else (vec:num->real^(?288487)multivector) 0) =
      (vector_neg:real^(?288487)multivector->real^(?288487)multivector)
      (if (j:num) IN 1..(dimindex:(?288487->bool)->num) (:?288487) /\
          (i:num) IN 1..(dimindex:(?288487->bool)->num) (:?288487)
       then if (j:num) < (i:num)
            then (mbasis:(num->bool)->real^(?288487)multivector)
                 {(j:num), (i:num)}
            else (vector_neg:real^(?288487)multivector->real^(?288487)multivector)
                 ((mbasis:(num->bool)->real^(?288487)multivector)
                 {(j:num), (i:num)})
       else (vec:num->real^(?288487)multivector) 0) [25]
        by MIZ3_HOL_BRANCHES [""] 2 (FIRST_ASSUM
  ((o) DISJ_CASES_TAC
     (MATCH_MP
        (ARITH_RULE
           (parse_term
              "~(i:num = j) ==> i < j /\\ ~(j < i) \\/ j < i /\\ ~(i < j)"))))),6,7,16;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [VECTOR_NEG_0]),6,25;
    (if (i:num) IN 1..(dimindex:(?288487->bool)->num) (:?288487) /\
    (j:num) IN 1..(dimindex:(?288487->bool)->num) (:?288487) /\
    ~((i:num) = (j:num))
     then if (i:num) < (j:num)
     then (mbasis:(num->bool)->real^(?288487)multivector) {(i:num), (j:num)}
     else (vector_neg:real^(?288487)multivector->real^(?288487)multivector)
     ((mbasis:(num->bool)->real^(?288487)multivector)
     {(i:num), (j:num)})
     else (vec:num->real^(?288487)multivector) 0) =
    (vector_neg:real^(?288487)multivector->real^(?288487)multivector)
    (if (j:num) IN 1..(dimindex:(?288487->bool)->num) (:?288487) /\
    (i:num) IN 1..(dimindex:(?288487->bool)->num) (:?288487) /\
    ~((j:num) = (i:num))
     then if (j:num) < (i:num)
     then (mbasis:(num->bool)->real^(?288487)multivector) {(j:num), (i:num)}
     else (vector_neg:real^(?288487)multivector->real^(?288487)multivector)
     ((mbasis:(num->bool)->real^(?288487)multivector)
     {(j:num), (i:num)})
     else (vec:num->real^(?288487)multivector) 0) [26]
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "i:num = j")),3,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [OUTER_MBASIS_SING]),26;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let OUTER_MBASIS_REFL = Miz3_inline.prove
 (`!i. mbasis{i} outer mbasis{i} = vec 0`,
  ("@binding:Multivariate/clifford.ml:717:4:OUTER_MBASIS_REFL:0", {miz|!i. ((mbasis :(num->bool)->real^(?288539)multivector) {i} outer
(mbasis :(num->bool)->real^(?288539)multivector) {i} =
vec 0)
proof
  let i be num;
  (mbasis :(num->bool)->real^(?288539)multivector) {i} outer
  (mbasis :(num->bool)->real^(?288539)multivector) {i} =
  --((mbasis :(num->bool)->real^(?288539)multivector) {i} outer
     (mbasis :(num->bool)->real^(?288539)multivector) {i}) [sufficient] by MATCH_ACCEPT_TAC OUTER_MBASIS_SKEWSYM;
qed by MATCH_MP_TAC (VECTOR_ARITH `!x:real^N. x = --x ==> x = vec 0`), sufficient;
|miz}));;

let OUTER_MBASIS_LSCALAR = Miz3_inline.prove
 (`!x. mbasis{} outer x = x`,
  ("@binding:Multivariate/clifford.ml:723:4:OUTER_MBASIS_LSCALAR:0", {miz|!(x:real^(?288597)multivector). (mbasis {} outer x = x)
proof
  forall s.
      s SUBSET 1..(dimindex:(?288597->bool)->num) (:?288597)
      ==> -- &1 pow CARD {i,j | i IN {} /\ j IN s /\ i > j} %
          (mbasis:(num->bool)->real^(?288597)multivector) s =
          (mbasis:(num->bool)->real^(?288597)multivector) s [sufficient3] by REWRITE_TAC [SET_RULE `{i,j | i IN {} /\ j IN s /\ i:num > j} = {}`; CARD_CLAUSES; real_pow; VECTOR_MUL_LID];
  forall s.
      s SUBSET 1..dimindex (:?288597)
      ==> (mbasis :(num->bool)->real^(?288597)multivector) {} outer
          (mbasis :(num->bool)->real^(?288597)multivector) s =
          (mbasis :(num->bool)->real^(?288597)multivector) s [sufficient2] by SIMP_TAC [OUTER_MBASIS; EMPTY_SUBSET; INTER_EMPTY; UNION_EMPTY], sufficient3;
  (forall s.
       s SUBSET 1..(dimindex:(?288597->bool)->num) (:?288597)
       ==> (mbasis:(num->bool)->real^(?288597)multivector) {} outer
           (mbasis:(num->bool)->real^(?288597)multivector) s =
           (mbasis:(num->bool)->real^(?288597)multivector) s) /\
  (forall c (x:real^(?288597)multivector).
       (mbasis:(num->bool)->real^(?288597)multivector) {} outer
       (x:real^(?288597)multivector) =
       (x:real^(?288597)multivector)
       ==> (mbasis:(num->bool)->real^(?288597)multivector) {} outer
           c % (x:real^(?288597)multivector) =
           c % (x:real^(?288597)multivector)) /\
  (forall (x:real^(?288597)multivector) (y:real^(?288597)multivector).
       (mbasis:(num->bool)->real^(?288597)multivector) {} outer
       (x:real^(?288597)multivector) =
       (x:real^(?288597)multivector) /\
       (mbasis:(num->bool)->real^(?288597)multivector) {} outer
       (y:real^(?288597)multivector) =
       (y:real^(?288597)multivector)
       ==> (mbasis:(num->bool)->real^(?288597)multivector) {} outer
           ((x:real^(?288597)multivector) +
            (y:real^(?288597)multivector)) =
           (x:real^(?288597)multivector) + (y:real^(?288597)multivector)) [sufficient] by SIMP_TAC [OUTER_RMUL; OUTER_RADD], sufficient2;
qed by MATCH_MP_TAC MBASIS_EXTENSION, sufficient;
|miz}));;

let OUTER_MBASIS_RSCALAR = Miz3_inline.prove
 (`!x. x outer mbasis{} = x`,
  ("@binding:Multivariate/clifford.ml:730:4:OUTER_MBASIS_RSCALAR:0", {miz|!(x:real^(?288650)multivector). (x outer mbasis {} = x)
proof
  forall s.
      s SUBSET 1..(dimindex:(?288650->bool)->num) (:?288650)
      ==> -- &1 pow CARD {i,j | i IN s /\ j IN {} /\ i > j} %
          (mbasis:(num->bool)->real^(?288650)multivector) s =
          (mbasis:(num->bool)->real^(?288650)multivector) s [sufficient3] by REWRITE_TAC [SET_RULE `{i,j | i IN s /\ j IN {} /\ i:num > j} = {}`; CARD_CLAUSES; real_pow; VECTOR_MUL_LID];
  forall s.
      s SUBSET 1..dimindex (:?288650)
      ==> (mbasis :(num->bool)->real^(?288650)multivector) s outer
          (mbasis :(num->bool)->real^(?288650)multivector) {} =
          (mbasis :(num->bool)->real^(?288650)multivector) s [sufficient2] by SIMP_TAC [OUTER_MBASIS; EMPTY_SUBSET; INTER_EMPTY; UNION_EMPTY], sufficient3;
  (forall s.
       s SUBSET 1..(dimindex:(?288650->bool)->num) (:?288650)
       ==> (mbasis:(num->bool)->real^(?288650)multivector) s outer
           (mbasis:(num->bool)->real^(?288650)multivector) {} =
           (mbasis:(num->bool)->real^(?288650)multivector) s) /\
  (forall c (x:real^(?288650)multivector).
       (x:real^(?288650)multivector) outer
       (mbasis:(num->bool)->real^(?288650)multivector) {} =
       (x:real^(?288650)multivector)
       ==> c % (x:real^(?288650)multivector) outer
           (mbasis:(num->bool)->real^(?288650)multivector) {} =
           c % (x:real^(?288650)multivector)) /\
  (forall (x:real^(?288650)multivector) (y:real^(?288650)multivector).
       (x:real^(?288650)multivector) outer
       (mbasis:(num->bool)->real^(?288650)multivector) {} =
       (x:real^(?288650)multivector) /\
       (y:real^(?288650)multivector) outer
       (mbasis:(num->bool)->real^(?288650)multivector) {} =
       (y:real^(?288650)multivector)
       ==> ((x:real^(?288650)multivector) +
            (y:real^(?288650)multivector)) outer
           (mbasis:(num->bool)->real^(?288650)multivector) {} =
           (x:real^(?288650)multivector) + (y:real^(?288650)multivector)) [sufficient] by SIMP_TAC [OUTER_LMUL; OUTER_LADD], sufficient2;
qed by MATCH_MP_TAC MBASIS_EXTENSION, sufficient;
|miz}));;

let MBASIS_SPLIT = Miz3_inline.prove
 (`!a s. (!x. x IN s ==> a < x)
         ==> mbasis (a INSERT s) = mbasis{a} outer mbasis s`,
  ("@binding:Multivariate/clifford.ml:737:4:MBASIS_SPLIT:0", {miz|!a s. ((forall x. x IN s ==> a < x)
==> (mbasis :(num->bool)->real^(?288792)multivector) (a INSERT s) =
    (mbasis :(num->bool)->real^(?288792)multivector) {a} outer
    (mbasis :(num->bool)->real^(?288792)multivector) s)
proof
  let a be num;
  let s be num->bool;
  assume forall x. x IN s ==> a < x [hyp];
  {a} INTER s = {} [first] by ASM SET_TAC [LT_REFL], hyp;
  ((((=) :real^(?288792)multivector->real^(?288792)multivector->bool)
    ((mbasis :(num->bool)->real^(?288792)multivector)
     ((((INSERT) :num->(num->bool)->num->bool) (a :num)) (s :num->bool))))
   ((((COND :bool->real^(?288792)multivector->real^(?288792)multivector->real^(?288792)multivector)
      ((((/\) :bool->bool->bool)
        ((((SUBSET) :(num->bool)->(num->bool)->bool)
          ((((INSERT) :num->(num->bool)->num->bool) (a :num))
           (EMPTY :num->bool)))
         ((((..) :num->num->num->bool)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          ((dimindex :(?288792->bool)->num) (UNIV :?288792->bool)))))
       ((((/\) :bool->bool->bool)
         ((((SUBSET) :(num->bool)->(num->bool)->bool) (s :num->bool))
          ((((..) :num->num->num->bool)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
           ((dimindex :(?288792->bool)->num) (UNIV :?288792->bool)))))
        ((((=) :(num->bool)->(num->bool)->bool) (EMPTY :num->bool))
         (EMPTY :num->bool)))))
     ((((%) :real->real^(?288792)multivector->real^(?288792)multivector)
       (((real_pow :real->num->real)
         ((real_neg :real->real)
          ((real_of_num :num->real)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
        ((CARD :(num#num->bool)->num)
         ((GSPEC :(num#num->bool)->num#num->bool)
          (\(v :num#num).
           (((?) :(num->bool)->bool)
            (\(i :num).
             (((?) :(num->bool)->bool)
              (\(j :num).
               ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (i :num))
                    ((((INSERT) :num->(num->bool)->num->bool) (a :num))
                     (EMPTY :num->bool))))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (j :num))
                     (s :num->bool)))
                   ((((>) :num->num->bool) (i :num)) (j :num)))))
                ((((,) :num->num->num#num) (i :num)) (j :num))))))))))))
      ((mbasis :(num->bool)->real^(?288792)multivector)
       ((((UNION) :(num->bool)->(num->bool)->num->bool)
         ((((INSERT) :num->(num->bool)->num->bool) (a :num))
          (EMPTY :num->bool))) (s :num->bool)))))
    ((vec :num->real^(?288792)multivector)
     ((NUMERAL :num->num) (_0 :num))))) [second]
  proof
    (mbasis:(num->bool)->real^(?288792)multivector) (a INSERT s) =
    (if a INSERT s SUBSET 1..(dimindex:(?288792->bool)->num) (:?288792)
     then -- &1 pow CARD {i,j | i IN {a} /\ j IN s /\ i > j} %
          (mbasis:(num->bool)->real^(?288792)multivector) ({a} UNION s)
     else (vec:num->real^(?288792)multivector) 0) [sufficient2]
    proof
      cases;
      suppose a INSERT s SUBSET 1..dimindex (:?288792) [case_hyp];
        forall p1 p2. ~(p1 = a /\ p2 IN s /\ p1 > p2) [sufficient5] by ASM_MESON_TAC [ARITH_RULE (parse_term "~(n < m /\\ n:num > m)")], hyp, case_hyp;
        {i,j | i IN {a} /\ j IN s /\ i > j} = {} [sufficient4] by REWRITE_TAC
          [EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_SING; NOT_IN_EMPTY], sufficient5;
        (mbasis :(num->bool)->real^(?288792)multivector) (a INSERT s) =
        -- &1 pow CARD {i,j | i IN {a} /\ j IN s /\ i > j} %
        (mbasis :(num->bool)->real^(?288792)multivector) (a INSERT s) [sufficient3] by SUBGOAL_THEN
          (parse_term "{(i:num),(j:num) | i IN {a} /\\ j IN s /\\ i > j} = {}")
          (fun th -> SIMP_TAC [th; CARD_CLAUSES; real_pow; VECTOR_MUL_LID]), hyp, case_hyp, sufficient4;
        (mbasis:(num->bool)->real^(?288792)multivector) (a INSERT s) =
        -- &1 pow CARD {i,j | i IN {a} /\ j IN s /\ i > j} %
        (mbasis:(num->bool)->real^(?288792)multivector) ({a} UNION s) [reduced] by REWRITE_TAC [SET_RULE (parse_term "{a} UNION s = a INSERT s")], sufficient3;
      qed by REWRITE_TAC, case_hyp, reduced;
      suppose ~(a INSERT s SUBSET 1..dimindex (:?288792)) [case_hyp2];
        (mbasis :(num->bool)->real^(?288792)multivector) (a INSERT s) = vec 0 [reduced2] by ASM_MESON_TAC [MBASIS_EQ_0], hyp, case_hyp2;
      qed by REWRITE_TAC, case_hyp2, reduced2;
    end;
  qed by SIMP_TAC
    [SET_RULE
       (parse_term "{a} SUBSET t /\\ s SUBSET t <=> (a INSERT s) SUBSET t")], hyp, sufficient2;
  (mbasis:(num->bool)->real^(?288792)multivector) (a INSERT s) =
  (if {a} SUBSET 1..(dimindex:(?288792->bool)->num) (:?288792) /\
      s SUBSET 1..(dimindex:(?288792->bool)->num) (:?288792) /\
      {a} INTER s = {}
   then -- &1 pow CARD {i,j | i IN {a} /\ j IN s /\ i > j} %
        (mbasis:(num->bool)->real^(?288792)multivector) ({a} UNION s)
   else (vec:num->real^(?288792)multivector) 0) [sufficient] by SUBGOAL_THEN (parse_term "{a:num} INTER s = {}") SUBST1_TAC, hyp, first, second;
qed by REWRITE_TAC [OUTER_MBASIS], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Just for generality, normalize a set enumeration.                         *)
(* ------------------------------------------------------------------------- *)

let SETENUM_NORM_CONV =
  let conv =
    GEN_REWRITE_CONV I [EXTENSION] THENC
    GEN_REWRITE_CONV TOP_SWEEP_CONV [IN_SING; IN_INSERT] THENC
    BINDER_CONV(EQT_INTRO o DISJ_ACI_RULE) THENC
    GEN_REWRITE_CONV I [FORALL_SIMP] in
  fun tm ->
    let nums = dest_setenum tm in
    let nums' = map mk_numeral (sort (</) (map dest_numeral (setify nums))) in
    if nums' = nums then REFL tm else
    let eq = mk_eq(tm,mk_setenum(nums',fst(dest_fun_ty(type_of tm)))) in
    EQT_ELIM(conv eq);;

(* ------------------------------------------------------------------------- *)
(* Conversion to split extended basis combinations.                          *)
(*                                                                           *)
(* Also 1-step merge from left, which can be DEPTH_CONV'd. In this case the  *)
(* order must be correct.                                                    *)
(* ------------------------------------------------------------------------- *)

let MBASIS_SPLIT_CONV,MBASIS_MERGE_CONV =
  let setlemma = SET_RULE
   `((!x:num. x IN {} ==> a < x) <=> T) /\
    ((!x:num. x IN (y INSERT s) ==> a < x) <=>
              a < y /\ (!x. x IN s ==> a < x))` in
  let SET_CHECK_CONV =
    GEN_REWRITE_CONV TOP_SWEEP_CONV [setlemma] THENC NUM_REDUCE_CONV
  and INST_SPLIT = PART_MATCH (lhs o rand) MBASIS_SPLIT
  and INST_MERGE = PART_MATCH (lhs o rand) (GSYM MBASIS_SPLIT) in
  let rec conv tm =
    if length(dest_setenum(rand tm)) <= 1 then REFL tm else
    let th = MP_CONV SET_CHECK_CONV (INST_SPLIT tm) in
    let th' = RAND_CONV conv (rand(concl th)) in
    TRANS th th' in
  (fun tm ->
    try let op,se = dest_comb tm in
        if fst(dest_const op) = "mbasis" && forall is_numeral (dest_setenum se)
        then (RAND_CONV SETENUM_NORM_CONV THENC conv) tm
        else fail()
    with Failure _ -> failwith "MBASIS_SPLIT_CONV"),
  (fun tm -> try MP_CONV SET_CHECK_CONV (INST_MERGE tm)
             with Failure _ -> failwith "MBASIS_MERGE_CONV");;

(* ------------------------------------------------------------------------- *)
(* Convergent (if slow) rewrite set to bubble into position.                 *)
(* ------------------------------------------------------------------------- *)

let OUTER_ACI = Miz3_inline.prove
 (`(!x y z. (x outer y) outer z = x outer (y outer z)) /\
   (!i j. i > j
          ==> mbasis{i} outer mbasis{j} =
              --(&1) % (mbasis{j} outer mbasis{i})) /\
   (!i j x. i > j
            ==> mbasis{i} outer mbasis{j} outer x =
                --(&1) % (mbasis{j} outer mbasis{i} outer x)) /\
   (!i. mbasis{i} outer mbasis{i} = vec 0) /\
   (!i x. mbasis{i} outer mbasis{i} outer x = vec 0) /\
   (!x. mbasis{} outer x = x) /\
   (!x. x outer mbasis{} = x)`,
  ("@binding:Multivariate/clifford.ml:803:4:OUTER_ACI:0", {miz|(forall (x:real^(?288904)multivector) (y:real^(?288904)multivector) (z:real^(?288904)multivector).
     ((x:real^(?288904)multivector) outer
      (y:real^(?288904)multivector)) outer
     (z:real^(?288904)multivector) =
     (x:real^(?288904)multivector) outer
     (y:real^(?288904)multivector) outer
     (z:real^(?288904)multivector)) /\
(forall i j.
     i > j
     ==> (mbasis:(num->bool)->real^(?288955)multivector) {i} outer
         (mbasis:(num->bool)->real^(?288955)multivector) {j} =
         -- &1 %
         ((mbasis:(num->bool)->real^(?288955)multivector) {j} outer
          (mbasis:(num->bool)->real^(?288955)multivector) {i})) /\
(forall i j (x:real^(?289020)multivector).
     i > j
     ==> (mbasis:(num->bool)->real^(?289020)multivector) {i} outer
         (mbasis:(num->bool)->real^(?289020)multivector) {j} outer
         (x:real^(?289020)multivector) =
         -- &1 %
         ((mbasis:(num->bool)->real^(?289020)multivector) {j} outer
          (mbasis:(num->bool)->real^(?289020)multivector) {i} outer
          (x:real^(?289020)multivector))) /\
(forall i.
     (mbasis:(num->bool)->real^(?289044)multivector) {i} outer
     (mbasis:(num->bool)->real^(?289044)multivector) {i} =
     (vec:num->real^(?289044)multivector) 0) /\
(forall i (x:real^(?289077)multivector).
     (mbasis:(num->bool)->real^(?289077)multivector) {i} outer
     (mbasis:(num->bool)->real^(?289077)multivector) {i} outer
     (x:real^(?289077)multivector) =
     (vec:num->real^(?289077)multivector) 0) /\
(forall (x:real^(?289097)multivector).
     (mbasis:(num->bool)->real^(?289097)multivector) {} outer
     (x:real^(?289097)multivector) =
     (x:real^(?289097)multivector)) /\
(forall (x:real^(?289110)multivector).
     (x:real^(?289110)multivector) outer
     (mbasis:(num->bool)->real^(?289110)multivector) {} =
     (x:real^(?289110)multivector))
proof
  (forall i j.
       i > j
       ==> (mbasis:(num->bool)->real^(?288955)multivector) {i} outer
           (mbasis:(num->bool)->real^(?288955)multivector) {j} =
           --((mbasis:(num->bool)->real^(?288955)multivector) {j} outer
              (mbasis:(num->bool)->real^(?288955)multivector) {i})) /\
  (forall i j (x:real^(?289020)multivector).
       i > j
       ==> ((mbasis:(num->bool)->real^(?289020)multivector) {i} outer
            (mbasis:(num->bool)->real^(?289020)multivector) {j}) outer
           (x:real^(?289020)multivector) =
           --(((mbasis:(num->bool)->real^(?289020)multivector) {j} outer
               (mbasis:(num->bool)->real^(?289020)multivector) {i}) outer
              (x:real^(?289020)multivector))) [sufficient4] by MESON_TAC [OUTER_MBASIS_SKEWSYM; OUTER_LNEG];
  (forall i j.
       i > j
       ==> (mbasis:(num->bool)->real^(?288955)multivector) {i} outer
           (mbasis:(num->bool)->real^(?288955)multivector) {j} =
           -- &1 %
           ((mbasis:(num->bool)->real^(?288955)multivector) {j} outer
            (mbasis:(num->bool)->real^(?288955)multivector) {i})) /\
  (forall i j (x:real^(?289020)multivector).
       i > j
       ==> ((mbasis:(num->bool)->real^(?289020)multivector) {i} outer
            (mbasis:(num->bool)->real^(?289020)multivector) {j}) outer
           (x:real^(?289020)multivector) =
           -- &1 %
           (((mbasis:(num->bool)->real^(?289020)multivector) {j} outer
             (mbasis:(num->bool)->real^(?289020)multivector) {i}) outer
            (x:real^(?289020)multivector))) [sufficient3] by SIMP_TAC
    [GSYM VECTOR_NEG_MINUS1;
    VECTOR_ARITH `x - y:real^N = x + --y`], sufficient4;
  (forall i j.
       i > j
       ==> (mbasis:(num->bool)->real^(?288955)multivector) {i} outer
           (mbasis:(num->bool)->real^(?288955)multivector) {j} =
           -- &1 %
           ((mbasis:(num->bool)->real^(?288955)multivector) {j} outer
            (mbasis:(num->bool)->real^(?288955)multivector) {i})) /\
  (forall i j (x:real^(?289020)multivector).
       i > j
       ==> ((mbasis:(num->bool)->real^(?289020)multivector) {i} outer
            (mbasis:(num->bool)->real^(?289020)multivector) {j}) outer
           (x:real^(?289020)multivector) =
           -- &1 %
           (((mbasis:(num->bool)->real^(?289020)multivector) {j} outer
             (mbasis:(num->bool)->real^(?289020)multivector) {i}) outer
            (x:real^(?289020)multivector))) /\
  (forall (x:real^(?289097)multivector).
       (mbasis:(num->bool)->real^(?289097)multivector) {} outer
       (x:real^(?289097)multivector) =
       (x:real^(?289097)multivector)) /\
  (forall (x:real^(?289110)multivector).
       (x:real^(?289110)multivector) outer
       (mbasis:(num->bool)->real^(?289110)multivector) {} =
       (x:real^(?289110)multivector)) [sufficient2] by REWRITE_TAC [OUTER_MBASIS_LSCALAR; OUTER_MBASIS_RSCALAR], sufficient3;
  (forall i j.
       i > j
       ==> (mbasis:(num->bool)->real^(?288955)multivector) {i} outer
           (mbasis:(num->bool)->real^(?288955)multivector) {j} =
           -- &1 %
           ((mbasis:(num->bool)->real^(?288955)multivector) {j} outer
            (mbasis:(num->bool)->real^(?288955)multivector) {i})) /\
  (forall i j (x:real^(?289020)multivector).
       i > j
       ==> ((mbasis:(num->bool)->real^(?289020)multivector) {i} outer
            (mbasis:(num->bool)->real^(?289020)multivector) {j}) outer
           (x:real^(?289020)multivector) =
           -- &1 %
           (((mbasis:(num->bool)->real^(?289020)multivector) {j} outer
             (mbasis:(num->bool)->real^(?289020)multivector) {i}) outer
            (x:real^(?289020)multivector))) /\
  (forall i.
       (mbasis:(num->bool)->real^(?289044)multivector) {i} outer
       (mbasis:(num->bool)->real^(?289044)multivector) {i} =
       (vec:num->real^(?289044)multivector) 0) /\
  (forall i (x:real^(?289077)multivector).
       ((mbasis:(num->bool)->real^(?289077)multivector) {i} outer
        (mbasis:(num->bool)->real^(?289077)multivector) {i}) outer
       (x:real^(?289077)multivector) =
       (vec:num->real^(?289077)multivector) 0) /\
  (forall (x:real^(?289097)multivector).
       (mbasis:(num->bool)->real^(?289097)multivector) {} outer
       (x:real^(?289097)multivector) =
       (x:real^(?289097)multivector)) /\
  (forall (x:real^(?289110)multivector).
       (x:real^(?289110)multivector) outer
       (mbasis:(num->bool)->real^(?289110)multivector) {} =
       (x:real^(?289110)multivector)) [sufficient] by REWRITE_TAC [OUTER_MBASIS_REFL; OUTER_LZERO], sufficient2;
qed by REWRITE_TAC
  [OUTER_ASSOC;
  OUTER_LZERO;
  OUTER_RZERO;
  OUTER_LADD;
  OUTER_RADD;
  OUTER_LMUL;
  OUTER_RMUL;
  OUTER_LZERO;
  OUTER_RZERO], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Group the final "c1 % mbasis s1 + ... + cn % mbasis sn".                  *)
(* ------------------------------------------------------------------------- *)

let MBASIS_GROUP_CONV tm =
  let tms = striplist(dest_binary "vector_add") tm in
  if length tms = 1 then LAND_CONV REAL_POLY_CONV tm else
  let vadd_tm = rator(rator tm) in
  let mk_vadd = mk_binop vadd_tm in
  let mbs = map (snd o dest_binary "%") tms in
  let tmbs = zip mbs tms and mset = setify mbs in
  let grps = map (fun x -> map snd (filter (fun (x',_) -> x' = x) tmbs))
                 mset in
  let tm' = end_itlist mk_vadd (map (end_itlist mk_vadd) grps) in
  let th1 = AC VECTOR_ADD_AC (mk_eq(tm,tm'))
  and th2 =
   (GEN_REWRITE_CONV DEPTH_CONV [GSYM VECTOR_ADD_RDISTRIB] THENC
    DEPTH_BINOP_CONV vadd_tm (LAND_CONV REAL_POLY_CONV)) tm' in
  TRANS th1 th2;;

(* ------------------------------------------------------------------------- *)
(* Overall conversion.                                                       *)
(* ------------------------------------------------------------------------- *)

let OUTER_CANON_CONV =
  ONCE_DEPTH_CONV MBASIS_SPLIT_CONV THENC
  GEN_REWRITE_CONV TOP_DEPTH_CONV
   [VECTOR_SUB; VECTOR_NEG_MINUS1;
    OUTER_LADD; OUTER_RADD; OUTER_LMUL; OUTER_RMUL; OUTER_LZERO; OUTER_RZERO;
    VECTOR_ADD_LDISTRIB; VECTOR_ADD_RDISTRIB; VECTOR_MUL_ASSOC;
    VECTOR_MUL_LZERO; VECTOR_MUL_RZERO] THENC
  REAL_RAT_REDUCE_CONV THENC
  PURE_SIMP_CONV[OUTER_ACI; ARITH_GT; ARITH_GE; OUTER_LMUL; OUTER_RMUL;
                 OUTER_LZERO; OUTER_RZERO] THENC
  PURE_REWRITE_CONV[VECTOR_MUL_LZERO; VECTOR_MUL_RZERO;
                    VECTOR_ADD_LID; VECTOR_ADD_RID; VECTOR_MUL_ASSOC] THENC
  GEN_REWRITE_CONV I [GSYM VECTOR_MUL_LID] THENC
  PURE_REWRITE_CONV
   [VECTOR_ADD_LDISTRIB; VECTOR_ADD_RDISTRIB; VECTOR_MUL_ASSOC] THENC
  REAL_RAT_REDUCE_CONV THENC PURE_REWRITE_CONV[GSYM VECTOR_ADD_ASSOC] THENC
  DEPTH_CONV MBASIS_MERGE_CONV THENC
  MBASIS_GROUP_CONV THENC
  GEN_REWRITE_CONV DEPTH_CONV [GSYM VECTOR_ADD_RDISTRIB] THENC
  REAL_RAT_REDUCE_CONV;;

(* ------------------------------------------------------------------------- *)
(* Iterated operation in order.                                              *)
(* I guess this ought to be added to the core...                             *)
(* ------------------------------------------------------------------------- *)

let seqiterate_EXISTS = Miz3_inline.prove
 (`!op f. ?h.
        !s. h s = if INFINITE s \/ s = {} then neutral op else
                  let i = minimal x. x IN s in
                  if s = {i} then f(i) else op (f i) (h (s DELETE i))`,
  ("@binding:Multivariate/clifford.ml:872:4:seqiterate_EXISTS:0", {miz|!(op:?289196->?289196->?289196) f. (exists h.
    forall s.
        h s =
        (if INFINITE s \/ s = {}
         then neutral op
         else let i = (minimal x. x IN s) in
              if s = {i} then f i else op (f i) (h (s DELETE i))))
proof
  let op be ?289196->?289196->?289196;
  let f be num->?289196;
  forall h g s.
      (forall z. MEASURE CARD z s ==> h z = g z)
      ==> (if ~FINITE s \/ s = {}
           then neutral op
           else let i = (minimal x. x IN s) in
                if s = {i} then f i else op (f i) (h (s DELETE i))) =
          (if ~FINITE s \/ s = {}
           then neutral op
           else let i = (minimal x. x IN s) in
                if s = {i} then f i else op (f i) (g (s DELETE i))) [sufficient2]
  proof
    let h g be (num->bool)->?289196;
    let s be num->bool;
    assume forall z. MEASURE CARD z s ==> h z = g z [hyp];
    cases;
    suppose ~FINITE s \/ s = {} [case_hyp];
    qed by REWRITE_TAC, case_hyp;
    suppose ~(~FINITE s \/ s = {}) [case_hyp2];
      now [sufficient4]
        let i be num;
        assume (minimal x. x IN s) = i [hyp2];
        thus (let i = i in if s = {i} then f i else op (f i) (h (s DELETE i))) =
        (if s = {i} then f i else op (f i) (g (s DELETE i)))
        proof
          (if s = {i} then f i else op (f i) (h (s DELETE i))) =
          (if s = {i} then f i else op (f i) (g (s DELETE i))) [sufficient5]
          proof
            cases;
            suppose s = {i} [case_hyp3];
            qed by REWRITE_TAC, case_hyp3;
            suppose ~(s = {i}) [case_hyp4];
              now [sufficient10]
                assume FINITE s /\ ~(s = {}) [hyp3];
                thus CARD (s DELETE i) < CARD s
                proof
                  exists i. i IN s [first] by ASM_MESON_TAC [MEMBER_NOT_EMPTY], hyp3, hyp2, case_hyp4;
                  (exists i. i IN s) ==> CARD (s DELETE i) < CARD s [second] by (GEN_REWRITE_TAC LAND_CONV [MINIMAL] THEN ASM_SIMP_TAC
                    [CARD_DELETE; CARD_EQ_0; ARITH_RULE `n - 1 < n <=> ~(n = 0)`]), hyp3, hyp2, case_hyp4;
                qed by SUBGOAL_THEN `?i:num. i IN s` MP_TAC, hyp3, hyp2, case_hyp4, first, second;
              end;
              CARD (s DELETE i) < CARD s [sufficient9] by RULE_ASSUM_TAC (REWRITE_RULE [DE_MORGAN_THM]), case_hyp2, hyp2, case_hyp4, sufficient10;
              MEASURE CARD (s DELETE i) s [sufficient8] by REWRITE_TAC [MEASURE], sufficient9;
              h (s DELETE i) = g (s DELETE i) [sufficient7] by FIRST_X_ASSUM MATCH_MP_TAC, hyp, case_hyp2, hyp2, case_hyp4, sufficient8;
              op (f i) (h (s DELETE i)) = op (f i) (g (s DELETE i)) [sufficient6] by AP_TERM_TAC, sufficient7;
              op (f i) (h (s DELETE i)) =
              (if false then f i else op (f i) (g (s DELETE i))) [reduced2] by ASM_REWRITE_TAC [], hyp, case_hyp2, hyp2, case_hyp4, sufficient6;
            qed by REWRITE_TAC, case_hyp4, reduced2;
          end;
        qed by CONV_TAC (ONCE_DEPTH_CONV let_CONV), hyp, case_hyp2, hyp2, sufficient5;
      end;
      (let i = (minimal x. x IN s) in
       if s = {i} then f i else op (f i) (h (s DELETE i))) =
      (let i = (minimal x. x IN s) in
       if s = {i} then f i else op (f i) (g (s DELETE i))) [sufficient3] by LET_TAC, hyp, case_hyp2, sufficient4;
      (let i = (minimal x. x IN s) in
       if s = {i} then f i else op (f i) (h (s DELETE i))) =
      (if false
       then neutral op
       else let i = (minimal x. x IN s) in
            if s = {i} then f i else op (f i) (g (s DELETE i))) [reduced] by ASM_REWRITE_TAC [], hyp, case_hyp2, sufficient3;
    qed by REWRITE_TAC, case_hyp2, reduced;
  end;
  exists h.
      forall s.
          h s =
          (if ~FINITE s \/ s = {}
           then neutral op
           else let i = (minimal x. x IN s) in
                if s = {i} then f i else op (f i) (h (s DELETE i))) [sufficient] by MATCH_MP_TAC
    (MATCH_MP WF_REC (ISPEC `CARD:(num->bool)->num` WF_MEASURE)), sufficient2;
qed by REWRITE_TAC [INFINITE], sufficient;
|miz}));;

let EXISTS_SWAP = Miz3_inline.prove
 (`!P. (?f. P f) <=> (?f:A->B->C. P (\b a. f a b))`,
  ("@binding:Multivariate/clifford.ml:889:4:EXISTS_SWAP:0", {miz|!(P:(B->A->C)->bool). ((exists f. P f) <=> (exists f. P (\b a. f a b)))
proof
  let P be (B->A->C)->bool;
  (exists f. P f) ==> (exists f. P (\b a. f a b)) [forward]
  proof
    assume exists f. P f [given];
    consider f such that P f [given_fact] by MESON_TAC, given;
    take \a b. f b a;
  qed by ASM_REWRITE_TAC [ETA_AX], given_fact;
  (exists f. P (\b a. f a b)) ==> (exists f. P f) [backward]
  proof
    assume exists f. P (\b a. f a b) [given2];
    consider f such that P (\b a. f a b) [given_fact2] by MESON_TAC, given2;
  qed by ASM_MESON_TAC [], given_fact2;
qed by EQ_TAC, forward, backward;
|miz}));;

let seqiterate = new_specification ["seqiterate"]
 (REWRITE_RULE[SKOLEM_THM]
   (ONCE_REWRITE_RULE[EXISTS_SWAP]
    (ONCE_REWRITE_RULE[SKOLEM_THM] seqiterate_EXISTS)));;

let MINIMAL_IN_INSERT = Miz3_inline.prove
 (`!s i. (!j. j IN s ==> i < j) ==> (minimal j. j IN (i INSERT s)) = i`,
  ("@binding:Multivariate/clifford.ml:900:4:MINIMAL_IN_INSERT:0", {miz|forall s i.
    (forall j. j IN s ==> i < j) ==> (minimal j. j IN i INSERT s) = i
proof
  let s be num->bool;
  let i be num;
  assume forall j. j IN s ==> i < j [hyp];
  forall y.
      (\n. n IN i INSERT s /\ (forall m. m < n ==> ~(m IN i INSERT s))) y <=>
      y = i [sufficient2] by (REWRITE_TAC [IN_INSERT] THEN ASM_MESON_TAC [LT_ANTISYM]), hyp;
  (@n. n IN i INSERT s /\ (forall m. m < n ==> ~(m IN i INSERT s))) = i [sufficient] by MATCH_MP_TAC SELECT_UNIQUE, sufficient2;
qed by REWRITE_TAC [minimal], sufficient;
|miz}));;

let SEQITERATE_CLAUSES = Miz3_inline.prove
 (`(!op f. seqiterate op {} f = neutral op) /\
   (!op f i. seqiterate op {i} f = f(i)) /\
   (!op f i s. FINITE s /\ ~(s = {}) /\ (!j. j IN s ==> i < j)
               ==> seqiterate op (i INSERT s) f =
                   op (f i) (seqiterate op s f))`,
  ("@binding:Multivariate/clifford.ml:906:4:SEQITERATE_CLAUSES:0", {miz|(forall (op :?289323->?289323->?289323) f.
     seqiterate (op :?289323->?289323->?289323) {} f =
     neutral (op :?289323->?289323->?289323)) /\
(forall (op :?289347->?289347->?289347) f i.
     seqiterate (op :?289347->?289347->?289347) {i} f = f i) /\
(forall (op :?289410->?289410->?289410) f i s.
     FINITE s /\ ~(s = {}) /\ (forall j. j IN s ==> i < j)
     ==> seqiterate (op :?289410->?289410->?289410) (i INSERT s) f =
         (op :?289410->?289410->?289410) (f i)
         (seqiterate (op :?289410->?289410->?289410) s f))
proof
  now [branch]
    let f be num->?289323;
    let op be ?289323->?289323->?289323;
    thus seqiterate op {} f = neutral op by (GEN_REWRITE_TAC LAND_CONV [seqiterate] THEN ASM_SIMP_TAC [NOT_INSERT_EMPTY; INFINITE; FINITE_INSERT; FINITE_RULES]);
  end;
  now [branch2]
    let op be ?289347->?289347->?289347;
    let f be num->?289347;
    let i be num;
    thus seqiterate op {i} f = f i
    proof
      (if INFINITE {i} \/ {i} = {}
       then neutral op
       else let i' = (minimal x. x IN {i}) in
            if {i} = {i'}
            then f i'
            else op (f i') (seqiterate op ({i} DELETE i') f)) =
      f i [sufficient] by ASM_SIMP_TAC [NOT_INSERT_EMPTY; INFINITE; FINITE_INSERT; FINITE_RULES; MINIMAL_IN_INSERT; NOT_IN_EMPTY; LET_DEF; LET_END_DEF];
    qed by GEN_REWRITE_TAC LAND_CONV [seqiterate], sufficient;
  end;
  now [branch3]
    let i be num;
    let op be ?289410->?289410->?289410;
    let s be num->bool;
    let f be num->?289410;
    assume FINITE s [hyp];
    assume ~(s = {}) [hyp2];
    assume forall j. j IN s ==> i < j [hyp3];
    thus seqiterate op (i INSERT s) f = op (f i) (seqiterate op s f)
    proof
      ~(i IN s) [fact] by ASM_MESON_TAC [LT_REFL], hyp, hyp2, hyp3;
      (if i INSERT s = {i}
       then f i
       else op (f i) (seqiterate op ((i INSERT s) DELETE i) f)) =
      op (f i) (seqiterate op s f) [sufficient4] by ASM_SIMP_TAC
        [DELETE_INSERT;
        SET_RULE
          `~(i IN s) /\ ~(s = {}) ==> (s DELETE i = s) /\ ~(i INSERT s = {i})`], hyp2, fact;
      (let i' = (minimal x. x IN i INSERT s) in
       if i INSERT s = {i'}
       then f i'
       else op (f i') (seqiterate op ((i INSERT s) DELETE i') f)) =
      op (f i) (seqiterate op s f) [sufficient3] by ASM_SIMP_TAC [MINIMAL_IN_INSERT; NOT_IN_EMPTY; LET_DEF; LET_END_DEF], hyp, hyp2, hyp3, sufficient4;
      (if INFINITE (i INSERT s) \/ i INSERT s = {}
       then neutral op
       else let i' = (minimal x. x IN i INSERT s) in
            if i INSERT s = {i'}
            then f i'
            else op (f i') (seqiterate op ((i INSERT s) DELETE i') f)) =
      op (f i) (seqiterate op s f) [sufficient2] by ASM_SIMP_TAC [NOT_INSERT_EMPTY; INFINITE; FINITE_INSERT; FINITE_RULES], hyp, hyp2, hyp3, sufficient3;
    qed by GEN_REWRITE_TAC LAND_CONV [seqiterate], hyp, hyp2, hyp3, sufficient2;
  end;
qed by REPEAT STRIP_TAC, branch, branch2, branch3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* In the "common" case this agrees with ordinary iteration.                 *)
(* ------------------------------------------------------------------------- *)

let SEQITERATE_ITERATE = Miz3_inline.prove
 (`!op f s. monoidal op /\ FINITE s ==> seqiterate op s f = iterate op s f`,
  ("@binding:Multivariate/clifford.ml:924:4:SEQITERATE_ITERATE:0", {miz|!(op:?289459->?289459->?289459) f s. (monoidal op /\ FINITE s ==> seqiterate op s f = iterate op s f)
proof
  forall (op :?289459->?289459->?289459).
      monoidal (op :?289459->?289459->?289459)
      ==> (forall f s.
               FINITE s
               ==> seqiterate (op :?289459->?289459->?289459) s f =
                   iterate (op :?289459->?289459->?289459) s f) [sufficient]
  proof
    let op be ?289459->?289459->?289459;
    assume monoidal op [hyp];
    let f be num->?289459;
    forall s.
        FINITE s /\ ~(s = {})
        ==> (exists x.
                 x IN s /\
                 (seqiterate op (s DELETE x) f = iterate op (s DELETE x) f
                  ==> seqiterate op s f = iterate op s f)) [sufficient3]
    proof
      let s be num->bool;
      assume FINITE s /\ ~(s = {}) [hyp2];
      FINITE s [part] by MESON_TAC, hyp2;
      ~(s = {}) [part2] by MESON_TAC, hyp2;
      now [sufficient7]
        let i be num;
        thus i IN s /\ (forall m. m < i ==> ~(m IN s))
        ==> i IN s /\
            (seqiterate op (s DELETE i) f = iterate op (s DELETE i) f
             ==> seqiterate op s f = iterate op s f)
        proof
          assume i IN s /\ (forall m. m < i ==> ~(m IN s)) [hyp3];
          i IN s [part3] by MESON_TAC, hyp3;
          forall m. m < i ==> ~(m IN s) [part4] by MESON_TAC, hyp3;
          seqiterate op (s DELETE i) f = iterate op (s DELETE i) f
          ==> seqiterate op s f = iterate op s f [sufficient8]
          proof
            assume seqiterate op (s DELETE i) f = iterate op (s DELETE i) f [hyp4];
            seqiterate op (i INSERT (s DELETE i)) f =
            op (f i) (iterate op (s DELETE i) f) [sufficient10]
            proof
              cases;
              suppose s DELETE i = {} [case_hyp];
              qed by (ASM_SIMP_TAC [SEQITERATE_CLAUSES; ITERATE_CLAUSES] THEN ASM_MESON_TAC [monoidal]), hyp, part, part4, hyp4, case_hyp;
              suppose ~(s DELETE i = {}) [case_hyp2];
                FINITE (s DELETE i) /\
                ~(s DELETE i = {}) /\
                (forall j. j IN s DELETE i ==> i < j) [sufficient12] by (ASM_REWRITE_TAC [FINITE_DELETE; IN_DELETE] THEN ASM_MESON_TAC [LT_ANTISYM; LT_CASES]), hyp, part, part4, case_hyp2;
                seqiterate op (i INSERT (s DELETE i)) f =
                op (f i) (seqiterate op (s DELETE i) f) [sufficient11] by MATCH_MP_TAC (last (CONJUNCTS SEQITERATE_CLAUSES)), sufficient12;
              qed by FIRST_X_ASSUM ((o) SUBST1_TAC SYM), hyp, part, part4, hyp4, case_hyp2, sufficient11;
            end;
            seqiterate op (i INSERT (s DELETE i)) f =
            iterate op (i INSERT (s DELETE i)) f [sufficient9] by ASM_SIMP_TAC [ITERATE_CLAUSES; FINITE_DELETE; IN_DELETE], hyp, part, part4, hyp4, sufficient10;
          qed by FIRST_X_ASSUM
            ((o) SUBST1_TAC
               (MATCH_MP (SET_RULE `i IN s ==> s = i INSERT (s DELETE i)`))), hyp, part, part3, part4, hyp4, sufficient9;
        qed by ASM_REWRITE_TAC [], hyp, part, part3, part4, sufficient8;
      end;
      forall x.
          x IN s /\ (forall m. m < x ==> ~(m IN s))
          ==> x IN s /\
              (seqiterate op (s DELETE x) f = iterate op (s DELETE x) f
               ==> seqiterate op s f = iterate op s f) [sufficient6] by X_GEN_TAC `i:num`, hyp, part, sufficient7;
      (exists x. x IN s /\ (forall m. m < x ==> ~(m IN s)))
      ==> (exists x.
               x IN s /\
               (seqiterate op (s DELETE x) f = iterate op (s DELETE x) f
                ==> seqiterate op s f = iterate op s f)) [sufficient5] by MATCH_MP_TAC MONO_EXISTS, sufficient6;
      (exists x. x IN s)
      ==> (exists x.
               x IN s /\
               (seqiterate op (s DELETE x) f = iterate op (s DELETE x) f
                ==> seqiterate op s f = iterate op s f)) [sufficient4] by GEN_REWRITE_TAC LAND_CONV [num_WOP], hyp, part, sufficient5;
    qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY])), hyp, part, part2, sufficient4;
    seqiterate op {} f = iterate op {} f /\
    (forall s.
         FINITE s /\ ~(s = {})
         ==> (exists x.
                  x IN s /\
                  (seqiterate op (s DELETE x) f = iterate op (s DELETE x) f
                   ==> seqiterate op s f = iterate op s f))) [sufficient2] by ASM_SIMP_TAC [SEQITERATE_CLAUSES; ITERATE_CLAUSES], hyp, sufficient3;
  qed by MATCH_MP_TAC FINITE_INDUCT_DELETE, sufficient2;
qed by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Outermorphism extension.                                                  *)
(* ------------------------------------------------------------------------- *)

let outermorphism = new_definition
 `outermorphism(f:real^N->real^P) (x:real^(N)multivector) =
        vsum {s | s SUBSET 1..dimindex(:N)}
             (\s. x$$s % seqiterate(outer) s (multivec o f o basis))`;;

let NEUTRAL_OUTER = Miz3_inline.prove
 (`neutral(outer) = mbasis{}`,
  ("@binding:Multivariate/clifford.ml:954:4:NEUTRAL_OUTER:0", {miz|(neutral :(real^(?289537)multivector->real^(?289537)multivector->real^(?289537)multivector)->real^(?289537)multivector)
(outer) =
mbasis {}
proof
  forall y.
      (\(x :real^(?289537)multivector).
           forall y.
               (x :real^(?289537)multivector) outer y = y /\
               y outer (x :real^(?289537)multivector) = y)
      y <=>
      y = mbasis {} [sufficient2] by MESON_TAC [OUTER_MBASIS_LSCALAR; OUTER_MBASIS_RSCALAR];
  (@(x :real^(?289537)multivector).
       forall y.
           (x :real^(?289537)multivector) outer y = y /\
           y outer (x :real^(?289537)multivector) = y) =
  mbasis {} [sufficient] by MATCH_MP_TAC SELECT_UNIQUE, sufficient2;
qed by REWRITE_TAC [neutral], sufficient;
|miz}));;

let OUTERMORPHISM_MBASIS = Miz3_inline.prove
 (`!f:real^M->real^N s.
        s SUBSET 1..dimindex(:M)
        ==> outermorphism f (mbasis s) =
            seqiterate(outer) s (multivec o f o basis)`,
  ("@binding:Multivariate/clifford.ml:959:4:OUTERMORPHISM_MBASIS:0", {miz|!(f:real^M->real^N) s. (s SUBSET 1..dimindex (:M)
==> outermorphism f (mbasis s) =
    seqiterate (outer) s (multivec o f o basis))
proof
  forall (f :real^M->real^N) s.
      s SUBSET 1..dimindex (:M)
      ==> vsum {s | s SUBSET 1..dimindex (:M)}
          (\x.
               (if x = s then (%) (&1) else (%) (&0))
               (seqiterate (outer) x
               (multivec o (f :real^M->real^N) o basis))) =
          seqiterate (outer) s (multivec o (f :real^M->real^N) o basis) [sufficient3] by (ONCE_REWRITE_TAC [COND_RATOR] THEN SIMP_TAC [VECTOR_MUL_LZERO; VSUM_DELTA; IN_ELIM_THM; VECTOR_MUL_LID]);
  forall (f :real^M->real^N) s.
      s SUBSET 1..dimindex (:M)
      ==> vsum {s | s SUBSET 1..dimindex (:M)}
          (\x.
               (if x = s then &1 else &0) %
               seqiterate (outer) x
               (multivec o (f :real^M->real^N) o basis)) =
          seqiterate (outer) s (multivec o (f :real^M->real^N) o basis) [sufficient2] by ONCE_REWRITE_TAC [COND_RAND], sufficient3;
  (((!) :((real^M->real^N)->bool)->bool)
   (\(f :real^M->real^N).
    (((!) :((num->bool)->bool)->bool)
     (\(s :num->bool).
      ((((==>) :bool->bool->bool)
        ((((SUBSET) :(num->bool)->(num->bool)->bool) (s :num->bool))
         ((((..) :num->num->num->bool)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          ((dimindex :(M->bool)->num) (UNIV :M->bool)))))
       ((((=) :real^(N)multivector->real^(N)multivector->bool)
         (((vsum :((num->bool)->bool)->((num->bool)->real^(N)multivector)->real^(N)multivector)
           ((GSPEC :((num->bool)->bool)->(num->bool)->bool)
            (\(v :num->bool).
             (((?) :((num->bool)->bool)->bool)
              (\(s :num->bool).
               ((((SETSPEC :(num->bool)->bool->(num->bool)->bool)
                  (v :num->bool))
                 ((((SUBSET) :(num->bool)->(num->bool)->bool)
                   (s :num->bool))
                  ((((..) :num->num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   ((dimindex :(M->bool)->num) (UNIV :M->bool)))))
                (s :num->bool)))))))
          (\(s' :num->bool).
           ((((%) :real->real^(N)multivector->real^(N)multivector)
             (((($$) :real^(M)multivector->(num->bool)->real)
               ((mbasis :(num->bool)->real^(M)multivector)
                (s :num->bool))) (s' :num->bool)))
            ((((seqiterate :(real^(N)multivector->real^(N)multivector->real^(N)multivector)->(num->bool)->(num->real^(N)multivector)->real^(N)multivector)
               ((outer) :real^(N)multivector->real^(N)multivector->real^(N)multivector))
              (s' :num->bool))
             ((((o) :(real^N->real^(N)multivector)->(num->real^N)->num->real^(N)multivector)
               (multivec :real^N->real^(N)multivector))
              ((((o) :(real^M->real^N)->(num->real^M)->num->real^N)
                (f :real^M->real^N)) (basis :num->real^M))))))))
        ((((seqiterate :(real^(N)multivector->real^(N)multivector->real^(N)multivector)->(num->bool)->(num->real^(N)multivector)->real^(N)multivector)
           ((outer) :real^(N)multivector->real^(N)multivector->real^(N)multivector))
          (s :num->bool))
         ((((o) :(real^N->real^(N)multivector)->(num->real^N)->num->real^(N)multivector)
           (multivec :real^N->real^(N)multivector))
          ((((o) :(real^M->real^N)->(num->real^M)->num->real^N)
            (f :real^M->real^N)) (basis :num->real^M)))))))))) [sufficient] by SIMP_TAC [MBASIS_COMPONENT], sufficient2;
qed by REWRITE_TAC [outermorphism], sufficient;
|miz}));;

let OUTERMORPHISM_MBASIS_EMPTY = Miz3_inline.prove
 (`!f. outermorphism f (mbasis {}) = mbasis {}`,
  ("@binding:Multivariate/clifford.ml:968:4:OUTERMORPHISM_MBASIS_EMPTY:0", {miz|!(f:real^?289597->real^?289600). (outermorphism f (mbasis {}) = mbasis {}) by (SIMP_TAC [OUTERMORPHISM_MBASIS; EMPTY_SUBSET; SEQITERATE_CLAUSES] THEN REWRITE_TAC [NEUTRAL_OUTER]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Reversion operation.                                                      *)
(* ------------------------------------------------------------------------- *)

let reversion = new_definition
 `(reversion:real^(N)multivector->real^(N)multivector) x =
    lambdas s. --(&1) pow ((CARD(s) * (CARD(s) - 1)) DIV 2) * x$$s`;;

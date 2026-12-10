(* ========================================================================= *)
(* Binary expansions as a bijection between numbers and finite sets.         *)
(* ========================================================================= *)

let BOUNDED_FINITE = Miz3_inline.prove
 (`!s. (!x:num. x IN s ==> x <= n) ==> FINITE s`,
  ("@binding:Library/binary.ml:5:4:BOUNDED_FINITE:0", {miz|parameter n be num;
!(s:num->bool).
    (!(x:num). (x:num) IN (s:num->bool) ==> (x:num) <= (n:num))
    ==> (FINITE:(num->bool)->bool) (s:num->bool) [1]
proof
  let s be num->bool;
  assume !(x:num). (x:num) IN (s:num->bool) ==> (x:num) <= (n:num) [2];
  (FINITE:(num->bool)->bool) (0..(n:num)) /\
  (s:num->bool) SUBSET 0..(n:num) [3]
    by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [SUBSET; IN_NUMSEG; FINITE_NUMSEG; LE_0]),2;
  ?(t:num->bool).
      (FINITE:(num->bool)->bool) (t:num->bool) /\
      (s:num->bool) SUBSET (t:num->bool) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "0..n")),2,3;
qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC FINITE_SUBSET),2,4;
|miz}));;

let EVEN_NSUM = Miz3_inline.prove
 (`!s. FINITE s /\ (!i. i IN s ==> EVEN(f i)) ==> EVEN(nsum s f)`,
  ("@binding:Library/binary.ml:10:4:EVEN_NSUM:0", {miz|parameter f be ?142977->num;
!(s:?142977->bool).
    (FINITE:(?142977->bool)->bool) (s:?142977->bool) /\
    (!(i:?142977).
         (i:?142977) IN (s:?142977->bool)
         ==> (EVEN:num->bool) ((f:?142977->num) (i:?142977)))
    ==> (EVEN:num->bool)
        ((nsum:(?142977->bool)->(?142977->num)->num) (s:?142977->bool)
        (f:?142977->num)) [1]
proof
  ((!(i:?142977).
        (i:?142977) IN {}
        ==> (EVEN:num->bool) ((f:?142977->num) (i:?142977)))
   ==> (EVEN:num->bool)
       ((nsum:(?142977->bool)->(?142977->num)->num) {}
       (f:?142977->num))) /\
  (!(x:?142977) (s:?142977->bool).
       ((!(i:?142977).
             (i:?142977) IN (s:?142977->bool)
             ==> (EVEN:num->bool) ((f:?142977->num) (i:?142977)))
        ==> (EVEN:num->bool)
            ((nsum:(?142977->bool)->(?142977->num)->num)
             (s:?142977->bool)
            (f:?142977->num))) /\
       ~((x:?142977) IN (s:?142977->bool)) /\
       (FINITE:(?142977->bool)->bool) (s:?142977->bool)
       ==> (!(i:?142977).
                (i:?142977) IN (x:?142977) INSERT (s:?142977->bool)
                ==> (EVEN:num->bool) ((f:?142977->num) (i:?142977)))
       ==> (EVEN:num->bool)
           ((nsum:(?142977->bool)->(?142977->num)->num)
            ((x:?142977) INSERT (s:?142977->bool))
           (f:?142977->num))) [2]
    by ASM_SIMP_TAC [NSUM_CLAUSES; ARITH; EVEN_ADD; IN_INSERT];
  !(s:?142977->bool).
      (FINITE:(?142977->bool)->bool) (s:?142977->bool)
      ==> (!(i:?142977).
               (i:?142977) IN (s:?142977->bool)
               ==> (EVEN:num->bool) ((f:?142977->num) (i:?142977)))
      ==> (EVEN:num->bool)
          ((nsum:(?142977->bool)->(?142977->num)->num)
           (s:?142977->bool)
          (f:?142977->num)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ]),3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The basic bijections.                                                     *)
(* ------------------------------------------------------------------------- *)

let bitset = new_definition
 `bitset n = {i | ODD(n DIV (2 EXP i))}`;;

let binarysum = new_definition
 `binarysum s = nsum s (\i. 2 EXP i)`;;

(* ------------------------------------------------------------------------- *)
(* Inverse property in one direction.                                        *)
(* ------------------------------------------------------------------------- *)

let BITSET_BOUND_LEMMA = Miz3_inline.prove
 (`!n i. i IN (bitset n) ==> 2 EXP i <= n`,
  ("@binding:Library/binary.ml:29:4:BITSET_BOUND_LEMMA:0", {miz|!(n:num) (i:num).
    (i:num) IN (bitset:num->num->bool) (n:num)
    ==> 2 EXP (i:num) <= (n:num) [1]
proof
  !(n:num) (i:num).
      (ODD:num->bool) ((n:num) DIV 2 EXP (i:num))
      ==> 2 EXP (i:num) <= (n:num) [2]
    by MESON_TAC [DIV_LT; ODD; NOT_LE];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [bitset; IN_ELIM_THM]),2;
|miz}));;

let BITSET_BOUND_WEAK = Miz3_inline.prove
 (`!n i. i IN (bitset n) ==> i < n`,
  ("@binding:Library/binary.ml:33:4:BITSET_BOUND_WEAK:0", {miz|!(n:num) (i:num).
    (i:num) IN (bitset:num->num->bool) (n:num) ==> (i:num) < (n:num) [1] by MESON_TAC [BITSET_BOUND_LEMMA; LT_POW2_REFL; LTE_TRANS];
|miz}));;

let FINITE_BITSET = Miz3_inline.prove
 (`!n. FINITE(bitset n)`,
  ("@binding:Library/binary.ml:37:4:FINITE_BITSET:0", {miz|!(n:num). (FINITE:(num->bool)->bool) ((bitset:num->num->bool) (n:num)) [1]
proof
  let n be num;
  !(x:num).
      (x:num) IN (bitset:num->num->bool) (n:num) ==> (x:num) <= (n:num) [2]
    by MESON_TAC [LT_IMP_LE; BITSET_BOUND_WEAK];
  (FINITE:(num->bool)->bool) (0..(n:num)) /\
  (bitset:num->num->bool) (n:num) SUBSET 0..(n:num) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FINITE_NUMSEG; IN_NUMSEG; LE_0; SUBSET]),2;
  ?(t:num->bool).
      (FINITE:(num->bool)->bool) (t:num->bool) /\
      (bitset:num->num->bool) (n:num) SUBSET (t:num->bool) [4]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "0..n")),3;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_SUBSET),4;
|miz}));;

let BITSET_0 = Miz3_inline.prove
 (`bitset 0 = {}`,
  ("@binding:Library/binary.ml:43:4:BITSET_0:0", {miz|(bitset:num->num->bool) 0 = {} [1]
proof
  !(x:num). ~(ODD:num->bool) (0 DIV 2 EXP (x:num)) [2]
    by SIMP_TAC [DIV_0; EXP_EQ_0; ARITH];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [bitset; EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM]),2;
|miz}));;

let BITSET_STEP = Miz3_inline.prove
 (`(!n. bitset(2 * n) = IMAGE SUC (bitset n)) /\
   (!n. bitset(2 * n + 1) = 0 INSERT (IMAGE SUC (bitset n)))`,
  ("@binding:Library/binary.ml:48:4:BITSET_STEP:0", {miz|(!(n:num).
     (bitset:num->num->bool) (2 * (n:num)) =
     (IMAGE:(num->num)->(num->bool)->num->bool) (SUC:num->num)
     ((bitset:num->num->bool) (n:num))) /\
(!(n:num).
     (bitset:num->num->bool) (2 * (n:num) + 1) =
     0 INSERT
     (IMAGE:(num->num)->(num->bool)->num->bool) (SUC:num->num)
     ((bitset:num->num->bool) (n:num))) [1]
proof
  !(n:num) (x:num).
      (ODD:num->bool) ((2 * (n:num)) DIV 2 EXP (x:num)) =
      (?(x':num).
           (x:num) = (SUC:num->num) (x':num) /\
           (ODD:num->bool) ((n:num) DIV 2 EXP (x':num))) [2]
  proof
    let n be num;
    !(x:num).
        (ODD:num->bool) ((2 * (n:num)) DIV 2 EXP (x:num)) =
        (?(x':num).
             (x:num) = (SUC:num->num) (x':num) /\
             (ODD:num->bool) ((n:num) DIV 2 EXP (x':num)))
        ==> (ODD:num->bool)
            ((2 * (n:num)) DIV 2 EXP (SUC:num->num) (x:num)) =
            (?(x':num).
                 (SUC:num->num) (x:num) = (SUC:num->num) (x':num) /\
                 (ODD:num->bool) ((n:num) DIV 2 EXP (x':num))) [3]
    proof
      let x be num;
      (ODD:num->bool) ((2 * (n:num)) DIV 2 DIV 2 EXP (x:num)) =
      (ODD:num->bool) ((n:num) DIV 2 EXP (x:num)) [4]
        by REWRITE_TAC
  [ARITH_RULE (parse_term "(2 * n + 1) DIV 2 = n /\\ (2 * n) DIV 2 = n")];
      (ODD:num->bool) ((2 * (n:num)) DIV (2 * 2 EXP (x:num))) =
      (ODD:num->bool) ((n:num) DIV 2 EXP (x:num)) [5]
        by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [GSYM DIV_DIV; MULT_EQ_0; EXP_EQ_0; ARITH]),4;
      (ODD:num->bool) ((2 * (n:num)) DIV 2 EXP (SUC:num->num) (x:num)) =
      (?(x':num).
           (SUC:num->num) (x:num) = (SUC:num->num) (x':num) /\
           (ODD:num->bool) ((n:num) DIV 2 EXP (x':num))) [6]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUC_INJ; UNWIND_THM1; EXP]),5;
    qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (K ALL_TAC)),6;
    (ODD:num->bool) ((2 * (n:num)) DIV 2 EXP 0) =
    (?(x':num).
         0 = (SUC:num->num) (x':num) /\
         (ODD:num->bool) ((n:num) DIV 2 EXP (x':num))) /\
    (!(x:num).
         (ODD:num->bool) ((2 * (n:num)) DIV 2 EXP (x:num)) =
         (?(x':num).
              (x:num) = (SUC:num->num) (x':num) /\
              (ODD:num->bool) ((n:num) DIV 2 EXP (x':num)))
         ==> (ODD:num->bool)
             ((2 * (n:num)) DIV 2 EXP (SUC:num->num) (x:num)) =
             (?(x':num).
                  (SUC:num->num) (x:num) = (SUC:num->num) (x':num) /\
                  (ODD:num->bool) ((n:num) DIV 2 EXP (x':num)))) [7]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ARITH; ODD_MULT; DIV_1; NOT_SUC; ODD_ADD]),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC num_INDUCTION),7;
  !(n:num).
      (bitset:num->num->bool) (2 * (n:num)) =
      (IMAGE:(num->num)->(num->bool)->num->bool) (SUC:num->num)
      ((bitset:num->num->bool) (n:num)) [8]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [bitset; EXTENSION; IN_INSERT; IN_ELIM_THM; IN_IMAGE]),2;
  !(n:num) (x:num).
      (ODD:num->bool) ((2 * (n:num) + 1) DIV 2 EXP (x:num)) =
      ((x:num) = 0 \/
       (ODD:num->bool) ((2 * (n:num)) DIV 2 EXP (x:num))) [9]
  proof
    let n be num;
    !(x:num).
        (ODD:num->bool) ((2 * (n:num) + 1) DIV 2 EXP (x:num)) =
        ((x:num) = 0 \/
         (ODD:num->bool) ((2 * (n:num)) DIV 2 EXP (x:num)))
        ==> (ODD:num->bool)
            ((2 * (n:num) + 1) DIV 2 EXP (SUC:num->num) (x:num)) =
            (ODD:num->bool)
            ((2 * (n:num)) DIV 2 EXP (SUC:num->num) (x:num)) [10]
    proof
      let x be num;
      (ODD:num->bool) ((2 * (n:num) + 1) DIV 2 DIV 2 EXP (x:num)) =
      (ODD:num->bool) ((2 * (n:num)) DIV 2 DIV 2 EXP (x:num)) [11]
        by REWRITE_TAC
  [ARITH_RULE (parse_term "(2 * n + 1) DIV 2 = n /\\ (2 * n) DIV 2 = n")];
      (ODD:num->bool) ((2 * (n:num) + 1) DIV (2 * 2 EXP (x:num))) =
      (ODD:num->bool) ((2 * (n:num)) DIV (2 * 2 EXP (x:num))) [12]
        by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [GSYM DIV_DIV; MULT_EQ_0; EXP_EQ_0; ARITH]),11;
      (ODD:num->bool)
      ((2 * (n:num) + 1) DIV 2 EXP (SUC:num->num) (x:num)) =
      (ODD:num->bool) ((2 * (n:num)) DIV 2 EXP (SUC:num->num) (x:num)) [13]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUC_INJ; UNWIND_THM1; EXP]),12;
    qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (K ALL_TAC)),13;
    (ODD:num->bool) ((2 * (n:num) + 1) DIV 2 EXP 0) =
    (0 = 0 \/ (ODD:num->bool) ((2 * (n:num)) DIV 2 EXP 0)) /\
    (!(x:num).
         (ODD:num->bool) ((2 * (n:num) + 1) DIV 2 EXP (x:num)) =
         ((x:num) = 0 \/
          (ODD:num->bool) ((2 * (n:num)) DIV 2 EXP (x:num)))
         ==> (ODD:num->bool)
             ((2 * (n:num) + 1) DIV 2 EXP (SUC:num->num) (x:num)) =
             ((SUC:num->num) (x:num) = 0 \/
              (ODD:num->bool)
              ((2 * (n:num)) DIV 2 EXP (SUC:num->num) (x:num)))) [14]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ARITH; ODD_MULT; DIV_1; NOT_SUC; ODD_ADD]),10;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC num_INDUCTION),14;
  !(n:num).
      (bitset:num->num->bool) (2 * (n:num) + 1) =
      0 INSERT (bitset:num->num->bool) (2 * (n:num)) [15]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [bitset; EXTENSION; IN_INSERT; IN_ELIM_THM; IN_IMAGE]),9;
  (!(n:num).
       (bitset:num->num->bool) (2 * (n:num)) =
       (IMAGE:(num->num)->(num->bool)->num->bool) (SUC:num->num)
       ((bitset:num->num->bool) (n:num)))
  ==> (!(n:num).
           (bitset:num->num->bool) (2 * (n:num) + 1) =
           0 INSERT
           (IMAGE:(num->num)->(num->bool)->num->bool) (SUC:num->num)
           ((bitset:num->num->bool) (n:num))) [16]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (fun th -> REWRITE_TAC [GSYM th])),15;
  (!(n:num).
       (bitset:num->num->bool) (2 * (n:num)) =
       (IMAGE:(num->num)->(num->bool)->num->bool) (SUC:num->num)
       ((bitset:num->num->bool) (n:num))) /\
  ((!(n:num).
        (bitset:num->num->bool) (2 * (n:num)) =
        (IMAGE:(num->num)->(num->bool)->num->bool) (SUC:num->num)
        ((bitset:num->num->bool) (n:num)))
   ==> (!(n:num).
            (bitset:num->num->bool) (2 * (n:num) + 1) =
            0 INSERT
            (IMAGE:(num->num)->(num->bool)->num->bool) (SUC:num->num)
            ((bitset:num->num->bool) (n:num)))) [17]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),8,16;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (TAUT (parse_term "a /\\ (a ==> b) ==> a /\\ b"))),17;
|miz}));;

let BINARYSUM_BITSET = Miz3_inline.prove
 (`!n. binarysum (bitset n) = n`,
  ("@binding:Library/binary.ml:61:4:BINARYSUM_BITSET:0", {miz|!(n:num).
    (binarysum:(num->bool)->num) ((bitset:num->num->bool) (n:num)) =
    (n:num) [1]
proof
  !(n:num).
      (n:num) =
      (nsum:(num->bool)->(num->num)->num)
      ((bitset:num->num->bool) (n:num))
      (\(i:num). 2 EXP (i:num))
      ==> 2 * (n:num) =
          2 *
          (nsum:(num->bool)->(num->num)->num)
          ((bitset:num->num->bool) (n:num))
          (\(x:num). 2 EXP (x:num)) /\
          2 * (n:num) + 1 =
          1 +
          2 *
          (nsum:(num->bool)->(num->num)->num)
          ((bitset:num->num->bool) (n:num))
          (\(x:num). 2 EXP (x:num)) [2] by ASM_MESON_TAC
  [ADD_SYM;
  ARITH_RULE (parse_term "~(2 * m = 0) ==> m < 2 * m");
  ARITH_RULE (parse_term "m < SUC(2 * m)")];
  !(n:num).
      (n:num) =
      (nsum:(num->bool)->(num->num)->num)
      ((bitset:num->num->bool) (n:num))
      (\(i:num). 2 EXP (i:num))
      ==> 2 * (n:num) =
          (nsum:(num->bool)->(num->num)->num)
          ((bitset:num->num->bool) (n:num))
          ((\(i:num). 2 EXP (i:num)) o (SUC:num->num)) /\
          2 * (n:num) + 1 =
          1 +
          (nsum:(num->bool)->(num->num)->num)
          ((bitset:num->num->bool) (n:num))
          ((\(i:num). 2 EXP (i:num)) o (SUC:num->num)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [o_DEF; EXP; NSUM_LMUL]),2;
  !(n:num).
      (n:num) =
      (nsum:(num->bool)->(num->num)->num)
      ((bitset:num->num->bool) (n:num))
      (\(i:num). 2 EXP (i:num))
      ==> 2 * (n:num) =
          (nsum:(num->bool)->(num->num)->num)
          ((bitset:num->num->bool) (2 * (n:num)))
          (\(i:num). 2 EXP (i:num)) /\
          2 * (n:num) + 1 =
          (nsum:(num->bool)->(num->num)->num)
          ((bitset:num->num->bool) (2 * (n:num) + 1))
          (\(i:num). 2 EXP (i:num)) [4] by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [BITSET_STEP;
  NSUM_IMAGE;
  SUC_INJ;
  ADD1;
  FINITE_BITSET;
  ARITH;
  NSUM_CLAUSES;
  FINITE_IMAGE;
  IN_IMAGE;
  ARITH_RULE (parse_term "~(0 = x + 1)")]),3;
  0 =
  (nsum:(num->bool)->(num->num)->num) ((bitset:num->num->bool) 0)
  (\(i:num). 2 EXP (i:num)) /\
  (!(n:num).
       (n:num) =
       (nsum:(num->bool)->(num->num)->num)
       ((bitset:num->num->bool) (n:num))
       (\(i:num). 2 EXP (i:num))
       ==> 2 * (n:num) =
           (nsum:(num->bool)->(num->num)->num)
           ((bitset:num->num->bool) (2 * (n:num)))
           (\(i:num). 2 EXP (i:num)) /\
           2 * (n:num) + 1 =
           (nsum:(num->bool)->(num->num)->num)
           ((bitset:num->num->bool) (2 * (n:num) + 1))
           (\(i:num). 2 EXP (i:num))) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [BITSET_0; NSUM_CLAUSES]),4;
  !(n:num).
      (n:num) =
      (nsum:(num->bool)->(num->num)->num)
      ((bitset:num->num->bool) (n:num))
      (\(i:num). 2 EXP (i:num)) [6]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC BINARY_INDUCT),5;
  !(n:num).
      (n:num) =
      (binarysum:(num->bool)->num) ((bitset:num->num->bool) (n:num)) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [binarysum]),6;
qed by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (ONCE_DEPTH_CONV SYM_CONV)),7;
|miz}));;

let BITSET_EQ = Miz3_inline.prove
 (`!m n. bitset m = bitset n <=> m = n`,
  ("@binding:Library/binary.ml:71:4:BITSET_EQ:0", {miz|!(m:num) (n:num).
    ((bitset:num->num->bool) (m:num) = (bitset:num->num->bool) (n:num)) =
    (m:num) =
    (n:num) [1] by MESON_TAC [BINARYSUM_BITSET];
|miz}));;

let BITSET_EQ_EMPTY = Miz3_inline.prove
 (`!n. bitset n = {} <=> n = 0`,
  ("@binding:Library/binary.ml:75:4:BITSET_EQ_EMPTY:0", {miz|!(n:num). ((bitset:num->num->bool) (n:num) = {}) = (n:num) = 0 [1] by MESON_TAC [BITSET_EQ; BITSET_0];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Inverse property in the other direction.                                  *)
(* ------------------------------------------------------------------------- *)

let BINARYSUM_BOUND_LEMMA = Miz3_inline.prove
 (`!k s. (!i. i IN s ==> i < k) ==> nsum s (\i. 2 EXP i) < 2 EXP k`,
  ("@binding:Library/binary.ml:83:4:BINARYSUM_BOUND_LEMMA:0", {miz|!(k:num) (s:num->bool).
    (!(i:num). (i:num) IN (s:num->bool) ==> (i:num) < (k:num))
    ==> (nsum:(num->bool)->(num->num)->num) (s:num->bool)
        (\(i:num). 2 EXP (i:num)) <
        2 EXP (k:num) [1]
proof
  !(s:num->bool).
      (!(i:num). (i:num) IN (s:num->bool) ==> (i:num) < 0)
      ==> (nsum:(num->bool)->(num->num)->num) (s:num->bool)
          (\(i:num). 2 EXP (i:num)) <
          2 EXP 0 [2]
    by SIMP_TAC [LT; GSYM NOT_EXISTS_THM; MEMBER_NOT_EMPTY; NSUM_CLAUSES; ARITH];
  !(k:num).
      (!(s:num->bool).
           (!(i:num). (i:num) IN (s:num->bool) ==> (i:num) < (k:num))
           ==> (nsum:(num->bool)->(num->num)->num) (s:num->bool)
               (\(i:num). 2 EXP (i:num)) <
               2 EXP (k:num))
      ==> (!(s:num->bool).
               (!(i:num).
                    (i:num) IN (s:num->bool)
                    ==> (i:num) < (SUC:num->num) (k:num))
               ==> (nsum:(num->bool)->(num->num)->num) (s:num->bool)
                   (\(i:num). 2 EXP (i:num)) <
                   2 EXP (SUC:num->num) (k:num)) [3]
  proof
    let k be num;
    assume !(s:num->bool).
               (!(i:num).
                    (i:num) IN (s:num->bool) ==> (i:num) < (k:num))
               ==> (nsum:(num->bool)->(num->num)->num) (s:num->bool)
                   (\(i:num). 2 EXP (i:num)) <
                   2 EXP (k:num) [4];
    !(s:num->bool).
        (!(i:num).
             (i:num) IN (s:num->bool)
             ==> (i:num) = (k:num) \/ (i:num) < (k:num))
        ==> (nsum:(num->bool)->(num->num)->num) (s:num->bool)
            (\(i:num). 2 EXP (i:num)) <
            2 EXP (SUC:num->num) (k:num) [5]
    proof
      let s be num->bool;
      assume !(i:num).
                 (i:num) IN (s:num->bool)
                 ==> (i:num) = (k:num) \/ (i:num) < (k:num) [6];
      (FINITE:(num->bool)->bool) (s:num->bool) [7]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [BOUNDED_FINITE; LE_LT]),4,6;
      (FINITE:(num->bool)->bool) (s:num->bool)
      ==> (nsum:(num->bool)->(num->num)->num) (s:num->bool)
          (\(i:num). 2 EXP (i:num)) <
          2 EXP (SUC:num->num) (k:num) [8]
      proof
        assume (FINITE:(num->bool)->bool) (s:num->bool) [9];
        (FINITE:(num->bool)->bool) (s:num->bool) /\
        (FINITE:(num->bool)->bool) (s:num->bool) /\
        (!(x:num).
             (x:num) IN
             (s:num->bool) DIFF
             (k:num) INSERT ((s:num->bool) DELETE (k:num))
             ==> 2 EXP (x:num) = 0) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM SET_TAC []),4,6,9;
        (FINITE:(num->bool)->bool) (s:num->bool) /\
        (FINITE:(num->bool)->bool)
        ((k:num) INSERT ((s:num->bool) DELETE (k:num))) /\
        (!(x:num).
             (x:num) IN
             (s:num->bool) DIFF
             (k:num) INSERT ((s:num->bool) DELETE (k:num))
             ==> (\(i:num). 2 EXP (i:num)) (x:num) = 0) [11]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [FINITE_INSERT; FINITE_DELETE]),4,6,9,10;
        (nsum:(num->bool)->(num->num)->num) (s:num->bool)
        (\(i:num). 2 EXP (i:num)) <=
        (nsum:(num->bool)->(num->num)->num)
        ((k:num) INSERT ((s:num->bool) DELETE (k:num)))
        (\(i:num). 2 EXP (i:num)) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC NSUM_SUBSET),4,6,9,11;
        !(i:num).
            (i:num) IN (s:num->bool) DELETE (k:num)
            ==> (i:num) < (k:num) [13]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM SET_TAC []),6,9;
        (nsum:(num->bool)->(num->num)->num)
        ((s:num->bool) DELETE (k:num))
        (\(i:num). 2 EXP (i:num)) <
        2 EXP (k:num) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),4,6,9,13;
        2 EXP (k:num) +
        (nsum:(num->bool)->(num->num)->num)
        ((s:num->bool) DELETE (k:num))
        (\(i:num). 2 EXP (i:num)) <
        2 EXP (SUC:num->num) (k:num) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EXP; ARITH_RULE (parse_term "a + b < 2 * a <=> b < a ")]),4,6,9,14;
        (nsum:(num->bool)->(num->num)->num)
        ((k:num) INSERT ((s:num->bool) DELETE (k:num)))
        (\(i:num). 2 EXP (i:num)) <
        2 EXP (SUC:num->num) (k:num) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [NSUM_CLAUSES; FINITE_DELETE; IN_DELETE]),4,6,9,15;
        (nsum:(num->bool)->(num->num)->num) (s:num->bool)
        (\(i:num). 2 EXP (i:num)) <=
        (nsum:(num->bool)->(num->num)->num)
        ((k:num) INSERT ((s:num->bool) DELETE (k:num)))
        (\(i:num). 2 EXP (i:num)) /\
        (nsum:(num->bool)->(num->num)->num)
        ((k:num) INSERT ((s:num->bool) DELETE (k:num)))
        (\(i:num). 2 EXP (i:num)) <
        2 EXP (SUC:num->num) (k:num) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,6,9,12,16;
        ?(n:num).
            (nsum:(num->bool)->(num->num)->num) (s:num->bool)
            (\(i:num). 2 EXP (i:num)) <=
            (n:num) /\
            (n:num) < 2 EXP (SUC:num->num) (k:num) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "nsum (k INSERT (s DELETE k)) (\\i. 2 EXP i)")),4,6,9,17;
        (nsum:(num->bool)->(num->num)->num) (s:num->bool)
        (\(i:num). 2 EXP (i:num)) <
        2 EXP (SUC:num->num) (k:num) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LET_TRANS),4,6,9,18;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),4,6,9,19;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "FINITE(s:num->bool)") ASSUME_TAC),4,6,7,8;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [LT; GSYM NOT_EXISTS_THM; MEMBER_NOT_EMPTY; NSUM_CLAUSES; ARITH]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let BINARYSUM_DIV_DIVISIBLE = Miz3_inline.prove
 (`!s k. FINITE s /\ (!i. i IN s ==> k <= i)
         ==> nsum s (\i. 2 EXP i) = 2 EXP k * nsum s (\i. 2 EXP (i - k))`,
  ("@binding:Library/binary.ml:97:4:BINARYSUM_DIV_DIVISIBLE:0", {miz|!(s:num->bool) (k:num).
    (FINITE:(num->bool)->bool) (s:num->bool) /\
    (!(i:num). (i:num) IN (s:num->bool) ==> (k:num) <= (i:num))
    ==> (nsum:(num->bool)->(num->num)->num) (s:num->bool)
        (\(i:num). 2 EXP (i:num)) =
        2 EXP (k:num) *
        (nsum:(num->bool)->(num->num)->num) (s:num->bool)
        (\(i:num). 2 EXP ((i:num) - (k:num))) [1]
proof
  !(x:num) (s:num->bool).
      (!(k:num).
           (!(i:num). (i:num) IN (s:num->bool) ==> (k:num) <= (i:num))
           ==> (nsum:(num->bool)->(num->num)->num) (s:num->bool)
               (\(i:num). 2 EXP (i:num)) =
               2 EXP (k:num) *
               (nsum:(num->bool)->(num->num)->num) (s:num->bool)
               (\(i:num). 2 EXP ((i:num) - (k:num)))) /\
      ~((x:num) IN (s:num->bool)) /\
      (FINITE:(num->bool)->bool) (s:num->bool)
      ==> (!(k:num).
               (!(i:num).
                    (i:num) = (x:num) \/ (i:num) IN (s:num->bool)
                    ==> (k:num) <= (i:num))
               ==> 2 EXP (x:num) =
                   2 EXP (k:num) * 2 EXP ((x:num) - (k:num))) [2] by SIMP_TAC
  [GSYM EXP_ADD; ARITH_RULE (parse_term "i <= k:num ==> i + k - i = k")];
  !(x:num) (s:num->bool).
      (!(k:num).
           (!(i:num). (i:num) IN (s:num->bool) ==> (k:num) <= (i:num))
           ==> (nsum:(num->bool)->(num->num)->num) (s:num->bool)
               (\(i:num). 2 EXP (i:num)) =
               2 EXP (k:num) *
               (nsum:(num->bool)->(num->num)->num) (s:num->bool)
               (\(i:num). 2 EXP ((i:num) - (k:num)))) /\
      ~((x:num) IN (s:num->bool)) /\
      (FINITE:(num->bool)->bool) (s:num->bool)
      ==> (!(k:num).
               (!(i:num).
                    (i:num) IN (x:num) INSERT (s:num->bool)
                    ==> (k:num) <= (i:num))
               ==> 2 EXP (x:num) +
                   (nsum:(num->bool)->(num->num)->num) (s:num->bool)
                   (\(i:num). 2 EXP (i:num)) =
                   2 EXP (k:num) *
                   (2 EXP ((x:num) - (k:num)) +
                    (nsum:(num->bool)->(num->num)->num) (s:num->bool)
                    (\(i:num). 2 EXP ((i:num) - (k:num))))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [IN_INSERT; ADD_ASSOC; EQ_ADD_RCANCEL; LEFT_ADD_DISTRIB]),2;
  (!(k:num).
       (!(i:num). (i:num) IN {} ==> (k:num) <= (i:num))
       ==> (nsum:(num->bool)->(num->num)->num) {}
           (\(i:num). 2 EXP (i:num)) =
           2 EXP (k:num) *
           (nsum:(num->bool)->(num->num)->num) {}
           (\(i:num). 2 EXP ((i:num) - (k:num)))) /\
  (!(x:num) (s:num->bool).
       (!(k:num).
            (!(i:num). (i:num) IN (s:num->bool) ==> (k:num) <= (i:num))
            ==> (nsum:(num->bool)->(num->num)->num) (s:num->bool)
                (\(i:num). 2 EXP (i:num)) =
                2 EXP (k:num) *
                (nsum:(num->bool)->(num->num)->num) (s:num->bool)
                (\(i:num). 2 EXP ((i:num) - (k:num)))) /\
       ~((x:num) IN (s:num->bool)) /\
       (FINITE:(num->bool)->bool) (s:num->bool)
       ==> (!(k:num).
                (!(i:num).
                     (i:num) IN (x:num) INSERT (s:num->bool)
                     ==> (k:num) <= (i:num))
                ==> (nsum:(num->bool)->(num->num)->num)
                    ((x:num) INSERT (s:num->bool))
                    (\(i:num). 2 EXP (i:num)) =
                    2 EXP (k:num) *
                    (nsum:(num->bool)->(num->num)->num)
                    ((x:num) INSERT (s:num->bool))
                    (\(i:num). 2 EXP ((i:num) - (k:num))))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [NSUM_CLAUSES; DIV_0; EXP_EQ_0; ARITH_EQ; MULT_CLAUSES]),3;
  !(s:num->bool).
      (FINITE:(num->bool)->bool) (s:num->bool)
      ==> (!(k:num).
               (!(i:num).
                    (i:num) IN (s:num->bool) ==> (k:num) <= (i:num))
               ==> (nsum:(num->bool)->(num->num)->num) (s:num->bool)
                   (\(i:num). 2 EXP (i:num)) =
                   2 EXP (k:num) *
                   (nsum:(num->bool)->(num->num)->num) (s:num->bool)
                   (\(i:num). 2 EXP ((i:num) - (k:num)))) [5]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),5;
|miz}));;

let BINARYSUM_DIV = Miz3_inline.prove
 (`!k s. FINITE s
         ==> (nsum s (\j. 2 EXP j)) DIV (2 EXP k) =
             nsum s (\j. if j < k then 0 else 2 EXP (j - k))`,
  ("@binding:Library/binary.ml:106:4:BINARYSUM_DIV:0", {miz|!(k:num) (s:num->bool).
    (FINITE:(num->bool)->bool) (s:num->bool)
    ==> (nsum:(num->bool)->(num->num)->num) (s:num->bool)
        (\(j:num). 2 EXP (j:num)) DIV
        2 EXP (k:num) =
        (nsum:(num->bool)->(num->num)->num) (s:num->bool)
        (\(j:num).
             if (j:num) < (k:num) then 0 else 2 EXP ((j:num) - (k:num))) [1]
proof
  !(s:num->bool) (k:num).
      (FINITE:(num->bool)->bool) (s:num->bool)
      ==> (nsum:(num->bool)->(num->num)->num) (s:num->bool)
          (\(j:num). 2 EXP (j:num)) DIV
          2 EXP (k:num) =
          (nsum:(num->bool)->(num->num)->num) (s:num->bool)
          (\(j:num).
               if (j:num) < (k:num)
               then 0
               else 2 EXP ((j:num) - (k:num))) [2]
  proof
    let s be num->bool;
    let k be num;
    assume (FINITE:(num->bool)->bool) (s:num->bool) [3];
    !(i:num).
        ~(((i:num) < (k:num) /\ (i:num) IN (s:num->bool)) /\
          (k:num) <= (i:num) /\
          (i:num) IN (s:num->bool)) [4]
    proof
      let i be num;
      (i:num) IN (s:num->bool)
      ==> ~(((i:num) < (k:num) /\ (i:num) IN (s:num->bool)) /\
            (k:num) <= (i:num) /\
            (i:num) IN (s:num->bool)) [5]
      proof
        assume (i:num) IN (s:num->bool) [6];
        ~((i:num) < (k:num) /\ (k:num) <= (i:num)) [7]
          by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),3,6;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,6,7;
      ~((i:num) IN (s:num->bool))
      ==> ~(((i:num) < (k:num) /\ (i:num) IN (s:num->bool)) /\
            (k:num) <= (i:num) /\
            (i:num) IN (s:num->bool)) [8]
      proof
        assume ~((i:num) IN (s:num->bool)) [9];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),3,9;
    qed
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "(i:num) IN s")),3,5,8;
    !(x:num).
        ~(((x:num) < (k:num) /\ (x:num) IN (s:num->bool)) /\
          (k:num) <= (x:num) /\
          (x:num) IN (s:num->bool)) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "i:num")),3,4;
    !(i:num).
        ((i:num) < (k:num) /\ (i:num) IN (s:num->bool) \/
         (k:num) <= (i:num) /\ (i:num) IN (s:num->bool)) =
        ((i:num) IN (s:num->bool)) [11]
    proof
      let i be num;
      (i:num) IN (s:num->bool)
      ==> ((i:num) < (k:num) /\ (i:num) IN (s:num->bool) \/
           (k:num) <= (i:num) /\ (i:num) IN (s:num->bool)) =
          ((i:num) IN (s:num->bool)) [12]
      proof
        assume (i:num) IN (s:num->bool) [13];
        (i:num) < (k:num) \/ (k:num) <= (i:num) [14]
          by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),3,13;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,13,14;
      ~((i:num) IN (s:num->bool))
      ==> ((i:num) < (k:num) /\ (i:num) IN (s:num->bool) \/
           (k:num) <= (i:num) /\ (i:num) IN (s:num->bool)) =
          ((i:num) IN (s:num->bool)) [15]
      proof
        assume ~((i:num) IN (s:num->bool)) [16];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),3,16;
    qed
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "(i:num) IN s")),3,12,15;
    !(x:num).
        ((x:num) < (k:num) /\ (x:num) IN (s:num->bool) \/
         (k:num) <= (x:num) /\ (x:num) IN (s:num->bool)) =
        ((x:num) IN (s:num->bool)) [17]
      by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "i:num")),3,11;
    (!(x:num).
         ~(((x:num) < (k:num) /\ (x:num) IN (s:num->bool)) /\
           (k:num) <= (x:num) /\
           (x:num) IN (s:num->bool))) /\
    (!(x:num).
         ((x:num) < (k:num) /\ (x:num) IN (s:num->bool) \/
          (k:num) <= (x:num) /\ (x:num) IN (s:num->bool)) =
         ((x:num) IN (s:num->bool))) [18]
      by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),3,10,17;
    ((((/\) :bool->bool->bool)
    ((FINITE :(num->bool)->bool) (s :num->bool)))
    ((((/\) :bool->bool->bool)
     ((((=) :(num->bool)->(num->bool)->bool)
       ((((INTER) :(num->bool)->(num->bool)->num->bool)
         ((GSPEC :(num->bool)->num->bool)
          (\(v :num).
           (((?) :(num->bool)->bool)
            (\(i :num).
             ((((SETSPEC :num->bool->num->bool) (v :num))
               ((((/\) :bool->bool->bool)
                 ((((<) :num->num->bool) (i :num)) (k :num)))
                ((((IN) :num->(num->bool)->bool) (i :num))
                 (s :num->bool)))) (i :num)))))))
        ((GSPEC :(num->bool)->num->bool)
         (\(v :num).
          (((?) :(num->bool)->bool)
           (\(i :num).
            ((((SETSPEC :num->bool->num->bool) (v :num))
              ((((/\) :bool->bool->bool)
                ((((<=) :num->num->bool) (k :num)) (i :num)))
               ((((IN) :num->(num->bool)->bool) (i :num))
                (s :num->bool)))) (i :num)))))))) (EMPTY :num->bool)))
    ((((=) :(num->bool)->(num->bool)->bool)
      ((((UNION) :(num->bool)->(num->bool)->num->bool)
        ((GSPEC :(num->bool)->num->bool)
         (\(v :num).
          (((?) :(num->bool)->bool)
           (\(i :num).
            ((((SETSPEC :num->bool->num->bool) (v :num))
              ((((/\) :bool->bool->bool)
                ((((<) :num->num->bool) (i :num)) (k :num)))
               ((((IN) :num->(num->bool)->bool) (i :num))
                (s :num->bool)))) (i :num)))))))
       ((GSPEC :(num->bool)->num->bool)
        (\(v :num).
         (((?) :(num->bool)->bool)
          (\(i :num).
           ((((SETSPEC :num->bool->num->bool) (v :num))
             ((((/\) :bool->bool->bool)
               ((((<=) :num->num->bool) (k :num)) (i :num)))
              ((((IN) :num->(num->bool)->bool) (i :num))
               (s :num->bool)))) (i :num)))))))) (s :num->bool)))) [19]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [EXTENSION; IN_INTER; IN_UNION; IN_ELIM_THM; NOT_IN_EMPTY]),3,18;
    (nsum:(num->bool)->(num->num)->num)
    {(i:num) | (i:num) < (k:num) /\ (i:num) IN (s:num->bool)}
    (\(j:num). 2 EXP (j:num)) +
    (nsum:(num->bool)->(num->num)->num)
    {(i:num) | (k:num) <= (i:num) /\ (i:num) IN (s:num->bool)}
    (\(j:num). 2 EXP (j:num)) =
    (nsum:(num->bool)->(num->num)->num) (s:num->bool)
    (\(j:num). 2 EXP (j:num)) [20]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC NSUM_UNION_EQ),3,19;
    (nsum:(num->bool)->(num->num)->num) (s:num->bool)
    (\(j:num). 2 EXP (j:num)) =
    (nsum:(num->bool)->(num->num)->num)
    {(i:num) | (i:num) < (k:num) /\ (i:num) IN (s:num->bool)}
    (\(j:num). 2 EXP (j:num)) +
    (nsum:(num->bool)->(num->num)->num)
    {(i:num) | (k:num) <= (i:num) /\ (i:num) IN (s:num->bool)}
    (\(j:num). 2 EXP (j:num)) [21]
      by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC SYM_CONV),3,20;
    ((DIV):num->num->num)
    ((nsum:(num->bool)->(num->num)->num) (s:num->bool)
    (\(j:num). 2 EXP (j:num))) =
    ((DIV):num->num->num)
    ((nsum:(num->bool)->(num->num)->num)
     {(i:num) | (i:num) < (k:num) /\ (i:num) IN (s:num->bool)}
     (\(j:num). 2 EXP (j:num)) +
     (nsum:(num->bool)->(num->num)->num)
     {(i:num) | (k:num) <= (i:num) /\ (i:num) IN (s:num->bool)}
     (\(j:num). 2 EXP (j:num))) [22]
      by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),3,21;
    (nsum:(num->bool)->(num->num)->num) (s:num->bool)
    (\(j:num). 2 EXP (j:num)) DIV
    2 EXP (k:num) =
    ((nsum:(num->bool)->(num->num)->num)
     {(i:num) | (i:num) < (k:num) /\ (i:num) IN (s:num->bool)}
     (\(j:num). 2 EXP (j:num)) +
     (nsum:(num->bool)->(num->num)->num)
     {(i:num) | (k:num) <= (i:num) /\ (i:num) IN (s:num->bool)}
     (\(j:num). 2 EXP (j:num))) DIV
    2 EXP (k:num) [23] by MIZ3_HOL_BRANCHES [""] 1 (AP_THM_TAC),3,22;
    (FINITE:(num->bool)->bool) (s:num->bool) /\
    {(i:num) | (k:num) <= (i:num) /\ (i:num) IN (s:num->bool)} SUBSET
    (s:num->bool) [24]
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [SUBSET; IN_ELIM_THM]),3;
    ?(t:num->bool).
        (FINITE:(num->bool)->bool) (t:num->bool) /\
        {(i:num) | (k:num) <= (i:num) /\ (i:num) IN (s:num->bool)} SUBSET
        (t:num->bool) [25]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "s:num->bool")),3,24;
    (FINITE:(num->bool)->bool)
    {(i:num) | (k:num) <= (i:num) /\ (i:num) IN (s:num->bool)} [26]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC FINITE_SUBSET),3,25;
    ((((/\) :bool->bool->bool)
      ((FINITE :(num->bool)->bool)
       ((GSPEC :(num->bool)->num->bool)
        (\(v :num).
         (((?) :(num->bool)->bool)
          (\(i :num).
           ((((SETSPEC :num->bool->num->bool) (v :num))
             ((((/\) :bool->bool->bool)
               ((((<=) :num->num->bool) (k :num)) (i :num)))
              ((((IN) :num->(num->bool)->bool) (i :num))
               (s :num->bool)))) (i :num))))))))
     (((!) :(num->bool)->bool)
      (\(j :num).
       ((((==>) :bool->bool->bool)
         ((((IN) :num->(num->bool)->bool) (j :num))
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(i :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((((/\) :bool->bool->bool)
                  ((((<=) :num->num->bool) (k :num)) (i :num)))
                 ((((IN) :num->(num->bool)->bool) (i :num))
                  (s :num->bool)))) (i :num))))))))
        ((((<=) :num->num->bool) (k :num)) (j :num)))))) [27]
      by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [IN_ELIM_THM]),3,26;
    ((((=) :num->num->bool)
      (((nsum :(num->bool)->(num->num)->num)
        ((GSPEC :(num->bool)->num->bool)
         (\(v :num).
          (((?) :(num->bool)->bool)
           (\(i :num).
            ((((SETSPEC :num->bool->num->bool) (v :num))
              ((((/\) :bool->bool->bool)
                ((((<=) :num->num->bool) (k :num)) (i :num)))
               ((((IN) :num->(num->bool)->bool) (i :num))
                (s :num->bool)))) (i :num)))))))
       (\(j :num).
        ((((EXP) :num->num->num)
          ((NUMERAL :num->num)
           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))) (j :num)))))
     ((((*) :num->num->num)
       ((((EXP) :num->num->num)
         ((NUMERAL :num->num)
          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))) (k :num)))
      (((nsum :(num->bool)->(num->num)->num)
        ((GSPEC :(num->bool)->num->bool)
         (\(v :num).
          (((?) :(num->bool)->bool)
           (\(i :num).
            ((((SETSPEC :num->bool->num->bool) (v :num))
              ((((/\) :bool->bool->bool)
                ((((<=) :num->num->bool) (k :num)) (i :num)))
               ((((IN) :num->(num->bool)->bool) (i :num))
                (s :num->bool)))) (i :num)))))))
       (\(i :num).
        ((((EXP) :num->num->num)
          ((NUMERAL :num->num)
           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
         ((((-) :num->num->num) (i :num)) (k :num))))))) [28]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC BINARYSUM_DIV_DIVISIBLE),3,27;
    !(x:num).
        (x:num) IN
        {(x':num) | (k:num) <= (x':num) /\ (x':num) IN (s:num->bool)}
        ==> (\(i:num). 2 EXP ((i:num) - (k:num))) (x:num) =
            (\(j:num).
                 if (j:num) < (k:num)
                 then 0
                 else 2 EXP ((j:num) - (k:num)))
            (x:num) [29]
      by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [IN_ELIM_THM; ARITH_RULE (parse_term "k <= j:num ==> ~(j < k)")]),3;
    ((((=) :num->num->bool)
      (((nsum :(num->bool)->(num->num)->num)
        ((GSPEC :(num->bool)->num->bool)
         (\(v :num).
          (((?) :(num->bool)->bool)
           (\(x :num).
            ((((SETSPEC :num->bool->num->bool) (v :num))
              ((((/\) :bool->bool->bool)
                ((((<=) :num->num->bool) (k :num)) (x :num)))
               ((((IN) :num->(num->bool)->bool) (x :num))
                (s :num->bool)))) (x :num)))))))
       (\(i :num).
        ((((EXP) :num->num->num)
          ((NUMERAL :num->num)
           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
         ((((-) :num->num->num) (i :num)) (k :num))))))
     (((nsum :(num->bool)->(num->num)->num)
       ((GSPEC :(num->bool)->num->bool)
        (\(v :num).
         (((?) :(num->bool)->bool)
          (\(x :num).
           ((((SETSPEC :num->bool->num->bool) (v :num))
             ((((/\) :bool->bool->bool)
               ((((<=) :num->num->bool) (k :num)) (x :num)))
              ((((IN) :num->(num->bool)->bool) (x :num))
               (s :num->bool)))) (x :num)))))))
      (\(j :num).
       ((((COND :bool->num->num->num)
          ((((<) :num->num->bool) (j :num)) (k :num)))
         ((NUMERAL :num->num) (_0 :num)))
        ((((EXP) :num->num->num)
          ((NUMERAL :num->num)
           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
         ((((-) :num->num->num) (j :num)) (k :num))))))) [30]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC NSUM_EQ),3,29;
    (nsum:(num->bool)->(num->num)->num)
    {(x:num) | (k:num) <= (x:num) /\ (x:num) IN (s:num->bool)}
    (\(i:num). 2 EXP ((i:num) - (k:num))) =
    (nsum:(num->bool)->(num->num)->num)
    {(x:num) | (x:num) IN (s:num->bool) /\
               ~(~((x:num) < (k:num))
                 ==> 2 EXP ((x:num) - (k:num)) = 0)}
    (\(j:num).
         if (j:num) < (k:num) then 0 else 2 EXP ((j:num) - (k:num))) [31]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXP_EQ_0; ARITH; NOT_LT; CONJ_ACI]),3,30;
    (nsum:(num->bool)->(num->num)->num)
    {(x:num) | (k:num) <= (x:num) /\ (x:num) IN (s:num->bool)}
    (\(i:num). 2 EXP ((i:num) - (k:num))) =
    (nsum:(num->bool)->(num->num)->num)
    {(x:num) | (x:num) IN (s:num->bool) /\
               ~((if (x:num) < (k:num)
                  then 0
                  else 2 EXP ((x:num) - (k:num))) =
                 0)}
    (\(j:num).
         if (j:num) < (k:num) then 0 else 2 EXP ((j:num) - (k:num))) [32]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [ARITH_RULE (parse_term "(if p then 0 else q) = 0 <=> ~p ==> q = 0")]),3,31;
    (nsum:(num->bool)->(num->num)->num)
    ((support:(num->num->num)->(num->num)->(num->bool)->num->bool)
     ((+):num->num->num)
     (\(i:num). 2 EXP ((i:num) - (k:num)))
    {(i:num) | (k:num) <= (i:num) /\ (i:num) IN (s:num->bool)})
    (\(i:num). 2 EXP ((i:num) - (k:num))) =
    (nsum:(num->bool)->(num->num)->num)
    ((support:(num->num->num)->(num->num)->(num->bool)->num->bool)
     ((+):num->num->num)
     (\(j:num).
          if (j:num) < (k:num) then 0 else 2 EXP ((j:num) - (k:num)))
    (s:num->bool))
    (\(j:num).
         if (j:num) < (k:num) then 0 else 2 EXP ((j:num) - (k:num))) [33]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [support; NEUTRAL_ADD; EXP_EQ_0; ARITH; IN_ELIM_THM]),3,32;
    (nsum:(num->bool)->(num->num)->num)
    {(i:num) | (k:num) <= (i:num) /\ (i:num) IN (s:num->bool)}
    (\(i:num). 2 EXP ((i:num) - (k:num))) =
    (nsum:(num->bool)->(num->num)->num) (s:num->bool)
    (\(j:num).
         if (j:num) < (k:num) then 0 else 2 EXP ((j:num) - (k:num))) [34]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [GSYM NSUM_SUPPORT]),3,33;
    2 EXP (k:num) *
    (nsum:(num->bool)->(num->num)->num)
    {(i:num) | (k:num) <= (i:num) /\ (i:num) IN (s:num->bool)}
    (\(i:num). 2 EXP ((i:num) - (k:num))) =
    2 EXP (k:num) *
    (nsum:(num->bool)->(num->num)->num) (s:num->bool)
    (\(j:num).
         if (j:num) < (k:num) then 0 else 2 EXP ((j:num) - (k:num))) [35]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EQ_MULT_LCANCEL; EXP_EQ_0; ARITH_EQ]),3,34;
    2 EXP (k:num) *
    (nsum:(num->bool)->(num->num)->num)
    {(i:num) | (k:num) <= (i:num) /\ (i:num) IN (s:num->bool)}
    (\(i:num). 2 EXP ((i:num) - (k:num))) =
    (nsum:(num->bool)->(num->num)->num) (s:num->bool)
    (\(j:num).
         if (j:num) < (k:num) then 0 else 2 EXP ((j:num) - (k:num))) *
    2 EXP (k:num) [36]
      by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC RAND_CONV [MULT_SYM]),3,35;
    ((((/\) :bool->bool->bool)
      ((((=) :num->num->bool)
        (((nsum :(num->bool)->(num->num)->num)
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(i :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((((/\) :bool->bool->bool)
                  ((((<=) :num->num->bool) (k :num)) (i :num)))
                 ((((IN) :num->(num->bool)->bool) (i :num))
                  (s :num->bool)))) (i :num)))))))
         (\(j :num).
          ((((EXP) :num->num->num)
            ((NUMERAL :num->num)
             ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
           (j :num)))))
       ((((*) :num->num->num)
         ((((EXP) :num->num->num)
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))) (k :num)))
        (((nsum :(num->bool)->(num->num)->num)
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(i :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((((/\) :bool->bool->bool)
                  ((((<=) :num->num->bool) (k :num)) (i :num)))
                 ((((IN) :num->(num->bool)->bool) (i :num))
                  (s :num->bool)))) (i :num)))))))
         (\(i :num).
          ((((EXP) :num->num->num)
            ((NUMERAL :num->num)
             ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
           ((((-) :num->num->num) (i :num)) (k :num))))))))
     ((((=) :num->num->bool)
       ((((*) :num->num->num)
         ((((EXP) :num->num->num)
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))) (k :num)))
        (((nsum :(num->bool)->(num->num)->num)
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(i :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((((/\) :bool->bool->bool)
                  ((((<=) :num->num->bool) (k :num)) (i :num)))
                 ((((IN) :num->(num->bool)->bool) (i :num))
                  (s :num->bool)))) (i :num)))))))
         (\(i :num).
          ((((EXP) :num->num->num)
            ((NUMERAL :num->num)
             ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
           ((((-) :num->num->num) (i :num)) (k :num)))))))
      ((((*) :num->num->num)
        (((nsum :(num->bool)->(num->num)->num) (s :num->bool))
         (\(j :num).
          ((((COND :bool->num->num->num)
             ((((<) :num->num->bool) (j :num)) (k :num)))
            ((NUMERAL :num->num) (_0 :num)))
           ((((EXP) :num->num->num)
             ((NUMERAL :num->num)
              ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
            ((((-) :num->num->num) (j :num)) (k :num)))))))
       ((((EXP) :num->num->num)
         ((NUMERAL :num->num)
          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))) (k :num))))) [37]
      by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),3,28,36;
    ?(y:num).
        (nsum:(num->bool)->(num->num)->num)
        {(i:num) | (k:num) <= (i:num) /\ (i:num) IN (s:num->bool)}
        (\(j:num). 2 EXP (j:num)) =
        (y:num) /\
        (y:num) =
        (nsum:(num->bool)->(num->num)->num) (s:num->bool)
        (\(j:num).
             if (j:num) < (k:num) then 0 else 2 EXP ((j:num) - (k:num))) *
        2 EXP (k:num) [38]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC
  (parse_term "2 EXP k * nsum {i | k <= i /\\ i IN s} (\\i. 2 EXP (i - k))")),3,37;
    (nsum:(num->bool)->(num->num)->num)
    {(i:num) | (k:num) <= (i:num) /\ (i:num) IN (s:num->bool)}
    (\(j:num). 2 EXP (j:num)) =
    (nsum:(num->bool)->(num->num)->num) (s:num->bool)
    (\(j:num).
         if (j:num) < (k:num) then 0 else 2 EXP ((j:num) - (k:num))) *
    2 EXP (k:num) [39]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC EQ_TRANS),3,38;
    ((((=) :num->num->bool)
      ((((+) :num->num->num)
        (((nsum :(num->bool)->(num->num)->num)
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(i :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((((/\) :bool->bool->bool)
                  ((((<) :num->num->bool) (i :num)) (k :num)))
                 ((((IN) :num->(num->bool)->bool) (i :num))
                  (s :num->bool)))) (i :num)))))))
         (\(j :num).
          ((((EXP) :num->num->num)
            ((NUMERAL :num->num)
             ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
           (j :num)))))
       (((nsum :(num->bool)->(num->num)->num)
         ((GSPEC :(num->bool)->num->bool)
          (\(v :num).
           (((?) :(num->bool)->bool)
            (\(i :num).
             ((((SETSPEC :num->bool->num->bool) (v :num))
               ((((/\) :bool->bool->bool)
                 ((((<=) :num->num->bool) (k :num)) (i :num)))
                ((((IN) :num->(num->bool)->bool) (i :num))
                 (s :num->bool)))) (i :num)))))))
        (\(j :num).
         ((((EXP) :num->num->num)
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))) (j :num))))))
     ((((+) :num->num->num)
       ((((*) :num->num->num)
         (((nsum :(num->bool)->(num->num)->num) (s :num->bool))
          (\(j :num).
           ((((COND :bool->num->num->num)
              ((((<) :num->num->bool) (j :num)) (k :num)))
             ((NUMERAL :num->num) (_0 :num)))
            ((((EXP) :num->num->num)
              ((NUMERAL :num->num)
               ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
             ((((-) :num->num->num) (j :num)) (k :num)))))))
        ((((EXP) :num->num->num)
          ((NUMERAL :num->num)
           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))) (k :num))))
      (((nsum :(num->bool)->(num->num)->num)
        ((GSPEC :(num->bool)->num->bool)
         (\(v :num).
          (((?) :(num->bool)->bool)
           (\(i :num).
            ((((SETSPEC :num->bool->num->bool) (v :num))
              ((((/\) :bool->bool->bool)
                ((((<) :num->num->bool) (i :num)) (k :num)))
               ((((IN) :num->(num->bool)->bool) (i :num))
                (s :num->bool)))) (i :num)))))))
       (\(j :num).
        ((((EXP) :num->num->num)
          ((NUMERAL :num->num)
           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))) (j :num)))))) [40]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "a + x:num = y + a <=> x = y")]),3,39;
    ((((/\) :bool->bool->bool)
      ((((=) :num->num->bool)
        ((((+) :num->num->num)
          (((nsum :(num->bool)->(num->num)->num)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(i :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((((/\) :bool->bool->bool)
                    ((((<) :num->num->bool) (i :num)) (k :num)))
                   ((((IN) :num->(num->bool)->bool) (i :num))
                    (s :num->bool)))) (i :num)))))))
           (\(j :num).
            ((((EXP) :num->num->num)
              ((NUMERAL :num->num)
               ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
             (j :num)))))
         (((nsum :(num->bool)->(num->num)->num)
           ((GSPEC :(num->bool)->num->bool)
            (\(v :num).
             (((?) :(num->bool)->bool)
              (\(i :num).
               ((((SETSPEC :num->bool->num->bool) (v :num))
                 ((((/\) :bool->bool->bool)
                   ((((<=) :num->num->bool) (k :num)) (i :num)))
                  ((((IN) :num->(num->bool)->bool) (i :num))
                   (s :num->bool)))) (i :num)))))))
          (\(j :num).
           ((((EXP) :num->num->num)
             ((NUMERAL :num->num)
              ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
            (j :num))))))
       ((((+) :num->num->num)
         ((((*) :num->num->num)
           (((nsum :(num->bool)->(num->num)->num) (s :num->bool))
            (\(j :num).
             ((((COND :bool->num->num->num)
                ((((<) :num->num->bool) (j :num)) (k :num)))
               ((NUMERAL :num->num) (_0 :num)))
              ((((EXP) :num->num->num)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
               ((((-) :num->num->num) (j :num)) (k :num)))))))
          ((((EXP) :num->num->num)
            ((NUMERAL :num->num)
             ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
           (k :num))))
        (((nsum :(num->bool)->(num->num)->num)
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(i :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((((/\) :bool->bool->bool)
                  ((((<) :num->num->bool) (i :num)) (k :num)))
                 ((((IN) :num->(num->bool)->bool) (i :num))
                  (s :num->bool)))) (i :num)))))))
         (\(j :num).
          ((((EXP) :num->num->num)
            ((NUMERAL :num->num)
             ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
           (j :num)))))))
     ((((<) :num->num->bool)
       (((nsum :(num->bool)->(num->num)->num)
         ((GSPEC :(num->bool)->num->bool)
          (\(v :num).
           (((?) :(num->bool)->bool)
            (\(i :num).
             ((((SETSPEC :num->bool->num->bool) (v :num))
               ((((/\) :bool->bool->bool)
                 ((((<) :num->num->bool) (i :num)) (k :num)))
                ((((IN) :num->(num->bool)->bool) (i :num))
                 (s :num->bool)))) (i :num)))))))
        (\(j :num).
         ((((EXP) :num->num->num)
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))) (j :num)))))
      ((((EXP) :num->num->num)
        ((NUMERAL :num->num)
         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))) (k :num)))) [41]
      by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [BINARYSUM_BOUND_LEMMA; IN_ELIM_THM]),3,40;
    ?(r:num).
        (nsum:(num->bool)->(num->num)->num)
        {(i:num) | (i:num) < (k:num) /\ (i:num) IN (s:num->bool)}
        (\(j:num). 2 EXP (j:num)) +
        (nsum:(num->bool)->(num->num)->num)
        {(i:num) | (k:num) <= (i:num) /\ (i:num) IN (s:num->bool)}
        (\(j:num). 2 EXP (j:num)) =
        (nsum:(num->bool)->(num->num)->num) (s:num->bool)
        (\(j:num).
             if (j:num) < (k:num) then 0 else 2 EXP ((j:num) - (k:num))) *
        2 EXP (k:num) +
        (r:num) /\
        (r:num) < 2 EXP (k:num) [42]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "nsum {i | i < k /\\ i IN s} (\\j. 2 EXP j)")),3,41;
    ((nsum:(num->bool)->(num->num)->num)
     {(i:num) | (i:num) < (k:num) /\ (i:num) IN (s:num->bool)}
     (\(j:num). 2 EXP (j:num)) +
     (nsum:(num->bool)->(num->num)->num)
     {(i:num) | (k:num) <= (i:num) /\ (i:num) IN (s:num->bool)}
     (\(j:num). 2 EXP (j:num))) DIV
    2 EXP (k:num) =
    (nsum:(num->bool)->(num->num)->num) (s:num->bool)
    (\(j:num).
         if (j:num) < (k:num) then 0 else 2 EXP ((j:num) - (k:num))) [43]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC DIV_UNIQ),3,42;
    ((((/\) :bool->bool->bool)
      ((((=) :num->num->bool)
        ((((DIV) :num->num->num)
          (((nsum :(num->bool)->(num->num)->num) (s :num->bool))
           (\(j :num).
            ((((EXP) :num->num->num)
              ((NUMERAL :num->num)
               ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
             (j :num)))))
         ((((EXP) :num->num->num)
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))) (k :num))))
       ((((DIV) :num->num->num)
         ((((+) :num->num->num)
           (((nsum :(num->bool)->(num->num)->num)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(i :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((/\) :bool->bool->bool)
                     ((((<) :num->num->bool) (i :num)) (k :num)))
                    ((((IN) :num->(num->bool)->bool) (i :num))
                     (s :num->bool)))) (i :num)))))))
            (\(j :num).
             ((((EXP) :num->num->num)
               ((NUMERAL :num->num)
                ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
              (j :num)))))
          (((nsum :(num->bool)->(num->num)->num)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(i :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((((/\) :bool->bool->bool)
                    ((((<=) :num->num->bool) (k :num)) (i :num)))
                   ((((IN) :num->(num->bool)->bool) (i :num))
                    (s :num->bool)))) (i :num)))))))
           (\(j :num).
            ((((EXP) :num->num->num)
              ((NUMERAL :num->num)
               ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
             (j :num))))))
        ((((EXP) :num->num->num)
          ((NUMERAL :num->num)
           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))) (k :num)))))
     ((((=) :num->num->bool)
       ((((DIV) :num->num->num)
         ((((+) :num->num->num)
           (((nsum :(num->bool)->(num->num)->num)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(i :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((/\) :bool->bool->bool)
                     ((((<) :num->num->bool) (i :num)) (k :num)))
                    ((((IN) :num->(num->bool)->bool) (i :num))
                     (s :num->bool)))) (i :num)))))))
            (\(j :num).
             ((((EXP) :num->num->num)
               ((NUMERAL :num->num)
                ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
              (j :num)))))
          (((nsum :(num->bool)->(num->num)->num)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(i :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((((/\) :bool->bool->bool)
                    ((((<=) :num->num->bool) (k :num)) (i :num)))
                   ((((IN) :num->(num->bool)->bool) (i :num))
                    (s :num->bool)))) (i :num)))))))
           (\(j :num).
            ((((EXP) :num->num->num)
              ((NUMERAL :num->num)
               ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
             (j :num))))))
        ((((EXP) :num->num->num)
          ((NUMERAL :num->num)
           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))) (k :num))))
      (((nsum :(num->bool)->(num->num)->num) (s :num->bool))
       (\(j :num).
        ((((COND :bool->num->num->num)
           ((((<) :num->num->bool) (j :num)) (k :num)))
          ((NUMERAL :num->num) (_0 :num)))
         ((((EXP) :num->num->num)
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
          ((((-) :num->num->num) (j :num)) (k :num)))))))) [44]
      by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),3,23,43;
    ?(y:num).
        (nsum:(num->bool)->(num->num)->num) (s:num->bool)
        (\(j:num). 2 EXP (j:num)) DIV
        2 EXP (k:num) =
        (y:num) /\
        (y:num) =
        (nsum:(num->bool)->(num->num)->num) (s:num->bool)
        (\(j:num).
             if (j:num) < (k:num) then 0 else 2 EXP ((j:num) - (k:num))) [45]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC
  (parse_term
     "(nsum {i | i < k /\\ i IN s} (\\j. 2 EXP j) +\n               nsum {i | k <= i /\\ i IN s} (\\j. 2 EXP j)) DIV (2 EXP k)")),3,44;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC EQ_TRANS),3,45;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let BITSET_BINARYSUM = Miz3_inline.prove
 (`!s. FINITE s ==> bitset (binarysum s) = s`,
  ("@binding:Library/binary.ml:140:4:BITSET_BINARYSUM:0", {miz|!(s:num->bool).
    (FINITE:(num->bool)->bool) (s:num->bool)
    ==> (bitset:num->num->bool)
        ((binarysum:(num->bool)->num) (s:num->bool)) =
        (s:num->bool) [1]
proof
  let s be num->bool;
  (FINITE:(num->bool)->bool) (s:num->bool)
  ==> (bitset:num->num->bool)
      ((binarysum:(num->bool)->num) (s:num->bool)) =
      (s:num->bool) [2]
  proof
    assume (FINITE:(num->bool)->bool) (s:num->bool) [3];
    !(i:num).
        (ODD:num->bool)
        ((nsum:(num->bool)->(num->num)->num) (s:num->bool)
         (\(i':num). 2 EXP (i':num)) DIV
         2 EXP (i:num)) =
        ((i:num) IN (s:num->bool)) [4]
    proof
      let i be num;
      (i:num) IN (s:num->bool)
      ==> (ODD:num->bool)
          ((nsum:(num->bool)->(num->num)->num) (s:num->bool)
          (\(i':num).
               if (i':num) < (i:num)
               then 0
               else 2 EXP ((i':num) - (i:num)))) =
          ((i:num) IN (s:num->bool)) [5]
      proof
        assume (i:num) IN (s:num->bool) [6];
        !(i':num).
            ~((i':num) = (i:num))
            ==> (i':num) IN (s:num->bool)
            ==> (if (i':num) < (i:num)
                 then (T:bool)
                 else ~((i':num) <= (i:num))) [7]
        proof
          let i' be num;
          assume ~((i':num) = (i:num)) [8];
          assume (i':num) IN (s:num->bool) [9];
          ~((i':num) < (i:num)) ==> ~((i':num) <= (i:num)) [10]
          proof
            assume ~((i':num) < (i:num)) [11];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [LE_LT]),3,6,9,8,11;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (COND_CASES_TAC),3,6,9,8,10;
        !(i':num).
            (i':num) IN (s:num->bool) /\ ~((i':num) = (i:num))
            ==> (if (i':num) < (i:num)
                 then (T:bool)
                 else ~((i':num) <= (i:num))) [12]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT STRIP_TAC),3,6,7;
        !(i':num).
            (i':num) IN (s:num->bool) /\ ~((i':num) = (i:num))
            ==> (if (i':num) < (i:num)
                 then (EVEN:num->bool) 0
                 else (EVEN:num->bool) (2 EXP ((i':num) - (i:num)))) [13]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [ARITH; EVEN_EXP; SUB_EQ_0]),3,6,12;
        !(i':num).
            (i':num) IN (s:num->bool) /\ ~((i':num) = (i:num))
            ==> (EVEN:num->bool)
                (if (i':num) < (i:num)
                 then 0
                 else 2 EXP ((i':num) - (i:num))) [14]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [COND_RAND]),3,6,13;
        (FINITE:(num->bool)->bool) ((s:num->bool) DELETE (i:num)) /\
        (!(i':num).
             (i':num) IN (s:num->bool) DELETE (i:num)
             ==> (EVEN:num->bool)
                 ((\(i'':num).
                       if (i'':num) < (i:num)
                       then 0
                       else 2 EXP ((i'':num) - (i:num)))
                 (i':num))) [15]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [FINITE_DELETE; IN_DELETE]),3,6,14;
        (EVEN:num->bool)
        ((nsum:(num->bool)->(num->num)->num)
         ((s:num->bool) DELETE (i:num))
        (\(i':num).
             if (i':num) < (i:num)
             then 0
             else 2 EXP ((i':num) - (i:num)))) [16]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC EVEN_NSUM),3,6,15;
        ~(ODD:num->bool)
         ((nsum:(num->bool)->(num->num)->num)
          ((s:num->bool) DELETE (i:num))
         (\(i':num).
              if (i':num) < (i:num)
              then 0
              else 2 EXP ((i':num) - (i:num)))) [17]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NOT_ODD]),3,6,16;
        (ODD:num->bool)
        ((if (i:num) < (i:num) then 0 else 2 EXP ((i:num) - (i:num))) +
         (nsum:(num->bool)->(num->num)->num)
         ((s:num->bool) DELETE (i:num))
         (\(i':num).
              if (i':num) < (i:num)
              then 0
              else 2 EXP ((i':num) - (i:num)))) [18]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LT_REFL; SUB_REFL; ARITH; ODD_ADD]),3,6,17;
        (ODD:num->bool)
        ((nsum:(num->bool)->(num->num)->num)
         ((i:num) INSERT ((s:num->bool) DELETE (i:num)))
        (\(i':num).
             if (i':num) < (i:num)
             then 0
             else 2 EXP ((i':num) - (i:num)))) [19]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [NSUM_CLAUSES; FINITE_DELETE; IN_DELETE]),3,6,18;
        (ODD:num->bool)
        ((nsum:(num->bool)->(num->num)->num) (s:num->bool)
        (\(i':num).
             if (i':num) < (i:num)
             then 0
             else 2 EXP ((i':num) - (i:num)))) [20]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM
  ((o) SUBST1_TAC
     (MATCH_MP (SET_RULE (parse_term "i IN s ==> s = i INSERT (s DELETE i)"))))),3,6,19;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,6,20;
      ~((i:num) IN (s:num->bool))
      ==> (ODD:num->bool)
          ((nsum:(num->bool)->(num->num)->num) (s:num->bool)
          (\(i':num).
               if (i':num) < (i:num)
               then 0
               else 2 EXP ((i':num) - (i:num)))) =
          ((i:num) IN (s:num->bool)) [21]
      proof
        assume ~((i:num) IN (s:num->bool)) [22];
        !(i':num).
            (i':num) IN (s:num->bool)
            ==> (if (i':num) < (i:num)
                 then (T:bool)
                 else ~((i':num) <= (i:num))) [23]
        proof
          let i' be num;
          assume (i':num) IN (s:num->bool) [24];
          ~((i':num) < (i:num)) ==> ~((i':num) <= (i:num)) [25]
          proof
            assume ~((i':num) < (i:num)) [26];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LE_LT]),3,22,24,26;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (COND_CASES_TAC),3,22,24,25;
        !(i':num).
            (i':num) IN (s:num->bool)
            ==> (if (i':num) < (i:num)
                 then (EVEN:num->bool) 0
                 else (EVEN:num->bool) (2 EXP ((i':num) - (i:num)))) [27]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [ARITH; EVEN_EXP; SUB_EQ_0]),3,22,23;
        !(i':num).
            (i':num) IN (s:num->bool)
            ==> (EVEN:num->bool)
                (if (i':num) < (i:num)
                 then 0
                 else 2 EXP ((i':num) - (i:num))) [28]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [COND_RAND]),3,22,27;
        (FINITE:(num->bool)->bool) (s:num->bool) /\
        (!(i':num).
             (i':num) IN (s:num->bool)
             ==> (EVEN:num->bool)
                 ((\(i'':num).
                       if (i'':num) < (i:num)
                       then 0
                       else 2 EXP ((i'':num) - (i:num)))
                 (i':num))) [29]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [FINITE_DELETE; IN_DELETE]),3,22,28;
        (EVEN:num->bool)
        ((nsum:(num->bool)->(num->num)->num) (s:num->bool)
        (\(i':num).
             if (i':num) < (i:num)
             then 0
             else 2 EXP ((i':num) - (i:num)))) [30]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC EVEN_NSUM),3,22,29;
        ~(ODD:num->bool)
         ((nsum:(num->bool)->(num->num)->num) (s:num->bool)
         (\(i':num).
              if (i':num) < (i:num)
              then 0
              else 2 EXP ((i':num) - (i:num)))) [31]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NOT_ODD]),3,22,30;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,22,31;
      (ODD:num->bool)
      ((nsum:(num->bool)->(num->num)->num) (s:num->bool)
      (\(i':num).
           if (i':num) < (i:num) then 0 else 2 EXP ((i':num) - (i:num)))) =
      ((i:num) IN (s:num->bool)) [32]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "(i:num) IN s")),3,5,21;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [BINARYSUM_DIV]),3,32;
    !(x:num).
        (ODD:num->bool)
        ((nsum:(num->bool)->(num->num)->num) (s:num->bool)
         (\(i:num). 2 EXP (i:num)) DIV
         2 EXP (x:num)) =
        ((x:num) IN (s:num->bool)) [33]
      by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "i:num")),3,4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [bitset; binarysum; EXTENSION; IN_ELIM_THM]),3,33;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Also, bijections between restricted segments.                             *)
(* ------------------------------------------------------------------------- *)

let BINARYSUM_BOUND = Miz3_inline.prove
 (`!k s. (!i. i IN s ==> i < k) ==> binarysum s < 2 EXP k`,
  ("@binding:Library/binary.ml:160:4:BINARYSUM_BOUND:0", {miz|!(k:num) (s:num->bool).
    (!(i:num). (i:num) IN (s:num->bool) ==> (i:num) < (k:num))
    ==> (binarysum:(num->bool)->num) (s:num->bool) < 2 EXP (k:num) [1] by REWRITE_TAC [BINARYSUM_BOUND_LEMMA; binarysum];
|miz}));;

let BITSET_BOUND = Miz3_inline.prove
 (`!n i k. n < 2 EXP k /\ i IN bitset n ==> i < k`,
  ("@binding:Library/binary.ml:164:4:BITSET_BOUND:0", {miz|!(n:num) (i:num) (k:num).
    (n:num) < 2 EXP (k:num) /\
    (i:num) IN (bitset:num->num->bool) (n:num)
    ==> (i:num) < (k:num) [1]
proof
  !(n:num) (i:num) (k:num).
      (i:num) IN (bitset:num->num->bool) (n:num)
      ==> (n:num) < 2 EXP (k:num)
      ==> (i:num) < (k:num) [2]
  proof
    let n i k be num;
    assume (i:num) IN (bitset:num->num->bool) (n:num) [3];
    assume (n:num) < 2 EXP (k:num) [4];
    2 EXP (i:num) < 2 EXP (k:num) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [BITSET_BOUND_LEMMA; LET_TRANS]),4,3;
    2 EXP (i:num) < 2 EXP (k:num) ==> (i:num) < (k:num) [6]
      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [LT_EXP; ARITH]),4,3;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "2 EXP i < 2 EXP k") MP_TAC),4,3,5,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let BITSET_BOUND_EQ = Miz3_inline.prove
 (`!n k. n < 2 EXP k <=> (!i. i IN bitset n ==> i < k)`,
  ("@binding:Library/binary.ml:170:4:BITSET_BOUND_EQ:0", {miz|!(n:num) (k:num).
    ((n:num) < 2 EXP (k:num)) =
    (!(i:num).
         (i:num) IN (bitset:num->num->bool) (n:num)
         ==> (i:num) < (k:num)) [1] by MESON_TAC [BINARYSUM_BOUND; BITSET_BOUND; BINARYSUM_BITSET];
|miz}));;

let BINARYSUM_BOUND_EQ = Miz3_inline.prove
 (`!s k. FINITE s ==> (binarysum s < 2 EXP k <=> (!i. i IN s ==> i < k))`,
  ("@binding:Library/binary.ml:174:4:BINARYSUM_BOUND_EQ:0", {miz|!(s:num->bool) (k:num).
    (FINITE:(num->bool)->bool) (s:num->bool)
    ==> ((binarysum:(num->bool)->num) (s:num->bool) < 2 EXP (k:num)) =
        (!(i:num). (i:num) IN (s:num->bool) ==> (i:num) < (k:num)) [1] by MESON_TAC [BINARYSUM_BOUND; BITSET_BOUND; BITSET_BINARYSUM];
|miz}));;

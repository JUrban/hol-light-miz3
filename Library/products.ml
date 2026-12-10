(* ========================================================================= *)
(* Products of natural numbers and real numbers.                             *)
(* ========================================================================= *)

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Products over natural numbers.                                            *)
(* ------------------------------------------------------------------------- *)

let NPRODUCT_SUPPORT = Miz3_inline.prove
 (`!f s. nproduct (support ( * ) f s) f = nproduct s f`,
  ("@binding:Library/products.ml:11:4:NPRODUCT_SUPPORT:0", {miz|!(f:?202670->num) (s:?202670->bool). (nproduct (support (*) f s) f = nproduct s f) by REWRITE_TAC [nproduct; ITERATE_SUPPORT];
|miz}));;

let NPRODUCT_UNION = Miz3_inline.prove
 (`!f s t. FINITE s /\ FINITE t /\ DISJOINT s t
           ==> (nproduct (s UNION t) f = nproduct s f * nproduct t f)`,
  ("@binding:Library/products.ml:15:4:NPRODUCT_UNION:0", {miz|!(f:?202697->num) (s:?202697->bool) (t:?202697->bool). (FINITE s /\ FINITE t /\ DISJOINT s t
==> nproduct (s UNION t) f = nproduct s f * nproduct t f) by SIMP_TAC [nproduct; ITERATE_UNION; MONOIDAL_MUL];
|miz}));;

let NPRODUCT_IMAGE = Miz3_inline.prove
 (`!f g s. (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
           ==> (nproduct (IMAGE f s) g = nproduct s (g o f))`,
  ("@binding:Library/products.ml:20:4:NPRODUCT_IMAGE:0", {miz|!(f:?202778->?202754) (g:?202754->num) (s:?202778->bool).
    (!(x:?202778) (y:?202778).
         (x:?202778) IN (s:?202778->bool) /\
         (y:?202778) IN (s:?202778->bool) /\
         (f:?202778->?202754) (x:?202778) =
         (f:?202778->?202754) (y:?202778)
         ==> (x:?202778) = (y:?202778))
    ==> (nproduct:(?202754->bool)->(?202754->num)->num)
        ((IMAGE:(?202778->?202754)->(?202778->bool)->?202754->bool)
         (f:?202778->?202754)
        (s:?202778->bool))
        (g:?202754->num) =
        (nproduct:(?202778->bool)->(?202778->num)->num)
        (s:?202778->bool)
        ((g:?202754->num) o (f:?202778->?202754)) [1]
proof
  (monoidal:(num->num->num)->bool) ((*):num->num->num) [2]
    by REWRITE_TAC [MONOIDAL_MUL];
  !(f:?202778->?202754) (g:?202754->num) (s:?202778->bool).
      (!(x:?202778) (y:?202778).
           (x:?202778) IN (s:?202778->bool) /\
           (y:?202778) IN (s:?202778->bool) /\
           (f:?202778->?202754) (x:?202778) =
           (f:?202778->?202754) (y:?202778)
           ==> (x:?202778) = (y:?202778))
      ==> (iterate:(num->num->num)->(?202754->bool)->(?202754->num)->num)
          ((*):num->num->num)
          ((IMAGE:(?202778->?202754)->(?202778->bool)->?202754->bool)
           (f:?202778->?202754)
          (s:?202778->bool))
          (g:?202754->num) =
          (iterate:(num->num->num)->(?202778->bool)->(?202778->num)->num)
          ((*):num->num->num)
          (s:?202778->bool)
          ((g:?202754->num) o (f:?202778->?202754)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC ITERATE_IMAGE),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [nproduct; GSYM NEUTRAL_MUL]),3;
|miz}));;

let NPRODUCT_INJECTION = Miz3_inline.prove
 (`!f p s. FINITE s /\
           (!x. x IN s ==> p x IN s) /\
           (!x y. x IN s /\ y IN s /\ p x = p y ==> x = y)
           ==> nproduct s (f o p) = nproduct s f`,
  ("@binding:Library/products.ml:26:4:NPRODUCT_INJECTION:0", {miz|!(f:?202851->num) (p:?202851->?202851) (s:?202851->bool).
    (FINITE:(?202851->bool)->bool) (s:?202851->bool) /\
    (!(x:?202851).
         (x:?202851) IN (s:?202851->bool)
         ==> (p:?202851->?202851) (x:?202851) IN (s:?202851->bool)) /\
    (!(x:?202851) (y:?202851).
         (x:?202851) IN (s:?202851->bool) /\
         (y:?202851) IN (s:?202851->bool) /\
         (p:?202851->?202851) (x:?202851) =
         (p:?202851->?202851) (y:?202851)
         ==> (x:?202851) = (y:?202851))
    ==> (nproduct:(?202851->bool)->(?202851->num)->num)
        (s:?202851->bool)
        ((f:?202851->num) o (p:?202851->?202851)) =
        (nproduct:(?202851->bool)->(?202851->num)->num)
        (s:?202851->bool)
        (f:?202851->num) [1]
proof
  (monoidal:(num->num->num)->bool) ((*):num->num->num) [2]
    by REWRITE_TAC [MONOIDAL_MUL];
  !(f:?202851->num) (p:?202851->?202851) (s:?202851->bool).
      (FINITE:(?202851->bool)->bool) (s:?202851->bool) /\
      (!(x:?202851).
           (x:?202851) IN (s:?202851->bool)
           ==> (p:?202851->?202851) (x:?202851) IN (s:?202851->bool)) /\
      (!(x:?202851) (y:?202851).
           (x:?202851) IN (s:?202851->bool) /\
           (y:?202851) IN (s:?202851->bool) /\
           (p:?202851->?202851) (x:?202851) =
           (p:?202851->?202851) (y:?202851)
           ==> (x:?202851) = (y:?202851))
      ==> (iterate:(num->num->num)->(?202851->bool)->(?202851->num)->num)
          ((*):num->num->num)
          (s:?202851->bool)
          ((f:?202851->num) o (p:?202851->?202851)) =
          (iterate:(num->num->num)->(?202851->bool)->(?202851->num)->num)
          ((*):num->num->num)
          (s:?202851->bool)
          (f:?202851->num) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC ITERATE_INJECTION),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [nproduct]),3;
|miz}));;

let NPRODUCT_ADD_SPLIT = Miz3_inline.prove
 (`!f m n p.
        m <= n + 1
        ==> (nproduct (m..(n+p)) f = nproduct(m..n) f * nproduct(n+1..n+p) f)`,
  ("@binding:Library/products.ml:34:4:NPRODUCT_ADD_SPLIT:0", {miz|!(f:num->num) (m:num) (n:num) (p:num).
    (m:num) <= (n:num) + 1
    ==> (nproduct:(num->bool)->(num->num)->num)
        ((m:num)..(n:num) + (p:num))
        (f:num->num) =
        (nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
        (f:num->num) *
        (nproduct:(num->bool)->(num->num)->num)
        ((n:num) + 1..(n:num) + (p:num))
        (f:num->num) [1] by SIMP_TAC
  [NUMSEG_ADD_SPLIT;
  NPRODUCT_UNION;
  DISJOINT_NUMSEG;
  FINITE_NUMSEG;
  ARITH_RULE (parse_term "x < x + 1")];
|miz}));;

let NPRODUCT_POS_LT = Miz3_inline.prove
 (`!f s. FINITE s /\ (!x. x IN s ==> 0 < f x) ==> 0 < nproduct s f`,
  ("@binding:Library/products.ml:41:4:NPRODUCT_POS_LT:0", {miz|!(f:?202945->num) (s:?202945->bool). (FINITE s /\ (forall x. x IN s ==> 0 < f x) ==> 0 < nproduct s f)
proof
  let f be ?202945->num;
  forall s.
      FINITE s ==> (forall x. x IN s ==> 0 < f x) ==> 0 < nproduct s f [sufficient]
  proof
    ((forall x. x IN {} ==> 0 < f x) ==> 0 < nproduct {} f) /\
    (forall x s.
         ((forall x. x IN s ==> 0 < f x) ==> 0 < nproduct s f) /\
         ~(x IN s) /\
         FINITE s
         ==> (forall x'. x' IN x INSERT s ==> 0 < f x')
         ==> 0 < nproduct (x INSERT s) f) [sufficient2] by SIMP_TAC [NPRODUCT_CLAUSES; ARITH; IN_INSERT; LT_MULT];
  qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let NPRODUCT_POS_LT_NUMSEG = Miz3_inline.prove
 (`!f m n. (!x. m <= x /\ x <= n ==> 0 < f x) ==> 0 < nproduct(m..n) f`,
  ("@binding:Library/products.ml:47:4:NPRODUCT_POS_LT_NUMSEG:0", {miz|!(f:num->num) (m:num) (n:num).
    (!(x:num).
         (m:num) <= (x:num) /\ (x:num) <= (n:num)
         ==> 0 < (f:num->num) (x:num))
    ==> 0 <
        (nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
        (f:num->num) [1] by SIMP_TAC [NPRODUCT_POS_LT; FINITE_NUMSEG; IN_NUMSEG];
|miz}));;

let NPRODUCT_OFFSET = Miz3_inline.prove
 (`!f m p. nproduct(m+p..n+p) f = nproduct(m..n) (\i. f(i + p))`,
  ("@binding:Library/products.ml:51:4:NPRODUCT_OFFSET:0", {miz|parameter n be num;
!(f:num->num) (m:num) (p:num).
    (nproduct:(num->bool)->(num->num)->num)
    ((m:num) + (p:num)..(n:num) + (p:num))
    (f:num->num) =
    (nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
    (\(i:num). (f:num->num) ((i:num) + (p:num))) [1]
proof
  !(f:num->num) (m:num) (p:num).
      (nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
      ((f:num->num) o (\(i:num). (i:num) + (p:num))) =
      (nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
      (\(i:num). (f:num->num) ((i:num) + (p:num))) [2]
    by REWRITE_TAC [o_DEF];
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [NUMSEG_OFFSET_IMAGE; NPRODUCT_IMAGE; EQ_ADD_RCANCEL; FINITE_NUMSEG]),2;
|miz}));;

let NPRODUCT_SING = Miz3_inline.prove
 (`!f x. nproduct {x} f = f(x)`,
  ("@binding:Library/products.ml:57:4:NPRODUCT_SING:0", {miz|!(f:?203050->num) (x:?203050). (nproduct {x} f = f x) by SIMP_TAC [NPRODUCT_CLAUSES; FINITE_RULES; NOT_IN_EMPTY; MULT_CLAUSES];
|miz}));;

let NPRODUCT_SING_NUMSEG = Miz3_inline.prove
 (`!f n. nproduct(n..n) f = f(n)`,
  ("@binding:Library/products.ml:61:4:NPRODUCT_SING_NUMSEG:0", {miz|!(f:num->num) (n:num).
    (nproduct:(num->bool)->(num->num)->num) ((n:num)..(n:num))
    (f:num->num) =
    (f:num->num) (n:num) [1] by REWRITE_TAC [NUMSEG_SING; NPRODUCT_SING];
|miz}));;

let NPRODUCT_CLAUSES_NUMSEG = Miz3_inline.prove
 (`(!m. nproduct(m..0) f = if m = 0 then f(0) else 1) /\
   (!m n. nproduct(m..SUC n) f = if m <= SUC n then nproduct(m..n) f * f(SUC n)
                                else nproduct(m..n) f)`,
  ("@binding:Library/products.ml:65:4:NPRODUCT_CLAUSES_NUMSEG:0", {miz|parameter f be num->num;
(!(m:num).
     (nproduct:(num->bool)->(num->num)->num) ((m:num)..0) (f:num->num) =
     (if (m:num) = 0 then (f:num->num) 0 else 1)) /\
(!(m:num) (n:num).
     (nproduct:(num->bool)->(num->num)->num)
     ((m:num)..(SUC:num->num) (n:num))
     (f:num->num) =
     (if (m:num) <= (SUC:num->num) (n:num)
      then (nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
           (f:num->num) *
           (f:num->num) ((SUC:num->num) (n:num))
      else (nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
           (f:num->num))) [1]
proof
  !(m:num).
      (nproduct:(num->bool)->(num->num)->num)
      (if (m:num) = 0 then {0} else {})
      (f:num->num) =
      (if (m:num) = 0 then (f:num->num) 0 else 1) [2]
  proof
    let m be num;
    (m:num) = 0
    ==> (nproduct:(num->bool)->(num->num)->num) {0} (f:num->num) =
        (if (T:bool) then (f:num->num) 0 else 1) [3]
    proof
      assume (m:num) = 0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [NPRODUCT_SING; NPRODUCT_CLAUSES; FINITE_NUMSEG; IN_NUMSEG]),4;
    ~((m:num) = 0)
    ==> (nproduct:(num->bool)->(num->num)->num) {} (f:num->num) =
        (if (F:bool) then (f:num->num) 0 else 1) [5]
    proof
      assume ~((m:num) = 0) [6];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [NPRODUCT_SING; NPRODUCT_CLAUSES; FINITE_NUMSEG; IN_NUMSEG]),6;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,5;
  !(m:num) (n:num).
      (nproduct:(num->bool)->(num->num)->num)
      (if (m:num) <= (SUC:num->num) (n:num)
       then (SUC:num->num) (n:num) INSERT ((m:num)..(n:num))
       else (m:num)..(n:num))
      (f:num->num) =
      (if (m:num) <= (SUC:num->num) (n:num)
       then (nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
            (f:num->num) *
            (f:num->num) ((SUC:num->num) (n:num))
       else (nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
            (f:num->num)) [7]
  proof
    let m n be num;
    (m:num) <= (SUC:num->num) (n:num)
    ==> (nproduct:(num->bool)->(num->num)->num)
        ((SUC:num->num) (n:num) INSERT ((m:num)..(n:num)))
        (f:num->num) =
        (if (T:bool)
         then (nproduct:(num->bool)->(num->num)->num)
              ((m:num)..(n:num))
              (f:num->num) *
              (f:num->num) ((SUC:num->num) (n:num))
         else (nproduct:(num->bool)->(num->num)->num)
              ((m:num)..(n:num))
              (f:num->num)) [8]
    proof
      assume (m:num) <= (SUC:num->num) (n:num) [9];
      (if (SUC:num->num) (n:num) <= (n:num)
       then (nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
            (f:num->num)
       else (f:num->num) ((SUC:num->num) (n:num)) *
            (nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
            (f:num->num)) =
      (nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
      (f:num->num) *
      (f:num->num) ((SUC:num->num) (n:num)) [10]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [ARITH_RULE (parse_term "~(SUC n <= n)"); MULT_AC]),9;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [NPRODUCT_SING; NPRODUCT_CLAUSES; FINITE_NUMSEG; IN_NUMSEG]),9,10;
    ~((m:num) <= (SUC:num->num) (n:num))
    ==> (nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
        (f:num->num) =
        (if (F:bool)
         then (nproduct:(num->bool)->(num->num)->num)
              ((m:num)..(n:num))
              (f:num->num) *
              (f:num->num) ((SUC:num->num) (n:num))
         else (nproduct:(num->bool)->(num->num)->num)
              ((m:num)..(n:num))
              (f:num->num)) [11]
    proof
      assume ~((m:num) <= (SUC:num->num) (n:num)) [12];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [NPRODUCT_SING; NPRODUCT_CLAUSES; FINITE_NUMSEG; IN_NUMSEG]),12;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),8,11;
  (!(m:num).
       (nproduct:(num->bool)->(num->num)->num)
       (if (m:num) = 0 then {0} else {})
       (f:num->num) =
       (if (m:num) = 0 then (f:num->num) 0 else 1)) /\
  (!(m:num) (n:num).
       (nproduct:(num->bool)->(num->num)->num)
       (if (m:num) <= (SUC:num->num) (n:num)
        then (SUC:num->num) (n:num) INSERT ((m:num)..(n:num))
        else (m:num)..(n:num))
       (f:num->num) =
       (if (m:num) <= (SUC:num->num) (n:num)
        then (nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
             (f:num->num) *
             (f:num->num) ((SUC:num->num) (n:num))
        else (nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
             (f:num->num))) [13]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NUMSEG_CLAUSES]),13;
|miz}));;

let NPRODUCT_EQ = Miz3_inline.prove
 (`!f g s. (!x. x IN s ==> (f x = g x)) ==> nproduct s f = nproduct s g`,
  ("@binding:Library/products.ml:74:4:NPRODUCT_EQ:0", {miz|!(f:?203166->num) (g:?203166->num) (s:?203166->bool).
    (!(x:?203166).
         (x:?203166) IN (s:?203166->bool)
         ==> (f:?203166->num) (x:?203166) =
             (g:?203166->num) (x:?203166))
    ==> (nproduct:(?203166->bool)->(?203166->num)->num)
        (s:?203166->bool)
        (f:?203166->num) =
        (nproduct:(?203166->bool)->(?203166->num)->num)
        (s:?203166->bool)
        (g:?203166->num) [1]
proof
  (monoidal:(num->num->num)->bool) ((*):num->num->num) [2]
    by REWRITE_TAC [MONOIDAL_MUL];
  !(f:?203166->num) (g:?203166->num) (s:?203166->bool).
      (!(x:?203166).
           (x:?203166) IN (s:?203166->bool)
           ==> (f:?203166->num) (x:?203166) =
               (g:?203166->num) (x:?203166))
      ==> (iterate:(num->num->num)->(?203166->bool)->(?203166->num)->num)
          ((*):num->num->num)
          (s:?203166->bool)
          (f:?203166->num) =
          (iterate:(num->num->num)->(?203166->bool)->(?203166->num)->num)
          ((*):num->num->num)
          (s:?203166->bool)
          (g:?203166->num) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC ITERATE_EQ),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [nproduct]),3;
|miz}));;

let NPRODUCT_EQ_NUMSEG = Miz3_inline.prove
 (`!f g m n. (!i. m <= i /\ i <= n ==> (f(i) = g(i)))
             ==> (nproduct(m..n) f = nproduct(m..n) g)`,
  ("@binding:Library/products.ml:79:4:NPRODUCT_EQ_NUMSEG:0", {miz|!(f:num->num) (g:num->num) (m:num) (n:num).
    (!(i:num).
         (m:num) <= (i:num) /\ (i:num) <= (n:num)
         ==> (f:num->num) (i:num) = (g:num->num) (i:num))
    ==> (nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
        (f:num->num) =
        (nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
        (g:num->num) [1] by MESON_TAC [NPRODUCT_EQ; FINITE_NUMSEG; IN_NUMSEG];
|miz}));;

let NPRODUCT_EQ_0 = Miz3_inline.prove
 (`!f s. FINITE s ==> (nproduct s f = 0 <=> ?x. x IN s /\ f(x) = 0)`,
  ("@binding:Library/products.ml:84:4:NPRODUCT_EQ_0:0", {miz|!(f:?203260->num) (s:?203260->bool). (FINITE s ==> (nproduct s f = 0 <=> (exists x. x IN s /\ f x = 0)))
proof
  let f be ?203260->num;
  (nproduct {} f = 0 <=> (exists x. x IN {} /\ f x = 0)) /\
  (forall x s.
       (nproduct s f = 0 <=> (exists x. x IN s /\ f x = 0)) /\
       ~(x IN s) /\
       FINITE s
       ==> (nproduct (x INSERT s) f = 0 <=>
            (exists x'. x' IN x INSERT s /\ f x' = 0))) [sufficient] by (SIMP_TAC [NPRODUCT_CLAUSES; MULT_EQ_0; IN_INSERT; ARITH; NOT_IN_EMPTY] THEN MESON_TAC []);
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let NPRODUCT_EQ_0_NUMSEG = Miz3_inline.prove
 (`!f m n. nproduct(m..n) f = 0 <=> ?x. m <= x /\ x <= n /\ f(x) = 0`,
  ("@binding:Library/products.ml:90:4:NPRODUCT_EQ_0_NUMSEG:0", {miz|!(f:num->num) (m:num) (n:num).
    ((nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
     (f:num->num) =
     0) =
    (?(x:num).
         (m:num) <= (x:num) /\
         (x:num) <= (n:num) /\
         (f:num->num) (x:num) = 0) [1] by SIMP_TAC [NPRODUCT_EQ_0; FINITE_NUMSEG; IN_NUMSEG; GSYM CONJ_ASSOC];
|miz}));;

let NPRODUCT_RESTRICT = Miz3_inline.prove
 (`!f s. FINITE s
         ==> nproduct s (\i. if i IN s then f i else 1) = nproduct s f`,
  ("@binding:Library/products.ml:94:4:NPRODUCT_RESTRICT:0", {miz|!(f:?203330->num) (s:?203330->bool). (FINITE s ==> nproduct s (\i. if i IN s then f i else 1) = nproduct s f)
proof
  let f be ?203330->num;
  let s be ?203330->bool;
  assume FINITE s [hyp];
  forall x. x IN s ==> (\i. if i IN s then f i else 1) x = f x [sufficient] by ASM_SIMP_TAC [];
qed by MATCH_MP_TAC NPRODUCT_EQ, sufficient;
|miz}));;

let NPRODUCT_RESTRICT_SET = Miz3_inline.prove
 (`!P s f. nproduct {i:A | i IN s /\ P i} f =
           nproduct s (\i. if P i then f i else 1)`,
  ("@binding:Library/products.ml:99:4:NPRODUCT_RESTRICT_SET:0", {miz|!(P:A->bool) (s:A->bool) (f:A->num).
    (nproduct:(A->bool)->(A->num)->num)
    {(i:A) | (i:A) IN (s:A->bool) /\ (P:A->bool) (i:A)}
    (f:A->num) =
    (nproduct:(A->bool)->(A->num)->num) (s:A->bool)
    (\(i:A). if (P:A->bool) (i:A) then (f:A->num) (i:A) else 1) [1]
proof
  (monoidal:(num->num->num)->bool) ((*):num->num->num) [2]
    by REWRITE_TAC [MONOIDAL_MUL];
  !(P:A->bool) (s:A->bool) (f:A->num).
      (iterate:(num->num->num)->(A->bool)->(A->num)->num)
      ((*):num->num->num)
      {(i:A) | (i:A) IN (s:A->bool) /\ (P:A->bool) (i:A)}
      (f:A->num) =
      (iterate:(num->num->num)->(A->bool)->(A->num)->num)
      ((*):num->num->num)
      (s:A->bool)
      (\(i:A).
           if (P:A->bool) (i:A)
           then (f:A->num) (i:A)
           else (neutral:(num->num->num)->num) ((*):num->num->num)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC ITERATE_RESTRICT_SET),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [nproduct; GSYM NEUTRAL_MUL]),3;
|miz}));;

let NPRODUCT_LE = Miz3_inline.prove
 (`!f s. FINITE s /\ (!x. x IN s ==> f(x) <= g(x))
         ==> nproduct s f <= nproduct s g`,
  ("@binding:Library/products.ml:105:4:NPRODUCT_LE:0", {miz|parameter g be ?203410->num;
forall f s.
    FINITE s /\ (forall x. x IN s ==> f x <= g x)
    ==> nproduct s f <= nproduct s g
proof
  let f be ?203410->num;
  forall s.
      FINITE s
      ==> (forall x. x IN s ==> f x <= g x)
      ==> nproduct s f <= nproduct s g [sufficient]
  proof
    ((forall x. x IN {} ==> f x <= g x) ==> nproduct {} f <= nproduct {} g) /\
    (forall x s.
         ((forall x. x IN s ==> f x <= g x)
          ==> nproduct s f <= nproduct s g) /\
         ~(x IN s) /\
         FINITE s
         ==> (forall x'. x' IN x INSERT s ==> f x' <= g x')
         ==> nproduct (x INSERT s) f <= nproduct (x INSERT s) g) [sufficient2] by (SIMP_TAC [IN_INSERT; NPRODUCT_CLAUSES; NOT_IN_EMPTY; LE_REFL] THEN MESON_TAC [LE_MULT2; LE_0]);
  qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let NPRODUCT_LE_NUMSEG = Miz3_inline.prove
 (`!f m n. (!i. m <= i /\ i <= n ==> f(i) <= g(i))
           ==> nproduct(m..n) f <= nproduct(m..n) g`,
  ("@binding:Library/products.ml:113:4:NPRODUCT_LE_NUMSEG:0", {miz|parameter g be num->num;
!(f:num->num) (m:num) (n:num).
    (!(i:num).
         (m:num) <= (i:num) /\ (i:num) <= (n:num)
         ==> (f:num->num) (i:num) <= (g:num->num) (i:num))
    ==> (nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
        (f:num->num) <=
        (nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
        (g:num->num) [1] by SIMP_TAC [NPRODUCT_LE; FINITE_NUMSEG; IN_NUMSEG];
|miz}));;

let NPRODUCT_EQ_1 = Miz3_inline.prove
 (`!f s. (!x:A. x IN s ==> f(x) = 1) ==> nproduct s f = 1`,
  ("@binding:Library/products.ml:118:4:NPRODUCT_EQ_1:0", {miz|!(f:A->num) (s:A->bool).
    (!(x:A). (x:A) IN (s:A->bool) ==> (f:A->num) (x:A) = 1)
    ==> (nproduct:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num) = 1 [1]
proof
  !(f:A->num) (s:A->bool).
      (!(x:A).
           (x:A) IN (s:A->bool)
           ==> (f:A->num) (x:A) =
               (neutral:(num->num->num)->num) ((*):num->num->num))
      ==> (iterate:(num->num->num)->(A->bool)->(A->num)->num)
          ((*):num->num->num)
          (s:A->bool)
          (f:A->num) =
          (neutral:(num->num->num)->num) ((*):num->num->num) [2]
    by SIMP_TAC [ITERATE_EQ_NEUTRAL; MONOIDAL_MUL];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [nproduct; GSYM NEUTRAL_MUL]),2;
|miz}));;

let NPRODUCT_EQ_1_NUMSEG = Miz3_inline.prove
 (`!f m n. (!i. m <= i /\ i <= n ==> f(i) = 1) ==> nproduct(m..n) f = 1`,
  ("@binding:Library/products.ml:123:4:NPRODUCT_EQ_1_NUMSEG:0", {miz|!(f:num->num) (m:num) (n:num).
    (!(i:num).
         (m:num) <= (i:num) /\ (i:num) <= (n:num)
         ==> (f:num->num) (i:num) = 1)
    ==> (nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
        (f:num->num) =
        1 [1] by SIMP_TAC [NPRODUCT_EQ_1; IN_NUMSEG];
|miz}));;

let NPRODUCT_MUL_GEN = Miz3_inline.prove
 (`!f g s.
       FINITE {x | x IN s /\ ~(f x = 1)} /\ FINITE {x | x IN s /\ ~(g x = 1)}
       ==> nproduct s (\x. f x * g x) = nproduct s f * nproduct s g`,
  ("@binding:Library/products.ml:127:4:NPRODUCT_MUL_GEN:0", {miz|!(f:?203615->num) (g:?203615->num) (s:?203615->bool).
    (FINITE:(?203615->bool)->bool)
    {(x:?203615) | (x:?203615) IN (s:?203615->bool) /\
                   ~((f:?203615->num) (x:?203615) = 1)} /\
    (FINITE:(?203615->bool)->bool)
    {(x:?203615) | (x:?203615) IN (s:?203615->bool) /\
                   ~((g:?203615->num) (x:?203615) = 1)}
    ==> (nproduct:(?203615->bool)->(?203615->num)->num)
        (s:?203615->bool)
        (\(x:?203615).
             (f:?203615->num) (x:?203615) *
             (g:?203615->num) (x:?203615)) =
        (nproduct:(?203615->bool)->(?203615->num)->num)
        (s:?203615->bool)
        (f:?203615->num) *
        (nproduct:(?203615->bool)->(?203615->num)->num)
        (s:?203615->bool)
        (g:?203615->num) [1]
proof
  (monoidal:(num->num->num)->bool) ((*):num->num->num) [2]
    by ACCEPT_TAC MONOIDAL_MUL;
  !(f:?203615->num) (g:?203615->num) (s:?203615->bool).
      (FINITE:(?203615->bool)->bool)
      ((support:(num->num->num)->(?203615->num)->(?203615->bool)->?203615->bool)
       ((*):num->num->num)
       (f:?203615->num)
      (s:?203615->bool)) /\
      (FINITE:(?203615->bool)->bool)
      ((support:(num->num->num)->(?203615->num)->(?203615->bool)->?203615->bool)
       ((*):num->num->num)
       (g:?203615->num)
      (s:?203615->bool))
      ==> (iterate:(num->num->num)->(?203615->bool)->(?203615->num)->num)
          ((*):num->num->num)
          (s:?203615->bool)
          (\(x:?203615).
               (f:?203615->num) (x:?203615) *
               (g:?203615->num) (x:?203615)) =
          (iterate:(num->num->num)->(?203615->bool)->(?203615->num)->num)
          ((*):num->num->num)
          (s:?203615->bool)
          (f:?203615->num) *
          (iterate:(num->num->num)->(?203615->bool)->(?203615->num)->num)
          ((*):num->num->num)
          (s:?203615->bool)
          (g:?203615->num) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC ITERATE_OP_GEN),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM NEUTRAL_MUL; GSYM support; nproduct]),3;
|miz}));;

let NPRODUCT_MUL = Miz3_inline.prove
 (`!f g s. FINITE s
           ==> nproduct s (\x. f x * g x) = nproduct s f * nproduct s g`,
  ("@binding:Library/products.ml:134:4:NPRODUCT_MUL:0", {miz|!(f:?203654->num) (g:?203654->num) (s:?203654->bool). (FINITE s ==> nproduct s (\x. f x * g x) = nproduct s f * nproduct s g)
proof
  let f be ?203654->num;
  let g be ?203654->num;
  nproduct {} (\x. f x * g x) = nproduct {} f * nproduct {} g /\
  (forall x s.
       nproduct s (\x. f x * g x) = nproduct s f * nproduct s g /\
       ~(x IN s) /\
       FINITE s
       ==> nproduct (x INSERT s) (\x. f x * g x) =
           nproduct (x INSERT s) f * nproduct (x INSERT s) g) [sufficient] by SIMP_TAC [NPRODUCT_CLAUSES; MULT_AC; MULT_CLAUSES];
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let NPRODUCT_MUL_NUMSEG = Miz3_inline.prove
 (`!f g m n.
     nproduct(m..n) (\x. f x * g x) = nproduct(m..n) f * nproduct(m..n) g`,
  ("@binding:Library/products.ml:140:4:NPRODUCT_MUL_NUMSEG:0", {miz|!(f:num->num) (g:num->num) (m:num) (n:num).
    (nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
    (\(x:num). (f:num->num) (x:num) * (g:num->num) (x:num)) =
    (nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
    (f:num->num) *
    (nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
    (g:num->num) [1] by SIMP_TAC [NPRODUCT_MUL; FINITE_NUMSEG];
|miz}));;

let NPRODUCT_CONST = Miz3_inline.prove
 (`!c s. FINITE s ==> nproduct s (\x. c) = c EXP (CARD s)`,
  ("@binding:Library/products.ml:145:4:NPRODUCT_CONST:0", {miz|!(c:num) (s:?203729->bool). (FINITE s ==> nproduct s (\x. c) = c EXP CARD s)
proof
  let c be num;
  (nproduct :(?203729->bool)->(?203729->num)->num) ({} :?203729->bool)
  (\x. c) =
  c EXP CARD ({} :?203729->bool) /\
  (forall x s.
       (nproduct :(?203729->bool)->(?203729->num)->num) s (\x. c) =
       c EXP CARD s /\
       ~(x IN s) /\
       FINITE s
       ==> (nproduct :(?203729->bool)->(?203729->num)->num) (x INSERT s)
           (\x. c) =
           c EXP CARD (x INSERT s)) [sufficient] by SIMP_TAC [NPRODUCT_CLAUSES; CARD_CLAUSES; EXP];
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let NPRODUCT_CONST_NUMSEG = Miz3_inline.prove
 (`!c m n. nproduct (m..n) (\x. c) = c EXP ((n + 1) - m)`,
  ("@binding:Library/products.ml:150:4:NPRODUCT_CONST_NUMSEG:0", {miz|!(c:num) (m:num) (n:num).
    (nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
    (\(x:num). (c:num)) =
    (c:num) EXP (((n:num) + 1) - (m:num)) [1] by SIMP_TAC [NPRODUCT_CONST; CARD_NUMSEG; FINITE_NUMSEG];
|miz}));;

let NPRODUCT_CONST_NUMSEG_1 = Miz3_inline.prove
 (`!c n. nproduct(1..n) (\x. c) = c EXP n`,
  ("@binding:Library/products.ml:154:4:NPRODUCT_CONST_NUMSEG_1:0", {miz|!(c:num) (n:num).
    (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
    (\(x:num). (c:num)) =
    (c:num) EXP (n:num) [1] by SIMP_TAC [NPRODUCT_CONST; CARD_NUMSEG_1; FINITE_NUMSEG];
|miz}));;

let NPRODUCT_ONE = Miz3_inline.prove
 (`!s. nproduct s (\n. 1) = 1`,
  ("@binding:Library/products.ml:158:4:NPRODUCT_ONE:0", {miz|!(s:?203798->bool). (nproduct s (\n. 1) = 1) by SIMP_TAC [NPRODUCT_EQ_1];
|miz}));;

let NPRODUCT_CLOSED = Miz3_inline.prove
 (`!P f:A->num s.
        P(1) /\ (!x y. P x /\ P y ==> P(x * y)) /\ (!a. a IN s ==> P(f a))
        ==> P(nproduct s f)`,
  ("@binding:Library/products.ml:162:4:NPRODUCT_CLOSED:0", {miz|!(P:num->bool) (f:A->num) (s:A->bool).
    (P:num->bool) 1 /\
    (!(x:num) (y:num).
         (P:num->bool) (x:num) /\ (P:num->bool) (y:num)
         ==> (P:num->bool) ((x:num) * (y:num))) /\
    (!(a:A). (a:A) IN (s:A->bool) ==> (P:num->bool) ((f:A->num) (a:A)))
    ==> (P:num->bool)
        ((nproduct:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num)) [1]
proof
  !(P:num->bool) (s:A->bool) (f:A->num).
      (!(a:A).
           (a:A) IN (s:A->bool) ==> (P:num->bool) ((f:A->num) (a:A)))
      ==> (!(x:num) (y:num).
               (P:num->bool) (x:num) /\ (P:num->bool) (y:num)
               ==> (P:num->bool) ((x:num) * (y:num)))
      ==> (P:num->bool) 1
      ==> (P:num->bool)
          ((nproduct:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num)) [2]
  proof
    let P be num->bool;
    let s be A->bool;
    let f be A->num;
    assume !(a:A).
               (a:A) IN (s:A->bool)
               ==> (P:num->bool) ((f:A->num) (a:A)) [3];
    assume !(x:num) (y:num).
               (P:num->bool) (x:num) /\ (P:num->bool) (y:num)
               ==> (P:num->bool) ((x:num) * (y:num)) [4];
    assume (P:num->bool) 1 [5];
    ((P:num->bool) ((neutral:(num->num->num)->num) ((*):num->num->num)) /\
     (!(x:num) (y:num).
          (P:num->bool) (x:num) /\ (P:num->bool) (y:num)
          ==> (P:num->bool) ((x:num) * (y:num)))
     ==> (!(f:A->num) (s:A->bool).
              (!(x:A).
                   (x:A) IN (s:A->bool) /\
                   ~((f:A->num) (x:A) =
                     (neutral:(num->num->num)->num) ((*):num->num->num))
                   ==> (P:num->bool) ((f:A->num) (x:A)))
              ==> (P:num->bool)
                  ((iterate:(num->num->num)->(A->bool)->(A->num)->num)
                   ((*):num->num->num)
                   (s:A->bool)
                  (f:A->num))))
    ==> (P:num->bool)
        ((nproduct:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num)) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [NEUTRAL_MUL; GSYM nproduct]),5,4,3;
    (!(P:num->bool).
         (P:num->bool)
         ((neutral:(num->num->num)->num) ((*):num->num->num)) /\
         (!(x:num) (y:num).
              (P:num->bool) (x:num) /\ (P:num->bool) (y:num)
              ==> (P:num->bool) ((x:num) * (y:num)))
         ==> (!(f:A->num) (s:A->bool).
                  (!(x:A).
                       (x:A) IN (s:A->bool) /\
                       ~((f:A->num) (x:A) =
                         (neutral:(num->num->num)->num)
                         ((*):num->num->num))
                       ==> (P:num->bool) ((f:A->num) (x:A)))
                  ==> (P:num->bool)
                      ((iterate:(num->num->num)->(A->bool)->(A->num)->num)
                       ((*):num->num->num)
                       (s:A->bool)
                      (f:A->num))))
    ==> (P:num->bool)
        ((nproduct:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num)) [7]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "P:num->bool")))),5,4,3,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (MATCH_MP ITERATE_CLOSED MONOIDAL_MUL)),5,4,3,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let NPRODUCT_RELATED = Miz3_inline.prove
 (`!R (f:A->num) g s.
        R 1 1 /\
        (!m n m' n'. R m n /\ R m' n' ==> R (m * m') (n * n')) /\
        FINITE s /\ (!i. i IN s ==> R (f i) (g i))
        ==> R (nproduct s f) (nproduct s g)`,
  ("@binding:Library/products.ml:170:4:NPRODUCT_RELATED:0", {miz|!(R:num->num->bool) (f:A->num) (g:A->num) (s:A->bool).
    (R:num->num->bool) 1 1 /\
    (!(m:num) (n:num) (m':num) (n':num).
         (R:num->num->bool) (m:num) (n:num) /\
         (R:num->num->bool) (m':num) (n':num)
         ==> (R:num->num->bool) ((m:num) * (m':num))
             ((n:num) * (n':num))) /\
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (!(i:A).
         (i:A) IN (s:A->bool)
         ==> (R:num->num->bool) ((f:A->num) (i:A)) ((g:A->num) (i:A)))
    ==> (R:num->num->bool)
        ((nproduct:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num))
        ((nproduct:(A->bool)->(A->num)->num) (s:A->bool) (g:A->num)) [1]
proof
  !(R:num->num->bool).
      (R:num->num->bool) 1 1
      ==> (!(m:num) (n:num).
               (R:num->num->bool) (m:num) (n:num)
               ==> (!(m':num) (n':num).
                        (R:num->num->bool) (m':num) (n':num)
                        ==> (R:num->num->bool) ((m:num) * (m':num))
                            ((n:num) * (n':num))))
      ==> (!(f:A->num) (g:A->num) (s:A->bool).
               (FINITE:(A->bool)->bool) (s:A->bool)
               ==> (!(i:A).
                        (i:A) IN (s:A->bool)
                        ==> (R:num->num->bool) ((f:A->num) (i:A))
                            ((g:A->num) (i:A)))
               ==> (R:num->num->bool)
                   ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                   (f:A->num))
                   ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                   (g:A->num))) [2]
  proof
    let R be num->num->bool;
    (!(m:num) (n:num).
         (R:num->num->bool) (m:num) (n:num)
         ==> (!(m':num) (n':num).
                  (R:num->num->bool) (m':num) (n':num)
                  ==> (R:num->num->bool) ((m:num) * (m':num))
                      ((n:num) * (n':num))))
    ==> (R:num->num->bool) 1 1
    ==> (!(f:A->num) (g:A->num) (s:A->bool).
             (FINITE:(A->bool)->bool) (s:A->bool)
             ==> (!(i:A).
                      (i:A) IN (s:A->bool)
                      ==> (R:num->num->bool) ((f:A->num) (i:A))
                          ((g:A->num) (i:A)))
             ==> (R:num->num->bool)
                 ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                 (f:A->num))
                 ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                 (g:A->num))) [3]
    proof
      assume !(m:num) (n:num).
                 (R:num->num->bool) (m:num) (n:num)
                 ==> (!(m':num) (n':num).
                          (R:num->num->bool) (m':num) (n':num)
                          ==> (R:num->num->bool) ((m:num) * (m':num))
                              ((n:num) * (n':num))) [4];
      assume (R:num->num->bool) 1 1 [5];
      ((!(x1:num) (y1:num) (x2:num) (y2:num).
            (R:num->num->bool) (x1:num) (x2:num) /\
            (R:num->num->bool) (y1:num) (y2:num)
            ==> (R:num->num->bool) ((x1:num) * (y1:num))
                ((x2:num) * (y2:num)))
       ==> (!(f:A->num) (g:A->num) (s:A->bool).
                (FINITE:(A->bool)->bool) (s:A->bool) /\
                (!(x:A).
                     (x:A) IN (s:A->bool)
                     ==> (R:num->num->bool) ((f:A->num) (x:A))
                         ((g:A->num) (x:A)))
                ==> (R:num->num->bool)
                    ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                    (f:A->num))
                    ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                    (g:A->num))))
      ==> (!(f:A->num) (g:A->num) (s:A->bool).
               (FINITE:(A->bool)->bool) (s:A->bool)
               ==> (!(i:A).
                        (i:A) IN (s:A->bool)
                        ==> (R:num->num->bool) ((f:A->num) (i:A))
                            ((g:A->num) (i:A)))
               ==> (R:num->num->bool)
                   ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                   (f:A->num))
                   ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                   (g:A->num))) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),5,4;
      ((R:num->num->bool)
       ((neutral:(num->num->num)->num) ((*):num->num->num))
       ((neutral:(num->num->num)->num) ((*):num->num->num)) /\
       (!(x1:num) (y1:num) (x2:num) (y2:num).
            (R:num->num->bool) (x1:num) (x2:num) /\
            (R:num->num->bool) (y1:num) (y2:num)
            ==> (R:num->num->bool) ((x1:num) * (y1:num))
                ((x2:num) * (y2:num)))
       ==> (!(f:A->num) (g:A->num) (s:A->bool).
                (FINITE:(A->bool)->bool) (s:A->bool) /\
                (!(x:A).
                     (x:A) IN (s:A->bool)
                     ==> (R:num->num->bool) ((f:A->num) (x:A))
                         ((g:A->num) (x:A)))
                ==> (R:num->num->bool)
                    ((iterate:(num->num->num)->(A->bool)->(A->num)->num)
                     ((*):num->num->num)
                     (s:A->bool)
                    (f:A->num))
                    ((iterate:(num->num->num)->(A->bool)->(A->num)->num)
                     ((*):num->num->num)
                     (s:A->bool)
                    (g:A->num))))
      ==> (!(f:A->num) (g:A->num) (s:A->bool).
               (FINITE:(A->bool)->bool) (s:A->bool)
               ==> (!(i:A).
                        (i:A) IN (s:A->bool)
                        ==> (R:num->num->bool) ((f:A->num) (i:A))
                            ((g:A->num) (i:A)))
               ==> (R:num->num->bool)
                   ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                   (f:A->num))
                   ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                   (g:A->num))) [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [GSYM nproduct; NEUTRAL_MUL]),5,4,6;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPEC (parse_term "R:num->num->bool")
     (MATCH_MP ITERATE_RELATED MONOIDAL_MUL))),5,4,7;
  qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT DISCH_TAC),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),2;
|miz}));;

let NPRODUCT_CLOSED_NONEMPTY = Miz3_inline.prove
 (`!P f:A->num s.
        FINITE s /\ ~(s = {}) /\
        (!x y. P x /\ P y ==> P(x * y)) /\ (!a. a IN s ==> P(f a))
        ==> P(nproduct s f)`,
  ("@binding:Library/products.ml:182:4:NPRODUCT_CLOSED_NONEMPTY:0", {miz|!(P:num->bool) (f:A->num) (s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    ~((s:A->bool) = {}) /\
    (!(x:num) (y:num).
         (P:num->bool) (x:num) /\ (P:num->bool) (y:num)
         ==> (P:num->bool) ((x:num) * (y:num))) /\
    (!(a:A). (a:A) IN (s:A->bool) ==> (P:num->bool) ((f:A->num) (a:A)))
    ==> (P:num->bool)
        ((nproduct:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num)) [1]
proof
  !(P:num->bool) (s:A->bool) (f:A->num).
      (!(a:A).
           (a:A) IN (s:A->bool) ==> (P:num->bool) ((f:A->num) (a:A)))
      ==> (!(x:num) (y:num).
               (P:num->bool) (x:num) /\ (P:num->bool) (y:num)
               ==> (P:num->bool) ((x:num) * (y:num)))
      ==> ~((s:A->bool) = {})
      ==> (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (P:num->bool)
          ((nproduct:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num)) [2]
  proof
    let P be num->bool;
    let s be A->bool;
    let f be A->num;
    assume !(a:A).
               (a:A) IN (s:A->bool)
               ==> (P:num->bool) ((f:A->num) (a:A)) [3];
    assume !(x:num) (y:num).
               (P:num->bool) (x:num) /\ (P:num->bool) (y:num)
               ==> (P:num->bool) ((x:num) * (y:num)) [4];
    assume ~((s:A->bool) = {}) [5];
    assume (FINITE:(A->bool)->bool) (s:A->bool) [6];
    ((!(x:num) (y:num).
          (P:num->bool) (x:num) /\ (P:num->bool) (y:num)
          ==> (P:num->bool) ((x:num) * (y:num)))
     ==> (!(f:A->num) (s:A->bool).
              (FINITE:(A->bool)->bool) (s:A->bool) /\
              ~((s:A->bool) = {}) /\
              (!(x:A).
                   (x:A) IN (s:A->bool)
                   ==> (P:num->bool) ((f:A->num) (x:A)))
              ==> (P:num->bool)
                  ((iterate:(num->num->num)->(A->bool)->(A->num)->num)
                   ((*):num->num->num)
                   (s:A->bool)
                  (f:A->num))))
    ==> (P:num->bool)
        ((nproduct:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num)) [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [NEUTRAL_MUL; GSYM nproduct]),6,5,4,3;
    (!(P:num->bool).
         (!(x:num) (y:num).
              (P:num->bool) (x:num) /\ (P:num->bool) (y:num)
              ==> (P:num->bool) ((x:num) * (y:num)))
         ==> (!(f:A->num) (s:A->bool).
                  (FINITE:(A->bool)->bool) (s:A->bool) /\
                  ~((s:A->bool) = {}) /\
                  (!(x:A).
                       (x:A) IN (s:A->bool)
                       ==> (P:num->bool) ((f:A->num) (x:A)))
                  ==> (P:num->bool)
                      ((iterate:(num->num->num)->(A->bool)->(A->num)->num)
                       ((*):num->num->num)
                       (s:A->bool)
                      (f:A->num))))
    ==> (P:num->bool)
        ((nproduct:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num)) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "P:num->bool")))),6,5,4,3,7;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC (MATCH_MP ITERATE_CLOSED_NONEMPTY MONOIDAL_MUL)),6,5,4,3,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let NPRODUCT_RELATED_NONEMPTY = Miz3_inline.prove
 (`!R (f:A->num) g s.
        (!m n m' n'. R m n /\ R m' n' ==> R (m * m') (n * n')) /\
        FINITE s /\ ~(s = {}) /\ (!i. i IN s ==> R (f i) (g i))
        ==> R (nproduct s f) (nproduct s g)`,
  ("@binding:Library/products.ml:192:4:NPRODUCT_RELATED_NONEMPTY:0", {miz|!(R:num->num->bool) (f:A->num) (g:A->num) (s:A->bool).
    (!(m:num) (n:num) (m':num) (n':num).
         (R:num->num->bool) (m:num) (n:num) /\
         (R:num->num->bool) (m':num) (n':num)
         ==> (R:num->num->bool) ((m:num) * (m':num))
             ((n:num) * (n':num))) /\
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    ~((s:A->bool) = {}) /\
    (!(i:A).
         (i:A) IN (s:A->bool)
         ==> (R:num->num->bool) ((f:A->num) (i:A)) ((g:A->num) (i:A)))
    ==> (R:num->num->bool)
        ((nproduct:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num))
        ((nproduct:(A->bool)->(A->num)->num) (s:A->bool) (g:A->num)) [1]
proof
  !(R:num->num->bool).
      (!(m:num) (n:num).
           (R:num->num->bool) (m:num) (n:num)
           ==> (!(m':num) (n':num).
                    (R:num->num->bool) (m':num) (n':num)
                    ==> (R:num->num->bool) ((m:num) * (m':num))
                        ((n:num) * (n':num))))
      ==> (!(f:A->num) (g:A->num) (s:A->bool).
               (FINITE:(A->bool)->bool) (s:A->bool)
               ==> ~((s:A->bool) = {})
               ==> (!(i:A).
                        (i:A) IN (s:A->bool)
                        ==> (R:num->num->bool) ((f:A->num) (i:A))
                            ((g:A->num) (i:A)))
               ==> (R:num->num->bool)
                   ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                   (f:A->num))
                   ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                   (g:A->num))) [2]
  proof
    let R be num->num->bool;
    (!(m:num) (n:num).
         (R:num->num->bool) (m:num) (n:num)
         ==> (!(m':num) (n':num).
                  (R:num->num->bool) (m':num) (n':num)
                  ==> (R:num->num->bool) ((m:num) * (m':num))
                      ((n:num) * (n':num))))
    ==> (!(f:A->num) (g:A->num) (s:A->bool).
             (FINITE:(A->bool)->bool) (s:A->bool)
             ==> ~((s:A->bool) = {})
             ==> (!(i:A).
                      (i:A) IN (s:A->bool)
                      ==> (R:num->num->bool) ((f:A->num) (i:A))
                          ((g:A->num) (i:A)))
             ==> (R:num->num->bool)
                 ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                 (f:A->num))
                 ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                 (g:A->num))) [3]
    proof
      assume !(m:num) (n:num).
                 (R:num->num->bool) (m:num) (n:num)
                 ==> (!(m':num) (n':num).
                          (R:num->num->bool) (m':num) (n':num)
                          ==> (R:num->num->bool) ((m:num) * (m':num))
                              ((n:num) * (n':num))) [4];
      ((!(x1:num) (y1:num) (x2:num) (y2:num).
            (R:num->num->bool) (x1:num) (x2:num) /\
            (R:num->num->bool) (y1:num) (y2:num)
            ==> (R:num->num->bool) ((x1:num) * (y1:num))
                ((x2:num) * (y2:num)))
       ==> (!(f:A->num) (g:A->num) (s:A->bool).
                (FINITE:(A->bool)->bool) (s:A->bool) /\
                ~((s:A->bool) = {}) /\
                (!(x:A).
                     (x:A) IN (s:A->bool)
                     ==> (R:num->num->bool) ((f:A->num) (x:A))
                         ((g:A->num) (x:A)))
                ==> (R:num->num->bool)
                    ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                    (f:A->num))
                    ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                    (g:A->num))))
      ==> (!(f:A->num) (g:A->num) (s:A->bool).
               (FINITE:(A->bool)->bool) (s:A->bool)
               ==> ~((s:A->bool) = {})
               ==> (!(i:A).
                        (i:A) IN (s:A->bool)
                        ==> (R:num->num->bool) ((f:A->num) (i:A))
                            ((g:A->num) (i:A)))
               ==> (R:num->num->bool)
                   ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                   (f:A->num))
                   ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                   (g:A->num))) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),4;
      ((!(x1:num) (y1:num) (x2:num) (y2:num).
            (R:num->num->bool) (x1:num) (x2:num) /\
            (R:num->num->bool) (y1:num) (y2:num)
            ==> (R:num->num->bool) ((x1:num) * (y1:num))
                ((x2:num) * (y2:num)))
       ==> (!(f:A->num) (g:A->num) (s:A->bool).
                (FINITE:(A->bool)->bool) (s:A->bool) /\
                ~((s:A->bool) = {}) /\
                (!(x:A).
                     (x:A) IN (s:A->bool)
                     ==> (R:num->num->bool) ((f:A->num) (x:A))
                         ((g:A->num) (x:A)))
                ==> (R:num->num->bool)
                    ((iterate:(num->num->num)->(A->bool)->(A->num)->num)
                     ((*):num->num->num)
                     (s:A->bool)
                    (f:A->num))
                    ((iterate:(num->num->num)->(A->bool)->(A->num)->num)
                     ((*):num->num->num)
                     (s:A->bool)
                    (g:A->num))))
      ==> (!(f:A->num) (g:A->num) (s:A->bool).
               (FINITE:(A->bool)->bool) (s:A->bool)
               ==> ~((s:A->bool) = {})
               ==> (!(i:A).
                        (i:A) IN (s:A->bool)
                        ==> (R:num->num->bool) ((f:A->num) (i:A))
                            ((g:A->num) (i:A)))
               ==> (R:num->num->bool)
                   ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                   (f:A->num))
                   ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                   (g:A->num))) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [GSYM nproduct; NEUTRAL_MUL]),4,5;
    qed by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (ISPEC (parse_term "R:num->num->bool")
     (MATCH_MP ITERATE_RELATED_NONEMPTY MONOIDAL_MUL))),4,6;
  qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT DISCH_TAC),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),2;
|miz}));;

let CONG_NPRODUCT = Miz3_inline.prove
 (`!n f g s:A->bool.
         FINITE s /\ (!x. x IN s ==> (f x == g x) (mod n))
         ==> (nproduct s f == nproduct s g) (mod n)`,
  ("@binding:Library/products.ml:203:4:CONG_NPRODUCT:0", {miz|!(n:num) (f:A->num) (g:A->num) (s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (!(x:A).
         (x:A) IN (s:A->bool)
         ==> ((f:A->num) (x:A) == (g:A->num) (x:A))
             ((num_mod:num->num->num->bool) (n:num)))
    ==> ((nproduct:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num) ==
         (nproduct:(A->bool)->(A->num)->num) (s:A->bool) (g:A->num))
        ((num_mod:num->num->num->bool) (n:num)) [1]
proof
  !(f:A->num) (g:A->num) (s:A->bool) (n:num).
      (!(x:A).
           (x:A) IN (s:A->bool)
           ==> ((f:A->num) (x:A) == (g:A->num) (x:A))
               ((num_mod:num->num->num->bool) (n:num)))
      ==> (FINITE:(A->bool)->bool) (s:A->bool)
      ==> ((nproduct:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num) ==
           (nproduct:(A->bool)->(A->num)->num) (s:A->bool) (g:A->num))
          ((num_mod:num->num->num->bool) (n:num)) [2]
  proof
    let f g be A->num;
    let s be A->bool;
    let n be num;
    assume !(x:A).
               (x:A) IN (s:A->bool)
               ==> ((f:A->num) (x:A) == (g:A->num) (x:A))
                   ((num_mod:num->num->num->bool) (n:num)) [3];
    assume (FINITE:(A->bool)->bool) (s:A->bool) [4];
    (1 == 1) ((num_mod:num->num->num->bool) (n:num)) /\
    (!(m:num) (n':num) (m':num) (n'':num).
         ((m:num) == (n':num)) ((num_mod:num->num->num->bool) (n:num)) /\
         ((m':num) == (n'':num))
         ((num_mod:num->num->num->bool) (n:num))
         ==> ((m:num) * (m':num) == (n':num) * (n'':num))
             ((num_mod:num->num->num->bool) (n:num))) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC NUMBER_RULE),4,3;
    ((1 == 1) ((num_mod:num->num->num->bool) (n:num)) /\
     (!(m:num) (n':num) (m':num) (n'':num).
          ((m:num) == (n':num)) ((num_mod:num->num->num->bool) (n:num)) /\
          ((m':num) == (n'':num))
          ((num_mod:num->num->num->bool) (n:num))
          ==> ((m:num) * (m':num) == (n':num) * (n'':num))
              ((num_mod:num->num->num->bool) (n:num)))
     ==> ((nproduct:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num) ==
          (nproduct:(A->bool)->(A->num)->num) (s:A->bool) (g:A->num))
         ((num_mod:num->num->num->bool) (n:num)))
    ==> ((nproduct:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num) ==
         (nproduct:(A->bool)->(A->num)->num) (s:A->bool) (g:A->num))
        ((num_mod:num->num->num->bool) (n:num)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN MATCH_MP_TAC),4,3,5;
    ((\(x:num) (y:num).
          ((x:num) == (y:num)) ((num_mod:num->num->num->bool) (n:num)))
     1
     1 /\
     (!(m:num) (n':num) (m':num) (n'':num).
          (\(x:num) (y:num).
               ((x:num) == (y:num))
               ((num_mod:num->num->num->bool) (n:num)))
          (m:num)
          (n':num) /\
          (\(x:num) (y:num).
               ((x:num) == (y:num))
               ((num_mod:num->num->num->bool) (n:num)))
          (m':num)
          (n'':num)
          ==> (\(x:num) (y:num).
                   ((x:num) == (y:num))
                   ((num_mod:num->num->num->bool) (n:num)))
              ((m:num) * (m':num))
              ((n':num) * (n'':num))) /\
     (FINITE:(A->bool)->bool) (s:A->bool) /\
     (!(i:A).
          (i:A) IN (s:A->bool)
          ==> (\(x:num) (y:num).
                   ((x:num) == (y:num))
                   ((num_mod:num->num->num->bool) (n:num)))
              ((f:A->num) (i:A))
              ((g:A->num) (i:A)))
     ==> (\(x:num) (y:num).
              ((x:num) == (y:num))
              ((num_mod:num->num->num->bool) (n:num)))
         ((nproduct:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num))
         ((nproduct:(A->bool)->(A->num)->num) (s:A->bool) (g:A->num)))
    ==> ((nproduct:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num) ==
         (nproduct:(A->bool)->(A->num)->num) (s:A->bool) (g:A->num))
        ((num_mod:num->num->num->bool) (n:num)) [7]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [])),4,3,6;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "\\x y:num. (x == y) (mod n)";
     parse_term "f:A->num";
     parse_term "g:A->num";
     parse_term "s:A->bool"] NPRODUCT_RELATED)),4,3,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let NPRODUCT_CLAUSES_LEFT = Miz3_inline.prove
 (`!f m n. m <= n ==> nproduct(m..n) f = f(m) * nproduct(m+1..n) f`,
  ("@binding:Library/products.ml:213:4:NPRODUCT_CLAUSES_LEFT:0", {miz|!(f:num->num) (m:num) (n:num).
    (m:num) <= (n:num)
    ==> (nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
        (f:num->num) =
        (f:num->num) (m:num) *
        (nproduct:(num->bool)->(num->num)->num) ((m:num) + 1..(n:num))
        (f:num->num) [1]
proof
  !(f:num->num) (m:num) (n:num).
      (m:num) <= (n:num)
      ==> (if (m:num) + 1 <= (m:num)
           then (nproduct:(num->bool)->(num->num)->num)
                ((m:num) + 1..(n:num))
                (f:num->num)
           else (f:num->num) (m:num) *
                (nproduct:(num->bool)->(num->num)->num)
                ((m:num) + 1..(n:num))
                (f:num->num)) =
          (f:num->num) (m:num) *
          (nproduct:(num->bool)->(num->num)->num)
          ((m:num) + 1..(n:num))
          (f:num->num) [2] by ARITH_TAC;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [GSYM NUMSEG_LREC; NPRODUCT_CLAUSES; FINITE_NUMSEG; IN_NUMSEG]),2;
|miz}));;

let NPRODUCT_CLAUSES_RIGHT = Miz3_inline.prove
 (`!f m n. 0 < n /\ m <= n ==> nproduct(m..n) f = nproduct(m..n-1) f * f(n)`,
  ("@binding:Library/products.ml:218:4:NPRODUCT_CLAUSES_RIGHT:0", {miz|!(f:num->num) (m:num) (n:num).
    0 < (n:num) /\ (m:num) <= (n:num)
    ==> (nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
        (f:num->num) =
        (nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num) - 1)
        (f:num->num) *
        (f:num->num) (n:num) [1]
proof
  let f be num->num;
  !(m:num) (n:num).
      0 < (n:num) /\ (m:num) <= (n:num)
      ==> (nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
          (f:num->num) =
          (nproduct:(num->bool)->(num->num)->num)
          ((m:num)..(n:num) - 1)
          (f:num->num) *
          (f:num->num) (n:num) [2]
  proof
    let m be num;
    0 < 0 /\ (m:num) <= 0
    ==> (nproduct:(num->bool)->(num->num)->num) ((m:num)..0)
        (f:num->num) =
        (nproduct:(num->bool)->(num->num)->num) ((m:num)..0 - 1)
        (f:num->num) *
        (f:num->num) 0 [3]
      by SIMP_TAC [LT_REFL; NPRODUCT_CLAUSES_NUMSEG; SUC_SUB1];
    !(n:num).
        (0 < (n:num) /\ (m:num) <= (n:num)
         ==> (nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
             (f:num->num) =
             (nproduct:(num->bool)->(num->num)->num)
             ((m:num)..(n:num) - 1)
             (f:num->num) *
             (f:num->num) (n:num))
        ==> 0 < (SUC:num->num) (n:num) /\
            (m:num) <= (SUC:num->num) (n:num)
        ==> (nproduct:(num->bool)->(num->num)->num)
            ((m:num)..(SUC:num->num) (n:num))
            (f:num->num) =
            (nproduct:(num->bool)->(num->num)->num)
            ((m:num)..(SUC:num->num) (n:num) - 1)
            (f:num->num) *
            (f:num->num) ((SUC:num->num) (n:num)) [4]
    proof
      let n be num;
      assume 0 < (n:num) /\ (m:num) <= (n:num)
             ==> (nproduct:(num->bool)->(num->num)->num)
                 ((m:num)..(n:num))
                 (f:num->num) =
                 (nproduct:(num->bool)->(num->num)->num)
                 ((m:num)..(n:num) - 1)
                 (f:num->num) *
                 (f:num->num) (n:num) [5];
    qed
      by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [LT_REFL; NPRODUCT_CLAUSES_NUMSEG; SUC_SUB1]),5;
  qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let NPRODUCT_SUPERSET = Miz3_inline.prove
 (`!f:A->num u v.
        u SUBSET v /\ (!x. x IN v /\ ~(x IN u) ==> f(x) = 1)
        ==> nproduct v f = nproduct u f`,
  ("@binding:Library/products.ml:223:4:NPRODUCT_SUPERSET:0", {miz|!(f:A->num) (u:A->bool) (v:A->bool).
    (u:A->bool) SUBSET (v:A->bool) /\
    (!(x:A).
         (x:A) IN (v:A->bool) /\ ~((x:A) IN (u:A->bool))
         ==> (f:A->num) (x:A) = 1)
    ==> (nproduct:(A->bool)->(A->num)->num) (v:A->bool) (f:A->num) =
        (nproduct:(A->bool)->(A->num)->num) (u:A->bool) (f:A->num) [1] by SIMP_TAC [nproduct; GSYM NEUTRAL_MUL; ITERATE_SUPERSET; MONOIDAL_MUL];
|miz}));;

let NPRODUCT_UNIV = Miz3_inline.prove
 (`!f:A->num s.
        support ( * ) f (:A) SUBSET s ==> nproduct s f = nproduct (:A) f`,
  ("@binding:Library/products.ml:229:4:NPRODUCT_UNIV:0", {miz|!(f:A->num) (s:A->bool).
    (support:(num->num->num)->(A->num)->(A->bool)->A->bool)
    ((*):num->num->num)
    (f:A->num)
    (:A) SUBSET
    (s:A->bool)
    ==> (nproduct:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num) =
        (nproduct:(A->bool)->(A->num)->num) (:A) (f:A->num) [1]
proof
  (monoidal:(num->num->num)->bool) ((*):num->num->num) [2]
    by REWRITE_TAC [MONOIDAL_MUL];
  !(f:A->num) (s:A->bool).
      (support:(num->num->num)->(A->num)->(A->bool)->A->bool)
      ((*):num->num->num)
      (f:A->num)
      (:A) SUBSET
      (s:A->bool)
      ==> (iterate:(num->num->num)->(A->bool)->(A->num)->num)
          ((*):num->num->num)
          (s:A->bool)
          (f:A->num) =
          (iterate:(num->num->num)->(A->bool)->(A->num)->num)
          ((*):num->num->num)
          (:A)
          (f:A->num) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC ITERATE_UNIV),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [nproduct]),3;
|miz}));;

let NPRODUCT_PAIR = Miz3_inline.prove
 (`!f m n. nproduct(2*m..2*n+1) f = nproduct(m..n) (\i. f(2*i) * f(2*i+1))`,
  ("@binding:Library/products.ml:235:4:NPRODUCT_PAIR:0", {miz|!(f:num->num) (m:num) (n:num).
    (nproduct:(num->bool)->(num->num)->num)
    (2 * (m:num)..2 * (n:num) + 1)
    (f:num->num) =
    (nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
    (\(i:num).
         (f:num->num) (2 * (i:num)) * (f:num->num) (2 * (i:num) + 1)) [1]
proof
  (!(f:num->num) (m:num) (n:num).
       (iterate:(num->num->num)->(num->bool)->(num->num)->num)
       ((*):num->num->num)
       (2 * (m:num)..2 * (n:num) + 1)
       (f:num->num) =
       (iterate:(num->num->num)->(num->bool)->(num->num)->num)
       ((*):num->num->num)
       ((m:num)..(n:num))
       (\(i:num).
            (f:num->num) (2 * (i:num)) * (f:num->num) (2 * (i:num) + 1)))
  ==> (!(f:num->num) (m:num) (n:num).
           (nproduct:(num->bool)->(num->num)->num)
           (2 * (m:num)..2 * (n:num) + 1)
           (f:num->num) =
           (nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
           (\(i:num).
                (f:num->num) (2 * (i:num)) *
                (f:num->num) (2 * (i:num) + 1))) [2]
    by REWRITE_TAC [nproduct; NEUTRAL_MUL];
qed
  by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (MATCH_MP ITERATE_PAIR MONOIDAL_MUL)),2;
|miz}));;

let NPRODUCT_REFLECT = Miz3_inline.prove
 (`!x m n. nproduct(m..n) x =
           if n < m then 1 else nproduct(0..n-m) (\i. x(n - i))`,
  ("@binding:Library/products.ml:240:4:NPRODUCT_REFLECT:0", {miz|!(x:num->num) (m:num) (n:num).
    (nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
    (x:num->num) =
    (if (n:num) < (m:num)
     then 1
     else (nproduct:(num->bool)->(num->num)->num)
          (0..(n:num) - (m:num))
          (\(i:num). (x:num->num) ((n:num) - (i:num)))) [1]
proof
  !(m:num) (n:num) (x:num->num).
      (nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
      (x:num->num) =
      (if (n:num) < (m:num)
       then 1
       else (nproduct:(num->bool)->(num->num)->num)
            (0..(n:num) - (m:num))
            (\(i:num). (x:num->num) ((n:num) - (i:num)))) [2]
  proof
    let m n be num;
    let x be num->num;
    (if (n:num) < (m:num)
     then (neutral:(num->num->num)->num) ((*):num->num->num)
     else (iterate:(num->num->num)->(num->bool)->(num->num)->num)
      ((*):num->num->num)
      (0..(n:num) - (m:num))
      (\(i:num). (x:num->num) ((n:num) - (i:num)))) =
    (if (n:num) < (m:num)
     then 1
     else (iterate:(num->num->num)->(num->bool)->(num->num)->num)
      ((*):num->num->num)
      (0..(n:num) - (m:num))
      (\(i:num). (x:num->num) ((n:num) - (i:num)))) [3]
      by REWRITE_TAC [NEUTRAL_MUL];
    (iterate:(num->num->num)->(num->bool)->(num->num)->num)
    ((*):num->num->num)
    ((m:num)..(n:num))
    (x:num->num) =
    (if (n:num) < (m:num)
     then 1
     else (iterate:(num->num->num)->(num->bool)->(num->num)->num)
          ((*):num->num->num)
          (0..(n:num) - (m:num))
          (\(i:num). (x:num->num) ((n:num) - (i:num)))) [4]
      by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [MATCH_MP ITERATE_REFLECT MONOIDAL_MUL]),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [nproduct]),4;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let NPRODUCT_DELETE = Miz3_inline.prove
 (`!f s a. FINITE s /\ a IN s
           ==> f(a) * nproduct(s DELETE a) f = nproduct s f`,
  ("@binding:Library/products.ml:247:4:NPRODUCT_DELETE:0", {miz|!(f:?204431->num) (s:?204431->bool) (a:?204431). (FINITE s /\ a IN s ==> f a * nproduct (s DELETE a) f = nproduct s f) by SIMP_TAC [nproduct; ITERATE_DELETE; MONOIDAL_MUL];
|miz}));;

let NPRODUCT_FACT = Miz3_inline.prove
 (`!n. nproduct(1..n) (\m. m) = FACT n`,
  ("@binding:Library/products.ml:252:4:NPRODUCT_FACT:0", {miz|!(n:num).
    (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
    (\(m:num). (m:num)) =
    (FACT:num->num) (n:num) [1]
proof
  (nproduct:(num->bool)->(num->num)->num) (1..0) (\(m:num). (m:num)) =
  (FACT:num->num) 0 [2]
    by REWRITE_TAC [NPRODUCT_CLAUSES_NUMSEG; FACT; ARITH];
  !(n:num).
      (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
      (\(m:num). (m:num)) =
      (FACT:num->num) (n:num)
      ==> (nproduct:(num->bool)->(num->num)->num)
          (1..(SUC:num->num) (n:num))
          (\(m:num). (m:num)) =
          (FACT:num->num) ((SUC:num->num) (n:num)) [3]
  proof
    let n be num;
    assume (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
           (\(m:num). (m:num)) =
           (FACT:num->num) (n:num) [4];
    (if 1 <= (SUC:num->num) (n:num)
     then (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
          (\(m:num). (m:num)) *
          (SUC:num->num) (n:num)
     else (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
          (\(m:num). (m:num))) =
    (SUC:num->num) (n:num) * (FACT:num->num) (n:num) [5]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ARITH_RULE (parse_term "1 <= SUC n"); MULT_SYM]),4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NPRODUCT_CLAUSES_NUMSEG; FACT; ARITH]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let NPRODUCT_DELTA = Miz3_inline.prove
 (`!s a. nproduct s (\x. if x = a then b else 1) =
         (if a IN s then b else 1)`,
  ("@binding:Library/products.ml:257:4:NPRODUCT_DELTA:0", {miz|parameter b be num;
!(s:?204491->bool) (a:?204491). (nproduct s (\x. if x = a then b else 1) = (if a IN s then b else 1)) by (REWRITE_TAC [nproduct; GSYM NEUTRAL_MUL] THEN SIMP_TAC [ITERATE_DELTA; MONOIDAL_MUL]);
|miz}));;

let EXP_NSUM = Miz3_inline.prove
 (`!m n s:A->bool.
        FINITE s ==> m EXP (nsum s n) = nproduct s (\i. m EXP n i)`,
  ("@binding:Library/products.ml:263:4:EXP_NSUM:0", {miz|!(m:num) (n:A->num) (s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool)
    ==> (m:num) EXP
        (nsum:(A->bool)->(A->num)->num) (s:A->bool) (n:A->num) =
        (nproduct:(A->bool)->(A->num)->num) (s:A->bool)
        (\(i:A). (m:num) EXP (n:A->num) (i:A)) [1]
proof
  let m be num;
  !(n:A->num) (s:A->bool).
      (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (m:num) EXP
          (nsum:(A->bool)->(A->num)->num) (s:A->bool) (n:A->num) =
          (nproduct:(A->bool)->(A->num)->num) (s:A->bool)
          (\(i:A). (m:num) EXP (n:A->num) (i:A)) [2]
  proof
    let n be A->num;
    (m:num) EXP (nsum:(A->bool)->(A->num)->num) {} (n:A->num) =
    (nproduct:(A->bool)->(A->num)->num) {} (\(i:A). (m:num) EXP (n:A->num) (i:A)) /\
    (!(x:A) (s:A->bool).
    (m:num) EXP (nsum:(A->bool)->(A->num)->num) (s:A->bool) (n:A->num) =
    (nproduct:(A->bool)->(A->num)->num) (s:A->bool)
    (\(i:A). (m:num) EXP (n:A->num) (i:A)) /\
    ~((x:A) IN (s:A->bool)) /\
    (FINITE:(A->bool)->bool) (s:A->bool)
    ==> (m:num) EXP
    (nsum:(A->bool)->(A->num)->num) ((x:A) INSERT (s:A->bool))
    (n:A->num) =
    (nproduct:(A->bool)->(A->num)->num) ((x:A) INSERT (s:A->bool))
    (\(i:A). (m:num) EXP (n:A->num) (i:A))) [3]
      by SIMP_TAC [NSUM_CLAUSES; NPRODUCT_CLAUSES; EXP; EXP_ADD];
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let HAS_SIZE_CART = Miz3_inline.prove
 (`!P m. (!i. 1 <= i /\ i <= dimindex(:N) ==> {x | P i x} HAS_SIZE m i)
         ==> {v:A^N | !i. 1 <= i /\ i <= dimindex(:N) ==> P i (v$i)}
             HAS_SIZE nproduct (1..dimindex(:N)) m`,
  ("@binding:Library/products.ml:269:4:HAS_SIZE_CART:0", {miz|!(P:num->A->bool) (m:num->num).
    (!(i:num).
         1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
         ==> {(x:A) | (P:num->A->bool) (i:num) (x:A)} HAS_SIZE
             (m:num->num) (i:num))
    ==> {(v':A^N) | !(i:num).
                        1 <= (i:num) /\
                        (i:num) <= (dimindex:(N->bool)->num) (:N)
                        ==> (P:num->A->bool) (i:num) ((v':A^N)$(i:num))} HAS_SIZE
        (nproduct:(num->bool)->(num->num)->num)
        (1..(dimindex:(N->bool)->num) (:N))
        (m:num->num) [1]
proof
  let P be num->A->bool;
  let m be num->num;
  (!(i:num).
       1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
       ==> {(x:A) | (P:num->A->bool) (i:num) (x:A)} HAS_SIZE
           (m:num->num) (i:num))
  ==> {(v':A^N) | !(i:num).
                      1 <= (i:num) /\
                      (i:num) <= (dimindex:(N->bool)->num) (:N)
                      ==> (P:num->A->bool) (i:num) ((v':A^N)$(i:num))} HAS_SIZE
      (nproduct:(num->bool)->(num->num)->num)
      (1..(dimindex:(N->bool)->num) (:N))
      (m:num->num) [2]
  proof
    assume !(i:num).
               1 <= (i:num) /\
               (i:num) <= (dimindex:(N->bool)->num) (:N)
               ==> {(x:A) | (P:num->A->bool) (i:num) (x:A)} HAS_SIZE
                   (m:num->num) (i:num) [3];
    {(v':A^N) | !(i:num).
                    1 <= (i:num) /\
                    (i:num) <= (dimindex:(N->bool)->num) (:N)
                    ==> (v':A^N)$(i:num) = (@(x:A). (F:bool))} =
    {(lambda (i:num). @(x:A). (F:bool))} [4]
      by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [EXTENSION; IN_SING; IN_ELIM_THM; CART_EQ; LAMBDA_BETA]),3;
    0 <= (dimindex:(N->bool)->num) (:N)
    ==> {(v':A^N) | !(i:num).
                        1 <= (i:num) /\
                        (i:num) <= (dimindex:(N->bool)->num) (:N)
                        ==> (v':A^N)$(i:num) = (@(x:A). (F:bool))} HAS_SIZE
        1 [5] by MIZ3_HOL_BRANCHES [""] 1 (SUBGOAL_THEN
  (parse_term
     "{v | !i. 1 <= i /\\ i <= dimindex (:N) ==> v$i = (@x. F)} =\n      {(lambda i. @x. F):A^N}")
  (fun th -> SIMP_TAC [th; HAS_SIZE; FINITE_SING; CARD_SING])),3,4;
    0 <= (dimindex:(N->bool)->num) (:N)
    ==> {(v':A^N) | !(i:num).
                        1 <= (i:num) /\
                        (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                        0 < (i:num)
                        ==> (v':A^N)$(i:num) = (@(x:A). (F:bool))} HAS_SIZE
        1 [6]
      by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC
  [ARITH_RULE
     (parse_term "1 <= i /\\ i <= n /\\ 0 < i <=> 1 <= i /\\ i <= n")]),3,5;
    0 <= (dimindex:(N->bool)->num) (:N)
    ==> {(v':A^N) | (!(i:num).
                         1 <= (i:num) /\
                         (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                         (i:num) <= 0
                         ==> (P:num->A->bool) (i:num)
                             ((v':A^N)$(i:num))) /\
                    (!(i:num).
                         1 <= (i:num) /\
                         (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                         0 < (i:num)
                         ==> (v':A^N)$(i:num) = (@(x:A). (F:bool)))} HAS_SIZE
        1 [7]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "1 <= i /\\ i <= n /\\ i <= 0 <=> F")]),3,6;
    0 <= (dimindex:(N->bool)->num) (:N)
    ==> {(v':A^N) | (!(i:num).
                         1 <= (i:num) /\
                         (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                         (i:num) <= 0
                         ==> (P:num->A->bool) (i:num)
                             ((v':A^N)$(i:num))) /\
                    (!(i:num).
                         1 <= (i:num) /\
                         (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                         0 < (i:num)
                         ==> (v':A^N)$(i:num) = (@(x:A). (F:bool)))} HAS_SIZE
        (nproduct:(num->bool)->(num->num)->num) (1..0) (m:num->num) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NPRODUCT_CLAUSES_NUMSEG; ARITH_EQ]),3,7;
    !(n:num).
        ((n:num) <= (dimindex:(N->bool)->num) (:N)
         ==> {(v':A^N) | (!(i:num).
                              1 <= (i:num) /\
                              (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                              (i:num) <= (n:num)
                              ==> 
                              (P:num->A->bool) (i:num)
                              ((v':A^N)$(i:num))) /\
                         (!(i:num).
                              1 <= (i:num) /\
                              (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                              (n:num) < (i:num)
                              ==> 
                              (v':A^N)$(i:num) = (@(x:A). (F:bool)))} HAS_SIZE
             (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
             (m:num->num))
        ==> (SUC:num->num) (n:num) <= (dimindex:(N->bool)->num) (:N)
        ==> {(v':A^N) | (!(i:num).
                             1 <= (i:num) /\
                             (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                             (i:num) <= (SUC:num->num) (n:num)
                             ==> 
                             (P:num->A->bool) (i:num)
                             ((v':A^N)$(i:num))) /\
                        (!(i:num).
                             1 <= (i:num) /\
                             (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                             (SUC:num->num) (n:num) < (i:num)
                             ==> 
                             (v':A^N)$(i:num) = (@(x:A). (F:bool)))} HAS_SIZE
            (nproduct:(num->bool)->(num->num)->num)
            (1..(SUC:num->num) (n:num))
            (m:num->num) [9]
    proof
      let n be num;
      assume (n:num) <= (dimindex:(N->bool)->num) (:N)
             ==> {(v':A^N) | (!(i:num).
                                  1 <= (i:num) /\
                                  (i:num) <=
                                  (dimindex:(N->bool)->num) (:N) /\
                                  (i:num) <= (n:num)
                                  ==> (P:num->A->bool) (i:num)
                                      ((v':A^N)$(i:num))) /\
                             (!(i:num).
                                  1 <= (i:num) /\
                                  (i:num) <=
                                  (dimindex:(N->bool)->num) (:N) /\
                                  (n:num) < (i:num)
                                  ==> (v':A^N)$(i:num) =
                                      (@(x:A). (F:bool)))} HAS_SIZE
                 (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
                 (m:num->num) [10];
      (SUC:num->num) (n:num) <= (dimindex:(N->bool)->num) (:N)
      ==> {(v':A^N) | (!(i:num).
                           1 <= (i:num) /\
                           (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                           (i:num) <= (SUC:num->num) (n:num)
                           ==> (P:num->A->bool) (i:num)
                               ((v':A^N)$(i:num))) /\
                      (!(i:num).
                           1 <= (i:num) /\
                           (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                           (SUC:num->num) (n:num) < (i:num)
                           ==> (v':A^N)$(i:num) = (@(x:A). (F:bool)))} HAS_SIZE
          (if 1 <= (SUC:num->num) (n:num)
           then (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
                (m:num->num) *
                (m:num->num) ((SUC:num->num) (n:num))
           else (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
                (m:num->num)) [11]
      proof
        assume (SUC:num->num) (n:num) <= (dimindex:(N->bool)->num) (:N) [12];
        !(x:A) (v:A^N).
            (P:num->A->bool) ((SUC:num->num) (n:num)) (x:A) /\
            (!(i:num).
                 1 <= (i:num) /\
                 (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                 (i:num) <= (n:num)
                 ==> (P:num->A->bool) (i:num) ((v:A^N)$(i:num))) /\
            (!(i:num).
                 1 <= (i:num) /\
                 (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                 (n:num) < (i:num)
                 ==> (v:A^N)$(i:num) = (@(x:A). (F:bool)))
            ==> (!(i:num).
                     1 <= (i:num) /\
                     (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                     (i:num) <= (SUC:num->num) (n:num)
                     ==> (P:num->A->bool) (i:num)
                         (if (i:num) = (SUC:num->num) (n:num)
                          then (x:A)
                          else (v:A^N)$(i:num))) /\
                (!(i:num).
                     1 <= (i:num) /\
                     (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                     (SUC:num->num) (n:num) < (i:num)
                     ==> (if (i:num) = (SUC:num->num) (n:num)
                          then (x:A)
                          else (v:A^N)$(i:num)) =
                         (@(x:A). (F:bool))) [13]
        proof
          let x be A;
          let v be A^N;
          (!(i:num).
               1 <= (i:num) /\
               (i:num) <= (dimindex:(N->bool)->num) (:N) /\
               (n:num) < (i:num)
               ==> (v:A^N)$(i:num) = (@(x:A). (F:bool)))
          ==> (!(i:num).
                   1 <= (i:num) /\
                   (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                   (i:num) <= (n:num)
                   ==> (P:num->A->bool) (i:num) ((v:A^N)$(i:num)))
          ==> (P:num->A->bool) ((SUC:num->num) (n:num)) (x:A)
          ==> (!(i:num).
                   1 <= (i:num) /\
                   (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                   (i:num) <= (SUC:num->num) (n:num)
                   ==> (P:num->A->bool) (i:num)
                       (if (i:num) = (SUC:num->num) (n:num)
                        then (x:A)
                        else (v:A^N)$(i:num))) /\
              (!(i:num).
                   1 <= (i:num) /\
                   (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                   (SUC:num->num) (n:num) < (i:num)
                   ==> (if (i:num) = (SUC:num->num) (n:num)
                        then (x:A)
                        else (v:A^N)$(i:num)) =
                       (@(x:A). (F:bool))) [14]
          proof
            assume !(i:num).
                       1 <= (i:num) /\
                       (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                       (n:num) < (i:num)
                       ==> (v:A^N)$(i:num) = (@(x:A). (F:bool)) [15];
            assume !(i:num).
                       1 <= (i:num) /\
                       (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                       (i:num) <= (n:num)
                       ==> (P:num->A->bool) (i:num) ((v:A^N)$(i:num)) [16];
            assume (P:num->A->bool) ((SUC:num->num) (n:num)) (x:A) [17];
            !(i:num).
                (i:num) <= (SUC:num->num) (n:num)
                ==> (i:num) <= (dimindex:(N->bool)->num) (:N)
                ==> 1 <= (i:num)
                ==> (P:num->A->bool) (i:num)
                    (if (i:num) = (SUC:num->num) (n:num)
                     then (x:A)
                     else (v:A^N)$(i:num)) [18]
            proof
              let i be num;
              assume (i:num) <= (SUC:num->num) (n:num) [19];
              assume (i:num) <= (dimindex:(N->bool)->num) (:N) [20];
              assume 1 <= (i:num) [21];
              (i:num) = (SUC:num->num) (n:num)
              ==> (P:num->A->bool) (i:num) (x:A) [22]
              proof
                assume (i:num) = (SUC:num->num) (n:num) [23];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LT_REFL]),3,10,12,17,16,15,21,20,19,23;
              ~((i:num) = (SUC:num->num) (n:num))
              ==> (P:num->A->bool) (i:num) ((v:A^N)$(i:num)) [24]
              proof
                assume ~((i:num) = (SUC:num->num) (n:num)) [25];
                1 <= (i:num) /\
                (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                (i:num) <= (n:num) [26]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),3,10,12,17,15,21,20,19,25;
                (P:num->A->bool) (i:num) ((v:A^N)$(i:num)) [27]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),3,10,12,17,16,15,21,20,19,25,26;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LT_REFL]),3,10,12,17,16,15,21,20,19,25,27;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),3,10,12,17,16,15,21,20,19,22,24;
            !(i:num).
                1 <= (i:num) /\
                (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                (i:num) <= (SUC:num->num) (n:num)
                ==> (P:num->A->bool) (i:num)
                    (if (i:num) = (SUC:num->num) (n:num)
                     then (x:A)
                     else (v:A^N)$(i:num)) [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),3,10,12,17,16,15,18;
            !(i:num).
                (SUC:num->num) (n:num) < (i:num)
                ==> (i:num) <= (dimindex:(N->bool)->num) (:N)
                ==> 1 <= (i:num)
                ==> (if (i:num) = (SUC:num->num) (n:num)
                     then (x:A)
                     else (v:A^N)$(i:num)) =
                    (@(x:A). (F:bool)) [29]
            proof
              let i be num;
              assume (SUC:num->num) (n:num) < (i:num) [30];
              assume (i:num) <= (dimindex:(N->bool)->num) (:N) [31];
              assume 1 <= (i:num) [32];
              (i:num) = (SUC:num->num) (n:num)
              ==> (x:A) = (@(x:A). (F:bool)) [33]
              proof
                assume (i:num) = (SUC:num->num) (n:num) [34];
                (x:A) = (@(x:A). (F:bool)) [35]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (TRY ASM_ARITH_TAC),3,10,12,17,16,15,32,31,30,34;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LT_REFL]),3,10,12,17,16,15,32,31,30,34,35;
              ~((i:num) = (SUC:num->num) (n:num))
              ==> (v:A^N)$(i:num) = (@(x:A). (F:bool)) [36]
              proof
                assume ~((i:num) = (SUC:num->num) (n:num)) [37];
                1 <= (i:num) /\
                (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                (n:num) < (i:num) [38]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),3,10,12,17,16,32,31,30,37;
                (v:A^N)$(i:num) = (@(x:A). (F:bool)) [39]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),3,10,12,17,16,15,32,31,30,37,38;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LT_REFL]),3,10,12,17,16,15,32,31,30,37,39;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),3,10,12,17,16,15,32,31,30,33,36;
            !(i:num).
                1 <= (i:num) /\
                (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                (SUC:num->num) (n:num) < (i:num)
                ==> (if (i:num) = (SUC:num->num) (n:num)
                     then (x:A)
                     else (v:A^N)$(i:num)) =
                    (@(x:A). (F:bool)) [40]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),3,10,12,17,16,15,29;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,10,12,17,16,15,28,40;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),3,10,12,14;
        !(x:A) (v:A^N).
            (x:A) IN
            {(x:A) | (P:num->A->bool) ((SUC:num->num) (n:num)) (x:A)} /\
            (v:A^N) IN
            {(v':A^N) | (!(i:num).
                             1 <= (i:num) /\
                             (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                             (i:num) <= (n:num)
                             ==> (P:num->A->bool) (i:num)
                                 ((v':A^N)$(i:num))) /\
                        (!(i:num).
                             1 <= (i:num) /\
                             (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                             (n:num) < (i:num)
                             ==> (v':A^N)$(i:num) = (@(x:A). (F:bool)))}
            ==> (lambda (i:num).
                     if (i:num) = (SUC:num->num) (n:num)
                     then (x:A)
                     else (v:A^N)$(i:num)) IN
                {(v':A^N) | (!(i:num).
                                 1 <= (i:num) /\
                                 (i:num) <=
                                 (dimindex:(N->bool)->num) (:N) /\
                                 (i:num) <= (SUC:num->num) (n:num)
                                 ==> (P:num->A->bool) (i:num)
                                     ((v':A^N)$(i:num))) /\
                            (!(i:num).
                                 1 <= (i:num) /\
                                 (i:num) <=
                                 (dimindex:(N->bool)->num) (:N) /\
                                 (SUC:num->num) (n:num) < (i:num)
                                 ==> (v':A^N)$(i:num) =
                                     (@(x:A). (F:bool)))} [41]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [IN_ELIM_THM; LAMBDA_BETA]),3,10,12,13;
        (IMAGE:(A#A^N->A^N)->(A#A^N->bool)->A^N->bool)
        (\((x:A),(v:A^N)).
             lambda (i:num).
                 if (i:num) = (SUC:num->num) (n:num)
                 then (x:A)
                 else (v:A^N)$(i:num))
        {(x:A),(v':A^N) | (x:A) IN
                          {(x:A) | (P:num->A->bool)
                                   ((SUC:num->num) (n:num))
                                   (x:A)} /\
                          (v':A^N) IN
                          {(v':A^N) | (!(i:num).
                                           1 <= (i:num) /\
                                           (i:num) <=
                                           (dimindex:(N->bool)->num)
                                           (:N) /\
                                           (i:num) <= (n:num)
                                           ==> (P:num->A->bool) (i:num)
                                               ((v':A^N)$(i:num))) /\
                                      (!(i:num).
                                           1 <= (i:num) /\
                                           (i:num) <=
                                           (dimindex:(N->bool)->num)
                                           (:N) /\
                                           (n:num) < (i:num)
                                           ==> (v':A^N)$(i:num) =
                                               (@(x:A). (F:bool)))}} SUBSET
        {(v':A^N) | (!(i:num).
                         1 <= (i:num) /\
                         (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                         (i:num) <= (SUC:num->num) (n:num)
                         ==> (P:num->A->bool) (i:num)
                             ((v':A^N)$(i:num))) /\
                    (!(i:num).
                         1 <= (i:num) /\
                         (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                         (SUC:num->num) (n:num) < (i:num)
                         ==> (v':A^N)$(i:num) = (@(x:A). (F:bool)))} [42]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC]),3,10,12,41;
        !(v:A^N).
            (v:A^N) IN
            {(v':A^N) | (!(i:num).
                             1 <= (i:num) /\
                             (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                             (i:num) <= (SUC:num->num) (n:num)
                             ==> (P:num->A->bool) (i:num)
                                 ((v':A^N)$(i:num))) /\
                        (!(i:num).
                             1 <= (i:num) /\
                             (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                             (SUC:num->num) (n:num) < (i:num)
                             ==> (v':A^N)$(i:num) = (@(x:A). (F:bool)))}
            ==> (?(p1:A) (p2:A^N).
                     (v:A^N) =
                     (lambda (i:num).
                          if (i:num) = (SUC:num->num) (n:num)
                          then (p1:A)
                          else (p2:A^N)$(i:num)) /\
                     (p1:A) IN
                     {(x:A) | (P:num->A->bool) ((SUC:num->num) (n:num))
                              (x:A)} /\
                     (p2:A^N) IN
                     {(v':A^N) | (!(i:num).
                                      1 <= (i:num) /\
                                      (i:num) <=
                                      (dimindex:(N->bool)->num) (:N) /\
                                      (i:num) <= (n:num)
                                      ==> (P:num->A->bool) (i:num)
                                          ((v':A^N)$(i:num))) /\
                                 (!(i:num).
                                      1 <= (i:num) /\
                                      (i:num) <=
                                      (dimindex:(N->bool)->num) (:N) /\
                                      (n:num) < (i:num)
                                      ==> (v':A^N)$(i:num) =
                                          (@(x:A). (F:bool)))}) [43]
        proof
          let v be A^N;
          (!(i:num).
               1 <= (i:num) /\
               (i:num) <= (dimindex:(N->bool)->num) (:N) /\
               (SUC:num->num) (n:num) < (i:num)
               ==> (v:A^N)$(i:num) = (@(x:A). (F:bool)))
          ==> (!(i:num).
                   1 <= (i:num) /\
                   (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                   (i:num) <= (SUC:num->num) (n:num)
                   ==> (P:num->A->bool) (i:num) ((v:A^N)$(i:num)))
          ==> (?(p1:A) (p2:A^N).
                   (v:A^N) =
                   (lambda (i:num).
                        if (i:num) = (SUC:num->num) (n:num)
                        then (p1:A)
                        else (p2:A^N)$(i:num)) /\
                   (P:num->A->bool) ((SUC:num->num) (n:num)) (p1:A) /\
                   (!(i:num).
                        1 <= (i:num) /\
                        (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                        (i:num) <= (n:num)
                        ==> (P:num->A->bool) (i:num) ((p2:A^N)$(i:num))) /\
                   (!(i:num).
                        1 <= (i:num) /\
                        (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                        (n:num) < (i:num)
                        ==> (p2:A^N)$(i:num) = (@(x:A). (F:bool)))) [44]
          proof
            assume !(i:num).
                       1 <= (i:num) /\
                       (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                       (SUC:num->num) (n:num) < (i:num)
                       ==> (v:A^N)$(i:num) = (@(x:A). (F:bool)) [45];
            assume !(i:num).
                       1 <= (i:num) /\
                       (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                       (i:num) <= (SUC:num->num) (n:num)
                       ==> (P:num->A->bool) (i:num) ((v:A^N)$(i:num)) [46];
            (!(i:num).
                 1 <= (i:num) /\
                 (i:num) <= (dimindex:(N->bool)->num) (:N)
                 ==> (v:A^N)$(i:num) =
                     (if (i:num) = (SUC:num->num) (n:num)
                      then (v:A^N)$(SUC:num->num) (n:num)
                      else (v:A^N)$(i:num))) /\
            (P:num->A->bool) ((SUC:num->num) (n:num))
            ((v:A^N)$(SUC:num->num) (n:num)) /\
            (!(i:num).
                 1 <= (i:num) /\
                 (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                 (i:num) <= (n:num)
                 ==> (P:num->A->bool) (i:num) ((v:A^N)$(i:num))) /\
            (!(i:num).
                 1 <= (i:num) /\
                 (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                 (n:num) < (i:num)
                 ==> (if (i:num) = (SUC:num->num) (n:num)
                      then @(x:A). (F:bool)
                      else (v:A^N)$(i:num)) =
                     (@(x:A). (F:bool))) [47]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC
  [LE;
  ARITH_RULE (parse_term "1 <= SUC n");
  ARITH_RULE (parse_term "n < i /\\ ~(i = SUC n) ==> SUC n < i")]),3,10,12,46,45;
            ((((/\) :bool->bool->bool)
              ((((=) :A^N->A^N->bool) (v :A^N))
               (((lambda) :(num->A)->A^N)
                (\(i :num).
                 ((((COND :bool->A->A->A)
                    ((((=) :num->num->bool) (i :num))
                     ((SUC :num->num) (n :num))))
                   (((($) :A^N->num->A) (v :A^N))
                    ((SUC :num->num) (n :num))))
                  (((($) :A^N->num->A)
                    (((lambda) :(num->A)->A^N)
                     (\(i :num).
                      ((((COND :bool->A->A->A)
                         ((((=) :num->num->bool) (i :num))
                          ((SUC :num->num) (n :num))))
                        (((@) :(A->bool)->A) (\(x :A). (F :bool))))
                       (((($) :A^N->num->A) (v :A^N)) (i :num))))))
                   (i :num)))))))
             ((((/\) :bool->bool->bool)
               (((P :num->A->bool) ((SUC :num->num) (n :num)))
                (((($) :A^N->num->A) (v :A^N))
                 ((SUC :num->num) (n :num)))))
              ((((/\) :bool->bool->bool)
                (((!) :(num->bool)->bool)
                 (\(i :num).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((<=) :num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (i :num)))
                     ((((/\) :bool->bool->bool)
                       ((((<=) :num->num->bool) (i :num))
                        ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                      ((((<=) :num->num->bool) (i :num)) (n :num)))))
                   (((P :num->A->bool) (i :num))
                    (((($) :A^N->num->A)
                      (((lambda) :(num->A)->A^N)
                       (\(i :num).
                        ((((COND :bool->A->A->A)
                           ((((=) :num->num->bool) (i :num))
                            ((SUC :num->num) (n :num))))
                          (((@) :(A->bool)->A) (\(x :A). (F :bool))))
                         (((($) :A^N->num->A) (v :A^N)) (i :num))))))
                     (i :num)))))))
               (((!) :(num->bool)->bool)
                (\(i :num).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((<=) :num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (i :num)))
                    ((((/\) :bool->bool->bool)
                      ((((<=) :num->num->bool) (i :num))
                       ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                     ((((<) :num->num->bool) (n :num)) (i :num)))))
                  ((((=) :A->A->bool)
                    (((($) :A^N->num->A)
                      (((lambda) :(num->A)->A^N)
                       (\(i :num).
                        ((((COND :bool->A->A->A)
                           ((((=) :num->num->bool) (i :num))
                            ((SUC :num->num) (n :num))))
                          (((@) :(A->bool)->A) (\(x :A). (F :bool))))
                         (((($) :A^N->num->A) (v :A^N)) (i :num))))))
                     (i :num)))
                   (((@) :(A->bool)->A) (\(x :A). (F :bool)))))))))) [48]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC
  [CART_EQ; LAMBDA_BETA; ARITH_RULE (parse_term "i <= n ==> ~(i = SUC n)")]),3,10,12,46,45,47;
            ?(p2:A^N).
                (v:A^N) =
                (lambda (i:num).
                     if (i:num) = (SUC:num->num) (n:num)
                     then (v:A^N)$(SUC:num->num) (n:num)
                     else (p2:A^N)$(i:num)) /\
                (P:num->A->bool) ((SUC:num->num) (n:num))
                ((v:A^N)$(SUC:num->num) (n:num)) /\
                (!(i:num).
                     1 <= (i:num) /\
                     (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                     (i:num) <= (n:num)
                     ==> (P:num->A->bool) (i:num) ((p2:A^N)$(i:num))) /\
                (!(i:num).
                     1 <= (i:num) /\
                     (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                     (n:num) < (i:num)
                     ==> (p2:A^N)$(i:num) = (@(x:A). (F:bool))) [49]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term "(lambda i. if i = SUC n then @x. F else (v:A^N)$i):A^N")),3,10,12,46,45,48;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(v:A^N)$(SUC n)")),3,10,12,46,45,49;
          (!(i:num).
               1 <= (i:num) /\
               (i:num) <= (dimindex:(N->bool)->num) (:N) /\
               (i:num) <= (SUC:num->num) (n:num)
               ==> (P:num->A->bool) (i:num) ((v:A^N)$(i:num))) /\
          (!(i:num).
               1 <= (i:num) /\
               (i:num) <= (dimindex:(N->bool)->num) (:N) /\
               (SUC:num->num) (n:num) < (i:num)
               ==> (v:A^N)$(i:num) = (@(x:A). (F:bool)))
          ==> (?(p1:A) (p2:A^N).
                   (v:A^N) =
                   (lambda (i:num).
                        if (i:num) = (SUC:num->num) (n:num)
                        then (p1:A)
                        else (p2:A^N)$(i:num)) /\
                   (P:num->A->bool) ((SUC:num->num) (n:num)) (p1:A) /\
                   (!(i:num).
                        1 <= (i:num) /\
                        (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                        (i:num) <= (n:num)
                        ==> (P:num->A->bool) (i:num) ((p2:A^N)$(i:num))) /\
                   (!(i:num).
                        1 <= (i:num) /\
                        (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                        (n:num) < (i:num)
                        ==> (p2:A^N)$(i:num) = (@(x:A). (F:bool)))) [50]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),3,10,12,44;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),3,10,12,50;
        !(x:A^N).
            (x:A^N) IN
            {(v':A^N) | (!(i:num).
                             1 <= (i:num) /\
                             (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                             (i:num) <= (SUC:num->num) (n:num)
                             ==> (P:num->A->bool) (i:num)
                                 ((v':A^N)$(i:num))) /\
                        (!(i:num).
                             1 <= (i:num) /\
                             (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                             (SUC:num->num) (n:num) < (i:num)
                             ==> (v':A^N)$(i:num) = (@(x:A). (F:bool)))}
            ==> (?(p1:A) (p2:A^N).
                     (x:A^N) =
                     (lambda (i:num).
                          if (i:num) = (SUC:num->num) (n:num)
                          then (p1:A)
                          else (p2:A^N)$(i:num)) /\
                     (p1:A) IN
                     {(x:A) | (P:num->A->bool) ((SUC:num->num) (n:num))
                              (x:A)} /\
                     (p2:A^N) IN
                     {(v':A^N) | (!(i:num).
                                      1 <= (i:num) /\
                                      (i:num) <=
                                      (dimindex:(N->bool)->num) (:N) /\
                                      (i:num) <= (n:num)
                                      ==> (P:num->A->bool) (i:num)
                                          ((v':A^N)$(i:num))) /\
                                 (!(i:num).
                                      1 <= (i:num) /\
                                      (i:num) <=
                                      (dimindex:(N->bool)->num) (:N) /\
                                      (n:num) < (i:num)
                                      ==> (v':A^N)$(i:num) =
                                          (@(x:A). (F:bool)))}) [51]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "v:A^N")),3,10,12,43;
        {(v':A^N) | (!(i:num).
                         1 <= (i:num) /\
                         (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                         (i:num) <= (SUC:num->num) (n:num)
                         ==> (P:num->A->bool) (i:num)
                             ((v':A^N)$(i:num))) /\
                    (!(i:num).
                         1 <= (i:num) /\
                         (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                         (SUC:num->num) (n:num) < (i:num)
                         ==> (v':A^N)$(i:num) = (@(x:A). (F:bool)))} SUBSET
        (IMAGE:(A#A^N->A^N)->(A#A^N->bool)->A^N->bool)
        (\((x:A),(v:A^N)).
             lambda (i:num).
                 if (i:num) = (SUC:num->num) (n:num)
                 then (x:A)
                 else (v:A^N)$(i:num))
        {(x:A),(v':A^N) | (x:A) IN
                          {(x:A) | (P:num->A->bool)
                                   ((SUC:num->num) (n:num))
                                   (x:A)} /\
                          (v':A^N) IN
                          {(v':A^N) | (!(i:num).
                                           1 <= (i:num) /\
                                           (i:num) <=
                                           (dimindex:(N->bool)->num)
                                           (:N) /\
                                           (i:num) <= (n:num)
                                           ==> (P:num->A->bool) (i:num)
                                               ((v':A^N)$(i:num))) /\
                                      (!(i:num).
                                           1 <= (i:num) /\
                                           (i:num) <=
                                           (dimindex:(N->bool)->num)
                                           (:N) /\
                                           (n:num) < (i:num)
                                           ==> (v':A^N)$(i:num) =
                                               (@(x:A). (F:bool)))}} [52]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_IMAGE; IN_ELIM_PAIR_THM; EXISTS_PAIR_THM]),3,10,12,51;
        ((((/\) :bool->bool->bool)
          ((((SUBSET) :(A^N->bool)->(A^N->bool)->bool)
            (((IMAGE :(A#A^N->A^N)->(A#A^N->bool)->A^N->bool)
              ((GABS :((A#A^N->A^N)->bool)->A#A^N->A^N)
               (\(f :A#A^N->A^N).
                (((!) :(A->bool)->bool)
                 (\(x :A).
                  (((!) :(A^N->bool)->bool)
                   (\(v :A^N).
                    (((GEQ :A^N->A^N->bool)
                      ((f :A#A^N->A^N)
                       ((((,) :A->A^N->A#A^N) (x :A)) (v :A^N))))
                     (((lambda) :(num->A)->A^N)
                      (\(i :num).
                       ((((COND :bool->A->A->A)
                          ((((=) :num->num->bool) (i :num))
                           ((SUC :num->num) (n :num)))) (x :A))
                        (((($) :A^N->num->A) (v :A^N)) (i :num)))))))))))))
             ((GSPEC :(A#A^N->bool)->A#A^N->bool)
              (\(v :A#A^N).
               (((?) :(A->bool)->bool)
                (\(x :A).
                 (((?) :(A^N->bool)->bool)
                  (\(v' :A^N).
                   ((((SETSPEC :A#A^N->bool->A#A^N->bool) (v :A#A^N))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :A->(A->bool)->bool) (x :A))
                        ((GSPEC :(A->bool)->A->bool)
                         (\(v :A).
                          (((?) :(A->bool)->bool)
                           (\(x :A).
                            ((((SETSPEC :A->bool->A->bool) (v :A))
                              (((P :num->A->bool)
                                ((SUC :num->num) (n :num))) (x :A)))
                             (x :A))))))))
                      ((((IN) :A^N->(A^N->bool)->bool) (v' :A^N))
                       ((GSPEC :(A^N->bool)->A^N->bool)
                        (\(v :A^N).
                         (((?) :(A^N->bool)->bool)
                          (\(v' :A^N).
                           ((((SETSPEC :A^N->bool->A^N->bool) (v :A^N))
                             ((((/\) :bool->bool->bool)
                               (((!) :(num->bool)->bool)
                                (\(i :num).
                                 ((((==>) :bool->bool->bool)
                                   ((((/\) :bool->bool->bool)
                                     ((((<=) :num->num->bool)
                                       ((NUMERAL :num->num)
                                        ((BIT1 :num->num) (_0 :num))))
                                      (i :num)))
                                    ((((/\) :bool->bool->bool)
                                      ((((<=) :num->num->bool)
                                        (i :num))
                                       ((dimindex :(N->bool)->num)
                                        (UNIV :N->bool))))
                                     ((((<=) :num->num->bool) (i :num))
                                      (n :num)))))
                                  (((P :num->A->bool) (i :num))
                                   (((($) :A^N->num->A) (v' :A^N))
                                    (i :num)))))))
                              (((!) :(num->bool)->bool)
                               (\(i :num).
                                ((((==>) :bool->bool->bool)
                                  ((((/\) :bool->bool->bool)
                                    ((((<=) :num->num->bool)
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))
                                     (i :num)))
                                   ((((/\) :bool->bool->bool)
                                     ((((<=) :num->num->bool) (i :num))
                                      ((dimindex :(N->bool)->num)
                                       (UNIV :N->bool))))
                                    ((((<) :num->num->bool) (n :num))
                                     (i :num)))))
                                 ((((=) :A->A->bool)
                                   (((($) :A^N->num->A) (v' :A^N))
                                    (i :num)))
                                  (((@) :(A->bool)->A)
                                   (\(x :A). (F :bool)))))))))
                            (v' :A^N)))))))))
                    ((((,) :A->A^N->A#A^N) (x :A)) (v' :A^N)))))))))))
           ((GSPEC :(A^N->bool)->A^N->bool)
            (\(v :A^N).
             (((?) :(A^N->bool)->bool)
              (\(v' :A^N).
               ((((SETSPEC :A^N->bool->A^N->bool) (v :A^N))
                 ((((/\) :bool->bool->bool)
                   (((!) :(num->bool)->bool)
                    (\(i :num).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((<=) :num->num->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))) (i :num)))
                        ((((/\) :bool->bool->bool)
                          ((((<=) :num->num->bool) (i :num))
                           ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                         ((((<=) :num->num->bool) (i :num))
                          ((SUC :num->num) (n :num))))))
                      (((P :num->A->bool) (i :num))
                       (((($) :A^N->num->A) (v' :A^N)) (i :num)))))))
                  (((!) :(num->bool)->bool)
                   (\(i :num).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((<=) :num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))) (i :num)))
                       ((((/\) :bool->bool->bool)
                         ((((<=) :num->num->bool) (i :num))
                          ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                        ((((<) :num->num->bool)
                          ((SUC :num->num) (n :num))) (i :num)))))
                     ((((=) :A->A->bool)
                       (((($) :A^N->num->A) (v' :A^N)) (i :num)))
                      (((@) :(A->bool)->A) (\(x :A). (F :bool)))))))))
                (v' :A^N))))))))
         ((((SUBSET) :(A^N->bool)->(A^N->bool)->bool)
           ((GSPEC :(A^N->bool)->A^N->bool)
            (\(v :A^N).
             (((?) :(A^N->bool)->bool)
              (\(v' :A^N).
               ((((SETSPEC :A^N->bool->A^N->bool) (v :A^N))
                 ((((/\) :bool->bool->bool)
                   (((!) :(num->bool)->bool)
                    (\(i :num).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((<=) :num->num->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))) (i :num)))
                        ((((/\) :bool->bool->bool)
                          ((((<=) :num->num->bool) (i :num))
                           ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                         ((((<=) :num->num->bool) (i :num))
                          ((SUC :num->num) (n :num))))))
                      (((P :num->A->bool) (i :num))
                       (((($) :A^N->num->A) (v' :A^N)) (i :num)))))))
                  (((!) :(num->bool)->bool)
                   (\(i :num).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((<=) :num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))) (i :num)))
                       ((((/\) :bool->bool->bool)
                         ((((<=) :num->num->bool) (i :num))
                          ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                        ((((<) :num->num->bool)
                          ((SUC :num->num) (n :num))) (i :num)))))
                     ((((=) :A->A->bool)
                       (((($) :A^N->num->A) (v' :A^N)) (i :num)))
                      (((@) :(A->bool)->A) (\(x :A). (F :bool)))))))))
                (v' :A^N)))))))
          (((IMAGE :(A#A^N->A^N)->(A#A^N->bool)->A^N->bool)
            ((GABS :((A#A^N->A^N)->bool)->A#A^N->A^N)
             (\(f :A#A^N->A^N).
              (((!) :(A->bool)->bool)
               (\(x :A).
                (((!) :(A^N->bool)->bool)
                 (\(v :A^N).
                  (((GEQ :A^N->A^N->bool)
                    ((f :A#A^N->A^N)
                     ((((,) :A->A^N->A#A^N) (x :A)) (v :A^N))))
                   (((lambda) :(num->A)->A^N)
                    (\(i :num).
                     ((((COND :bool->A->A->A)
                        ((((=) :num->num->bool) (i :num))
                         ((SUC :num->num) (n :num)))) (x :A))
                      (((($) :A^N->num->A) (v :A^N)) (i :num)))))))))))))
           ((GSPEC :(A#A^N->bool)->A#A^N->bool)
            (\(v :A#A^N).
             (((?) :(A->bool)->bool)
              (\(x :A).
               (((?) :(A^N->bool)->bool)
                (\(v' :A^N).
                 ((((SETSPEC :A#A^N->bool->A#A^N->bool) (v :A#A^N))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :A->(A->bool)->bool) (x :A))
                      ((GSPEC :(A->bool)->A->bool)
                       (\(v :A).
                        (((?) :(A->bool)->bool)
                         (\(x :A).
                          ((((SETSPEC :A->bool->A->bool) (v :A))
                            (((P :num->A->bool)
                              ((SUC :num->num) (n :num))) (x :A)))
                           (x :A))))))))
                    ((((IN) :A^N->(A^N->bool)->bool) (v' :A^N))
                     ((GSPEC :(A^N->bool)->A^N->bool)
                      (\(v :A^N).
                       (((?) :(A^N->bool)->bool)
                        (\(v' :A^N).
                         ((((SETSPEC :A^N->bool->A^N->bool) (v :A^N))
                           ((((/\) :bool->bool->bool)
                             (((!) :(num->bool)->bool)
                              (\(i :num).
                               ((((==>) :bool->bool->bool)
                                 ((((/\) :bool->bool->bool)
                                   ((((<=) :num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))
                                    (i :num)))
                                  ((((/\) :bool->bool->bool)
                                    ((((<=) :num->num->bool) (i :num))
                                     ((dimindex :(N->bool)->num)
                                      (UNIV :N->bool))))
                                   ((((<=) :num->num->bool) (i :num))
                                    (n :num)))))
                                (((P :num->A->bool) (i :num))
                                 (((($) :A^N->num->A) (v' :A^N))
                                  (i :num)))))))
                            (((!) :(num->bool)->bool)
                             (\(i :num).
                              ((((==>) :bool->bool->bool)
                                ((((/\) :bool->bool->bool)
                                  ((((<=) :num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (i :num)))
                                 ((((/\) :bool->bool->bool)
                                   ((((<=) :num->num->bool) (i :num))
                                    ((dimindex :(N->bool)->num)
                                     (UNIV :N->bool))))
                                  ((((<) :num->num->bool) (n :num))
                                   (i :num)))))
                               ((((=) :A->A->bool)
                                 (((($) :A^N->num->A) (v' :A^N))
                                  (i :num)))
                                (((@) :(A->bool)->A)
                                 (\(x :A). (F :bool))))))))) (v' :A^N)))))))))
                  ((((,) :A->A^N->A#A^N) (x :A)) (v' :A^N)))))))))))) [53]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),3,10,12,42,52;
        (IMAGE:(A#A^N->A^N)->(A#A^N->bool)->A^N->bool)
        (\((x:A),(v:A^N)).
             lambda (i:num).
                 if (i:num) = (SUC:num->num) (n:num)
                 then (x:A)
                 else (v:A^N)$(i:num))
        {(x:A),(v':A^N) | (x:A) IN
                          {(x:A) | (P:num->A->bool)
                                   ((SUC:num->num) (n:num))
                                   (x:A)} /\
                          (v':A^N) IN
                          {(v':A^N) | 
                          (!(i:num).
                               1 <= (i:num) /\
                               (i:num) <=
                               (dimindex:(N->bool)->num) (:N) /\
                               (i:num) <= (n:num)
                               ==> (P:num->A->bool) (i:num)
                                   ((v':A^N)$(i:num))) /\
                          (!(i:num).
                               1 <= (i:num) /\
                               (i:num) <=
                               (dimindex:(N->bool)->num) (:N) /\
                               (n:num) < (i:num)
                               ==> (v':A^N)$(i:num) =
                                   (@(x:A). (F:bool)))}} =
        {(v':A^N) | (!(i:num).
                         1 <= (i:num) /\
                         (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                         (i:num) <= (SUC:num->num) (n:num)
                         ==> (P:num->A->bool) (i:num)
                             ((v':A^N)$(i:num))) /\
                    (!(i:num).
                         1 <= (i:num) /\
                         (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                         (SUC:num->num) (n:num) < (i:num)
                         ==> (v':A^N)$(i:num) = (@(x:A). (F:bool)))} [54]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM SUBSET_ANTISYM_EQ]),3,10,12,53;
        !(a:A).
            (P:num->A->bool) ((SUC:num->num) (n:num)) (a:A)
            ==> (!(v:A^N).
                     (!(i:num).
                          (1 <= (i:num) /\
                           (i:num) <= (dimindex:(N->bool)->num) (:N)) /\
                          (i:num) <= (n:num)
                          ==> (P:num->A->bool) (i:num)
                              ((v:A^N)$(i:num))) /\
                     (!(i:num).
                          (1 <= (i:num) /\
                           (i:num) <= (dimindex:(N->bool)->num) (:N)) /\
                          (n:num) < (i:num)
                          ==> (v:A^N)$(i:num) = (@(x:A). (F:bool)))
                     ==> (!(x':A).
                              (P:num->A->bool) ((SUC:num->num) (n:num))
                              (x':A)
                              ==> (!(v':A^N).
                                    ((!(i:num).
                                    (1 <= (i:num) /\
                                    (i:num) <=
                                    (dimindex:(N->bool)->num) (:N)) /\
                                    (i:num) <= (n:num)
                                    ==> 
                                    (P:num->A->bool) (i:num)
                                    ((v':A^N)$(i:num))) /\
                                    (!(i:num).
                                    (1 <= (i:num) /\
                                    (i:num) <=
                                    (dimindex:(N->bool)->num) (:N)) /\
                                    (n:num) < (i:num)
                                    ==> 
                                    (v':A^N)$(i:num) =
                                    (@(x:A). (F:bool)))) /\
                                    (!(i:num).
                                    1 <= (i:num) /\
                                    (i:num) <=
                                    (dimindex:(N->bool)->num) (:N)
                                    ==> 
                                    (
                                    if 
                                   (i:num) = (SUC:num->num) (n:num)
                                    then 
                                   (a:A)
                                    else 
                                   (v:A^N)$(i:num)) =
                                    (
                                    if 
                                   (i:num) = (SUC:num->num) (n:num)
                                    then 
                                   (x':A)
                                    else 
                                   (v':A^N)$(i:num)))
                                    ==> 
                                    (a:A) = (x':A) /\
                                    (!(i:num).
                                    1 <= (i:num) /\
                                    (i:num) <=
                                    (dimindex:(N->bool)->num) (:N)
                                    ==> 
                                    (v:A^N)$(i:num) =
                                    (v':A^N)$(i:num))))) [55]
        proof
          let a be A;
          (P:num->A->bool) ((SUC:num->num) (n:num)) (a:A)
          ==> (!(v:A^N).
                   (!(i:num).
                        (1 <= (i:num) /\
                         (i:num) <= (dimindex:(N->bool)->num) (:N)) /\
                        (i:num) <= (n:num)
                        ==> (P:num->A->bool) (i:num) ((v:A^N)$(i:num))) /\
                   (!(i:num).
                        (1 <= (i:num) /\
                         (i:num) <= (dimindex:(N->bool)->num) (:N)) /\
                        (n:num) < (i:num)
                        ==> (v:A^N)$(i:num) = (@(x:A). (F:bool)))
                   ==> (!(x':A).
                            (P:num->A->bool) ((SUC:num->num) (n:num))
                            (x':A)
                            ==> (!(v':A^N).
                                     ((!(i:num).
                                      (1 <= (i:num) /\
                                      (i:num) <=
                                      (dimindex:(N->bool)->num) (:N)) /\
                                      (i:num) <= (n:num)
                                      ==> 
                                      (P:num->A->bool) (i:num)
                                      ((v':A^N)$(i:num))) /\
                                      (!(i:num).
                                      (1 <= (i:num) /\
                                      (i:num) <=
                                      (dimindex:(N->bool)->num) (:N)) /\
                                      (n:num) < (i:num)
                                      ==> 
                                      (v':A^N)$(i:num) =
                                      (@(x:A). (F:bool)))) /\
                                     (!(i:num).
                                      1 <= (i:num) /\
                                      (i:num) <=
                                      (dimindex:(N->bool)->num) (:N)
                                      ==> 
                                      (
                                      if 
                                     (i:num) =
                                     (SUC:num->num) (n:num)
                                      then 
                                     (a:A)
                                      else 
                                     (v:A^N)$(i:num)) =
                                      (
                                      if 
                                     (i:num) =
                                     (SUC:num->num) (n:num)
                                      then 
                                     (x':A)
                                      else 
                                     (v':A^N)$(i:num)))
                                     ==> 
                                     (a:A) = (x':A) /\
                                     (!(i:num).
                                      1 <= (i:num) /\
                                      (i:num) <=
                                      (dimindex:(N->bool)->num) (:N)
                                      ==> 
                                      (v:A^N)$(i:num) =
                                      (v':A^N)$(i:num))))) [56]
          proof
            assume (P:num->A->bool) ((SUC:num->num) (n:num)) (a:A) [57];
            !(v:A^N).
                (!(i:num).
                     (1 <= (i:num) /\
                      (i:num) <= (dimindex:(N->bool)->num) (:N)) /\
                     (i:num) <= (n:num)
                     ==> (P:num->A->bool) (i:num) ((v:A^N)$(i:num))) /\
                (!(i:num).
                     (1 <= (i:num) /\
                      (i:num) <= (dimindex:(N->bool)->num) (:N)) /\
                     (n:num) < (i:num)
                     ==> (v:A^N)$(i:num) = (@(x:A). (F:bool)))
                ==> (!(x':A).
                         (P:num->A->bool) ((SUC:num->num) (n:num))
                         (x':A)
                         ==> (!(v':A^N).
                                  ((!(i:num).
                                        (1 <= (i:num) /\
                                        (i:num) <=
                                        (dimindex:(N->bool)->num) (:N)) /\
                                        (i:num) <= (n:num)
                                        ==> 
                                        (P:num->A->bool) (i:num)
                                        ((v':A^N)$(i:num))) /\
                                   (!(i:num).
                                        (1 <= (i:num) /\
                                        (i:num) <=
                                        (dimindex:(N->bool)->num) (:N)) /\
                                        (n:num) < (i:num)
                                        ==> 
                                        (v':A^N)$(i:num) =
                                        (@(x:A). (F:bool)))) /\
                                  (!(i:num).
                                       1 <= (i:num) /\
                                       (i:num) <=
                                       (dimindex:(N->bool)->num) (:N)
                                       ==> 
                                       (if 
                                       (i:num) =
                                       (SUC:num->num) (n:num)
                                        then 
                                       (a:A)
                                        else 
                                       (v:A^N)$(i:num)) =
                                       (if 
                                       (i:num) =
                                       (SUC:num->num) (n:num)
                                        then 
                                       (x':A)
                                        else 
                                       (v':A^N)$(i:num)))
                                  ==> (a:A) = (x':A) /\
                                      (!(i:num).
                                        1 <= (i:num) /\
                                        (i:num) <=
                                        (dimindex:(N->bool)->num) (:N)
                                        ==> 
                                        (v:A^N)$(i:num) =
                                        (v':A^N)$(i:num)))) [58]
            proof
              let v be A^N;
              (!(i:num).
                   (1 <= (i:num) /\
                    (i:num) <= (dimindex:(N->bool)->num) (:N)) /\
                   (n:num) < (i:num)
                   ==> (v:A^N)$(i:num) = (@(x:A). (F:bool)))
              ==> (!(i:num).
                       (1 <= (i:num) /\
                        (i:num) <= (dimindex:(N->bool)->num) (:N)) /\
                       (i:num) <= (n:num)
                       ==> (P:num->A->bool) (i:num) ((v:A^N)$(i:num)))
              ==> (!(x':A).
                       (P:num->A->bool) ((SUC:num->num) (n:num)) (x':A)
                       ==> (!(v':A^N).
                                ((!(i:num).
                                      (1 <= (i:num) /\
                                       (i:num) <=
                                       (dimindex:(N->bool)->num) (:N)) /\
                                      (i:num) <= (n:num)
                                      ==> (P:num->A->bool) (i:num)
                                          ((v':A^N)$(i:num))) /\
                                 (!(i:num).
                                      (1 <= (i:num) /\
                                       (i:num) <=
                                       (dimindex:(N->bool)->num) (:N)) /\
                                      (n:num) < (i:num)
                                      ==> (v':A^N)$(i:num) =
                                          (@(x:A). (F:bool)))) /\
                                (!(i:num).
                                     1 <= (i:num) /\
                                     (i:num) <=
                                     (dimindex:(N->bool)->num) (:N)
                                     ==> (if 
                                         (i:num) =
                                         (SUC:num->num) (n:num)
                                          then 
                                         (a:A)
                                          else 
                                         (v:A^N)$(i:num)) =
                                         (if 
                                         (i:num) =
                                         (SUC:num->num) (n:num)
                                          then 
                                         (x':A)
                                          else 
                                         (v':A^N)$(i:num)))
                                ==> (a:A) = (x':A) /\
                                    (!(i:num).
                                         1 <= (i:num) /\
                                         (i:num) <=
                                         (dimindex:(N->bool)->num) (:N)
                                         ==> 
                                         (v:A^N)$(i:num) =
                                         (v':A^N)$(i:num)))) [59]
              proof
                assume !(i:num).
                           (1 <= (i:num) /\
                            (i:num) <= (dimindex:(N->bool)->num) (:N)) /\
                           (n:num) < (i:num)
                           ==> (v:A^N)$(i:num) = (@(x:A). (F:bool)) [60];
                assume !(i:num).
                           (1 <= (i:num) /\
                            (i:num) <= (dimindex:(N->bool)->num) (:N)) /\
                           (i:num) <= (n:num)
                           ==> (P:num->A->bool) (i:num)
                               ((v:A^N)$(i:num)) [61];
                !(b:A).
                    (P:num->A->bool) ((SUC:num->num) (n:num)) (b:A)
                    ==> (!(v':A^N).
                             ((!(i:num).
                                   (1 <= (i:num) /\
                                    (i:num) <=
                                    (dimindex:(N->bool)->num) (:N)) /\
                                   (i:num) <= (n:num)
                                   ==> (P:num->A->bool) (i:num)
                                       ((v':A^N)$(i:num))) /\
                              (!(i:num).
                                   (1 <= (i:num) /\
                                    (i:num) <=
                                    (dimindex:(N->bool)->num) (:N)) /\
                                   (n:num) < (i:num)
                                   ==> (v':A^N)$(i:num) =
                                       (@(x:A). (F:bool)))) /\
                             (!(i:num).
                                  1 <= (i:num) /\
                                  (i:num) <=
                                  (dimindex:(N->bool)->num) (:N)
                                  ==> (if (i:num) =
                                          (SUC:num->num) (n:num)
                                       then (a:A)
                                       else (v:A^N)$(i:num)) =
                                      (if (i:num) =
                                          (SUC:num->num) (n:num)
                                       then (b:A)
                                       else (v':A^N)$(i:num)))
                             ==> (a:A) = (b:A) /\
                                 (!(i:num).
                                      1 <= (i:num) /\
                                      (i:num) <=
                                      (dimindex:(N->bool)->num) (:N)
                                      ==> (v:A^N)$(i:num) =
                                          (v':A^N)$(i:num))) [62]
                proof
                  let b be A;
                  (P:num->A->bool) ((SUC:num->num) (n:num)) (b:A)
                  ==> (!(v':A^N).
                           ((!(i:num).
                                 (1 <= (i:num) /\
                                  (i:num) <=
                                  (dimindex:(N->bool)->num) (:N)) /\
                                 (i:num) <= (n:num)
                                 ==> (P:num->A->bool) (i:num)
                                     ((v':A^N)$(i:num))) /\
                            (!(i:num).
                                 (1 <= (i:num) /\
                                  (i:num) <=
                                  (dimindex:(N->bool)->num) (:N)) /\
                                 (n:num) < (i:num)
                                 ==> (v':A^N)$(i:num) =
                                     (@(x:A). (F:bool)))) /\
                           (!(i:num).
                                1 <= (i:num) /\
                                (i:num) <=
                                (dimindex:(N->bool)->num) (:N)
                                ==> (if (i:num) =
                                        (SUC:num->num) (n:num)
                                     then (a:A)
                                     else (v:A^N)$(i:num)) =
                                    (if (i:num) =
                                        (SUC:num->num) (n:num)
                                     then (b:A)
                                     else (v':A^N)$(i:num)))
                           ==> (a:A) = (b:A) /\
                               (!(i:num).
                                    1 <= (i:num) /\
                                    (i:num) <=
                                    (dimindex:(N->bool)->num) (:N)
                                    ==> (v:A^N)$(i:num) =
                                        (v':A^N)$(i:num))) [63]
                  proof
                    assume (P:num->A->bool) ((SUC:num->num) (n:num))
                           (b:A) [64];
                    !(w:A^N).
                        ((!(i:num).
                              (1 <= (i:num) /\
                               (i:num) <=
                               (dimindex:(N->bool)->num) (:N)) /\
                              (i:num) <= (n:num)
                              ==> (P:num->A->bool) (i:num)
                                  ((w:A^N)$(i:num))) /\
                         (!(i:num).
                              (1 <= (i:num) /\
                               (i:num) <=
                               (dimindex:(N->bool)->num) (:N)) /\
                              (n:num) < (i:num)
                              ==> (w:A^N)$(i:num) = (@(x:A). (F:bool)))) /\
                        (!(i:num).
                             1 <= (i:num) /\
                             (i:num) <= (dimindex:(N->bool)->num) (:N)
                             ==> (if (i:num) = (SUC:num->num) (n:num)
                                  then (a:A)
                                  else (v:A^N)$(i:num)) =
                                 (if (i:num) = (SUC:num->num) (n:num)
                                  then (b:A)
                                  else (w:A^N)$(i:num)))
                        ==> (a:A) = (b:A) /\
                            (!(i:num).
                                 1 <= (i:num) /\
                                 (i:num) <=
                                 (dimindex:(N->bool)->num) (:N)
                                 ==> (v:A^N)$(i:num) = (w:A^N)$(i:num)) [65]
                    proof
                      let w be A^N;
                      (!(i:num).
                           1 <= (i:num) /\
                           (i:num) <= (dimindex:(N->bool)->num) (:N)
                           ==> (if (i:num) = (SUC:num->num) (n:num)
                                then (a:A)
                                else (v:A^N)$(i:num)) =
                               (if (i:num) = (SUC:num->num) (n:num)
                                then (b:A)
                                else (w:A^N)$(i:num)))
                      ==> (!(i:num).
                               (1 <= (i:num) /\
                                (i:num) <=
                                (dimindex:(N->bool)->num) (:N)) /\
                               (n:num) < (i:num)
                               ==> (w:A^N)$(i:num) = (@(x:A). (F:bool)))
                      ==> (!(i:num).
                               (1 <= (i:num) /\
                                (i:num) <=
                                (dimindex:(N->bool)->num) (:N)) /\
                               (i:num) <= (n:num)
                               ==> (P:num->A->bool) (i:num)
                                   ((w:A^N)$(i:num)))
                      ==> (a:A) = (b:A) /\
                          (!(i:num).
                               1 <= (i:num) /\
                               (i:num) <=
                               (dimindex:(N->bool)->num) (:N)
                               ==> (v:A^N)$(i:num) = (w:A^N)$(i:num)) [66]
                      proof
                        assume !(i:num).
                                   1 <= (i:num) /\
                                   (i:num) <=
                                   (dimindex:(N->bool)->num) (:N)
                                   ==> (if (i:num) =
                                           (SUC:num->num) (n:num)
                                        then (a:A)
                                        else (v:A^N)$(i:num)) =
                                       (if (i:num) =
                                           (SUC:num->num) (n:num)
                                        then (b:A)
                                        else (w:A^N)$(i:num)) [67];
                        assume !(i:num).
                                   (1 <= (i:num) /\
                                    (i:num) <=
                                    (dimindex:(N->bool)->num) (:N)) /\
                                   (n:num) < (i:num)
                                   ==> (w:A^N)$(i:num) =
                                       (@(x:A). (F:bool)) [68];
                        assume !(i:num).
                                   (1 <= (i:num) /\
                                    (i:num) <=
                                    (dimindex:(N->bool)->num) (:N)) /\
                                   (i:num) <= (n:num)
                                   ==> (P:num->A->bool) (i:num)
                                       ((w:A^N)$(i:num)) [69];
                        (1 <= (SUC:num->num) (n:num) /\
                         (SUC:num->num) (n:num) <=
                         (dimindex:(N->bool)->num) (:N)
                         ==> {(x:A) | (P:num->A->bool)
                                      ((SUC:num->num) (n:num))
                                      (x:A)} HAS_SIZE
                             (m:num->num) ((SUC:num->num) (n:num)))
                        ==> ((1 <= (SUC:num->num) (n:num) /\
                              (SUC:num->num) (n:num) <=
                              (dimindex:(N->bool)->num) (:N)) /\
                             (SUC:num->num) (n:num) <= (n:num)
                             ==> (P:num->A->bool)
                                 ((SUC:num->num) (n:num))
                                 ((v:A^N)$(SUC:num->num) (n:num)))
                        ==> ((1 <= (SUC:num->num) (n:num) /\
                              (SUC:num->num) (n:num) <=
                              (dimindex:(N->bool)->num) (:N)) /\
                             (n:num) < (SUC:num->num) (n:num)
                             ==> (v:A^N)$(SUC:num->num) (n:num) =
                                 (@(x:A). (F:bool)))
                        ==> ((1 <= (SUC:num->num) (n:num) /\
                              (SUC:num->num) (n:num) <=
                              (dimindex:(N->bool)->num) (:N)) /\
                             (SUC:num->num) (n:num) <= (n:num)
                             ==> (P:num->A->bool)
                                 ((SUC:num->num) (n:num))
                                 ((w:A^N)$(SUC:num->num) (n:num)))
                        ==> ((1 <= (SUC:num->num) (n:num) /\
                              (SUC:num->num) (n:num) <=
                              (dimindex:(N->bool)->num) (:N)) /\
                             (n:num) < (SUC:num->num) (n:num)
                             ==> (w:A^N)$(SUC:num->num) (n:num) =
                                 (@(x:A). (F:bool)))
                        ==> (1 <= (SUC:num->num) (n:num) /\
                             (SUC:num->num) (n:num) <=
                             (dimindex:(N->bool)->num) (:N)
                             ==> (if (SUC:num->num) (n:num) =
                                     (SUC:num->num) (n:num)
                                  then (a:A)
                                  else (v:A^N)$(SUC:num->num) (n:num)) =
                                 (if (SUC:num->num) (n:num) =
                                     (SUC:num->num) (n:num)
                                  then (b:A)
                                  else (w:A^N)$(SUC:num->num) (n:num)))
                        ==> (a:A) = (b:A) [70]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [ARITH_RULE (parse_term "1 <= SUC n")]),10,12,57,64;
                        (a:A) = (b:A) [71]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "SUC n"))))),3,10,12,57,61,60,64,69,68,67,70;
                        !(i:num).
                            1 <= (i:num) /\
                            (i:num) <= (dimindex:(N->bool)->num) (:N)
                            ==> (v:A^N)$(i:num) = (w:A^N)$(i:num) [72]
                        proof
                          let i be num;
                          (i:num) <= (dimindex:(N->bool)->num) (:N)
                          ==> 1 <= (i:num)
                          ==> (v:A^N)$(i:num) = (w:A^N)$(i:num) [73]
                          proof
                            assume (i:num) <=
                                   (dimindex:(N->bool)->num) (:N) [74];
                            assume 1 <= (i:num) [75];
                            (n:num) < (i:num)
                            ==> {(x:A) | (P:num->A->bool) (i:num) (x:A)} HAS_SIZE
                                (m:num->num) (i:num)
                            ==> ((i:num) <= (n:num)
                                 ==> (P:num->A->bool) (i:num)
                                     ((v:A^N)$(i:num)))
                            ==> ((n:num) < (i:num)
                                 ==> (v:A^N)$(i:num) =
                                     (@(x:A). (F:bool)))
                            ==> ((i:num) <= (n:num)
                                 ==> (P:num->A->bool) (i:num)
                                     ((w:A^N)$(i:num)))
                            ==> ((n:num) < (i:num)
                                 ==> (w:A^N)$(i:num) =
                                     (@(x:A). (F:bool)))
                            ==> (if (i:num) = (SUC:num->num) (n:num)
                                 then (a:A)
                                 else (v:A^N)$(i:num)) =
                                (if (i:num) = (SUC:num->num) (n:num)
                                 then (b:A)
                                 else (w:A^N)$(i:num))
                            ==> (v:A^N)$(i:num) = (w:A^N)$(i:num) [76]
                            proof
                              assume (n:num) < (i:num) [77];
                              {(x:A) | (P:num->A->bool) (i:num) (x:A)} HAS_SIZE
                              (m:num->num) (i:num)
                              ==> (v:A^N)$(i:num) = (@(x:A). (F:bool))
                              ==> (w:A^N)$(i:num) = (@(x:A). (F:bool))
                              ==> (if (i:num) = (SUC:num->num) (n:num)
                                   then (a:A)
                                   else (v:A^N)$(i:num)) =
                                  (if (i:num) = (SUC:num->num) (n:num)
                                   then (b:A)
                                   else (w:A^N)$(i:num))
                              ==> (v:A^N)$(i:num) = (w:A^N)$(i:num) [78]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),10,12,57,64,75,74,77;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM NOT_LT]),10,12,57,64,75,74,77,78;
                            ~((n:num) < (i:num))
                            ==> {(x:A) | (P:num->A->bool) (i:num) (x:A)} HAS_SIZE
                                (m:num->num) (i:num)
                            ==> ((i:num) <= (n:num)
                                 ==> (P:num->A->bool) (i:num)
                                     ((v:A^N)$(i:num)))
                            ==> ((n:num) < (i:num)
                                 ==> (v:A^N)$(i:num) =
                                     (@(x:A). (F:bool)))
                            ==> ((i:num) <= (n:num)
                                 ==> (P:num->A->bool) (i:num)
                                     ((w:A^N)$(i:num)))
                            ==> ((n:num) < (i:num)
                                 ==> (w:A^N)$(i:num) =
                                     (@(x:A). (F:bool)))
                            ==> (if (i:num) = (SUC:num->num) (n:num)
                                 then (a:A)
                                 else (v:A^N)$(i:num)) =
                                (if (i:num) = (SUC:num->num) (n:num)
                                 then (b:A)
                                 else (w:A^N)$(i:num))
                            ==> (v:A^N)$(i:num) = (w:A^N)$(i:num) [79]
                            proof
                              assume ~((n:num) < (i:num)) [80];
                              {(x:A) | (P:num->A->bool) (i:num) (x:A)} HAS_SIZE
                              (m:num->num) (i:num)
                              ==> (P:num->A->bool) (i:num)
                                  ((v:A^N)$(i:num))
                              ==> (P:num->A->bool) (i:num)
                                  ((w:A^N)$(i:num))
                              ==> (if (i:num) = (SUC:num->num) (n:num)
                                   then (a:A)
                                   else (v:A^N)$(i:num)) =
                                  (if (i:num) = (SUC:num->num) (n:num)
                                   then (b:A)
                                   else (w:A^N)$(i:num))
                              ==> (v:A^N)$(i:num) = (w:A^N)$(i:num) [81]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (TRY ASM_ARITH_TAC),10,12,57,64,75,74,80;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM NOT_LT]),10,12,57,64,75,74,80,81;
                            {(x:A) | (P:num->A->bool) (i:num) (x:A)} HAS_SIZE
                            (m:num->num) (i:num)
                            ==> ((i:num) <= (n:num)
                                 ==> (P:num->A->bool) (i:num)
                                     ((v:A^N)$(i:num)))
                            ==> ((n:num) < (i:num)
                                 ==> (v:A^N)$(i:num) =
                                     (@(x:A). (F:bool)))
                            ==> ((i:num) <= (n:num)
                                 ==> (P:num->A->bool) (i:num)
                                     ((w:A^N)$(i:num)))
                            ==> ((n:num) < (i:num)
                                 ==> (w:A^N)$(i:num) =
                                     (@(x:A). (F:bool)))
                            ==> (if (i:num) = (SUC:num->num) (n:num)
                                 then (a:A)
                                 else (v:A^N)$(i:num)) =
                                (if (i:num) = (SUC:num->num) (n:num)
                                 then (b:A)
                                 else (w:A^N)$(i:num))
                            ==> (v:A^N)$(i:num) = (w:A^N)$(i:num) [82]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(n:num) < i")),10,12,57,64,75,74,76,79;
                            (1 <= (i:num) /\
                             (i:num) <= (dimindex:(N->bool)->num) (:N)
                             ==> {(x:A) | (P:num->A->bool) (i:num)
                                          (x:A)} HAS_SIZE
                                 (m:num->num) (i:num))
                            ==> ((1 <= (i:num) /\
                                  (i:num) <=
                                  (dimindex:(N->bool)->num) (:N)) /\
                                 (i:num) <= (n:num)
                                 ==> (P:num->A->bool) (i:num)
                                     ((v:A^N)$(i:num)))
                            ==> ((1 <= (i:num) /\
                                  (i:num) <=
                                  (dimindex:(N->bool)->num) (:N)) /\
                                 (n:num) < (i:num)
                                 ==> (v:A^N)$(i:num) =
                                     (@(x:A). (F:bool)))
                            ==> ((1 <= (i:num) /\
                                  (i:num) <=
                                  (dimindex:(N->bool)->num) (:N)) /\
                                 (i:num) <= (n:num)
                                 ==> (P:num->A->bool) (i:num)
                                     ((w:A^N)$(i:num)))
                            ==> ((1 <= (i:num) /\
                                  (i:num) <=
                                  (dimindex:(N->bool)->num) (:N)) /\
                                 (n:num) < (i:num)
                                 ==> (w:A^N)$(i:num) =
                                     (@(x:A). (F:bool)))
                            ==> (1 <= (i:num) /\
                                 (i:num) <=
                                 (dimindex:(N->bool)->num) (:N)
                                 ==> (if (i:num) =
                                         (SUC:num->num) (n:num)
                                      then (a:A)
                                      else (v:A^N)$(i:num)) =
                                     (if (i:num) =
                                         (SUC:num->num) (n:num)
                                      then (b:A)
                                      else (w:A^N)$(i:num)))
                            ==> (v:A^N)$(i:num) = (w:A^N)$(i:num) [83]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),10,12,57,64,75,74,82;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "i:num"))))),3,10,12,57,61,60,64,69,68,67,75,74,83;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),3,10,12,57,61,60,64,69,68,67,73;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,10,12,57,61,60,64,69,68,67,71,72;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),3,10,12,57,61,60,64,66;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "w:A^N")),3,10,12,57,61,60,64,65;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),3,10,12,57,61,60,63;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "b:A")),3,10,12,57,61,60,62;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),3,10,12,57,59;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "v:A^N")),3,10,12,57,58;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),3,10,12,56;
        !(x:A).
            (P:num->A->bool) ((SUC:num->num) (n:num)) (x:A)
            ==> (!(v:A^N).
                     (!(i:num).
                          (1 <= (i:num) /\
                           (i:num) <= (dimindex:(N->bool)->num) (:N)) /\
                          (i:num) <= (n:num)
                          ==> (P:num->A->bool) (i:num)
                              ((v:A^N)$(i:num))) /\
                     (!(i:num).
                          (1 <= (i:num) /\
                           (i:num) <= (dimindex:(N->bool)->num) (:N)) /\
                          (n:num) < (i:num)
                          ==> (v:A^N)$(i:num) = (@(x:A). (F:bool)))
                     ==> (!(x':A).
                              (P:num->A->bool) ((SUC:num->num) (n:num))
                              (x':A)
                              ==> (!(v':A^N).
                                    ((!(i:num).
                                    (1 <= (i:num) /\
                                    (i:num) <=
                                    (dimindex:(N->bool)->num) (:N)) /\
                                    (i:num) <= (n:num)
                                    ==> 
                                    (P:num->A->bool) (i:num)
                                    ((v':A^N)$(i:num))) /\
                                    (!(i:num).
                                    (1 <= (i:num) /\
                                    (i:num) <=
                                    (dimindex:(N->bool)->num) (:N)) /\
                                    (n:num) < (i:num)
                                    ==> 
                                    (v':A^N)$(i:num) =
                                    (@(x:A). (F:bool)))) /\
                                    (!(i:num).
                                    1 <= (i:num) /\
                                    (i:num) <=
                                    (dimindex:(N->bool)->num) (:N)
                                    ==> 
                                    (
                                    if 
                                   (i:num) = (SUC:num->num) (n:num)
                                    then 
                                   (x:A)
                                    else 
                                   (v:A^N)$(i:num)) =
                                    (
                                    if 
                                   (i:num) = (SUC:num->num) (n:num)
                                    then 
                                   (x':A)
                                    else 
                                   (v':A^N)$(i:num)))
                                    ==> 
                                    (x:A) = (x':A) /\
                                    (!(i:num).
                                    1 <= (i:num) /\
                                    (i:num) <=
                                    (dimindex:(N->bool)->num) (:N)
                                    ==> 
                                    (v:A^N)$(i:num) =
                                    (v':A^N)$(i:num))))) [84]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "a:A")),3,10,12,55;
        (((!) :(A->bool)->bool)
         (\(x :A).
          ((((==>) :bool->bool->bool)
            (((P :num->A->bool) ((SUC :num->num) (n :num))) (x :A)))
           (((!) :(A^N->bool)->bool)
            (\(v :A^N).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 (((!) :(num->bool)->bool)
                  (\(i :num).
                   ((((==>) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((<=) :num->num->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))) (i :num)))
                        ((((<=) :num->num->bool) (i :num))
                         ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                      ((((<=) :num->num->bool) (i :num)) (n :num))))
                    (((P :num->A->bool) (i :num))
                     (((($) :A^N->num->A) (v :A^N)) (i :num)))))))
                (((!) :(num->bool)->bool)
                 (\(i :num).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((<=) :num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))) (i :num)))
                       ((((<=) :num->num->bool) (i :num))
                        ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                     ((((<) :num->num->bool) (n :num)) (i :num))))
                   ((((=) :A->A->bool)
                     (((($) :A^N->num->A) (v :A^N)) (i :num)))
                    (((@) :(A->bool)->A) (\(x :A). (F :bool)))))))))
              (((!) :(A->bool)->bool)
               (\(x' :A).
                ((((==>) :bool->bool->bool)
                  (((P :num->A->bool) ((SUC :num->num) (n :num)))
                   (x' :A)))
                 (((!) :(A^N->bool)->bool)
                  (\(v' :A^N).
                   ((((==>) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         (((!) :(num->bool)->bool)
                          (\(i :num).
                           ((((==>) :bool->bool->bool)
                             ((((/\) :bool->bool->bool)
                               ((((/\) :bool->bool->bool)
                                 ((((<=) :num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (i :num)))
                                ((((<=) :num->num->bool) (i :num))
                                 ((dimindex :(N->bool)->num)
                                  (UNIV :N->bool)))))
                              ((((<=) :num->num->bool) (i :num))
                               (n :num))))
                            (((P :num->A->bool) (i :num))
                             (((($) :A^N->num->A) (v' :A^N)) (i :num)))))))
                        (((!) :(num->bool)->bool)
                         (\(i :num).
                          ((((==>) :bool->bool->bool)
                            ((((/\) :bool->bool->bool)
                              ((((/\) :bool->bool->bool)
                                ((((<=) :num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (i :num)))
                               ((((<=) :num->num->bool) (i :num))
                                ((dimindex :(N->bool)->num)
                                 (UNIV :N->bool)))))
                             ((((<) :num->num->bool) (n :num))
                              (i :num))))
                           ((((=) :A->A->bool)
                             (((($) :A^N->num->A) (v' :A^N)) (i :num)))
                            (((@) :(A->bool)->A) (\(x :A). (F :bool)))))))))
                      (((!) :(num->bool)->bool)
                       (\(i :num).
                        ((((==>) :bool->bool->bool)
                          ((((/\) :bool->bool->bool)
                            ((((<=) :num->num->bool)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num)))) (i :num)))
                           ((((<=) :num->num->bool) (i :num))
                            ((dimindex :(N->bool)->num)
                             (UNIV :N->bool)))))
                         ((((=) :A->A->bool)
                           (((($) :A^N->num->A)
                             (((lambda) :(num->A)->A^N)
                              (\(i :num).
                               ((((COND :bool->A->A->A)
                                  ((((=) :num->num->bool) (i :num))
                                   ((SUC :num->num) (n :num)))) (x :A))
                                (((($) :A^N->num->A) (v :A^N))
                                 (i :num)))))) (i :num)))
                          (((($) :A^N->num->A)
                            (((lambda) :(num->A)->A^N)
                             (\(i :num).
                              ((((COND :bool->A->A->A)
                                 ((((=) :num->num->bool) (i :num))
                                  ((SUC :num->num) (n :num)))) (x' :A))
                               (((($) :A^N->num->A) (v' :A^N))
                                (i :num)))))) (i :num))))))))
                    ((((/\) :bool->bool->bool)
                      ((((=) :A->A->bool) (x :A)) (x' :A)))
                     (((!) :(num->bool)->bool)
                      (\(i :num).
                       ((((==>) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((((<=) :num->num->bool)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))) (i :num)))
                          ((((<=) :num->num->bool) (i :num))
                           ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                        ((((=) :A->A->bool)
                          (((($) :A^N->num->A) (v :A^N)) (i :num)))
                         (((($) :A^N->num->A) (v' :A^N)) (i :num))))))))))))))))))) [85]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [LAMBDA_BETA]),3,10,12,84;
        (((!) :(A->bool)->bool)
         (\(x :A).
          ((((==>) :bool->bool->bool)
            (((P :num->A->bool) ((SUC :num->num) (n :num))) (x :A)))
           (((!) :(A^N->bool)->bool)
            (\(v :A^N).
             ((((==>) :bool->bool->bool)
               (((!) :(num->bool)->bool)
                (\(i :num).
                 ((((==>) :bool->bool->bool)
                   ((((<=) :num->num->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    (i :num)))
                  ((((==>) :bool->bool->bool)
                    ((((<=) :num->num->bool) (i :num))
                     ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                   ((((==>) :bool->bool->bool)
                     ((((<=) :num->num->bool) (i :num)) (n :num)))
                    (((P :num->A->bool) (i :num))
                     (((($) :A^N->num->A) (v :A^N)) (i :num)))))))))
              ((((==>) :bool->bool->bool)
                (((!) :(num->bool)->bool)
                 (\(i :num).
                  ((((==>) :bool->bool->bool)
                    ((((<=) :num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (i :num)))
                   ((((==>) :bool->bool->bool)
                     ((((<=) :num->num->bool) (i :num))
                      ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                    ((((==>) :bool->bool->bool)
                      ((((<) :num->num->bool) (n :num)) (i :num)))
                     ((((=) :A->A->bool)
                       (((($) :A^N->num->A) (v :A^N)) (i :num)))
                      (((@) :(A->bool)->A) (\(x :A). (F :bool))))))))))
               (((!) :(A->bool)->bool)
                (\(x' :A).
                 ((((==>) :bool->bool->bool)
                   (((P :num->A->bool) ((SUC :num->num) (n :num)))
                    (x' :A)))
                  (((!) :(A^N->bool)->bool)
                   (\(v' :A^N).
                    ((((==>) :bool->bool->bool)
                      (((!) :(num->bool)->bool)
                       (\(i :num).
                        ((((==>) :bool->bool->bool)
                          ((((<=) :num->num->bool)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))) (i :num)))
                         ((((==>) :bool->bool->bool)
                           ((((<=) :num->num->bool) (i :num))
                            ((dimindex :(N->bool)->num)
                             (UNIV :N->bool))))
                          ((((==>) :bool->bool->bool)
                            ((((<=) :num->num->bool) (i :num))
                             (n :num)))
                           (((P :num->A->bool) (i :num))
                            (((($) :A^N->num->A) (v' :A^N)) (i :num)))))))))
                     ((((==>) :bool->bool->bool)
                       (((!) :(num->bool)->bool)
                        (\(i :num).
                         ((((==>) :bool->bool->bool)
                           ((((<=) :num->num->bool)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))) (i :num)))
                          ((((==>) :bool->bool->bool)
                            ((((<=) :num->num->bool) (i :num))
                             ((dimindex :(N->bool)->num)
                              (UNIV :N->bool))))
                           ((((==>) :bool->bool->bool)
                             ((((<) :num->num->bool) (n :num))
                              (i :num)))
                            ((((=) :A->A->bool)
                              (((($) :A^N->num->A) (v' :A^N)) (i :num)))
                             (((@) :(A->bool)->A) (\(x :A). (F :bool))))))))))
                      ((((==>) :bool->bool->bool)
                        ((((=) :A^N->A^N->bool)
                          (((lambda) :(num->A)->A^N)
                           (\(i :num).
                            ((((COND :bool->A->A->A)
                               ((((=) :num->num->bool) (i :num))
                                ((SUC :num->num) (n :num)))) (x :A))
                             (((($) :A^N->num->A) (v :A^N)) (i :num))))))
                         (((lambda) :(num->A)->A^N)
                          (\(i :num).
                           ((((COND :bool->A->A->A)
                              ((((=) :num->num->bool) (i :num))
                               ((SUC :num->num) (n :num)))) (x' :A))
                            (((($) :A^N->num->A) (v' :A^N)) (i :num)))))))
                       ((((=) :A#A^N->A#A^N->bool)
                         ((((,) :A->A^N->A#A^N) (x :A)) (v :A^N)))
                        ((((,) :A->A^N->A#A^N) (x' :A)) (v' :A^N)))))))))))))))))) [86]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IMP_IMP; PAIR_EQ; CART_EQ]),3,10,12,85;
        (((!) :(A#A^N->bool)->bool)
         (\(x :A#A^N).
          (((!) :(A#A^N->bool)->bool)
           (\(y :A#A^N).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((IN) :A#A^N->(A#A^N->bool)->bool) (x :A#A^N))
                 ((GSPEC :(A#A^N->bool)->A#A^N->bool)
                  (\(v :A#A^N).
                   (((?) :(A->bool)->bool)
                    (\(x :A).
                     (((?) :(A^N->bool)->bool)
                      (\(v' :A^N).
                       ((((SETSPEC :A#A^N->bool->A#A^N->bool)
                          (v :A#A^N))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :A->(A->bool)->bool) (x :A))
                            ((GSPEC :(A->bool)->A->bool)
                             (\(v :A).
                              (((?) :(A->bool)->bool)
                               (\(x :A).
                                ((((SETSPEC :A->bool->A->bool) (v :A))
                                  (((P :num->A->bool)
                                    ((SUC :num->num) (n :num))) (x :A)))
                                 (x :A))))))))
                          ((((IN) :A^N->(A^N->bool)->bool) (v' :A^N))
                           ((GSPEC :(A^N->bool)->A^N->bool)
                            (\(v :A^N).
                             (((?) :(A^N->bool)->bool)
                              (\(v' :A^N).
                               ((((SETSPEC :A^N->bool->A^N->bool)
                                  (v :A^N))
                                 ((((/\) :bool->bool->bool)
                                   (((!) :(num->bool)->bool)
                                    (\(i :num).
                                     ((((==>) :bool->bool->bool)
                                       ((((/\) :bool->bool->bool)
                                         ((((<=) :num->num->bool)
                                           ((NUMERAL :num->num)
                                            ((BIT1 :num->num)
                                             (_0 :num)))) (i :num)))
                                        ((((/\) :bool->bool->bool)
                                          ((((<=) :num->num->bool)
                                            (i :num))
                                           ((dimindex :(N->bool)->num)
                                            (UNIV :N->bool))))
                                         ((((<=) :num->num->bool)
                                           (i :num)) (n :num)))))
                                      (((P :num->A->bool) (i :num))
                                       (((($) :A^N->num->A) (v' :A^N))
                                        (i :num)))))))
                                  (((!) :(num->bool)->bool)
                                   (\(i :num).
                                    ((((==>) :bool->bool->bool)
                                      ((((/\) :bool->bool->bool)
                                        ((((<=) :num->num->bool)
                                          ((NUMERAL :num->num)
                                           ((BIT1 :num->num) (_0 :num))))
                                         (i :num)))
                                       ((((/\) :bool->bool->bool)
                                         ((((<=) :num->num->bool)
                                           (i :num))
                                          ((dimindex :(N->bool)->num)
                                           (UNIV :N->bool))))
                                        ((((<) :num->num->bool)
                                          (n :num)) (i :num)))))
                                     ((((=) :A->A->bool)
                                       (((($) :A^N->num->A) (v' :A^N))
                                        (i :num)))
                                      (((@) :(A->bool)->A)
                                       (\(x :A). (F :bool)))))))))
                                (v' :A^N)))))))))
                        ((((,) :A->A^N->A#A^N) (x :A)) (v' :A^N)))))))))))
               ((((/\) :bool->bool->bool)
                 ((((IN) :A#A^N->(A#A^N->bool)->bool) (y :A#A^N))
                  ((GSPEC :(A#A^N->bool)->A#A^N->bool)
                   (\(v :A#A^N).
                    (((?) :(A->bool)->bool)
                     (\(x :A).
                      (((?) :(A^N->bool)->bool)
                       (\(v' :A^N).
                        ((((SETSPEC :A#A^N->bool->A#A^N->bool)
                           (v :A#A^N))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :A->(A->bool)->bool) (x :A))
                             ((GSPEC :(A->bool)->A->bool)
                              (\(v :A).
                               (((?) :(A->bool)->bool)
                                (\(x :A).
                                 ((((SETSPEC :A->bool->A->bool) (v :A))
                                   (((P :num->A->bool)
                                     ((SUC :num->num) (n :num)))
                                    (x :A))) (x :A))))))))
                           ((((IN) :A^N->(A^N->bool)->bool) (v' :A^N))
                            ((GSPEC :(A^N->bool)->A^N->bool)
                             (\(v :A^N).
                              (((?) :(A^N->bool)->bool)
                               (\(v' :A^N).
                                ((((SETSPEC :A^N->bool->A^N->bool)
                                   (v :A^N))
                                  ((((/\) :bool->bool->bool)
                                    (((!) :(num->bool)->bool)
                                     (\(i :num).
                                      ((((==>) :bool->bool->bool)
                                        ((((/\) :bool->bool->bool)
                                          ((((<=) :num->num->bool)
                                            ((NUMERAL :num->num)
                                             ((BIT1 :num->num)
                                              (_0 :num)))) (i :num)))
                                         ((((/\) :bool->bool->bool)
                                           ((((<=) :num->num->bool)
                                             (i :num))
                                            ((dimindex :(N->bool)->num)
                                             (UNIV :N->bool))))
                                          ((((<=) :num->num->bool)
                                            (i :num)) (n :num)))))
                                       (((P :num->A->bool) (i :num))
                                        (((($) :A^N->num->A) (v' :A^N))
                                         (i :num)))))))
                                   (((!) :(num->bool)->bool)
                                    (\(i :num).
                                     ((((==>) :bool->bool->bool)
                                       ((((/\) :bool->bool->bool)
                                         ((((<=) :num->num->bool)
                                           ((NUMERAL :num->num)
                                            ((BIT1 :num->num)
                                             (_0 :num)))) (i :num)))
                                        ((((/\) :bool->bool->bool)
                                          ((((<=) :num->num->bool)
                                            (i :num))
                                           ((dimindex :(N->bool)->num)
                                            (UNIV :N->bool))))
                                         ((((<) :num->num->bool)
                                           (n :num)) (i :num)))))
                                      ((((=) :A->A->bool)
                                        (((($) :A^N->num->A) (v' :A^N))
                                         (i :num)))
                                       (((@) :(A->bool)->A)
                                        (\(x :A). (F :bool)))))))))
                                 (v' :A^N)))))))))
                         ((((,) :A->A^N->A#A^N) (x :A)) (v' :A^N)))))))))))
                ((((=) :A^N->A^N->bool)
                  (((GABS :((A#A^N->A^N)->bool)->A#A^N->A^N)
                    (\(f :A#A^N->A^N).
                     (((!) :(A->bool)->bool)
                      (\(x :A).
                       (((!) :(A^N->bool)->bool)
                        (\(v :A^N).
                         (((GEQ :A^N->A^N->bool)
                           ((f :A#A^N->A^N)
                            ((((,) :A->A^N->A#A^N) (x :A)) (v :A^N))))
                          (((lambda) :(num->A)->A^N)
                           (\(i :num).
                            ((((COND :bool->A->A->A)
                               ((((=) :num->num->bool) (i :num))
                                ((SUC :num->num) (n :num)))) (x :A))
                             (((($) :A^N->num->A) (v :A^N)) (i :num))))))))))))
                   (x :A#A^N)))
                 (((GABS :((A#A^N->A^N)->bool)->A#A^N->A^N)
                   (\(f :A#A^N->A^N).
                    (((!) :(A->bool)->bool)
                     (\(x :A).
                      (((!) :(A^N->bool)->bool)
                       (\(v :A^N).
                        (((GEQ :A^N->A^N->bool)
                          ((f :A#A^N->A^N)
                           ((((,) :A->A^N->A#A^N) (x :A)) (v :A^N))))
                         (((lambda) :(num->A)->A^N)
                          (\(i :num).
                           ((((COND :bool->A->A->A)
                              ((((=) :num->num->bool) (i :num))
                               ((SUC :num->num) (n :num)))) (x :A))
                            (((($) :A^N->num->A) (v :A^N)) (i :num))))))))))))
                  (y :A#A^N))))))
             ((((=) :A#A^N->A#A^N->bool) (x :A#A^N)) (y :A#A^N))))))) [87]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC]),3,10,12,86;
        1 <= (SUC:num->num) (n:num) /\
        (SUC:num->num) (n:num) <= (dimindex:(N->bool)->num) (:N) [88]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_ARITH_TAC),10,12;
        {(x:A) | (P:num->A->bool) ((SUC:num->num) (n:num)) (x:A)} HAS_SIZE
        (m:num->num) ((SUC:num->num) (n:num)) [89]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),3,10,12,88;
        (n:num) <= (dimindex:(N->bool)->num) (:N) [90]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_ARITH_TAC),3,12;
        {(v':A^N) | (!(i:num).
                         1 <= (i:num) /\
                         (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                         (i:num) <= (n:num)
                         ==> (P:num->A->bool) (i:num)
                             ((v':A^N)$(i:num))) /\
                    (!(i:num).
                         1 <= (i:num) /\
                         (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                         (n:num) < (i:num)
                         ==> (v':A^N)$(i:num) = (@(x:A). (F:bool)))} HAS_SIZE
        (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
        (m:num->num) [91]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),3,10,12,90;
        {(x:A) | (P:num->A->bool) ((SUC:num->num) (n:num)) (x:A)} HAS_SIZE
        (m:num->num) ((SUC:num->num) (n:num)) /\
        {(v':A^N) | (!(i:num).
                         1 <= (i:num) /\
                         (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                         (i:num) <= (n:num)
                         ==> (P:num->A->bool) (i:num)
                             ((v':A^N)$(i:num))) /\
                    (!(i:num).
                         1 <= (i:num) /\
                         (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                         (n:num) < (i:num)
                         ==> (v':A^N)$(i:num) = (@(x:A). (F:bool)))} HAS_SIZE
        (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
        (m:num->num) [92]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),3,10,12,89,91;
        {(x:A),(v':A^N) | (x:A) IN
                          {(x:A) | (P:num->A->bool)
                                   ((SUC:num->num) (n:num))
                                   (x:A)} /\
                          (v':A^N) IN
                          {(v':A^N) | 
                          (!(i:num).
                               1 <= (i:num) /\
                               (i:num) <=
                               (dimindex:(N->bool)->num) (:N) /\
                               (i:num) <= (n:num)
                               ==> (P:num->A->bool) (i:num)
                                   ((v':A^N)$(i:num))) /\
                          (!(i:num).
                               1 <= (i:num) /\
                               (i:num) <=
                               (dimindex:(N->bool)->num) (:N) /\
                               (n:num) < (i:num)
                               ==> (v':A^N)$(i:num) =
                                   (@(x:A). (F:bool)))}} HAS_SIZE
        (m:num->num) ((SUC:num->num) (n:num)) *
        (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
        (m:num->num) [93]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC HAS_SIZE_PRODUCT),3,10,12,92;
        {(x:A),(v':A^N) | (x:A) IN
                          {(x:A) | (P:num->A->bool)
                                   ((SUC:num->num) (n:num))
                                   (x:A)} /\
                          (v':A^N) IN
                          {(v':A^N) | 
                          (!(i:num).
                               1 <= (i:num) /\
                               (i:num) <=
                               (dimindex:(N->bool)->num) (:N) /\
                               (i:num) <= (n:num)
                               ==> (P:num->A->bool) (i:num)
                                   ((v':A^N)$(i:num))) /\
                          (!(i:num).
                               1 <= (i:num) /\
                               (i:num) <=
                               (dimindex:(N->bool)->num) (:N) /\
                               (n:num) < (i:num)
                               ==> (v':A^N)$(i:num) =
                                   (@(x:A). (F:bool)))}} HAS_SIZE
        (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
        (m:num->num) *
        (m:num->num) ((SUC:num->num) (n:num)) [94]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [MULT_SYM]),3,10,12,93;
        {(x:A),(v':A^N) | (x:A) IN
                          {(x:A) | (P:num->A->bool)
                                   ((SUC:num->num) (n:num))
                                   (x:A)} /\
                          (v':A^N) IN
                          {(v':A^N) | 
                          (!(i:num).
                               1 <= (i:num) /\
                               (i:num) <=
                               (dimindex:(N->bool)->num) (:N) /\
                               (i:num) <= (n:num)
                               ==> (P:num->A->bool) (i:num)
                                   ((v':A^N)$(i:num))) /\
                          (!(i:num).
                               1 <= (i:num) /\
                               (i:num) <=
                               (dimindex:(N->bool)->num) (:N) /\
                               (n:num) < (i:num)
                               ==> (v':A^N)$(i:num) =
                                   (@(x:A). (F:bool)))}} HAS_SIZE
        (if 1 <= (SUC:num->num) (n:num)
         then (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
              (m:num->num) *
              (m:num->num) ((SUC:num->num) (n:num))
         else (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
              (m:num->num)) [95]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "1 <= SUC n")]),3,10,12,94;
        ((((/\) :bool->bool->bool)
          (((!) :(A#A^N->bool)->bool)
           (\(x :A#A^N).
            (((!) :(A#A^N->bool)->bool)
             (\(y :A#A^N).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((IN) :A#A^N->(A#A^N->bool)->bool) (x :A#A^N))
                   ((GSPEC :(A#A^N->bool)->A#A^N->bool)
                    (\(v :A#A^N).
                     (((?) :(A->bool)->bool)
                      (\(x :A).
                       (((?) :(A^N->bool)->bool)
                        (\(v' :A^N).
                         ((((SETSPEC :A#A^N->bool->A#A^N->bool)
                            (v :A#A^N))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :A->(A->bool)->bool) (x :A))
                              ((GSPEC :(A->bool)->A->bool)
                               (\(v :A).
                                (((?) :(A->bool)->bool)
                                 (\(x :A).
                                  ((((SETSPEC :A->bool->A->bool)
                                     (v :A))
                                    (((P :num->A->bool)
                                      ((SUC :num->num) (n :num)))
                                     (x :A))) (x :A))))))))
                            ((((IN) :A^N->(A^N->bool)->bool) (v' :A^N))
                             ((GSPEC :(A^N->bool)->A^N->bool)
                              (\(v :A^N).
                               (((?) :(A^N->bool)->bool)
                                (\(v' :A^N).
                                 ((((SETSPEC :A^N->bool->A^N->bool)
                                    (v :A^N))
                                   ((((/\) :bool->bool->bool)
                                     (((!) :(num->bool)->bool)
                                      (\(i :num).
                                       ((((==>) :bool->bool->bool)
                                         ((((/\) :bool->bool->bool)
                                           ((((<=) :num->num->bool)
                                             ((NUMERAL :num->num)
                                              ((BIT1 :num->num)
                                               (_0 :num)))) (i :num)))
                                          ((((/\) :bool->bool->bool)
                                            ((((<=) :num->num->bool)
                                              (i :num))
                                             ((dimindex :(N->bool)->num)
                                              (UNIV :N->bool))))
                                           ((((<=) :num->num->bool)
                                             (i :num)) (n :num)))))
                                        (((P :num->A->bool) (i :num))
                                         (((($) :A^N->num->A)
                                           (v' :A^N)) (i :num)))))))
                                    (((!) :(num->bool)->bool)
                                     (\(i :num).
                                      ((((==>) :bool->bool->bool)
                                        ((((/\) :bool->bool->bool)
                                          ((((<=) :num->num->bool)
                                            ((NUMERAL :num->num)
                                             ((BIT1 :num->num)
                                              (_0 :num)))) (i :num)))
                                         ((((/\) :bool->bool->bool)
                                           ((((<=) :num->num->bool)
                                             (i :num))
                                            ((dimindex :(N->bool)->num)
                                             (UNIV :N->bool))))
                                          ((((<) :num->num->bool)
                                            (n :num)) (i :num)))))
                                       ((((=) :A->A->bool)
                                         (((($) :A^N->num->A)
                                           (v' :A^N)) (i :num)))
                                        (((@) :(A->bool)->A)
                                         (\(x :A). (F :bool)))))))))
                                  (v' :A^N)))))))))
                          ((((,) :A->A^N->A#A^N) (x :A)) (v' :A^N)))))))))))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :A#A^N->(A#A^N->bool)->bool) (y :A#A^N))
                    ((GSPEC :(A#A^N->bool)->A#A^N->bool)
                     (\(v :A#A^N).
                      (((?) :(A->bool)->bool)
                       (\(x :A).
                        (((?) :(A^N->bool)->bool)
                         (\(v' :A^N).
                          ((((SETSPEC :A#A^N->bool->A#A^N->bool)
                             (v :A#A^N))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :A->(A->bool)->bool) (x :A))
                               ((GSPEC :(A->bool)->A->bool)
                                (\(v :A).
                                 (((?) :(A->bool)->bool)
                                  (\(x :A).
                                   ((((SETSPEC :A->bool->A->bool)
                                      (v :A))
                                     (((P :num->A->bool)
                                       ((SUC :num->num) (n :num)))
                                      (x :A))) (x :A))))))))
                             ((((IN) :A^N->(A^N->bool)->bool)
                               (v' :A^N))
                              ((GSPEC :(A^N->bool)->A^N->bool)
                               (\(v :A^N).
                                (((?) :(A^N->bool)->bool)
                                 (\(v' :A^N).
                                  ((((SETSPEC :A^N->bool->A^N->bool)
                                     (v :A^N))
                                    ((((/\) :bool->bool->bool)
                                      (((!) :(num->bool)->bool)
                                       (\(i :num).
                                        ((((==>) :bool->bool->bool)
                                          ((((/\) :bool->bool->bool)
                                            ((((<=) :num->num->bool)
                                              ((NUMERAL :num->num)
                                               ((BIT1 :num->num)
                                                (_0 :num)))) (i :num)))
                                           ((((/\) :bool->bool->bool)
                                             ((((<=) :num->num->bool)
                                               (i :num))
                                              ((dimindex :(N->bool)->num)
                                               (UNIV :N->bool))))
                                            ((((<=) :num->num->bool)
                                              (i :num)) (n :num)))))
                                         (((P :num->A->bool) (i :num))
                                          (((($) :A^N->num->A)
                                            (v' :A^N)) (i :num)))))))
                                     (((!) :(num->bool)->bool)
                                      (\(i :num).
                                       ((((==>) :bool->bool->bool)
                                         ((((/\) :bool->bool->bool)
                                           ((((<=) :num->num->bool)
                                             ((NUMERAL :num->num)
                                              ((BIT1 :num->num)
                                               (_0 :num)))) (i :num)))
                                          ((((/\) :bool->bool->bool)
                                            ((((<=) :num->num->bool)
                                              (i :num))
                                             ((dimindex :(N->bool)->num)
                                              (UNIV :N->bool))))
                                           ((((<) :num->num->bool)
                                             (n :num)) (i :num)))))
                                        ((((=) :A->A->bool)
                                          (((($) :A^N->num->A)
                                            (v' :A^N)) (i :num)))
                                         (((@) :(A->bool)->A)
                                          (\(x :A). (F :bool)))))))))
                                   (v' :A^N)))))))))
                           ((((,) :A->A^N->A#A^N) (x :A)) (v' :A^N)))))))))))
                  ((((=) :A^N->A^N->bool)
                    (((GABS :((A#A^N->A^N)->bool)->A#A^N->A^N)
                      (\(f :A#A^N->A^N).
                       (((!) :(A->bool)->bool)
                        (\(x :A).
                         (((!) :(A^N->bool)->bool)
                          (\(v :A^N).
                           (((GEQ :A^N->A^N->bool)
                             ((f :A#A^N->A^N)
                              ((((,) :A->A^N->A#A^N) (x :A)) (v :A^N))))
                            (((lambda) :(num->A)->A^N)
                             (\(i :num).
                              ((((COND :bool->A->A->A)
                                 ((((=) :num->num->bool) (i :num))
                                  ((SUC :num->num) (n :num)))) (x :A))
                               (((($) :A^N->num->A) (v :A^N)) (i :num))))))))))))
                     (x :A#A^N)))
                   (((GABS :((A#A^N->A^N)->bool)->A#A^N->A^N)
                     (\(f :A#A^N->A^N).
                      (((!) :(A->bool)->bool)
                       (\(x :A).
                        (((!) :(A^N->bool)->bool)
                         (\(v :A^N).
                          (((GEQ :A^N->A^N->bool)
                            ((f :A#A^N->A^N)
                             ((((,) :A->A^N->A#A^N) (x :A)) (v :A^N))))
                           (((lambda) :(num->A)->A^N)
                            (\(i :num).
                             ((((COND :bool->A->A->A)
                                ((((=) :num->num->bool) (i :num))
                                 ((SUC :num->num) (n :num)))) (x :A))
                              (((($) :A^N->num->A) (v :A^N)) (i :num))))))))))))
                    (y :A#A^N))))))
               ((((=) :A#A^N->A#A^N->bool) (x :A#A^N)) (y :A#A^N))))))))
         ((((HAS_SIZE) :(A#A^N->bool)->num->bool)
           ((GSPEC :(A#A^N->bool)->A#A^N->bool)
            (\(v :A#A^N).
             (((?) :(A->bool)->bool)
              (\(x :A).
               (((?) :(A^N->bool)->bool)
                (\(v' :A^N).
                 ((((SETSPEC :A#A^N->bool->A#A^N->bool) (v :A#A^N))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :A->(A->bool)->bool) (x :A))
                      ((GSPEC :(A->bool)->A->bool)
                       (\(v :A).
                        (((?) :(A->bool)->bool)
                         (\(x :A).
                          ((((SETSPEC :A->bool->A->bool) (v :A))
                            (((P :num->A->bool)
                              ((SUC :num->num) (n :num))) (x :A)))
                           (x :A))))))))
                    ((((IN) :A^N->(A^N->bool)->bool) (v' :A^N))
                     ((GSPEC :(A^N->bool)->A^N->bool)
                      (\(v :A^N).
                       (((?) :(A^N->bool)->bool)
                        (\(v' :A^N).
                         ((((SETSPEC :A^N->bool->A^N->bool) (v :A^N))
                           ((((/\) :bool->bool->bool)
                             (((!) :(num->bool)->bool)
                              (\(i :num).
                               ((((==>) :bool->bool->bool)
                                 ((((/\) :bool->bool->bool)
                                   ((((<=) :num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))
                                    (i :num)))
                                  ((((/\) :bool->bool->bool)
                                    ((((<=) :num->num->bool) (i :num))
                                     ((dimindex :(N->bool)->num)
                                      (UNIV :N->bool))))
                                   ((((<=) :num->num->bool) (i :num))
                                    (n :num)))))
                                (((P :num->A->bool) (i :num))
                                 (((($) :A^N->num->A) (v' :A^N))
                                  (i :num)))))))
                            (((!) :(num->bool)->bool)
                             (\(i :num).
                              ((((==>) :bool->bool->bool)
                                ((((/\) :bool->bool->bool)
                                  ((((<=) :num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (i :num)))
                                 ((((/\) :bool->bool->bool)
                                   ((((<=) :num->num->bool) (i :num))
                                    ((dimindex :(N->bool)->num)
                                     (UNIV :N->bool))))
                                  ((((<) :num->num->bool) (n :num))
                                   (i :num)))))
                               ((((=) :A->A->bool)
                                 (((($) :A^N->num->A) (v' :A^N))
                                  (i :num)))
                                (((@) :(A->bool)->A)
                                 (\(x :A). (F :bool))))))))) (v' :A^N)))))))))
                  ((((,) :A->A^N->A#A^N) (x :A)) (v' :A^N))))))))))
          ((((COND :bool->num->num->num)
             ((((<=) :num->num->bool)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              ((SUC :num->num) (n :num))))
            ((((*) :num->num->num)
              (((nproduct :(num->bool)->(num->num)->num)
                ((((..) :num->num->num->bool)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                 (n :num))) (m :num->num)))
             ((m :num->num) ((SUC :num->num) (n :num)))))
           (((nproduct :(num->bool)->(num->num)->num)
             ((((..) :num->num->num->bool)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              (n :num))) (m :num->num))))) [96]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),3,10,12,87,95;
        (IMAGE:(A#A^N->A^N)->(A#A^N->bool)->A^N->bool)
        (\((x:A),(v:A^N)).
             lambda (i:num).
                 if (i:num) = (SUC:num->num) (n:num)
                 then (x:A)
                 else (v:A^N)$(i:num))
        {(x:A),(v':A^N) | (x:A) IN
                          {(x:A) | (P:num->A->bool)
                                   ((SUC:num->num) (n:num))
                                   (x:A)} /\
                          (v':A^N) IN
                          {(v':A^N) | 
                          (!(i:num).
                               1 <= (i:num) /\
                               (i:num) <=
                               (dimindex:(N->bool)->num) (:N) /\
                               (i:num) <= (n:num)
                               ==> (P:num->A->bool) (i:num)
                                   ((v':A^N)$(i:num))) /\
                          (!(i:num).
                               1 <= (i:num) /\
                               (i:num) <=
                               (dimindex:(N->bool)->num) (:N) /\
                               (n:num) < (i:num)
                               ==> (v':A^N)$(i:num) =
                                   (@(x:A). (F:bool)))}} HAS_SIZE
        (if 1 <= (SUC:num->num) (n:num)
         then (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
              (m:num->num) *
              (m:num->num) ((SUC:num->num) (n:num))
         else (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
              (m:num->num)) [97]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC HAS_SIZE_IMAGE_INJ),3,10,12,96;
        ((((/\) :bool->bool->bool)
          ((((=) :(A^N->bool)->(A^N->bool)->bool)
            (((IMAGE :(A#A^N->A^N)->(A#A^N->bool)->A^N->bool)
              ((GABS :((A#A^N->A^N)->bool)->A#A^N->A^N)
               (\(f :A#A^N->A^N).
                (((!) :(A->bool)->bool)
                 (\(x :A).
                  (((!) :(A^N->bool)->bool)
                   (\(v :A^N).
                    (((GEQ :A^N->A^N->bool)
                      ((f :A#A^N->A^N)
                       ((((,) :A->A^N->A#A^N) (x :A)) (v :A^N))))
                     (((lambda) :(num->A)->A^N)
                      (\(i :num).
                       ((((COND :bool->A->A->A)
                          ((((=) :num->num->bool) (i :num))
                           ((SUC :num->num) (n :num)))) (x :A))
                        (((($) :A^N->num->A) (v :A^N)) (i :num)))))))))))))
             ((GSPEC :(A#A^N->bool)->A#A^N->bool)
              (\(v :A#A^N).
               (((?) :(A->bool)->bool)
                (\(x :A).
                 (((?) :(A^N->bool)->bool)
                  (\(v' :A^N).
                   ((((SETSPEC :A#A^N->bool->A#A^N->bool) (v :A#A^N))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :A->(A->bool)->bool) (x :A))
                        ((GSPEC :(A->bool)->A->bool)
                         (\(v :A).
                          (((?) :(A->bool)->bool)
                           (\(x :A).
                            ((((SETSPEC :A->bool->A->bool) (v :A))
                              (((P :num->A->bool)
                                ((SUC :num->num) (n :num))) (x :A)))
                             (x :A))))))))
                      ((((IN) :A^N->(A^N->bool)->bool) (v' :A^N))
                       ((GSPEC :(A^N->bool)->A^N->bool)
                        (\(v :A^N).
                         (((?) :(A^N->bool)->bool)
                          (\(v' :A^N).
                           ((((SETSPEC :A^N->bool->A^N->bool) (v :A^N))
                             ((((/\) :bool->bool->bool)
                               (((!) :(num->bool)->bool)
                                (\(i :num).
                                 ((((==>) :bool->bool->bool)
                                   ((((/\) :bool->bool->bool)
                                     ((((<=) :num->num->bool)
                                       ((NUMERAL :num->num)
                                        ((BIT1 :num->num) (_0 :num))))
                                      (i :num)))
                                    ((((/\) :bool->bool->bool)
                                      ((((<=) :num->num->bool)
                                        (i :num))
                                       ((dimindex :(N->bool)->num)
                                        (UNIV :N->bool))))
                                     ((((<=) :num->num->bool) (i :num))
                                      (n :num)))))
                                  (((P :num->A->bool) (i :num))
                                   (((($) :A^N->num->A) (v' :A^N))
                                    (i :num)))))))
                              (((!) :(num->bool)->bool)
                               (\(i :num).
                                ((((==>) :bool->bool->bool)
                                  ((((/\) :bool->bool->bool)
                                    ((((<=) :num->num->bool)
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))
                                     (i :num)))
                                   ((((/\) :bool->bool->bool)
                                     ((((<=) :num->num->bool) (i :num))
                                      ((dimindex :(N->bool)->num)
                                       (UNIV :N->bool))))
                                    ((((<) :num->num->bool) (n :num))
                                     (i :num)))))
                                 ((((=) :A->A->bool)
                                   (((($) :A^N->num->A) (v' :A^N))
                                    (i :num)))
                                  (((@) :(A->bool)->A)
                                   (\(x :A). (F :bool)))))))))
                            (v' :A^N)))))))))
                    ((((,) :A->A^N->A#A^N) (x :A)) (v' :A^N)))))))))))
           ((GSPEC :(A^N->bool)->A^N->bool)
            (\(v :A^N).
             (((?) :(A^N->bool)->bool)
              (\(v' :A^N).
               ((((SETSPEC :A^N->bool->A^N->bool) (v :A^N))
                 ((((/\) :bool->bool->bool)
                   (((!) :(num->bool)->bool)
                    (\(i :num).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((<=) :num->num->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))) (i :num)))
                        ((((/\) :bool->bool->bool)
                          ((((<=) :num->num->bool) (i :num))
                           ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                         ((((<=) :num->num->bool) (i :num))
                          ((SUC :num->num) (n :num))))))
                      (((P :num->A->bool) (i :num))
                       (((($) :A^N->num->A) (v' :A^N)) (i :num)))))))
                  (((!) :(num->bool)->bool)
                   (\(i :num).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((<=) :num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))) (i :num)))
                       ((((/\) :bool->bool->bool)
                         ((((<=) :num->num->bool) (i :num))
                          ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                        ((((<) :num->num->bool)
                          ((SUC :num->num) (n :num))) (i :num)))))
                     ((((=) :A->A->bool)
                       (((($) :A^N->num->A) (v' :A^N)) (i :num)))
                      (((@) :(A->bool)->A) (\(x :A). (F :bool)))))))))
                (v' :A^N))))))))
         ((((HAS_SIZE) :(A^N->bool)->num->bool)
           (((IMAGE :(A#A^N->A^N)->(A#A^N->bool)->A^N->bool)
             ((GABS :((A#A^N->A^N)->bool)->A#A^N->A^N)
              (\(f :A#A^N->A^N).
               (((!) :(A->bool)->bool)
                (\(x :A).
                 (((!) :(A^N->bool)->bool)
                  (\(v :A^N).
                   (((GEQ :A^N->A^N->bool)
                     ((f :A#A^N->A^N)
                      ((((,) :A->A^N->A#A^N) (x :A)) (v :A^N))))
                    (((lambda) :(num->A)->A^N)
                     (\(i :num).
                      ((((COND :bool->A->A->A)
                         ((((=) :num->num->bool) (i :num))
                          ((SUC :num->num) (n :num)))) (x :A))
                       (((($) :A^N->num->A) (v :A^N)) (i :num)))))))))))))
            ((GSPEC :(A#A^N->bool)->A#A^N->bool)
             (\(v :A#A^N).
              (((?) :(A->bool)->bool)
               (\(x :A).
                (((?) :(A^N->bool)->bool)
                 (\(v' :A^N).
                  ((((SETSPEC :A#A^N->bool->A#A^N->bool) (v :A#A^N))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :A->(A->bool)->bool) (x :A))
                       ((GSPEC :(A->bool)->A->bool)
                        (\(v :A).
                         (((?) :(A->bool)->bool)
                          (\(x :A).
                           ((((SETSPEC :A->bool->A->bool) (v :A))
                             (((P :num->A->bool)
                               ((SUC :num->num) (n :num))) (x :A)))
                            (x :A))))))))
                     ((((IN) :A^N->(A^N->bool)->bool) (v' :A^N))
                      ((GSPEC :(A^N->bool)->A^N->bool)
                       (\(v :A^N).
                        (((?) :(A^N->bool)->bool)
                         (\(v' :A^N).
                          ((((SETSPEC :A^N->bool->A^N->bool) (v :A^N))
                            ((((/\) :bool->bool->bool)
                              (((!) :(num->bool)->bool)
                               (\(i :num).
                                ((((==>) :bool->bool->bool)
                                  ((((/\) :bool->bool->bool)
                                    ((((<=) :num->num->bool)
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))
                                     (i :num)))
                                   ((((/\) :bool->bool->bool)
                                     ((((<=) :num->num->bool) (i :num))
                                      ((dimindex :(N->bool)->num)
                                       (UNIV :N->bool))))
                                    ((((<=) :num->num->bool) (i :num))
                                     (n :num)))))
                                 (((P :num->A->bool) (i :num))
                                  (((($) :A^N->num->A) (v' :A^N))
                                   (i :num)))))))
                             (((!) :(num->bool)->bool)
                              (\(i :num).
                               ((((==>) :bool->bool->bool)
                                 ((((/\) :bool->bool->bool)
                                   ((((<=) :num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))
                                    (i :num)))
                                  ((((/\) :bool->bool->bool)
                                    ((((<=) :num->num->bool) (i :num))
                                     ((dimindex :(N->bool)->num)
                                      (UNIV :N->bool))))
                                   ((((<) :num->num->bool) (n :num))
                                    (i :num)))))
                                ((((=) :A->A->bool)
                                  (((($) :A^N->num->A) (v' :A^N))
                                   (i :num)))
                                 (((@) :(A->bool)->A)
                                  (\(x :A). (F :bool)))))))))
                           (v' :A^N)))))))))
                   ((((,) :A->A^N->A#A^N) (x :A)) (v' :A^N)))))))))))
          ((((COND :bool->num->num->num)
             ((((<=) :num->num->bool)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              ((SUC :num->num) (n :num))))
            ((((*) :num->num->num)
              (((nproduct :(num->bool)->(num->num)->num)
                ((((..) :num->num->num->bool)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                 (n :num))) (m :num->num)))
             ((m :num->num) ((SUC :num->num) (n :num)))))
           (((nproduct :(num->bool)->(num->num)->num)
             ((((..) :num->num->num->bool)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              (n :num))) (m :num->num))))) [98]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),3,10,12,54,97;
        ?(t:A^N->bool).
            (t:A^N->bool) =
            {(v':A^N) | (!(i:num).
                             1 <= (i:num) /\
                             (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                             (i:num) <= (SUC:num->num) (n:num)
                             ==> (P:num->A->bool) (i:num)
                                 ((v':A^N)$(i:num))) /\
                        (!(i:num).
                             1 <= (i:num) /\
                             (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                             (SUC:num->num) (n:num) < (i:num)
                             ==> (v':A^N)$(i:num) = (@(x:A). (F:bool)))} /\
            (t:A^N->bool) HAS_SIZE
            (if 1 <= (SUC:num->num) (n:num)
             then (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
                  (m:num->num) *
                  (m:num->num) ((SUC:num->num) (n:num))
             else (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
                  (m:num->num)) [99]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "IMAGE (\\(x:A,v:A^N). (lambda i. if i = SUC n then x else v$i):A^N)\n          {x,v | x IN {x:A | P (SUC n) x} /\\\n                 v IN {v:A^N | (!i. 1 <= i /\\ i <= dimindex(:N) /\\ i <= n\n                                ==> P i (v$i)) /\\\n                           (!i. 1 <= i /\\ i <= dimindex (:N) /\\ n < i\n                                ==> v$i = (@x. F))}}")),3,10,12,98;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (MESON [] (parse_term "!t. t = s /\\ t HAS_SIZE n ==> s HAS_SIZE n"))),3,10,12,99;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NPRODUCT_CLAUSES_NUMSEG; ARITH_EQ]),3,10,11;
    !(n:num).
        (n:num) <= (dimindex:(N->bool)->num) (:N)
        ==> {(v':A^N) | (!(i:num).
                             1 <= (i:num) /\
                             (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                             (i:num) <= (n:num)
                             ==> 
                             (P:num->A->bool) (i:num)
                             ((v':A^N)$(i:num))) /\
                        (!(i:num).
                             1 <= (i:num) /\
                             (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                             (n:num) < (i:num)
                             ==> 
                             (v':A^N)$(i:num) = (@(x:A). (F:bool)))} HAS_SIZE
            (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
            (m:num->num) [100]
      by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),3,8,9;
    ((dimindex:(N->bool)->num) (:N) <= (dimindex:(N->bool)->num) (:N)
     ==> {(v':A^N) | (!(i:num).
                          1 <= (i:num) /\
                          (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                          (i:num) <= (dimindex:(N->bool)->num) (:N)
                          ==> (P:num->A->bool) (i:num)
                              ((v':A^N)$(i:num))) /\
                     (!(i:num).
                          1 <= (i:num) /\
                          (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                          (dimindex:(N->bool)->num) (:N) < (i:num)
                          ==> (v':A^N)$(i:num) = (@(x:A). (F:bool)))} HAS_SIZE
         (nproduct:(num->bool)->(num->num)->num)
         (1..(dimindex:(N->bool)->num) (:N))
         (m:num->num))
    ==> {(v':A^N) | !(i:num).
                        1 <= (i:num) /\
                        (i:num) <= (dimindex:(N->bool)->num) (:N)
                        ==> (P:num->A->bool) (i:num) ((v':A^N)$(i:num))} HAS_SIZE
        (nproduct:(num->bool)->(num->num)->num)
        (1..(dimindex:(N->bool)->num) (:N))
        (m:num->num) [101]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LE_REFL; LET_ANTISYM]),3;
  qed by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term
     "!n. n <= dimindex(:N)\n        ==> {v:A^N | (!i. 1 <= i /\\ i <= dimindex(:N) /\\ i <= n\n                          ==> P i (v$i)) /\\\n                     (!i. 1 <= i /\\ i <= dimindex(:N) /\\ n < i\n                          ==> v$i = @x. F)}\n            HAS_SIZE nproduct(1..n) m")
  ((o) MP_TAC (SPEC (parse_term "dimindex(:N)")))),3,100,101;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz}));;

let CARD_CART = Miz3_inline.prove
 (`!P. (!i. 1 <= i /\ i <= dimindex(:N) ==> FINITE {x | P i x})
       ==> CARD {v:A^N | !i. 1 <= i /\ i <= dimindex(:N) ==> P i (v$i)} =
           nproduct (1..dimindex(:N)) (\i. CARD {x | P i x})`,
  ("@binding:Library/products.ml:333:4:CARD_CART:0", {miz|(((!) :((num->A->bool)->bool)->bool)
 (\(P :num->A->bool).
  ((((==>) :bool->bool->bool)
    (((!) :(num->bool)->bool)
     (\(i :num).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((<=) :num->num->bool)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
           (i :num)))
         ((((<=) :num->num->bool) (i :num))
          ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
       ((FINITE :(A->bool)->bool)
        ((GSPEC :(A->bool)->A->bool)
         (\(v :A).
          (((?) :(A->bool)->bool)
           (\(x :A).
            ((((SETSPEC :A->bool->A->bool) (v :A))
              (((P :num->A->bool) (i :num)) (x :A))) (x :A)))))))))))
   ((((=) :num->num->bool)
     ((CARD :(A^N->bool)->num)
      ((GSPEC :(A^N->bool)->A^N->bool)
       (\(v :A^N).
        (((?) :(A^N->bool)->bool)
         (\(v' :A^N).
          ((((SETSPEC :A^N->bool->A^N->bool) (v :A^N))
            (((!) :(num->bool)->bool)
             (\(i :num).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((<=) :num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   (i :num)))
                 ((((<=) :num->num->bool) (i :num))
                  ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
               (((P :num->A->bool) (i :num))
                (((($) :A^N->num->A) (v' :A^N)) (i :num)))))))
           (v' :A^N))))))))
    (((nproduct :(num->bool)->(num->num)->num)
      ((((..) :num->num->num->bool)
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
       ((dimindex :(N->bool)->num) (UNIV :N->bool))))
     (\(i :num).
      ((CARD :(A->bool)->num)
       ((GSPEC :(A->bool)->A->bool)
        (\(v :A).
         (((?) :(A->bool)->bool)
          (\(x :A).
           ((((SETSPEC :A->bool->A->bool) (v :A))
             (((P :num->A->bool) (i :num)) (x :A))) (x :A))))))))))))) [1]
proof
  let P be num->A->bool;
  assume !(i:num).
             1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
             ==> (FINITE:(A->bool)->bool)
                 {(x:A) | (P:num->A->bool) (i:num) (x:A)} [2];
  (((!) :(num->bool)->bool)
   (\(i :num).
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        ((((<=) :num->num->bool)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (i :num)))
       ((((<=) :num->num->bool) (i :num))
        ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
     ((((HAS_SIZE) :(A->bool)->num->bool)
       ((GSPEC :(A->bool)->A->bool)
        (\(v :A).
         (((?) :(A->bool)->bool)
          (\(x :A).
           ((((SETSPEC :A->bool->A->bool) (v :A))
             (((P :num->A->bool) (i :num)) (x :A))) (x :A)))))))
      ((\(i :num).
        ((CARD :(A->bool)->num)
         ((GSPEC :(A->bool)->A->bool)
          (\(v :A).
           (((?) :(A->bool)->bool)
            (\(x :A).
             ((((SETSPEC :A->bool->A->bool) (v :A))
               (((P :num->A->bool) (i :num)) (x :A))) (x :A))))))))
       (i :num)))))) [3]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [GSYM FINITE_HAS_SIZE])),2;
  {(v':A^N) | !(i:num).
                  1 <= (i:num) /\
                  (i:num) <= (dimindex:(N->bool)->num) (:N)
                  ==> (P:num->A->bool) (i:num) ((v':A^N)$(i:num))} HAS_SIZE
  (nproduct:(num->bool)->(num->num)->num)
  (1..(dimindex:(N->bool)->num) (:N))
  (\(i:num).
       (CARD:(A->bool)->num) {(x:A) | (P:num->A->bool) (i:num) (x:A)}) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC HAS_SIZE_CART),2,3;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (MESON [HAS_SIZE] (parse_term "s HAS_SIZE n ==> CARD s = n"))),2,4;
|miz}));;

let th = Miz3_inline.prove
   (`(!f g s.   (!x. x IN s ==> f(x) = g(x))
                ==> nproduct s (\i. f(i)) = nproduct s g) /\
     (!f g a b. (!i. a <= i /\ i <= b ==> f(i) = g(i))
                ==> nproduct(a..b) (\i. f(i)) = nproduct(a..b) g) /\
     (!f g p.   (!x. p x ==> f x = g x)
                ==> nproduct {y | p y} (\i. f(i)) = nproduct {y | p y} g)`,
    ("@binding:Library/products.ml:342:9:__miz3_local_14312:0", {miz|((((/\) :bool->bool->bool)
  (((!) :((?205219->num)->bool)->bool)
   (\(f :?205219->num).
    (((!) :((?205219->num)->bool)->bool)
     (\(g :?205219->num).
      (((!) :((?205219->bool)->bool)->bool)
       (\(s :?205219->bool).
        ((((==>) :bool->bool->bool)
          (((!) :(?205219->bool)->bool)
           (\(x :?205219).
            ((((==>) :bool->bool->bool)
              ((((IN) :?205219->(?205219->bool)->bool) (x :?205219))
               (s :?205219->bool)))
             ((((=) :num->num->bool) ((f :?205219->num) (x :?205219)))
              ((g :?205219->num) (x :?205219)))))))
         ((((=) :num->num->bool)
           (((nproduct :(?205219->bool)->(?205219->num)->num)
             (s :?205219->bool))
            (\(i :?205219). ((f :?205219->num) (i :?205219)))))
          (((nproduct :(?205219->bool)->(?205219->num)->num)
            (s :?205219->bool)) (g :?205219->num)))))))))))
 ((((/\) :bool->bool->bool)
   (((!) :((num->num)->bool)->bool)
    (\(f :num->num).
     (((!) :((num->num)->bool)->bool)
      (\(g :num->num).
       (((!) :(num->bool)->bool)
        (\(a :num).
         (((!) :(num->bool)->bool)
          (\(b :num).
           ((((==>) :bool->bool->bool)
             (((!) :(num->bool)->bool)
              (\(i :num).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((<=) :num->num->bool) (a :num)) (i :num)))
                  ((((<=) :num->num->bool) (i :num)) (b :num))))
                ((((=) :num->num->bool) ((f :num->num) (i :num)))
                 ((g :num->num) (i :num)))))))
            ((((=) :num->num->bool)
              (((nproduct :(num->bool)->(num->num)->num)
                ((((..) :num->num->num->bool) (a :num)) (b :num)))
               (\(i :num). ((f :num->num) (i :num)))))
             (((nproduct :(num->bool)->(num->num)->num)
               ((((..) :num->num->num->bool) (a :num)) (b :num)))
              (g :num->num)))))))))))))
  (((!) :((?205337->num)->bool)->bool)
   (\(f :?205337->num).
    (((!) :((?205337->num)->bool)->bool)
     (\(g :?205337->num).
      (((!) :((?205337->bool)->bool)->bool)
       (\(p :?205337->bool).
        ((((==>) :bool->bool->bool)
          (((!) :(?205337->bool)->bool)
           (\(x :?205337).
            ((((==>) :bool->bool->bool)
              ((p :?205337->bool) (x :?205337)))
             ((((=) :num->num->bool) ((f :?205337->num) (x :?205337)))
              ((g :?205337->num) (x :?205337)))))))
         ((((=) :num->num->bool)
           (((nproduct :(?205337->bool)->(?205337->num)->num)
             ((GSPEC :(?205337->bool)->?205337->bool)
              (\(v :?205337).
               (((?) :(?205337->bool)->bool)
                (\(y :?205337).
                 ((((SETSPEC :?205337->bool->?205337->bool)
                    (v :?205337)) ((p :?205337->bool) (y :?205337)))
                  (y :?205337)))))))
            (\(i :?205337). ((f :?205337->num) (i :?205337)))))
          (((nproduct :(?205337->bool)->(?205337->num)->num)
            ((GSPEC :(?205337->bool)->?205337->bool)
             (\(v :?205337).
              (((?) :(?205337->bool)->bool)
               (\(y :?205337).
                ((((SETSPEC :?205337->bool->?205337->bool)
                   (v :?205337)) ((p :?205337->bool) (y :?205337)))
                 (y :?205337))))))) (g :?205337->num)))))))))))) [1]
proof
  !(f:?205219->num) (g:?205219->num) (s:?205219->bool).
      (!(x:?205219).
           (x:?205219) IN (s:?205219->bool)
           ==> (f:?205219->num) (x:?205219) =
               (g:?205219->num) (x:?205219))
      ==> (nproduct:(?205219->bool)->(?205219->num)->num)
          (s:?205219->bool)
          (\(i:?205219). (f:?205219->num) (i:?205219)) =
          (nproduct:(?205219->bool)->(?205219->num)->num)
          (s:?205219->bool)
          (g:?205219->num) [2]
  proof
    let f g be ?205219->num;
    let s be ?205219->bool;
    assume !(x:?205219).
               (x:?205219) IN (s:?205219->bool)
               ==> (f:?205219->num) (x:?205219) =
                   (g:?205219->num) (x:?205219) [3];
    !(x:?205219).
        (x:?205219) IN (s:?205219->bool)
        ==> (\(i:?205219). (f:?205219->num) (i:?205219)) (x:?205219) =
            (g:?205219->num) (x:?205219) [4]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [IN_ELIM_THM; IN_NUMSEG])),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC NPRODUCT_EQ),3,4;
  !(f:num->num) (g:num->num) (a:num) (b:num).
      (!(i:num).
           (a:num) <= (i:num) /\ (i:num) <= (b:num)
           ==> (f:num->num) (i:num) = (g:num->num) (i:num))
      ==> (nproduct:(num->bool)->(num->num)->num) ((a:num)..(b:num))
          (\(i:num). (f:num->num) (i:num)) =
          (nproduct:(num->bool)->(num->num)->num) ((a:num)..(b:num))
          (g:num->num) [5]
  proof
    let f g be num->num;
    let a b be num;
    assume !(i:num).
               (a:num) <= (i:num) /\ (i:num) <= (b:num)
               ==> (f:num->num) (i:num) = (g:num->num) (i:num) [6];
    !(x:num).
        (x:num) IN (a:num)..(b:num)
        ==> (\(i:num). (f:num->num) (i:num)) (x:num) =
            (g:num->num) (x:num) [7]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [IN_ELIM_THM; IN_NUMSEG])),6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC NPRODUCT_EQ),6,7;
  (((!) :((?205337->num)->bool)->bool)
   (\(f :?205337->num).
    (((!) :((?205337->num)->bool)->bool)
     (\(g :?205337->num).
      (((!) :((?205337->bool)->bool)->bool)
       (\(p :?205337->bool).
        ((((==>) :bool->bool->bool)
          (((!) :(?205337->bool)->bool)
           (\(x :?205337).
            ((((==>) :bool->bool->bool)
              ((p :?205337->bool) (x :?205337)))
             ((((=) :num->num->bool) ((f :?205337->num) (x :?205337)))
              ((g :?205337->num) (x :?205337)))))))
         ((((=) :num->num->bool)
           (((nproduct :(?205337->bool)->(?205337->num)->num)
             ((GSPEC :(?205337->bool)->?205337->bool)
              (\(v :?205337).
               (((?) :(?205337->bool)->bool)
                (\(y :?205337).
                 ((((SETSPEC :?205337->bool->?205337->bool)
                    (v :?205337)) ((p :?205337->bool) (y :?205337)))
                  (y :?205337)))))))
            (\(i :?205337). ((f :?205337->num) (i :?205337)))))
          (((nproduct :(?205337->bool)->(?205337->num)->num)
            ((GSPEC :(?205337->bool)->?205337->bool)
             (\(v :?205337).
              (((?) :(?205337->bool)->bool)
               (\(y :?205337).
                ((((SETSPEC :?205337->bool->?205337->bool)
                   (v :?205337)) ((p :?205337->bool) (y :?205337)))
                 (y :?205337))))))) (g :?205337->num)))))))))) [8]
  proof
    let f g be ?205337->num;
    let p be ?205337->bool;
    assume !(x:?205337).
               (p:?205337->bool) (x:?205337)
               ==> (f:?205337->num) (x:?205337) =
                   (g:?205337->num) (x:?205337) [9];
    !(x:?205337).
        (x:?205337) IN {(y:?205337) | (p:?205337->bool) (y:?205337)}
        ==> (\(i:?205337). (f:?205337->num) (i:?205337)) (x:?205337) =
            (g:?205337->num) (x:?205337) [10]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [IN_ELIM_THM; IN_NUMSEG])),9;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC NPRODUCT_EQ),9,10;
qed by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),2,5,8;
|miz})) in
    extend_basic_congs (map SPEC_ALL (CONJUNCTS th));;

(* ------------------------------------------------------------------------- *)
(* Now products over integers.                                               *)
(* ------------------------------------------------------------------------- *)

let IPRODUCT_SUPPORT = Miz3_inline.prove
 (`!f s. iproduct (support ( * ) f s) f = iproduct s f`,
  ("@binding:Library/products.ml:357:4:IPRODUCT_SUPPORT:0", {miz|!(f:?205361->int) (s:?205361->bool). (iproduct (support (*) f s) f = iproduct s f) by REWRITE_TAC [iproduct; ITERATE_SUPPORT];
|miz}));;

let IPRODUCT_UNION = Miz3_inline.prove
 (`!f s t. FINITE s /\ FINITE t /\ DISJOINT s t
           ==> (iproduct (s UNION t) f = iproduct s f * iproduct t f)`,
  ("@binding:Library/products.ml:361:4:IPRODUCT_UNION:0", {miz|!(f:?205388->int) (s:?205388->bool) (t:?205388->bool). (FINITE s /\ FINITE t /\ DISJOINT s t
==> iproduct (s UNION t) f = iproduct s f * iproduct t f) by SIMP_TAC [iproduct; ITERATE_UNION; MONOIDAL_INT_MUL];
|miz}));;

let IPRODUCT_IMAGE = Miz3_inline.prove
 (`!f g s. (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
           ==> (iproduct (IMAGE f s) g = iproduct s (g o f))`,
  ("@binding:Library/products.ml:366:4:IPRODUCT_IMAGE:0", {miz|!(f:?205469->?205445) (g:?205445->int) (s:?205469->bool). ((forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
==> iproduct (IMAGE f s) g = iproduct s (g o f))
proof
  forall (f:?205469->?205445) (g:?205445->int) (s:?205469->bool).
      (forall (x:?205469) (y:?205469).
           (x:?205469) IN (s:?205469->bool) /\
           (y:?205469) IN (s:?205469->bool) /\
           (f:?205469->?205445) (x:?205469) =
           (f:?205469->?205445) (y:?205469)
           ==> (x:?205469) = (y:?205469))
      ==> (iterate:(int->int->int)->(?205445->bool)->(?205445->int)->int)
          (*)
          ((IMAGE:(?205469->?205445)->(?205469->bool)->?205445->bool)
           (f:?205469->?205445)
          (s:?205469->bool))
          (g:?205445->int) =
          (iterate:(int->int->int)->(?205469->bool)->(?205469->int)->int)
          (*)
          (s:?205469->bool)
          ((g:?205445->int) o (f:?205469->?205445)) [sufficient]
  proof
    (monoidal :(int->int->int)->bool) (*) [sufficient2] by REWRITE_TAC [MONOIDAL_INT_MUL];
  qed by MATCH_MP_TAC ITERATE_IMAGE, sufficient2;
qed by REWRITE_TAC [iproduct; GSYM NEUTRAL_INT_MUL], sufficient;
|miz}));;

let IPRODUCT_INJECTION = Miz3_inline.prove
 (`!f p s. FINITE s /\
           (!x. x IN s ==> p x IN s) /\
           (!x y. x IN s /\ y IN s /\ p x = p y ==> x = y)
           ==> iproduct s (f o p) = iproduct s f`,
  ("@binding:Library/products.ml:372:4:IPRODUCT_INJECTION:0", {miz|!(f:?205542->int) (p:?205542->?205542) (s:?205542->bool). (FINITE s /\
(forall x. x IN s ==> p x IN s) /\
(forall x y. x IN s /\ y IN s /\ p x = p y ==> x = y)
==> iproduct s (f o p) = iproduct s f)
proof
  forall (f:?205542->int) (p:?205542->?205542) (s:?205542->bool).
      (FINITE:(?205542->bool)->bool) (s:?205542->bool) /\
      (forall (x:?205542).
           (x:?205542) IN (s:?205542->bool)
           ==> (p:?205542->?205542) (x:?205542) IN (s:?205542->bool)) /\
      (forall (x:?205542) (y:?205542).
           (x:?205542) IN (s:?205542->bool) /\
           (y:?205542) IN (s:?205542->bool) /\
           (p:?205542->?205542) (x:?205542) =
           (p:?205542->?205542) (y:?205542)
           ==> (x:?205542) = (y:?205542))
      ==> (iterate:(int->int->int)->(?205542->bool)->(?205542->int)->int)
          (*)
          (s:?205542->bool)
          ((f:?205542->int) o (p:?205542->?205542)) =
          (iterate:(int->int->int)->(?205542->bool)->(?205542->int)->int)
          (*)
          (s:?205542->bool)
          (f:?205542->int) [sufficient]
  proof
    (monoidal :(int->int->int)->bool) (*) [sufficient2] by REWRITE_TAC [MONOIDAL_INT_MUL];
  qed by MATCH_MP_TAC ITERATE_INJECTION, sufficient2;
qed by REWRITE_TAC [iproduct], sufficient;
|miz}));;

let IPRODUCT_ADD_SPLIT = Miz3_inline.prove
 (`!f m n p.
        m <= n + 1
        ==> (iproduct (m..(n+p)) f = iproduct(m..n) f * iproduct(n+1..n+p) f)`,
  ("@binding:Library/products.ml:380:4:IPRODUCT_ADD_SPLIT:0", {miz|!(f:num->int) (m:num) (n:num) (p:num).
    (m:num) <= (n:num) + 1
    ==> (iproduct:(num->bool)->(num->int)->int)
        ((m:num)..(n:num) + (p:num))
        (f:num->int) =
        (int_mul:int->int->int)
        ((iproduct:(num->bool)->(num->int)->int) ((m:num)..(n:num))
        (f:num->int))
        ((iproduct:(num->bool)->(num->int)->int)
         ((n:num) + 1..(n:num) + (p:num))
        (f:num->int)) [1] by SIMP_TAC
  [NUMSEG_ADD_SPLIT;
  IPRODUCT_UNION;
  DISJOINT_NUMSEG;
  FINITE_NUMSEG;
  ARITH_RULE (parse_term "x < x + 1")];
|miz}));;

let IPRODUCT_POS_LE = Miz3_inline.prove
 (`!f s. FINITE s /\ (!x. x IN s ==> &0 <= f x) ==> &0 <= iproduct s f`,
  ("@binding:Library/products.ml:387:4:IPRODUCT_POS_LE:0", {miz|!(f:?205638->int) (s:?205638->bool). (FINITE s /\ (forall x. x IN s ==> &0 <= f x) ==> &0 <= iproduct s f)
proof
  let f be ?205638->int;
  forall s.
      FINITE s
      ==> (forall x. x IN s ==> &0 <= f x)
      ==> &0 <= iproduct s f [sufficient]
  proof
    ((forall x. x IN {} ==> &0 <= f x) ==> &0 <= iproduct {} f) /\
    (forall x s.
         ((forall x. x IN s ==> &0 <= f x) ==> &0 <= iproduct s f) /\
         ~(x IN s) /\
         FINITE s
         ==> (forall x'. x' IN x INSERT s ==> &0 <= f x')
         ==> &0 <= iproduct (x INSERT s) f) [sufficient2] by SIMP_TAC [IPRODUCT_CLAUSES; INT_POS; IN_INSERT; INT_LE_MUL];
  qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let IPRODUCT_POS_LE_NUMSEG = Miz3_inline.prove
 (`!f m n. (!x. m <= x /\ x <= n ==> &0 <= f x) ==> &0 <= iproduct(m..n) f`,
  ("@binding:Library/products.ml:393:4:IPRODUCT_POS_LE_NUMSEG:0", {miz|!(f:num->int) (m:num) (n:num).
    (!(x:num).
         (m:num) <= (x:num) /\ (x:num) <= (n:num)
         ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
             ((f:num->int) (x:num)))
    ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((iproduct:(num->bool)->(num->int)->int) ((m:num)..(n:num))
        (f:num->int)) [1] by SIMP_TAC [IPRODUCT_POS_LE; FINITE_NUMSEG; IN_NUMSEG];
|miz}));;

let IPRODUCT_POS_LT = Miz3_inline.prove
 (`!f s. FINITE s /\ (!x. x IN s ==> &0 < f x) ==> &0 < iproduct s f`,
  ("@binding:Library/products.ml:397:4:IPRODUCT_POS_LT:0", {miz|!(f:?205721->int) (s:?205721->bool). (FINITE s /\ (forall x. x IN s ==> &0 < f x) ==> &0 < iproduct s f)
proof
  let f be ?205721->int;
  forall s.
      FINITE s ==> (forall x. x IN s ==> &0 < f x) ==> &0 < iproduct s f [sufficient]
  proof
    ((forall x. x IN {} ==> &0 < f x) ==> &0 < iproduct {} f) /\
    (forall x s.
         ((forall x. x IN s ==> &0 < f x) ==> &0 < iproduct s f) /\
         ~(x IN s) /\
         FINITE s
         ==> (forall x'. x' IN x INSERT s ==> &0 < f x')
         ==> &0 < iproduct (x INSERT s) f) [sufficient2] by SIMP_TAC [IPRODUCT_CLAUSES; INT_LT_01; IN_INSERT; INT_LT_MUL];
  qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let IPRODUCT_POS_LT_NUMSEG = Miz3_inline.prove
 (`!f m n. (!x. m <= x /\ x <= n ==> &0 < f x) ==> &0 < iproduct(m..n) f`,
  ("@binding:Library/products.ml:403:4:IPRODUCT_POS_LT_NUMSEG:0", {miz|!(f:num->int) (m:num) (n:num).
    (!(x:num).
         (m:num) <= (x:num) /\ (x:num) <= (n:num)
         ==> (int_lt:int->int->bool) ((int_of_num:num->int)0)
             ((f:num->int) (x:num)))
    ==> (int_lt:int->int->bool) ((int_of_num:num->int)0)
        ((iproduct:(num->bool)->(num->int)->int) ((m:num)..(n:num))
        (f:num->int)) [1] by SIMP_TAC [IPRODUCT_POS_LT; FINITE_NUMSEG; IN_NUMSEG];
|miz}));;

let IPRODUCT_OFFSET = Miz3_inline.prove
 (`!f m p. iproduct(m+p..n+p) f = iproduct(m..n) (\i. f(i + p))`,
  ("@binding:Library/products.ml:407:4:IPRODUCT_OFFSET:0", {miz|parameter n be num;
!(f:num->int) (m:num) (p:num).
    (iproduct:(num->bool)->(num->int)->int)
    ((m:num) + (p:num)..(n:num) + (p:num))
    (f:num->int) =
    (iproduct:(num->bool)->(num->int)->int) ((m:num)..(n:num))
    (\(i:num). (f:num->int) ((i:num) + (p:num))) [1]
proof
  !(f:num->int) (m:num) (p:num).
      (iproduct:(num->bool)->(num->int)->int) ((m:num)..(n:num))
      ((f:num->int) o (\(i:num). (i:num) + (p:num))) =
      (iproduct:(num->bool)->(num->int)->int) ((m:num)..(n:num))
      (\(i:num). (f:num->int) ((i:num) + (p:num))) [2]
    by REWRITE_TAC [o_DEF];
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [NUMSEG_OFFSET_IMAGE; IPRODUCT_IMAGE; EQ_ADD_RCANCEL; FINITE_NUMSEG]),2;
|miz}));;

let IPRODUCT_SING = Miz3_inline.prove
 (`!f x. iproduct {x} f = f(x)`,
  ("@binding:Library/products.ml:413:4:IPRODUCT_SING:0", {miz|!(f:?205832->int) (x:?205832). (iproduct {x} f = f x) by SIMP_TAC [IPRODUCT_CLAUSES; FINITE_RULES; NOT_IN_EMPTY; INT_MUL_RID];
|miz}));;

let IPRODUCT_SING_NUMSEG = Miz3_inline.prove
 (`!f n. iproduct(n..n) f = f(n)`,
  ("@binding:Library/products.ml:417:4:IPRODUCT_SING_NUMSEG:0", {miz|!(f:num->int) (n:num).
    (iproduct:(num->bool)->(num->int)->int) ((n:num)..(n:num))
    (f:num->int) =
    (f:num->int) (n:num) [1] by REWRITE_TAC [NUMSEG_SING; IPRODUCT_SING];
|miz}));;

let IPRODUCT_CLAUSES_NUMSEG = Miz3_inline.prove
 (`(!m. iproduct(m..0) f = if m = 0 then f(0) else &1) /\
   (!m n. iproduct(m..SUC n) f = if m <= SUC n then iproduct(m..n) f * f(SUC n)
                                else iproduct(m..n) f)`,
  ("@binding:Library/products.ml:421:4:IPRODUCT_CLAUSES_NUMSEG:0", {miz|parameter f be num->int;
(!(m:num).
     (iproduct:(num->bool)->(num->int)->int) ((m:num)..0) (f:num->int) =
     (if (m:num) = 0 then (f:num->int) 0 else (int_of_num:num->int)1)) /\
(!(m:num) (n:num).
     (iproduct:(num->bool)->(num->int)->int)
     ((m:num)..(SUC:num->num) (n:num))
     (f:num->int) =
     (if (m:num) <= (SUC:num->num) (n:num)
      then (int_mul:int->int->int)
           ((iproduct:(num->bool)->(num->int)->int) ((m:num)..(n:num))
           (f:num->int))
           ((f:num->int) ((SUC:num->num) (n:num)))
      else (iproduct:(num->bool)->(num->int)->int) ((m:num)..(n:num))
           (f:num->int))) [1]
proof
  !(m:num).
      (iproduct:(num->bool)->(num->int)->int)
      (if (m:num) = 0 then {0} else {})
      (f:num->int) =
      (if (m:num) = 0 then (f:num->int) 0 else (int_of_num:num->int)1) [2]
  proof
    let m be num;
    (m:num) = 0
    ==> (iproduct:(num->bool)->(num->int)->int) {0} (f:num->int) =
        (if (T:bool) then (f:num->int) 0 else (int_of_num:num->int)1) [3]
    proof
      assume (m:num) = 0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [IPRODUCT_SING; IPRODUCT_CLAUSES; FINITE_NUMSEG; IN_NUMSEG]),4;
    ~((m:num) = 0)
    ==> (iproduct:(num->bool)->(num->int)->int) {} (f:num->int) =
        (if (F:bool) then (f:num->int) 0 else (int_of_num:num->int)1) [5]
    proof
      assume ~((m:num) = 0) [6];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [IPRODUCT_SING; IPRODUCT_CLAUSES; FINITE_NUMSEG; IN_NUMSEG]),6;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,5;
  !(m:num) (n:num).
      (iproduct:(num->bool)->(num->int)->int)
      (if (m:num) <= (SUC:num->num) (n:num)
       then (SUC:num->num) (n:num) INSERT ((m:num)..(n:num))
       else (m:num)..(n:num))
      (f:num->int) =
      (if (m:num) <= (SUC:num->num) (n:num)
       then (int_mul:int->int->int)
            ((iproduct:(num->bool)->(num->int)->int) ((m:num)..(n:num))
            (f:num->int))
            ((f:num->int) ((SUC:num->num) (n:num)))
       else (iproduct:(num->bool)->(num->int)->int) ((m:num)..(n:num))
            (f:num->int)) [7]
  proof
    let m n be num;
    (m:num) <= (SUC:num->num) (n:num)
    ==> (iproduct:(num->bool)->(num->int)->int)
        ((SUC:num->num) (n:num) INSERT ((m:num)..(n:num)))
        (f:num->int) =
        (if (T:bool)
         then (int_mul:int->int->int)
              ((iproduct:(num->bool)->(num->int)->int)
               ((m:num)..(n:num))
              (f:num->int))
              ((f:num->int) ((SUC:num->num) (n:num)))
         else (iproduct:(num->bool)->(num->int)->int)
              ((m:num)..(n:num))
              (f:num->int)) [8]
    proof
      assume (m:num) <= (SUC:num->num) (n:num) [9];
      (if (SUC:num->num) (n:num) <= (n:num)
       then (iproduct:(num->bool)->(num->int)->int) ((m:num)..(n:num))
            (f:num->int)
       else (int_mul:int->int->int)
            ((f:num->int) ((SUC:num->num) (n:num)))
            ((iproduct:(num->bool)->(num->int)->int) ((m:num)..(n:num))
            (f:num->int))) =
      (int_mul:int->int->int)
      ((iproduct:(num->bool)->(num->int)->int) ((m:num)..(n:num))
      (f:num->int))
      ((f:num->int) ((SUC:num->num) (n:num))) [10]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [ARITH_RULE (parse_term "~(SUC n <= n)"); INT_MUL_AC]),9;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [IPRODUCT_SING; IPRODUCT_CLAUSES; FINITE_NUMSEG; IN_NUMSEG]),9,10;
    ~((m:num) <= (SUC:num->num) (n:num))
    ==> (iproduct:(num->bool)->(num->int)->int) ((m:num)..(n:num))
        (f:num->int) =
        (if (F:bool)
         then (int_mul:int->int->int)
              ((iproduct:(num->bool)->(num->int)->int)
               ((m:num)..(n:num))
              (f:num->int))
              ((f:num->int) ((SUC:num->num) (n:num)))
         else (iproduct:(num->bool)->(num->int)->int)
              ((m:num)..(n:num))
              (f:num->int)) [11]
    proof
      assume ~((m:num) <= (SUC:num->num) (n:num)) [12];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [IPRODUCT_SING; IPRODUCT_CLAUSES; FINITE_NUMSEG; IN_NUMSEG]),12;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),8,11;
  (!(m:num).
       (iproduct:(num->bool)->(num->int)->int)
       (if (m:num) = 0 then {0} else {})
       (f:num->int) =
       (if (m:num) = 0 then (f:num->int) 0 else (int_of_num:num->int)1)) /\
  (!(m:num) (n:num).
       (iproduct:(num->bool)->(num->int)->int)
       (if (m:num) <= (SUC:num->num) (n:num)
        then (SUC:num->num) (n:num) INSERT ((m:num)..(n:num))
        else (m:num)..(n:num))
       (f:num->int) =
       (if (m:num) <= (SUC:num->num) (n:num)
        then (int_mul:int->int->int)
             ((iproduct:(num->bool)->(num->int)->int)
              ((m:num)..(n:num))
             (f:num->int))
             ((f:num->int) ((SUC:num->num) (n:num)))
        else (iproduct:(num->bool)->(num->int)->int) ((m:num)..(n:num))
             (f:num->int))) [13]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NUMSEG_CLAUSES]),13;
|miz}));;

let IPRODUCT_EQ = Miz3_inline.prove
 (`!f g s. (!x. x IN s ==> (f x = g x)) ==> iproduct s f = iproduct s g`,
  ("@binding:Library/products.ml:430:4:IPRODUCT_EQ:0", {miz|!(f:?205950->int) (g:?205950->int) (s:?205950->bool). ((forall x. x IN s ==> f x = g x) ==> iproduct s f = iproduct s g)
proof
  forall (f :?205950->int) g s.
      (forall x. x IN s ==> (f :?205950->int) x = g x)
      ==> iterate (*) s (f :?205950->int) = iterate (*) s g [sufficient]
  proof
    (monoidal :(int->int->int)->bool) (*) [sufficient2] by REWRITE_TAC [MONOIDAL_INT_MUL];
  qed by MATCH_MP_TAC ITERATE_EQ, sufficient2;
qed by REWRITE_TAC [iproduct], sufficient;
|miz}));;

let IPRODUCT_EQ_NUMSEG = Miz3_inline.prove
 (`!f g m n. (!i. m <= i /\ i <= n ==> (f(i) = g(i)))
             ==> (iproduct(m..n) f = iproduct(m..n) g)`,
  ("@binding:Library/products.ml:435:4:IPRODUCT_EQ_NUMSEG:0", {miz|!(f:num->int) (g:num->int) (m:num) (n:num).
    (!(i:num).
         (m:num) <= (i:num) /\ (i:num) <= (n:num)
         ==> (f:num->int) (i:num) = (g:num->int) (i:num))
    ==> (iproduct:(num->bool)->(num->int)->int) ((m:num)..(n:num))
        (f:num->int) =
        (iproduct:(num->bool)->(num->int)->int) ((m:num)..(n:num))
        (g:num->int) [1] by MESON_TAC [IPRODUCT_EQ; FINITE_NUMSEG; IN_NUMSEG];
|miz}));;

let IPRODUCT_EQ_0 = Miz3_inline.prove
 (`!f s. FINITE s ==> (iproduct s f = &0 <=> ?x. x IN s /\ f(x) = &0)`,
  ("@binding:Library/products.ml:440:4:IPRODUCT_EQ_0:0", {miz|!(f:?206046->int) (s:?206046->bool). (FINITE s ==> (iproduct s f = &0 <=> (exists x. x IN s /\ f x = &0)))
proof
  let f be ?206046->int;
  (iproduct {} f = &0 <=> (exists x. x IN {} /\ f x = &0)) /\
  (forall x s.
       (iproduct s f = &0 <=> (exists x. x IN s /\ f x = &0)) /\
       ~(x IN s) /\
       FINITE s
       ==> (iproduct (x INSERT s) f = &0 <=>
            (exists x'. x' IN x INSERT s /\ f x' = &0))) [sufficient] by (SIMP_TAC
    [IPRODUCT_CLAUSES;
    INT_ENTIRE;
    IN_INSERT;
    INT_OF_NUM_EQ;
    ARITH;
    NOT_IN_EMPTY] THEN MESON_TAC []);
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let IPRODUCT_EQ_0_NUMSEG = Miz3_inline.prove
 (`!f m n. iproduct(m..n) f = &0 <=> ?x. m <= x /\ x <= n /\ f(x) = &0`,
  ("@binding:Library/products.ml:447:4:IPRODUCT_EQ_0_NUMSEG:0", {miz|!(f:num->int) (m:num) (n:num).
    ((iproduct:(num->bool)->(num->int)->int) ((m:num)..(n:num))
     (f:num->int) =
     (int_of_num:num->int)0) =
    (?(x:num).
         (m:num) <= (x:num) /\
         (x:num) <= (n:num) /\
         (f:num->int) (x:num) = (int_of_num:num->int)0) [1] by SIMP_TAC [IPRODUCT_EQ_0; FINITE_NUMSEG; IN_NUMSEG; GSYM CONJ_ASSOC];
|miz}));;

let IPRODUCT_RESTRICT = Miz3_inline.prove
 (`!f s. FINITE s
         ==> iproduct s (\i. if i IN s then f i else &1) = iproduct s f`,
  ("@binding:Library/products.ml:451:4:IPRODUCT_RESTRICT:0", {miz|!(f:?206122->int) (s:?206122->bool). (FINITE s ==> iproduct s (\i. if i IN s then f i else &1) = iproduct s f)
proof
  let f be ?206122->int;
  let s be ?206122->bool;
  assume FINITE s [hyp];
  forall x. x IN s ==> (\i. if i IN s then f i else &1) x = f x [sufficient] by ASM_SIMP_TAC [];
qed by MATCH_MP_TAC IPRODUCT_EQ, sufficient;
|miz}));;

let IPRODUCT_RESTRICT_SET = Miz3_inline.prove
 (`!P s f. iproduct {i:A | i IN s /\ P i} f =
           iproduct s (\i. if P i then f i else &1)`,
  ("@binding:Library/products.ml:456:4:IPRODUCT_RESTRICT_SET:0", {miz|!(P:A->bool) (s:A->bool) (f:A->int).
    (iproduct:(A->bool)->(A->int)->int)
    {(i:A) | (i:A) IN (s:A->bool) /\ (P:A->bool) (i:A)}
    (f:A->int) =
    (iproduct:(A->bool)->(A->int)->int) (s:A->bool)
    (\(i:A).
         if (P:A->bool) (i:A)
         then (f:A->int) (i:A)
         else (int_of_num:num->int)1) [1]
proof
  (monoidal:(int->int->int)->bool) (int_mul:int->int->int) [2]
    by REWRITE_TAC [MONOIDAL_INT_MUL];
  !(P:A->bool) (s:A->bool) (f:A->int).
      (iterate:(int->int->int)->(A->bool)->(A->int)->int)
      (int_mul:int->int->int)
      {(i:A) | (i:A) IN (s:A->bool) /\ (P:A->bool) (i:A)}
      (f:A->int) =
      (iterate:(int->int->int)->(A->bool)->(A->int)->int)
      (int_mul:int->int->int)
      (s:A->bool)
      (\(i:A).
           if (P:A->bool) (i:A)
           then (f:A->int) (i:A)
           else (neutral:(int->int->int)->int) (int_mul:int->int->int)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC ITERATE_RESTRICT_SET),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [iproduct; GSYM NEUTRAL_INT_MUL]),3;
|miz}));;

let IPRODUCT_LE = Miz3_inline.prove
 (`!f s. FINITE s /\ (!x. x IN s ==> &0 <= f(x) /\ f(x) <= g(x))
         ==> iproduct s f <= iproduct s g`,
  ("@binding:Library/products.ml:462:4:IPRODUCT_LE:0", {miz|parameter g be ?206214->int;
forall f s.
    FINITE s /\ (forall x. x IN s ==> &0 <= f x /\ f x <= g x)
    ==> iproduct s f <= iproduct s g
proof
  let f be ?206214->int;
  forall s.
      FINITE s
      ==> (forall x. x IN s ==> &0 <= f x /\ f x <= g x)
      ==> iproduct s f <= iproduct s g [sufficient]
  proof
    ((forall x. x IN {} ==> &0 <= f x /\ f x <= g x)
     ==> iproduct {} f <= iproduct {} g) /\
    (forall x s.
         ((forall x. x IN s ==> &0 <= f x /\ f x <= g x)
          ==> iproduct s f <= iproduct s g) /\
         ~(x IN s) /\
         FINITE s
         ==> (forall x'. x' IN x INSERT s ==> &0 <= f x' /\ f x' <= g x')
         ==> iproduct (x INSERT s) f <= iproduct (x INSERT s) g) [sufficient2] by (SIMP_TAC [IN_INSERT; IPRODUCT_CLAUSES; NOT_IN_EMPTY; INT_LE_REFL] THEN MESON_TAC [INT_LE_MUL2; IPRODUCT_POS_LE]);
  qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let IPRODUCT_LE_NUMSEG = Miz3_inline.prove
 (`!f m n. (!i. m <= i /\ i <= n ==> &0 <= f(i) /\ f(i) <= g(i))
           ==> iproduct(m..n) f <= iproduct(m..n) g`,
  ("@binding:Library/products.ml:470:4:IPRODUCT_LE_NUMSEG:0", {miz|parameter g be num->int;
!(f:num->int) (m:num) (n:num).
    (!(i:num).
         (m:num) <= (i:num) /\ (i:num) <= (n:num)
         ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
             ((f:num->int) (i:num)) /\
             (int_le:int->int->bool) ((f:num->int) (i:num))
             ((g:num->int) (i:num)))
    ==> (int_le:int->int->bool)
        ((iproduct:(num->bool)->(num->int)->int) ((m:num)..(n:num))
        (f:num->int))
        ((iproduct:(num->bool)->(num->int)->int) ((m:num)..(n:num))
        (g:num->int)) [1] by SIMP_TAC [IPRODUCT_LE; FINITE_NUMSEG; IN_NUMSEG];
|miz}));;

let IPRODUCT_EQ_1 = Miz3_inline.prove
 (`!f s. (!x:A. x IN s ==> (f(x) = &1)) ==> (iproduct s f = &1)`,
  ("@binding:Library/products.ml:475:4:IPRODUCT_EQ_1:0", {miz|!(f:A->int) (s:A->bool).
    (!(x:A).
         (x:A) IN (s:A->bool)
         ==> (f:A->int) (x:A) = (int_of_num:num->int)1)
    ==> (iproduct:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int) =
        (int_of_num:num->int)1 [1]
proof
  !(f:A->int) (s:A->bool).
      (!(x:A).
           (x:A) IN (s:A->bool)
           ==> (f:A->int) (x:A) =
               (neutral:(int->int->int)->int) (int_mul:int->int->int))
      ==> (iterate:(int->int->int)->(A->bool)->(A->int)->int)
          (int_mul:int->int->int)
          (s:A->bool)
          (f:A->int) =
          (neutral:(int->int->int)->int) (int_mul:int->int->int) [2]
    by SIMP_TAC [ITERATE_EQ_NEUTRAL; MONOIDAL_INT_MUL];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [iproduct; GSYM NEUTRAL_INT_MUL]),2;
|miz}));;

let IPRODUCT_EQ_1_NUMSEG = Miz3_inline.prove
 (`!f m n. (!i. m <= i /\ i <= n ==> (f(i) = &1)) ==> (iproduct(m..n) f = &1)`,
  ("@binding:Library/products.ml:480:4:IPRODUCT_EQ_1_NUMSEG:0", {miz|!(f:num->int) (m:num) (n:num).
    (!(i:num).
         (m:num) <= (i:num) /\ (i:num) <= (n:num)
         ==> (f:num->int) (i:num) = (int_of_num:num->int)1)
    ==> (iproduct:(num->bool)->(num->int)->int) ((m:num)..(n:num))
        (f:num->int) =
        (int_of_num:num->int)1 [1] by SIMP_TAC [IPRODUCT_EQ_1; IN_NUMSEG];
|miz}));;

let IPRODUCT_MUL_GEN = Miz3_inline.prove
 (`!f g s.
       FINITE {x | x IN s /\ ~(f x = &1)} /\ FINITE {x | x IN s /\ ~(g x = &1)}
       ==> iproduct s (\x. f x * g x) = iproduct s f * iproduct s g`,
  ("@binding:Library/products.ml:484:4:IPRODUCT_MUL_GEN:0", {miz|!(f:?206439->int) (g:?206439->int) (s:?206439->bool). (FINITE {x | x IN s /\ ~(f x = &1)} /\
FINITE {x | x IN s /\ ~(g x = &1)}
==> iproduct s (\x. f x * g x) = iproduct s f * iproduct s g)
proof
  forall f g s.
      FINITE
      ((support :(int->int->int)->(?206439->int)->(?206439->bool)->?206439->bool)
       (*)
       f
      s) /\
      FINITE
      ((support :(int->int->int)->(?206439->int)->(?206439->bool)->?206439->bool)
       (*)
       g
      s)
      ==> iterate (*) s (\x. f x * g x) =
          iterate (*) s f * iterate (*) s g [sufficient]
  proof
    (monoidal :(int->int->int)->bool) (*) [sufficient2] by ACCEPT_TAC MONOIDAL_INT_MUL;
  qed by MATCH_MP_TAC ITERATE_OP_GEN, sufficient2;
qed by REWRITE_TAC [GSYM NEUTRAL_INT_MUL; GSYM support; iproduct], sufficient;
|miz}));;

let IPRODUCT_MUL = Miz3_inline.prove
 (`!f g s. FINITE s
           ==> iproduct s (\x. f x * g x) = iproduct s f * iproduct s g`,
  ("@binding:Library/products.ml:491:4:IPRODUCT_MUL:0", {miz|!(f:?206478->int) (g:?206478->int) (s:?206478->bool). (FINITE s ==> iproduct s (\x. f x * g x) = iproduct s f * iproduct s g)
proof
  let f be ?206478->int;
  let g be ?206478->int;
  iproduct {} (\x. f x * g x) = iproduct {} f * iproduct {} g /\
  (forall x s.
       iproduct s (\x. f x * g x) = iproduct s f * iproduct s g /\
       ~(x IN s) /\
       FINITE s
       ==> iproduct (x INSERT s) (\x. f x * g x) =
           iproduct (x INSERT s) f * iproduct (x INSERT s) g) [sufficient] by SIMP_TAC [IPRODUCT_CLAUSES; INT_MUL_AC; INT_MUL_LID];
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let IPRODUCT_MUL_NUMSEG = Miz3_inline.prove
 (`!f g m n.
     iproduct(m..n) (\x. f x * g x) = iproduct(m..n) f * iproduct(m..n) g`,
  ("@binding:Library/products.ml:497:4:IPRODUCT_MUL_NUMSEG:0", {miz|!(f:num->int) (g:num->int) (m:num) (n:num).
    (iproduct:(num->bool)->(num->int)->int) ((m:num)..(n:num))
    (\(x:num).
         (int_mul:int->int->int) ((f:num->int) (x:num))
         ((g:num->int) (x:num))) =
    (int_mul:int->int->int)
    ((iproduct:(num->bool)->(num->int)->int) ((m:num)..(n:num))
    (f:num->int))
    ((iproduct:(num->bool)->(num->int)->int) ((m:num)..(n:num))
    (g:num->int)) [1] by SIMP_TAC [IPRODUCT_MUL; FINITE_NUMSEG];
|miz}));;

let IPRODUCT_CONST = Miz3_inline.prove
 (`!c s. FINITE s ==> iproduct s (\x. c) = c pow (CARD s)`,
  ("@binding:Library/products.ml:502:4:IPRODUCT_CONST:0", {miz|!(c:int) (s:?206553->bool). (FINITE s ==> iproduct s (\x. c) = c pow CARD s)
proof
  let c be int;
  (iproduct :(?206553->bool)->(?206553->int)->int) ({} :?206553->bool)
  (\x. c) =
  c pow CARD ({} :?206553->bool) /\
  (forall x s.
       (iproduct :(?206553->bool)->(?206553->int)->int) s (\x. c) =
       c pow CARD s /\
       ~(x IN s) /\
       FINITE s
       ==> (iproduct :(?206553->bool)->(?206553->int)->int) (x INSERT s)
           (\x. c) =
           c pow CARD (x INSERT s)) [sufficient] by SIMP_TAC [IPRODUCT_CLAUSES; CARD_CLAUSES; INT_POW];
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let IPRODUCT_CONST_NUMSEG = Miz3_inline.prove
 (`!c m n. iproduct (m..n) (\x. c) = c pow ((n + 1) - m)`,
  ("@binding:Library/products.ml:507:4:IPRODUCT_CONST_NUMSEG:0", {miz|!(c:int) (m:num) (n:num).
    (iproduct:(num->bool)->(num->int)->int) ((m:num)..(n:num))
    (\(x:num). (c:int)) =
    (int_pow:int->num->int) (c:int) (((n:num) + 1) - (m:num)) [1] by SIMP_TAC [IPRODUCT_CONST; CARD_NUMSEG; FINITE_NUMSEG];
|miz}));;

let IPRODUCT_CONST_NUMSEG_1 = Miz3_inline.prove
 (`!c n. iproduct(1..n) (\x. c) = c pow n`,
  ("@binding:Library/products.ml:511:4:IPRODUCT_CONST_NUMSEG_1:0", {miz|!(c:int) (n:num).
    (iproduct:(num->bool)->(num->int)->int) (1..(n:num))
    (\(x:num). (c:int)) =
    (int_pow:int->num->int) (c:int) (n:num) [1] by SIMP_TAC [IPRODUCT_CONST; CARD_NUMSEG_1; FINITE_NUMSEG];
|miz}));;

let IPRODUCT_NEG = Miz3_inline.prove
 (`!f s:A->bool.
     FINITE s
     ==> iproduct s (\i. --(f i)) = --(&1) pow (CARD s) * iproduct s f`,
  ("@binding:Library/products.ml:515:4:IPRODUCT_NEG:0", {miz|!(f:A->int) (s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool)
    ==> (iproduct:(A->bool)->(A->int)->int) (s:A->bool)
        (\(i:A). (int_neg:int->int) ((f:A->int) (i:A))) =
        (int_mul:int->int->int)
        ((int_pow:int->num->int)
         ((int_neg:int->int) ((int_of_num:num->int)1))
        ((CARD:(A->bool)->num) (s:A->bool)))
        ((iproduct:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int)) [1]
proof
  !(f:A->int) (s:A->bool).
      (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (iproduct:(A->bool)->(A->int)->int) (s:A->bool)
          (\(i:A). (int_neg:int->int) ((f:A->int) (i:A))) =
          (iproduct:(A->bool)->(A->int)->int) (s:A->bool)
          (\(x:A).
               (int_mul:int->int->int)
               ((int_neg:int->int) ((int_of_num:num->int)1))
               ((f:A->int) (x:A))) [2]
    by REWRITE_TAC [INT_MUL_LNEG; INT_MUL_LID];
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [GSYM IPRODUCT_CONST; GSYM IPRODUCT_MUL]),2;
|miz}));;

let IPRODUCT_NEG_NUMSEG = Miz3_inline.prove
 (`!f m n. iproduct(m..n) (\i. --(f i)) =
           --(&1) pow ((n + 1) - m) * iproduct(m..n) f`,
  ("@binding:Library/products.ml:522:4:IPRODUCT_NEG_NUMSEG:0", {miz|!(f:num->int) (m:num) (n:num).
    (iproduct:(num->bool)->(num->int)->int) ((m:num)..(n:num))
    (\(i:num). (int_neg:int->int) ((f:num->int) (i:num))) =
    (int_mul:int->int->int)
    ((int_pow:int->num->int)
     ((int_neg:int->int) ((int_of_num:num->int)1))
    (((n:num) + 1) - (m:num)))
    ((iproduct:(num->bool)->(num->int)->int) ((m:num)..(n:num))
    (f:num->int)) [1] by SIMP_TAC [IPRODUCT_NEG; CARD_NUMSEG; FINITE_NUMSEG];
|miz}));;

let IPRODUCT_NEG_NUMSEG_1 = Miz3_inline.prove
 (`!f n. iproduct(1..n) (\i. --(f i)) = --(&1) pow n * iproduct(1..n) f`,
  ("@binding:Library/products.ml:527:4:IPRODUCT_NEG_NUMSEG_1:0", {miz|!(f:num->int) (n:num).
    (iproduct:(num->bool)->(num->int)->int) (1..(n:num))
    (\(i:num). (int_neg:int->int) ((f:num->int) (i:num))) =
    (int_mul:int->int->int)
    ((int_pow:int->num->int)
     ((int_neg:int->int) ((int_of_num:num->int)1))
    (n:num))
    ((iproduct:(num->bool)->(num->int)->int) (1..(n:num)) (f:num->int)) [1] by REWRITE_TAC [IPRODUCT_NEG_NUMSEG; ADD_SUB];
|miz}));;

let IPRODUCT_ONE = Miz3_inline.prove
 (`!s. iproduct s (\n. &1) = &1`,
  ("@binding:Library/products.ml:531:4:IPRODUCT_ONE:0", {miz|!(s:?206748->bool). (iproduct s (\n. &1) = &1) by SIMP_TAC [IPRODUCT_EQ_1];
|miz}));;

let IPRODUCT_LE_1 = Miz3_inline.prove
 (`!f s. FINITE s /\ (!x. x IN s ==> &0 <= f x /\ f x <= &1)
         ==> iproduct s f <= &1`,
  ("@binding:Library/products.ml:535:4:IPRODUCT_LE_1:0", {miz|!(f:?206788->int) (s:?206788->bool). (FINITE s /\ (forall x. x IN s ==> &0 <= f x /\ f x <= &1)
==> iproduct s f <= &1)
proof
  let f be ?206788->int;
  forall s.
      FINITE s
      ==> (forall x. x IN s ==> &0 <= f x /\ f x <= &1)
      ==> iproduct s f <= &1 [sufficient]
  proof
    ((forall x. x IN {} ==> &0 <= f x /\ f x <= &1)
     ==> iproduct {} f <= &1) /\
    (forall x s.
         ((forall x. x IN s ==> &0 <= f x /\ f x <= &1)
          ==> iproduct s f <= &1) /\
         ~(x IN s) /\
         FINITE s
         ==> (forall x'. x' IN x INSERT s ==> &0 <= f x' /\ f x' <= &1)
         ==> iproduct (x INSERT s) f <= &1) [sufficient2]
    proof
      forall x s.
          ((forall x. x IN s ==> &0 <= f x /\ f x <= &1)
           ==> iproduct s f <= &1) /\
          ~(x IN s) /\
          FINITE s
          ==> (forall x'. x' = x \/ x' IN s ==> &0 <= f x' /\ f x' <= &1)
          ==> f x * iproduct s f <= &1 [sufficient3]
      proof
        let x be ?206788;
        let s be ?206788->bool;
        assume ((forall x. x IN s ==> &0 <= f x /\ f x <= &1) ==> iproduct s f <= &1) /\
        ~(x IN s) /\
        FINITE s [hyp];
        assume forall x'. x' = x \/ x' IN s ==> &0 <= f x' /\ f x' <= &1 [hyp2];
        f x * iproduct s f <= &1 * &1 [sufficient4]
        proof
          &0 <= f x /\ f x <= &1 /\ &0 <= iproduct s f /\ iproduct s f <= &1 [sufficient5] by ASM_SIMP_TAC [IPRODUCT_POS_LE], hyp, hyp2;
        qed by MATCH_MP_TAC INT_LE_MUL2, sufficient5;
      qed by GEN_REWRITE_TAC RAND_CONV [GSYM INT_MUL_LID], hyp, hyp2, sufficient4;
    qed by SIMP_TAC [IPRODUCT_CLAUSES; INT_LE_REFL; IN_INSERT], sufficient3;
  qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let IPRODUCT_ABS = Miz3_inline.prove
 (`!f s. FINITE s ==> iproduct s (\x. abs(f x)) = abs(iproduct s f)`,
  ("@binding:Library/products.ml:544:4:IPRODUCT_ABS:0", {miz|!(f:?206822->int) (s:?206822->bool). (FINITE s ==> iproduct s (\x. abs (f x)) = abs (iproduct s f))
proof
  let f be ?206822->int;
  iproduct {} (\x. abs (f x)) = abs (iproduct {} f) /\
  (forall x s.
       iproduct s (\x. abs (f x)) = abs (iproduct s f) /\
       ~(x IN s) /\
       FINITE s
       ==> iproduct (x INSERT s) (\x. abs (f x)) =
           abs (iproduct (x INSERT s) f)) [sufficient] by SIMP_TAC [IPRODUCT_CLAUSES; INT_ABS_MUL; INT_ABS_NUM];
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let IPRODUCT_CLOSED = Miz3_inline.prove
 (`!P f:A->int s.
        P(&1) /\ (!x y. P x /\ P y ==> P(x * y)) /\ (!a. a IN s ==> P(f a))
        ==> P(iproduct s f)`,
  ("@binding:Library/products.ml:549:4:IPRODUCT_CLOSED:0", {miz|!(P:int->bool) (f:A->int) (s:A->bool).
    (P:int->bool) ((int_of_num:num->int)1) /\
    (!(x:int) (y:int).
         (P:int->bool) (x:int) /\ (P:int->bool) (y:int)
         ==> (P:int->bool) ((int_mul:int->int->int) (x:int) (y:int))) /\
    (!(a:A). (a:A) IN (s:A->bool) ==> (P:int->bool) ((f:A->int) (a:A)))
    ==> (P:int->bool)
        ((iproduct:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int)) [1]
proof
  !(P:int->bool) (s:A->bool) (f:A->int).
      (!(a:A).
           (a:A) IN (s:A->bool) ==> (P:int->bool) ((f:A->int) (a:A)))
      ==> (!(x:int) (y:int).
               (P:int->bool) (x:int) /\ (P:int->bool) (y:int)
               ==> (P:int->bool)
                   ((int_mul:int->int->int) (x:int) (y:int)))
      ==> (P:int->bool) ((int_of_num:num->int)1)
      ==> (P:int->bool)
          ((iproduct:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int)) [2]
  proof
    let P be int->bool;
    let s be A->bool;
    let f be A->int;
    assume !(a:A).
               (a:A) IN (s:A->bool)
               ==> (P:int->bool) ((f:A->int) (a:A)) [3];
    assume !(x:int) (y:int).
               (P:int->bool) (x:int) /\ (P:int->bool) (y:int)
               ==> (P:int->bool)
                   ((int_mul:int->int->int) (x:int) (y:int)) [4];
    assume (P:int->bool) ((int_of_num:num->int)1) [5];
    ((P:int->bool)
     ((neutral:(int->int->int)->int) (int_mul:int->int->int)) /\
     (!(x:int) (y:int).
          (P:int->bool) (x:int) /\ (P:int->bool) (y:int)
          ==> (P:int->bool) ((int_mul:int->int->int) (x:int) (y:int)))
     ==> (!(f:A->int) (s:A->bool).
              (!(x:A).
                   (x:A) IN (s:A->bool) /\
                   ~((f:A->int) (x:A) =
                     (neutral:(int->int->int)->int)
                     (int_mul:int->int->int))
                   ==> (P:int->bool) ((f:A->int) (x:A)))
              ==> (P:int->bool)
                  ((iterate:(int->int->int)->(A->bool)->(A->int)->int)
                   (int_mul:int->int->int)
                   (s:A->bool)
                  (f:A->int))))
    ==> (P:int->bool)
        ((iproduct:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int)) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [NEUTRAL_INT_MUL; GSYM iproduct]),5,4,3;
    (!(P:int->bool).
         (P:int->bool)
         ((neutral:(int->int->int)->int) (int_mul:int->int->int)) /\
         (!(x:int) (y:int).
              (P:int->bool) (x:int) /\ (P:int->bool) (y:int)
              ==> (P:int->bool)
                  ((int_mul:int->int->int) (x:int) (y:int)))
         ==> (!(f:A->int) (s:A->bool).
                  (!(x:A).
                       (x:A) IN (s:A->bool) /\
                       ~((f:A->int) (x:A) =
                         (neutral:(int->int->int)->int)
                         (int_mul:int->int->int))
                       ==> (P:int->bool) ((f:A->int) (x:A)))
                  ==> (P:int->bool)
                      ((iterate:(int->int->int)->(A->bool)->(A->int)->int)
                       (int_mul:int->int->int)
                       (s:A->bool)
                      (f:A->int))))
    ==> (P:int->bool)
        ((iproduct:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int)) [7]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "P:int->bool")))),5,4,3,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (MATCH_MP ITERATE_CLOSED MONOIDAL_INT_MUL)),5,4,3,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let IPRODUCT_RELATED = Miz3_inline.prove
 (`!R (f:A->int) g s.
        R (&1) (&1) /\
        (!m n m' n'. R m n /\ R m' n' ==> R (m * m') (n * n')) /\
        FINITE s /\ (!i. i IN s ==> R (f i) (g i))
        ==> R (iproduct s f) (iproduct s g)`,
  ("@binding:Library/products.ml:557:4:IPRODUCT_RELATED:0", {miz|!(R:int->int->bool) (f:A->int) (g:A->int) (s:A->bool).
    (R:int->int->bool) ((int_of_num:num->int)1)
    ((int_of_num:num->int)1) /\
    (!(m:int) (n:int) (m':int) (n':int).
         (R:int->int->bool) (m:int) (n:int) /\
         (R:int->int->bool) (m':int) (n':int)
         ==> (R:int->int->bool)
             ((int_mul:int->int->int) (m:int) (m':int))
             ((int_mul:int->int->int) (n:int) (n':int))) /\
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (!(i:A).
         (i:A) IN (s:A->bool)
         ==> (R:int->int->bool) ((f:A->int) (i:A)) ((g:A->int) (i:A)))
    ==> (R:int->int->bool)
        ((iproduct:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int))
        ((iproduct:(A->bool)->(A->int)->int) (s:A->bool) (g:A->int)) [1]
proof
  !(R:int->int->bool).
      (R:int->int->bool) ((int_of_num:num->int)1)
      ((int_of_num:num->int)1)
      ==> (!(m:int) (n:int).
               (R:int->int->bool) (m:int) (n:int)
               ==> (!(m':int) (n':int).
                        (R:int->int->bool) (m':int) (n':int)
                        ==> (R:int->int->bool)
                            ((int_mul:int->int->int) (m:int) (m':int))
                            ((int_mul:int->int->int) (n:int) (n':int))))
      ==> (!(f:A->int) (g:A->int) (s:A->bool).
               (FINITE:(A->bool)->bool) (s:A->bool)
               ==> (!(i:A).
                        (i:A) IN (s:A->bool)
                        ==> (R:int->int->bool) ((f:A->int) (i:A))
                            ((g:A->int) (i:A)))
               ==> (R:int->int->bool)
                   ((iproduct:(A->bool)->(A->int)->int) (s:A->bool)
                   (f:A->int))
                   ((iproduct:(A->bool)->(A->int)->int) (s:A->bool)
                   (g:A->int))) [2]
  proof
    let R be int->int->bool;
    (!(m:int) (n:int).
         (R:int->int->bool) (m:int) (n:int)
         ==> (!(m':int) (n':int).
                  (R:int->int->bool) (m':int) (n':int)
                  ==> (R:int->int->bool)
                      ((int_mul:int->int->int) (m:int) (m':int))
                      ((int_mul:int->int->int) (n:int) (n':int))))
    ==> (R:int->int->bool) ((int_of_num:num->int)1)
        ((int_of_num:num->int)1)
    ==> (!(f:A->int) (g:A->int) (s:A->bool).
             (FINITE:(A->bool)->bool) (s:A->bool)
             ==> (!(i:A).
                      (i:A) IN (s:A->bool)
                      ==> (R:int->int->bool) ((f:A->int) (i:A))
                          ((g:A->int) (i:A)))
             ==> (R:int->int->bool)
                 ((iproduct:(A->bool)->(A->int)->int) (s:A->bool)
                 (f:A->int))
                 ((iproduct:(A->bool)->(A->int)->int) (s:A->bool)
                 (g:A->int))) [3]
    proof
      assume !(m:int) (n:int).
                 (R:int->int->bool) (m:int) (n:int)
                 ==> (!(m':int) (n':int).
                          (R:int->int->bool) (m':int) (n':int)
                          ==> (R:int->int->bool)
                              ((int_mul:int->int->int) (m:int)
                              (m':int))
                              ((int_mul:int->int->int) (n:int)
                              (n':int))) [4];
      assume (R:int->int->bool) ((int_of_num:num->int)1)
             ((int_of_num:num->int)1) [5];
      ((!(x1:int) (y1:int) (x2:int) (y2:int).
            (R:int->int->bool) (x1:int) (x2:int) /\
            (R:int->int->bool) (y1:int) (y2:int)
            ==> (R:int->int->bool)
                ((int_mul:int->int->int) (x1:int) (y1:int))
                ((int_mul:int->int->int) (x2:int) (y2:int)))
       ==> (!(f:A->int) (g:A->int) (s:A->bool).
                (FINITE:(A->bool)->bool) (s:A->bool) /\
                (!(x:A).
                     (x:A) IN (s:A->bool)
                     ==> (R:int->int->bool) ((f:A->int) (x:A))
                         ((g:A->int) (x:A)))
                ==> (R:int->int->bool)
                    ((iproduct:(A->bool)->(A->int)->int) (s:A->bool)
                    (f:A->int))
                    ((iproduct:(A->bool)->(A->int)->int) (s:A->bool)
                    (g:A->int))))
      ==> (!(f:A->int) (g:A->int) (s:A->bool).
               (FINITE:(A->bool)->bool) (s:A->bool)
               ==> (!(i:A).
                        (i:A) IN (s:A->bool)
                        ==> (R:int->int->bool) ((f:A->int) (i:A))
                            ((g:A->int) (i:A)))
               ==> (R:int->int->bool)
                   ((iproduct:(A->bool)->(A->int)->int) (s:A->bool)
                   (f:A->int))
                   ((iproduct:(A->bool)->(A->int)->int) (s:A->bool)
                   (g:A->int))) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),5,4;
      ((R:int->int->bool)
       ((neutral:(int->int->int)->int) (int_mul:int->int->int))
       ((neutral:(int->int->int)->int) (int_mul:int->int->int)) /\
       (!(x1:int) (y1:int) (x2:int) (y2:int).
            (R:int->int->bool) (x1:int) (x2:int) /\
            (R:int->int->bool) (y1:int) (y2:int)
            ==> (R:int->int->bool)
                ((int_mul:int->int->int) (x1:int) (y1:int))
                ((int_mul:int->int->int) (x2:int) (y2:int)))
       ==> (!(f:A->int) (g:A->int) (s:A->bool).
                (FINITE:(A->bool)->bool) (s:A->bool) /\
                (!(x:A).
                     (x:A) IN (s:A->bool)
                     ==> (R:int->int->bool) ((f:A->int) (x:A))
                         ((g:A->int) (x:A)))
                ==> (R:int->int->bool)
                    ((iterate:(int->int->int)->(A->bool)->(A->int)->int)
                     (int_mul:int->int->int)
                     (s:A->bool)
                    (f:A->int))
                    ((iterate:(int->int->int)->(A->bool)->(A->int)->int)
                     (int_mul:int->int->int)
                     (s:A->bool)
                    (g:A->int))))
      ==> (!(f:A->int) (g:A->int) (s:A->bool).
               (FINITE:(A->bool)->bool) (s:A->bool)
               ==> (!(i:A).
                        (i:A) IN (s:A->bool)
                        ==> (R:int->int->bool) ((f:A->int) (i:A))
                            ((g:A->int) (i:A)))
               ==> (R:int->int->bool)
                   ((iproduct:(A->bool)->(A->int)->int) (s:A->bool)
                   (f:A->int))
                   ((iproduct:(A->bool)->(A->int)->int) (s:A->bool)
                   (g:A->int))) [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [GSYM iproduct; NEUTRAL_INT_MUL]),5,4,6;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPEC (parse_term "R:int->int->bool")
     (MATCH_MP ITERATE_RELATED MONOIDAL_INT_MUL))),5,4,7;
  qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT DISCH_TAC),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),2;
|miz}));;

let IPRODUCT_CLOSED_NONEMPTY = Miz3_inline.prove
 (`!P f:A->int s.
        FINITE s /\ ~(s = {}) /\
        (!x y. P x /\ P y ==> P(x * y)) /\ (!a. a IN s ==> P(f a))
        ==> P(iproduct s f)`,
  ("@binding:Library/products.ml:569:4:IPRODUCT_CLOSED_NONEMPTY:0", {miz|!(P:int->bool) (f:A->int) (s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    ~((s:A->bool) = {}) /\
    (!(x:int) (y:int).
         (P:int->bool) (x:int) /\ (P:int->bool) (y:int)
         ==> (P:int->bool) ((int_mul:int->int->int) (x:int) (y:int))) /\
    (!(a:A). (a:A) IN (s:A->bool) ==> (P:int->bool) ((f:A->int) (a:A)))
    ==> (P:int->bool)
        ((iproduct:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int)) [1]
proof
  !(P:int->bool) (s:A->bool) (f:A->int).
      (!(a:A).
           (a:A) IN (s:A->bool) ==> (P:int->bool) ((f:A->int) (a:A)))
      ==> (!(x:int) (y:int).
               (P:int->bool) (x:int) /\ (P:int->bool) (y:int)
               ==> (P:int->bool)
                   ((int_mul:int->int->int) (x:int) (y:int)))
      ==> ~((s:A->bool) = {})
      ==> (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (P:int->bool)
          ((iproduct:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int)) [2]
  proof
    let P be int->bool;
    let s be A->bool;
    let f be A->int;
    assume !(a:A).
               (a:A) IN (s:A->bool)
               ==> (P:int->bool) ((f:A->int) (a:A)) [3];
    assume !(x:int) (y:int).
               (P:int->bool) (x:int) /\ (P:int->bool) (y:int)
               ==> (P:int->bool)
                   ((int_mul:int->int->int) (x:int) (y:int)) [4];
    assume ~((s:A->bool) = {}) [5];
    assume (FINITE:(A->bool)->bool) (s:A->bool) [6];
    ((!(x:int) (y:int).
          (P:int->bool) (x:int) /\ (P:int->bool) (y:int)
          ==> (P:int->bool) ((int_mul:int->int->int) (x:int) (y:int)))
     ==> (!(f:A->int) (s:A->bool).
              (FINITE:(A->bool)->bool) (s:A->bool) /\
              ~((s:A->bool) = {}) /\
              (!(x:A).
                   (x:A) IN (s:A->bool)
                   ==> (P:int->bool) ((f:A->int) (x:A)))
              ==> (P:int->bool)
                  ((iterate:(int->int->int)->(A->bool)->(A->int)->int)
                   (int_mul:int->int->int)
                   (s:A->bool)
                  (f:A->int))))
    ==> (P:int->bool)
        ((iproduct:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int)) [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [NEUTRAL_INT_MUL; GSYM iproduct]),6,5,4,3;
    (!(P:int->bool).
         (!(x:int) (y:int).
              (P:int->bool) (x:int) /\ (P:int->bool) (y:int)
              ==> (P:int->bool)
                  ((int_mul:int->int->int) (x:int) (y:int)))
         ==> (!(f:A->int) (s:A->bool).
                  (FINITE:(A->bool)->bool) (s:A->bool) /\
                  ~((s:A->bool) = {}) /\
                  (!(x:A).
                       (x:A) IN (s:A->bool)
                       ==> (P:int->bool) ((f:A->int) (x:A)))
                  ==> (P:int->bool)
                      ((iterate:(int->int->int)->(A->bool)->(A->int)->int)
                       (int_mul:int->int->int)
                       (s:A->bool)
                      (f:A->int))))
    ==> (P:int->bool)
        ((iproduct:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int)) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "P:int->bool")))),6,5,4,3,7;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC (MATCH_MP ITERATE_CLOSED_NONEMPTY MONOIDAL_INT_MUL)),6,5,4,3,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let IPRODUCT_RELATED_NONEMPTY = Miz3_inline.prove
 (`!R (f:A->int) g s.
        (!m n m' n'. R m n /\ R m' n' ==> R (m * m') (n * n')) /\
        FINITE s /\ ~(s = {}) /\ (!i. i IN s ==> R (f i) (g i))
        ==> R (iproduct s f) (iproduct s g)`,
  ("@binding:Library/products.ml:579:4:IPRODUCT_RELATED_NONEMPTY:0", {miz|!(R:int->int->bool) (f:A->int) (g:A->int) (s:A->bool).
    (!(m:int) (n:int) (m':int) (n':int).
         (R:int->int->bool) (m:int) (n:int) /\
         (R:int->int->bool) (m':int) (n':int)
         ==> (R:int->int->bool)
             ((int_mul:int->int->int) (m:int) (m':int))
             ((int_mul:int->int->int) (n:int) (n':int))) /\
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    ~((s:A->bool) = {}) /\
    (!(i:A).
         (i:A) IN (s:A->bool)
         ==> (R:int->int->bool) ((f:A->int) (i:A)) ((g:A->int) (i:A)))
    ==> (R:int->int->bool)
        ((iproduct:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int))
        ((iproduct:(A->bool)->(A->int)->int) (s:A->bool) (g:A->int)) [1]
proof
  !(R:int->int->bool).
      (!(m:int) (n:int).
           (R:int->int->bool) (m:int) (n:int)
           ==> (!(m':int) (n':int).
                    (R:int->int->bool) (m':int) (n':int)
                    ==> (R:int->int->bool)
                        ((int_mul:int->int->int) (m:int) (m':int))
                        ((int_mul:int->int->int) (n:int) (n':int))))
      ==> (!(f:A->int) (g:A->int) (s:A->bool).
               (FINITE:(A->bool)->bool) (s:A->bool)
               ==> ~((s:A->bool) = {})
               ==> (!(i:A).
                        (i:A) IN (s:A->bool)
                        ==> (R:int->int->bool) ((f:A->int) (i:A))
                            ((g:A->int) (i:A)))
               ==> (R:int->int->bool)
                   ((iproduct:(A->bool)->(A->int)->int) (s:A->bool)
                   (f:A->int))
                   ((iproduct:(A->bool)->(A->int)->int) (s:A->bool)
                   (g:A->int))) [2]
  proof
    let R be int->int->bool;
    (!(m:int) (n:int).
         (R:int->int->bool) (m:int) (n:int)
         ==> (!(m':int) (n':int).
                  (R:int->int->bool) (m':int) (n':int)
                  ==> (R:int->int->bool)
                      ((int_mul:int->int->int) (m:int) (m':int))
                      ((int_mul:int->int->int) (n:int) (n':int))))
    ==> (!(f:A->int) (g:A->int) (s:A->bool).
             (FINITE:(A->bool)->bool) (s:A->bool)
             ==> ~((s:A->bool) = {})
             ==> (!(i:A).
                      (i:A) IN (s:A->bool)
                      ==> (R:int->int->bool) ((f:A->int) (i:A))
                          ((g:A->int) (i:A)))
             ==> (R:int->int->bool)
                 ((iproduct:(A->bool)->(A->int)->int) (s:A->bool)
                 (f:A->int))
                 ((iproduct:(A->bool)->(A->int)->int) (s:A->bool)
                 (g:A->int))) [3]
    proof
      assume !(m:int) (n:int).
                 (R:int->int->bool) (m:int) (n:int)
                 ==> (!(m':int) (n':int).
                          (R:int->int->bool) (m':int) (n':int)
                          ==> (R:int->int->bool)
                              ((int_mul:int->int->int) (m:int)
                              (m':int))
                              ((int_mul:int->int->int) (n:int)
                              (n':int))) [4];
      ((!(x1:int) (y1:int) (x2:int) (y2:int).
            (R:int->int->bool) (x1:int) (x2:int) /\
            (R:int->int->bool) (y1:int) (y2:int)
            ==> (R:int->int->bool)
                ((int_mul:int->int->int) (x1:int) (y1:int))
                ((int_mul:int->int->int) (x2:int) (y2:int)))
       ==> (!(f:A->int) (g:A->int) (s:A->bool).
                (FINITE:(A->bool)->bool) (s:A->bool) /\
                ~((s:A->bool) = {}) /\
                (!(x:A).
                     (x:A) IN (s:A->bool)
                     ==> (R:int->int->bool) ((f:A->int) (x:A))
                         ((g:A->int) (x:A)))
                ==> (R:int->int->bool)
                    ((iproduct:(A->bool)->(A->int)->int) (s:A->bool)
                    (f:A->int))
                    ((iproduct:(A->bool)->(A->int)->int) (s:A->bool)
                    (g:A->int))))
      ==> (!(f:A->int) (g:A->int) (s:A->bool).
               (FINITE:(A->bool)->bool) (s:A->bool)
               ==> ~((s:A->bool) = {})
               ==> (!(i:A).
                        (i:A) IN (s:A->bool)
                        ==> (R:int->int->bool) ((f:A->int) (i:A))
                            ((g:A->int) (i:A)))
               ==> (R:int->int->bool)
                   ((iproduct:(A->bool)->(A->int)->int) (s:A->bool)
                   (f:A->int))
                   ((iproduct:(A->bool)->(A->int)->int) (s:A->bool)
                   (g:A->int))) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),4;
      ((!(x1:int) (y1:int) (x2:int) (y2:int).
            (R:int->int->bool) (x1:int) (x2:int) /\
            (R:int->int->bool) (y1:int) (y2:int)
            ==> (R:int->int->bool)
                ((int_mul:int->int->int) (x1:int) (y1:int))
                ((int_mul:int->int->int) (x2:int) (y2:int)))
       ==> (!(f:A->int) (g:A->int) (s:A->bool).
                (FINITE:(A->bool)->bool) (s:A->bool) /\
                ~((s:A->bool) = {}) /\
                (!(x:A).
                     (x:A) IN (s:A->bool)
                     ==> (R:int->int->bool) ((f:A->int) (x:A))
                         ((g:A->int) (x:A)))
                ==> (R:int->int->bool)
                    ((iterate:(int->int->int)->(A->bool)->(A->int)->int)
                     (int_mul:int->int->int)
                     (s:A->bool)
                    (f:A->int))
                    ((iterate:(int->int->int)->(A->bool)->(A->int)->int)
                     (int_mul:int->int->int)
                     (s:A->bool)
                    (g:A->int))))
      ==> (!(f:A->int) (g:A->int) (s:A->bool).
               (FINITE:(A->bool)->bool) (s:A->bool)
               ==> ~((s:A->bool) = {})
               ==> (!(i:A).
                        (i:A) IN (s:A->bool)
                        ==> (R:int->int->bool) ((f:A->int) (i:A))
                            ((g:A->int) (i:A)))
               ==> (R:int->int->bool)
                   ((iproduct:(A->bool)->(A->int)->int) (s:A->bool)
                   (f:A->int))
                   ((iproduct:(A->bool)->(A->int)->int) (s:A->bool)
                   (g:A->int))) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [GSYM iproduct; NEUTRAL_INT_MUL]),4,5;
    qed by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (ISPEC (parse_term "R:int->int->bool")
     (MATCH_MP ITERATE_RELATED_NONEMPTY MONOIDAL_INT_MUL))),4,6;
  qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT DISCH_TAC),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),2;
|miz}));;

let IPRODUCT_CLAUSES_LEFT = Miz3_inline.prove
 (`!f m n. m <= n ==> iproduct(m..n) f = f(m) * iproduct(m+1..n) f`,
  ("@binding:Library/products.ml:590:4:IPRODUCT_CLAUSES_LEFT:0", {miz|!(f:num->int) (m:num) (n:num).
    (m:num) <= (n:num)
    ==> (iproduct:(num->bool)->(num->int)->int) ((m:num)..(n:num))
        (f:num->int) =
        (int_mul:int->int->int) ((f:num->int) (m:num))
        ((iproduct:(num->bool)->(num->int)->int) ((m:num) + 1..(n:num))
        (f:num->int)) [1]
proof
  !(f:num->int) (m:num) (n:num).
      (m:num) <= (n:num)
      ==> (if (m:num) + 1 <= (m:num)
           then (iproduct:(num->bool)->(num->int)->int)
                ((m:num) + 1..(n:num))
                (f:num->int)
           else (int_mul:int->int->int) ((f:num->int) (m:num))
                ((iproduct:(num->bool)->(num->int)->int)
                 ((m:num) + 1..(n:num))
                (f:num->int))) =
          (int_mul:int->int->int) ((f:num->int) (m:num))
          ((iproduct:(num->bool)->(num->int)->int)
           ((m:num) + 1..(n:num))
          (f:num->int)) [2] by ARITH_TAC;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [GSYM NUMSEG_LREC; IPRODUCT_CLAUSES; FINITE_NUMSEG; IN_NUMSEG]),2;
|miz}));;

let IPRODUCT_CLAUSES_RIGHT = Miz3_inline.prove
 (`!f m n. 0 < n /\ m <= n ==> iproduct(m..n) f = iproduct(m..n-1) f * f(n)`,
  ("@binding:Library/products.ml:595:4:IPRODUCT_CLAUSES_RIGHT:0", {miz|!(f:num->int) (m:num) (n:num).
    0 < (n:num) /\ (m:num) <= (n:num)
    ==> (iproduct:(num->bool)->(num->int)->int) ((m:num)..(n:num))
        (f:num->int) =
        (int_mul:int->int->int)
        ((iproduct:(num->bool)->(num->int)->int) ((m:num)..(n:num) - 1)
        (f:num->int))
        ((f:num->int) (n:num)) [1]
proof
  let f be num->int;
  !(m:num) (n:num).
      0 < (n:num) /\ (m:num) <= (n:num)
      ==> (iproduct:(num->bool)->(num->int)->int) ((m:num)..(n:num))
          (f:num->int) =
          (int_mul:int->int->int)
          ((iproduct:(num->bool)->(num->int)->int)
           ((m:num)..(n:num) - 1)
          (f:num->int))
          ((f:num->int) (n:num)) [2]
  proof
    let m be num;
    0 < 0 /\ (m:num) <= 0
    ==> (iproduct:(num->bool)->(num->int)->int) ((m:num)..0)
        (f:num->int) =
        (int_mul:int->int->int)
        ((iproduct:(num->bool)->(num->int)->int) ((m:num)..0 - 1)
        (f:num->int))
        ((f:num->int) 0) [3]
      by SIMP_TAC [LT_REFL; IPRODUCT_CLAUSES_NUMSEG; SUC_SUB1];
    !(n:num).
        (0 < (n:num) /\ (m:num) <= (n:num)
         ==> (iproduct:(num->bool)->(num->int)->int) ((m:num)..(n:num))
             (f:num->int) =
             (int_mul:int->int->int)
             ((iproduct:(num->bool)->(num->int)->int)
              ((m:num)..(n:num) - 1)
             (f:num->int))
             ((f:num->int) (n:num)))
        ==> 0 < (SUC:num->num) (n:num) /\
            (m:num) <= (SUC:num->num) (n:num)
        ==> (iproduct:(num->bool)->(num->int)->int)
            ((m:num)..(SUC:num->num) (n:num))
            (f:num->int) =
            (int_mul:int->int->int)
            ((iproduct:(num->bool)->(num->int)->int)
             ((m:num)..(SUC:num->num) (n:num) - 1)
            (f:num->int))
            ((f:num->int) ((SUC:num->num) (n:num))) [4]
    proof
      let n be num;
      assume 0 < (n:num) /\ (m:num) <= (n:num)
             ==> (iproduct:(num->bool)->(num->int)->int)
                 ((m:num)..(n:num))
                 (f:num->int) =
                 (int_mul:int->int->int)
                 ((iproduct:(num->bool)->(num->int)->int)
                  ((m:num)..(n:num) - 1)
                 (f:num->int))
                 ((f:num->int) (n:num)) [5];
    qed
      by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [LT_REFL; IPRODUCT_CLAUSES_NUMSEG; SUC_SUB1]),5;
  qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let INT_OF_NUM_NPRODUCT = Miz3_inline.prove
 (`!f:A->num s. FINITE s ==> &(nproduct s f) = iproduct s (\x. &(f x))`,
  ("@binding:Library/products.ml:600:4:INT_OF_NUM_NPRODUCT:0", {miz|!(f:A->num) (s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool)
    ==> (int_of_num:num->int)((nproduct:(A->bool)->(A->num)->num)
                              (s:A->bool)
                             (f:A->num)) =
        (iproduct:(A->bool)->(A->int)->int) (s:A->bool)
        (\(x:A). (int_of_num:num->int)((f:A->num) (x:A))) [1]
proof
  let f be A->num;
  (int_of_num:num->int)((nproduct:(A->bool)->(A->num)->num) {}
                       (f:A->num)) =
  (iproduct:(A->bool)->(A->int)->int) {}
  (\(x:A). (int_of_num:num->int)((f:A->num) (x:A))) /\
  (!(x:A) (s:A->bool).
       (int_of_num:num->int)((nproduct:(A->bool)->(A->num)->num)
                             (s:A->bool)
                            (f:A->num)) =
       (iproduct:(A->bool)->(A->int)->int) (s:A->bool)
       (\(x:A). (int_of_num:num->int)((f:A->num) (x:A))) /\
       ~((x:A) IN (s:A->bool)) /\
       (FINITE:(A->bool)->bool) (s:A->bool)
       ==> (int_of_num:num->int)((nproduct:(A->bool)->(A->num)->num)
                                 ((x:A) INSERT (s:A->bool))
                                (f:A->num)) =
           (iproduct:(A->bool)->(A->int)->int)
           ((x:A) INSERT (s:A->bool))
           (\(x:A). (int_of_num:num->int)((f:A->num) (x:A)))) [2]
    by SIMP_TAC [IPRODUCT_CLAUSES; NPRODUCT_CLAUSES; GSYM INT_OF_NUM_MUL];
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),2;
|miz}));;

let IPRODUCT_SUPERSET = Miz3_inline.prove
 (`!f:A->int u v.
        u SUBSET v /\ (!x. x IN v /\ ~(x IN u) ==> f(x) = &1)
        ==> iproduct v f = iproduct u f`,
  ("@binding:Library/products.ml:605:4:IPRODUCT_SUPERSET:0", {miz|!(f:A->int) (u:A->bool) (v:A->bool).
    (u:A->bool) SUBSET (v:A->bool) /\
    (!(x:A).
         (x:A) IN (v:A->bool) /\ ~((x:A) IN (u:A->bool))
         ==> (f:A->int) (x:A) = (int_of_num:num->int)1)
    ==> (iproduct:(A->bool)->(A->int)->int) (v:A->bool) (f:A->int) =
        (iproduct:(A->bool)->(A->int)->int) (u:A->bool) (f:A->int) [1] by SIMP_TAC [iproduct; GSYM NEUTRAL_INT_MUL; ITERATE_SUPERSET; MONOIDAL_INT_MUL];
|miz}));;

let IPRODUCT_UNIV = Miz3_inline.prove
 (`!f:A->int s.
        support ( * ) f (:A) SUBSET s ==> iproduct s f = iproduct (:A) f`,
  ("@binding:Library/products.ml:612:4:IPRODUCT_UNIV:0", {miz|!(f:A->int) (s:A->bool).
    (support:(int->int->int)->(A->int)->(A->bool)->A->bool)
    (int_mul:int->int->int)
    (f:A->int)
    (:A) SUBSET
    (s:A->bool)
    ==> (iproduct:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int) =
        (iproduct:(A->bool)->(A->int)->int) (:A) (f:A->int) [1]
proof
  (monoidal:(int->int->int)->bool) (int_mul:int->int->int) [2]
    by REWRITE_TAC [MONOIDAL_INT_MUL];
  !(f:A->int) (s:A->bool).
      (support:(int->int->int)->(A->int)->(A->bool)->A->bool)
      (int_mul:int->int->int)
      (f:A->int)
      (:A) SUBSET
      (s:A->bool)
      ==> (iterate:(int->int->int)->(A->bool)->(A->int)->int)
          (int_mul:int->int->int)
          (s:A->bool)
          (f:A->int) =
          (iterate:(int->int->int)->(A->bool)->(A->int)->int)
          (int_mul:int->int->int)
          (:A)
          (f:A->int) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC ITERATE_UNIV),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [iproduct]),3;
|miz}));;

let IPRODUCT_PAIR = Miz3_inline.prove
 (`!f m n. iproduct(2*m..2*n+1) f = iproduct(m..n) (\i. f(2*i) * f(2*i+1))`,
  ("@binding:Library/products.ml:618:4:IPRODUCT_PAIR:0", {miz|!(f:num->int) (m:num) (n:num).
    (iproduct:(num->bool)->(num->int)->int)
    (2 * (m:num)..2 * (n:num) + 1)
    (f:num->int) =
    (iproduct:(num->bool)->(num->int)->int) ((m:num)..(n:num))
    (\(i:num).
         (int_mul:int->int->int) ((f:num->int) (2 * (i:num)))
         ((f:num->int) (2 * (i:num) + 1))) [1]
proof
  (!(f:num->int) (m:num) (n:num).
       (iterate:(int->int->int)->(num->bool)->(num->int)->int)
       (int_mul:int->int->int)
       (2 * (m:num)..2 * (n:num) + 1)
       (f:num->int) =
       (iterate:(int->int->int)->(num->bool)->(num->int)->int)
       (int_mul:int->int->int)
       ((m:num)..(n:num))
       (\(i:num).
            (int_mul:int->int->int) ((f:num->int) (2 * (i:num)))
            ((f:num->int) (2 * (i:num) + 1))))
  ==> (!(f:num->int) (m:num) (n:num).
           (iproduct:(num->bool)->(num->int)->int)
           (2 * (m:num)..2 * (n:num) + 1)
           (f:num->int) =
           (iproduct:(num->bool)->(num->int)->int) ((m:num)..(n:num))
           (\(i:num).
                (int_mul:int->int->int) ((f:num->int) (2 * (i:num)))
                ((f:num->int) (2 * (i:num) + 1)))) [2]
    by REWRITE_TAC [iproduct; NEUTRAL_INT_MUL];
qed
  by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (MATCH_MP ITERATE_PAIR MONOIDAL_INT_MUL)),2;
|miz}));;

let IPRODUCT_REFLECT = Miz3_inline.prove
 (`!x m n. iproduct(m..n) x =
           if n < m then &1 else iproduct(0..n-m) (\i. x(n - i))`,
  ("@binding:Library/products.ml:623:4:IPRODUCT_REFLECT:0", {miz|!(x:num->int) (m:num) (n:num).
    (iproduct:(num->bool)->(num->int)->int) ((m:num)..(n:num))
    (x:num->int) =
    (if (n:num) < (m:num)
     then (int_of_num:num->int)1
     else (iproduct:(num->bool)->(num->int)->int)
          (0..(n:num) - (m:num))
          (\(i:num). (x:num->int) ((n:num) - (i:num)))) [1]
proof
  !(m:num) (n:num) (x:num->int).
      (iproduct:(num->bool)->(num->int)->int) ((m:num)..(n:num))
      (x:num->int) =
      (if (n:num) < (m:num)
       then (int_of_num:num->int)1
       else (iproduct:(num->bool)->(num->int)->int)
            (0..(n:num) - (m:num))
            (\(i:num). (x:num->int) ((n:num) - (i:num)))) [2]
  proof
    let m n be num;
    let x be num->int;
    (if (n:num) < (m:num)
     then (neutral:(int->int->int)->int) (int_mul:int->int->int)
     else (iterate:(int->int->int)->(num->bool)->(num->int)->int)
      (int_mul:int->int->int)
      (0..(n:num) - (m:num))
      (\(i:num). (x:num->int) ((n:num) - (i:num)))) =
    (if (n:num) < (m:num)
     then (int_of_num:num->int)1
     else (iterate:(int->int->int)->(num->bool)->(num->int)->int)
      (int_mul:int->int->int)
      (0..(n:num) - (m:num))
      (\(i:num). (x:num->int) ((n:num) - (i:num)))) [3]
      by REWRITE_TAC [NEUTRAL_INT_MUL];
    (iterate:(int->int->int)->(num->bool)->(num->int)->int)
    (int_mul:int->int->int)
    ((m:num)..(n:num))
    (x:num->int) =
    (if (n:num) < (m:num)
     then (int_of_num:num->int)1
     else (iterate:(int->int->int)->(num->bool)->(num->int)->int)
          (int_mul:int->int->int)
          (0..(n:num) - (m:num))
          (\(i:num). (x:num->int) ((n:num) - (i:num)))) [4]
      by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [MATCH_MP ITERATE_REFLECT MONOIDAL_INT_MUL]),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [iproduct]),4;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let IPRODUCT_DELETE = Miz3_inline.prove
 (`!f s a.
    FINITE s /\ a IN s ==> f(a) * iproduct(s DELETE a) f = iproduct s f`,
  ("@binding:Library/products.ml:630:4:IPRODUCT_DELETE:0", {miz|!(f:?207433->int) (s:?207433->bool) (a:?207433). (FINITE s /\ a IN s ==> f a * iproduct (s DELETE a) f = iproduct s f) by SIMP_TAC [iproduct; ITERATE_DELETE; MONOIDAL_INT_MUL];
|miz}));;

let IPRODUCT_DELTA = Miz3_inline.prove
 (`!s a. iproduct s (\x. if x = a then b else &1) =
         (if a IN s then b else &1)`,
  ("@binding:Library/products.ml:635:4:IPRODUCT_DELTA:0", {miz|parameter b be int;
!(s:?207474->bool) (a:?207474). (iproduct s (\x. if x = a then b else &1) = (if a IN s then b else &1)) by (REWRITE_TAC [iproduct; GSYM NEUTRAL_INT_MUL] THEN SIMP_TAC [ITERATE_DELTA; MONOIDAL_INT_MUL]);
|miz}));;

let INT_POW_NSUM = Miz3_inline.prove
 (`!x n s:A->bool.
        FINITE s ==> x pow (nsum s n) = iproduct s (\i. x pow n i)`,
  ("@binding:Library/products.ml:641:4:INT_POW_NSUM:0", {miz|!(x:int) (n:A->num) (s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool)
    ==> (int_pow:int->num->int) (x:int)
        ((nsum:(A->bool)->(A->num)->num) (s:A->bool) (n:A->num)) =
        (iproduct:(A->bool)->(A->int)->int) (s:A->bool)
        (\(i:A). (int_pow:int->num->int) (x:int) ((n:A->num) (i:A))) [1]
proof
  let x be int;
  !(n:A->num) (s:A->bool).
      (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (int_pow:int->num->int) (x:int)
          ((nsum:(A->bool)->(A->num)->num) (s:A->bool) (n:A->num)) =
          (iproduct:(A->bool)->(A->int)->int) (s:A->bool)
          (\(i:A). (int_pow:int->num->int) (x:int) ((n:A->num) (i:A))) [2]
  proof
    let n be A->num;
    (int_pow:int->num->int) (x:int)
    ((nsum:(A->bool)->(A->num)->num) {} (n:A->num)) =
    (iproduct:(A->bool)->(A->int)->int) {}
    (\(i:A). (int_pow:int->num->int) (x:int) ((n:A->num) (i:A))) /\
    (!(x':A) (s:A->bool).
    (int_pow:int->num->int) (x:int)
    ((nsum:(A->bool)->(A->num)->num) (s:A->bool) (n:A->num)) =
    (iproduct:(A->bool)->(A->int)->int) (s:A->bool)
    (\(i:A). (int_pow:int->num->int) (x:int) ((n:A->num) (i:A))) /\
    ~((x':A) IN (s:A->bool)) /\
    (FINITE:(A->bool)->bool) (s:A->bool)
    ==> (int_pow:int->num->int) (x:int)
    ((nsum:(A->bool)->(A->num)->num) ((x':A) INSERT (s:A->bool))
    (n:A->num)) =
    (iproduct:(A->bool)->(A->int)->int) ((x':A) INSERT (s:A->bool))
    (\(i:A). (int_pow:int->num->int) (x:int) ((n:A->num) (i:A)))) [3]
      by SIMP_TAC [NSUM_CLAUSES; IPRODUCT_CLAUSES; INT_POW; INT_POW_ADD];
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let th = Miz3_inline.prove
   (`(!f g s.   (!x. x IN s ==> f(x) = g(x))
                ==> iproduct s (\i. f(i)) = iproduct s g) /\
     (!f g a b. (!i. a <= i /\ i <= b ==> f(i) = g(i))
                ==> iproduct(a..b) (\i. f(i)) = iproduct(a..b) g) /\
     (!f g p.   (!x. p x ==> f x = g x)
                ==> iproduct {y | p y} (\i. f(i)) = iproduct {y | p y} g)`,
    ("@binding:Library/products.ml:647:9:__miz3_local_26575:0", {miz|((((/\) :bool->bool->bool)
  (((!) :((?207552->int)->bool)->bool)
   (\(f :?207552->int).
    (((!) :((?207552->int)->bool)->bool)
     (\(g :?207552->int).
      (((!) :((?207552->bool)->bool)->bool)
       (\(s :?207552->bool).
        ((((==>) :bool->bool->bool)
          (((!) :(?207552->bool)->bool)
           (\(x :?207552).
            ((((==>) :bool->bool->bool)
              ((((IN) :?207552->(?207552->bool)->bool) (x :?207552))
               (s :?207552->bool)))
             ((((=) :int->int->bool) ((f :?207552->int) (x :?207552)))
              ((g :?207552->int) (x :?207552)))))))
         ((((=) :int->int->bool)
           (((iproduct :(?207552->bool)->(?207552->int)->int)
             (s :?207552->bool))
            (\(i :?207552). ((f :?207552->int) (i :?207552)))))
          (((iproduct :(?207552->bool)->(?207552->int)->int)
            (s :?207552->bool)) (g :?207552->int)))))))))))
 ((((/\) :bool->bool->bool)
   (((!) :((num->int)->bool)->bool)
    (\(f :num->int).
     (((!) :((num->int)->bool)->bool)
      (\(g :num->int).
       (((!) :(num->bool)->bool)
        (\(a :num).
         (((!) :(num->bool)->bool)
          (\(b :num).
           ((((==>) :bool->bool->bool)
             (((!) :(num->bool)->bool)
              (\(i :num).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((<=) :num->num->bool) (a :num)) (i :num)))
                  ((((<=) :num->num->bool) (i :num)) (b :num))))
                ((((=) :int->int->bool) ((f :num->int) (i :num)))
                 ((g :num->int) (i :num)))))))
            ((((=) :int->int->bool)
              (((iproduct :(num->bool)->(num->int)->int)
                ((((..) :num->num->num->bool) (a :num)) (b :num)))
               (\(i :num). ((f :num->int) (i :num)))))
             (((iproduct :(num->bool)->(num->int)->int)
               ((((..) :num->num->num->bool) (a :num)) (b :num)))
              (g :num->int)))))))))))))
  (((!) :((?207670->int)->bool)->bool)
   (\(f :?207670->int).
    (((!) :((?207670->int)->bool)->bool)
     (\(g :?207670->int).
      (((!) :((?207670->bool)->bool)->bool)
       (\(p :?207670->bool).
        ((((==>) :bool->bool->bool)
          (((!) :(?207670->bool)->bool)
           (\(x :?207670).
            ((((==>) :bool->bool->bool)
              ((p :?207670->bool) (x :?207670)))
             ((((=) :int->int->bool) ((f :?207670->int) (x :?207670)))
              ((g :?207670->int) (x :?207670)))))))
         ((((=) :int->int->bool)
           (((iproduct :(?207670->bool)->(?207670->int)->int)
             ((GSPEC :(?207670->bool)->?207670->bool)
              (\(v :?207670).
               (((?) :(?207670->bool)->bool)
                (\(y :?207670).
                 ((((SETSPEC :?207670->bool->?207670->bool)
                    (v :?207670)) ((p :?207670->bool) (y :?207670)))
                  (y :?207670)))))))
            (\(i :?207670). ((f :?207670->int) (i :?207670)))))
          (((iproduct :(?207670->bool)->(?207670->int)->int)
            ((GSPEC :(?207670->bool)->?207670->bool)
             (\(v :?207670).
              (((?) :(?207670->bool)->bool)
               (\(y :?207670).
                ((((SETSPEC :?207670->bool->?207670->bool)
                   (v :?207670)) ((p :?207670->bool) (y :?207670)))
                 (y :?207670))))))) (g :?207670->int)))))))))))) [1]
proof
  !(f:?207552->int) (g:?207552->int) (s:?207552->bool).
      (!(x:?207552).
           (x:?207552) IN (s:?207552->bool)
           ==> (f:?207552->int) (x:?207552) =
               (g:?207552->int) (x:?207552))
      ==> (iproduct:(?207552->bool)->(?207552->int)->int)
          (s:?207552->bool)
          (\(i:?207552). (f:?207552->int) (i:?207552)) =
          (iproduct:(?207552->bool)->(?207552->int)->int)
          (s:?207552->bool)
          (g:?207552->int) [2]
  proof
    let f g be ?207552->int;
    let s be ?207552->bool;
    assume !(x:?207552).
               (x:?207552) IN (s:?207552->bool)
               ==> (f:?207552->int) (x:?207552) =
                   (g:?207552->int) (x:?207552) [3];
    !(x:?207552).
        (x:?207552) IN (s:?207552->bool)
        ==> (\(i:?207552). (f:?207552->int) (i:?207552)) (x:?207552) =
            (g:?207552->int) (x:?207552) [4]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [IN_ELIM_THM; IN_NUMSEG])),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC IPRODUCT_EQ),3,4;
  !(f:num->int) (g:num->int) (a:num) (b:num).
      (!(i:num).
           (a:num) <= (i:num) /\ (i:num) <= (b:num)
           ==> (f:num->int) (i:num) = (g:num->int) (i:num))
      ==> (iproduct:(num->bool)->(num->int)->int) ((a:num)..(b:num))
          (\(i:num). (f:num->int) (i:num)) =
          (iproduct:(num->bool)->(num->int)->int) ((a:num)..(b:num))
          (g:num->int) [5]
  proof
    let f g be num->int;
    let a b be num;
    assume !(i:num).
               (a:num) <= (i:num) /\ (i:num) <= (b:num)
               ==> (f:num->int) (i:num) = (g:num->int) (i:num) [6];
    !(x:num).
        (x:num) IN (a:num)..(b:num)
        ==> (\(i:num). (f:num->int) (i:num)) (x:num) =
            (g:num->int) (x:num) [7]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [IN_ELIM_THM; IN_NUMSEG])),6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC IPRODUCT_EQ),6,7;
  (((!) :((?207670->int)->bool)->bool)
   (\(f :?207670->int).
    (((!) :((?207670->int)->bool)->bool)
     (\(g :?207670->int).
      (((!) :((?207670->bool)->bool)->bool)
       (\(p :?207670->bool).
        ((((==>) :bool->bool->bool)
          (((!) :(?207670->bool)->bool)
           (\(x :?207670).
            ((((==>) :bool->bool->bool)
              ((p :?207670->bool) (x :?207670)))
             ((((=) :int->int->bool) ((f :?207670->int) (x :?207670)))
              ((g :?207670->int) (x :?207670)))))))
         ((((=) :int->int->bool)
           (((iproduct :(?207670->bool)->(?207670->int)->int)
             ((GSPEC :(?207670->bool)->?207670->bool)
              (\(v :?207670).
               (((?) :(?207670->bool)->bool)
                (\(y :?207670).
                 ((((SETSPEC :?207670->bool->?207670->bool)
                    (v :?207670)) ((p :?207670->bool) (y :?207670)))
                  (y :?207670)))))))
            (\(i :?207670). ((f :?207670->int) (i :?207670)))))
          (((iproduct :(?207670->bool)->(?207670->int)->int)
            ((GSPEC :(?207670->bool)->?207670->bool)
             (\(v :?207670).
              (((?) :(?207670->bool)->bool)
               (\(y :?207670).
                ((((SETSPEC :?207670->bool->?207670->bool)
                   (v :?207670)) ((p :?207670->bool) (y :?207670)))
                 (y :?207670))))))) (g :?207670->int)))))))))) [8]
  proof
    let f g be ?207670->int;
    let p be ?207670->bool;
    assume !(x:?207670).
               (p:?207670->bool) (x:?207670)
               ==> (f:?207670->int) (x:?207670) =
                   (g:?207670->int) (x:?207670) [9];
    !(x:?207670).
        (x:?207670) IN {(y:?207670) | (p:?207670->bool) (y:?207670)}
        ==> (\(i:?207670). (f:?207670->int) (i:?207670)) (x:?207670) =
            (g:?207670->int) (x:?207670) [10]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [IN_ELIM_THM; IN_NUMSEG])),9;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC IPRODUCT_EQ),9,10;
qed by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),2,5,8;
|miz})) in
    extend_basic_congs (map SPEC_ALL (CONJUNCTS th));;

(* ------------------------------------------------------------------------- *)
(* Now products over real numbers.                                           *)
(* ------------------------------------------------------------------------- *)

prioritize_real();;

let PRODUCT_SUPPORT = Miz3_inline.prove
 (`!f s. product (support ( * ) f s) f = product s f`,
  ("@binding:Library/products.ml:664:4:PRODUCT_SUPPORT:0", {miz|!(f:?207694->real) (s:?207694->bool). (product (support (*) f s) f = product s f) by REWRITE_TAC [product; ITERATE_SUPPORT];
|miz}));;

let PRODUCT_UNION = Miz3_inline.prove
 (`!f s t. FINITE s /\ FINITE t /\ DISJOINT s t
           ==> (product (s UNION t) f = product s f * product t f)`,
  ("@binding:Library/products.ml:668:4:PRODUCT_UNION:0", {miz|!(f:?207721->real) (s:?207721->bool) (t:?207721->bool). (FINITE s /\ FINITE t /\ DISJOINT s t
==> product (s UNION t) f = product s f * product t f) by SIMP_TAC [product; ITERATE_UNION; MONOIDAL_REAL_MUL];
|miz}));;

let PRODUCT_IMAGE = Miz3_inline.prove
 (`!f g s. (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
           ==> (product (IMAGE f s) g = product s (g o f))`,
  ("@binding:Library/products.ml:673:4:PRODUCT_IMAGE:0", {miz|!(f:?207802->?207778) (g:?207778->real) (s:?207802->bool). ((forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
==> product (IMAGE f s) g = product s (g o f))
proof
  forall (f:?207802->?207778) (g:?207778->real) (s:?207802->bool).
      (forall (x:?207802) (y:?207802).
           (x:?207802) IN (s:?207802->bool) /\
           (y:?207802) IN (s:?207802->bool) /\
           (f:?207802->?207778) (x:?207802) =
           (f:?207802->?207778) (y:?207802)
           ==> (x:?207802) = (y:?207802))
      ==> (iterate:(real->real->real)->(?207778->bool)->(?207778->real)->real)
          (*)
          ((IMAGE:(?207802->?207778)->(?207802->bool)->?207778->bool)
           (f:?207802->?207778)
          (s:?207802->bool))
          (g:?207778->real) =
          (iterate:(real->real->real)->(?207802->bool)->(?207802->real)->real)
          (*)
          (s:?207802->bool)
          ((g:?207778->real) o (f:?207802->?207778)) [sufficient]
  proof
    monoidal (*) [sufficient2] by REWRITE_TAC [MONOIDAL_REAL_MUL];
  qed by MATCH_MP_TAC ITERATE_IMAGE, sufficient2;
qed by REWRITE_TAC [product; GSYM NEUTRAL_REAL_MUL], sufficient;
|miz}));;

let PRODUCT_INJECTION = Miz3_inline.prove
 (`!f p s. FINITE s /\
           (!x. x IN s ==> p x IN s) /\
           (!x y. x IN s /\ y IN s /\ p x = p y ==> x = y)
           ==> product s (f o p) = product s f`,
  ("@binding:Library/products.ml:679:4:PRODUCT_INJECTION:0", {miz|!(f:?207875->real) (p:?207875->?207875) (s:?207875->bool). (FINITE s /\
(forall x. x IN s ==> p x IN s) /\
(forall x y. x IN s /\ y IN s /\ p x = p y ==> x = y)
==> product s (f o p) = product s f)
proof
  forall (f:?207875->real) (p:?207875->?207875) (s:?207875->bool).
      (FINITE:(?207875->bool)->bool) (s:?207875->bool) /\
      (forall (x:?207875).
           (x:?207875) IN (s:?207875->bool)
           ==> (p:?207875->?207875) (x:?207875) IN (s:?207875->bool)) /\
      (forall (x:?207875) (y:?207875).
           (x:?207875) IN (s:?207875->bool) /\
           (y:?207875) IN (s:?207875->bool) /\
           (p:?207875->?207875) (x:?207875) =
           (p:?207875->?207875) (y:?207875)
           ==> (x:?207875) = (y:?207875))
      ==> (iterate:(real->real->real)->(?207875->bool)->(?207875->real)->real)
          (*)
          (s:?207875->bool)
          ((f:?207875->real) o (p:?207875->?207875)) =
          (iterate:(real->real->real)->(?207875->bool)->(?207875->real)->real)
          (*)
          (s:?207875->bool)
          (f:?207875->real) [sufficient]
  proof
    monoidal (*) [sufficient2] by REWRITE_TAC [MONOIDAL_REAL_MUL];
  qed by MATCH_MP_TAC ITERATE_INJECTION, sufficient2;
qed by REWRITE_TAC [product], sufficient;
|miz}));;

let PRODUCT_ADD_SPLIT = Miz3_inline.prove
 (`!f m n p.
        m <= n + 1
        ==> (product (m..(n+p)) f = product(m..n) f * product(n+1..n+p) f)`,
  ("@binding:Library/products.ml:687:4:PRODUCT_ADD_SPLIT:0", {miz|!(f:num->real) (m:num) (n:num) (p:num).
    (m:num) <= (n:num) + 1
    ==> (product:(num->bool)->(num->real)->real)
        ((m:num)..(n:num) + (p:num))
        (f:num->real) =
        (real_mul:real->real->real)
        ((product:(num->bool)->(num->real)->real) ((m:num)..(n:num))
        (f:num->real))
        ((product:(num->bool)->(num->real)->real)
         ((n:num) + 1..(n:num) + (p:num))
        (f:num->real)) [1] by SIMP_TAC
  [NUMSEG_ADD_SPLIT;
  PRODUCT_UNION;
  DISJOINT_NUMSEG;
  FINITE_NUMSEG;
  ARITH_RULE (parse_term "x < x + 1")];
|miz}));;

let PRODUCT_POS_LE = Miz3_inline.prove
 (`!f s. FINITE s /\ (!x. x IN s ==> &0 <= f x) ==> &0 <= product s f`,
  ("@binding:Library/products.ml:694:4:PRODUCT_POS_LE:0", {miz|!(f:?207971->real) (s:?207971->bool). (FINITE s /\ (forall x. x IN s ==> &0 <= f x) ==> &0 <= product s f)
proof
  let f be ?207971->real;
  forall s.
      FINITE s ==> (forall x. x IN s ==> &0 <= f x) ==> &0 <= product s f [sufficient]
  proof
    ((forall x. x IN {} ==> &0 <= f x) ==> &0 <= product {} f) /\
    (forall x s.
         ((forall x. x IN s ==> &0 <= f x) ==> &0 <= product s f) /\
         ~(x IN s) /\
         FINITE s
         ==> (forall x'. x' IN x INSERT s ==> &0 <= f x')
         ==> &0 <= product (x INSERT s) f) [sufficient2] by SIMP_TAC [PRODUCT_CLAUSES; REAL_POS; IN_INSERT; REAL_LE_MUL];
  qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let PRODUCT_POS_LE_NUMSEG = Miz3_inline.prove
 (`!f m n. (!x. m <= x /\ x <= n ==> &0 <= f x) ==> &0 <= product(m..n) f`,
  ("@binding:Library/products.ml:700:4:PRODUCT_POS_LE_NUMSEG:0", {miz|!(f:num->real) (m:num) (n:num).
    (!(x:num).
         (m:num) <= (x:num) /\ (x:num) <= (n:num)
         ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
             ((f:num->real) (x:num)))
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((product:(num->bool)->(num->real)->real) ((m:num)..(n:num))
        (f:num->real)) [1] by SIMP_TAC [PRODUCT_POS_LE; FINITE_NUMSEG; IN_NUMSEG];
|miz}));;

let PRODUCT_POS_LT = Miz3_inline.prove
 (`!f s. FINITE s /\ (!x. x IN s ==> &0 < f x) ==> &0 < product s f`,
  ("@binding:Library/products.ml:704:4:PRODUCT_POS_LT:0", {miz|!(f:?208054->real) (s:?208054->bool). (FINITE s /\ (forall x. x IN s ==> &0 < f x) ==> &0 < product s f)
proof
  let f be ?208054->real;
  forall s.
      FINITE s ==> (forall x. x IN s ==> &0 < f x) ==> &0 < product s f [sufficient]
  proof
    ((forall x. x IN {} ==> &0 < f x) ==> &0 < product {} f) /\
    (forall x s.
         ((forall x. x IN s ==> &0 < f x) ==> &0 < product s f) /\
         ~(x IN s) /\
         FINITE s
         ==> (forall x'. x' IN x INSERT s ==> &0 < f x')
         ==> &0 < product (x INSERT s) f) [sufficient2] by SIMP_TAC [PRODUCT_CLAUSES; REAL_LT_01; IN_INSERT; REAL_LT_MUL];
  qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let PRODUCT_POS_LT_NUMSEG = Miz3_inline.prove
 (`!f m n. (!x. m <= x /\ x <= n ==> &0 < f x) ==> &0 < product(m..n) f`,
  ("@binding:Library/products.ml:710:4:PRODUCT_POS_LT_NUMSEG:0", {miz|!(f:num->real) (m:num) (n:num).
    (!(x:num).
         (m:num) <= (x:num) /\ (x:num) <= (n:num)
         ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
             ((f:num->real) (x:num)))
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((product:(num->bool)->(num->real)->real) ((m:num)..(n:num))
        (f:num->real)) [1] by SIMP_TAC [PRODUCT_POS_LT; FINITE_NUMSEG; IN_NUMSEG];
|miz}));;

let PRODUCT_OFFSET = Miz3_inline.prove
 (`!f m p. product(m+p..n+p) f = product(m..n) (\i. f(i + p))`,
  ("@binding:Library/products.ml:714:4:PRODUCT_OFFSET:0", {miz|parameter n be num;
!(f:num->real) (m:num) (p:num).
    (product:(num->bool)->(num->real)->real)
    ((m:num) + (p:num)..(n:num) + (p:num))
    (f:num->real) =
    (product:(num->bool)->(num->real)->real) ((m:num)..(n:num))
    (\(i:num). (f:num->real) ((i:num) + (p:num))) [1]
proof
  !(f:num->real) (m:num) (p:num).
      (product:(num->bool)->(num->real)->real) ((m:num)..(n:num))
      ((f:num->real) o (\(i:num). (i:num) + (p:num))) =
      (product:(num->bool)->(num->real)->real) ((m:num)..(n:num))
      (\(i:num). (f:num->real) ((i:num) + (p:num))) [2]
    by REWRITE_TAC [o_DEF];
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [NUMSEG_OFFSET_IMAGE; PRODUCT_IMAGE; EQ_ADD_RCANCEL; FINITE_NUMSEG]),2;
|miz}));;

let PRODUCT_SING = Miz3_inline.prove
 (`!f x. product {x} f = f(x)`,
  ("@binding:Library/products.ml:720:4:PRODUCT_SING:0", {miz|!(f:?208165->real) (x:?208165). (product {x} f = f x) by SIMP_TAC [PRODUCT_CLAUSES; FINITE_RULES; NOT_IN_EMPTY; REAL_MUL_RID];
|miz}));;

let PRODUCT_SING_NUMSEG = Miz3_inline.prove
 (`!f n. product(n..n) f = f(n)`,
  ("@binding:Library/products.ml:724:4:PRODUCT_SING_NUMSEG:0", {miz|!(f:num->real) (n:num).
    (product:(num->bool)->(num->real)->real) ((n:num)..(n:num))
    (f:num->real) =
    (f:num->real) (n:num) [1] by REWRITE_TAC [NUMSEG_SING; PRODUCT_SING];
|miz}));;

let PRODUCT_CLAUSES_NUMSEG = Miz3_inline.prove
 (`(!m. product(m..0) f = if m = 0 then f(0) else &1) /\
   (!m n. product(m..SUC n) f = if m <= SUC n then product(m..n) f * f(SUC n)
                                else product(m..n) f)`,
  ("@binding:Library/products.ml:728:4:PRODUCT_CLAUSES_NUMSEG:0", {miz|parameter f be num->real;
(!(m:num).
     (product:(num->bool)->(num->real)->real) ((m:num)..0)
     (f:num->real) =
     (if (m:num) = 0 then (f:num->real) 0 else (real_of_num:num->real)1)) /\
(!(m:num) (n:num).
     (product:(num->bool)->(num->real)->real)
     ((m:num)..(SUC:num->num) (n:num))
     (f:num->real) =
     (if (m:num) <= (SUC:num->num) (n:num)
      then (real_mul:real->real->real)
           ((product:(num->bool)->(num->real)->real) ((m:num)..(n:num))
           (f:num->real))
           ((f:num->real) ((SUC:num->num) (n:num)))
      else (product:(num->bool)->(num->real)->real) ((m:num)..(n:num))
           (f:num->real))) [1]
proof
  !(m:num).
      (product:(num->bool)->(num->real)->real)
      (if (m:num) = 0 then {0} else {})
      (f:num->real) =
      (if (m:num) = 0
       then (f:num->real) 0
       else (real_of_num:num->real)1) [2]
  proof
    let m be num;
    (m:num) = 0
    ==> (product:(num->bool)->(num->real)->real) {0} (f:num->real) =
        (if (T:bool) then (f:num->real) 0 else (real_of_num:num->real)1) [3]
    proof
      assume (m:num) = 0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [PRODUCT_SING; PRODUCT_CLAUSES; FINITE_NUMSEG; IN_NUMSEG]),4;
    ~((m:num) = 0)
    ==> (product:(num->bool)->(num->real)->real) {} (f:num->real) =
        (if (F:bool) then (f:num->real) 0 else (real_of_num:num->real)1) [5]
    proof
      assume ~((m:num) = 0) [6];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [PRODUCT_SING; PRODUCT_CLAUSES; FINITE_NUMSEG; IN_NUMSEG]),6;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,5;
  !(m:num) (n:num).
      (product:(num->bool)->(num->real)->real)
      (if (m:num) <= (SUC:num->num) (n:num)
       then (SUC:num->num) (n:num) INSERT ((m:num)..(n:num))
       else (m:num)..(n:num))
      (f:num->real) =
      (if (m:num) <= (SUC:num->num) (n:num)
       then (real_mul:real->real->real)
            ((product:(num->bool)->(num->real)->real)
             ((m:num)..(n:num))
            (f:num->real))
            ((f:num->real) ((SUC:num->num) (n:num)))
       else (product:(num->bool)->(num->real)->real) ((m:num)..(n:num))
            (f:num->real)) [7]
  proof
    let m n be num;
    (m:num) <= (SUC:num->num) (n:num)
    ==> (product:(num->bool)->(num->real)->real)
        ((SUC:num->num) (n:num) INSERT ((m:num)..(n:num)))
        (f:num->real) =
        (if (T:bool)
         then (real_mul:real->real->real)
              ((product:(num->bool)->(num->real)->real)
               ((m:num)..(n:num))
              (f:num->real))
              ((f:num->real) ((SUC:num->num) (n:num)))
         else (product:(num->bool)->(num->real)->real)
              ((m:num)..(n:num))
              (f:num->real)) [8]
    proof
      assume (m:num) <= (SUC:num->num) (n:num) [9];
      (if (SUC:num->num) (n:num) <= (n:num)
       then (product:(num->bool)->(num->real)->real) ((m:num)..(n:num))
            (f:num->real)
       else (real_mul:real->real->real)
            ((f:num->real) ((SUC:num->num) (n:num)))
            ((product:(num->bool)->(num->real)->real)
             ((m:num)..(n:num))
            (f:num->real))) =
      (real_mul:real->real->real)
      ((product:(num->bool)->(num->real)->real) ((m:num)..(n:num))
      (f:num->real))
      ((f:num->real) ((SUC:num->num) (n:num))) [10]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [ARITH_RULE (parse_term "~(SUC n <= n)"); REAL_MUL_AC]),9;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [PRODUCT_SING; PRODUCT_CLAUSES; FINITE_NUMSEG; IN_NUMSEG]),9,10;
    ~((m:num) <= (SUC:num->num) (n:num))
    ==> (product:(num->bool)->(num->real)->real) ((m:num)..(n:num))
        (f:num->real) =
        (if (F:bool)
         then (real_mul:real->real->real)
              ((product:(num->bool)->(num->real)->real)
               ((m:num)..(n:num))
              (f:num->real))
              ((f:num->real) ((SUC:num->num) (n:num)))
         else (product:(num->bool)->(num->real)->real)
              ((m:num)..(n:num))
              (f:num->real)) [11]
    proof
      assume ~((m:num) <= (SUC:num->num) (n:num)) [12];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [PRODUCT_SING; PRODUCT_CLAUSES; FINITE_NUMSEG; IN_NUMSEG]),12;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),8,11;
  (!(m:num).
       (product:(num->bool)->(num->real)->real)
       (if (m:num) = 0 then {0} else {})
       (f:num->real) =
       (if (m:num) = 0
        then (f:num->real) 0
        else (real_of_num:num->real)1)) /\
  (!(m:num) (n:num).
       (product:(num->bool)->(num->real)->real)
       (if (m:num) <= (SUC:num->num) (n:num)
        then (SUC:num->num) (n:num) INSERT ((m:num)..(n:num))
        else (m:num)..(n:num))
       (f:num->real) =
       (if (m:num) <= (SUC:num->num) (n:num)
        then (real_mul:real->real->real)
             ((product:(num->bool)->(num->real)->real)
              ((m:num)..(n:num))
             (f:num->real))
             ((f:num->real) ((SUC:num->num) (n:num)))
        else (product:(num->bool)->(num->real)->real)
             ((m:num)..(n:num))
             (f:num->real))) [13]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NUMSEG_CLAUSES]),13;
|miz}));;

let PRODUCT_EQ = Miz3_inline.prove
 (`!f g s. (!x. x IN s ==> (f x = g x)) ==> product s f = product s g`,
  ("@binding:Library/products.ml:737:4:PRODUCT_EQ:0", {miz|!(f:?208283->real) (g:?208283->real) (s:?208283->bool). ((forall x. x IN s ==> f x = g x) ==> product s f = product s g)
proof
  forall f g s.
      (forall (x :?208283).
           (x :?208283) IN s ==> f (x :?208283) = g (x :?208283))
      ==> iterate (*) s f = iterate (*) s g [sufficient]
  proof
    monoidal (*) [sufficient2] by REWRITE_TAC [MONOIDAL_REAL_MUL];
  qed by MATCH_MP_TAC ITERATE_EQ, sufficient2;
qed by REWRITE_TAC [product], sufficient;
|miz}));;

let PRODUCT_EQ_NUMSEG = Miz3_inline.prove
 (`!f g m n. (!i. m <= i /\ i <= n ==> (f(i) = g(i)))
             ==> (product(m..n) f = product(m..n) g)`,
  ("@binding:Library/products.ml:742:4:PRODUCT_EQ_NUMSEG:0", {miz|!(f:num->real) (g:num->real) (m:num) (n:num).
    (!(i:num).
         (m:num) <= (i:num) /\ (i:num) <= (n:num)
         ==> (f:num->real) (i:num) = (g:num->real) (i:num))
    ==> (product:(num->bool)->(num->real)->real) ((m:num)..(n:num))
        (f:num->real) =
        (product:(num->bool)->(num->real)->real) ((m:num)..(n:num))
        (g:num->real) [1] by MESON_TAC [PRODUCT_EQ; FINITE_NUMSEG; IN_NUMSEG];
|miz}));;

let PRODUCT_EQ_0 = Miz3_inline.prove
 (`!f s. FINITE s ==> (product s f = &0 <=> ?x. x IN s /\ f(x) = &0)`,
  ("@binding:Library/products.ml:747:4:PRODUCT_EQ_0:0", {miz|!(f:?208379->real) (s:?208379->bool). (FINITE s ==> (product s f = &0 <=> (exists x. x IN s /\ f x = &0)))
proof
  let f be ?208379->real;
  (product {} f = &0 <=> (exists x. x IN {} /\ f x = &0)) /\
  (forall x s.
       (product s f = &0 <=> (exists x. x IN s /\ f x = &0)) /\
       ~(x IN s) /\
       FINITE s
       ==> (product (x INSERT s) f = &0 <=>
            (exists x'. x' IN x INSERT s /\ f x' = &0))) [sufficient] by (SIMP_TAC
    [PRODUCT_CLAUSES;
    REAL_ENTIRE;
    IN_INSERT;
    REAL_OF_NUM_EQ;
    ARITH;
    NOT_IN_EMPTY] THEN MESON_TAC []);
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let PRODUCT_EQ_0_NUMSEG = Miz3_inline.prove
 (`!f m n. product(m..n) f = &0 <=> ?x. m <= x /\ x <= n /\ f(x) = &0`,
  ("@binding:Library/products.ml:754:4:PRODUCT_EQ_0_NUMSEG:0", {miz|!(f:num->real) (m:num) (n:num).
    ((product:(num->bool)->(num->real)->real) ((m:num)..(n:num))
     (f:num->real) =
     (real_of_num:num->real)0) =
    (?(x:num).
         (m:num) <= (x:num) /\
         (x:num) <= (n:num) /\
         (f:num->real) (x:num) = (real_of_num:num->real)0) [1] by SIMP_TAC [PRODUCT_EQ_0; FINITE_NUMSEG; IN_NUMSEG; GSYM CONJ_ASSOC];
|miz}));;

let PRODUCT_RESTRICT = Miz3_inline.prove
 (`!f s. FINITE s
         ==> product s (\i. if i IN s then f i else &1) = product s f`,
  ("@binding:Library/products.ml:758:4:PRODUCT_RESTRICT:0", {miz|!(f:?208455->real) (s:?208455->bool). (FINITE s ==> product s (\i. if i IN s then f i else &1) = product s f)
proof
  let f be ?208455->real;
  let s be ?208455->bool;
  assume FINITE s [hyp];
  forall x. x IN s ==> (\i. if i IN s then f i else &1) x = f x [sufficient] by ASM_SIMP_TAC [];
qed by MATCH_MP_TAC PRODUCT_EQ, sufficient;
|miz}));;

let PRODUCT_RESTRICT_SET = Miz3_inline.prove
 (`!P s f. product {i:A | i IN s /\ P i} f =
           product s (\i. if P i then f i else &1)`,
  ("@binding:Library/products.ml:763:4:PRODUCT_RESTRICT_SET:0", {miz|!(P:A->bool) (s:A->bool) (f:A->real).
    (product:(A->bool)->(A->real)->real)
    {(i:A) | (i:A) IN (s:A->bool) /\ (P:A->bool) (i:A)}
    (f:A->real) =
    (product:(A->bool)->(A->real)->real) (s:A->bool)
    (\(i:A).
         if (P:A->bool) (i:A)
         then (f:A->real) (i:A)
         else (real_of_num:num->real)1) [1]
proof
  (monoidal:(real->real->real)->bool) (real_mul:real->real->real) [2]
    by REWRITE_TAC [MONOIDAL_REAL_MUL];
  !(P:A->bool) (s:A->bool) (f:A->real).
      (iterate:(real->real->real)->(A->bool)->(A->real)->real)
      (real_mul:real->real->real)
      {(i:A) | (i:A) IN (s:A->bool) /\ (P:A->bool) (i:A)}
      (f:A->real) =
      (iterate:(real->real->real)->(A->bool)->(A->real)->real)
      (real_mul:real->real->real)
      (s:A->bool)
      (\(i:A).
           if (P:A->bool) (i:A)
           then (f:A->real) (i:A)
           else (neutral:(real->real->real)->real)
                (real_mul:real->real->real)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC ITERATE_RESTRICT_SET),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [product; GSYM NEUTRAL_REAL_MUL]),3;
|miz}));;

let PRODUCT_LE = Miz3_inline.prove
 (`!f s. FINITE s /\ (!x. x IN s ==> &0 <= f(x) /\ f(x) <= g(x))
         ==> product s f <= product s g`,
  ("@binding:Library/products.ml:769:4:PRODUCT_LE:0", {miz|parameter g be ?208547->real;
forall f s.
    FINITE s /\ (forall x. x IN s ==> &0 <= f x /\ f x <= g x)
    ==> product s f <= product s g
proof
  let f be ?208547->real;
  forall s.
      FINITE s
      ==> (forall x. x IN s ==> &0 <= f x /\ f x <= g x)
      ==> product s f <= product s g [sufficient]
  proof
    ((forall x. x IN {} ==> &0 <= f x /\ f x <= g x)
     ==> product {} f <= product {} g) /\
    (forall x s.
         ((forall x. x IN s ==> &0 <= f x /\ f x <= g x)
          ==> product s f <= product s g) /\
         ~(x IN s) /\
         FINITE s
         ==> (forall x'. x' IN x INSERT s ==> &0 <= f x' /\ f x' <= g x')
         ==> product (x INSERT s) f <= product (x INSERT s) g) [sufficient2] by (SIMP_TAC [IN_INSERT; PRODUCT_CLAUSES; NOT_IN_EMPTY; REAL_LE_REFL] THEN MESON_TAC [REAL_LE_MUL2; PRODUCT_POS_LE]);
  qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let PRODUCT_LE_NUMSEG = Miz3_inline.prove
 (`!f m n. (!i. m <= i /\ i <= n ==> &0 <= f(i) /\ f(i) <= g(i))
           ==> product(m..n) f <= product(m..n) g`,
  ("@binding:Library/products.ml:777:4:PRODUCT_LE_NUMSEG:0", {miz|parameter g be num->real;
!(f:num->real) (m:num) (n:num).
    (!(i:num).
         (m:num) <= (i:num) /\ (i:num) <= (n:num)
         ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
             ((f:num->real) (i:num)) /\
             (real_le:real->real->bool) ((f:num->real) (i:num))
             ((g:num->real) (i:num)))
    ==> (real_le:real->real->bool)
        ((product:(num->bool)->(num->real)->real) ((m:num)..(n:num))
        (f:num->real))
        ((product:(num->bool)->(num->real)->real) ((m:num)..(n:num))
        (g:num->real)) [1] by SIMP_TAC [PRODUCT_LE; FINITE_NUMSEG; IN_NUMSEG];
|miz}));;

let PRODUCT_EQ_1 = Miz3_inline.prove
 (`!f s. (!x:A. x IN s ==> (f(x) = &1)) ==> (product s f = &1)`,
  ("@binding:Library/products.ml:782:4:PRODUCT_EQ_1:0", {miz|!(f:A->real) (s:A->bool).
    (!(x:A).
         (x:A) IN (s:A->bool)
         ==> (f:A->real) (x:A) = (real_of_num:num->real)1)
    ==> (product:(A->bool)->(A->real)->real) (s:A->bool) (f:A->real) =
        (real_of_num:num->real)1 [1]
proof
  !(f:A->real) (s:A->bool).
      (!(x:A).
           (x:A) IN (s:A->bool)
           ==> (f:A->real) (x:A) =
               (neutral:(real->real->real)->real)
               (real_mul:real->real->real))
      ==> (iterate:(real->real->real)->(A->bool)->(A->real)->real)
          (real_mul:real->real->real)
          (s:A->bool)
          (f:A->real) =
          (neutral:(real->real->real)->real)
          (real_mul:real->real->real) [2]
    by SIMP_TAC [ITERATE_EQ_NEUTRAL; MONOIDAL_REAL_MUL];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [product; GSYM NEUTRAL_REAL_MUL]),2;
|miz}));;

let PRODUCT_EQ_1_NUMSEG = Miz3_inline.prove
 (`!f m n. (!i. m <= i /\ i <= n ==> (f(i) = &1)) ==> (product(m..n) f = &1)`,
  ("@binding:Library/products.ml:787:4:PRODUCT_EQ_1_NUMSEG:0", {miz|!(f:num->real) (m:num) (n:num).
    (!(i:num).
         (m:num) <= (i:num) /\ (i:num) <= (n:num)
         ==> (f:num->real) (i:num) = (real_of_num:num->real)1)
    ==> (product:(num->bool)->(num->real)->real) ((m:num)..(n:num))
        (f:num->real) =
        (real_of_num:num->real)1 [1] by SIMP_TAC [PRODUCT_EQ_1; IN_NUMSEG];
|miz}));;

let PRODUCT_MUL_GEN = Miz3_inline.prove
 (`!f g s.
       FINITE {x | x IN s /\ ~(f x = &1)} /\ FINITE {x | x IN s /\ ~(g x = &1)}
       ==> product s (\x. f x * g x) = product s f * product s g`,
  ("@binding:Library/products.ml:791:4:PRODUCT_MUL_GEN:0", {miz|!(f:?208772->real) (g:?208772->real) (s:?208772->bool). (FINITE {x | x IN s /\ ~(f x = &1)} /\
FINITE {x | x IN s /\ ~(g x = &1)}
==> product s (\x. f x * g x) = product s f * product s g)
proof
  forall f g s.
      FINITE (support (*) f s) /\ FINITE (support (*) g s)
      ==> iterate (*) s (\(x :?208772). f (x :?208772) * g (x :?208772)) =
          iterate (*) s f * iterate (*) s g [sufficient]
  proof
    monoidal (*) [sufficient2] by ACCEPT_TAC MONOIDAL_REAL_MUL;
  qed by MATCH_MP_TAC ITERATE_OP_GEN, sufficient2;
qed by REWRITE_TAC [GSYM NEUTRAL_REAL_MUL; GSYM support; product], sufficient;
|miz}));;

let PRODUCT_MUL = Miz3_inline.prove
 (`!f g s. FINITE s ==> product s (\x. f x * g x) = product s f * product s g`,
  ("@binding:Library/products.ml:798:4:PRODUCT_MUL:0", {miz|!(f:?208811->real) (g:?208811->real) (s:?208811->bool). (FINITE s ==> product s (\x. f x * g x) = product s f * product s g)
proof
  let f be ?208811->real;
  let g be ?208811->real;
  product {} (\x. f x * g x) = product {} f * product {} g /\
  (forall x s.
       product s (\x. f x * g x) = product s f * product s g /\
       ~(x IN s) /\
       FINITE s
       ==> product (x INSERT s) (\x. f x * g x) =
           product (x INSERT s) f * product (x INSERT s) g) [sufficient] by SIMP_TAC [PRODUCT_CLAUSES; REAL_MUL_AC; REAL_MUL_LID];
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let PRODUCT_MUL_NUMSEG = Miz3_inline.prove
 (`!f g m n.
     product(m..n) (\x. f x * g x) = product(m..n) f * product(m..n) g`,
  ("@binding:Library/products.ml:803:4:PRODUCT_MUL_NUMSEG:0", {miz|!(f:num->real) (g:num->real) (m:num) (n:num).
    (product:(num->bool)->(num->real)->real) ((m:num)..(n:num))
    (\(x:num).
         (real_mul:real->real->real) ((f:num->real) (x:num))
         ((g:num->real) (x:num))) =
    (real_mul:real->real->real)
    ((product:(num->bool)->(num->real)->real) ((m:num)..(n:num))
    (f:num->real))
    ((product:(num->bool)->(num->real)->real) ((m:num)..(n:num))
    (g:num->real)) [1] by SIMP_TAC [PRODUCT_MUL; FINITE_NUMSEG];
|miz}));;

let PRODUCT_CONST = Miz3_inline.prove
 (`!c s. FINITE s ==> product s (\x. c) = c pow (CARD s)`,
  ("@binding:Library/products.ml:808:4:PRODUCT_CONST:0", {miz|!(c:real) (s:?208886->bool). (FINITE s ==> product s (\x. c) = c pow CARD s)
proof
  let c be real;
  (product :(?208886->bool)->(?208886->real)->real) ({} :?208886->bool)
  (\x. c) =
  c pow CARD ({} :?208886->bool) /\
  (forall x s.
       (product :(?208886->bool)->(?208886->real)->real) s (\x. c) =
       c pow CARD s /\
       ~(x IN s) /\
       FINITE s
       ==> (product :(?208886->bool)->(?208886->real)->real) (x INSERT s)
           (\x. c) =
           c pow CARD (x INSERT s)) [sufficient] by SIMP_TAC [PRODUCT_CLAUSES; CARD_CLAUSES; real_pow];
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let PRODUCT_CONST_NUMSEG = Miz3_inline.prove
 (`!c m n. product (m..n) (\x. c) = c pow ((n + 1) - m)`,
  ("@binding:Library/products.ml:813:4:PRODUCT_CONST_NUMSEG:0", {miz|!(c:real) (m:num) (n:num).
    (product:(num->bool)->(num->real)->real) ((m:num)..(n:num))
    (\(x:num). (c:real)) =
    (real_pow:real->num->real) (c:real) (((n:num) + 1) - (m:num)) [1] by SIMP_TAC [PRODUCT_CONST; CARD_NUMSEG; FINITE_NUMSEG];
|miz}));;

let PRODUCT_CONST_NUMSEG_1 = Miz3_inline.prove
 (`!c n. product(1..n) (\x. c) = c pow n`,
  ("@binding:Library/products.ml:817:4:PRODUCT_CONST_NUMSEG_1:0", {miz|!(c:real) (n:num).
    (product:(num->bool)->(num->real)->real) (1..(n:num))
    (\(x:num). (c:real)) =
    (real_pow:real->num->real) (c:real) (n:num) [1] by SIMP_TAC [PRODUCT_CONST; CARD_NUMSEG_1; FINITE_NUMSEG];
|miz}));;

let PRODUCT_NEG = Miz3_inline.prove
 (`!f s:A->bool.
     FINITE s ==> product s (\i. --(f i)) = --(&1) pow (CARD s) * product s f`,
  ("@binding:Library/products.ml:821:4:PRODUCT_NEG:0", {miz|!(f:A->real) (s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool)
    ==> (product:(A->bool)->(A->real)->real) (s:A->bool)
        (\(i:A). (real_neg:real->real) ((f:A->real) (i:A))) =
        (real_mul:real->real->real)
        ((real_pow:real->num->real)
         ((real_neg:real->real) ((real_of_num:num->real)1))
        ((CARD:(A->bool)->num) (s:A->bool)))
        ((product:(A->bool)->(A->real)->real) (s:A->bool) (f:A->real)) [1]
proof
  !(f:A->real) (s:A->bool).
      (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (product:(A->bool)->(A->real)->real) (s:A->bool)
          (\(i:A). (real_neg:real->real) ((f:A->real) (i:A))) =
          (product:(A->bool)->(A->real)->real) (s:A->bool)
          (\(x:A).
               (real_mul:real->real->real)
               ((real_neg:real->real) ((real_of_num:num->real)1))
               ((f:A->real) (x:A))) [2]
    by REWRITE_TAC [REAL_MUL_LNEG; REAL_MUL_LID];
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [GSYM PRODUCT_CONST; GSYM PRODUCT_MUL]),2;
|miz}));;

let PRODUCT_NEG_NUMSEG = Miz3_inline.prove
 (`!f m n. product(m..n) (\i. --(f i)) =
           --(&1) pow ((n + 1) - m) * product(m..n) f`,
  ("@binding:Library/products.ml:827:4:PRODUCT_NEG_NUMSEG:0", {miz|!(f:num->real) (m:num) (n:num).
    (product:(num->bool)->(num->real)->real) ((m:num)..(n:num))
    (\(i:num). (real_neg:real->real) ((f:num->real) (i:num))) =
    (real_mul:real->real->real)
    ((real_pow:real->num->real)
     ((real_neg:real->real) ((real_of_num:num->real)1))
    (((n:num) + 1) - (m:num)))
    ((product:(num->bool)->(num->real)->real) ((m:num)..(n:num))
    (f:num->real)) [1] by SIMP_TAC [PRODUCT_NEG; CARD_NUMSEG; FINITE_NUMSEG];
|miz}));;

let PRODUCT_NEG_NUMSEG_1 = Miz3_inline.prove
 (`!f n. product(1..n) (\i. --(f i)) = --(&1) pow n * product(1..n) f`,
  ("@binding:Library/products.ml:832:4:PRODUCT_NEG_NUMSEG_1:0", {miz|!(f:num->real) (n:num).
    (product:(num->bool)->(num->real)->real) (1..(n:num))
    (\(i:num). (real_neg:real->real) ((f:num->real) (i:num))) =
    (real_mul:real->real->real)
    ((real_pow:real->num->real)
     ((real_neg:real->real) ((real_of_num:num->real)1))
    (n:num))
    ((product:(num->bool)->(num->real)->real) (1..(n:num))
    (f:num->real)) [1] by REWRITE_TAC [PRODUCT_NEG_NUMSEG; ADD_SUB];
|miz}));;

let PRODUCT_INV = Miz3_inline.prove
 (`!f s. FINITE s ==> product s (\x. inv(f x)) = inv(product s f)`,
  ("@binding:Library/products.ml:836:4:PRODUCT_INV:0", {miz|!(f:?209091->real) (s:?209091->bool). (FINITE s ==> product s (\x. inv (f x)) = inv (product s f))
proof
  let f be ?209091->real;
  product {} (\x. inv (f x)) = inv (product {} f) /\
  (forall x s.
       product s (\x. inv (f x)) = inv (product s f) /\
       ~(x IN s) /\
       FINITE s
       ==> product (x INSERT s) (\x. inv (f x)) =
           inv (product (x INSERT s) f)) [sufficient] by SIMP_TAC [PRODUCT_CLAUSES; REAL_INV_1; REAL_INV_MUL];
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let PRODUCT_DIV = Miz3_inline.prove
 (`!f g s. FINITE s ==> product s (\x. f x / g x) = product s f / product s g`,
  ("@binding:Library/products.ml:841:4:PRODUCT_DIV:0", {miz|!(f:?209124->real) (g:?209124->real) (s:?209124->bool). (FINITE s ==> product s (\x. f x / g x) = product s f / product s g) by SIMP_TAC [real_div; PRODUCT_MUL; PRODUCT_INV];
|miz}));;

let PRODUCT_DIV_NUMSEG = Miz3_inline.prove
 (`!f g m n.
         product(m..n) (\x. f x / g x) = product(m..n) f / product(m..n) g`,
  ("@binding:Library/products.ml:845:4:PRODUCT_DIV_NUMSEG:0", {miz|!(f:num->real) (g:num->real) (m:num) (n:num).
    (product:(num->bool)->(num->real)->real) ((m:num)..(n:num))
    (\(x:num).
         (real_div:real->real->real) ((f:num->real) (x:num))
         ((g:num->real) (x:num))) =
    (real_div:real->real->real)
    ((product:(num->bool)->(num->real)->real) ((m:num)..(n:num))
    (f:num->real))
    ((product:(num->bool)->(num->real)->real) ((m:num)..(n:num))
    (g:num->real)) [1] by SIMP_TAC [PRODUCT_DIV; FINITE_NUMSEG];
|miz}));;

let PRODUCT_ONE = Miz3_inline.prove
 (`!s. product s (\n. &1) = &1`,
  ("@binding:Library/products.ml:850:4:PRODUCT_ONE:0", {miz|!(s:?209188->bool). (product s (\n. &1) = &1) by SIMP_TAC [PRODUCT_EQ_1];
|miz}));;

let PRODUCT_LE_1 = Miz3_inline.prove
 (`!f s. FINITE s /\ (!x. x IN s ==> &0 <= f x /\ f x <= &1)
         ==> product s f <= &1`,
  ("@binding:Library/products.ml:854:4:PRODUCT_LE_1:0", {miz|!(f:?209228->real) (s:?209228->bool). (FINITE s /\ (forall x. x IN s ==> &0 <= f x /\ f x <= &1)
==> product s f <= &1)
proof
  let f be ?209228->real;
  forall s.
      FINITE s
      ==> (forall x. x IN s ==> &0 <= f x /\ f x <= &1)
      ==> product s f <= &1 [sufficient]
  proof
    ((forall x. x IN {} ==> &0 <= f x /\ f x <= &1) ==> product {} f <= &1) /\
    (forall x s.
         ((forall x. x IN s ==> &0 <= f x /\ f x <= &1)
          ==> product s f <= &1) /\
         ~(x IN s) /\
         FINITE s
         ==> (forall x'. x' IN x INSERT s ==> &0 <= f x' /\ f x' <= &1)
         ==> product (x INSERT s) f <= &1) [sufficient2]
    proof
      forall x s.
          ((forall x. x IN s ==> &0 <= f x /\ f x <= &1)
           ==> product s f <= &1) /\
          ~(x IN s) /\
          FINITE s
          ==> (forall x'. x' = x \/ x' IN s ==> &0 <= f x' /\ f x' <= &1)
          ==> f x * product s f <= &1 [sufficient3]
      proof
        let x be ?209228;
        let s be ?209228->bool;
        assume ((forall x. x IN s ==> &0 <= f x /\ f x <= &1) ==> product s f <= &1) /\
        ~(x IN s) /\
        FINITE s [hyp];
        assume forall x'. x' = x \/ x' IN s ==> &0 <= f x' /\ f x' <= &1 [hyp2];
        f x * product s f <= &1 * &1 [sufficient4]
        proof
          &0 <= f x /\ f x <= &1 /\ &0 <= product s f /\ product s f <= &1 [sufficient5] by ASM_SIMP_TAC [PRODUCT_POS_LE], hyp, hyp2;
        qed by MATCH_MP_TAC REAL_LE_MUL2, sufficient5;
      qed by GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID], hyp, hyp2, sufficient4;
    qed by SIMP_TAC [PRODUCT_CLAUSES; REAL_LE_REFL; IN_INSERT], sufficient3;
  qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let PRODUCT_ABS = Miz3_inline.prove
 (`!f s. FINITE s ==> product s (\x. abs(f x)) = abs(product s f)`,
  ("@binding:Library/products.ml:863:4:PRODUCT_ABS:0", {miz|!(f:?209262->real) (s:?209262->bool). (FINITE s ==> product s (\x. abs (f x)) = abs (product s f))
proof
  let f be ?209262->real;
  product {} (\x. abs (f x)) = abs (product {} f) /\
  (forall x s.
       product s (\x. abs (f x)) = abs (product s f) /\
       ~(x IN s) /\
       FINITE s
       ==> product (x INSERT s) (\x. abs (f x)) =
           abs (product (x INSERT s) f)) [sufficient] by SIMP_TAC [PRODUCT_CLAUSES; REAL_ABS_MUL; REAL_ABS_NUM];
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let PRODUCT_CLOSED = Miz3_inline.prove
 (`!P f:A->real s.
        P(&1) /\ (!x y. P x /\ P y ==> P(x * y)) /\ (!a. a IN s ==> P(f a))
        ==> P(product s f)`,
  ("@binding:Library/products.ml:868:4:PRODUCT_CLOSED:0", {miz|!(P:real->bool) (f:A->real) (s:A->bool).
    (P:real->bool) ((real_of_num:num->real)1) /\
    (!(x:real) (y:real).
         (P:real->bool) (x:real) /\ (P:real->bool) (y:real)
         ==> (P:real->bool)
             ((real_mul:real->real->real) (x:real) (y:real))) /\
    (!(a:A).
         (a:A) IN (s:A->bool) ==> (P:real->bool) ((f:A->real) (a:A)))
    ==> (P:real->bool)
        ((product:(A->bool)->(A->real)->real) (s:A->bool) (f:A->real)) [1]
proof
  !(P:real->bool) (s:A->bool) (f:A->real).
      (!(a:A).
           (a:A) IN (s:A->bool) ==> (P:real->bool) ((f:A->real) (a:A)))
      ==> (!(x:real) (y:real).
               (P:real->bool) (x:real) /\ (P:real->bool) (y:real)
               ==> (P:real->bool)
                   ((real_mul:real->real->real) (x:real) (y:real)))
      ==> (P:real->bool) ((real_of_num:num->real)1)
      ==> (P:real->bool)
          ((product:(A->bool)->(A->real)->real) (s:A->bool)
          (f:A->real)) [2]
  proof
    let P be real->bool;
    let s be A->bool;
    let f be A->real;
    assume !(a:A).
               (a:A) IN (s:A->bool)
               ==> (P:real->bool) ((f:A->real) (a:A)) [3];
    assume !(x:real) (y:real).
               (P:real->bool) (x:real) /\ (P:real->bool) (y:real)
               ==> (P:real->bool)
                   ((real_mul:real->real->real) (x:real) (y:real)) [4];
    assume (P:real->bool) ((real_of_num:num->real)1) [5];
    ((P:real->bool)
     ((neutral:(real->real->real)->real) (real_mul:real->real->real)) /\
     (!(x:real) (y:real).
          (P:real->bool) (x:real) /\ (P:real->bool) (y:real)
          ==> (P:real->bool)
              ((real_mul:real->real->real) (x:real) (y:real)))
     ==> (!(f:A->real) (s:A->bool).
              (!(x:A).
                   (x:A) IN (s:A->bool) /\
                   ~((f:A->real) (x:A) =
                     (neutral:(real->real->real)->real)
                     (real_mul:real->real->real))
                   ==> (P:real->bool) ((f:A->real) (x:A)))
              ==> (P:real->bool)
                  ((iterate:(real->real->real)->(A->bool)->(A->real)->real)
                   (real_mul:real->real->real)
                   (s:A->bool)
                  (f:A->real))))
    ==> (P:real->bool)
        ((product:(A->bool)->(A->real)->real) (s:A->bool) (f:A->real)) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [NEUTRAL_REAL_MUL; GSYM product]),5,4,3;
    (!(P:real->bool).
         (P:real->bool)
         ((neutral:(real->real->real)->real)
         (real_mul:real->real->real)) /\
         (!(x:real) (y:real).
              (P:real->bool) (x:real) /\ (P:real->bool) (y:real)
              ==> (P:real->bool)
                  ((real_mul:real->real->real) (x:real) (y:real)))
         ==> (!(f:A->real) (s:A->bool).
                  (!(x:A).
                       (x:A) IN (s:A->bool) /\
                       ~((f:A->real) (x:A) =
                         (neutral:(real->real->real)->real)
                         (real_mul:real->real->real))
                       ==> (P:real->bool) ((f:A->real) (x:A)))
                  ==> (P:real->bool)
                      ((iterate:(real->real->real)->(A->bool)->(A->real)->real)
                       (real_mul:real->real->real)
                       (s:A->bool)
                      (f:A->real))))
    ==> (P:real->bool)
        ((product:(A->bool)->(A->real)->real) (s:A->bool) (f:A->real)) [7]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "P:real->bool")))),5,4,3,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (MATCH_MP ITERATE_CLOSED MONOIDAL_REAL_MUL)),5,4,3,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let PRODUCT_RELATED = Miz3_inline.prove
 (`!R (f:A->real) g s.
        R (&1) (&1) /\
        (!m n m' n'. R m n /\ R m' n' ==> R (m * m') (n * n')) /\
        FINITE s /\ (!i. i IN s ==> R (f i) (g i))
        ==> R (product s f) (product s g)`,
  ("@binding:Library/products.ml:876:4:PRODUCT_RELATED:0", {miz|!(R:real->real->bool) (f:A->real) (g:A->real) (s:A->bool).
    (R:real->real->bool) ((real_of_num:num->real)1)
    ((real_of_num:num->real)1) /\
    (!(m:real) (n:real) (m':real) (n':real).
         (R:real->real->bool) (m:real) (n:real) /\
         (R:real->real->bool) (m':real) (n':real)
         ==> (R:real->real->bool)
             ((real_mul:real->real->real) (m:real) (m':real))
             ((real_mul:real->real->real) (n:real) (n':real))) /\
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (!(i:A).
         (i:A) IN (s:A->bool)
         ==> (R:real->real->bool) ((f:A->real) (i:A))
             ((g:A->real) (i:A)))
    ==> (R:real->real->bool)
        ((product:(A->bool)->(A->real)->real) (s:A->bool) (f:A->real))
        ((product:(A->bool)->(A->real)->real) (s:A->bool) (g:A->real)) [1]
proof
  !(R:real->real->bool).
      (R:real->real->bool) ((real_of_num:num->real)1)
      ((real_of_num:num->real)1)
      ==> (!(m:real) (n:real).
               (R:real->real->bool) (m:real) (n:real)
               ==> (!(m':real) (n':real).
                        (R:real->real->bool) (m':real) (n':real)
                        ==> (R:real->real->bool)
                            ((real_mul:real->real->real) (m:real)
                            (m':real))
                            ((real_mul:real->real->real) (n:real)
                            (n':real))))
      ==> (!(f:A->real) (g:A->real) (s:A->bool).
               (FINITE:(A->bool)->bool) (s:A->bool)
               ==> (!(i:A).
                        (i:A) IN (s:A->bool)
                        ==> (R:real->real->bool) ((f:A->real) (i:A))
                            ((g:A->real) (i:A)))
               ==> (R:real->real->bool)
                   ((product:(A->bool)->(A->real)->real) (s:A->bool)
                   (f:A->real))
                   ((product:(A->bool)->(A->real)->real) (s:A->bool)
                   (g:A->real))) [2]
  proof
    let R be real->real->bool;
    (!(m:real) (n:real).
         (R:real->real->bool) (m:real) (n:real)
         ==> (!(m':real) (n':real).
                  (R:real->real->bool) (m':real) (n':real)
                  ==> (R:real->real->bool)
                      ((real_mul:real->real->real) (m:real) (m':real))
                      ((real_mul:real->real->real) (n:real) (n':real))))
    ==> (R:real->real->bool) ((real_of_num:num->real)1)
        ((real_of_num:num->real)1)
    ==> (!(f:A->real) (g:A->real) (s:A->bool).
             (FINITE:(A->bool)->bool) (s:A->bool)
             ==> (!(i:A).
                      (i:A) IN (s:A->bool)
                      ==> (R:real->real->bool) ((f:A->real) (i:A))
                          ((g:A->real) (i:A)))
             ==> (R:real->real->bool)
                 ((product:(A->bool)->(A->real)->real) (s:A->bool)
                 (f:A->real))
                 ((product:(A->bool)->(A->real)->real) (s:A->bool)
                 (g:A->real))) [3]
    proof
      assume !(m:real) (n:real).
                 (R:real->real->bool) (m:real) (n:real)
                 ==> (!(m':real) (n':real).
                          (R:real->real->bool) (m':real) (n':real)
                          ==> (R:real->real->bool)
                              ((real_mul:real->real->real) (m:real)
                              (m':real))
                              ((real_mul:real->real->real) (n:real)
                              (n':real))) [4];
      assume (R:real->real->bool) ((real_of_num:num->real)1)
             ((real_of_num:num->real)1) [5];
      ((!(x1:real) (y1:real) (x2:real) (y2:real).
            (R:real->real->bool) (x1:real) (x2:real) /\
            (R:real->real->bool) (y1:real) (y2:real)
            ==> (R:real->real->bool)
                ((real_mul:real->real->real) (x1:real) (y1:real))
                ((real_mul:real->real->real) (x2:real) (y2:real)))
       ==> (!(f:A->real) (g:A->real) (s:A->bool).
                (FINITE:(A->bool)->bool) (s:A->bool) /\
                (!(x:A).
                     (x:A) IN (s:A->bool)
                     ==> (R:real->real->bool) ((f:A->real) (x:A))
                         ((g:A->real) (x:A)))
                ==> (R:real->real->bool)
                    ((product:(A->bool)->(A->real)->real) (s:A->bool)
                    (f:A->real))
                    ((product:(A->bool)->(A->real)->real) (s:A->bool)
                    (g:A->real))))
      ==> (!(f:A->real) (g:A->real) (s:A->bool).
               (FINITE:(A->bool)->bool) (s:A->bool)
               ==> (!(i:A).
                        (i:A) IN (s:A->bool)
                        ==> (R:real->real->bool) ((f:A->real) (i:A))
                            ((g:A->real) (i:A)))
               ==> (R:real->real->bool)
                   ((product:(A->bool)->(A->real)->real) (s:A->bool)
                   (f:A->real))
                   ((product:(A->bool)->(A->real)->real) (s:A->bool)
                   (g:A->real))) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),5,4;
      ((R:real->real->bool)
       ((neutral:(real->real->real)->real) (real_mul:real->real->real))
       ((neutral:(real->real->real)->real) (real_mul:real->real->real)) /\
       (!(x1:real) (y1:real) (x2:real) (y2:real).
            (R:real->real->bool) (x1:real) (x2:real) /\
            (R:real->real->bool) (y1:real) (y2:real)
            ==> (R:real->real->bool)
                ((real_mul:real->real->real) (x1:real) (y1:real))
                ((real_mul:real->real->real) (x2:real) (y2:real)))
       ==> (!(f:A->real) (g:A->real) (s:A->bool).
                (FINITE:(A->bool)->bool) (s:A->bool) /\
                (!(x:A).
                     (x:A) IN (s:A->bool)
                     ==> (R:real->real->bool) ((f:A->real) (x:A))
                         ((g:A->real) (x:A)))
                ==> (R:real->real->bool)
                    ((iterate:(real->real->real)->(A->bool)->(A->real)->real)
                     (real_mul:real->real->real)
                     (s:A->bool)
                    (f:A->real))
                    ((iterate:(real->real->real)->(A->bool)->(A->real)->real)
                     (real_mul:real->real->real)
                     (s:A->bool)
                    (g:A->real))))
      ==> (!(f:A->real) (g:A->real) (s:A->bool).
               (FINITE:(A->bool)->bool) (s:A->bool)
               ==> (!(i:A).
                        (i:A) IN (s:A->bool)
                        ==> (R:real->real->bool) ((f:A->real) (i:A))
                            ((g:A->real) (i:A)))
               ==> (R:real->real->bool)
                   ((product:(A->bool)->(A->real)->real) (s:A->bool)
                   (f:A->real))
                   ((product:(A->bool)->(A->real)->real) (s:A->bool)
                   (g:A->real))) [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [GSYM product; NEUTRAL_REAL_MUL]),5,4,6;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPEC (parse_term "R:real->real->bool")
     (MATCH_MP ITERATE_RELATED MONOIDAL_REAL_MUL))),5,4,7;
  qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT DISCH_TAC),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),2;
|miz}));;

let PRODUCT_CLOSED_NONEMPTY = Miz3_inline.prove
 (`!P f:A->real s.
        FINITE s /\ ~(s = {}) /\
        (!x y. P x /\ P y ==> P(x * y)) /\ (!a. a IN s ==> P(f a))
        ==> P(product s f)`,
  ("@binding:Library/products.ml:888:4:PRODUCT_CLOSED_NONEMPTY:0", {miz|!(P:real->bool) (f:A->real) (s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    ~((s:A->bool) = {}) /\
    (!(x:real) (y:real).
         (P:real->bool) (x:real) /\ (P:real->bool) (y:real)
         ==> (P:real->bool)
             ((real_mul:real->real->real) (x:real) (y:real))) /\
    (!(a:A).
         (a:A) IN (s:A->bool) ==> (P:real->bool) ((f:A->real) (a:A)))
    ==> (P:real->bool)
        ((product:(A->bool)->(A->real)->real) (s:A->bool) (f:A->real)) [1]
proof
  !(P:real->bool) (s:A->bool) (f:A->real).
      (!(a:A).
           (a:A) IN (s:A->bool) ==> (P:real->bool) ((f:A->real) (a:A)))
      ==> (!(x:real) (y:real).
               (P:real->bool) (x:real) /\ (P:real->bool) (y:real)
               ==> (P:real->bool)
                   ((real_mul:real->real->real) (x:real) (y:real)))
      ==> ~((s:A->bool) = {})
      ==> (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (P:real->bool)
          ((product:(A->bool)->(A->real)->real) (s:A->bool)
          (f:A->real)) [2]
  proof
    let P be real->bool;
    let s be A->bool;
    let f be A->real;
    assume !(a:A).
               (a:A) IN (s:A->bool)
               ==> (P:real->bool) ((f:A->real) (a:A)) [3];
    assume !(x:real) (y:real).
               (P:real->bool) (x:real) /\ (P:real->bool) (y:real)
               ==> (P:real->bool)
                   ((real_mul:real->real->real) (x:real) (y:real)) [4];
    assume ~((s:A->bool) = {}) [5];
    assume (FINITE:(A->bool)->bool) (s:A->bool) [6];
    ((!(x:real) (y:real).
          (P:real->bool) (x:real) /\ (P:real->bool) (y:real)
          ==> (P:real->bool)
              ((real_mul:real->real->real) (x:real) (y:real)))
     ==> (!(f:A->real) (s:A->bool).
              (FINITE:(A->bool)->bool) (s:A->bool) /\
              ~((s:A->bool) = {}) /\
              (!(x:A).
                   (x:A) IN (s:A->bool)
                   ==> (P:real->bool) ((f:A->real) (x:A)))
              ==> (P:real->bool)
                  ((iterate:(real->real->real)->(A->bool)->(A->real)->real)
                   (real_mul:real->real->real)
                   (s:A->bool)
                  (f:A->real))))
    ==> (P:real->bool)
        ((product:(A->bool)->(A->real)->real) (s:A->bool) (f:A->real)) [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [NEUTRAL_REAL_MUL; GSYM product]),6,5,4,3;
    (!(P:real->bool).
         (!(x:real) (y:real).
              (P:real->bool) (x:real) /\ (P:real->bool) (y:real)
              ==> (P:real->bool)
                  ((real_mul:real->real->real) (x:real) (y:real)))
         ==> (!(f:A->real) (s:A->bool).
                  (FINITE:(A->bool)->bool) (s:A->bool) /\
                  ~((s:A->bool) = {}) /\
                  (!(x:A).
                       (x:A) IN (s:A->bool)
                       ==> (P:real->bool) ((f:A->real) (x:A)))
                  ==> (P:real->bool)
                      ((iterate:(real->real->real)->(A->bool)->(A->real)->real)
                       (real_mul:real->real->real)
                       (s:A->bool)
                      (f:A->real))))
    ==> (P:real->bool)
        ((product:(A->bool)->(A->real)->real) (s:A->bool) (f:A->real)) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "P:real->bool")))),6,5,4,3,7;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC (MATCH_MP ITERATE_CLOSED_NONEMPTY MONOIDAL_REAL_MUL)),6,5,4,3,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let PRODUCT_RELATED_NONEMPTY = Miz3_inline.prove
 (`!R (f:A->real) g s.
        (!m n m' n'. R m n /\ R m' n' ==> R (m * m') (n * n')) /\
        FINITE s /\ ~(s = {}) /\ (!i. i IN s ==> R (f i) (g i))
        ==> R (product s f) (product s g)`,
  ("@binding:Library/products.ml:898:4:PRODUCT_RELATED_NONEMPTY:0", {miz|!(R:real->real->bool) (f:A->real) (g:A->real) (s:A->bool).
    (!(m:real) (n:real) (m':real) (n':real).
         (R:real->real->bool) (m:real) (n:real) /\
         (R:real->real->bool) (m':real) (n':real)
         ==> (R:real->real->bool)
             ((real_mul:real->real->real) (m:real) (m':real))
             ((real_mul:real->real->real) (n:real) (n':real))) /\
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    ~((s:A->bool) = {}) /\
    (!(i:A).
         (i:A) IN (s:A->bool)
         ==> (R:real->real->bool) ((f:A->real) (i:A))
             ((g:A->real) (i:A)))
    ==> (R:real->real->bool)
        ((product:(A->bool)->(A->real)->real) (s:A->bool) (f:A->real))
        ((product:(A->bool)->(A->real)->real) (s:A->bool) (g:A->real)) [1]
proof
  !(R:real->real->bool).
      (!(m:real) (n:real).
           (R:real->real->bool) (m:real) (n:real)
           ==> (!(m':real) (n':real).
                    (R:real->real->bool) (m':real) (n':real)
                    ==> (R:real->real->bool)
                        ((real_mul:real->real->real) (m:real)
                        (m':real))
                        ((real_mul:real->real->real) (n:real)
                        (n':real))))
      ==> (!(f:A->real) (g:A->real) (s:A->bool).
               (FINITE:(A->bool)->bool) (s:A->bool)
               ==> ~((s:A->bool) = {})
               ==> (!(i:A).
                        (i:A) IN (s:A->bool)
                        ==> (R:real->real->bool) ((f:A->real) (i:A))
                            ((g:A->real) (i:A)))
               ==> (R:real->real->bool)
                   ((product:(A->bool)->(A->real)->real) (s:A->bool)
                   (f:A->real))
                   ((product:(A->bool)->(A->real)->real) (s:A->bool)
                   (g:A->real))) [2]
  proof
    let R be real->real->bool;
    (!(m:real) (n:real).
         (R:real->real->bool) (m:real) (n:real)
         ==> (!(m':real) (n':real).
                  (R:real->real->bool) (m':real) (n':real)
                  ==> (R:real->real->bool)
                      ((real_mul:real->real->real) (m:real) (m':real))
                      ((real_mul:real->real->real) (n:real) (n':real))))
    ==> (!(f:A->real) (g:A->real) (s:A->bool).
             (FINITE:(A->bool)->bool) (s:A->bool)
             ==> ~((s:A->bool) = {})
             ==> (!(i:A).
                      (i:A) IN (s:A->bool)
                      ==> (R:real->real->bool) ((f:A->real) (i:A))
                          ((g:A->real) (i:A)))
             ==> (R:real->real->bool)
                 ((product:(A->bool)->(A->real)->real) (s:A->bool)
                 (f:A->real))
                 ((product:(A->bool)->(A->real)->real) (s:A->bool)
                 (g:A->real))) [3]
    proof
      assume !(m:real) (n:real).
                 (R:real->real->bool) (m:real) (n:real)
                 ==> (!(m':real) (n':real).
                          (R:real->real->bool) (m':real) (n':real)
                          ==> (R:real->real->bool)
                              ((real_mul:real->real->real) (m:real)
                              (m':real))
                              ((real_mul:real->real->real) (n:real)
                              (n':real))) [4];
      ((!(x1:real) (y1:real) (x2:real) (y2:real).
            (R:real->real->bool) (x1:real) (x2:real) /\
            (R:real->real->bool) (y1:real) (y2:real)
            ==> (R:real->real->bool)
                ((real_mul:real->real->real) (x1:real) (y1:real))
                ((real_mul:real->real->real) (x2:real) (y2:real)))
       ==> (!(f:A->real) (g:A->real) (s:A->bool).
                (FINITE:(A->bool)->bool) (s:A->bool) /\
                ~((s:A->bool) = {}) /\
                (!(x:A).
                     (x:A) IN (s:A->bool)
                     ==> (R:real->real->bool) ((f:A->real) (x:A))
                         ((g:A->real) (x:A)))
                ==> (R:real->real->bool)
                    ((product:(A->bool)->(A->real)->real) (s:A->bool)
                    (f:A->real))
                    ((product:(A->bool)->(A->real)->real) (s:A->bool)
                    (g:A->real))))
      ==> (!(f:A->real) (g:A->real) (s:A->bool).
               (FINITE:(A->bool)->bool) (s:A->bool)
               ==> ~((s:A->bool) = {})
               ==> (!(i:A).
                        (i:A) IN (s:A->bool)
                        ==> (R:real->real->bool) ((f:A->real) (i:A))
                            ((g:A->real) (i:A)))
               ==> (R:real->real->bool)
                   ((product:(A->bool)->(A->real)->real) (s:A->bool)
                   (f:A->real))
                   ((product:(A->bool)->(A->real)->real) (s:A->bool)
                   (g:A->real))) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),4;
      ((!(x1:real) (y1:real) (x2:real) (y2:real).
            (R:real->real->bool) (x1:real) (x2:real) /\
            (R:real->real->bool) (y1:real) (y2:real)
            ==> (R:real->real->bool)
                ((real_mul:real->real->real) (x1:real) (y1:real))
                ((real_mul:real->real->real) (x2:real) (y2:real)))
       ==> (!(f:A->real) (g:A->real) (s:A->bool).
                (FINITE:(A->bool)->bool) (s:A->bool) /\
                ~((s:A->bool) = {}) /\
                (!(x:A).
                     (x:A) IN (s:A->bool)
                     ==> (R:real->real->bool) ((f:A->real) (x:A))
                         ((g:A->real) (x:A)))
                ==> (R:real->real->bool)
                    ((iterate:(real->real->real)->(A->bool)->(A->real)->real)
                     (real_mul:real->real->real)
                     (s:A->bool)
                    (f:A->real))
                    ((iterate:(real->real->real)->(A->bool)->(A->real)->real)
                     (real_mul:real->real->real)
                     (s:A->bool)
                    (g:A->real))))
      ==> (!(f:A->real) (g:A->real) (s:A->bool).
               (FINITE:(A->bool)->bool) (s:A->bool)
               ==> ~((s:A->bool) = {})
               ==> (!(i:A).
                        (i:A) IN (s:A->bool)
                        ==> (R:real->real->bool) ((f:A->real) (i:A))
                            ((g:A->real) (i:A)))
               ==> (R:real->real->bool)
                   ((product:(A->bool)->(A->real)->real) (s:A->bool)
                   (f:A->real))
                   ((product:(A->bool)->(A->real)->real) (s:A->bool)
                   (g:A->real))) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [GSYM product; NEUTRAL_REAL_MUL]),4,5;
    qed by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (ISPEC (parse_term "R:real->real->bool")
     (MATCH_MP ITERATE_RELATED_NONEMPTY MONOIDAL_REAL_MUL))),4,6;
  qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT DISCH_TAC),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),2;
|miz}));;

let PRODUCT_CLAUSES_LEFT = Miz3_inline.prove
 (`!f m n. m <= n ==> product(m..n) f = f(m) * product(m+1..n) f`,
  ("@binding:Library/products.ml:909:4:PRODUCT_CLAUSES_LEFT:0", {miz|!(f:num->real) (m:num) (n:num).
    (m:num) <= (n:num)
    ==> (product:(num->bool)->(num->real)->real) ((m:num)..(n:num))
        (f:num->real) =
        (real_mul:real->real->real) ((f:num->real) (m:num))
        ((product:(num->bool)->(num->real)->real)
         ((m:num) + 1..(n:num))
        (f:num->real)) [1]
proof
  !(f:num->real) (m:num) (n:num).
      (m:num) <= (n:num)
      ==> (if (m:num) + 1 <= (m:num)
           then (product:(num->bool)->(num->real)->real)
                ((m:num) + 1..(n:num))
                (f:num->real)
           else (real_mul:real->real->real) ((f:num->real) (m:num))
                ((product:(num->bool)->(num->real)->real)
                 ((m:num) + 1..(n:num))
                (f:num->real))) =
          (real_mul:real->real->real) ((f:num->real) (m:num))
          ((product:(num->bool)->(num->real)->real)
           ((m:num) + 1..(n:num))
          (f:num->real)) [2] by ARITH_TAC;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [GSYM NUMSEG_LREC; PRODUCT_CLAUSES; FINITE_NUMSEG; IN_NUMSEG]),2;
|miz}));;

let PRODUCT_CLAUSES_RIGHT = Miz3_inline.prove
 (`!f m n. 0 < n /\ m <= n ==> product(m..n) f = product(m..n-1) f * f(n)`,
  ("@binding:Library/products.ml:914:4:PRODUCT_CLAUSES_RIGHT:0", {miz|!(f:num->real) (m:num) (n:num).
    0 < (n:num) /\ (m:num) <= (n:num)
    ==> (product:(num->bool)->(num->real)->real) ((m:num)..(n:num))
        (f:num->real) =
        (real_mul:real->real->real)
        ((product:(num->bool)->(num->real)->real)
         ((m:num)..(n:num) - 1)
        (f:num->real))
        ((f:num->real) (n:num)) [1]
proof
  let f be num->real;
  !(m:num) (n:num).
      0 < (n:num) /\ (m:num) <= (n:num)
      ==> (product:(num->bool)->(num->real)->real) ((m:num)..(n:num))
          (f:num->real) =
          (real_mul:real->real->real)
          ((product:(num->bool)->(num->real)->real)
           ((m:num)..(n:num) - 1)
          (f:num->real))
          ((f:num->real) (n:num)) [2]
  proof
    let m be num;
    0 < 0 /\ (m:num) <= 0
    ==> (product:(num->bool)->(num->real)->real) ((m:num)..0)
        (f:num->real) =
        (real_mul:real->real->real)
        ((product:(num->bool)->(num->real)->real) ((m:num)..0 - 1)
        (f:num->real))
        ((f:num->real) 0) [3]
      by SIMP_TAC [LT_REFL; PRODUCT_CLAUSES_NUMSEG; SUC_SUB1];
    !(n:num).
        (0 < (n:num) /\ (m:num) <= (n:num)
         ==> (product:(num->bool)->(num->real)->real)
             ((m:num)..(n:num))
             (f:num->real) =
             (real_mul:real->real->real)
             ((product:(num->bool)->(num->real)->real)
              ((m:num)..(n:num) - 1)
             (f:num->real))
             ((f:num->real) (n:num)))
        ==> 0 < (SUC:num->num) (n:num) /\
            (m:num) <= (SUC:num->num) (n:num)
        ==> (product:(num->bool)->(num->real)->real)
            ((m:num)..(SUC:num->num) (n:num))
            (f:num->real) =
            (real_mul:real->real->real)
            ((product:(num->bool)->(num->real)->real)
             ((m:num)..(SUC:num->num) (n:num) - 1)
            (f:num->real))
            ((f:num->real) ((SUC:num->num) (n:num))) [4]
    proof
      let n be num;
      assume 0 < (n:num) /\ (m:num) <= (n:num)
             ==> (product:(num->bool)->(num->real)->real)
                 ((m:num)..(n:num))
                 (f:num->real) =
                 (real_mul:real->real->real)
                 ((product:(num->bool)->(num->real)->real)
                  ((m:num)..(n:num) - 1)
                 (f:num->real))
                 ((f:num->real) (n:num)) [5];
    qed
      by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [LT_REFL; PRODUCT_CLAUSES_NUMSEG; SUC_SUB1]),5;
  qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let REAL_OF_NUM_NPRODUCT = Miz3_inline.prove
 (`!f:A->num s. FINITE s ==> &(nproduct s f) = product s (\x. &(f x))`,
  ("@binding:Library/products.ml:919:4:REAL_OF_NUM_NPRODUCT:0", {miz|!(f:A->num) (s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool)
    ==> (real_of_num:num->real)((nproduct:(A->bool)->(A->num)->num)
                                (s:A->bool)
                               (f:A->num)) =
        (product:(A->bool)->(A->real)->real) (s:A->bool)
        (\(x:A). (real_of_num:num->real)((f:A->num) (x:A))) [1]
proof
  let f be A->num;
  (real_of_num:num->real)((nproduct:(A->bool)->(A->num)->num) {}
                         (f:A->num)) =
  (product:(A->bool)->(A->real)->real) {}
  (\(x:A). (real_of_num:num->real)((f:A->num) (x:A))) /\
  (!(x:A) (s:A->bool).
       (real_of_num:num->real)((nproduct:(A->bool)->(A->num)->num)
                               (s:A->bool)
                              (f:A->num)) =
       (product:(A->bool)->(A->real)->real) (s:A->bool)
       (\(x:A). (real_of_num:num->real)((f:A->num) (x:A))) /\
       ~((x:A) IN (s:A->bool)) /\
       (FINITE:(A->bool)->bool) (s:A->bool)
       ==> (real_of_num:num->real)((nproduct:(A->bool)->(A->num)->num)
                                   ((x:A) INSERT (s:A->bool))
                                  (f:A->num)) =
           (product:(A->bool)->(A->real)->real)
           ((x:A) INSERT (s:A->bool))
           (\(x:A). (real_of_num:num->real)((f:A->num) (x:A)))) [2]
    by SIMP_TAC [PRODUCT_CLAUSES; NPRODUCT_CLAUSES; GSYM REAL_OF_NUM_MUL];
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),2;
|miz}));;

let PRODUCT_SUPERSET = Miz3_inline.prove
 (`!f:A->real u v.
        u SUBSET v /\ (!x. x IN v /\ ~(x IN u) ==> f(x) = &1)
        ==> product v f = product u f`,
  ("@binding:Library/products.ml:924:4:PRODUCT_SUPERSET:0", {miz|!(f:A->real) (u:A->bool) (v:A->bool).
    (u:A->bool) SUBSET (v:A->bool) /\
    (!(x:A).
         (x:A) IN (v:A->bool) /\ ~((x:A) IN (u:A->bool))
         ==> (f:A->real) (x:A) = (real_of_num:num->real)1)
    ==> (product:(A->bool)->(A->real)->real) (v:A->bool) (f:A->real) =
        (product:(A->bool)->(A->real)->real) (u:A->bool) (f:A->real) [1] by SIMP_TAC
  [product; GSYM NEUTRAL_REAL_MUL; ITERATE_SUPERSET; MONOIDAL_REAL_MUL];
|miz}));;

let PRODUCT_UNIV = Miz3_inline.prove
 (`!f:A->real s.
        support ( * ) f (:A) SUBSET s ==> product s f = product (:A) f`,
  ("@binding:Library/products.ml:931:4:PRODUCT_UNIV:0", {miz|!(f:A->real) (s:A->bool).
    (support:(real->real->real)->(A->real)->(A->bool)->A->bool)
    (real_mul:real->real->real)
    (f:A->real)
    (:A) SUBSET
    (s:A->bool)
    ==> (product:(A->bool)->(A->real)->real) (s:A->bool) (f:A->real) =
        (product:(A->bool)->(A->real)->real) (:A) (f:A->real) [1]
proof
  (monoidal:(real->real->real)->bool) (real_mul:real->real->real) [2]
    by REWRITE_TAC [MONOIDAL_REAL_MUL];
  !(f:A->real) (s:A->bool).
      (support:(real->real->real)->(A->real)->(A->bool)->A->bool)
      (real_mul:real->real->real)
      (f:A->real)
      (:A) SUBSET
      (s:A->bool)
      ==> (iterate:(real->real->real)->(A->bool)->(A->real)->real)
          (real_mul:real->real->real)
          (s:A->bool)
          (f:A->real) =
          (iterate:(real->real->real)->(A->bool)->(A->real)->real)
          (real_mul:real->real->real)
          (:A)
          (f:A->real) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC ITERATE_UNIV),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [product]),3;
|miz}));;

let PRODUCT_PAIR = Miz3_inline.prove
 (`!f m n. product(2*m..2*n+1) f = product(m..n) (\i. f(2*i) * f(2*i+1))`,
  ("@binding:Library/products.ml:937:4:PRODUCT_PAIR:0", {miz|!(f:num->real) (m:num) (n:num).
    (product:(num->bool)->(num->real)->real)
    (2 * (m:num)..2 * (n:num) + 1)
    (f:num->real) =
    (product:(num->bool)->(num->real)->real) ((m:num)..(n:num))
    (\(i:num).
         (real_mul:real->real->real) ((f:num->real) (2 * (i:num)))
         ((f:num->real) (2 * (i:num) + 1))) [1]
proof
  (!(f:num->real) (m:num) (n:num).
       (iterate:(real->real->real)->(num->bool)->(num->real)->real)
       (real_mul:real->real->real)
       (2 * (m:num)..2 * (n:num) + 1)
       (f:num->real) =
       (iterate:(real->real->real)->(num->bool)->(num->real)->real)
       (real_mul:real->real->real)
       ((m:num)..(n:num))
       (\(i:num).
            (real_mul:real->real->real) ((f:num->real) (2 * (i:num)))
            ((f:num->real) (2 * (i:num) + 1))))
  ==> (!(f:num->real) (m:num) (n:num).
           (product:(num->bool)->(num->real)->real)
           (2 * (m:num)..2 * (n:num) + 1)
           (f:num->real) =
           (product:(num->bool)->(num->real)->real) ((m:num)..(n:num))
           (\(i:num).
                (real_mul:real->real->real)
                ((f:num->real) (2 * (i:num)))
                ((f:num->real) (2 * (i:num) + 1)))) [2]
    by REWRITE_TAC [product; NEUTRAL_REAL_MUL];
qed
  by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (MATCH_MP ITERATE_PAIR MONOIDAL_REAL_MUL)),2;
|miz}));;

let PRODUCT_REFLECT = Miz3_inline.prove
 (`!x m n. product(m..n) x =
           if n < m then &1 else product(0..n-m) (\i. x(n - i))`,
  ("@binding:Library/products.ml:942:4:PRODUCT_REFLECT:0", {miz|!(x:num->real) (m:num) (n:num).
    (product:(num->bool)->(num->real)->real) ((m:num)..(n:num))
    (x:num->real) =
    (if (n:num) < (m:num)
     then (real_of_num:num->real)1
     else (product:(num->bool)->(num->real)->real)
          (0..(n:num) - (m:num))
          (\(i:num). (x:num->real) ((n:num) - (i:num)))) [1]
proof
  !(m:num) (n:num) (x:num->real).
      (product:(num->bool)->(num->real)->real) ((m:num)..(n:num))
      (x:num->real) =
      (if (n:num) < (m:num)
       then (real_of_num:num->real)1
       else (product:(num->bool)->(num->real)->real)
            (0..(n:num) - (m:num))
            (\(i:num). (x:num->real) ((n:num) - (i:num)))) [2]
  proof
    let m n be num;
    let x be num->real;
    (if (n:num) < (m:num)
     then (neutral:(real->real->real)->real) (real_mul:real->real->real)
     else (iterate:(real->real->real)->(num->bool)->(num->real)->real)
      (real_mul:real->real->real)
      (0..(n:num) - (m:num))
      (\(i:num). (x:num->real) ((n:num) - (i:num)))) =
    (if (n:num) < (m:num)
     then (real_of_num:num->real)1
     else (iterate:(real->real->real)->(num->bool)->(num->real)->real)
      (real_mul:real->real->real)
      (0..(n:num) - (m:num))
      (\(i:num). (x:num->real) ((n:num) - (i:num)))) [3]
      by REWRITE_TAC [NEUTRAL_REAL_MUL];
    (iterate:(real->real->real)->(num->bool)->(num->real)->real)
    (real_mul:real->real->real)
    ((m:num)..(n:num))
    (x:num->real) =
    (if (n:num) < (m:num)
     then (real_of_num:num->real)1
     else (iterate:(real->real->real)->(num->bool)->(num->real)->real)
          (real_mul:real->real->real)
          (0..(n:num) - (m:num))
          (\(i:num). (x:num->real) ((n:num) - (i:num)))) [4]
      by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [MATCH_MP ITERATE_REFLECT MONOIDAL_REAL_MUL]),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [product]),4;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let PRODUCT_DELETE = Miz3_inline.prove
 (`!f s a. FINITE s /\ a IN s ==> f(a) * product(s DELETE a) f = product s f`,
  ("@binding:Library/products.ml:949:4:PRODUCT_DELETE:0", {miz|!(f:?209873->real) (s:?209873->bool) (a:?209873). (FINITE s /\ a IN s ==> f a * product (s DELETE a) f = product s f) by SIMP_TAC [product; ITERATE_DELETE; MONOIDAL_REAL_MUL];
|miz}));;

let PRODUCT_DELTA = Miz3_inline.prove
 (`!s a. product s (\x. if x = a then b else &1) =
         (if a IN s then b else &1)`,
  ("@binding:Library/products.ml:953:4:PRODUCT_DELTA:0", {miz|parameter b be real;
!(s:?209914->bool) (a:?209914). (product s (\x. if x = a then b else &1) = (if a IN s then b else &1)) by (REWRITE_TAC [product; GSYM NEUTRAL_REAL_MUL] THEN SIMP_TAC [ITERATE_DELTA; MONOIDAL_REAL_MUL]);
|miz}));;

let REAL_POW_NSUM = Miz3_inline.prove
 (`!x n s:A->bool.
        FINITE s ==> x pow (nsum s n) = product s (\i. x pow n i)`,
  ("@binding:Library/products.ml:959:4:REAL_POW_NSUM:0", {miz|!(x:real) (n:A->num) (s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool)
    ==> (real_pow:real->num->real) (x:real)
        ((nsum:(A->bool)->(A->num)->num) (s:A->bool) (n:A->num)) =
        (product:(A->bool)->(A->real)->real) (s:A->bool)
        (\(i:A).
             (real_pow:real->num->real) (x:real) ((n:A->num) (i:A))) [1]
proof
  let x be real;
  !(n:A->num) (s:A->bool).
      (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (real_pow:real->num->real) (x:real)
          ((nsum:(A->bool)->(A->num)->num) (s:A->bool) (n:A->num)) =
          (product:(A->bool)->(A->real)->real) (s:A->bool)
          (\(i:A).
               (real_pow:real->num->real) (x:real) ((n:A->num) (i:A))) [2]
  proof
    let n be A->num;
    (real_pow:real->num->real) (x:real)
    ((nsum:(A->bool)->(A->num)->num) {} (n:A->num)) =
    (product:(A->bool)->(A->real)->real) {}
    (\(i:A). (real_pow:real->num->real) (x:real) ((n:A->num) (i:A))) /\
    (!(x':A) (s:A->bool).
    (real_pow:real->num->real) (x:real)
    ((nsum:(A->bool)->(A->num)->num) (s:A->bool) (n:A->num)) =
    (product:(A->bool)->(A->real)->real) (s:A->bool)
    (\(i:A). (real_pow:real->num->real) (x:real) ((n:A->num) (i:A))) /\
    ~((x':A) IN (s:A->bool)) /\
    (FINITE:(A->bool)->bool) (s:A->bool)
    ==> (real_pow:real->num->real) (x:real)
    ((nsum:(A->bool)->(A->num)->num) ((x':A) INSERT (s:A->bool))
    (n:A->num)) =
    (product:(A->bool)->(A->real)->real) ((x':A) INSERT (s:A->bool))
    (\(i:A). (real_pow:real->num->real) (x:real) ((n:A->num) (i:A)))) [3]
      by SIMP_TAC [NSUM_CLAUSES; PRODUCT_CLAUSES; real_pow; REAL_POW_ADD];
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let POLYNOMIAL_FUNCTION_PRODUCT = Miz3_inline.prove
 (`!s:A->bool p.
        FINITE s /\ (!i. i IN s ==> polynomial_function(\x. p x i))
        ==> polynomial_function (\x. product s (p x))`,
  ("@binding:Library/products.ml:965:4:POLYNOMIAL_FUNCTION_PRODUCT:0", {miz|!(s:A->bool) (p:real->A->real).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (!(i:A).
         (i:A) IN (s:A->bool)
         ==> (polynomial_function:(real->real)->bool)
             (\(x:real). (p:real->A->real) (x:real) (i:A)))
    ==> (polynomial_function:(real->real)->bool)
        (\(x:real).
             (product:(A->bool)->(A->real)->real) (s:A->bool)
             ((p:real->A->real) (x:real))) [1]
proof
  !(x:A) (s:A->bool).
      (!(p:real->A->real).
           (!(i:A).
                (i:A) IN (s:A->bool)
                ==> (polynomial_function:(real->real)->bool)
                    (\(x:real). (p:real->A->real) (x:real) (i:A)))
           ==> (polynomial_function:(real->real)->bool)
               (\(x:real).
                    (product:(A->bool)->(A->real)->real) (s:A->bool)
                    ((p:real->A->real) (x:real)))) /\
      ~((x:A) IN (s:A->bool)) /\
      (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (!(p:real->A->real).
               (!(i:A).
                    (i:A) IN (x:A) INSERT (s:A->bool)
                    ==> (polynomial_function:(real->real)->bool)
                        (\(x:real). (p:real->A->real) (x:real) (i:A)))
               ==> (polynomial_function:(real->real)->bool)
                   (\(x':real).
                        (real_mul:real->real->real)
                        ((p:real->A->real) (x':real) (x:A))
                        ((product:(A->bool)->(A->real)->real)
                         (s:A->bool)
                        ((p:real->A->real) (x':real))))) [2]
    by SIMP_TAC [FORALL_IN_INSERT; POLYNOMIAL_FUNCTION_MUL];
  (!(p:real->A->real).
       (!(i:A).
            (i:A) IN {}
            ==> (polynomial_function:(real->real)->bool)
                (\(x:real). (p:real->A->real) (x:real) (i:A)))
       ==> (polynomial_function:(real->real)->bool)
           (\(x:real).
                (product:(A->bool)->(A->real)->real) {}
                ((p:real->A->real) (x:real)))) /\
  (!(x:A) (s:A->bool).
       (!(p:real->A->real).
            (!(i:A).
                 (i:A) IN (s:A->bool)
                 ==> (polynomial_function:(real->real)->bool)
                     (\(x:real). (p:real->A->real) (x:real) (i:A)))
            ==> (polynomial_function:(real->real)->bool)
                (\(x:real).
                     (product:(A->bool)->(A->real)->real) (s:A->bool)
                     ((p:real->A->real) (x:real)))) /\
       ~((x:A) IN (s:A->bool)) /\
       (FINITE:(A->bool)->bool) (s:A->bool)
       ==> (!(p:real->A->real).
                (!(i:A).
                     (i:A) IN (x:A) INSERT (s:A->bool)
                     ==> (polynomial_function:(real->real)->bool)
                         (\(x:real). (p:real->A->real) (x:real) (i:A)))
                ==> (polynomial_function:(real->real)->bool)
                    (\(x':real).
                         (product:(A->bool)->(A->real)->real)
                         ((x:A) INSERT (s:A->bool))
                         ((p:real->A->real) (x':real))))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [PRODUCT_CLAUSES; POLYNOMIAL_FUNCTION_CONST]),2;
  !(s:A->bool).
      (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (!(p:real->A->real).
               (!(i:A).
                    (i:A) IN (s:A->bool)
                    ==> (polynomial_function:(real->real)->bool)
                        (\(x:real). (p:real->A->real) (x:real) (i:A)))
               ==> (polynomial_function:(real->real)->bool)
                   (\(x:real).
                        (product:(A->bool)->(A->real)->real)
                        (s:A->bool)
                        ((p:real->A->real) (x:real)))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),4;
|miz}));;

let th = Miz3_inline.prove
   (`(!f g s.   (!x. x IN s ==> f(x) = g(x))
                ==> product s (\i. f(i)) = product s g) /\
     (!f g a b. (!i. a <= i /\ i <= b ==> f(i) = g(i))
                ==> product(a..b) (\i. f(i)) = product(a..b) g) /\
     (!f g p.   (!x. p x ==> f x = g x)
                ==> product {y | p y} (\i. f(i)) = product {y | p y} g)`,
    ("@binding:Library/products.ml:974:9:__miz3_local_39634:0", {miz|((((/\) :bool->bool->bool)
  (((!) :((?210028->real)->bool)->bool)
   (\(f :?210028->real).
    (((!) :((?210028->real)->bool)->bool)
     (\(g :?210028->real).
      (((!) :((?210028->bool)->bool)->bool)
       (\(s :?210028->bool).
        ((((==>) :bool->bool->bool)
          (((!) :(?210028->bool)->bool)
           (\(x :?210028).
            ((((==>) :bool->bool->bool)
              ((((IN) :?210028->(?210028->bool)->bool) (x :?210028))
               (s :?210028->bool)))
             ((((=) :real->real->bool)
               ((f :?210028->real) (x :?210028)))
              ((g :?210028->real) (x :?210028)))))))
         ((((=) :real->real->bool)
           (((product :(?210028->bool)->(?210028->real)->real)
             (s :?210028->bool))
            (\(i :?210028). ((f :?210028->real) (i :?210028)))))
          (((product :(?210028->bool)->(?210028->real)->real)
            (s :?210028->bool)) (g :?210028->real)))))))))))
 ((((/\) :bool->bool->bool)
   (((!) :((num->real)->bool)->bool)
    (\(f :num->real).
     (((!) :((num->real)->bool)->bool)
      (\(g :num->real).
       (((!) :(num->bool)->bool)
        (\(a :num).
         (((!) :(num->bool)->bool)
          (\(b :num).
           ((((==>) :bool->bool->bool)
             (((!) :(num->bool)->bool)
              (\(i :num).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((<=) :num->num->bool) (a :num)) (i :num)))
                  ((((<=) :num->num->bool) (i :num)) (b :num))))
                ((((=) :real->real->bool) ((f :num->real) (i :num)))
                 ((g :num->real) (i :num)))))))
            ((((=) :real->real->bool)
              (((product :(num->bool)->(num->real)->real)
                ((((..) :num->num->num->bool) (a :num)) (b :num)))
               (\(i :num). ((f :num->real) (i :num)))))
             (((product :(num->bool)->(num->real)->real)
               ((((..) :num->num->num->bool) (a :num)) (b :num)))
              (g :num->real)))))))))))))
  (((!) :((?210146->real)->bool)->bool)
   (\(f :?210146->real).
    (((!) :((?210146->real)->bool)->bool)
     (\(g :?210146->real).
      (((!) :((?210146->bool)->bool)->bool)
       (\(p :?210146->bool).
        ((((==>) :bool->bool->bool)
          (((!) :(?210146->bool)->bool)
           (\(x :?210146).
            ((((==>) :bool->bool->bool)
              ((p :?210146->bool) (x :?210146)))
             ((((=) :real->real->bool)
               ((f :?210146->real) (x :?210146)))
              ((g :?210146->real) (x :?210146)))))))
         ((((=) :real->real->bool)
           (((product :(?210146->bool)->(?210146->real)->real)
             ((GSPEC :(?210146->bool)->?210146->bool)
              (\(v :?210146).
               (((?) :(?210146->bool)->bool)
                (\(y :?210146).
                 ((((SETSPEC :?210146->bool->?210146->bool)
                    (v :?210146)) ((p :?210146->bool) (y :?210146)))
                  (y :?210146)))))))
            (\(i :?210146). ((f :?210146->real) (i :?210146)))))
          (((product :(?210146->bool)->(?210146->real)->real)
            ((GSPEC :(?210146->bool)->?210146->bool)
             (\(v :?210146).
              (((?) :(?210146->bool)->bool)
               (\(y :?210146).
                ((((SETSPEC :?210146->bool->?210146->bool)
                   (v :?210146)) ((p :?210146->bool) (y :?210146)))
                 (y :?210146))))))) (g :?210146->real)))))))))))) [1]
proof
  !(f:?210028->real) (g:?210028->real) (s:?210028->bool).
      (!(x:?210028).
           (x:?210028) IN (s:?210028->bool)
           ==> (f:?210028->real) (x:?210028) =
               (g:?210028->real) (x:?210028))
      ==> (product:(?210028->bool)->(?210028->real)->real)
          (s:?210028->bool)
          (\(i:?210028). (f:?210028->real) (i:?210028)) =
          (product:(?210028->bool)->(?210028->real)->real)
          (s:?210028->bool)
          (g:?210028->real) [2]
  proof
    let f g be ?210028->real;
    let s be ?210028->bool;
    assume !(x:?210028).
               (x:?210028) IN (s:?210028->bool)
               ==> (f:?210028->real) (x:?210028) =
                   (g:?210028->real) (x:?210028) [3];
    !(x:?210028).
        (x:?210028) IN (s:?210028->bool)
        ==> (\(i:?210028). (f:?210028->real) (i:?210028)) (x:?210028) =
            (g:?210028->real) (x:?210028) [4]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [IN_ELIM_THM; IN_NUMSEG])),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC PRODUCT_EQ),3,4;
  !(f:num->real) (g:num->real) (a:num) (b:num).
      (!(i:num).
           (a:num) <= (i:num) /\ (i:num) <= (b:num)
           ==> (f:num->real) (i:num) = (g:num->real) (i:num))
      ==> (product:(num->bool)->(num->real)->real) ((a:num)..(b:num))
          (\(i:num). (f:num->real) (i:num)) =
          (product:(num->bool)->(num->real)->real) ((a:num)..(b:num))
          (g:num->real) [5]
  proof
    let f g be num->real;
    let a b be num;
    assume !(i:num).
               (a:num) <= (i:num) /\ (i:num) <= (b:num)
               ==> (f:num->real) (i:num) = (g:num->real) (i:num) [6];
    !(x:num).
        (x:num) IN (a:num)..(b:num)
        ==> (\(i:num). (f:num->real) (i:num)) (x:num) =
            (g:num->real) (x:num) [7]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [IN_ELIM_THM; IN_NUMSEG])),6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC PRODUCT_EQ),6,7;
  (((!) :((?210146->real)->bool)->bool)
   (\(f :?210146->real).
    (((!) :((?210146->real)->bool)->bool)
     (\(g :?210146->real).
      (((!) :((?210146->bool)->bool)->bool)
       (\(p :?210146->bool).
        ((((==>) :bool->bool->bool)
          (((!) :(?210146->bool)->bool)
           (\(x :?210146).
            ((((==>) :bool->bool->bool)
              ((p :?210146->bool) (x :?210146)))
             ((((=) :real->real->bool)
               ((f :?210146->real) (x :?210146)))
              ((g :?210146->real) (x :?210146)))))))
         ((((=) :real->real->bool)
           (((product :(?210146->bool)->(?210146->real)->real)
             ((GSPEC :(?210146->bool)->?210146->bool)
              (\(v :?210146).
               (((?) :(?210146->bool)->bool)
                (\(y :?210146).
                 ((((SETSPEC :?210146->bool->?210146->bool)
                    (v :?210146)) ((p :?210146->bool) (y :?210146)))
                  (y :?210146)))))))
            (\(i :?210146). ((f :?210146->real) (i :?210146)))))
          (((product :(?210146->bool)->(?210146->real)->real)
            ((GSPEC :(?210146->bool)->?210146->bool)
             (\(v :?210146).
              (((?) :(?210146->bool)->bool)
               (\(y :?210146).
                ((((SETSPEC :?210146->bool->?210146->bool)
                   (v :?210146)) ((p :?210146->bool) (y :?210146)))
                 (y :?210146))))))) (g :?210146->real)))))))))) [8]
  proof
    let f g be ?210146->real;
    let p be ?210146->bool;
    assume !(x:?210146).
               (p:?210146->bool) (x:?210146)
               ==> (f:?210146->real) (x:?210146) =
                   (g:?210146->real) (x:?210146) [9];
    !(x:?210146).
        (x:?210146) IN {(y:?210146) | (p:?210146->bool) (y:?210146)}
        ==> (\(i:?210146). (f:?210146->real) (i:?210146)) (x:?210146) =
            (g:?210146->real) (x:?210146) [10]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [IN_ELIM_THM; IN_NUMSEG])),9;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC PRODUCT_EQ),9,10;
qed by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),2,5,8;
|miz})) in
    extend_basic_congs (map SPEC_ALL (CONJUNCTS th));;

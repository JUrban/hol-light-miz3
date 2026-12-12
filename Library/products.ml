(* ========================================================================= *)
(* Products of natural numbers and real numbers.                             *)
(* ========================================================================= *)

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Products over natural numbers.                                            *)
(* ------------------------------------------------------------------------- *)

let NPRODUCT_SUPPORT = Miz3_inline.prove
 (`!f s. nproduct (support ( * ) f s) f = nproduct s f`,
  ("@binding:Library/products.ml:11:4:NPRODUCT_SUPPORT:0", {miz|!(f:?174432->num) s. (nproduct (support (*) f s) f = nproduct s f) by REWRITE_TAC [nproduct; ITERATE_SUPPORT];
|miz}));;

let NPRODUCT_UNION = Miz3_inline.prove
 (`!f s t. FINITE s /\ FINITE t /\ DISJOINT s t
           ==> (nproduct (s UNION t) f = nproduct s f * nproduct t f)`,
  ("@binding:Library/products.ml:15:4:NPRODUCT_UNION:0", {miz|!(f:?174459->num) s t. (FINITE s /\ FINITE t /\ DISJOINT s t
==> nproduct (s UNION t) f = nproduct s f * nproduct t f) by SIMP_TAC [nproduct; ITERATE_UNION; MONOIDAL_MUL];
|miz}));;

let NPRODUCT_IMAGE = Miz3_inline.prove
 (`!f g s. (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
           ==> (nproduct (IMAGE f s) g = nproduct s (g o f))`,
  ("@binding:Library/products.ml:20:4:NPRODUCT_IMAGE:0", {miz|!(f:?174540->?174516) g s. ((forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
==> nproduct (IMAGE f s) g = nproduct s (g o f))
proof
  (monoidal :(num->num->num)->bool) (*) [sufficient2] by REWRITE_TAC [MONOIDAL_MUL];
  forall f (g :?174516->num) s.
      (forall (x :?174540) y.
           (x :?174540) IN s /\ y IN s /\ f (x :?174540) = f y
           ==> (x :?174540) = y)
      ==> iterate (*) (IMAGE f s) (g :?174516->num) =
          iterate (*) s ((g :?174516->num) o f) [sufficient] by MATCH_MP_TAC ITERATE_IMAGE, sufficient2;
qed by REWRITE_TAC [nproduct; GSYM NEUTRAL_MUL], sufficient;
|miz}));;

let NPRODUCT_INJECTION = Miz3_inline.prove
 (`!f p s. FINITE s /\
           (!x. x IN s ==> p x IN s) /\
           (!x y. x IN s /\ y IN s /\ p x = p y ==> x = y)
           ==> nproduct s (f o p) = nproduct s f`,
  ("@binding:Library/products.ml:26:4:NPRODUCT_INJECTION:0", {miz|!(f:?174613->num) p s. (FINITE s /\
(forall x. x IN s ==> p x IN s) /\
(forall x y. x IN s /\ y IN s /\ p x = p y ==> x = y)
==> nproduct s (f o p) = nproduct s f)
proof
  (monoidal :(num->num->num)->bool) (*) [sufficient2] by REWRITE_TAC [MONOIDAL_MUL];
  forall (f :?174613->num) p s.
      FINITE s /\
      (forall x. x IN s ==> p x IN s) /\
      (forall x y. x IN s /\ y IN s /\ p x = p y ==> x = y)
      ==> iterate (*) s ((f :?174613->num) o p) =
          iterate (*) s (f :?174613->num) [sufficient] by MATCH_MP_TAC ITERATE_INJECTION, sufficient2;
qed by REWRITE_TAC [nproduct], sufficient;
|miz}));;

let NPRODUCT_ADD_SPLIT = Miz3_inline.prove
 (`!f m n p.
        m <= n + 1
        ==> (nproduct (m..(n+p)) f = nproduct(m..n) f * nproduct(n+1..n+p) f)`,
  ("@binding:Library/products.ml:34:4:NPRODUCT_ADD_SPLIT:0", {miz|forall f m n p.
    m <= n + 1
    ==> nproduct (m..n + p) f =
        nproduct (m..n) f * nproduct (n + 1..n + p) f by SIMP_TAC
  [NUMSEG_ADD_SPLIT;
  NPRODUCT_UNION;
  DISJOINT_NUMSEG;
  FINITE_NUMSEG;
  ARITH_RULE `x < x + 1`];
|miz}));;

let NPRODUCT_POS_LT = Miz3_inline.prove
 (`!f s. FINITE s /\ (!x. x IN s ==> 0 < f x) ==> 0 < nproduct s f`,
  ("@binding:Library/products.ml:41:4:NPRODUCT_POS_LT:0", {miz|!(f:?174707->num) s. (FINITE s /\ (forall x. x IN s ==> 0 < f x) ==> 0 < nproduct s f)
proof
  let f be ?174707->num;
  ((forall x. x IN {} ==> 0 < f x) ==> 0 < nproduct {} f) /\
  (forall x s.
       ((forall x. x IN s ==> 0 < f x) ==> 0 < nproduct s f) /\
       ~(x IN s) /\
       FINITE s
       ==> (forall x'. x' IN x INSERT s ==> 0 < f x')
       ==> 0 < nproduct (x INSERT s) f) [sufficient2] by SIMP_TAC [NPRODUCT_CLAUSES; ARITH; IN_INSERT; LT_MULT];
  forall s.
      FINITE s ==> (forall x. x IN s ==> 0 < f x) ==> 0 < nproduct s f [sufficient] by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let NPRODUCT_POS_LT_NUMSEG = Miz3_inline.prove
 (`!f m n. (!x. m <= x /\ x <= n ==> 0 < f x) ==> 0 < nproduct(m..n) f`,
  ("@binding:Library/products.ml:47:4:NPRODUCT_POS_LT_NUMSEG:0", {miz|forall f m n.
    (forall x. m <= x /\ x <= n ==> 0 < f x) ==> 0 < nproduct (m..n) f by SIMP_TAC [NPRODUCT_POS_LT; FINITE_NUMSEG; IN_NUMSEG];
|miz}));;

let NPRODUCT_OFFSET = Miz3_inline.prove
 (`!f m p. nproduct(m+p..n+p) f = nproduct(m..n) (\i. f(i + p))`,
  ("@binding:Library/products.ml:51:4:NPRODUCT_OFFSET:0", {miz|parameter n be num;
forall f m p.
    nproduct (m + p..n + p) f = nproduct (m..n) (\i. f (i + p)) by (SIMP_TAC [NUMSEG_OFFSET_IMAGE; NPRODUCT_IMAGE; EQ_ADD_RCANCEL; FINITE_NUMSEG] THEN REWRITE_TAC [o_DEF]);
|miz}));;

let NPRODUCT_SING = Miz3_inline.prove
 (`!f x. nproduct {x} f = f(x)`,
  ("@binding:Library/products.ml:57:4:NPRODUCT_SING:0", {miz|!(f:?174812->num) x. (nproduct {x} f = f x) by SIMP_TAC [NPRODUCT_CLAUSES; FINITE_RULES; NOT_IN_EMPTY; MULT_CLAUSES];
|miz}));;

let NPRODUCT_SING_NUMSEG = Miz3_inline.prove
 (`!f n. nproduct(n..n) f = f(n)`,
  ("@binding:Library/products.ml:61:4:NPRODUCT_SING_NUMSEG:0", {miz|forall f n. nproduct (n..n) f = f n by REWRITE_TAC [NUMSEG_SING; NPRODUCT_SING];
|miz}));;

let NPRODUCT_CLAUSES_NUMSEG = Miz3_inline.prove
 (`(!m. nproduct(m..0) f = if m = 0 then f(0) else 1) /\
   (!m n. nproduct(m..SUC n) f = if m <= SUC n then nproduct(m..n) f * f(SUC n)
                                else nproduct(m..n) f)`,
  ("@binding:Library/products.ml:65:4:NPRODUCT_CLAUSES_NUMSEG:0", {miz|parameter f be num->num;
(!m. nproduct (m..0) f = (if m = 0 then f 0 else 1)) /\
(!m n.
     nproduct (m..SUC n) f =
     (if m <= SUC n
      then nproduct (m..n) f * f (SUC n)
      else nproduct (m..n) f)) [1]
proof
  !m.
      nproduct (if m = 0 then {0} else {}) f =
      (if m = 0 then f 0 else 1) [2]
  proof
    let m be num;
    m = 0 ==> nproduct {0} f = (if T then f 0 else 1) [3]
    proof
      assume m = 0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [NPRODUCT_SING; NPRODUCT_CLAUSES; FINITE_NUMSEG; IN_NUMSEG]),4;
    ~(m = 0) ==> nproduct {} f = (if F then f 0 else 1) [5]
    proof
      assume ~(m = 0) [6];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [NPRODUCT_SING; NPRODUCT_CLAUSES; FINITE_NUMSEG; IN_NUMSEG]),6;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,5;
  !m n.
      nproduct (if m <= SUC n then SUC n INSERT (m..n) else m..n) f =
      (if m <= SUC n
       then nproduct (m..n) f * f (SUC n)
       else nproduct (m..n) f) [7]
  proof
    let m n be num;
    m <= SUC n
    ==> nproduct (SUC n INSERT (m..n)) f =
    (if T then nproduct (m..n) f * f (SUC n) else nproduct (m..n) f) [8]
    proof
      assume m <= SUC n [9];
      (if SUC n <= n
       then nproduct (m..n) f
       else f (SUC n) * nproduct (m..n) f) =
      nproduct (m..n) f * f (SUC n) [10]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [ARITH_RULE (parse_term "~(SUC n <= n)"); MULT_AC]),9;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [NPRODUCT_SING; NPRODUCT_CLAUSES; FINITE_NUMSEG; IN_NUMSEG]),9,10;
    ~(m <= SUC n)
    ==> nproduct (m..n) f =
    (if F then nproduct (m..n) f * f (SUC n) else nproduct (m..n) f) [11]
    proof
      assume ~(m <= SUC n) [12];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [NPRODUCT_SING; NPRODUCT_CLAUSES; FINITE_NUMSEG; IN_NUMSEG]),12;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),8,11;
  (!m.
       nproduct (if m = 0 then {0} else {}) f =
       (if m = 0 then f 0 else 1)) /\
  (!m n.
       nproduct (if m <= SUC n then SUC n INSERT (m..n) else m..n) f =
       (if m <= SUC n
        then nproduct (m..n) f * f (SUC n)
        else nproduct (m..n) f)) [13]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NUMSEG_CLAUSES]),13;
|miz}));;

let NPRODUCT_EQ = Miz3_inline.prove
 (`!f g s. (!x. x IN s ==> (f x = g x)) ==> nproduct s f = nproduct s g`,
  ("@binding:Library/products.ml:74:4:NPRODUCT_EQ:0", {miz|!(f:?174928->num) g s. ((forall x. x IN s ==> f x = g x) ==> nproduct s f = nproduct s g)
proof
  (monoidal :(num->num->num)->bool) (*) [sufficient2] by REWRITE_TAC [MONOIDAL_MUL];
  forall (f :?174928->num) g s.
      (forall x. x IN s ==> (f :?174928->num) x = g x)
      ==> iterate (*) s (f :?174928->num) = iterate (*) s g [sufficient] by MATCH_MP_TAC ITERATE_EQ, sufficient2;
qed by REWRITE_TAC [nproduct], sufficient;
|miz}));;

let NPRODUCT_EQ_NUMSEG = Miz3_inline.prove
 (`!f g m n. (!i. m <= i /\ i <= n ==> (f(i) = g(i)))
             ==> (nproduct(m..n) f = nproduct(m..n) g)`,
  ("@binding:Library/products.ml:79:4:NPRODUCT_EQ_NUMSEG:0", {miz|forall f g m n.
    (forall i. m <= i /\ i <= n ==> f i = g i)
    ==> nproduct (m..n) f = nproduct (m..n) g by MESON_TAC [NPRODUCT_EQ; FINITE_NUMSEG; IN_NUMSEG];
|miz}));;

let NPRODUCT_EQ_0 = Miz3_inline.prove
 (`!f s. FINITE s ==> (nproduct s f = 0 <=> ?x. x IN s /\ f(x) = 0)`,
  ("@binding:Library/products.ml:84:4:NPRODUCT_EQ_0:0", {miz|!(f:?175022->num) s. (FINITE s ==> (nproduct s f = 0 <=> (exists x. x IN s /\ f x = 0)))
proof
  let f be ?175022->num;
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
  ("@binding:Library/products.ml:90:4:NPRODUCT_EQ_0_NUMSEG:0", {miz|forall f m n.
    nproduct (m..n) f = 0 <=> (exists x. m <= x /\ x <= n /\ f x = 0) by SIMP_TAC [NPRODUCT_EQ_0; FINITE_NUMSEG; IN_NUMSEG; GSYM CONJ_ASSOC];
|miz}));;

let NPRODUCT_RESTRICT = Miz3_inline.prove
 (`!f s. FINITE s
         ==> nproduct s (\i. if i IN s then f i else 1) = nproduct s f`,
  ("@binding:Library/products.ml:94:4:NPRODUCT_RESTRICT:0", {miz|!(f:?175092->num) s. (FINITE s ==> nproduct s (\i. if i IN s then f i else 1) = nproduct s f)
proof
  let f be ?175092->num;
  let s be ?175092->bool;
  assume FINITE s [hyp];
  forall x. x IN s ==> (\i. if i IN s then f i else 1) x = f x [sufficient] by ASM_SIMP_TAC [];
qed by MATCH_MP_TAC NPRODUCT_EQ, sufficient;
|miz}));;

let NPRODUCT_RESTRICT_SET = Miz3_inline.prove
 (`!P s f. nproduct {i:A | i IN s /\ P i} f =
           nproduct s (\i. if P i then f i else 1)`,
  ("@binding:Library/products.ml:99:4:NPRODUCT_RESTRICT_SET:0", {miz|!(P:A->bool) s f. (nproduct {i | i IN s /\ P i} f =
nproduct s (\i. if P i then f i else 1))
proof
  (monoidal :(num->num->num)->bool) (*) [sufficient2] by REWRITE_TAC [MONOIDAL_MUL];
  forall P s (f :A->num).
      iterate (*) {i | i IN s /\ P i} (f :A->num) =
      iterate (*) s (\i. if P i then (f :A->num) i else neutral (*)) [sufficient] by MATCH_MP_TAC ITERATE_RESTRICT_SET, sufficient2;
qed by REWRITE_TAC [nproduct; GSYM NEUTRAL_MUL], sufficient;
|miz}));;

let NPRODUCT_LE = Miz3_inline.prove
 (`!f s. FINITE s /\ (!x. x IN s ==> f(x) <= g(x))
         ==> nproduct s f <= nproduct s g`,
  ("@binding:Library/products.ml:105:4:NPRODUCT_LE:0", {miz|parameter g be ?175172->num;
forall f s.
    FINITE s /\ (forall x. x IN s ==> f x <= g x)
    ==> nproduct s f <= nproduct s g
proof
  let f be ?175172->num;
  ((forall x. x IN {} ==> f x <= g x) ==> nproduct {} f <= nproduct {} g) /\
  (forall x s.
       ((forall x. x IN s ==> f x <= g x)
        ==> nproduct s f <= nproduct s g) /\
       ~(x IN s) /\
       FINITE s
       ==> (forall x'. x' IN x INSERT s ==> f x' <= g x')
       ==> nproduct (x INSERT s) f <= nproduct (x INSERT s) g) [sufficient2] by (SIMP_TAC [IN_INSERT; NPRODUCT_CLAUSES; NOT_IN_EMPTY; LE_REFL] THEN MESON_TAC [LE_MULT2; LE_0]);
  forall s.
      FINITE s
      ==> (forall x. x IN s ==> f x <= g x)
      ==> nproduct s f <= nproduct s g [sufficient] by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let NPRODUCT_LE_NUMSEG = Miz3_inline.prove
 (`!f m n. (!i. m <= i /\ i <= n ==> f(i) <= g(i))
           ==> nproduct(m..n) f <= nproduct(m..n) g`,
  ("@binding:Library/products.ml:113:4:NPRODUCT_LE_NUMSEG:0", {miz|parameter g be num->num;
forall f m n.
    (forall i. m <= i /\ i <= n ==> f i <= g i)
    ==> nproduct (m..n) f <= nproduct (m..n) g by SIMP_TAC [NPRODUCT_LE; FINITE_NUMSEG; IN_NUMSEG];
|miz}));;

let NPRODUCT_EQ_1 = Miz3_inline.prove
 (`!f s. (!x:A. x IN s ==> f(x) = 1) ==> nproduct s f = 1`,
  ("@binding:Library/products.ml:118:4:NPRODUCT_EQ_1:0", {miz|forall f s. (!(x :A). x IN s ==> f x = 1) ==> nproduct s f = 1 by (REWRITE_TAC [nproduct; GSYM NEUTRAL_MUL] THEN SIMP_TAC [ITERATE_EQ_NEUTRAL; MONOIDAL_MUL]);
|miz}));;

let NPRODUCT_EQ_1_NUMSEG = Miz3_inline.prove
 (`!f m n. (!i. m <= i /\ i <= n ==> f(i) = 1) ==> nproduct(m..n) f = 1`,
  ("@binding:Library/products.ml:123:4:NPRODUCT_EQ_1_NUMSEG:0", {miz|forall f m n.
    (forall i. m <= i /\ i <= n ==> f i = 1) ==> nproduct (m..n) f = 1 by SIMP_TAC [NPRODUCT_EQ_1; IN_NUMSEG];
|miz}));;

let NPRODUCT_MUL_GEN = Miz3_inline.prove
 (`!f g s.
       FINITE {x | x IN s /\ ~(f x = 1)} /\ FINITE {x | x IN s /\ ~(g x = 1)}
       ==> nproduct s (\x. f x * g x) = nproduct s f * nproduct s g`,
  ("@binding:Library/products.ml:127:4:NPRODUCT_MUL_GEN:0", {miz|!(f:?175377->num) g s. (FINITE {x | x IN s /\ ~(f x = 1)} /\ FINITE {x | x IN s /\ ~(g x = 1)}
==> nproduct s (\x. f x * g x) = nproduct s f * nproduct s g)
proof
  (monoidal :(num->num->num)->bool) (*) [sufficient2] by ACCEPT_TAC MONOIDAL_MUL;
  forall (f :?175377->num) g s.
      FINITE (support (*) (f :?175377->num) s) /\
      FINITE (support (*) g s)
      ==> iterate (*) s (\x. (f :?175377->num) x * g x) =
          iterate (*) s (f :?175377->num) * iterate (*) s g [sufficient] by MATCH_MP_TAC ITERATE_OP_GEN, sufficient2;
qed by REWRITE_TAC [GSYM NEUTRAL_MUL; GSYM support; nproduct], sufficient;
|miz}));;

let NPRODUCT_MUL = Miz3_inline.prove
 (`!f g s. FINITE s
           ==> nproduct s (\x. f x * g x) = nproduct s f * nproduct s g`,
  ("@binding:Library/products.ml:134:4:NPRODUCT_MUL:0", {miz|!(f:?175416->num) g s. (FINITE s ==> nproduct s (\x. f x * g x) = nproduct s f * nproduct s g)
proof
  let f be ?175416->num;
  let g be ?175416->num;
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
  ("@binding:Library/products.ml:140:4:NPRODUCT_MUL_NUMSEG:0", {miz|forall f g m n.
    nproduct (m..n) (\x. f x * g x) =
    nproduct (m..n) f * nproduct (m..n) g by SIMP_TAC [NPRODUCT_MUL; FINITE_NUMSEG];
|miz}));;

let NPRODUCT_CONST = Miz3_inline.prove
 (`!c s. FINITE s ==> nproduct s (\x. c) = c EXP (CARD s)`,
  ("@binding:Library/products.ml:145:4:NPRODUCT_CONST:0", {miz|!c (s:?175491->bool). (FINITE s ==> nproduct s (\x. c) = c EXP CARD s)
proof
  let c be num;
  (nproduct :(?175491->bool)->(?175491->num)->num) ({} :?175491->bool)
  (\x. c) =
  c EXP CARD ({} :?175491->bool) /\
  (forall x s.
       (nproduct :(?175491->bool)->(?175491->num)->num) s (\x. c) =
       c EXP CARD s /\
       ~(x IN s) /\
       FINITE s
       ==> (nproduct :(?175491->bool)->(?175491->num)->num) (x INSERT s)
           (\x. c) =
           c EXP CARD (x INSERT s)) [sufficient] by SIMP_TAC [NPRODUCT_CLAUSES; CARD_CLAUSES; EXP];
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let NPRODUCT_CONST_NUMSEG = Miz3_inline.prove
 (`!c m n. nproduct (m..n) (\x. c) = c EXP ((n + 1) - m)`,
  ("@binding:Library/products.ml:150:4:NPRODUCT_CONST_NUMSEG:0", {miz|forall c m n. nproduct (m..n) (\x. c) = c EXP ((n + 1) - m) by SIMP_TAC [NPRODUCT_CONST; CARD_NUMSEG; FINITE_NUMSEG];
|miz}));;

let NPRODUCT_CONST_NUMSEG_1 = Miz3_inline.prove
 (`!c n. nproduct(1..n) (\x. c) = c EXP n`,
  ("@binding:Library/products.ml:154:4:NPRODUCT_CONST_NUMSEG_1:0", {miz|forall c n. nproduct (1..n) (\x. c) = c EXP n by SIMP_TAC [NPRODUCT_CONST; CARD_NUMSEG_1; FINITE_NUMSEG];
|miz}));;

let NPRODUCT_ONE = Miz3_inline.prove
 (`!s. nproduct s (\n. 1) = 1`,
  ("@binding:Library/products.ml:158:4:NPRODUCT_ONE:0", {miz|!(s:?175560->bool). (nproduct s (\n. 1) = 1) by SIMP_TAC [NPRODUCT_EQ_1];
|miz}));;

let NPRODUCT_CLOSED = Miz3_inline.prove
 (`!P f:A->num s.
        P(1) /\ (!x y. P x /\ P y ==> P(x * y)) /\ (!a. a IN s ==> P(f a))
        ==> P(nproduct s f)`,
  ("@binding:Library/products.ml:162:4:NPRODUCT_CLOSED:0", {miz|!P (f:A->num) s. (P 1 /\
(forall x y. P x /\ P y ==> P (x * y)) /\
(forall a. a IN s ==> P (f a))
==> P (nproduct s f))
proof
  let P be num->bool;
  let f be A->num;
  let s be A->bool;
  assume P 1 /\
  (forall x y. P x /\ P y ==> P (x * y)) /\
  (forall a. a IN s ==> P (f a)) [hyp];
  (forall P.
       P (neutral (*)) /\ (forall x y. P x /\ P y ==> P (x * y))
       ==> (!(f :A->num).
            forall s.
                (forall x. x IN s /\ ~(f x = neutral (*)) ==> P (f x))
                ==> P (iterate (*) s f)))
  ==> P (nproduct s (f :A->num)) [sufficient] by (DISCH_THEN ((o) MP_TAC (SPEC `P:num->bool`)) THEN ASM_SIMP_TAC [NEUTRAL_MUL; GSYM nproduct]), hyp;
qed by MP_TAC (MATCH_MP ITERATE_CLOSED MONOIDAL_MUL), hyp, sufficient;
|miz}));;

let NPRODUCT_RELATED = Miz3_inline.prove
 (`!R (f:A->num) g s.
        R 1 1 /\
        (!m n m' n'. R m n /\ R m' n' ==> R (m * m') (n * n')) /\
        FINITE s /\ (!i. i IN s ==> R (f i) (g i))
        ==> R (nproduct s f) (nproduct s g)`,
  ("@binding:Library/products.ml:170:4:NPRODUCT_RELATED:0", {miz|!R (f:A->num) g s. (R 1 1 /\
(forall m n m' n'. R m n /\ R m' n' ==> R (m * m') (n * n')) /\
FINITE s /\
(forall i. i IN s ==> R (f i) (g i))
==> R (nproduct s f) (nproduct s g))
proof
  forall R.
      R 1 1
      ==> (forall m n.
               R m n ==> (forall m' n'. R m' n' ==> R (m * m') (n * n')))
      ==> (forall f g (s :A->bool).
               FINITE (s :A->bool)
               ==> (forall i. i IN (s :A->bool) ==> R (f i) (g i))
               ==> R (nproduct (s :A->bool) f) (nproduct (s :A->bool) g)) [sufficient]
  proof
    let R be num->num->bool;
    assume R 1 1 [hyp];
    assume forall m n. R m n ==> (forall m' n'. R m' n' ==> R (m * m') (n * n')) [hyp2];
    (R (neutral (*)) (neutral (*)) /\
     (forall x1 y1 x2 y2. R x1 x2 /\ R y1 y2 ==> R (x1 * y1) (x2 * y2))
     ==> (forall f g (s :A->bool).
              FINITE (s :A->bool) /\
              (forall x. x IN (s :A->bool) ==> R (f x) (g x))
              ==> R (iterate (*) (s :A->bool) f)
                  (iterate (*) (s :A->bool) g)))
    ==> (forall f g (s :A->bool).
             FINITE (s :A->bool)
             ==> (forall i. i IN (s :A->bool) ==> R (f i) (g i))
             ==> R (nproduct (s :A->bool) f) (nproduct (s :A->bool) g)) [sufficient2] by (ASM_REWRITE_TAC [GSYM nproduct; NEUTRAL_MUL] THEN ASM_MESON_TAC []), hyp, hyp2;
  qed by MP_TAC
    (ISPEC `R:num->num->bool`
       (MATCH_MP ITERATE_RELATED MONOIDAL_MUL)), hyp, hyp2, sufficient2;
qed by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let NPRODUCT_CLOSED_NONEMPTY = Miz3_inline.prove
 (`!P f:A->num s.
        FINITE s /\ ~(s = {}) /\
        (!x y. P x /\ P y ==> P(x * y)) /\ (!a. a IN s ==> P(f a))
        ==> P(nproduct s f)`,
  ("@binding:Library/products.ml:182:4:NPRODUCT_CLOSED_NONEMPTY:0", {miz|!P (f:A->num) s. (FINITE s /\
~(s = {}) /\
(forall x y. P x /\ P y ==> P (x * y)) /\
(forall a. a IN s ==> P (f a))
==> P (nproduct s f))
proof
  let P be num->bool;
  let f be A->num;
  let s be A->bool;
  assume FINITE s /\
  ~(s = {}) /\
  (forall x y. P x /\ P y ==> P (x * y)) /\
  (forall a. a IN s ==> P (f a)) [hyp];
  (forall P.
       (forall x y. P x /\ P y ==> P (x * y))
       ==> (!(f :A->num).
            forall s.
                FINITE s /\ ~(s = {}) /\ (forall x. x IN s ==> P (f x))
                ==> P (iterate (*) s f)))
  ==> P (nproduct s (f :A->num)) [sufficient] by (DISCH_THEN ((o) MP_TAC (SPEC `P:num->bool`)) THEN ASM_SIMP_TAC [NEUTRAL_MUL; GSYM nproduct]), hyp;
qed by MP_TAC (MATCH_MP ITERATE_CLOSED_NONEMPTY MONOIDAL_MUL), hyp, sufficient;
|miz}));;

let NPRODUCT_RELATED_NONEMPTY = Miz3_inline.prove
 (`!R (f:A->num) g s.
        (!m n m' n'. R m n /\ R m' n' ==> R (m * m') (n * n')) /\
        FINITE s /\ ~(s = {}) /\ (!i. i IN s ==> R (f i) (g i))
        ==> R (nproduct s f) (nproduct s g)`,
  ("@binding:Library/products.ml:192:4:NPRODUCT_RELATED_NONEMPTY:0", {miz|!R (f:A->num) g s. ((forall m n m' n'. R m n /\ R m' n' ==> R (m * m') (n * n')) /\
FINITE s /\
~(s = {}) /\
(forall i. i IN s ==> R (f i) (g i))
==> R (nproduct s f) (nproduct s g))
proof
  forall R.
      (forall m n.
           R m n ==> (forall m' n'. R m' n' ==> R (m * m') (n * n')))
      ==> (forall f g (s :A->bool).
               FINITE (s :A->bool)
               ==> ~((s :A->bool) = {})
               ==> (forall i. i IN (s :A->bool) ==> R (f i) (g i))
               ==> R (nproduct (s :A->bool) f) (nproduct (s :A->bool) g)) [sufficient]
  proof
    let R be num->num->bool;
    assume forall m n. R m n ==> (forall m' n'. R m' n' ==> R (m * m') (n * n')) [hyp];
    ((forall x1 y1 x2 y2. R x1 x2 /\ R y1 y2 ==> R (x1 * y1) (x2 * y2))
     ==> (forall f g (s :A->bool).
              FINITE (s :A->bool) /\
              ~((s :A->bool) = {}) /\
              (forall x. x IN (s :A->bool) ==> R (f x) (g x))
              ==> R (iterate (*) (s :A->bool) f)
                  (iterate (*) (s :A->bool) g)))
    ==> (forall f g (s :A->bool).
             FINITE (s :A->bool)
             ==> ~((s :A->bool) = {})
             ==> (forall i. i IN (s :A->bool) ==> R (f i) (g i))
             ==> R (nproduct (s :A->bool) f) (nproduct (s :A->bool) g)) [sufficient2] by (ASM_REWRITE_TAC [GSYM nproduct; NEUTRAL_MUL] THEN ASM_MESON_TAC []), hyp;
  qed by MP_TAC
    (ISPEC `R:num->num->bool`
       (MATCH_MP ITERATE_RELATED_NONEMPTY MONOIDAL_MUL)), hyp, sufficient2;
qed by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let CONG_NPRODUCT = Miz3_inline.prove
 (`!n f g s:A->bool.
         FINITE s /\ (!x. x IN s ==> (f x == g x) (mod n))
         ==> (nproduct s f == nproduct s g) (mod n)`,
  ("@binding:Library/products.ml:203:4:CONG_NPRODUCT:0", {miz|!n (f:A->num) g s. (FINITE s /\ (forall x. x IN s ==> (f x == g x) (mod n))
==> (nproduct s f == nproduct s g) (mod n))
proof
  let n be num;
  let f g be A->num;
  let s be A->bool;
  assume FINITE s /\ (forall x. x IN s ==> (f x == g x) (mod n)) [hyp];
  ((1 == 1) (mod n) /\
   (forall m n' m' n''.
        (m == n') (mod n) /\ (m' == n'') (mod n)
        ==> (m * m' == n' * n'') (mod n))
   ==> (nproduct s f == nproduct s g) (mod n))
  ==> (nproduct s f == nproduct s g) (mod n) [sufficient2] by (DISCH_THEN MATCH_MP_TAC THEN CONV_TAC NUMBER_RULE), hyp;
  ((\x y. (x == y) (mod n)) 1 1 /\
   (forall m n' m' n''.
        (\x y. (x == y) (mod n)) m n' /\ (\x y. (x == y) (mod n)) m' n''
        ==> (\x y. (x == y) (mod n)) (m * m') (n' * n'')) /\
   FINITE s /\
   (forall i. i IN s ==> (\x y. (x == y) (mod n)) (f i) (g i))
   ==> (\x y. (x == y) (mod n)) (nproduct s f) (nproduct s g))
  ==> (nproduct s f == nproduct s g) (mod n) [sufficient] by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by MP_TAC
  (ISPECL
     [`\x y:num. (x == y) (mod n)`;
     `f:A->num`;
     `g:A->num`;
     `s:A->bool`] NPRODUCT_RELATED), hyp, sufficient;
|miz}));;

let NPRODUCT_CLAUSES_LEFT = Miz3_inline.prove
 (`!f m n. m <= n ==> nproduct(m..n) f = f(m) * nproduct(m+1..n) f`,
  ("@binding:Library/products.ml:213:4:NPRODUCT_CLAUSES_LEFT:0", {miz|forall f m n.
    m <= n ==> nproduct (m..n) f = f m * nproduct (m + 1..n) f by (SIMP_TAC [GSYM NUMSEG_LREC; NPRODUCT_CLAUSES; FINITE_NUMSEG; IN_NUMSEG] THEN ARITH_TAC);
|miz}));;

let NPRODUCT_CLAUSES_RIGHT = Miz3_inline.prove
 (`!f m n. 0 < n /\ m <= n ==> nproduct(m..n) f = nproduct(m..n-1) f * f(n)`,
  ("@binding:Library/products.ml:218:4:NPRODUCT_CLAUSES_RIGHT:0", {miz|forall f m n.
    0 < n /\ m <= n ==> nproduct (m..n) f = nproduct (m..n - 1) f * f n
proof
  let f be num->num;
  let m be num;
  0 < 0 /\ m <= 0 ==> nproduct (m..0) f = nproduct (m..0 - 1) f * f 0 [base] by SIMP_TAC [LT_REFL; NPRODUCT_CLAUSES_NUMSEG; SUC_SUB1];
  now [step]
    let n be num;
    thus 0 < SUC n /\ m <= SUC n
    ==> nproduct (m..SUC n) f = nproduct (m..SUC n - 1) f * f (SUC n) by SIMP_TAC [LT_REFL; NPRODUCT_CLAUSES_NUMSEG; SUC_SUB1];
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let NPRODUCT_SUPERSET = Miz3_inline.prove
 (`!f:A->num u v.
        u SUBSET v /\ (!x. x IN v /\ ~(x IN u) ==> f(x) = 1)
        ==> nproduct v f = nproduct u f`,
  ("@binding:Library/products.ml:223:4:NPRODUCT_SUPERSET:0", {miz|!(f:A->num) u v. (u SUBSET v /\ (forall x. x IN v /\ ~(x IN u) ==> f x = 1)
==> nproduct v f = nproduct u f) by SIMP_TAC [nproduct; GSYM NEUTRAL_MUL; ITERATE_SUPERSET; MONOIDAL_MUL];
|miz}));;

let NPRODUCT_UNIV = Miz3_inline.prove
 (`!f:A->num s.
        support ( * ) f (:A) SUBSET s ==> nproduct s f = nproduct (:A) f`,
  ("@binding:Library/products.ml:229:4:NPRODUCT_UNIV:0", {miz|!f s. (support (*) f (:A) SUBSET s ==> nproduct s f = nproduct (:A) f)
proof
  (monoidal :(num->num->num)->bool) (*) [sufficient2] by REWRITE_TAC [MONOIDAL_MUL];
  (!(f :A->num).
   forall s.
       support (*) f (:A) SUBSET s
       ==> iterate (*) s f = iterate (*) (:A) f) [sufficient] by MATCH_MP_TAC ITERATE_UNIV, sufficient2;
qed by REWRITE_TAC [nproduct], sufficient;
|miz}));;

let NPRODUCT_PAIR = Miz3_inline.prove
 (`!f m n. nproduct(2*m..2*n+1) f = nproduct(m..n) (\i. f(2*i) * f(2*i+1))`,
  ("@binding:Library/products.ml:235:4:NPRODUCT_PAIR:0", {miz|forall f m n.
    nproduct (2 * m..2 * n + 1) f =
    nproduct (m..n) (\i. f (2 * i) * f (2 * i + 1)) by (MP_TAC (MATCH_MP ITERATE_PAIR MONOIDAL_MUL) THEN REWRITE_TAC [nproduct; NEUTRAL_MUL]);
|miz}));;

let NPRODUCT_REFLECT = Miz3_inline.prove
 (`!x m n. nproduct(m..n) x =
           if n < m then 1 else nproduct(0..n-m) (\i. x(n - i))`,
  ("@binding:Library/products.ml:240:4:NPRODUCT_REFLECT:0", {miz|forall x m n.
    nproduct (m..n) x =
    (if n < m then 1 else nproduct (0..n - m) (\i. x (n - i)))
proof
  let x be num->num;
  let m n be num;
  iterate (*) (m..n) x =
  (if n < m then 1 else iterate (*) (0..n - m) (\i. x (n - i))) [sufficient] by (GEN_REWRITE_TAC LAND_CONV [MATCH_MP ITERATE_REFLECT MONOIDAL_MUL] THEN REWRITE_TAC [NEUTRAL_MUL]);
qed by REWRITE_TAC [nproduct], sufficient;
|miz}));;

let NPRODUCT_DELETE = Miz3_inline.prove
 (`!f s a. FINITE s /\ a IN s
           ==> f(a) * nproduct(s DELETE a) f = nproduct s f`,
  ("@binding:Library/products.ml:247:4:NPRODUCT_DELETE:0", {miz|!(f:?176193->num) s a. (FINITE s /\ a IN s ==> f a * nproduct (s DELETE a) f = nproduct s f) by SIMP_TAC [nproduct; ITERATE_DELETE; MONOIDAL_MUL];
|miz}));;

let NPRODUCT_FACT = Miz3_inline.prove
 (`!n. nproduct(1..n) (\m. m) = FACT n`,
  ("@binding:Library/products.ml:252:4:NPRODUCT_FACT:0", {miz|forall n. nproduct (1..n) (\m. m) = FACT n
proof
  nproduct (1..0) (\m. m) = FACT 0 [base] by REWRITE_TAC [NPRODUCT_CLAUSES_NUMSEG; FACT; ARITH];
  now [step]
    let n be num;
    assume nproduct (1..n) (\m. m) = FACT n [hyp];
    thus nproduct (1..SUC n) (\m. m) = FACT (SUC n) by (REWRITE_TAC [NPRODUCT_CLAUSES_NUMSEG; FACT; ARITH] THEN ASM_REWRITE_TAC [ARITH_RULE `1 <= SUC n`; MULT_SYM]), hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let NPRODUCT_DELTA = Miz3_inline.prove
 (`!s a. nproduct s (\x. if x = a then b else 1) =
         (if a IN s then b else 1)`,
  ("@binding:Library/products.ml:257:4:NPRODUCT_DELTA:0", {miz|parameter b be num;
!(s:?176253->bool) a. (nproduct s (\x. if x = a then b else 1) = (if a IN s then b else 1)) by (REWRITE_TAC [nproduct; GSYM NEUTRAL_MUL] THEN SIMP_TAC [ITERATE_DELTA; MONOIDAL_MUL]);
|miz}));;

let EXP_NSUM = Miz3_inline.prove
 (`!m n s:A->bool.
        FINITE s ==> m EXP (nsum s n) = nproduct s (\i. m EXP n i)`,
  ("@binding:Library/products.ml:263:4:EXP_NSUM:0", {miz|!m (n:A->num) s. (FINITE s ==> m EXP nsum s n = nproduct s (\i. m EXP n i))
proof
  let m be num;
  let n be A->num;
  m EXP nsum {} n = nproduct {} (\i. m EXP n i) /\
  (forall x s.
       m EXP nsum s n = nproduct s (\i. m EXP n i) /\
       ~(x IN s) /\
       FINITE s
       ==> m EXP nsum (x INSERT s) n =
           nproduct (x INSERT s) (\i. m EXP n i)) [sufficient] by SIMP_TAC [NSUM_CLAUSES; NPRODUCT_CLAUSES; EXP; EXP_ADD];
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let HAS_SIZE_CART = Miz3_inline.prove
 (`!P m. (!i. 1 <= i /\ i <= dimindex(:N) ==> {x | P i x} HAS_SIZE m i)
         ==> {v:A^N | !i. 1 <= i /\ i <= dimindex(:N) ==> P i (v$i)}
             HAS_SIZE nproduct (1..dimindex(:N)) m`,
  ("@binding:Library/products.ml:269:4:HAS_SIZE_CART:0", {miz|!P m.
    (!i. 1 <= i /\ i <= dimindex (:N) ==> {x | P i x} HAS_SIZE m i)
    ==> {(v' :A^N) | !i.
                         1 <= i /\ i <= dimindex (:N)
                         ==> P i ((v' :A^N)$i)} HAS_SIZE
        nproduct (1..dimindex (:N)) m [1]
proof
  let P be num->A->bool;
  let m be num->num;
  (!i. 1 <= i /\ i <= dimindex (:N) ==> {x | P i x} HAS_SIZE m i)
  ==> {(v' :A^N) | !i.
                       1 <= i /\ i <= dimindex (:N)
                       ==> P i ((v' :A^N)$i)} HAS_SIZE
      nproduct (1..dimindex (:N)) m [2]
  proof
    assume !i.
               1 <= i /\ i <= dimindex (:N)
               ==> {x | P i x} HAS_SIZE m i [3];
    {(v' :A^N) | !i. 1 <= i /\ i <= dimindex (:N) ==> (v' :A^N)$i = (@x. F)} =
    {(lambda i. @x. F)} [4]
      by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [EXTENSION; IN_SING; IN_ELIM_THM; CART_EQ; LAMBDA_BETA]),3;
    0 <= dimindex (:N)
    ==> {(v' :A^N) | !i. 1 <= i /\ i <= dimindex (:N) ==> (v' :A^N)$i = (@x. F)} HAS_SIZE
    1 [5] by MIZ3_HOL_BRANCHES [""] 1 (SUBGOAL_THEN
  (parse_term
     "{v | !i. 1 <= i /\\ i <= dimindex (:N) ==> v$i = (@x. F)} =\n      {(lambda i. @x. F):A^N}")
  (fun th -> SIMP_TAC [th; HAS_SIZE; FINITE_SING; CARD_SING])),3,4;
    0 <= dimindex (:N)
    ==> {(v' :A^N) | !i.
               1 <= i /\ i <= dimindex (:N) /\ 0 < i
               ==> (v' :A^N)$i = (@x. F)} HAS_SIZE
    1 [6]
      by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC
  [ARITH_RULE
     (parse_term "1 <= i /\\ i <= n /\\ 0 < i <=> 1 <= i /\\ i <= n")]),3,5;
    0 <= dimindex (:N)
    ==> {(v' :A^N) | (!i.
                1 <= i /\ i <= dimindex (:N) /\ i <= 0
                ==> P i ((v' :A^N)$i)) /\
           (!i.
                1 <= i /\ i <= dimindex (:N) /\ 0 < i
                ==> (v' :A^N)$i = (@x. F))} HAS_SIZE
    1 [7]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "1 <= i /\\ i <= n /\\ i <= 0 <=> F")]),3,6;
    0 <= dimindex (:N)
    ==> {(v' :A^N) | (!i.
                1 <= i /\ i <= dimindex (:N) /\ i <= 0
                ==> P i ((v' :A^N)$i)) /\
           (!i.
                1 <= i /\ i <= dimindex (:N) /\ 0 < i
                ==> (v' :A^N)$i = (@x. F))} HAS_SIZE
    nproduct (1..0) m [8]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NPRODUCT_CLAUSES_NUMSEG; ARITH_EQ]),3,7;
    !n.
    (n <= dimindex (:N)
    ==> {(v' :A^N) | (!i.
                     1 <= i /\ i <= dimindex (:N) /\ i <= n
                     ==> P i ((v' :A^N)$i)) /\
                (!i.
                     1 <= i /\ i <= dimindex (:N) /\ n < i
                     ==> (v' :A^N)$i = (@x. F))} HAS_SIZE
    nproduct (1..n) m)
    ==> SUC n <= dimindex (:N)
    ==> {(v' :A^N) | (!i.
                    1 <= i /\ i <= dimindex (:N) /\ i <= SUC n
                    ==> P i ((v' :A^N)$i)) /\
               (!i.
                    1 <= i /\ i <= dimindex (:N) /\ SUC n < i
                    ==> (v' :A^N)$i = (@x. F))} HAS_SIZE
    nproduct (1..SUC n) m [9]
    proof
      let n be num;
      assume n <= dimindex (:N)
             ==> {(v' :A^N) | (!i.
                                   1 <= i /\
                                   i <= dimindex (:N) /\
                                   i <= n
                                   ==> P i ((v' :A^N)$i)) /\
                              (!i.
                                   1 <= i /\
                                   i <= dimindex (:N) /\
                                   n < i
                                   ==> (v' :A^N)$i = (@x. F))} HAS_SIZE
                 nproduct (1..n) m [10];
      SUC n <= dimindex (:N)
      ==> {(v' :A^N) | (!i.
                            1 <= i /\ i <= dimindex (:N) /\ i <= SUC n
                            ==> P i ((v' :A^N)$i)) /\
                       (!i.
                            1 <= i /\ i <= dimindex (:N) /\ SUC n < i
                            ==> (v' :A^N)$i = (@x. F))} HAS_SIZE
          (if 1 <= SUC n
           then nproduct (1..n) m * m (SUC n)
           else nproduct (1..n) m) [11]
      proof
        assume SUC n <= dimindex (:N) [12];
        !x (v :A^N).
            P (SUC n) x /\
            (!i.
                 1 <= i /\ i <= dimindex (:N) /\ i <= n
                 ==> P i ((v :A^N)$i)) /\
            (!i.
                 1 <= i /\ i <= dimindex (:N) /\ n < i
                 ==> (v :A^N)$i = (@x. F))
            ==> (!i.
                     1 <= i /\ i <= dimindex (:N) /\ i <= SUC n
                     ==> P i (if i = SUC n then x else (v :A^N)$i)) /\
                (!i.
                     1 <= i /\ i <= dimindex (:N) /\ SUC n < i
                     ==> (if i = SUC n then x else (v :A^N)$i) =
                         (@x. F)) [13]
        proof
          let x be A;
          let v be A^N;
          (!i. 1 <= i /\ i <= dimindex (:N) /\ n < i ==> v$i = (@x. F))
          ==> (!i.
                   1 <= i /\ i <= dimindex (:N) /\ i <= n ==> P i (v$i))
          ==> P (SUC n) x
          ==> (!i.
                   1 <= i /\ i <= dimindex (:N) /\ i <= SUC n
                   ==> P i (if i = SUC n then x else v$i)) /\
              (!i.
                   1 <= i /\ i <= dimindex (:N) /\ SUC n < i
                   ==> (if i = SUC n then x else v$i) = (@x. F)) [14]
          proof
            assume !i.
                       1 <= i /\ i <= dimindex (:N) /\ n < i
                       ==> v$i = (@x. F) [15];
            assume !i.
                       1 <= i /\ i <= dimindex (:N) /\ i <= n
                       ==> P i (v$i) [16];
            assume P (SUC n) x [17];
            !i.
                i <= SUC n
                ==> i <= dimindex (:N)
                ==> 1 <= i
                ==> P i (if i = SUC n then x else v$i) [18]
            proof
              let i be num;
              assume i <= SUC n [19];
              assume i <= dimindex (:N) [20];
              assume 1 <= i [21];
              i = SUC n ==> P i x [22]
              proof
                assume i = SUC n [23];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LT_REFL]),3,10,12,17,16,15,21,20,19,23;
              ~(i = SUC n) ==> P i (v$i) [24]
              proof
                assume ~(i = SUC n) [25];
                1 <= i /\ i <= dimindex (:N) /\ i <= n [26]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),3,10,12,17,15,21,20,19,25;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),3,10,12,17,16,15,21,20,19,25,26;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),3,10,12,17,16,15,21,20,19,22,24;
            !i.
                1 <= i /\ i <= dimindex (:N) /\ i <= SUC n
                ==> P i (if i = SUC n then x else v$i) [27]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),3,10,12,17,16,15,18;
            !i.
                SUC n < i
                ==> i <= dimindex (:N)
                ==> 1 <= i
                ==> (if i = SUC n then x else v$i) = (@x. F) [28]
            proof
              let i be num;
              assume SUC n < i [29];
              assume i <= dimindex (:N) [30];
              assume 1 <= i [31];
              i = SUC n ==> x = (@x. F) [32]
              proof
                assume i = SUC n [33];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (TRY ASM_ARITH_TAC),3,10,12,17,16,15,31,30,29,33;
              ~(i = SUC n) ==> v$i = (@x. F) [34]
              proof
                assume ~(i = SUC n) [35];
                1 <= i /\ i <= dimindex (:N) /\ n < i [36]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),3,10,12,17,16,31,30,29,35;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),3,10,12,17,16,15,31,30,29,35,36;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),3,10,12,17,16,15,31,30,29,32,34;
            !i.
                1 <= i /\ i <= dimindex (:N) /\ SUC n < i
                ==> (if i = SUC n then x else v$i) = (@x. F) [37]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),3,10,12,17,16,15,28;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,10,12,17,16,15,27,37;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),3,10,12,14;
        !x v.
            x IN {x | P (SUC n) x} /\
            v IN
            {(v' :A^N) | (!i.
                              1 <= i /\ i <= dimindex (:N) /\ i <= n
                              ==> P i ((v' :A^N)$i)) /\
                         (!i.
                              1 <= i /\ i <= dimindex (:N) /\ n < i
                              ==> (v' :A^N)$i = (@x. F))}
            ==> (lambda i. if i = SUC n then x else v$i) IN
                {(v' :A^N) | (!i.
                                  1 <= i /\
                                  i <= dimindex (:N) /\
                                  i <= SUC n
                                  ==> P i ((v' :A^N)$i)) /\
                             (!i.
                                  1 <= i /\
                                  i <= dimindex (:N) /\
                                  SUC n < i
                                  ==> (v' :A^N)$i = (@x. F))} [38]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [IN_ELIM_THM; LAMBDA_BETA]),3,10,12,13;
        IMAGE (\(x,v). lambda i. if i = SUC n then x else v$i)
        {x,(v' :A^N) | x IN {x | P (SUC n) x} /\
                       (v' :A^N) IN
                       {(v' :A^N) | (!i.
                                         1 <= i /\
                                         i <= dimindex (:N) /\
                                         i <= n
                                         ==> P i ((v' :A^N)$i)) /\
                                    (!i.
                                         1 <= i /\
                                         i <= dimindex (:N) /\
                                         n < i
                                         ==> (v' :A^N)$i = (@x. F))}} SUBSET
        {(v' :A^N) | (!i.
                          1 <= i /\ i <= dimindex (:N) /\ i <= SUC n
                          ==> P i ((v' :A^N)$i)) /\
                     (!i.
                          1 <= i /\ i <= dimindex (:N) /\ SUC n < i
                          ==> (v' :A^N)$i = (@x. F))} [39]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC]),3,10,12,38;
        !v.
            v IN
            {(v' :A^N) | (!i.
                              1 <= i /\
                              i <= dimindex (:N) /\
                              i <= SUC n
                              ==> P i ((v' :A^N)$i)) /\
                         (!i.
                              1 <= i /\ i <= dimindex (:N) /\ SUC n < i
                              ==> (v' :A^N)$i = (@x. F))}
            ==> (?p1 p2.
                     v = (lambda i. if i = SUC n then p1 else p2$i) /\
                     p1 IN {x | P (SUC n) x} /\
                     p2 IN
                     {(v' :A^N) | (!i.
                                       1 <= i /\
                                       i <= dimindex (:N) /\
                                       i <= n
                                       ==> P i ((v' :A^N)$i)) /\
                                  (!i.
                                       1 <= i /\
                                       i <= dimindex (:N) /\
                                       n < i
                                       ==> (v' :A^N)$i = (@x. F))}) [40]
        proof
          let v be A^N;
          (!i.
               1 <= i /\ i <= dimindex (:N) /\ SUC n < i
               ==> v$i = (@x. F))
          ==> (!i.
                   1 <= i /\ i <= dimindex (:N) /\ i <= SUC n
                   ==> P i (v$i))
          ==> (?p1 (p2 :A^N).
                   v =
                   (lambda i. if i = SUC n then p1 else (p2 :A^N)$i) /\
                   P (SUC n) p1 /\
                   (!i.
                        1 <= i /\ i <= dimindex (:N) /\ i <= n
                        ==> P i ((p2 :A^N)$i)) /\
                   (!i.
                        1 <= i /\ i <= dimindex (:N) /\ n < i
                        ==> (p2 :A^N)$i = (@x. F))) [41]
          proof
            assume !i.
                       1 <= i /\ i <= dimindex (:N) /\ SUC n < i
                       ==> v$i = (@x. F) [42];
            assume !i.
                       1 <= i /\ i <= dimindex (:N) /\ i <= SUC n
                       ==> P i (v$i) [43];
            (!i.
                 1 <= i /\ i <= dimindex (:N)
                 ==> v$i = (if i = SUC n then v$SUC n else v$i)) /\
            P (SUC n) (v$SUC n) /\
            (!i. 1 <= i /\ i <= dimindex (:N) /\ i <= n ==> P i (v$i)) /\
            (!i.
                 1 <= i /\ i <= dimindex (:N) /\ n < i
                 ==> (if i = SUC n then @x. F else v$i) = (@x. F)) [44]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC
  [LE;
  ARITH_RULE (parse_term "1 <= SUC n");
  ARITH_RULE (parse_term "n < i /\\ ~(i = SUC n) ==> SUC n < i")]),3,10,12,43,42;
            v =
            (lambda i.
                 if i = SUC n
                 then v$SUC n
                 else ((lambda i. if i = SUC n then @x. F else v$i) :A^N)$
                      i) /\
            P (SUC n) (v$SUC n) /\
            (!i.
                 1 <= i /\ i <= dimindex (:N) /\ i <= n
                 ==> P i
                     (((lambda i. if i = SUC n then @x. F else v$i) :A^N)$
                      i)) /\
            (!i.
                 1 <= i /\ i <= dimindex (:N) /\ n < i
                 ==> ((lambda i. if i = SUC n then @x. F else v$i) :A^N)$
                     i =
                     (@x. F)) [45]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC
  [CART_EQ; LAMBDA_BETA; ARITH_RULE (parse_term "i <= n ==> ~(i = SUC n)")]),3,10,12,43,42,44;
            (?(p2 :A^N).
             v = (lambda i. if i = SUC n then v$SUC n else p2$i) /\
             P (SUC n) (v$SUC n) /\
             (!i.
                  1 <= i /\ i <= dimindex (:N) /\ i <= n ==> P i (p2$i)) /\
             (!i.
                  1 <= i /\ i <= dimindex (:N) /\ n < i
                  ==> p2$i = (@x. F))) [46]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term "(lambda i. if i = SUC n then @x. F else (v:A^N)$i):A^N")),3,10,12,43,42,45;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(v:A^N)$(SUC n)")),3,10,12,43,42,46;
          (!i.
               1 <= i /\ i <= dimindex (:N) /\ i <= SUC n ==> P i (v$i)) /\
          (!i.
               1 <= i /\ i <= dimindex (:N) /\ SUC n < i
               ==> v$i = (@x. F))
          ==> (?p1 (p2 :A^N).
                   v =
                   (lambda i. if i = SUC n then p1 else (p2 :A^N)$i) /\
                   P (SUC n) p1 /\
                   (!i.
                        1 <= i /\ i <= dimindex (:N) /\ i <= n
                        ==> P i ((p2 :A^N)$i)) /\
                   (!i.
                        1 <= i /\ i <= dimindex (:N) /\ n < i
                        ==> (p2 :A^N)$i = (@x. F))) [47]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),3,10,12,41;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),3,10,12,47;
        !x.
            x IN
            {(v' :A^N) | (!i.
                              1 <= i /\
                              i <= dimindex (:N) /\
                              i <= SUC n
                              ==> P i ((v' :A^N)$i)) /\
                         (!i.
                              1 <= i /\ i <= dimindex (:N) /\ SUC n < i
                              ==> (v' :A^N)$i = (@x. F))}
            ==> (?p1 p2.
                     x = (lambda i. if i = SUC n then p1 else p2$i) /\
                     p1 IN {x | P (SUC n) x} /\
                     p2 IN
                     {(v' :A^N) | (!i.
                                       1 <= i /\
                                       i <= dimindex (:N) /\
                                       i <= n
                                       ==> P i ((v' :A^N)$i)) /\
                                  (!i.
                                       1 <= i /\
                                       i <= dimindex (:N) /\
                                       n < i
                                       ==> (v' :A^N)$i = (@x. F))}) [48]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "v:A^N")),3,10,12,40;
        {(v' :A^N) | (!i.
                          1 <= i /\ i <= dimindex (:N) /\ i <= SUC n
                          ==> P i ((v' :A^N)$i)) /\
                     (!i.
                          1 <= i /\ i <= dimindex (:N) /\ SUC n < i
                          ==> (v' :A^N)$i = (@x. F))} SUBSET
        IMAGE (\(x,v). lambda i. if i = SUC n then x else v$i)
        {x,(v' :A^N) | x IN {x | P (SUC n) x} /\
                       (v' :A^N) IN
                       {(v' :A^N) | (!i.
                                         1 <= i /\
                                         i <= dimindex (:N) /\
                                         i <= n
                                         ==> P i ((v' :A^N)$i)) /\
                                    (!i.
                                         1 <= i /\
                                         i <= dimindex (:N) /\
                                         n < i
                                         ==> (v' :A^N)$i = (@x. F))}} [49]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_IMAGE; IN_ELIM_PAIR_THM; EXISTS_PAIR_THM]),3,10,12,48;
        IMAGE (\(x,v). lambda i. if i = SUC n then x else v$i)
        {x,(v' :A^N) | x IN {x | P (SUC n) x} /\
                       (v' :A^N) IN
                       {(v' :A^N) | (!i.
                                         1 <= i /\
                                         i <= dimindex (:N) /\
                                         i <= n
                                         ==> P i ((v' :A^N)$i)) /\
                                    (!i.
                                         1 <= i /\
                                         i <= dimindex (:N) /\
                                         n < i
                                         ==> (v' :A^N)$i = (@x. F))}} SUBSET
        {(v' :A^N) | (!i.
                          1 <= i /\ i <= dimindex (:N) /\ i <= SUC n
                          ==> P i ((v' :A^N)$i)) /\
                     (!i.
                          1 <= i /\ i <= dimindex (:N) /\ SUC n < i
                          ==> (v' :A^N)$i = (@x. F))} /\
        {(v' :A^N) | (!i.
                          1 <= i /\ i <= dimindex (:N) /\ i <= SUC n
                          ==> P i ((v' :A^N)$i)) /\
                     (!i.
                          1 <= i /\ i <= dimindex (:N) /\ SUC n < i
                          ==> (v' :A^N)$i = (@x. F))} SUBSET
        IMAGE (\(x,v). lambda i. if i = SUC n then x else v$i)
        {x,(v' :A^N) | x IN {x | P (SUC n) x} /\
                       (v' :A^N) IN
                       {(v' :A^N) | (!i.
                                         1 <= i /\
                                         i <= dimindex (:N) /\
                                         i <= n
                                         ==> P i ((v' :A^N)$i)) /\
                                    (!i.
                                         1 <= i /\
                                         i <= dimindex (:N) /\
                                         n < i
                                         ==> (v' :A^N)$i = (@x. F))}} [50]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),3,10,12,39,49;
        IMAGE (\(x,v). lambda i. if i = SUC n then x else v$i)
        {x,(v' :A^N) | x IN {x | P (SUC n) x} /\
                       (v' :A^N) IN
                       {(v' :A^N) | (!i.
                                         1 <= i /\
                                         i <= dimindex (:N) /\
                                         i <= n
                                         ==> P i ((v' :A^N)$i)) /\
                                    (!i.
                                         1 <= i /\
                                         i <= dimindex (:N) /\
                                         n < i
                                         ==> (v' :A^N)$i = (@x. F))}} =
        {(v' :A^N) | (!i.
                          1 <= i /\ i <= dimindex (:N) /\ i <= SUC n
                          ==> P i ((v' :A^N)$i)) /\
                     (!i.
                          1 <= i /\ i <= dimindex (:N) /\ SUC n < i
                          ==> (v' :A^N)$i = (@x. F))} [51]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM SUBSET_ANTISYM_EQ]),3,10,12,50;
        !a.
            P (SUC n) a
            ==> (!(v :A^N).
                 (!i.
                      (1 <= i /\ i <= dimindex (:N)) /\ i <= n
                      ==> P i (v$i)) /\
                 (!i.
                      (1 <= i /\ i <= dimindex (:N)) /\ n < i
                      ==> v$i = (@x. F))
                 ==> (!x'.
                          P (SUC n) x'
                          ==> (!(v' :A^N).
                               ((!i.
                                     (1 <= i /\ i <= dimindex (:N)) /\
                                     i <= n
                                     ==> P i (v'$i)) /\
                                (!i.
                                     (1 <= i /\ i <= dimindex (:N)) /\
                                     n < i
                                     ==> v'$i = (@x. F))) /\
                               (!i.
                                    1 <= i /\ i <= dimindex (:N)
                                    ==> (if i = SUC n then a else v$i) =
                                        (if i = SUC n then x' else v'$i))
                               ==> a = x' /\
                                   (!i.
                                        1 <= i /\ i <= dimindex (:N)
                                        ==> v$i = v'$i)))) [52]
        proof
          let a be A;
          P (SUC n) a
          ==> (!(v :A^N).
               (!i.
                    (1 <= i /\ i <= dimindex (:N)) /\ i <= n
                    ==> P i (v$i)) /\
               (!i.
                    (1 <= i /\ i <= dimindex (:N)) /\ n < i
                    ==> v$i = (@x. F))
               ==> (!x'.
                        P (SUC n) x'
                        ==> (!(v' :A^N).
                             ((!i.
                                   (1 <= i /\ i <= dimindex (:N)) /\
                                   i <= n
                                   ==> P i (v'$i)) /\
                              (!i.
                                   (1 <= i /\ i <= dimindex (:N)) /\
                                   n < i
                                   ==> v'$i = (@x. F))) /\
                             (!i.
                                  1 <= i /\ i <= dimindex (:N)
                                  ==> (if i = SUC n then a else v$i) =
                                      (if i = SUC n then x' else v'$i))
                             ==> a = x' /\
                                 (!i.
                                      1 <= i /\ i <= dimindex (:N)
                                      ==> v$i = v'$i)))) [53]
          proof
            assume P (SUC n) a [54];
            (!(v :A^N).
             (!i.
                  (1 <= i /\ i <= dimindex (:N)) /\ i <= n
                  ==> P i (v$i)) /\
             (!i.
                  (1 <= i /\ i <= dimindex (:N)) /\ n < i
                  ==> v$i = (@x. F))
             ==> (!x'.
                      P (SUC n) x'
                      ==> (!(v' :A^N).
                           ((!i.
                                 (1 <= i /\ i <= dimindex (:N)) /\
                                 i <= n
                                 ==> P i (v'$i)) /\
                            (!i.
                                 (1 <= i /\ i <= dimindex (:N)) /\
                                 n < i
                                 ==> v'$i = (@x. F))) /\
                           (!i.
                                1 <= i /\ i <= dimindex (:N)
                                ==> (if i = SUC n then a else v$i) =
                                    (if i = SUC n then x' else v'$i))
                           ==> a = x' /\
                               (!i.
                                    1 <= i /\ i <= dimindex (:N)
                                    ==> v$i = v'$i)))) [55]
            proof
              let v be A^N;
              (!i.
                   (1 <= i /\ i <= dimindex (:N)) /\ n < i
                   ==> v$i = (@x. F))
              ==> (!i.
                       (1 <= i /\ i <= dimindex (:N)) /\ i <= n
                       ==> P i (v$i))
              ==> (!x'.
                       P (SUC n) x'
                       ==> (!(v' :A^N).
                            ((!i.
                                  (1 <= i /\ i <= dimindex (:N)) /\
                                  i <= n
                                  ==> P i (v'$i)) /\
                             (!i.
                                  (1 <= i /\ i <= dimindex (:N)) /\
                                  n < i
                                  ==> v'$i = (@x. F))) /\
                            (!i.
                                 1 <= i /\ i <= dimindex (:N)
                                 ==> (if i = SUC n then a else v$i) =
                                     (if i = SUC n then x' else v'$i))
                            ==> a = x' /\
                                (!i.
                                     1 <= i /\ i <= dimindex (:N)
                                     ==> v$i = v'$i))) [56]
              proof
                assume !i.
                           (1 <= i /\ i <= dimindex (:N)) /\ n < i
                           ==> v$i = (@x. F) [57];
                assume !i.
                           (1 <= i /\ i <= dimindex (:N)) /\ i <= n
                           ==> P i (v$i) [58];
                !b.
                    P (SUC n) b
                    ==> (!(v' :A^N).
                         ((!i.
                               (1 <= i /\ i <= dimindex (:N)) /\ i <= n
                               ==> P i (v'$i)) /\
                          (!i.
                               (1 <= i /\ i <= dimindex (:N)) /\ n < i
                               ==> v'$i = (@x. F))) /\
                         (!i.
                              1 <= i /\ i <= dimindex (:N)
                              ==> (if i = SUC n then a else v$i) =
                                  (if i = SUC n then b else v'$i))
                         ==> a = b /\
                             (!i.
                                  1 <= i /\ i <= dimindex (:N)
                                  ==> v$i = v'$i)) [59]
                proof
                  let b be A;
                  P (SUC n) b
                  ==> (!(v' :A^N).
                       ((!i.
                             (1 <= i /\ i <= dimindex (:N)) /\ i <= n
                             ==> P i (v'$i)) /\
                        (!i.
                             (1 <= i /\ i <= dimindex (:N)) /\ n < i
                             ==> v'$i = (@x. F))) /\
                       (!i.
                            1 <= i /\ i <= dimindex (:N)
                            ==> (if i = SUC n then a else v$i) =
                                (if i = SUC n then b else v'$i))
                       ==> a = b /\
                           (!i.
                                1 <= i /\ i <= dimindex (:N)
                                ==> v$i = v'$i)) [60]
                  proof
                    assume P (SUC n) b [61];
                    (!(w :A^N).
                     ((!i.
                           (1 <= i /\ i <= dimindex (:N)) /\ i <= n
                           ==> P i (w$i)) /\
                      (!i.
                           (1 <= i /\ i <= dimindex (:N)) /\ n < i
                           ==> w$i = (@x. F))) /\
                     (!i.
                          1 <= i /\ i <= dimindex (:N)
                          ==> (if i = SUC n then a else v$i) =
                              (if i = SUC n then b else w$i))
                     ==> a = b /\
                         (!i.
                              1 <= i /\ i <= dimindex (:N)
                              ==> v$i = w$i)) [62]
                    proof
                      let w be A^N;
                      (!i.
                           1 <= i /\ i <= dimindex (:N)
                           ==> (if i = SUC n then a else v$i) =
                               (if i = SUC n then b else w$i))
                      ==> (!i.
                               (1 <= i /\ i <= dimindex (:N)) /\ n < i
                               ==> w$i = (@x. F))
                      ==> (!i.
                               (1 <= i /\ i <= dimindex (:N)) /\ i <= n
                               ==> P i (w$i))
                      ==> a = b /\
                          (!i.
                               1 <= i /\ i <= dimindex (:N)
                               ==> v$i = w$i) [63]
                      proof
                        assume !i.
                                   1 <= i /\ i <= dimindex (:N)
                                   ==> (if i = SUC n then a else v$i) =
                                       (if i = SUC n then b else w$i) [64];
                        assume !i.
                                   (1 <= i /\ i <= dimindex (:N)) /\
                                   n < i
                                   ==> w$i = (@x. F) [65];
                        assume !i.
                                   (1 <= i /\ i <= dimindex (:N)) /\
                                   i <= n
                                   ==> P i (w$i) [66];
                        (1 <= SUC n /\ SUC n <= dimindex (:N)
                         ==> {x | P (SUC n) x} HAS_SIZE m (SUC n))
                        ==> ((1 <= SUC n /\ SUC n <= dimindex (:N)) /\
                             SUC n <= n
                             ==> P (SUC n) (v$SUC n))
                        ==> ((1 <= SUC n /\ SUC n <= dimindex (:N)) /\
                             n < SUC n
                             ==> v$SUC n = (@x. F))
                        ==> ((1 <= SUC n /\ SUC n <= dimindex (:N)) /\
                             SUC n <= n
                             ==> P (SUC n) (w$SUC n))
                        ==> ((1 <= SUC n /\ SUC n <= dimindex (:N)) /\
                             n < SUC n
                             ==> w$SUC n = (@x. F))
                        ==> (1 <= SUC n /\ SUC n <= dimindex (:N)
                             ==> (if SUC n = SUC n then a else v$SUC n) =
                                 (if SUC n = SUC n then b else w$SUC n))
                        ==> a = b [67]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [ARITH_RULE (parse_term "1 <= SUC n")]),10,12,54,61;
                        a = b [68]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "SUC n"))))),3,10,12,54,58,57,61,66,65,64,67;
                        !i. 1 <= i /\ i <= dimindex (:N) ==> v$i = w$i [69]
                        proof
                          let i be num;
                          i <= dimindex (:N) ==> 1 <= i ==> v$i = w$i [70]
                          proof
                            assume i <= dimindex (:N) [71];
                            assume 1 <= i [72];
                            n < i
                            ==> {x | P i x} HAS_SIZE m i
                            ==> (i <= n ==> P i (v$i))
                            ==> (n < i ==> v$i = (@x. F))
                            ==> (i <= n ==> P i (w$i))
                            ==> (n < i ==> w$i = (@x. F))
                            ==> (if i = SUC n then a else v$i) =
                                (if i = SUC n then b else w$i)
                            ==> v$i = w$i [73]
                            proof
                              assume n < i [74];
                              {x | P i x} HAS_SIZE m i
                              ==> v$i = (@x. F)
                              ==> w$i = (@x. F)
                              ==> (if i = SUC n then a else v$i) =
                                  (if i = SUC n then b else w$i)
                              ==> v$i = w$i [75]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),10,12,54,61,72,71,74;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM NOT_LT]),10,12,54,61,72,71,74,75;
                            ~(n < i)
                            ==> {x | P i x} HAS_SIZE m i
                            ==> (i <= n ==> P i (v$i))
                            ==> (n < i ==> v$i = (@x. F))
                            ==> (i <= n ==> P i (w$i))
                            ==> (n < i ==> w$i = (@x. F))
                            ==> (if i = SUC n then a else v$i) =
                                (if i = SUC n then b else w$i)
                            ==> v$i = w$i [76]
                            proof
                              assume ~(n < i) [77];
                              {x | P i x} HAS_SIZE m i
                              ==> P i (v$i)
                              ==> P i (w$i)
                              ==> (if i = SUC n then a else v$i) =
                                  (if i = SUC n then b else w$i)
                              ==> v$i = w$i [78]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (TRY ASM_ARITH_TAC),10,12,54,61,72,71,77;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM NOT_LT]),10,12,54,61,72,71,77,78;
                            {x | P i x} HAS_SIZE m i
                            ==> (i <= n ==> P i (v$i))
                            ==> (n < i ==> v$i = (@x. F))
                            ==> (i <= n ==> P i (w$i))
                            ==> (n < i ==> w$i = (@x. F))
                            ==> (if i = SUC n then a else v$i) =
                                (if i = SUC n then b else w$i)
                            ==> v$i = w$i [79]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(n:num) < i")),10,12,54,61,72,71,73,76;
                            (1 <= i /\ i <= dimindex (:N)
                             ==> {x | P i x} HAS_SIZE m i)
                            ==> ((1 <= i /\ i <= dimindex (:N)) /\
                                 i <= n
                                 ==> P i (v$i))
                            ==> ((1 <= i /\ i <= dimindex (:N)) /\
                                 n < i
                                 ==> v$i = (@x. F))
                            ==> ((1 <= i /\ i <= dimindex (:N)) /\
                                 i <= n
                                 ==> P i (w$i))
                            ==> ((1 <= i /\ i <= dimindex (:N)) /\
                                 n < i
                                 ==> w$i = (@x. F))
                            ==> (1 <= i /\ i <= dimindex (:N)
                                 ==> (if i = SUC n then a else v$i) =
                                     (if i = SUC n then b else w$i))
                            ==> v$i = w$i [80]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),10,12,54,61,72,71,79;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "i:num"))))),3,10,12,54,58,57,61,66,65,64,72,71,80;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),3,10,12,54,58,57,61,66,65,64,70;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,10,12,54,58,57,61,66,65,64,68,69;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),3,10,12,54,58,57,61,63;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "w:A^N")),3,10,12,54,58,57,61,62;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),3,10,12,54,58,57,60;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "b:A")),3,10,12,54,58,57,59;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),3,10,12,54,56;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "v:A^N")),3,10,12,54,55;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),3,10,12,53;
        !x.
            P (SUC n) x
            ==> (!(v :A^N).
                 (!i.
                      (1 <= i /\ i <= dimindex (:N)) /\ i <= n
                      ==> P i (v$i)) /\
                 (!i.
                      (1 <= i /\ i <= dimindex (:N)) /\ n < i
                      ==> v$i = (@x. F))
                 ==> (!x'.
                          P (SUC n) x'
                          ==> (!(v' :A^N).
                               ((!i.
                                     (1 <= i /\ i <= dimindex (:N)) /\
                                     i <= n
                                     ==> P i (v'$i)) /\
                                (!i.
                                     (1 <= i /\ i <= dimindex (:N)) /\
                                     n < i
                                     ==> v'$i = (@x. F))) /\
                               (!i.
                                    1 <= i /\ i <= dimindex (:N)
                                    ==> (if i = SUC n then x else v$i) =
                                        (if i = SUC n then x' else v'$i))
                               ==> x = x' /\
                                   (!i.
                                        1 <= i /\ i <= dimindex (:N)
                                        ==> v$i = v'$i)))) [81]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "a:A")),3,10,12,52;
        !x.
            P (SUC n) x
            ==> (!(v :A^N).
                 (!i.
                      (1 <= i /\ i <= dimindex (:N)) /\ i <= n
                      ==> P i (v$i)) /\
                 (!i.
                      (1 <= i /\ i <= dimindex (:N)) /\ n < i
                      ==> v$i = (@x. F))
                 ==> (!x'.
                          P (SUC n) x'
                          ==> (!(v' :A^N).
                               ((!i.
                                     (1 <= i /\ i <= dimindex (:N)) /\
                                     i <= n
                                     ==> P i (v'$i)) /\
                                (!i.
                                     (1 <= i /\ i <= dimindex (:N)) /\
                                     n < i
                                     ==> v'$i = (@x. F))) /\
                               (!i.
                                    1 <= i /\ i <= dimindex (:N)
                                    ==> ((lambda i.
                                              if i = SUC n
                                              then x
                                              else v$i) :A^N)$
                                        i =
                                        ((lambda i.
                                              if i = SUC n
                                              then x'
                                              else v'$i) :A^N)$
                                        i)
                               ==> x = x' /\
                                   (!i.
                                        1 <= i /\ i <= dimindex (:N)
                                        ==> v$i = v'$i)))) [82]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [LAMBDA_BETA]),3,10,12,81;
        !x.
            P (SUC n) x
            ==> (!(v :A^N).
                 (!i.
                      1 <= i
                      ==> i <= dimindex (:N)
                      ==> i <= n
                      ==> P i (v$i))
                 ==> (!i.
                          1 <= i
                          ==> i <= dimindex (:N)
                          ==> n < i
                          ==> v$i = (@x. F))
                 ==> (!x'.
                          P (SUC n) x'
                          ==> (!v'.
                                   (!i.
                                        1 <= i
                                        ==> i <= dimindex (:N)
                                        ==> i <= n
                                        ==> P i (v'$i))
                                   ==> (!i.
                                            1 <= i
                                            ==> i <= dimindex (:N)
                                            ==> n < i
                                            ==> v'$i = (@x. F))
                                   ==> ((lambda i.
                                             if i = SUC n
                                             then x
                                             else v$i) :A^N) =
                                       (lambda i.
                                            if i = SUC n
                                            then x'
                                            else v'$i)
                                   ==> x,v = x',v'))) [83]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IMP_IMP; PAIR_EQ; CART_EQ]),3,10,12,82;
        !x y.
            x IN
            {x,v' | x IN {x | P (SUC n) x} /\
                    v' IN
                    {v' | (!i.
                               1 <= i /\ i <= dimindex (:N) /\ i <= n
                               ==> P i (v'$i)) /\
                          (!i.
                               1 <= i /\ i <= dimindex (:N) /\ n < i
                               ==> v'$i = (@x. F))}} /\
            y IN
            {x,v' | x IN {x | P (SUC n) x} /\
                    v' IN
                    {v' | (!i.
                               1 <= i /\ i <= dimindex (:N) /\ i <= n
                               ==> P i (v'$i)) /\
                          (!i.
                               1 <= i /\ i <= dimindex (:N) /\ n < i
                               ==> v'$i = (@x. F))}} /\
            (\(x,(v :A^N)).
                 ((lambda i. if i = SUC n then x else (v :A^N)$i) :A^N))
            x =
            (\(x,(v :A^N)).
                 ((lambda i. if i = SUC n then x else (v :A^N)$i) :A^N))
            y
            ==> x = y [84]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC]),3,10,12,83;
        1 <= SUC n /\ SUC n <= dimindex (:N) [85]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_ARITH_TAC),10,12;
        {x | P (SUC n) x} HAS_SIZE m (SUC n) [86]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),3,10,12,85;
        n <= dimindex (:N) [87]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_ARITH_TAC),3,12;
        {(v' :A^N) | (!i.
                          1 <= i /\ i <= dimindex (:N) /\ i <= n
                          ==> P i ((v' :A^N)$i)) /\
                     (!i.
                          1 <= i /\ i <= dimindex (:N) /\ n < i
                          ==> (v' :A^N)$i = (@x. F))} HAS_SIZE
        nproduct (1..n) m [88]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),3,10,12,87;
        {x | P (SUC n) x} HAS_SIZE m (SUC n) /\
        {(v' :A^N) | (!i.
                          1 <= i /\ i <= dimindex (:N) /\ i <= n
                          ==> P i ((v' :A^N)$i)) /\
                     (!i.
                          1 <= i /\ i <= dimindex (:N) /\ n < i
                          ==> (v' :A^N)$i = (@x. F))} HAS_SIZE
        nproduct (1..n) m [89]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),3,10,12,86,88;
        {x,(v' :A^N) | x IN {x | P (SUC n) x} /\
                       (v' :A^N) IN
                       {(v' :A^N) | (!i.
                                         1 <= i /\
                                         i <= dimindex (:N) /\
                                         i <= n
                                         ==> P i ((v' :A^N)$i)) /\
                                    (!i.
                                         1 <= i /\
                                         i <= dimindex (:N) /\
                                         n < i
                                         ==> (v' :A^N)$i = (@x. F))}} HAS_SIZE
        m (SUC n) * nproduct (1..n) m [90]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC HAS_SIZE_PRODUCT),3,10,12,89;
        {x,(v' :A^N) | x IN {x | P (SUC n) x} /\
                       (v' :A^N) IN
                       {(v' :A^N) | (!i.
                                         1 <= i /\
                                         i <= dimindex (:N) /\
                                         i <= n
                                         ==> P i ((v' :A^N)$i)) /\
                                    (!i.
                                         1 <= i /\
                                         i <= dimindex (:N) /\
                                         n < i
                                         ==> (v' :A^N)$i = (@x. F))}} HAS_SIZE
        nproduct (1..n) m * m (SUC n) [91]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [MULT_SYM]),3,10,12,90;
        {x,(v' :A^N) | x IN {x | P (SUC n) x} /\
                       (v' :A^N) IN
                       {(v' :A^N) | (!i.
                                         1 <= i /\
                                         i <= dimindex (:N) /\
                                         i <= n
                                         ==> P i ((v' :A^N)$i)) /\
                                    (!i.
                                         1 <= i /\
                                         i <= dimindex (:N) /\
                                         n < i
                                         ==> (v' :A^N)$i = (@x. F))}} HAS_SIZE
        (if 1 <= SUC n
         then nproduct (1..n) m * m (SUC n)
         else nproduct (1..n) m) [92]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "1 <= SUC n")]),3,10,12,91;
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
              (n :num))) (m :num->num))))) [93]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),3,10,12,84,92;
        IMAGE
        (\(x,(v :A^N)).
             ((lambda i. if i = SUC n then x else (v :A^N)$i) :A^N))
        {x,v' | x IN {x | P (SUC n) x} /\
                v' IN
                {v' | (!i.
                           1 <= i /\ i <= dimindex (:N) /\ i <= n
                           ==> P i (v'$i)) /\
                      (!i.
                           1 <= i /\ i <= dimindex (:N) /\ n < i
                           ==> v'$i = (@x. F))}} HAS_SIZE
        (if 1 <= SUC n
         then nproduct (1..n) m * m (SUC n)
         else nproduct (1..n) m) [94]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC HAS_SIZE_IMAGE_INJ),3,10,12,93;
        IMAGE
        (\(x,(v :A^N)).
             ((lambda i. if i = SUC n then x else (v :A^N)$i) :A^N))
        {x,v' | x IN {x | P (SUC n) x} /\
                v' IN
                {v' | (!i.
                           1 <= i /\ i <= dimindex (:N) /\ i <= n
                           ==> P i (v'$i)) /\
                      (!i.
                           1 <= i /\ i <= dimindex (:N) /\ n < i
                           ==> v'$i = (@x. F))}} =
        {v' | (!i.
                   1 <= i /\ i <= dimindex (:N) /\ i <= SUC n
                   ==> P i (v'$i)) /\
              (!i.
                   1 <= i /\ i <= dimindex (:N) /\ SUC n < i
                   ==> v'$i = (@x. F))} /\
        IMAGE
        (\(x,(v :A^N)).
             ((lambda i. if i = SUC n then x else (v :A^N)$i) :A^N))
        {x,v' | x IN {x | P (SUC n) x} /\
                v' IN
                {v' | (!i.
                           1 <= i /\ i <= dimindex (:N) /\ i <= n
                           ==> P i (v'$i)) /\
                      (!i.
                           1 <= i /\ i <= dimindex (:N) /\ n < i
                           ==> v'$i = (@x. F))}} HAS_SIZE
        (if 1 <= SUC n
         then nproduct (1..n) m * m (SUC n)
         else nproduct (1..n) m) [95]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),3,10,12,51,94;
        (?(t :A^N->bool).
         t =
         {v' | (!i.
                    1 <= i /\ i <= dimindex (:N) /\ i <= SUC n
                    ==> P i (v'$i)) /\
               (!i.
                    1 <= i /\ i <= dimindex (:N) /\ SUC n < i
                    ==> v'$i = (@x. F))} /\
         t HAS_SIZE
         (if 1 <= SUC n
          then nproduct (1..n) m * m (SUC n)
          else nproduct (1..n) m)) [96]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "IMAGE (\\(x:A,v:A^N). (lambda i. if i = SUC n then x else v$i):A^N)\n          {x,v | x IN {x:A | P (SUC n) x} /\\\n                 v IN {v:A^N | (!i. 1 <= i /\\ i <= dimindex(:N) /\\ i <= n\n                                ==> P i (v$i)) /\\\n                           (!i. 1 <= i /\\ i <= dimindex (:N) /\\ n < i\n                                ==> v$i = (@x. F))}}")),3,10,12,95;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (MESON [] (parse_term "!t. t = s /\\ t HAS_SIZE n ==> s HAS_SIZE n"))),3,10,12,96;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NPRODUCT_CLAUSES_NUMSEG; ARITH_EQ]),3,10,11;
    !n.
    n <= dimindex (:N)
    ==> {(v' :A^N) | (!i.
                    1 <= i /\ i <= dimindex (:N) /\ i <= n
                    ==> P i ((v' :A^N)$i)) /\
               (!i.
                    1 <= i /\ i <= dimindex (:N) /\ n < i
                    ==> (v' :A^N)$i = (@x. F))} HAS_SIZE
    nproduct (1..n) m [97]
      by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),3,8,9;
    (dimindex (:N) <= dimindex (:N)
    ==> {(v' :A^N) | (!i.
                 1 <= i /\ i <= dimindex (:N) /\ i <= dimindex (:N)
                 ==> P i ((v' :A^N)$i)) /\
            (!i.
                 1 <= i /\ i <= dimindex (:N) /\ dimindex (:N) < i
                 ==> (v' :A^N)$i = (@x. F))} HAS_SIZE
    nproduct (1..dimindex (:N)) m)
    ==> {(v' :A^N) | !i. 1 <= i /\ i <= dimindex (:N) ==> P i ((v' :A^N)$i)} HAS_SIZE
    nproduct (1..dimindex (:N)) m [98]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LE_REFL; LET_ANTISYM]),3;
  qed by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term
     "!n. n <= dimindex(:N)\n        ==> {v:A^N | (!i. 1 <= i /\\ i <= dimindex(:N) /\\ i <= n\n                          ==> P i (v$i)) /\\\n                     (!i. 1 <= i /\\ i <= dimindex(:N) /\\ n < i\n                          ==> v$i = @x. F)}\n            HAS_SIZE nproduct(1..n) m")
  ((o) MP_TAC (SPEC (parse_term "dimindex(:N)")))),3,97,98;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz}));;

let CARD_CART = Miz3_inline.prove
 (`!P. (!i. 1 <= i /\ i <= dimindex(:N) ==> FINITE {x | P i x})
       ==> CARD {v:A^N | !i. 1 <= i /\ i <= dimindex(:N) ==> P i (v$i)} =
           nproduct (1..dimindex(:N)) (\i. CARD {x | P i x})`,
  ("@binding:Library/products.ml:333:4:CARD_CART:0", {miz|!P. ((forall i. 1 <= i /\ i <= dimindex (:N) ==> FINITE {x | P i x})
==> CARD
    {(v' :A^N) | forall i.
                     1 <= i /\ i <= dimindex (:N) ==> P i ((v' :A^N)$i)} =
    nproduct (1..dimindex (:N)) (\i. CARD {x | P i x}))
proof
  let P be num->A->bool;
  assume forall i. 1 <= i /\ i <= dimindex (:N) ==> FINITE {x | P i x} [hyp];
  forall i.
      1 <= i /\ i <= dimindex (:N)
      ==> {x | P i x} HAS_SIZE (\i. CARD {x | P i x}) i [sufficient2] by ASM_REWRITE_TAC [GSYM FINITE_HAS_SIZE], hyp;
  {(v' :A^N) | forall i.
                   1 <= i /\ i <= dimindex (:N) ==> P i ((v' :A^N)$i)} HAS_SIZE
  nproduct (1..dimindex (:N)) (\i. CARD {x | P i x}) [sufficient] by MATCH_MP_TAC HAS_SIZE_CART, sufficient2;
qed by MATCH_MP_TAC (MESON [HAS_SIZE] `s HAS_SIZE n ==> CARD s = n`), sufficient;
|miz}));;

let th = Miz3_inline.prove
   (`(!f g s.   (!x. x IN s ==> f(x) = g(x))
                ==> nproduct s (\i. f(i)) = nproduct s g) /\
     (!f g a b. (!i. a <= i /\ i <= b ==> f(i) = g(i))
                ==> nproduct(a..b) (\i. f(i)) = nproduct(a..b) g) /\
     (!f g p.   (!x. p x ==> f x = g x)
                ==> nproduct {y | p y} (\i. f(i)) = nproduct {y | p y} g)`,
    ("@binding:Library/products.ml:342:9:__miz3_local_14312:0", {miz|(forall f g s.
     (forall (x :?176981).
          (x :?176981) IN s ==> f (x :?176981) = g (x :?176981))
     ==> nproduct s (\i. f i) = nproduct s g) /\
(forall f g a b.
     (forall i. a <= i /\ i <= b ==> f i = g i)
     ==> nproduct (a..b) (\i. f i) = nproduct (a..b) g) /\
(forall f g (p :?177099->bool).
     (forall x. (p :?177099->bool) x ==> f x = g x)
     ==> nproduct {y | (p :?177099->bool) y} (\i. f i) =
         nproduct {y | (p :?177099->bool) y} g)
proof
  now [branch]
    let f g be ?176981->num;
    let s be ?176981->bool;
    assume forall x. x IN s ==> f x = g x [hyp];
    thus nproduct s (\i. f i) = nproduct s g
    proof
      forall x. x IN s ==> (\i. f i) x = g x [sufficient] by ASM_SIMP_TAC [IN_ELIM_THM; IN_NUMSEG], hyp;
    qed by MATCH_MP_TAC NPRODUCT_EQ, sufficient;
  end;
  now [branch2]
    let f g be num->num;
    let a b be num;
    assume forall i. a <= i /\ i <= b ==> f i = g i [hyp2];
    thus nproduct (a..b) (\i. f i) = nproduct (a..b) g
    proof
      forall x. x IN a..b ==> (\i. f i) x = g x [sufficient2] by ASM_SIMP_TAC [IN_ELIM_THM; IN_NUMSEG], hyp2;
    qed by MATCH_MP_TAC NPRODUCT_EQ, sufficient2;
  end;
  now [branch3]
    let f g be ?177099->num;
    let p be ?177099->bool;
    assume forall x. p x ==> f x = g x [hyp3];
    thus nproduct {y | p y} (\i. f i) = nproduct {y | p y} g
    proof
      forall x. x IN {y | p y} ==> (\i. f i) x = g x [sufficient3] by ASM_SIMP_TAC [IN_ELIM_THM; IN_NUMSEG], hyp3;
    qed by MATCH_MP_TAC NPRODUCT_EQ, sufficient3;
  end;
qed by REPEAT STRIP_TAC, branch, branch2, branch3;
|miz})) in
    extend_basic_congs (map SPEC_ALL (CONJUNCTS th));;

(* ------------------------------------------------------------------------- *)
(* Now products over integers.                                               *)
(* ------------------------------------------------------------------------- *)

let IPRODUCT_SUPPORT = Miz3_inline.prove
 (`!f s. iproduct (support ( * ) f s) f = iproduct s f`,
  ("@binding:Library/products.ml:357:4:IPRODUCT_SUPPORT:0", {miz|!(f:?177123->int) s. (iproduct (support (*) f s) f = iproduct s f) by REWRITE_TAC [iproduct; ITERATE_SUPPORT];
|miz}));;

let IPRODUCT_UNION = Miz3_inline.prove
 (`!f s t. FINITE s /\ FINITE t /\ DISJOINT s t
           ==> (iproduct (s UNION t) f = iproduct s f * iproduct t f)`,
  ("@binding:Library/products.ml:361:4:IPRODUCT_UNION:0", {miz|!(f:?177150->int) s t. (FINITE s /\ FINITE t /\ DISJOINT s t
==> iproduct (s UNION t) f = iproduct s f * iproduct t f) by SIMP_TAC [iproduct; ITERATE_UNION; MONOIDAL_INT_MUL];
|miz}));;

let IPRODUCT_IMAGE = Miz3_inline.prove
 (`!f g s. (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
           ==> (iproduct (IMAGE f s) g = iproduct s (g o f))`,
  ("@binding:Library/products.ml:366:4:IPRODUCT_IMAGE:0", {miz|!(f:?177231->?177207) g s. ((forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
==> iproduct (IMAGE f s) g = iproduct s (g o f))
proof
  (monoidal :(int->int->int)->bool) (*) [sufficient2] by REWRITE_TAC [MONOIDAL_INT_MUL];
  forall f (g :?177207->int) s.
      (forall (x :?177231) y.
           (x :?177231) IN s /\ y IN s /\ f (x :?177231) = f y
           ==> (x :?177231) = y)
      ==> iterate (*) (IMAGE f s) (g :?177207->int) =
          iterate (*) s ((g :?177207->int) o f) [sufficient] by MATCH_MP_TAC ITERATE_IMAGE, sufficient2;
qed by REWRITE_TAC [iproduct; GSYM NEUTRAL_INT_MUL], sufficient;
|miz}));;

let IPRODUCT_INJECTION = Miz3_inline.prove
 (`!f p s. FINITE s /\
           (!x. x IN s ==> p x IN s) /\
           (!x y. x IN s /\ y IN s /\ p x = p y ==> x = y)
           ==> iproduct s (f o p) = iproduct s f`,
  ("@binding:Library/products.ml:372:4:IPRODUCT_INJECTION:0", {miz|!(f:?177304->int) p s. (FINITE s /\
(forall x. x IN s ==> p x IN s) /\
(forall x y. x IN s /\ y IN s /\ p x = p y ==> x = y)
==> iproduct s (f o p) = iproduct s f)
proof
  (monoidal :(int->int->int)->bool) (*) [sufficient2] by REWRITE_TAC [MONOIDAL_INT_MUL];
  forall (f :?177304->int) p s.
      FINITE s /\
      (forall x. x IN s ==> p x IN s) /\
      (forall x y. x IN s /\ y IN s /\ p x = p y ==> x = y)
      ==> iterate (*) s ((f :?177304->int) o p) =
          iterate (*) s (f :?177304->int) [sufficient] by MATCH_MP_TAC ITERATE_INJECTION, sufficient2;
qed by REWRITE_TAC [iproduct], sufficient;
|miz}));;

let IPRODUCT_ADD_SPLIT = Miz3_inline.prove
 (`!f m n p.
        m <= n + 1
        ==> (iproduct (m..(n+p)) f = iproduct(m..n) f * iproduct(n+1..n+p) f)`,
  ("@binding:Library/products.ml:380:4:IPRODUCT_ADD_SPLIT:0", {miz|forall f m n p.
    m <= n + 1
    ==> iproduct (m..n + p) f =
        iproduct (m..n) f * iproduct (n + 1..n + p) f by SIMP_TAC
  [NUMSEG_ADD_SPLIT;
  IPRODUCT_UNION;
  DISJOINT_NUMSEG;
  FINITE_NUMSEG;
  ARITH_RULE `x < x + 1`];
|miz}));;

let IPRODUCT_POS_LE = Miz3_inline.prove
 (`!f s. FINITE s /\ (!x. x IN s ==> &0 <= f x) ==> &0 <= iproduct s f`,
  ("@binding:Library/products.ml:387:4:IPRODUCT_POS_LE:0", {miz|!(f:?177400->int) s. (FINITE s /\ (forall x. x IN s ==> &0 <= f x) ==> &0 <= iproduct s f)
proof
  let f be ?177400->int;
  ((forall x. x IN {} ==> &0 <= f x) ==> &0 <= iproduct {} f) /\
  (forall x s.
       ((forall x. x IN s ==> &0 <= f x) ==> &0 <= iproduct s f) /\
       ~(x IN s) /\
       FINITE s
       ==> (forall x'. x' IN x INSERT s ==> &0 <= f x')
       ==> &0 <= iproduct (x INSERT s) f) [sufficient2] by SIMP_TAC [IPRODUCT_CLAUSES; INT_POS; IN_INSERT; INT_LE_MUL];
  forall s.
      FINITE s
      ==> (forall x. x IN s ==> &0 <= f x)
      ==> &0 <= iproduct s f [sufficient] by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let IPRODUCT_POS_LE_NUMSEG = Miz3_inline.prove
 (`!f m n. (!x. m <= x /\ x <= n ==> &0 <= f x) ==> &0 <= iproduct(m..n) f`,
  ("@binding:Library/products.ml:393:4:IPRODUCT_POS_LE_NUMSEG:0", {miz|forall f m n.
    (forall x. m <= x /\ x <= n ==> &0 <= f x)
    ==> &0 <= iproduct (m..n) f by SIMP_TAC [IPRODUCT_POS_LE; FINITE_NUMSEG; IN_NUMSEG];
|miz}));;

let IPRODUCT_POS_LT = Miz3_inline.prove
 (`!f s. FINITE s /\ (!x. x IN s ==> &0 < f x) ==> &0 < iproduct s f`,
  ("@binding:Library/products.ml:397:4:IPRODUCT_POS_LT:0", {miz|!(f:?177483->int) s. (FINITE s /\ (forall x. x IN s ==> &0 < f x) ==> &0 < iproduct s f)
proof
  let f be ?177483->int;
  ((forall x. x IN {} ==> &0 < f x) ==> &0 < iproduct {} f) /\
  (forall x s.
       ((forall x. x IN s ==> &0 < f x) ==> &0 < iproduct s f) /\
       ~(x IN s) /\
       FINITE s
       ==> (forall x'. x' IN x INSERT s ==> &0 < f x')
       ==> &0 < iproduct (x INSERT s) f) [sufficient2] by SIMP_TAC [IPRODUCT_CLAUSES; INT_LT_01; IN_INSERT; INT_LT_MUL];
  forall s.
      FINITE s ==> (forall x. x IN s ==> &0 < f x) ==> &0 < iproduct s f [sufficient] by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let IPRODUCT_POS_LT_NUMSEG = Miz3_inline.prove
 (`!f m n. (!x. m <= x /\ x <= n ==> &0 < f x) ==> &0 < iproduct(m..n) f`,
  ("@binding:Library/products.ml:403:4:IPRODUCT_POS_LT_NUMSEG:0", {miz|forall f m n.
    (forall x. m <= x /\ x <= n ==> &0 < f x)
    ==> &0 < iproduct (m..n) f by SIMP_TAC [IPRODUCT_POS_LT; FINITE_NUMSEG; IN_NUMSEG];
|miz}));;

let IPRODUCT_OFFSET = Miz3_inline.prove
 (`!f m p. iproduct(m+p..n+p) f = iproduct(m..n) (\i. f(i + p))`,
  ("@binding:Library/products.ml:407:4:IPRODUCT_OFFSET:0", {miz|parameter n be num;
forall f m p.
    iproduct (m + p..n + p) f = iproduct (m..n) (\i. f (i + p)) by (SIMP_TAC [NUMSEG_OFFSET_IMAGE; IPRODUCT_IMAGE; EQ_ADD_RCANCEL; FINITE_NUMSEG] THEN REWRITE_TAC [o_DEF]);
|miz}));;

let IPRODUCT_SING = Miz3_inline.prove
 (`!f x. iproduct {x} f = f(x)`,
  ("@binding:Library/products.ml:413:4:IPRODUCT_SING:0", {miz|!(f:?177594->int) x. (iproduct {x} f = f x) by SIMP_TAC [IPRODUCT_CLAUSES; FINITE_RULES; NOT_IN_EMPTY; INT_MUL_RID];
|miz}));;

let IPRODUCT_SING_NUMSEG = Miz3_inline.prove
 (`!f n. iproduct(n..n) f = f(n)`,
  ("@binding:Library/products.ml:417:4:IPRODUCT_SING_NUMSEG:0", {miz|forall f n. iproduct (n..n) f = f n by REWRITE_TAC [NUMSEG_SING; IPRODUCT_SING];
|miz}));;

let IPRODUCT_CLAUSES_NUMSEG = Miz3_inline.prove
 (`(!m. iproduct(m..0) f = if m = 0 then f(0) else &1) /\
   (!m n. iproduct(m..SUC n) f = if m <= SUC n then iproduct(m..n) f * f(SUC n)
                                else iproduct(m..n) f)`,
  ("@binding:Library/products.ml:421:4:IPRODUCT_CLAUSES_NUMSEG:0", {miz|parameter f be num->int;
(!m. iproduct (m..0) f = (if m = 0 then f 0 else (int_of_num 1))) /\
(!m n.
     iproduct (m..SUC n) f =
     (if m <= SUC n
      then int_mul (iproduct (m..n) f) (f (SUC n))
      else iproduct (m..n) f)) [1]
proof
  !m.
      iproduct (if m = 0 then {0} else {}) f =
      (if m = 0 then f 0 else (int_of_num 1)) [2]
  proof
    let m be num;
    m = 0 ==> iproduct {0} f = (if T then f 0 else (int_of_num 1)) [3]
    proof
      assume m = 0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [IPRODUCT_SING; IPRODUCT_CLAUSES; FINITE_NUMSEG; IN_NUMSEG]),4;
    ~(m = 0) ==> iproduct {} f = (if F then f 0 else (int_of_num 1)) [5]
    proof
      assume ~(m = 0) [6];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [IPRODUCT_SING; IPRODUCT_CLAUSES; FINITE_NUMSEG; IN_NUMSEG]),6;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,5;
  !m n.
      iproduct (if m <= SUC n then SUC n INSERT (m..n) else m..n) f =
      (if m <= SUC n
       then int_mul (iproduct (m..n) f) (f (SUC n))
       else iproduct (m..n) f) [7]
  proof
    let m n be num;
    m <= SUC n
    ==> iproduct (SUC n INSERT (m..n)) f =
    (if T then int_mul (iproduct (m..n) f) (f (SUC n)) else iproduct (m..n) f) [8]
    proof
      assume m <= SUC n [9];
      (if SUC n <= n
       then iproduct (m..n) f
       else int_mul (f (SUC n)) (iproduct (m..n) f)) =
      int_mul (iproduct (m..n) f) (f (SUC n)) [10]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [ARITH_RULE (parse_term "~(SUC n <= n)"); INT_MUL_AC]),9;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [IPRODUCT_SING; IPRODUCT_CLAUSES; FINITE_NUMSEG; IN_NUMSEG]),9,10;
    ~(m <= SUC n)
    ==> iproduct (m..n) f =
    (if F then int_mul (iproduct (m..n) f) (f (SUC n)) else iproduct (m..n) f) [11]
    proof
      assume ~(m <= SUC n) [12];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [IPRODUCT_SING; IPRODUCT_CLAUSES; FINITE_NUMSEG; IN_NUMSEG]),12;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),8,11;
  (!m.
       iproduct (if m = 0 then {0} else {}) f =
       (if m = 0 then f 0 else (int_of_num 1))) /\
  (!m n.
       iproduct (if m <= SUC n then SUC n INSERT (m..n) else m..n) f =
       (if m <= SUC n
        then int_mul (iproduct (m..n) f) (f (SUC n))
        else iproduct (m..n) f)) [13]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NUMSEG_CLAUSES]),13;
|miz}));;

let IPRODUCT_EQ = Miz3_inline.prove
 (`!f g s. (!x. x IN s ==> (f x = g x)) ==> iproduct s f = iproduct s g`,
  ("@binding:Library/products.ml:430:4:IPRODUCT_EQ:0", {miz|!(f:?177712->int) g s. ((forall x. x IN s ==> f x = g x) ==> iproduct s f = iproduct s g)
proof
  (monoidal :(int->int->int)->bool) (*) [sufficient2] by REWRITE_TAC [MONOIDAL_INT_MUL];
  forall (f :?177712->int) g s.
      (forall x. x IN s ==> (f :?177712->int) x = g x)
      ==> iterate (*) s (f :?177712->int) = iterate (*) s g [sufficient] by MATCH_MP_TAC ITERATE_EQ, sufficient2;
qed by REWRITE_TAC [iproduct], sufficient;
|miz}));;

let IPRODUCT_EQ_NUMSEG = Miz3_inline.prove
 (`!f g m n. (!i. m <= i /\ i <= n ==> (f(i) = g(i)))
             ==> (iproduct(m..n) f = iproduct(m..n) g)`,
  ("@binding:Library/products.ml:435:4:IPRODUCT_EQ_NUMSEG:0", {miz|forall f g m n.
    (forall i. m <= i /\ i <= n ==> f i = g i)
    ==> iproduct (m..n) f = iproduct (m..n) g by MESON_TAC [IPRODUCT_EQ; FINITE_NUMSEG; IN_NUMSEG];
|miz}));;

let IPRODUCT_EQ_0 = Miz3_inline.prove
 (`!f s. FINITE s ==> (iproduct s f = &0 <=> ?x. x IN s /\ f(x) = &0)`,
  ("@binding:Library/products.ml:440:4:IPRODUCT_EQ_0:0", {miz|!(f:?177808->int) s. (FINITE s ==> (iproduct s f = &0 <=> (exists x. x IN s /\ f x = &0)))
proof
  let f be ?177808->int;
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
  ("@binding:Library/products.ml:447:4:IPRODUCT_EQ_0_NUMSEG:0", {miz|forall f m n.
    iproduct (m..n) f = &0 <=> (exists x. m <= x /\ x <= n /\ f x = &0) by SIMP_TAC [IPRODUCT_EQ_0; FINITE_NUMSEG; IN_NUMSEG; GSYM CONJ_ASSOC];
|miz}));;

let IPRODUCT_RESTRICT = Miz3_inline.prove
 (`!f s. FINITE s
         ==> iproduct s (\i. if i IN s then f i else &1) = iproduct s f`,
  ("@binding:Library/products.ml:451:4:IPRODUCT_RESTRICT:0", {miz|!(f:?177884->int) s. (FINITE s ==> iproduct s (\i. if i IN s then f i else &1) = iproduct s f)
proof
  let f be ?177884->int;
  let s be ?177884->bool;
  assume FINITE s [hyp];
  forall x. x IN s ==> (\i. if i IN s then f i else &1) x = f x [sufficient] by ASM_SIMP_TAC [];
qed by MATCH_MP_TAC IPRODUCT_EQ, sufficient;
|miz}));;

let IPRODUCT_RESTRICT_SET = Miz3_inline.prove
 (`!P s f. iproduct {i:A | i IN s /\ P i} f =
           iproduct s (\i. if P i then f i else &1)`,
  ("@binding:Library/products.ml:456:4:IPRODUCT_RESTRICT_SET:0", {miz|!(P:A->bool) s f. (iproduct {i | i IN s /\ P i} f =
iproduct s (\i. if P i then f i else &1))
proof
  (monoidal :(int->int->int)->bool) (*) [sufficient2] by REWRITE_TAC [MONOIDAL_INT_MUL];
  forall P s (f :A->int).
      iterate (*) {i | i IN s /\ P i} (f :A->int) =
      iterate (*) s (\i. if P i then (f :A->int) i else neutral (*)) [sufficient] by MATCH_MP_TAC ITERATE_RESTRICT_SET, sufficient2;
qed by REWRITE_TAC [iproduct; GSYM NEUTRAL_INT_MUL], sufficient;
|miz}));;

let IPRODUCT_LE = Miz3_inline.prove
 (`!f s. FINITE s /\ (!x. x IN s ==> &0 <= f(x) /\ f(x) <= g(x))
         ==> iproduct s f <= iproduct s g`,
  ("@binding:Library/products.ml:462:4:IPRODUCT_LE:0", {miz|parameter g be ?177976->int;
forall f s.
    FINITE s /\ (forall x. x IN s ==> &0 <= f x /\ f x <= g x)
    ==> iproduct s f <= iproduct s g
proof
  let f be ?177976->int;
  ((forall x. x IN {} ==> &0 <= f x /\ f x <= g x)
   ==> iproduct {} f <= iproduct {} g) /\
  (forall x s.
       ((forall x. x IN s ==> &0 <= f x /\ f x <= g x)
        ==> iproduct s f <= iproduct s g) /\
       ~(x IN s) /\
       FINITE s
       ==> (forall x'. x' IN x INSERT s ==> &0 <= f x' /\ f x' <= g x')
       ==> iproduct (x INSERT s) f <= iproduct (x INSERT s) g) [sufficient2] by (SIMP_TAC [IN_INSERT; IPRODUCT_CLAUSES; NOT_IN_EMPTY; INT_LE_REFL] THEN MESON_TAC [INT_LE_MUL2; IPRODUCT_POS_LE]);
  forall s.
      FINITE s
      ==> (forall x. x IN s ==> &0 <= f x /\ f x <= g x)
      ==> iproduct s f <= iproduct s g [sufficient] by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let IPRODUCT_LE_NUMSEG = Miz3_inline.prove
 (`!f m n. (!i. m <= i /\ i <= n ==> &0 <= f(i) /\ f(i) <= g(i))
           ==> iproduct(m..n) f <= iproduct(m..n) g`,
  ("@binding:Library/products.ml:470:4:IPRODUCT_LE_NUMSEG:0", {miz|parameter g be num->int;
forall f m n.
    (forall i. m <= i /\ i <= n ==> &0 <= f i /\ f i <= g i)
    ==> iproduct (m..n) f <= iproduct (m..n) g by SIMP_TAC [IPRODUCT_LE; FINITE_NUMSEG; IN_NUMSEG];
|miz}));;

let IPRODUCT_EQ_1 = Miz3_inline.prove
 (`!f s. (!x:A. x IN s ==> (f(x) = &1)) ==> (iproduct s f = &1)`,
  ("@binding:Library/products.ml:475:4:IPRODUCT_EQ_1:0", {miz|forall f s. (!(x :A). x IN s ==> f x = &1) ==> iproduct s f = &1 by (REWRITE_TAC [iproduct; GSYM NEUTRAL_INT_MUL] THEN SIMP_TAC [ITERATE_EQ_NEUTRAL; MONOIDAL_INT_MUL]);
|miz}));;

let IPRODUCT_EQ_1_NUMSEG = Miz3_inline.prove
 (`!f m n. (!i. m <= i /\ i <= n ==> (f(i) = &1)) ==> (iproduct(m..n) f = &1)`,
  ("@binding:Library/products.ml:480:4:IPRODUCT_EQ_1_NUMSEG:0", {miz|forall f m n.
    (forall i. m <= i /\ i <= n ==> f i = &1)
    ==> iproduct (m..n) f = &1 by SIMP_TAC [IPRODUCT_EQ_1; IN_NUMSEG];
|miz}));;

let IPRODUCT_MUL_GEN = Miz3_inline.prove
 (`!f g s.
       FINITE {x | x IN s /\ ~(f x = &1)} /\ FINITE {x | x IN s /\ ~(g x = &1)}
       ==> iproduct s (\x. f x * g x) = iproduct s f * iproduct s g`,
  ("@binding:Library/products.ml:484:4:IPRODUCT_MUL_GEN:0", {miz|!(f:?178201->int) g s. (FINITE {x | x IN s /\ ~(f x = &1)} /\
FINITE {x | x IN s /\ ~(g x = &1)}
==> iproduct s (\x. f x * g x) = iproduct s f * iproduct s g)
proof
  (monoidal :(int->int->int)->bool) (*) [sufficient2] by ACCEPT_TAC MONOIDAL_INT_MUL;
  forall (f :?178201->int) g s.
      FINITE (support (*) (f :?178201->int) s) /\
      FINITE (support (*) g s)
      ==> iterate (*) s (\x. (f :?178201->int) x * g x) =
          iterate (*) s (f :?178201->int) * iterate (*) s g [sufficient] by MATCH_MP_TAC ITERATE_OP_GEN, sufficient2;
qed by REWRITE_TAC [GSYM NEUTRAL_INT_MUL; GSYM support; iproduct], sufficient;
|miz}));;

let IPRODUCT_MUL = Miz3_inline.prove
 (`!f g s. FINITE s
           ==> iproduct s (\x. f x * g x) = iproduct s f * iproduct s g`,
  ("@binding:Library/products.ml:491:4:IPRODUCT_MUL:0", {miz|!(f:?178240->int) g s. (FINITE s ==> iproduct s (\x. f x * g x) = iproduct s f * iproduct s g)
proof
  let f be ?178240->int;
  let g be ?178240->int;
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
  ("@binding:Library/products.ml:497:4:IPRODUCT_MUL_NUMSEG:0", {miz|forall f g m n.
    iproduct (m..n) (\x. f x * g x) =
    iproduct (m..n) f * iproduct (m..n) g by SIMP_TAC [IPRODUCT_MUL; FINITE_NUMSEG];
|miz}));;

let IPRODUCT_CONST = Miz3_inline.prove
 (`!c s. FINITE s ==> iproduct s (\x. c) = c pow (CARD s)`,
  ("@binding:Library/products.ml:502:4:IPRODUCT_CONST:0", {miz|!c (s:?178315->bool). (FINITE s ==> iproduct s (\x. c) = c pow CARD s)
proof
  let c be int;
  (iproduct :(?178315->bool)->(?178315->int)->int) ({} :?178315->bool)
  (\x. c) =
  c pow CARD ({} :?178315->bool) /\
  (forall x s.
       (iproduct :(?178315->bool)->(?178315->int)->int) s (\x. c) =
       c pow CARD s /\
       ~(x IN s) /\
       FINITE s
       ==> (iproduct :(?178315->bool)->(?178315->int)->int) (x INSERT s)
           (\x. c) =
           c pow CARD (x INSERT s)) [sufficient] by SIMP_TAC [IPRODUCT_CLAUSES; CARD_CLAUSES; INT_POW];
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let IPRODUCT_CONST_NUMSEG = Miz3_inline.prove
 (`!c m n. iproduct (m..n) (\x. c) = c pow ((n + 1) - m)`,
  ("@binding:Library/products.ml:507:4:IPRODUCT_CONST_NUMSEG:0", {miz|forall c m n. iproduct (m..n) (\x. c) = c pow ((n + 1) - m) by SIMP_TAC [IPRODUCT_CONST; CARD_NUMSEG; FINITE_NUMSEG];
|miz}));;

let IPRODUCT_CONST_NUMSEG_1 = Miz3_inline.prove
 (`!c n. iproduct(1..n) (\x. c) = c pow n`,
  ("@binding:Library/products.ml:511:4:IPRODUCT_CONST_NUMSEG_1:0", {miz|forall c n. iproduct (1..n) (\x. c) = c pow n by SIMP_TAC [IPRODUCT_CONST; CARD_NUMSEG_1; FINITE_NUMSEG];
|miz}));;

let IPRODUCT_NEG = Miz3_inline.prove
 (`!f s:A->bool.
     FINITE s
     ==> iproduct s (\i. --(f i)) = --(&1) pow (CARD s) * iproduct s f`,
  ("@binding:Library/products.ml:515:4:IPRODUCT_NEG:0", {miz|!(f:A->int) s. (FINITE s ==> iproduct s (\i. --f i) = -- &1 pow CARD s * iproduct s f) by (SIMP_TAC [GSYM IPRODUCT_CONST; GSYM IPRODUCT_MUL] THEN REWRITE_TAC [INT_MUL_LNEG; INT_MUL_LID]);
|miz}));;

let IPRODUCT_NEG_NUMSEG = Miz3_inline.prove
 (`!f m n. iproduct(m..n) (\i. --(f i)) =
           --(&1) pow ((n + 1) - m) * iproduct(m..n) f`,
  ("@binding:Library/products.ml:522:4:IPRODUCT_NEG_NUMSEG:0", {miz|forall f m n.
    iproduct (m..n) (\i. --f i) =
    -- &1 pow ((n + 1) - m) * iproduct (m..n) f by SIMP_TAC [IPRODUCT_NEG; CARD_NUMSEG; FINITE_NUMSEG];
|miz}));;

let IPRODUCT_NEG_NUMSEG_1 = Miz3_inline.prove
 (`!f n. iproduct(1..n) (\i. --(f i)) = --(&1) pow n * iproduct(1..n) f`,
  ("@binding:Library/products.ml:527:4:IPRODUCT_NEG_NUMSEG_1:0", {miz|forall f n.
    iproduct (1..n) (\i. --f i) = -- &1 pow n * iproduct (1..n) f by REWRITE_TAC [IPRODUCT_NEG_NUMSEG; ADD_SUB];
|miz}));;

let IPRODUCT_ONE = Miz3_inline.prove
 (`!s. iproduct s (\n. &1) = &1`,
  ("@binding:Library/products.ml:531:4:IPRODUCT_ONE:0", {miz|!(s:?178510->bool). (iproduct s (\n. &1) = &1) by SIMP_TAC [IPRODUCT_EQ_1];
|miz}));;

let IPRODUCT_LE_1 = Miz3_inline.prove
 (`!f s. FINITE s /\ (!x. x IN s ==> &0 <= f x /\ f x <= &1)
         ==> iproduct s f <= &1`,
  ("@binding:Library/products.ml:535:4:IPRODUCT_LE_1:0", {miz|!(f:?178550->int) s. (FINITE s /\ (forall x. x IN s ==> &0 <= f x /\ f x <= &1)
==> iproduct s f <= &1)
proof
  let f be ?178550->int;
  forall x s.
      ((forall x. x IN s ==> &0 <= f x /\ f x <= &1)
       ==> iproduct s f <= &1) /\
      ~(x IN s) /\
      FINITE s
      ==> (forall x'. x' = x \/ x' IN s ==> &0 <= f x' /\ f x' <= &1)
      ==> f x * iproduct s f <= &1 [sufficient3]
  proof
    let x be ?178550;
    let s be ?178550->bool;
    assume ((forall x. x IN s ==> &0 <= f x /\ f x <= &1) ==> iproduct s f <= &1) /\
    ~(x IN s) /\
    FINITE s [hyp];
    assume forall x'. x' = x \/ x' IN s ==> &0 <= f x' /\ f x' <= &1 [hyp2];
    &0 <= f x /\ f x <= &1 /\ &0 <= iproduct s f /\ iproduct s f <= &1 [sufficient5] by ASM_SIMP_TAC [IPRODUCT_POS_LE], hyp, hyp2;
    f x * iproduct s f <= &1 * &1 [sufficient4] by MATCH_MP_TAC INT_LE_MUL2, sufficient5;
  qed by GEN_REWRITE_TAC RAND_CONV [GSYM INT_MUL_LID], hyp, hyp2, sufficient4;
  ((forall x. x IN {} ==> &0 <= f x /\ f x <= &1)
   ==> iproduct {} f <= &1) /\
  (forall x s.
       ((forall x. x IN s ==> &0 <= f x /\ f x <= &1)
        ==> iproduct s f <= &1) /\
       ~(x IN s) /\
       FINITE s
       ==> (forall x'. x' IN x INSERT s ==> &0 <= f x' /\ f x' <= &1)
       ==> iproduct (x INSERT s) f <= &1) [sufficient2] by SIMP_TAC [IPRODUCT_CLAUSES; INT_LE_REFL; IN_INSERT], sufficient3;
  forall s.
      FINITE s
      ==> (forall x. x IN s ==> &0 <= f x /\ f x <= &1)
      ==> iproduct s f <= &1 [sufficient] by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let IPRODUCT_ABS = Miz3_inline.prove
 (`!f s. FINITE s ==> iproduct s (\x. abs(f x)) = abs(iproduct s f)`,
  ("@binding:Library/products.ml:544:4:IPRODUCT_ABS:0", {miz|!(f:?178584->int) s. (FINITE s ==> iproduct s (\x. abs (f x)) = abs (iproduct s f))
proof
  let f be ?178584->int;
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
  ("@binding:Library/products.ml:549:4:IPRODUCT_CLOSED:0", {miz|!P (f:A->int) s. (P (&1) /\
(forall x y. P x /\ P y ==> P (x * y)) /\
(forall a. a IN s ==> P (f a))
==> P (iproduct s f))
proof
  let P be int->bool;
  let f be A->int;
  let s be A->bool;
  assume P (&1) /\
  (forall x y. P x /\ P y ==> P (x * y)) /\
  (forall a. a IN s ==> P (f a)) [hyp];
  (forall P.
       P (neutral (*)) /\ (forall x y. P x /\ P y ==> P (x * y))
       ==> (!(f :A->int).
            forall s.
                (forall x. x IN s /\ ~(f x = neutral (*)) ==> P (f x))
                ==> P (iterate (*) s f)))
  ==> P (iproduct s (f :A->int)) [sufficient] by (DISCH_THEN ((o) MP_TAC (SPEC `P:int->bool`)) THEN ASM_SIMP_TAC [NEUTRAL_INT_MUL; GSYM iproduct]), hyp;
qed by MP_TAC (MATCH_MP ITERATE_CLOSED MONOIDAL_INT_MUL), hyp, sufficient;
|miz}));;

let IPRODUCT_RELATED = Miz3_inline.prove
 (`!R (f:A->int) g s.
        R (&1) (&1) /\
        (!m n m' n'. R m n /\ R m' n' ==> R (m * m') (n * n')) /\
        FINITE s /\ (!i. i IN s ==> R (f i) (g i))
        ==> R (iproduct s f) (iproduct s g)`,
  ("@binding:Library/products.ml:557:4:IPRODUCT_RELATED:0", {miz|!R (f:A->int) g s. (R (&1) (&1) /\
(forall m n m' n'. R m n /\ R m' n' ==> R (m * m') (n * n')) /\
FINITE s /\
(forall i. i IN s ==> R (f i) (g i))
==> R (iproduct s f) (iproduct s g))
proof
  forall R.
      R (&1) (&1)
      ==> (forall m n.
               R m n ==> (forall m' n'. R m' n' ==> R (m * m') (n * n')))
      ==> (forall f g (s :A->bool).
               FINITE (s :A->bool)
               ==> (forall i. i IN (s :A->bool) ==> R (f i) (g i))
               ==> R (iproduct (s :A->bool) f) (iproduct (s :A->bool) g)) [sufficient]
  proof
    let R be int->int->bool;
    assume R (&1) (&1) [hyp];
    assume forall m n. R m n ==> (forall m' n'. R m' n' ==> R (m * m') (n * n')) [hyp2];
    (R (neutral (*)) (neutral (*)) /\
     (forall x1 y1 x2 y2. R x1 x2 /\ R y1 y2 ==> R (x1 * y1) (x2 * y2))
     ==> (forall f g (s :A->bool).
              FINITE (s :A->bool) /\
              (forall x. x IN (s :A->bool) ==> R (f x) (g x))
              ==> R (iterate (*) (s :A->bool) f)
                  (iterate (*) (s :A->bool) g)))
    ==> (forall f g (s :A->bool).
             FINITE (s :A->bool)
             ==> (forall i. i IN (s :A->bool) ==> R (f i) (g i))
             ==> R (iproduct (s :A->bool) f) (iproduct (s :A->bool) g)) [sufficient2] by (ASM_REWRITE_TAC [GSYM iproduct; NEUTRAL_INT_MUL] THEN ASM_MESON_TAC []), hyp, hyp2;
  qed by MP_TAC
    (ISPEC `R:int->int->bool`
       (MATCH_MP ITERATE_RELATED MONOIDAL_INT_MUL)), hyp, hyp2, sufficient2;
qed by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let IPRODUCT_CLOSED_NONEMPTY = Miz3_inline.prove
 (`!P f:A->int s.
        FINITE s /\ ~(s = {}) /\
        (!x y. P x /\ P y ==> P(x * y)) /\ (!a. a IN s ==> P(f a))
        ==> P(iproduct s f)`,
  ("@binding:Library/products.ml:569:4:IPRODUCT_CLOSED_NONEMPTY:0", {miz|!P (f:A->int) s. (FINITE s /\
~(s = {}) /\
(forall x y. P x /\ P y ==> P (x * y)) /\
(forall a. a IN s ==> P (f a))
==> P (iproduct s f))
proof
  let P be int->bool;
  let f be A->int;
  let s be A->bool;
  assume FINITE s /\
  ~(s = {}) /\
  (forall x y. P x /\ P y ==> P (x * y)) /\
  (forall a. a IN s ==> P (f a)) [hyp];
  (forall P.
       (forall x y. P x /\ P y ==> P (x * y))
       ==> (!(f :A->int).
            forall s.
                FINITE s /\ ~(s = {}) /\ (forall x. x IN s ==> P (f x))
                ==> P (iterate (*) s f)))
  ==> P (iproduct s (f :A->int)) [sufficient] by (DISCH_THEN ((o) MP_TAC (SPEC `P:int->bool`)) THEN ASM_SIMP_TAC [NEUTRAL_INT_MUL; GSYM iproduct]), hyp;
qed by MP_TAC (MATCH_MP ITERATE_CLOSED_NONEMPTY MONOIDAL_INT_MUL), hyp, sufficient;
|miz}));;

let IPRODUCT_RELATED_NONEMPTY = Miz3_inline.prove
 (`!R (f:A->int) g s.
        (!m n m' n'. R m n /\ R m' n' ==> R (m * m') (n * n')) /\
        FINITE s /\ ~(s = {}) /\ (!i. i IN s ==> R (f i) (g i))
        ==> R (iproduct s f) (iproduct s g)`,
  ("@binding:Library/products.ml:579:4:IPRODUCT_RELATED_NONEMPTY:0", {miz|!R (f:A->int) g s. ((forall m n m' n'. R m n /\ R m' n' ==> R (m * m') (n * n')) /\
FINITE s /\
~(s = {}) /\
(forall i. i IN s ==> R (f i) (g i))
==> R (iproduct s f) (iproduct s g))
proof
  forall R.
      (forall m n.
           R m n ==> (forall m' n'. R m' n' ==> R (m * m') (n * n')))
      ==> (forall f g (s :A->bool).
               FINITE (s :A->bool)
               ==> ~((s :A->bool) = {})
               ==> (forall i. i IN (s :A->bool) ==> R (f i) (g i))
               ==> R (iproduct (s :A->bool) f) (iproduct (s :A->bool) g)) [sufficient]
  proof
    let R be int->int->bool;
    assume forall m n. R m n ==> (forall m' n'. R m' n' ==> R (m * m') (n * n')) [hyp];
    ((forall x1 y1 x2 y2. R x1 x2 /\ R y1 y2 ==> R (x1 * y1) (x2 * y2))
     ==> (forall f g (s :A->bool).
              FINITE (s :A->bool) /\
              ~((s :A->bool) = {}) /\
              (forall x. x IN (s :A->bool) ==> R (f x) (g x))
              ==> R (iterate (*) (s :A->bool) f)
                  (iterate (*) (s :A->bool) g)))
    ==> (forall f g (s :A->bool).
             FINITE (s :A->bool)
             ==> ~((s :A->bool) = {})
             ==> (forall i. i IN (s :A->bool) ==> R (f i) (g i))
             ==> R (iproduct (s :A->bool) f) (iproduct (s :A->bool) g)) [sufficient2] by (ASM_REWRITE_TAC [GSYM iproduct; NEUTRAL_INT_MUL] THEN ASM_MESON_TAC []), hyp;
  qed by MP_TAC
    (ISPEC `R:int->int->bool`
       (MATCH_MP ITERATE_RELATED_NONEMPTY MONOIDAL_INT_MUL)), hyp, sufficient2;
qed by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let IPRODUCT_CLAUSES_LEFT = Miz3_inline.prove
 (`!f m n. m <= n ==> iproduct(m..n) f = f(m) * iproduct(m+1..n) f`,
  ("@binding:Library/products.ml:590:4:IPRODUCT_CLAUSES_LEFT:0", {miz|forall f m n.
    m <= n ==> iproduct (m..n) f = f m * iproduct (m + 1..n) f by (SIMP_TAC [GSYM NUMSEG_LREC; IPRODUCT_CLAUSES; FINITE_NUMSEG; IN_NUMSEG] THEN ARITH_TAC);
|miz}));;

let IPRODUCT_CLAUSES_RIGHT = Miz3_inline.prove
 (`!f m n. 0 < n /\ m <= n ==> iproduct(m..n) f = iproduct(m..n-1) f * f(n)`,
  ("@binding:Library/products.ml:595:4:IPRODUCT_CLAUSES_RIGHT:0", {miz|forall f m n.
    0 < n /\ m <= n ==> iproduct (m..n) f = iproduct (m..n - 1) f * f n
proof
  let f be num->int;
  let m be num;
  0 < 0 /\ m <= 0 ==> iproduct (m..0) f = iproduct (m..0 - 1) f * f 0 [base] by SIMP_TAC [LT_REFL; IPRODUCT_CLAUSES_NUMSEG; SUC_SUB1];
  now [step]
    let n be num;
    thus 0 < SUC n /\ m <= SUC n
    ==> iproduct (m..SUC n) f = iproduct (m..SUC n - 1) f * f (SUC n) by SIMP_TAC [LT_REFL; IPRODUCT_CLAUSES_NUMSEG; SUC_SUB1];
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let INT_OF_NUM_NPRODUCT = Miz3_inline.prove
 (`!f:A->num s. FINITE s ==> &(nproduct s f) = iproduct s (\x. &(f x))`,
  ("@binding:Library/products.ml:600:4:INT_OF_NUM_NPRODUCT:0", {miz|!(f:A->num) s. (FINITE s ==> &(nproduct s f) = iproduct s (\x. &(f x)))
proof
  let f be A->num;
  &(nproduct {} f) = iproduct {} (\x. &(f x)) /\
  (forall x s.
       &(nproduct s f) = iproduct s (\x. &(f x)) /\ ~(x IN s) /\ FINITE s
       ==> &(nproduct (x INSERT s) f) =
           iproduct (x INSERT s) (\x. &(f x))) [sufficient] by SIMP_TAC [IPRODUCT_CLAUSES; NPRODUCT_CLAUSES; GSYM INT_OF_NUM_MUL];
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let IPRODUCT_SUPERSET = Miz3_inline.prove
 (`!f:A->int u v.
        u SUBSET v /\ (!x. x IN v /\ ~(x IN u) ==> f(x) = &1)
        ==> iproduct v f = iproduct u f`,
  ("@binding:Library/products.ml:605:4:IPRODUCT_SUPERSET:0", {miz|!(f:A->int) u v. (u SUBSET v /\ (forall x. x IN v /\ ~(x IN u) ==> f x = &1)
==> iproduct v f = iproduct u f) by SIMP_TAC [iproduct; GSYM NEUTRAL_INT_MUL; ITERATE_SUPERSET; MONOIDAL_INT_MUL];
|miz}));;

let IPRODUCT_UNIV = Miz3_inline.prove
 (`!f:A->int s.
        support ( * ) f (:A) SUBSET s ==> iproduct s f = iproduct (:A) f`,
  ("@binding:Library/products.ml:612:4:IPRODUCT_UNIV:0", {miz|!f s. (support (*) f (:A) SUBSET s ==> iproduct s f = iproduct (:A) f)
proof
  (monoidal :(int->int->int)->bool) (*) [sufficient2] by REWRITE_TAC [MONOIDAL_INT_MUL];
  (!(f :A->int).
   forall s.
       support (*) f (:A) SUBSET s
       ==> iterate (*) s f = iterate (*) (:A) f) [sufficient] by MATCH_MP_TAC ITERATE_UNIV, sufficient2;
qed by REWRITE_TAC [iproduct], sufficient;
|miz}));;

let IPRODUCT_PAIR = Miz3_inline.prove
 (`!f m n. iproduct(2*m..2*n+1) f = iproduct(m..n) (\i. f(2*i) * f(2*i+1))`,
  ("@binding:Library/products.ml:618:4:IPRODUCT_PAIR:0", {miz|forall f m n.
    iproduct (2 * m..2 * n + 1) f =
    iproduct (m..n) (\i. f (2 * i) * f (2 * i + 1)) by (MP_TAC (MATCH_MP ITERATE_PAIR MONOIDAL_INT_MUL) THEN REWRITE_TAC [iproduct; NEUTRAL_INT_MUL]);
|miz}));;

let IPRODUCT_REFLECT = Miz3_inline.prove
 (`!x m n. iproduct(m..n) x =
           if n < m then &1 else iproduct(0..n-m) (\i. x(n - i))`,
  ("@binding:Library/products.ml:623:4:IPRODUCT_REFLECT:0", {miz|forall x m n.
    iproduct (m..n) x =
    (if n < m then &1 else iproduct (0..n - m) (\i. x (n - i)))
proof
  let x be num->int;
  let m n be num;
  iterate (*) (m..n) x =
  (if n < m then &1 else iterate (*) (0..n - m) (\i. x (n - i))) [sufficient] by (GEN_REWRITE_TAC LAND_CONV [MATCH_MP ITERATE_REFLECT MONOIDAL_INT_MUL] THEN REWRITE_TAC [NEUTRAL_INT_MUL]);
qed by REWRITE_TAC [iproduct], sufficient;
|miz}));;

let IPRODUCT_DELETE = Miz3_inline.prove
 (`!f s a.
    FINITE s /\ a IN s ==> f(a) * iproduct(s DELETE a) f = iproduct s f`,
  ("@binding:Library/products.ml:630:4:IPRODUCT_DELETE:0", {miz|!(f:?179195->int) s a. (FINITE s /\ a IN s ==> f a * iproduct (s DELETE a) f = iproduct s f) by SIMP_TAC [iproduct; ITERATE_DELETE; MONOIDAL_INT_MUL];
|miz}));;

let IPRODUCT_DELTA = Miz3_inline.prove
 (`!s a. iproduct s (\x. if x = a then b else &1) =
         (if a IN s then b else &1)`,
  ("@binding:Library/products.ml:635:4:IPRODUCT_DELTA:0", {miz|parameter b be int;
!(s:?179236->bool) a. (iproduct s (\x. if x = a then b else &1) = (if a IN s then b else &1)) by (REWRITE_TAC [iproduct; GSYM NEUTRAL_INT_MUL] THEN SIMP_TAC [ITERATE_DELTA; MONOIDAL_INT_MUL]);
|miz}));;

let INT_POW_NSUM = Miz3_inline.prove
 (`!x n s:A->bool.
        FINITE s ==> x pow (nsum s n) = iproduct s (\i. x pow n i)`,
  ("@binding:Library/products.ml:641:4:INT_POW_NSUM:0", {miz|!x (n:A->num) s. (FINITE s ==> x pow nsum s n = iproduct s (\i. x pow n i))
proof
  let x be int;
  let n be A->num;
  x pow nsum {} n = iproduct {} (\i. x pow n i) /\
  (forall x' s.
       x pow nsum s n = iproduct s (\i. x pow n i) /\
       ~(x' IN s) /\
       FINITE s
       ==> x pow nsum (x' INSERT s) n =
           iproduct (x' INSERT s) (\i. x pow n i)) [sufficient] by SIMP_TAC [NSUM_CLAUSES; IPRODUCT_CLAUSES; INT_POW; INT_POW_ADD];
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let th = Miz3_inline.prove
   (`(!f g s.   (!x. x IN s ==> f(x) = g(x))
                ==> iproduct s (\i. f(i)) = iproduct s g) /\
     (!f g a b. (!i. a <= i /\ i <= b ==> f(i) = g(i))
                ==> iproduct(a..b) (\i. f(i)) = iproduct(a..b) g) /\
     (!f g p.   (!x. p x ==> f x = g x)
                ==> iproduct {y | p y} (\i. f(i)) = iproduct {y | p y} g)`,
    ("@binding:Library/products.ml:647:9:__miz3_local_26575:0", {miz|(forall f g s.
     (forall (x :?179314).
          (x :?179314) IN s ==> f (x :?179314) = g (x :?179314))
     ==> iproduct s (\i. f i) = iproduct s g) /\
(forall f g a b.
     (forall i. a <= i /\ i <= b ==> f i = g i)
     ==> iproduct (a..b) (\i. f i) = iproduct (a..b) g) /\
(forall f g (p :?179432->bool).
     (forall x. (p :?179432->bool) x ==> f x = g x)
     ==> iproduct {y | (p :?179432->bool) y} (\i. f i) =
         iproduct {y | (p :?179432->bool) y} g)
proof
  now [branch]
    let f g be ?179314->int;
    let s be ?179314->bool;
    assume forall x. x IN s ==> f x = g x [hyp];
    thus iproduct s (\i. f i) = iproduct s g
    proof
      forall x. x IN s ==> (\i. f i) x = g x [sufficient] by ASM_SIMP_TAC [IN_ELIM_THM; IN_NUMSEG], hyp;
    qed by MATCH_MP_TAC IPRODUCT_EQ, sufficient;
  end;
  now [branch2]
    let f g be num->int;
    let a b be num;
    assume forall i. a <= i /\ i <= b ==> f i = g i [hyp2];
    thus iproduct (a..b) (\i. f i) = iproduct (a..b) g
    proof
      forall x. x IN a..b ==> (\i. f i) x = g x [sufficient2] by ASM_SIMP_TAC [IN_ELIM_THM; IN_NUMSEG], hyp2;
    qed by MATCH_MP_TAC IPRODUCT_EQ, sufficient2;
  end;
  now [branch3]
    let f g be ?179432->int;
    let p be ?179432->bool;
    assume forall x. p x ==> f x = g x [hyp3];
    thus iproduct {y | p y} (\i. f i) = iproduct {y | p y} g
    proof
      forall x. x IN {y | p y} ==> (\i. f i) x = g x [sufficient3] by ASM_SIMP_TAC [IN_ELIM_THM; IN_NUMSEG], hyp3;
    qed by MATCH_MP_TAC IPRODUCT_EQ, sufficient3;
  end;
qed by REPEAT STRIP_TAC, branch, branch2, branch3;
|miz})) in
    extend_basic_congs (map SPEC_ALL (CONJUNCTS th));;

(* ------------------------------------------------------------------------- *)
(* Now products over real numbers.                                           *)
(* ------------------------------------------------------------------------- *)

prioritize_real();;

let PRODUCT_SUPPORT = Miz3_inline.prove
 (`!f s. product (support ( * ) f s) f = product s f`,
  ("@binding:Library/products.ml:664:4:PRODUCT_SUPPORT:0", {miz|!(f:?179456->real) s. (product (support (*) f s) f = product s f) by REWRITE_TAC [product; ITERATE_SUPPORT];
|miz}));;

let PRODUCT_UNION = Miz3_inline.prove
 (`!f s t. FINITE s /\ FINITE t /\ DISJOINT s t
           ==> (product (s UNION t) f = product s f * product t f)`,
  ("@binding:Library/products.ml:668:4:PRODUCT_UNION:0", {miz|!(f:?179483->real) s t. (FINITE s /\ FINITE t /\ DISJOINT s t
==> product (s UNION t) f = product s f * product t f) by SIMP_TAC [product; ITERATE_UNION; MONOIDAL_REAL_MUL];
|miz}));;

let PRODUCT_IMAGE = Miz3_inline.prove
 (`!f g s. (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
           ==> (product (IMAGE f s) g = product s (g o f))`,
  ("@binding:Library/products.ml:673:4:PRODUCT_IMAGE:0", {miz|!(f:?179564->?179540) g s. ((forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
==> product (IMAGE f s) g = product s (g o f))
proof
  monoidal (*) [sufficient2] by REWRITE_TAC [MONOIDAL_REAL_MUL];
  forall (f :?179564->?179540) g s.
      (forall x y.
           x IN s /\
           y IN s /\
           (f :?179564->?179540) x = (f :?179564->?179540) y
           ==> x = y)
      ==> iterate (*) (IMAGE (f :?179564->?179540) s) g =
          iterate (*) s (g o (f :?179564->?179540)) [sufficient] by MATCH_MP_TAC ITERATE_IMAGE, sufficient2;
qed by REWRITE_TAC [product; GSYM NEUTRAL_REAL_MUL], sufficient;
|miz}));;

let PRODUCT_INJECTION = Miz3_inline.prove
 (`!f p s. FINITE s /\
           (!x. x IN s ==> p x IN s) /\
           (!x y. x IN s /\ y IN s /\ p x = p y ==> x = y)
           ==> product s (f o p) = product s f`,
  ("@binding:Library/products.ml:679:4:PRODUCT_INJECTION:0", {miz|!(f:?179637->real) p s. (FINITE s /\
(forall x. x IN s ==> p x IN s) /\
(forall x y. x IN s /\ y IN s /\ p x = p y ==> x = y)
==> product s (f o p) = product s f)
proof
  monoidal (*) [sufficient2] by REWRITE_TAC [MONOIDAL_REAL_MUL];
  forall f p (s :?179637->bool).
      FINITE (s :?179637->bool) /\
      (forall x. x IN (s :?179637->bool) ==> p x IN (s :?179637->bool)) /\
      (forall x y.
           x IN (s :?179637->bool) /\
           y IN (s :?179637->bool) /\
           p x = p y
           ==> x = y)
      ==> iterate (*) (s :?179637->bool) (f o p) =
          iterate (*) (s :?179637->bool) f [sufficient] by MATCH_MP_TAC ITERATE_INJECTION, sufficient2;
qed by REWRITE_TAC [product], sufficient;
|miz}));;

let PRODUCT_ADD_SPLIT = Miz3_inline.prove
 (`!f m n p.
        m <= n + 1
        ==> (product (m..(n+p)) f = product(m..n) f * product(n+1..n+p) f)`,
  ("@binding:Library/products.ml:687:4:PRODUCT_ADD_SPLIT:0", {miz|forall f m n p.
    m <= n + 1
    ==> product (m..n + p) f =
        product (m..n) f * product (n + 1..n + p) f by SIMP_TAC
  [NUMSEG_ADD_SPLIT;
  PRODUCT_UNION;
  DISJOINT_NUMSEG;
  FINITE_NUMSEG;
  ARITH_RULE `x < x + 1`];
|miz}));;

let PRODUCT_POS_LE = Miz3_inline.prove
 (`!f s. FINITE s /\ (!x. x IN s ==> &0 <= f x) ==> &0 <= product s f`,
  ("@binding:Library/products.ml:694:4:PRODUCT_POS_LE:0", {miz|!(f:?179733->real) s. (FINITE s /\ (forall x. x IN s ==> &0 <= f x) ==> &0 <= product s f)
proof
  let f be ?179733->real;
  ((forall x. x IN {} ==> &0 <= f x) ==> &0 <= product {} f) /\
  (forall x s.
       ((forall x. x IN s ==> &0 <= f x) ==> &0 <= product s f) /\
       ~(x IN s) /\
       FINITE s
       ==> (forall x'. x' IN x INSERT s ==> &0 <= f x')
       ==> &0 <= product (x INSERT s) f) [sufficient2] by SIMP_TAC [PRODUCT_CLAUSES; REAL_POS; IN_INSERT; REAL_LE_MUL];
  forall s.
      FINITE s ==> (forall x. x IN s ==> &0 <= f x) ==> &0 <= product s f [sufficient] by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let PRODUCT_POS_LE_NUMSEG = Miz3_inline.prove
 (`!f m n. (!x. m <= x /\ x <= n ==> &0 <= f x) ==> &0 <= product(m..n) f`,
  ("@binding:Library/products.ml:700:4:PRODUCT_POS_LE_NUMSEG:0", {miz|forall f m n.
    (forall x. m <= x /\ x <= n ==> &0 <= f x)
    ==> &0 <= product (m..n) f by SIMP_TAC [PRODUCT_POS_LE; FINITE_NUMSEG; IN_NUMSEG];
|miz}));;

let PRODUCT_POS_LT = Miz3_inline.prove
 (`!f s. FINITE s /\ (!x. x IN s ==> &0 < f x) ==> &0 < product s f`,
  ("@binding:Library/products.ml:704:4:PRODUCT_POS_LT:0", {miz|!(f:?179816->real) s. (FINITE s /\ (forall x. x IN s ==> &0 < f x) ==> &0 < product s f)
proof
  let f be ?179816->real;
  ((forall x. x IN {} ==> &0 < f x) ==> &0 < product {} f) /\
  (forall x s.
       ((forall x. x IN s ==> &0 < f x) ==> &0 < product s f) /\
       ~(x IN s) /\
       FINITE s
       ==> (forall x'. x' IN x INSERT s ==> &0 < f x')
       ==> &0 < product (x INSERT s) f) [sufficient2] by SIMP_TAC [PRODUCT_CLAUSES; REAL_LT_01; IN_INSERT; REAL_LT_MUL];
  forall s.
      FINITE s ==> (forall x. x IN s ==> &0 < f x) ==> &0 < product s f [sufficient] by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let PRODUCT_POS_LT_NUMSEG = Miz3_inline.prove
 (`!f m n. (!x. m <= x /\ x <= n ==> &0 < f x) ==> &0 < product(m..n) f`,
  ("@binding:Library/products.ml:710:4:PRODUCT_POS_LT_NUMSEG:0", {miz|forall f m n.
    (forall x. m <= x /\ x <= n ==> &0 < f x) ==> &0 < product (m..n) f by SIMP_TAC [PRODUCT_POS_LT; FINITE_NUMSEG; IN_NUMSEG];
|miz}));;

let PRODUCT_OFFSET = Miz3_inline.prove
 (`!f m p. product(m+p..n+p) f = product(m..n) (\i. f(i + p))`,
  ("@binding:Library/products.ml:714:4:PRODUCT_OFFSET:0", {miz|parameter n be num;
forall f m p. product (m + p..n + p) f = product (m..n) (\i. f (i + p)) by (SIMP_TAC [NUMSEG_OFFSET_IMAGE; PRODUCT_IMAGE; EQ_ADD_RCANCEL; FINITE_NUMSEG] THEN REWRITE_TAC [o_DEF]);
|miz}));;

let PRODUCT_SING = Miz3_inline.prove
 (`!f x. product {x} f = f(x)`,
  ("@binding:Library/products.ml:720:4:PRODUCT_SING:0", {miz|!(f:?179927->real) x. (product {x} f = f x) by SIMP_TAC [PRODUCT_CLAUSES; FINITE_RULES; NOT_IN_EMPTY; REAL_MUL_RID];
|miz}));;

let PRODUCT_SING_NUMSEG = Miz3_inline.prove
 (`!f n. product(n..n) f = f(n)`,
  ("@binding:Library/products.ml:724:4:PRODUCT_SING_NUMSEG:0", {miz|forall f n. product (n..n) f = f n by REWRITE_TAC [NUMSEG_SING; PRODUCT_SING];
|miz}));;

let PRODUCT_CLAUSES_NUMSEG = Miz3_inline.prove
 (`(!m. product(m..0) f = if m = 0 then f(0) else &1) /\
   (!m n. product(m..SUC n) f = if m <= SUC n then product(m..n) f * f(SUC n)
                                else product(m..n) f)`,
  ("@binding:Library/products.ml:728:4:PRODUCT_CLAUSES_NUMSEG:0", {miz|parameter f be num->real;
(!m. product (m..0) f = (if m = 0 then f 0 else (real_of_num 1))) /\
(!m n.
     product (m..SUC n) f =
     (if m <= SUC n
      then real_mul (product (m..n) f) (f (SUC n))
      else product (m..n) f)) [1]
proof
  !m.
      product (if m = 0 then {0} else {}) f =
      (if m = 0 then f 0 else (real_of_num 1)) [2]
  proof
    let m be num;
    m = 0 ==> product {0} f = (if T then f 0 else (real_of_num 1)) [3]
    proof
      assume m = 0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [PRODUCT_SING; PRODUCT_CLAUSES; FINITE_NUMSEG; IN_NUMSEG]),4;
    ~(m = 0) ==> product {} f = (if F then f 0 else (real_of_num 1)) [5]
    proof
      assume ~(m = 0) [6];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [PRODUCT_SING; PRODUCT_CLAUSES; FINITE_NUMSEG; IN_NUMSEG]),6;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,5;
  !m n.
      product (if m <= SUC n then SUC n INSERT (m..n) else m..n) f =
      (if m <= SUC n
       then real_mul (product (m..n) f) (f (SUC n))
       else product (m..n) f) [7]
  proof
    let m n be num;
    m <= SUC n
    ==> product (SUC n INSERT (m..n)) f =
    (if T then real_mul (product (m..n) f) (f (SUC n)) else product (m..n) f) [8]
    proof
      assume m <= SUC n [9];
      (if SUC n <= n
       then product (m..n) f
       else real_mul (f (SUC n)) (product (m..n) f)) =
      real_mul (product (m..n) f) (f (SUC n)) [10]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [ARITH_RULE (parse_term "~(SUC n <= n)"); REAL_MUL_AC]),9;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [PRODUCT_SING; PRODUCT_CLAUSES; FINITE_NUMSEG; IN_NUMSEG]),9,10;
    ~(m <= SUC n)
    ==> product (m..n) f =
    (if F then real_mul (product (m..n) f) (f (SUC n)) else product (m..n) f) [11]
    proof
      assume ~(m <= SUC n) [12];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [PRODUCT_SING; PRODUCT_CLAUSES; FINITE_NUMSEG; IN_NUMSEG]),12;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),8,11;
  (!m.
       product (if m = 0 then {0} else {}) f =
       (if m = 0 then f 0 else (real_of_num 1))) /\
  (!m n.
       product (if m <= SUC n then SUC n INSERT (m..n) else m..n) f =
       (if m <= SUC n
        then real_mul (product (m..n) f) (f (SUC n))
        else product (m..n) f)) [13]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NUMSEG_CLAUSES]),13;
|miz}));;

let PRODUCT_EQ = Miz3_inline.prove
 (`!f g s. (!x. x IN s ==> (f x = g x)) ==> product s f = product s g`,
  ("@binding:Library/products.ml:737:4:PRODUCT_EQ:0", {miz|!(f:?180045->real) g s. ((forall x. x IN s ==> f x = g x) ==> product s f = product s g)
proof
  monoidal (*) [sufficient2] by REWRITE_TAC [MONOIDAL_REAL_MUL];
  forall f g s.
      (forall (x :?180045).
           (x :?180045) IN s ==> f (x :?180045) = g (x :?180045))
      ==> iterate (*) s f = iterate (*) s g [sufficient] by MATCH_MP_TAC ITERATE_EQ, sufficient2;
qed by REWRITE_TAC [product], sufficient;
|miz}));;

let PRODUCT_EQ_NUMSEG = Miz3_inline.prove
 (`!f g m n. (!i. m <= i /\ i <= n ==> (f(i) = g(i)))
             ==> (product(m..n) f = product(m..n) g)`,
  ("@binding:Library/products.ml:742:4:PRODUCT_EQ_NUMSEG:0", {miz|forall f g m n.
    (forall i. m <= i /\ i <= n ==> f i = g i)
    ==> product (m..n) f = product (m..n) g by MESON_TAC [PRODUCT_EQ; FINITE_NUMSEG; IN_NUMSEG];
|miz}));;

let PRODUCT_EQ_0 = Miz3_inline.prove
 (`!f s. FINITE s ==> (product s f = &0 <=> ?x. x IN s /\ f(x) = &0)`,
  ("@binding:Library/products.ml:747:4:PRODUCT_EQ_0:0", {miz|!(f:?180141->real) s. (FINITE s ==> (product s f = &0 <=> (exists x. x IN s /\ f x = &0)))
proof
  let f be ?180141->real;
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
  ("@binding:Library/products.ml:754:4:PRODUCT_EQ_0_NUMSEG:0", {miz|forall f m n.
    product (m..n) f = &0 <=> (exists x. m <= x /\ x <= n /\ f x = &0) by SIMP_TAC [PRODUCT_EQ_0; FINITE_NUMSEG; IN_NUMSEG; GSYM CONJ_ASSOC];
|miz}));;

let PRODUCT_RESTRICT = Miz3_inline.prove
 (`!f s. FINITE s
         ==> product s (\i. if i IN s then f i else &1) = product s f`,
  ("@binding:Library/products.ml:758:4:PRODUCT_RESTRICT:0", {miz|!(f:?180217->real) s. (FINITE s ==> product s (\i. if i IN s then f i else &1) = product s f)
proof
  let f be ?180217->real;
  let s be ?180217->bool;
  assume FINITE s [hyp];
  forall x. x IN s ==> (\i. if i IN s then f i else &1) x = f x [sufficient] by ASM_SIMP_TAC [];
qed by MATCH_MP_TAC PRODUCT_EQ, sufficient;
|miz}));;

let PRODUCT_RESTRICT_SET = Miz3_inline.prove
 (`!P s f. product {i:A | i IN s /\ P i} f =
           product s (\i. if P i then f i else &1)`,
  ("@binding:Library/products.ml:763:4:PRODUCT_RESTRICT_SET:0", {miz|!(P:A->bool) s f. (product {i | i IN s /\ P i} f = product s (\i. if P i then f i else &1))
proof
  monoidal (*) [sufficient2] by REWRITE_TAC [MONOIDAL_REAL_MUL];
  forall P s f.
      iterate (*) {(i :A) | (i :A) IN s /\ P (i :A)} f =
      iterate (*) s (\(i :A). if P i then f i else neutral (*)) [sufficient] by MATCH_MP_TAC ITERATE_RESTRICT_SET, sufficient2;
qed by REWRITE_TAC [product; GSYM NEUTRAL_REAL_MUL], sufficient;
|miz}));;

let PRODUCT_LE = Miz3_inline.prove
 (`!f s. FINITE s /\ (!x. x IN s ==> &0 <= f(x) /\ f(x) <= g(x))
         ==> product s f <= product s g`,
  ("@binding:Library/products.ml:769:4:PRODUCT_LE:0", {miz|parameter g be ?180309->real;
forall f s.
    FINITE s /\ (forall x. x IN s ==> &0 <= f x /\ f x <= g x)
    ==> product s f <= product s g
proof
  let f be ?180309->real;
  ((forall x. x IN {} ==> &0 <= f x /\ f x <= g x)
   ==> product {} f <= product {} g) /\
  (forall x s.
       ((forall x. x IN s ==> &0 <= f x /\ f x <= g x)
        ==> product s f <= product s g) /\
       ~(x IN s) /\
       FINITE s
       ==> (forall x'. x' IN x INSERT s ==> &0 <= f x' /\ f x' <= g x')
       ==> product (x INSERT s) f <= product (x INSERT s) g) [sufficient2] by (SIMP_TAC [IN_INSERT; PRODUCT_CLAUSES; NOT_IN_EMPTY; REAL_LE_REFL] THEN MESON_TAC [REAL_LE_MUL2; PRODUCT_POS_LE]);
  forall s.
      FINITE s
      ==> (forall x. x IN s ==> &0 <= f x /\ f x <= g x)
      ==> product s f <= product s g [sufficient] by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let PRODUCT_LE_NUMSEG = Miz3_inline.prove
 (`!f m n. (!i. m <= i /\ i <= n ==> &0 <= f(i) /\ f(i) <= g(i))
           ==> product(m..n) f <= product(m..n) g`,
  ("@binding:Library/products.ml:777:4:PRODUCT_LE_NUMSEG:0", {miz|parameter g be num->real;
forall f m n.
    (forall i. m <= i /\ i <= n ==> &0 <= f i /\ f i <= g i)
    ==> product (m..n) f <= product (m..n) g by SIMP_TAC [PRODUCT_LE; FINITE_NUMSEG; IN_NUMSEG];
|miz}));;

let PRODUCT_EQ_1 = Miz3_inline.prove
 (`!f s. (!x:A. x IN s ==> (f(x) = &1)) ==> (product s f = &1)`,
  ("@binding:Library/products.ml:782:4:PRODUCT_EQ_1:0", {miz|forall f s. (!(x :A). x IN s ==> f x = &1) ==> product s f = &1 by (REWRITE_TAC [product; GSYM NEUTRAL_REAL_MUL] THEN SIMP_TAC [ITERATE_EQ_NEUTRAL; MONOIDAL_REAL_MUL]);
|miz}));;

let PRODUCT_EQ_1_NUMSEG = Miz3_inline.prove
 (`!f m n. (!i. m <= i /\ i <= n ==> (f(i) = &1)) ==> (product(m..n) f = &1)`,
  ("@binding:Library/products.ml:787:4:PRODUCT_EQ_1_NUMSEG:0", {miz|forall f m n.
    (forall i. m <= i /\ i <= n ==> f i = &1) ==> product (m..n) f = &1 by SIMP_TAC [PRODUCT_EQ_1; IN_NUMSEG];
|miz}));;

let PRODUCT_MUL_GEN = Miz3_inline.prove
 (`!f g s.
       FINITE {x | x IN s /\ ~(f x = &1)} /\ FINITE {x | x IN s /\ ~(g x = &1)}
       ==> product s (\x. f x * g x) = product s f * product s g`,
  ("@binding:Library/products.ml:791:4:PRODUCT_MUL_GEN:0", {miz|!(f:?180534->real) g s. (FINITE {x | x IN s /\ ~(f x = &1)} /\
FINITE {x | x IN s /\ ~(g x = &1)}
==> product s (\x. f x * g x) = product s f * product s g)
proof
  monoidal (*) [sufficient2] by ACCEPT_TAC MONOIDAL_REAL_MUL;
  forall (f :?180534->real) g s.
      FINITE (support (*) (f :?180534->real) s) /\
      FINITE (support (*) g s)
      ==> iterate (*) s (\x. (f :?180534->real) x * g x) =
          iterate (*) s (f :?180534->real) * iterate (*) s g [sufficient] by MATCH_MP_TAC ITERATE_OP_GEN, sufficient2;
qed by REWRITE_TAC [GSYM NEUTRAL_REAL_MUL; GSYM support; product], sufficient;
|miz}));;

let PRODUCT_MUL = Miz3_inline.prove
 (`!f g s. FINITE s ==> product s (\x. f x * g x) = product s f * product s g`,
  ("@binding:Library/products.ml:798:4:PRODUCT_MUL:0", {miz|!(f:?180573->real) g s. (FINITE s ==> product s (\x. f x * g x) = product s f * product s g)
proof
  let f be ?180573->real;
  let g be ?180573->real;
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
  ("@binding:Library/products.ml:803:4:PRODUCT_MUL_NUMSEG:0", {miz|forall f g m n.
    product (m..n) (\x. f x * g x) =
    product (m..n) f * product (m..n) g by SIMP_TAC [PRODUCT_MUL; FINITE_NUMSEG];
|miz}));;

let PRODUCT_CONST = Miz3_inline.prove
 (`!c s. FINITE s ==> product s (\x. c) = c pow (CARD s)`,
  ("@binding:Library/products.ml:808:4:PRODUCT_CONST:0", {miz|!c (s:?180648->bool). (FINITE s ==> product s (\x. c) = c pow CARD s)
proof
  let c be real;
  (product :(?180648->bool)->(?180648->real)->real) ({} :?180648->bool)
  (\x. c) =
  c pow CARD ({} :?180648->bool) /\
  (forall x s.
       (product :(?180648->bool)->(?180648->real)->real) s (\x. c) =
       c pow CARD s /\
       ~(x IN s) /\
       FINITE s
       ==> (product :(?180648->bool)->(?180648->real)->real) (x INSERT s)
           (\x. c) =
           c pow CARD (x INSERT s)) [sufficient] by SIMP_TAC [PRODUCT_CLAUSES; CARD_CLAUSES; real_pow];
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let PRODUCT_CONST_NUMSEG = Miz3_inline.prove
 (`!c m n. product (m..n) (\x. c) = c pow ((n + 1) - m)`,
  ("@binding:Library/products.ml:813:4:PRODUCT_CONST_NUMSEG:0", {miz|forall c m n. product (m..n) (\x. c) = c pow ((n + 1) - m) by SIMP_TAC [PRODUCT_CONST; CARD_NUMSEG; FINITE_NUMSEG];
|miz}));;

let PRODUCT_CONST_NUMSEG_1 = Miz3_inline.prove
 (`!c n. product(1..n) (\x. c) = c pow n`,
  ("@binding:Library/products.ml:817:4:PRODUCT_CONST_NUMSEG_1:0", {miz|forall c n. product (1..n) (\x. c) = c pow n by SIMP_TAC [PRODUCT_CONST; CARD_NUMSEG_1; FINITE_NUMSEG];
|miz}));;

let PRODUCT_NEG = Miz3_inline.prove
 (`!f s:A->bool.
     FINITE s ==> product s (\i. --(f i)) = --(&1) pow (CARD s) * product s f`,
  ("@binding:Library/products.ml:821:4:PRODUCT_NEG:0", {miz|!(f:A->real) s. (FINITE s ==> product s (\i. --f i) = -- &1 pow CARD s * product s f) by (SIMP_TAC [GSYM PRODUCT_CONST; GSYM PRODUCT_MUL] THEN REWRITE_TAC [REAL_MUL_LNEG; REAL_MUL_LID]);
|miz}));;

let PRODUCT_NEG_NUMSEG = Miz3_inline.prove
 (`!f m n. product(m..n) (\i. --(f i)) =
           --(&1) pow ((n + 1) - m) * product(m..n) f`,
  ("@binding:Library/products.ml:827:4:PRODUCT_NEG_NUMSEG:0", {miz|forall f m n.
    product (m..n) (\i. --f i) =
    -- &1 pow ((n + 1) - m) * product (m..n) f by SIMP_TAC [PRODUCT_NEG; CARD_NUMSEG; FINITE_NUMSEG];
|miz}));;

let PRODUCT_NEG_NUMSEG_1 = Miz3_inline.prove
 (`!f n. product(1..n) (\i. --(f i)) = --(&1) pow n * product(1..n) f`,
  ("@binding:Library/products.ml:832:4:PRODUCT_NEG_NUMSEG_1:0", {miz|forall f n. product (1..n) (\i. --f i) = -- &1 pow n * product (1..n) f by REWRITE_TAC [PRODUCT_NEG_NUMSEG; ADD_SUB];
|miz}));;

let PRODUCT_INV = Miz3_inline.prove
 (`!f s. FINITE s ==> product s (\x. inv(f x)) = inv(product s f)`,
  ("@binding:Library/products.ml:836:4:PRODUCT_INV:0", {miz|!(f:?180853->real) s. (FINITE s ==> product s (\x. inv (f x)) = inv (product s f))
proof
  let f be ?180853->real;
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
  ("@binding:Library/products.ml:841:4:PRODUCT_DIV:0", {miz|!(f:?180886->real) g s. (FINITE s ==> product s (\x. f x / g x) = product s f / product s g) by SIMP_TAC [real_div; PRODUCT_MUL; PRODUCT_INV];
|miz}));;

let PRODUCT_DIV_NUMSEG = Miz3_inline.prove
 (`!f g m n.
         product(m..n) (\x. f x / g x) = product(m..n) f / product(m..n) g`,
  ("@binding:Library/products.ml:845:4:PRODUCT_DIV_NUMSEG:0", {miz|forall f g m n.
    product (m..n) (\x. f x / g x) =
    product (m..n) f / product (m..n) g by SIMP_TAC [PRODUCT_DIV; FINITE_NUMSEG];
|miz}));;

let PRODUCT_ONE = Miz3_inline.prove
 (`!s. product s (\n. &1) = &1`,
  ("@binding:Library/products.ml:850:4:PRODUCT_ONE:0", {miz|!(s:?180950->bool). (product s (\n. &1) = &1) by SIMP_TAC [PRODUCT_EQ_1];
|miz}));;

let PRODUCT_LE_1 = Miz3_inline.prove
 (`!f s. FINITE s /\ (!x. x IN s ==> &0 <= f x /\ f x <= &1)
         ==> product s f <= &1`,
  ("@binding:Library/products.ml:854:4:PRODUCT_LE_1:0", {miz|!(f:?180990->real) s. (FINITE s /\ (forall x. x IN s ==> &0 <= f x /\ f x <= &1)
==> product s f <= &1)
proof
  let f be ?180990->real;
  forall x s.
      ((forall x. x IN s ==> &0 <= f x /\ f x <= &1)
       ==> product s f <= &1) /\
      ~(x IN s) /\
      FINITE s
      ==> (forall x'. x' = x \/ x' IN s ==> &0 <= f x' /\ f x' <= &1)
      ==> f x * product s f <= &1 [sufficient3]
  proof
    let x be ?180990;
    let s be ?180990->bool;
    assume ((forall x. x IN s ==> &0 <= f x /\ f x <= &1) ==> product s f <= &1) /\
    ~(x IN s) /\
    FINITE s [hyp];
    assume forall x'. x' = x \/ x' IN s ==> &0 <= f x' /\ f x' <= &1 [hyp2];
    &0 <= f x /\ f x <= &1 /\ &0 <= product s f /\ product s f <= &1 [sufficient5] by ASM_SIMP_TAC [PRODUCT_POS_LE], hyp, hyp2;
    f x * product s f <= &1 * &1 [sufficient4] by MATCH_MP_TAC REAL_LE_MUL2, sufficient5;
  qed by GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID], hyp, hyp2, sufficient4;
  ((forall x. x IN {} ==> &0 <= f x /\ f x <= &1) ==> product {} f <= &1) /\
  (forall x s.
       ((forall x. x IN s ==> &0 <= f x /\ f x <= &1)
        ==> product s f <= &1) /\
       ~(x IN s) /\
       FINITE s
       ==> (forall x'. x' IN x INSERT s ==> &0 <= f x' /\ f x' <= &1)
       ==> product (x INSERT s) f <= &1) [sufficient2] by SIMP_TAC [PRODUCT_CLAUSES; REAL_LE_REFL; IN_INSERT], sufficient3;
  forall s.
      FINITE s
      ==> (forall x. x IN s ==> &0 <= f x /\ f x <= &1)
      ==> product s f <= &1 [sufficient] by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let PRODUCT_ABS = Miz3_inline.prove
 (`!f s. FINITE s ==> product s (\x. abs(f x)) = abs(product s f)`,
  ("@binding:Library/products.ml:863:4:PRODUCT_ABS:0", {miz|!(f:?181024->real) s. (FINITE s ==> product s (\x. abs (f x)) = abs (product s f))
proof
  let f be ?181024->real;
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
  ("@binding:Library/products.ml:868:4:PRODUCT_CLOSED:0", {miz|!P (f:A->real) s. (P (&1) /\
(forall x y. P x /\ P y ==> P (x * y)) /\
(forall a. a IN s ==> P (f a))
==> P (product s f))
proof
  let P be real->bool;
  let f be A->real;
  let s be A->bool;
  assume P (&1) /\
  (forall x y. P x /\ P y ==> P (x * y)) /\
  (forall a. a IN s ==> P (f a)) [hyp];
  (forall P.
       P (neutral (*)) /\ (forall x y. P x /\ P y ==> P (x * y))
       ==> (forall f s.
                (!(x :A). x IN s /\ ~(f x = neutral (*)) ==> P (f x))
                ==> P (iterate (*) s f)))
  ==> P (product s f) [sufficient] by (DISCH_THEN ((o) MP_TAC (SPEC `P:real->bool`)) THEN ASM_SIMP_TAC [NEUTRAL_REAL_MUL; GSYM product]), hyp;
qed by MP_TAC (MATCH_MP ITERATE_CLOSED MONOIDAL_REAL_MUL), hyp, sufficient;
|miz}));;

let PRODUCT_RELATED = Miz3_inline.prove
 (`!R (f:A->real) g s.
        R (&1) (&1) /\
        (!m n m' n'. R m n /\ R m' n' ==> R (m * m') (n * n')) /\
        FINITE s /\ (!i. i IN s ==> R (f i) (g i))
        ==> R (product s f) (product s g)`,
  ("@binding:Library/products.ml:876:4:PRODUCT_RELATED:0", {miz|!R (f:A->real) g s. (R (&1) (&1) /\
(forall m n m' n'. R m n /\ R m' n' ==> R (m * m') (n * n')) /\
FINITE s /\
(forall i. i IN s ==> R (f i) (g i))
==> R (product s f) (product s g))
proof
  forall R.
      R (&1) (&1)
      ==> (forall m n.
               R m n ==> (forall m' n'. R m' n' ==> R (m * m') (n * n')))
      ==> (forall f g (s :A->bool).
               FINITE (s :A->bool)
               ==> (forall i. i IN (s :A->bool) ==> R (f i) (g i))
               ==> R (product (s :A->bool) f) (product (s :A->bool) g)) [sufficient]
  proof
    let R be real->real->bool;
    assume R (&1) (&1) [hyp];
    assume forall m n. R m n ==> (forall m' n'. R m' n' ==> R (m * m') (n * n')) [hyp2];
    (R (neutral (*)) (neutral (*)) /\
     (forall x1 y1 x2 y2. R x1 x2 /\ R y1 y2 ==> R (x1 * y1) (x2 * y2))
     ==> (forall f g (s :A->bool).
              FINITE (s :A->bool) /\
              (forall x. x IN (s :A->bool) ==> R (f x) (g x))
              ==> R (iterate (*) (s :A->bool) f)
                  (iterate (*) (s :A->bool) g)))
    ==> (forall f g (s :A->bool).
             FINITE (s :A->bool)
             ==> (forall i. i IN (s :A->bool) ==> R (f i) (g i))
             ==> R (product (s :A->bool) f) (product (s :A->bool) g)) [sufficient2] by (ASM_REWRITE_TAC [GSYM product; NEUTRAL_REAL_MUL] THEN ASM_MESON_TAC []), hyp, hyp2;
  qed by MP_TAC
    (ISPEC `R:real->real->bool`
       (MATCH_MP ITERATE_RELATED MONOIDAL_REAL_MUL)), hyp, hyp2, sufficient2;
qed by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let PRODUCT_CLOSED_NONEMPTY = Miz3_inline.prove
 (`!P f:A->real s.
        FINITE s /\ ~(s = {}) /\
        (!x y. P x /\ P y ==> P(x * y)) /\ (!a. a IN s ==> P(f a))
        ==> P(product s f)`,
  ("@binding:Library/products.ml:888:4:PRODUCT_CLOSED_NONEMPTY:0", {miz|!P (f:A->real) s. (FINITE s /\
~(s = {}) /\
(forall x y. P x /\ P y ==> P (x * y)) /\
(forall a. a IN s ==> P (f a))
==> P (product s f))
proof
  let P be real->bool;
  let f be A->real;
  let s be A->bool;
  assume FINITE s /\
  ~(s = {}) /\
  (forall x y. P x /\ P y ==> P (x * y)) /\
  (forall a. a IN s ==> P (f a)) [hyp];
  (forall P.
       (forall x y. P x /\ P y ==> P (x * y))
       ==> (forall f (s :A->bool).
                FINITE (s :A->bool) /\
                ~((s :A->bool) = {}) /\
                (forall x. x IN (s :A->bool) ==> P (f x))
                ==> P (iterate (*) (s :A->bool) f)))
  ==> P (product (s :A->bool) f) [sufficient] by (DISCH_THEN ((o) MP_TAC (SPEC `P:real->bool`)) THEN ASM_SIMP_TAC [NEUTRAL_REAL_MUL; GSYM product]), hyp;
qed by MP_TAC (MATCH_MP ITERATE_CLOSED_NONEMPTY MONOIDAL_REAL_MUL), hyp, sufficient;
|miz}));;

let PRODUCT_RELATED_NONEMPTY = Miz3_inline.prove
 (`!R (f:A->real) g s.
        (!m n m' n'. R m n /\ R m' n' ==> R (m * m') (n * n')) /\
        FINITE s /\ ~(s = {}) /\ (!i. i IN s ==> R (f i) (g i))
        ==> R (product s f) (product s g)`,
  ("@binding:Library/products.ml:898:4:PRODUCT_RELATED_NONEMPTY:0", {miz|!R (f:A->real) g s. ((forall m n m' n'. R m n /\ R m' n' ==> R (m * m') (n * n')) /\
FINITE s /\
~(s = {}) /\
(forall i. i IN s ==> R (f i) (g i))
==> R (product s f) (product s g))
proof
  forall R.
      (forall m n.
           R m n ==> (forall m' n'. R m' n' ==> R (m * m') (n * n')))
      ==> (forall f g (s :A->bool).
               FINITE (s :A->bool)
               ==> ~((s :A->bool) = {})
               ==> (forall i. i IN (s :A->bool) ==> R (f i) (g i))
               ==> R (product (s :A->bool) f) (product (s :A->bool) g)) [sufficient]
  proof
    let R be real->real->bool;
    assume forall m n. R m n ==> (forall m' n'. R m' n' ==> R (m * m') (n * n')) [hyp];
    ((forall x1 y1 x2 y2. R x1 x2 /\ R y1 y2 ==> R (x1 * y1) (x2 * y2))
     ==> (forall f g (s :A->bool).
              FINITE (s :A->bool) /\
              ~((s :A->bool) = {}) /\
              (forall x. x IN (s :A->bool) ==> R (f x) (g x))
              ==> R (iterate (*) (s :A->bool) f)
                  (iterate (*) (s :A->bool) g)))
    ==> (forall f g (s :A->bool).
             FINITE (s :A->bool)
             ==> ~((s :A->bool) = {})
             ==> (forall i. i IN (s :A->bool) ==> R (f i) (g i))
             ==> R (product (s :A->bool) f) (product (s :A->bool) g)) [sufficient2] by (ASM_REWRITE_TAC [GSYM product; NEUTRAL_REAL_MUL] THEN ASM_MESON_TAC []), hyp;
  qed by MP_TAC
    (ISPEC `R:real->real->bool`
       (MATCH_MP ITERATE_RELATED_NONEMPTY MONOIDAL_REAL_MUL)), hyp, sufficient2;
qed by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let PRODUCT_CLAUSES_LEFT = Miz3_inline.prove
 (`!f m n. m <= n ==> product(m..n) f = f(m) * product(m+1..n) f`,
  ("@binding:Library/products.ml:909:4:PRODUCT_CLAUSES_LEFT:0", {miz|forall f m n. m <= n ==> product (m..n) f = f m * product (m + 1..n) f by (SIMP_TAC [GSYM NUMSEG_LREC; PRODUCT_CLAUSES; FINITE_NUMSEG; IN_NUMSEG] THEN ARITH_TAC);
|miz}));;

let PRODUCT_CLAUSES_RIGHT = Miz3_inline.prove
 (`!f m n. 0 < n /\ m <= n ==> product(m..n) f = product(m..n-1) f * f(n)`,
  ("@binding:Library/products.ml:914:4:PRODUCT_CLAUSES_RIGHT:0", {miz|forall f m n.
    0 < n /\ m <= n ==> product (m..n) f = product (m..n - 1) f * f n
proof
  let f be num->real;
  let m be num;
  0 < 0 /\ m <= 0 ==> product (m..0) f = product (m..0 - 1) f * f 0 [base] by SIMP_TAC [LT_REFL; PRODUCT_CLAUSES_NUMSEG; SUC_SUB1];
  now [step]
    let n be num;
    thus 0 < SUC n /\ m <= SUC n
    ==> product (m..SUC n) f = product (m..SUC n - 1) f * f (SUC n) by SIMP_TAC [LT_REFL; PRODUCT_CLAUSES_NUMSEG; SUC_SUB1];
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let REAL_OF_NUM_NPRODUCT = Miz3_inline.prove
 (`!f:A->num s. FINITE s ==> &(nproduct s f) = product s (\x. &(f x))`,
  ("@binding:Library/products.ml:919:4:REAL_OF_NUM_NPRODUCT:0", {miz|!(f:A->num) s. (FINITE s ==> &(nproduct s f) = product s (\x. &(f x)))
proof
  let f be A->num;
  &(nproduct {} f) = product {} (\x. &(f x)) /\
  (forall x s.
       &(nproduct s f) = product s (\x. &(f x)) /\ ~(x IN s) /\ FINITE s
       ==> &(nproduct (x INSERT s) f) = product (x INSERT s) (\x. &(f x))) [sufficient] by SIMP_TAC [PRODUCT_CLAUSES; NPRODUCT_CLAUSES; GSYM REAL_OF_NUM_MUL];
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let PRODUCT_SUPERSET = Miz3_inline.prove
 (`!f:A->real u v.
        u SUBSET v /\ (!x. x IN v /\ ~(x IN u) ==> f(x) = &1)
        ==> product v f = product u f`,
  ("@binding:Library/products.ml:924:4:PRODUCT_SUPERSET:0", {miz|!(f:A->real) u v. (u SUBSET v /\ (forall x. x IN v /\ ~(x IN u) ==> f x = &1)
==> product v f = product u f) by SIMP_TAC
  [product; GSYM NEUTRAL_REAL_MUL; ITERATE_SUPERSET; MONOIDAL_REAL_MUL];
|miz}));;

let PRODUCT_UNIV = Miz3_inline.prove
 (`!f:A->real s.
        support ( * ) f (:A) SUBSET s ==> product s f = product (:A) f`,
  ("@binding:Library/products.ml:931:4:PRODUCT_UNIV:0", {miz|!f s. (support (*) f (:A) SUBSET s ==> product s f = product (:A) f)
proof
  monoidal (*) [sufficient2] by REWRITE_TAC [MONOIDAL_REAL_MUL];
  forall f s.
      support (*) f (:A) SUBSET s
      ==> iterate (*) s f = iterate (*) (:A) f [sufficient] by MATCH_MP_TAC ITERATE_UNIV, sufficient2;
qed by REWRITE_TAC [product], sufficient;
|miz}));;

let PRODUCT_PAIR = Miz3_inline.prove
 (`!f m n. product(2*m..2*n+1) f = product(m..n) (\i. f(2*i) * f(2*i+1))`,
  ("@binding:Library/products.ml:937:4:PRODUCT_PAIR:0", {miz|forall f m n.
    product (2 * m..2 * n + 1) f =
    product (m..n) (\i. f (2 * i) * f (2 * i + 1)) by (MP_TAC (MATCH_MP ITERATE_PAIR MONOIDAL_REAL_MUL) THEN REWRITE_TAC [product; NEUTRAL_REAL_MUL]);
|miz}));;

let PRODUCT_REFLECT = Miz3_inline.prove
 (`!x m n. product(m..n) x =
           if n < m then &1 else product(0..n-m) (\i. x(n - i))`,
  ("@binding:Library/products.ml:942:4:PRODUCT_REFLECT:0", {miz|forall x m n.
    product (m..n) x =
    (if n < m then &1 else product (0..n - m) (\i. x (n - i)))
proof
  let x be num->real;
  let m n be num;
  iterate (*) (m..n) x =
  (if n < m then &1 else iterate (*) (0..n - m) (\i. x (n - i))) [sufficient] by (GEN_REWRITE_TAC LAND_CONV [MATCH_MP ITERATE_REFLECT MONOIDAL_REAL_MUL] THEN REWRITE_TAC [NEUTRAL_REAL_MUL]);
qed by REWRITE_TAC [product], sufficient;
|miz}));;

let PRODUCT_DELETE = Miz3_inline.prove
 (`!f s a. FINITE s /\ a IN s ==> f(a) * product(s DELETE a) f = product s f`,
  ("@binding:Library/products.ml:949:4:PRODUCT_DELETE:0", {miz|!(f:?181635->real) s a. (FINITE s /\ a IN s ==> f a * product (s DELETE a) f = product s f) by SIMP_TAC [product; ITERATE_DELETE; MONOIDAL_REAL_MUL];
|miz}));;

let PRODUCT_DELTA = Miz3_inline.prove
 (`!s a. product s (\x. if x = a then b else &1) =
         (if a IN s then b else &1)`,
  ("@binding:Library/products.ml:953:4:PRODUCT_DELTA:0", {miz|parameter b be real;
!(s:?181676->bool) a. (product s (\x. if x = a then b else &1) = (if a IN s then b else &1)) by (REWRITE_TAC [product; GSYM NEUTRAL_REAL_MUL] THEN SIMP_TAC [ITERATE_DELTA; MONOIDAL_REAL_MUL]);
|miz}));;

let REAL_POW_NSUM = Miz3_inline.prove
 (`!x n s:A->bool.
        FINITE s ==> x pow (nsum s n) = product s (\i. x pow n i)`,
  ("@binding:Library/products.ml:959:4:REAL_POW_NSUM:0", {miz|!x (n:A->num) s. (FINITE s ==> x pow nsum s n = product s (\i. x pow n i))
proof
  let x be real;
  let n be A->num;
  x pow nsum {} n = product {} (\i. x pow n i) /\
  (forall x' s.
       x pow nsum s n = product s (\i. x pow n i) /\
       ~(x' IN s) /\
       FINITE s
       ==> x pow nsum (x' INSERT s) n =
           product (x' INSERT s) (\i. x pow n i)) [sufficient] by SIMP_TAC [NSUM_CLAUSES; PRODUCT_CLAUSES; real_pow; REAL_POW_ADD];
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let POLYNOMIAL_FUNCTION_PRODUCT = Miz3_inline.prove
 (`!s:A->bool p.
        FINITE s /\ (!i. i IN s ==> polynomial_function(\x. p x i))
        ==> polynomial_function (\x. product s (p x))`,
  ("@binding:Library/products.ml:965:4:POLYNOMIAL_FUNCTION_PRODUCT:0", {miz|!(s:A->bool) p. (FINITE s /\ (forall i. i IN s ==> polynomial_function (\x. p x i))
==> polynomial_function (\x. product s (p x)))
proof
  (forall p.
       (!(i :A). i IN {} ==> polynomial_function (\x. p x i))
       ==> polynomial_function (\x. product {} (p x))) /\
  (forall x s.
       (forall p.
            (!(i :A). i IN s ==> polynomial_function (\x. p x i))
            ==> polynomial_function (\x. product s (p x))) /\
       ~(x IN s) /\
       FINITE s
       ==> (forall p.
                (!(i :A).
                 i IN x INSERT s ==> polynomial_function (\x. p x i))
                ==> polynomial_function
                    (\x'. product (x INSERT s) (p x')))) [sufficient2] by SIMP_TAC [PRODUCT_CLAUSES; POLYNOMIAL_FUNCTION_CONST; FORALL_IN_INSERT; POLYNOMIAL_FUNCTION_MUL];
  (!(s :A->bool).
   FINITE s
   ==> (forall p.
            (forall i. i IN s ==> polynomial_function (\x. p x i))
            ==> polynomial_function (\x. product s (p x)))) [sufficient] by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let th = Miz3_inline.prove
   (`(!f g s.   (!x. x IN s ==> f(x) = g(x))
                ==> product s (\i. f(i)) = product s g) /\
     (!f g a b. (!i. a <= i /\ i <= b ==> f(i) = g(i))
                ==> product(a..b) (\i. f(i)) = product(a..b) g) /\
     (!f g p.   (!x. p x ==> f x = g x)
                ==> product {y | p y} (\i. f(i)) = product {y | p y} g)`,
    ("@binding:Library/products.ml:974:9:__miz3_local_39634:0", {miz|(forall f g s.
     (forall (x :?181790).
          (x :?181790) IN s ==> f (x :?181790) = g (x :?181790))
     ==> product s (\i. f i) = product s g) /\
(forall f g a b.
     (forall i. a <= i /\ i <= b ==> f i = g i)
     ==> product (a..b) (\i. f i) = product (a..b) g) /\
(forall f g (p :?181908->bool).
     (forall x. (p :?181908->bool) x ==> f x = g x)
     ==> product {y | (p :?181908->bool) y} (\i. f i) =
         product {y | (p :?181908->bool) y} g)
proof
  now [branch]
    let f g be ?181790->real;
    let s be ?181790->bool;
    assume forall x. x IN s ==> f x = g x [hyp];
    thus product s (\i. f i) = product s g
    proof
      forall x. x IN s ==> (\i. f i) x = g x [sufficient] by ASM_SIMP_TAC [IN_ELIM_THM; IN_NUMSEG], hyp;
    qed by MATCH_MP_TAC PRODUCT_EQ, sufficient;
  end;
  now [branch2]
    let f g be num->real;
    let a b be num;
    assume forall i. a <= i /\ i <= b ==> f i = g i [hyp2];
    thus product (a..b) (\i. f i) = product (a..b) g
    proof
      forall x. x IN a..b ==> (\i. f i) x = g x [sufficient2] by ASM_SIMP_TAC [IN_ELIM_THM; IN_NUMSEG], hyp2;
    qed by MATCH_MP_TAC PRODUCT_EQ, sufficient2;
  end;
  now [branch3]
    let f g be ?181908->real;
    let p be ?181908->bool;
    assume forall x. p x ==> f x = g x [hyp3];
    thus product {y | p y} (\i. f i) = product {y | p y} g
    proof
      forall x. x IN {y | p y} ==> (\i. f i) x = g x [sufficient3] by ASM_SIMP_TAC [IN_ELIM_THM; IN_NUMSEG], hyp3;
    qed by MATCH_MP_TAC PRODUCT_EQ, sufficient3;
  end;
qed by REPEAT STRIP_TAC, branch, branch2, branch3;
|miz})) in
    extend_basic_congs (map SPEC_ALL (CONJUNCTS th));;

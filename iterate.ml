(* ========================================================================= *)
(* Generic iterated operations and special cases of sums over N and R.       *)
(*                                                                           *)
(*              (c) Copyright, John Harrison 1998-2007                       *)
(*              (c) Copyright, Lars Schewe 2007                              *)
(* ========================================================================= *)

needs "sets.ml";;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A natural notation for segments of the naturals.                          *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("..",(15,"right"));;

let numseg = new_definition
  `m..n = {x:num | m <= x /\ x <= n}`;;

let FINITE_NUMSEG = Miz3_inline.prove
 (`!m n. FINITE(m..n)`,
  ("@binding:iterate.ml:21:4:FINITE_NUMSEG:0", {miz|forall m n. FINITE (m..n)
proof
  let m n be num;
  exists t. FINITE t /\ m..n SUBSET t [sufficient]
  proof
    take {x | x <= n};
  qed by (REWRITE_TAC [FINITE_NUMSEG_LE] THEN SIMP_TAC [SUBSET; IN_ELIM_THM; numseg]);
qed by MATCH_MP_TAC FINITE_SUBSET, sufficient;
|miz}));;

let NUMSEG_COMBINE_R = Miz3_inline.prove
 (`!m p n. m <= p + 1 /\ p <= n ==> ((m..p) UNION ((p+1)..n) = m..n)`,
  ("@binding:iterate.ml:27:4:NUMSEG_COMBINE_R:0", {miz|forall m p n. m <= p + 1 /\ p <= n ==> (m..p) UNION (p + 1..n) = m..n by (REWRITE_TAC [EXTENSION; IN_UNION; numseg; IN_ELIM_THM] THEN ARITH_TAC);
|miz}));;

let NUMSEG_COMBINE_L = Miz3_inline.prove
 (`!m p n. m <= p /\ p <= n + 1 ==> ((m..(p-1)) UNION (p..n) = m..n)`,
  ("@binding:iterate.ml:31:4:NUMSEG_COMBINE_L:0", {miz|forall m p n. m <= p /\ p <= n + 1 ==> (m..p - 1) UNION (p..n) = m..n by (REWRITE_TAC [EXTENSION; IN_UNION; numseg; IN_ELIM_THM] THEN ARITH_TAC);
|miz}));;

let NUMSEG_LREC = Miz3_inline.prove
 (`!m n. m <= n ==> (m INSERT ((m+1)..n) = m..n)`,
  ("@binding:iterate.ml:35:4:NUMSEG_LREC:0", {miz|forall m n. m <= n ==> m INSERT (m + 1..n) = m..n by (REWRITE_TAC [EXTENSION; IN_INSERT; numseg; IN_ELIM_THM] THEN ARITH_TAC);
|miz}));;

let NUMSEG_RREC = Miz3_inline.prove
 (`!m n. m <= n ==> (n INSERT (m..(n-1)) = m..n)`,
  ("@binding:iterate.ml:39:4:NUMSEG_RREC:0", {miz|forall m n. m <= n ==> n INSERT (m..n - 1) = m..n by (REWRITE_TAC [EXTENSION; IN_INSERT; numseg; IN_ELIM_THM] THEN ARITH_TAC);
|miz}));;

let NUMSEG_REC = Miz3_inline.prove
 (`!m n. m <= SUC n ==> (m..SUC n = (SUC n) INSERT (m..n))`,
  ("@binding:iterate.ml:43:4:NUMSEG_REC:0", {miz|forall m n. m <= SUC n ==> m..SUC n = SUC n INSERT (m..n) by SIMP_TAC [GSYM NUMSEG_RREC; SUC_SUB1];
|miz}));;

let IN_NUMSEG = Miz3_inline.prove
 (`!m n p. p IN (m..n) <=> m <= p /\ p <= n`,
  ("@binding:iterate.ml:47:4:IN_NUMSEG:0", {miz|forall m n p. p IN m..n <=> m <= p /\ p <= n by REWRITE_TAC [numseg; IN_ELIM_THM];
|miz}));;

let IN_NUMSEG_0 = Miz3_inline.prove
 (`!m n. m IN (0..n) <=> m <= n`,
  ("@binding:iterate.ml:51:4:IN_NUMSEG_0:0", {miz|forall m n. m IN 0..n <=> m <= n by REWRITE_TAC [IN_NUMSEG; LE_0];
|miz}));;

let NUMSEG_SING = Miz3_inline.prove
 (`!n. n..n = {n}`,
  ("@binding:iterate.ml:55:4:NUMSEG_SING:0", {miz|forall n. n..n = {n} by (REWRITE_TAC [EXTENSION; IN_SING; IN_NUMSEG] THEN ARITH_TAC);
|miz}));;

let NUMSEG_EMPTY = Miz3_inline.prove
 (`!m n. (m..n = {}) <=> n < m`,
  ("@binding:iterate.ml:59:4:NUMSEG_EMPTY:0", {miz|forall m n. m..n = {} <=> n < m by (REWRITE_TAC [EXTENSION; NOT_IN_EMPTY; IN_NUMSEG] THEN MESON_TAC [NOT_LE; LE_TRANS; LE_REFL]);
|miz}));;

let EMPTY_NUMSEG = Miz3_inline.prove
 (`!m n. n < m ==> m..n = {}`,
  ("@binding:iterate.ml:64:4:EMPTY_NUMSEG:0", {miz|forall m n. n < m ==> m..n = {} by REWRITE_TAC [NUMSEG_EMPTY];
|miz}));;

let FINITE_SUBSET_NUMSEG = Miz3_inline.prove
 (`!s:num->bool. FINITE s <=> ?n. s SUBSET 0..n`,
  ("@binding:iterate.ml:68:4:FINITE_SUBSET_NUMSEG:0", {miz|forall s. FINITE s <=> (exists n. s SUBSET 0..n)
proof
  let s be num->bool;
  FINITE s ==> (exists n. s SUBSET 0..n) [forward]
  proof
    (exists n. forall x. x IN {} ==> x <= n) /\
    (forall x s.
         (exists n. forall x. x IN s ==> x <= n) /\ ~(x IN s) /\ FINITE s
         ==> (exists n. forall x'. x' IN x INSERT s ==> x' <= n)) [sufficient3] by (REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY] THEN MESON_TAC [LE_CASES; LE_REFL; LE_TRANS]);
    forall s. FINITE s ==> (exists n. forall x. x IN s ==> x <= n) [sufficient2] by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient3;
    FINITE s ==> (exists n. forall x. x IN s ==> x <= n) [sufficient] by SPEC_TAC (`s:num->bool`, `s:num->bool`), sufficient2;
  qed by REWRITE_TAC [SUBSET; IN_NUMSEG; LE_0], sufficient;
  (exists n. s SUBSET 0..n) ==> FINITE s [backward] by MESON_TAC [FINITE_SUBSET; FINITE_NUMSEG];
qed by EQ_TAC, forward, backward;
|miz}));;

let CARD_NUMSEG_LEMMA = Miz3_inline.prove
 (`!m d. CARD(m..(m+d)) = d + 1`,
  ("@binding:iterate.ml:78:4:CARD_NUMSEG_LEMMA:0", {miz|forall m d. CARD (m..m + d) = d + 1
proof
  let m be num;
  CARD (m..m + 0) = 0 + 1 [base] by ASM_SIMP_TAC
    [ADD_CLAUSES;
    NUMSEG_REC;
    NUMSEG_SING;
    FINITE_RULES;
    ARITH_RULE `m <= SUC(m + d)`;
    CARD_CLAUSES;
    FINITE_NUMSEG;
    NOT_IN_EMPTY;
    ARITH;
    IN_NUMSEG;
    ARITH_RULE `~(SUC n <= n)`];
  now [step]
    let d be num;
    assume CARD (m..m + d) = d + 1 [hyp];
    thus CARD (m..m + SUC d) = SUC d + 1 by ASM_SIMP_TAC
      [ADD_CLAUSES;
      NUMSEG_REC;
      NUMSEG_SING;
      FINITE_RULES;
      ARITH_RULE `m <= SUC(m + d)`;
      CARD_CLAUSES;
      FINITE_NUMSEG;
      NOT_IN_EMPTY;
      ARITH;
      IN_NUMSEG;
      ARITH_RULE `~(SUC n <= n)`], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let CARD_NUMSEG = Miz3_inline.prove
 (`!m n. CARD(m..n) = (n + 1) - m`,
  ("@binding:iterate.ml:85:4:CARD_NUMSEG:0", {miz|forall m n. CARD (m..n) = (n + 1) - m
proof
  let m n be num;
  n < m ==> CARD (m..n) = (n + 1) - m [first] by ASM_MESON_TAC
    [NUMSEG_EMPTY;
    CARD_CLAUSES;
    ARITH_RULE `n < m ==> ((n + 1) - m = 0)`];
  m <= n ==> CARD (m..n) = (n + 1) - m [second]
  proof
    forall d. n = m + d ==> d + 1 = ((m + d) + 1) - m [sufficient]
    proof
      let d be num;
      assume n = m + d [hyp];
    qed by ARITH_TAC, hyp;
  qed by SIMP_TAC [LE_EXISTS; LEFT_IMP_EXISTS_THM; CARD_NUMSEG_LEMMA], sufficient;
qed by DISJ_CASES_THEN MP_TAC (ARITH_RULE `n:num < m \/ m <= n`), first, second;
|miz}));;

let HAS_SIZE_NUMSEG = Miz3_inline.prove
 (`!m n. (m..n) HAS_SIZE ((n + 1) - m)`,
  ("@binding:iterate.ml:94:4:HAS_SIZE_NUMSEG:0", {miz|forall m n. m..n HAS_SIZE (n + 1) - m by REWRITE_TAC [HAS_SIZE; FINITE_NUMSEG; CARD_NUMSEG];
|miz}));;

let CARD_NUMSEG_1 = Miz3_inline.prove
 (`!n. CARD(1..n) = n`,
  ("@binding:iterate.ml:98:4:CARD_NUMSEG_1:0", {miz|forall n. CARD (1..n) = n by (REWRITE_TAC [CARD_NUMSEG] THEN ARITH_TAC);
|miz}));;

let HAS_SIZE_NUMSEG_1 = Miz3_inline.prove
 (`!n. (1..n) HAS_SIZE n`,
  ("@binding:iterate.ml:102:4:HAS_SIZE_NUMSEG_1:0", {miz|forall n. 1..n HAS_SIZE n by (REWRITE_TAC [CARD_NUMSEG; HAS_SIZE; FINITE_NUMSEG] THEN ARITH_TAC);
|miz}));;

let NUMSEG_CLAUSES = Miz3_inline.prove
 (`(!m. m..0 = if m = 0 then {0} else {}) /\
   (!m n. m..SUC n = if m <= SUC n then (SUC n) INSERT (m..n) else m..n)`,
  ("@binding:iterate.ml:106:4:NUMSEG_CLAUSES:0", {miz|(forall m. m..0 = (if m = 0 then {0} else {})) /\
(forall m n.
     m..SUC n = (if m <= SUC n then SUC n INSERT (m..n) else m..n))
proof
  now [first]
    let m be num;
    thus m..0 = (if m = 0 then {0} else {})
    proof
      cases;
      suppose m = 0 [case_hyp];
        m = 0 ==> (forall x. m <= x /\ x <= 0 <=> x = 0) [sufficient3] by ARITH_TAC;
        forall x. m <= x /\ x <= 0 <=> x = 0 [sufficient2] by MATCH_MP_TAC, sufficient3, case_hyp;
        forall x. x IN m..0 <=> x IN {0} [sufficient] by REWRITE_TAC [IN_NUMSEG; NOT_IN_EMPTY; IN_INSERT], sufficient2;
        m..0 = {0} [reduced] by GEN_REWRITE_TAC I [EXTENSION], case_hyp, sufficient;
      qed by REWRITE_TAC, case_hyp, reduced;
      suppose ~(m = 0) [case_hyp2];
        ~(m = 0) ==> (forall x. ~(m <= x /\ x <= 0)) [sufficient6] by ARITH_TAC;
        forall x. ~(m <= x /\ x <= 0) [sufficient5] by MATCH_MP_TAC, sufficient6, case_hyp2;
        forall x. x IN m..0 <=> x IN {} [sufficient4] by REWRITE_TAC [IN_NUMSEG; NOT_IN_EMPTY; IN_INSERT], sufficient5;
        m..0 = {} [reduced2] by GEN_REWRITE_TAC I [EXTENSION], case_hyp2, sufficient4;
      qed by REWRITE_TAC, case_hyp2, reduced2;
    end;
  end;
  now [second]
    let m n be num;
    thus m..SUC n = (if m <= SUC n then SUC n INSERT (m..n) else m..n)
    proof
      cases;
      suppose m <= SUC n [case_hyp3];
        m <= SUC n
        ==> (forall x. m <= x /\ x <= SUC n <=> x = SUC n \/ m <= x /\ x <= n) [sufficient9] by ARITH_TAC;
        forall x. m <= x /\ x <= SUC n <=> x = SUC n \/ m <= x /\ x <= n [sufficient8] by MATCH_MP_TAC, sufficient9, case_hyp3;
        forall x. x IN m..SUC n <=> x IN SUC n INSERT (m..n) [sufficient7] by REWRITE_TAC [IN_NUMSEG; NOT_IN_EMPTY; IN_INSERT], sufficient8;
        m..SUC n = SUC n INSERT (m..n) [reduced3] by GEN_REWRITE_TAC I [EXTENSION], case_hyp3, sufficient7;
      qed by REWRITE_TAC, case_hyp3, reduced3;
      suppose ~(m <= SUC n) [case_hyp4];
        ~(m <= SUC n) ==> (forall x. m <= x /\ x <= SUC n <=> m <= x /\ x <= n) [sufficient12] by ARITH_TAC;
        forall x. m <= x /\ x <= SUC n <=> m <= x /\ x <= n [sufficient11] by MATCH_MP_TAC, sufficient12, case_hyp4;
        forall x. x IN m..SUC n <=> x IN m..n [sufficient10] by REWRITE_TAC [IN_NUMSEG; NOT_IN_EMPTY; IN_INSERT], sufficient11;
        m..SUC n = m..n [reduced4] by GEN_REWRITE_TAC I [EXTENSION], case_hyp4, sufficient10;
      qed by REWRITE_TAC, case_hyp4, reduced4;
    end;
  end;
qed by REPEAT STRIP_TAC, first, second;
|miz}));;

let FINITE_INDEX_NUMSEG = Miz3_inline.prove
 (`!s:A->bool.
        FINITE s <=>
        ?f. (!i j. i IN 1..CARD s /\ j IN 1..CARD s /\ f i = f j ==> i = j) /\
            s = IMAGE f (1..CARD s)`,
  ("@binding:iterate.ml:114:4:FINITE_INDEX_NUMSEG:0", {miz|!(s:A->bool). (FINITE s <=>
(exists f.
     (forall i j.
          i IN 1..CARD s /\ j IN 1..CARD s /\ f i = f j ==> i = j) /\
     s = IMAGE f (1..CARD s)))
proof
  let s be A->bool;
  now [forward]
    assume FINITE s [hyp];
    thus exists f.
        (forall i j.
             i IN 1..CARD s /\ j IN 1..CARD s /\ f i = f j ==> i = j) /\
        s = IMAGE f (1..CARD s)
    proof
      forall f.
          (exists g.
               (forall x. x IN 1..CARD s ==> f x IN s /\ g (f x) = x) /\
               (forall y. y IN s ==> g y IN 1..CARD s /\ f (g y) = y))
          ==> (forall i j.
                   i IN 1..CARD s /\ j IN 1..CARD s /\ f i = f j ==> i = j) /\
              s = IMAGE f (1..CARD s) [sufficient3] by SET_TAC [], hyp;
      (exists f g.
           (forall x. x IN 1..CARD s ==> f x IN s /\ g (f x) = x) /\
           (forall y. y IN s ==> g y IN 1..CARD s /\ f (g y) = y))
      ==> (exists f.
               (forall i j.
                    i IN 1..CARD s /\ j IN 1..CARD s /\ f i = f j ==> i = j) /\
               s = IMAGE f (1..CARD s)) [sufficient2] by MATCH_MP_TAC MONO_EXISTS, sufficient3;
      (FINITE (1..CARD s) /\ FINITE s /\ CARD (1..CARD s) = CARD s
       ==> (exists f g.
                (forall x. x IN 1..CARD s ==> f x IN s /\ g (f x) = x) /\
                (forall y. y IN s ==> g y IN 1..CARD s /\ f (g y) = y)))
      ==> (exists f.
               (forall i j.
                    i IN 1..CARD s /\ j IN 1..CARD s /\ f i = f j ==> i = j) /\
               s = IMAGE f (1..CARD s)) [sufficient] by ASM_REWRITE_TAC [FINITE_NUMSEG; CARD_NUMSEG_1], hyp, sufficient2;
    qed by MP_TAC
      (ISPECL [`1..CARD(s:A->bool)`; `s:A->bool`]
         CARD_EQ_BIJECTIONS), hyp, sufficient;
  end;
  (exists f.
       (forall i j.
            i IN 1..CARD s /\ j IN 1..CARD s /\ f i = f j ==> i = j) /\
       s = IMAGE f (1..CARD s))
  ==> FINITE s [backward] by MESON_TAC [FINITE_IMAGE; FINITE_NUMSEG];
qed by EQ_TAC, forward, backward;
|miz}));;

let FINITE_INDEX_NUMBERS = Miz3_inline.prove
 (`!s:A->bool.
        FINITE s <=>
        ?k:num->bool f. (!i j. i IN k /\ j IN k /\ f i = f j ==> i = j) /\
                        FINITE k /\ s = IMAGE f k`,
  ("@binding:iterate.ml:126:4:FINITE_INDEX_NUMBERS:0", {miz|!s. (FINITE s <=>
(exists k (f :num->A).
     (forall i j.
          i IN k /\ j IN k /\ (f :num->A) i = (f :num->A) j ==> i = j) /\
     FINITE k /\
     s = IMAGE (f :num->A) k)) by MESON_TAC [FINITE_INDEX_NUMSEG; FINITE_NUMSEG; FINITE_IMAGE];
|miz}));;

let INTER_NUMSEG = Miz3_inline.prove
 (`!m n p q. (m..n) INTER (p..q) = (MAX m p)..(MIN n q)`,
  ("@binding:iterate.ml:133:4:INTER_NUMSEG:0", {miz|forall m n p q. (m..n) INTER (p..q) = MAX m p..MIN n q by (REWRITE_TAC [EXTENSION; IN_INTER; IN_NUMSEG] THEN ARITH_TAC);
|miz}));;

let DISJOINT_NUMSEG = Miz3_inline.prove
 (`!m n p q. DISJOINT (m..n) (p..q) <=> n < p \/ q < m \/ n < m \/ q < p`,
  ("@binding:iterate.ml:137:4:DISJOINT_NUMSEG:0", {miz|forall m n p q.
    DISJOINT (m..n) (p..q) <=> n < p \/ q < m \/ n < m \/ q < p by (REWRITE_TAC [DISJOINT; NUMSEG_EMPTY; INTER_NUMSEG] THEN ARITH_TAC);
|miz}));;

let NUMSEG_ADD_SPLIT = Miz3_inline.prove
 (`!m n p. m <= n + 1 ==> (m..(n+p) = (m..n) UNION (n+1..n+p))`,
  ("@binding:iterate.ml:141:4:NUMSEG_ADD_SPLIT:0", {miz|forall m n p. m <= n + 1 ==> m..n + p = (m..n) UNION (n + 1..n + p) by (REWRITE_TAC [EXTENSION; IN_UNION; IN_NUMSEG] THEN ARITH_TAC);
|miz}));;

let NUMSEG_OFFSET_IMAGE = Miz3_inline.prove
 (`!m n p. (m+p..n+p) = IMAGE (\i. i + p) (m..n)`,
  ("@binding:iterate.ml:145:4:NUMSEG_OFFSET_IMAGE:0", {miz|forall m n p. m + p..n + p = IMAGE (\i. i + p) (m..n)
proof
  forall m n p x.
      m + p <= x /\ x <= n + p <=>
      (exists x'. x = x' + p /\ m <= x' /\ x' <= n) [sufficient]
  proof
    let m n p x be num;
    m + p <= x /\ x <= n + p
    ==> (exists x'. x = x' + p /\ m <= x' /\ x' <= n) [forward] by (DISCH_THEN
      (fun th -> then_ (EXISTS_TAC `x - p:num`) (MP_TAC th)) THEN ARITH_TAC);
    (exists x'. x = x' + p /\ m <= x' /\ x' <= n)
    ==> m + p <= x /\ x <= n + p [backward] by ARITH_TAC;
  qed by EQ_TAC, forward, backward;
qed by REWRITE_TAC [EXTENSION; IN_IMAGE; IN_NUMSEG], sufficient;
|miz}));;

let SUBSET_NUMSEG = Miz3_inline.prove
 (`!m n p q. (m..n) SUBSET (p..q) <=> n < m \/ p <= m /\ n <= q`,
  ("@binding:iterate.ml:152:4:SUBSET_NUMSEG:0", {miz|forall m n p q. m..n SUBSET p..q <=> n < m \/ p <= m /\ n <= q
proof
  let m n p q be num;
  (forall x. m <= x /\ x <= n ==> p <= x /\ x <= q)
  ==> n < m \/ p <= m /\ n <= q [forward] by MESON_TAC [LE_TRANS; NOT_LE; LE_REFL];
  n < m \/ p <= m /\ n <= q
  ==> (forall x. m <= x /\ x <= n ==> p <= x /\ x <= q) [backward] by ARITH_TAC;
  (forall x. m <= x /\ x <= n ==> p <= x /\ x <= q) <=>
  n < m \/ p <= m /\ n <= q [sufficient] by EQ_TAC, forward, backward;
qed by REWRITE_TAC [SUBSET; IN_NUMSEG], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Equivalence with the more ad-hoc comprehension notation.                  *)
(* ------------------------------------------------------------------------- *)

let NUMSEG_LE = Miz3_inline.prove
 (`!n. {x | x <= n} = 0..n`,
  ("@binding:iterate.ml:161:4:NUMSEG_LE:0", {miz|forall n. {x | x <= n} = 0..n by (REWRITE_TAC [EXTENSION; IN_NUMSEG; IN_ELIM_THM] THEN ARITH_TAC);
|miz}));;

let NUMSEG_LT = Miz3_inline.prove
 (`!n. {x | x < n} = if n = 0 then {} else 0..(n-1)`,
  ("@binding:iterate.ml:165:4:NUMSEG_LT:0", {miz|forall n. {x | x < n} = (if n = 0 then {} else 0..n - 1)
proof
  let n be num;
  cases;
  suppose n = 0 [case_hyp];
    {x | x < n} = {} [reduced] by (REWRITE_TAC [EXTENSION; IN_NUMSEG; IN_ELIM_THM; NOT_IN_EMPTY] THEN ASM_ARITH_TAC), case_hyp;
  qed by REWRITE_TAC, case_hyp, reduced;
  suppose ~(n = 0) [case_hyp2];
    {x | x < n} = 0..n - 1 [reduced2] by (REWRITE_TAC [EXTENSION; IN_NUMSEG; IN_ELIM_THM; NOT_IN_EMPTY] THEN ASM_ARITH_TAC), case_hyp2;
  qed by REWRITE_TAC, case_hyp2, reduced2;
end;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Conversion to evaluate m..n for specific numerals.                        *)
(* ------------------------------------------------------------------------- *)

let NUMSEG_CONV =
  let pth_0 = MESON[NUMSEG_EMPTY] `n < m ==> m..n = {}`
  and pth_1 = MESON[NUMSEG_SING] `m..m = {m}`
  and pth_2 = MESON[NUMSEG_LREC; ADD1] `m <= n ==> m..n = m INSERT (SUC m..n)`
  and ns_tm = `(..)` and m_tm = `m:num` and n_tm = `n:num` in
  let rec NUMSEG_CONV tm =
    let nstm,nt = dest_comb tm in
    let nst,mt = dest_comb nstm in
    if nst <> ns_tm then failwith "NUMSEG_CONV" else
    let m = dest_numeral mt and n = dest_numeral nt in
    if n </ m then MP_CONV NUM_LT_CONV (INST [mt,m_tm; nt,n_tm] pth_0)
    else if n =/ m then INST [mt,m_tm] pth_1
    else let th = MP_CONV NUM_LE_CONV (INST [mt,m_tm; nt,n_tm] pth_2) in
         CONV_RULE(funpow 2 RAND_CONV
          (LAND_CONV NUM_SUC_CONV THENC NUMSEG_CONV)) th in
  NUMSEG_CONV;;

(* ------------------------------------------------------------------------- *)
(* Topological sorting of a finite set.                                      *)
(* ------------------------------------------------------------------------- *)

let TOPOLOGICAL_SORT = Miz3_inline.prove
 (`!(<<). (!x y:A. x << y /\ y << x ==> x = y) /\
          (!x y z. x << y /\ y << z ==> x << z)
          ==> !n s. s HAS_SIZE n
                    ==> ?f. s = IMAGE f (1..n) /\
                            (!j k. j IN 1..n /\ k IN 1..n /\ j < k
                                   ==> ~(f k << f j))`,
  ("@binding:iterate.ml:196:4:TOPOLOGICAL_SORT:0", {miz|!(v:A->A->bool). ((forall x y. v x y /\ v y x ==> x = y) /\
(forall x y z. v x y /\ v y z ==> v x z)
==> (forall n s.
         s HAS_SIZE n
         ==> (exists f.
                  s = IMAGE f (1..n) /\
                  (forall j k.
                       j IN 1..n /\ k IN 1..n /\ j < k
                       ==> ~v (f k) (f j)))))
proof
  let << be A->A->bool;
  assume (forall x y. x << y /\ y << x ==> x = y) /\
  (forall x y z. x << y /\ y << z ==> x << z) [hyp];
  forall n s.
      s HAS_SIZE n /\ ~(s = {})
      ==> (exists a. a IN s /\ (forall b. b IN s DELETE a ==> ~(b << a))) [fact]
  proof
    forall s.
        s HAS_SIZE 0 /\ ~(s = {})
        ==> (exists a. a IN s /\ (forall b. b IN s DELETE a ==> ~(b << a))) [base2] by REWRITE_TAC [HAS_SIZE_0; HAS_SIZE_SUC; TAUT `~(a /\ ~a)`];
    now [step2]
      let n be num;
      assume forall s.
          s HAS_SIZE n /\ ~(s = {})
          ==> (exists a. a IN s /\ (forall b. b IN s DELETE a ==> ~(b << a))) [hyp9];
      thus forall s.
          s HAS_SIZE SUC n /\ ~(s = {})
          ==> (exists a. a IN s /\ (forall b. b IN s DELETE a ==> ~(b << a)))
      proof
        forall s.
            (~(s = {}) /\ (forall a. a IN s ==> s DELETE a HAS_SIZE n)) /\
            ~(s = {})
            ==> (exists a. a IN s /\ (forall b. b IN s DELETE a ==> ~(b << a))) [sufficient17]
        proof
          let s be A->bool;
          assume (~(s = {}) /\ (forall a. a IN s ==> s DELETE a HAS_SIZE n)) /\
          ~(s = {}) [hyp10];
          ~(s = {}) [part13] by MESON_TAC, hyp10;
          forall a. a IN s ==> s DELETE a HAS_SIZE n [part14] by MESON_TAC, hyp10;
          ~(s = {}) [part15] by MESON_TAC, hyp10;
          (exists x. x IN s)
          ==> (exists a. a IN s /\ (forall b. b IN s DELETE a ==> ~(b << a))) [sufficient18]
          proof
            assume exists x. x IN s [given3];
            consider a such that a IN s [given_fact2] by MESON_TAC, given3;
            a IN s ==> s DELETE a HAS_SIZE n [fact4] by SPEC `a:A`, part14;
            (a IN s ==> s DELETE a HAS_SIZE n)
            ==> (exists a. a IN s /\ (forall b. b IN s DELETE a ==> ~(b << a))) [sufficient19]
            proof
              s DELETE a HAS_SIZE n
              ==> (exists a. a IN s /\ (forall b. b IN s DELETE a ==> ~(b << a))) [sufficient20]
              proof
                assume s DELETE a HAS_SIZE n [hyp11];
                s DELETE a HAS_SIZE n /\ ~(s DELETE a = {})
                ==> (exists a'.
                         a' IN s DELETE a /\
                         (forall b. b IN s DELETE a DELETE a' ==> ~(b << a'))) [fact5] by SPEC `s DELETE (a:A)`, hyp9;
                (s DELETE a HAS_SIZE n /\ ~(s DELETE a = {})
                 ==> (exists a'.
                          a' IN s DELETE a /\
                          (forall b. b IN s DELETE a DELETE a' ==> ~(b << a'))))
                ==> (exists a. a IN s /\ (forall b. b IN s DELETE a ==> ~(b << a))) [sufficient21]
                proof
                  (~(s = {a})
                   ==> (exists a'.
                            a' IN s DELETE a /\
                            (forall b. b IN s DELETE a DELETE a' ==> ~(b << a'))))
                  ==> (exists a. a IN s /\ (forall b. b IN s DELETE a ==> ~(b << a))) [sufficient22]
                  proof
                    cases;
                    suppose s = {a} [case_hyp9];
                      exists a'. a' IN {a} /\ (forall b. b IN {a} DELETE a' ==> ~(b << a')) [sufficient23]
                      proof
                        take a;
                      qed by SET_TAC [], hyp, given_fact2, hyp11, case_hyp9;
                    qed by ASM_REWRITE_TAC [], hyp, given_fact2, hyp11, case_hyp9, sufficient23;
                    suppose ~(s = {a}) [case_hyp10];
                      (exists a'.
                           a' IN s DELETE a /\
                           (forall b. b IN s DELETE a DELETE a' ==> ~(b << a')))
                      ==> (exists a. a IN s /\ (forall b. b IN s DELETE a ==> ~(b << a))) [sufficient24]
                      proof
                        now [sufficient25]
                          let b be A;
                          assume b IN s DELETE a [hyp12];
                          assume forall b'. b' IN s DELETE a DELETE b ==> ~(b' << b) [hyp13];
                          thus exists a. a IN s /\ (forall b. b IN s DELETE a ==> ~(b << a))
                          proof
                            cases;
                            suppose a << b [case_hyp11];
                            qed by (EXISTS_TAC `a:A` THEN ASM SET_TAC []), hyp, given_fact2, hyp11, case_hyp10, hyp12, hyp13, case_hyp11;
                            suppose ~(a << b) [case_hyp12];
                              take b;
                            qed by ASM SET_TAC [], hyp, given_fact2, hyp11, case_hyp10, hyp12, hyp13, case_hyp12;
                          end;
                        end;
                      qed by DISCH_THEN (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC), hyp, given_fact2, hyp11, case_hyp10, sufficient25;
                    qed by ASM_REWRITE_TAC [], hyp, given_fact2, hyp11, case_hyp10, sufficient24;
                  end;
                qed by ASM_SIMP_TAC
                  [SET_RULE `a IN s ==> (s DELETE a = {} <=> s = {a})`], hyp, given_fact2, hyp11, sufficient22;
              qed by MATCH_MP_TAC, sufficient21, fact5;
            qed by ASM_REWRITE_TAC [], hyp, hyp9, given_fact2, sufficient20;
          qed by MATCH_MP_TAC, sufficient19, fact4;
        qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY])), hyp, hyp9, part15, part14, sufficient18;
      qed by REWRITE_TAC [HAS_SIZE_0; HAS_SIZE_SUC; TAUT `~(a /\ ~a)`], sufficient17;
    end;
  qed by INDUCT_TAC, base2, step2;
  forall s.
      s HAS_SIZE 0
      ==> (exists f.
               s = IMAGE f (1..0) /\
               (forall j k.
                    j IN 1..0 /\ k IN 1..0 /\ j < k ==> ~(f k << f j))) [base] by SIMP_TAC [HAS_SIZE_0; NUMSEG_CLAUSES; ARITH; IMAGE_CLAUSES; NOT_IN_EMPTY];
  now [step]
    let n be num;
    assume forall s.
        s HAS_SIZE n
        ==> (exists f.
                 s = IMAGE f (1..n) /\
                 (forall j k.
                      j IN 1..n /\ k IN 1..n /\ j < k ==> ~(f k << f j))) [hyp2];
    thus forall s.
        s HAS_SIZE SUC n
        ==> (exists f.
                 s = IMAGE f (1..SUC n) /\
                 (forall j k.
                      j IN 1..SUC n /\ k IN 1..SUC n /\ j < k
                      ==> ~(f k << f j)))
    proof
      forall s.
          ~(s = {}) /\ (forall a. a IN s ==> s DELETE a HAS_SIZE n)
          ==> (exists f.
                   s = IMAGE f (1..SUC n) /\
                   (forall j k.
                        j IN 1..SUC n /\ k IN 1..SUC n /\ j < k
                        ==> ~(f k << f j))) [sufficient]
      proof
        let s be A->bool;
        assume ~(s = {}) /\ (forall a. a IN s ==> s DELETE a HAS_SIZE n) [hyp3];
        ~(s = {}) [part] by MESON_TAC, hyp3;
        forall a. a IN s ==> s DELETE a HAS_SIZE n [part2] by MESON_TAC, hyp3;
        s HAS_SIZE SUC n /\ ~(s = {})
        ==> (exists a. a IN s /\ (forall b. b IN s DELETE a ==> ~(b << a))) [fact2] by SPECL [`SUC n`; `s:A->bool`], fact;
        (s HAS_SIZE SUC n /\ ~(s = {})
         ==> (exists a. a IN s /\ (forall b. b IN s DELETE a ==> ~(b << a))))
        ==> (exists f.
                 s = IMAGE f (1..SUC n) /\
                 (forall j k.
                      j IN 1..SUC n /\ k IN 1..SUC n /\ j < k ==> ~(f k << f j))) [sufficient2]
        proof
          (exists a. a IN s /\ (forall b. b IN s DELETE a ==> ~(b << a)))
          ==> (exists f.
                   s = IMAGE f (1..SUC n) /\
                   (forall j k.
                        j IN 1..SUC n /\ k IN 1..SUC n /\ j < k ==> ~(f k << f j))) [sufficient3]
          proof
            now [sufficient4]
              let a be A;
              thus a IN s /\ (forall b. b IN s DELETE a ==> ~(b << a))
              ==> (exists f.
                       s = IMAGE f (1..SUC n) /\
                       (forall j k.
                            j IN 1..SUC n /\ k IN 1..SUC n /\ j < k ==> ~(f k << f j)))
              proof
                assume a IN s /\ (forall b. b IN s DELETE a ==> ~(b << a)) [hyp4];
                a IN s [part3] by MESON_TAC, hyp4;
                forall b. b IN s DELETE a ==> ~(b << a) [part4] by MESON_TAC, hyp4;
                s DELETE a HAS_SIZE n
                ==> (exists f.
                         s DELETE a = IMAGE f (1..n) /\
                         (forall j k.
                              j IN 1..n /\ k IN 1..n /\ j < k ==> ~(f k << f j))) [fact3] by SPEC `s DELETE (a:A)`, hyp2;
                (s DELETE a HAS_SIZE n
                 ==> (exists f.
                          s DELETE a = IMAGE f (1..n) /\
                          (forall j k.
                               j IN 1..n /\ k IN 1..n /\ j < k ==> ~(f k << f j))))
                ==> (exists f.
                         s = IMAGE f (1..SUC n) /\
                         (forall j k.
                              j IN 1..SUC n /\ k IN 1..SUC n /\ j < k ==> ~(f k << f j))) [sufficient5]
                proof
                  (exists f.
                       s DELETE a = IMAGE f (1..n) /\
                       (forall j k. j IN 1..n /\ k IN 1..n /\ j < k ==> ~(f k << f j)))
                  ==> (exists f.
                           s = IMAGE f (1..SUC n) /\
                           (forall j k.
                                j IN 1..SUC n /\ k IN 1..SUC n /\ j < k ==> ~(f k << f j))) [sufficient6]
                  proof
                    now [sufficient7]
                      let f be num->A;
                      assume s DELETE a = IMAGE f (1..n) [hyp5];
                      assume forall j k. j IN 1..n /\ k IN 1..n /\ j < k ==> ~(f k << f j) [hyp6];
                      thus exists f.
                          s = IMAGE f (1..SUC n) /\
                          (forall j k.
                               j IN 1..SUC n /\ k IN 1..SUC n /\ j < k ==> ~(f k << f j))
                      proof
                        take \k. if k = 1 then a else f (k - 1);
                        s = IMAGE (\k. if k = 1 then a else f (k - 1)) (1..SUC n) /\
                        (forall j k.
                             j IN 1..SUC n /\ k IN 1..SUC n /\ j < k
                             ==> ~((if k = 1 then a else f (k - 1)) <<
                                   (if j = 1 then a else f (j - 1)))) [sufficient8]
                        proof
                          forall i. i IN 1..SUC n <=> i = 1 \/ 1 < i /\ i - 1 IN 1..n [first] by (REWRITE_TAC [IN_NUMSEG] THEN ARITH_TAC), hyp, part, part2, part3, part4, hyp5, hyp6;
                          (forall x.
                               x IN s <=>
                               (exists x'.
                                    x = (if x' = 1 then a else f (x' - 1)) /\
                                    (x' = 1 \/ 1 < x' /\ x' - 1 IN 1..n))) /\
                          (forall j k.
                               (j = 1 \/ 1 < j /\ j - 1 IN 1..n) /\
                               (k = 1 \/ 1 < k /\ k - 1 IN 1..n) /\
                               j < k
                               ==> ~((if k = 1 then a else f (k - 1)) <<
                                     (if j = 1 then a else f (j - 1)))) [second]
                          proof
                            thus forall x.
                                x IN s <=>
                                (exists x'.
                                     x = (if x' = 1 then a else f (x' - 1)) /\
                                     (x' = 1 \/ 1 < x' /\ x' - 1 IN 1..n))
                            proof
                              now [sufficient13]
                                let b be A;
                                thus b IN s <=>
                                (exists x.
                                     b = (if x = 1 then a else f (x - 1)) /\
                                     (x = 1 \/ 1 < x /\ x - 1 IN 1..n))
                                proof
                                  cases;
                                  suppose b = a [case_hyp7];
                                  qed by ASM_MESON_TAC [], hyp, part, part2, part3, part4, hyp5, hyp6, case_hyp7;
                                  suppose ~(b = a) [case_hyp8];
                                    b IN s DELETE a <=>
                                    (exists x.
                                         b = (if x = 1 then a else f (x - 1)) /\
                                         (x = 1 \/ 1 < x /\ x - 1 IN 1..n)) [sufficient14]
                                    proof
                                      b IN s DELETE a <=>
                                      (exists x.
                                           (if x = 1 then b = a else b = f (x - 1)) /\
                                           (x = 1 \/ 1 < x /\ x - 1 IN 1..n)) [sufficient15]
                                      proof
                                        (exists x. b = f x /\ 1 <= x /\ x <= n) <=>
                                        (exists x.
                                             (if x = 1 then false else b = f (x - 1)) /\
                                             (x = 1 \/ 1 < x /\ 1 <= x - 1 /\ x - 1 <= n)) [sufficient16]
                                        proof
                                          (exists x. b = f x /\ 1 <= x /\ x <= n)
                                          ==> (exists x.
                                                   (if x = 1 then false else b = f (x - 1)) /\
                                                   (x = 1 \/ 1 < x /\ 1 <= x - 1 /\ x - 1 <= n)) [forward]
                                          proof
                                            assume exists x. b = f x /\ 1 <= x /\ x <= n [given2];
                                            consider i such that b = f i /\ 1 <= i /\ i <= n [given_fact] by MESON_TAC, given2;
                                            take i + 1;
                                          qed by ASM_SIMP_TAC
                                            [ARITH_RULE `1 <= x ==> 1 < x + 1 /\ ~(x + 1 = 1)`; ADD_SUB], hyp, part, part2, part3, part4, hyp5, hyp6, case_hyp8, given_fact;
                                          (exists x.
                                               (if x = 1 then false else b = f (x - 1)) /\
                                               (x = 1 \/ 1 < x /\ 1 <= x - 1 /\ x - 1 <= n))
                                          ==> (exists x. b = f x /\ 1 <= x /\ x <= n) [backward] by MESON_TAC [], hyp, part, part2, part3, part4, hyp5, hyp6, case_hyp8;
                                        qed by EQ_TAC, forward, backward;
                                      qed by ASM_REWRITE_TAC [IN_IMAGE; IN_NUMSEG], hyp, part, part2, part3, part4, hyp5, hyp6, case_hyp8, sufficient16;
                                    qed by ONCE_REWRITE_TAC [COND_RAND], sufficient15;
                                  qed by FIRST_ASSUM
                                    (fun th ->
                                       ONCE_REWRITE_TAC
                                         [MATCH_MP
                                            (SET_RULE
                                               `~(b = a) ==> (b IN s <=> b IN (s DELETE a))`) th]), hyp, part, part2, part3, part4, hyp5, hyp6, case_hyp8, sufficient14;
                                end;
                              end;
                            qed by X_GEN_TAC `b:A`, hyp, part, part2, part3, part4, hyp5, hyp6, sufficient13;
                            thus forall j k.
                                (j = 1 \/ 1 < j /\ j - 1 IN 1..n) /\
                                (k = 1 \/ 1 < k /\ k - 1 IN 1..n) /\
                                j < k
                                ==> ~((if k = 1 then a else f (k - 1)) <<
                                      (if j = 1 then a else f (j - 1)))
                            proof
                              let j k be num;
                              cases;
                              suppose j = 1 [case_hyp];
                                cases;
                                suppose k = 1 [case_hyp2];
                                qed by ASM_REWRITE_TAC [LT_REFL], hyp, part, part2, part3, part4, hyp5, hyp6, case_hyp, case_hyp2;
                                suppose ~(k = 1) [case_hyp3];
                                  (1 < k /\ k - 1 IN 1..n) /\ 1 < k ==> ~(f (k - 1) << a) [sufficient9]
                                  proof
                                    assume (1 < k /\ k - 1 IN 1..n) /\ 1 < k [hyp7];
                                    1 < k [part5] by MESON_TAC, hyp7;
                                    k - 1 IN 1..n [part6] by MESON_TAC, hyp7;
                                    1 < k [part7] by MESON_TAC, hyp7;
                                    f (k - 1) IN s DELETE a [sufficient10] by ASM SET_TAC [], hyp, part, part2, part3, hyp5, hyp6, case_hyp, case_hyp3, part7, part6;
                                  qed by FIRST_X_ASSUM MATCH_MP_TAC, hyp, part, part2, part3, part4, hyp5, hyp6, case_hyp, case_hyp3, part7, part6, sufficient10;
                                qed by ASM_REWRITE_TAC [LT_REFL], hyp, part, part2, part3, part4, hyp5, hyp6, case_hyp, case_hyp3, sufficient9;
                              end;
                              suppose ~(j = 1) [case_hyp4];
                                cases;
                                suppose k = 1 [case_hyp5];
                                qed by (ASM_REWRITE_TAC [LT_REFL] THEN ARITH_TAC), hyp, part, part2, part3, part4, hyp5, hyp6, case_hyp4, case_hyp5;
                                suppose ~(k = 1) [case_hyp6];
                                  (1 < j /\ j - 1 IN 1..n) /\ (1 < k /\ k - 1 IN 1..n) /\ j < k
                                  ==> ~(f (k - 1) << f (j - 1)) [sufficient11]
                                  proof
                                    assume (1 < j /\ j - 1 IN 1..n) /\ (1 < k /\ k - 1 IN 1..n) /\ j < k [hyp8];
                                    1 < j [part8] by MESON_TAC, hyp8;
                                    j - 1 IN 1..n [part9] by MESON_TAC, hyp8;
                                    1 < k [part10] by MESON_TAC, hyp8;
                                    k - 1 IN 1..n [part11] by MESON_TAC, hyp8;
                                    j < k [part12] by MESON_TAC, hyp8;
                                    j - 1 IN 1..n /\ k - 1 IN 1..n /\ j - 1 < k - 1 [sufficient12] by (ASM_REWRITE_TAC [] THEN ASM_ARITH_TAC), hyp, part, part2, part3, part4, hyp5, case_hyp4, case_hyp6, part8, part9, part10, part11, part12;
                                  qed by FIRST_X_ASSUM MATCH_MP_TAC, hyp, part, part2, part3, part4, hyp5, hyp6, case_hyp4, case_hyp6, part8, part9, part10, part11, part12, sufficient12;
                                qed by ASM_REWRITE_TAC [LT_REFL], hyp, part, part2, part3, part4, hyp5, hyp6, case_hyp4, case_hyp6, sufficient11;
                              end;
                            end;
                          end;
                        qed by SUBGOAL_THEN
                          `!i. i IN 1..SUC n <=> i = 1 \/ 1 < i /\ (i - 1) IN 1..n`
                          (fun th -> REWRITE_TAC [EXTENSION; IN_IMAGE; th]), hyp, part, part2, part3, part4, hyp5, hyp6, first, second;
                      qed by SIMP_TAC [ARITH_RULE `1 <= k ==> ~(SUC k = 1)`; SUC_SUB1], hyp, part, part2, part3, part4, hyp5, hyp6, sufficient8;
                    end;
                  qed by DISCH_THEN (X_CHOOSE_THEN `f:num->A` STRIP_ASSUME_TAC), hyp, part, part2, part3, part4, sufficient7;
                qed by ASM_SIMP_TAC [], hyp, part, part2, part3, part4, sufficient6;
              qed by MATCH_MP_TAC, sufficient5, fact3;
            end;
          qed by DISCH_THEN (X_CHOOSE_THEN `a:A` MP_TAC), hyp, hyp2, part, part2, sufficient4;
        qed by ASM_REWRITE_TAC [HAS_SIZE_SUC], hyp, hyp2, part, part2, sufficient3;
      qed by MATCH_MP_TAC, sufficient2, fact2;
    qed by REWRITE_TAC [HAS_SIZE_SUC], sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Analogous finiteness theorem for segments of integers.                    *)
(* ------------------------------------------------------------------------- *)

let FINITE_INT_SEG = Miz3_inline.prove
 (`(!l r. FINITE {x:int | l <= x /\ x <= r}) /\
   (!l r. FINITE {x:int | l <= x /\ x < r}) /\
   (!l r. FINITE {x:int | l < x /\ x <= r}) /\
   (!l r. FINITE {x:int | l < x /\ x < r})`,
  ("@binding:iterate.ml:256:4:FINITE_INT_SEG:0", {miz|(forall l r. (FINITE :(int->bool)->bool) {x | l <= x /\ x <= r}) /\
(forall l r. (FINITE :(int->bool)->bool) {x | l <= x /\ x < r}) /\
(forall l r. (FINITE :(int->bool)->bool) {x | l < x /\ x <= r}) /\
(forall l r. (FINITE :(int->bool)->bool) {x | l < x /\ x < r})
proof
  ((forall l r. (FINITE :(int->bool)->bool) {x | l <= x /\ x <= r})
   ==> (forall l r. (FINITE :(int->bool)->bool) {x | l <= x /\ x < r}) /\
       (forall l r. (FINITE :(int->bool)->bool) {x | l < x /\ x <= r}) /\
       (forall l r. (FINITE :(int->bool)->bool) {x | l < x /\ x < r})) /\
  (forall l r. (FINITE :(int->bool)->bool) {x | l <= x /\ x <= r}) [sufficient]
  proof
    thus (forall l r. (FINITE :(int->bool)->bool) {x | l <= x /\ x <= r})
    ==> (forall l r. (FINITE :(int->bool)->bool) {x | l <= x /\ x < r}) /\
        (forall l r. (FINITE :(int->bool)->bool) {x | l < x /\ x <= r}) /\
        (forall l r. (FINITE :(int->bool)->bool) {x | l < x /\ x < r})
    proof
      assume forall l r. (FINITE :(int->bool)->bool) {x | l <= x /\ x <= r} [hyp2];
      forall l r. (FINITE :(int->bool)->bool) {x | l <= x /\ x < r} [branch]
      proof
        (forall l r. (FINITE :(int->bool)->bool) {x | l <= x /\ x <= r})
        ==> (forall l r. (FINITE :(int->bool)->bool) {x | l <= x /\ x < r}) [sufficient6]
        proof
          now [sufficient7]
            let l r be int;
            thus FINITE {x | l <= x /\ x <= r} ==> FINITE {x | l <= x /\ x < r}
            proof
              {x | l <= x /\ x < r} SUBSET {x | l <= x /\ x <= r} [sufficient8] by (REWRITE_TAC [SUBSET; IN_ELIM_THM] THEN INT_ARITH_TAC);
            qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] FINITE_SUBSET), sufficient8;
          end;
        qed by REPEAT (then_ (MATCH_MP_TAC MONO_FORALL) GEN_TAC), sufficient7;
      qed by MATCH_MP_TAC, sufficient6, hyp2;
      forall l r. (FINITE :(int->bool)->bool) {x | l < x /\ x <= r} [branch2]
      proof
        (forall l r. (FINITE :(int->bool)->bool) {x | l <= x /\ x <= r})
        ==> (forall l r. (FINITE :(int->bool)->bool) {x | l < x /\ x <= r}) [sufficient9]
        proof
          now [sufficient10]
            let l r be int;
            thus FINITE {x | l <= x /\ x <= r} ==> FINITE {x | l < x /\ x <= r}
            proof
              {x | l < x /\ x <= r} SUBSET {x | l <= x /\ x <= r} [sufficient11] by (REWRITE_TAC [SUBSET; IN_ELIM_THM] THEN INT_ARITH_TAC);
            qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] FINITE_SUBSET), sufficient11;
          end;
        qed by REPEAT (then_ (MATCH_MP_TAC MONO_FORALL) GEN_TAC), sufficient10;
      qed by MATCH_MP_TAC, sufficient9, hyp2;
      forall l r. (FINITE :(int->bool)->bool) {x | l < x /\ x < r} [branch3]
      proof
        (forall l r. (FINITE :(int->bool)->bool) {x | l <= x /\ x <= r})
        ==> (forall l r. (FINITE :(int->bool)->bool) {x | l < x /\ x < r}) [sufficient12]
        proof
          now [sufficient13]
            let l r be int;
            thus FINITE {x | l <= x /\ x <= r} ==> FINITE {x | l < x /\ x < r}
            proof
              {x | l < x /\ x < r} SUBSET {x | l <= x /\ x <= r} [sufficient14] by (REWRITE_TAC [SUBSET; IN_ELIM_THM] THEN INT_ARITH_TAC);
            qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] FINITE_SUBSET), sufficient14;
          end;
        qed by REPEAT (then_ (MATCH_MP_TAC MONO_FORALL) GEN_TAC), sufficient13;
      qed by MATCH_MP_TAC, sufficient12, hyp2;
    qed by REPEAT CONJ_TAC, hyp2, branch, branch2, branch3;
    thus forall l r. (FINITE :(int->bool)->bool) {x | l <= x /\ x <= r}
    proof
      let l r be int;
      cases;
      suppose &0 <= r - l [case_hyp];
        exists t. FINITE t /\ {x | l <= x /\ x <= r} SUBSET t [sufficient2]
        proof
          take IMAGE (\n. l + &n) (0..num_of_int (r - l));
          {x | l <= x /\ x <= r} SUBSET
          IMAGE (\n. l + &n) (0..num_of_int (r - l)) [sufficient3]
          proof
            forall x.
                l <= x /\ x <= r
                ==> (exists x'. x = l + &x' /\ x' IN 0..num_of_int (r - l)) [sufficient4]
            proof
              (((!) :(int->bool)->bool)
               (\(x :int).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    (((int_le :int->int->bool) (l :int)) (x :int)))
                   (((int_le :int->int->bool) (x :int)) (r :int))))
                 (((?) :(num->bool)->bool)
                  (\(x' :num).
                   ((((/\) :bool->bool->bool)
                     ((((=) :int->int->bool) (x :int))
                      (((int_add :int->int->int) (l :int))
                       ((int_of_num :num->int) (x' :num)))))
                    ((((/\) :bool->bool->bool)
                      (((int_le :int->int->bool)
                        ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num))))
                       ((int_of_num :num->int) (x' :num))))
                     (((int_le :int->int->bool) ((int_of_num :num->int) (x' :num)))
                      ((int_of_num :num->int)
                       ((num_of_int :int->num)
                        (((int_sub :int->int->int) (r :int)) (l :int)))))))))))) [sufficient5]
              proof
                let x be int;
                assume l <= x /\ x <= r [hyp];
                take num_of_int (x - l);
              qed by (ASM_SIMP_TAC [INT_OF_NUM_OF_INT; INT_SUB_LE] THEN ASM_INT_ARITH_TAC), case_hyp, hyp;
            qed by REWRITE_TAC [GSYM INT_OF_NUM_LE; IN_NUMSEG], sufficient5;
          qed by REWRITE_TAC [SUBSET; IN_IMAGE; IN_ELIM_THM], sufficient4;
        qed by ASM_SIMP_TAC [FINITE_IMAGE; FINITE_NUMSEG], case_hyp, sufficient3;
      qed by MATCH_MP_TAC FINITE_SUBSET, sufficient2;
      suppose ~(&0 <= r - l) [case_hyp2];
      qed by ASM_SIMP_TAC [INT_ARITH `~(&0 <= r - l:int) ==> ~(l <= x /\ x <= r)`; EMPTY_GSPEC; FINITE_EMPTY], case_hyp2;
    end;
  end;
qed by MATCH_MP_TAC (TAUT `(a ==> b) /\ a ==> a /\ b`), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Generic iteration of operation over set with finite support.              *)
(* ------------------------------------------------------------------------- *)

let neutral = new_definition
  `neutral op = @x:A. !y. (op x y = y) /\ (op y x = y)`;;

let monoidal = new_definition
  `monoidal op <=> (!x y. op x y = op y x) /\
                   (!x y z. op x (op y z) = op (op x y) z) /\
                   (!x:A. op (neutral op) x = x)`;;

let MONOIDAL_AC = Miz3_inline.prove
 (`!op. monoidal op
        ==> (!a:A. op (neutral op) a = a) /\
            (!a. op a (neutral op) = a) /\
            (!a b. op a b = op b a) /\
            (!a b c. op (op a b) c = op a (op b c)) /\
            (!a b c. op a (op b c) = op b (op a c))`,
  ("@binding:iterate.ml:289:4:MONOIDAL_AC:0", {miz|!(op:A->A->A). (monoidal op
==> (forall a. op (neutral op) a = a) /\
    (forall a. op a (neutral op) = a) /\
    (forall a b. op a b = op b a) /\
    (forall a b c. op (op a b) c = op a (op b c)) /\
    (forall a b c. op a (op b c) = op b (op a c))) by (REWRITE_TAC [monoidal] THEN MESON_TAC []);
|miz}));;

let support = new_definition
  `support op (f:A->B) s = {x | x IN s /\ ~(f x = neutral op)}`;;

let iterate = new_definition
  `iterate op s (f:A->B) =
        if FINITE(support op f s)
        then ITSET (\x a. op (f x) a) (support op f s) (neutral op)
        else neutral op`;;

let IN_SUPPORT = Miz3_inline.prove
 (`!op (f:A->B) x s. x IN (support op f s) <=> x IN s /\ ~(f x = neutral op)`,
  ("@binding:iterate.ml:307:4:IN_SUPPORT:0", {miz|!op (f:A->B) x s. (x IN support op f s <=> x IN s /\ ~(f x = neutral op)) by REWRITE_TAC [support; IN_ELIM_THM];
|miz}));;

let SUPPORT_SUPPORT = Miz3_inline.prove
 (`!op (f:A->B) s. support op f (support op f s) = support op f s`,
  ("@binding:iterate.ml:311:4:SUPPORT_SUPPORT:0", {miz|!op (f:A->B) s. (support op f (support op f s) = support op f s) by REWRITE_TAC [support; IN_ELIM_THM; EXTENSION; CONJ_ACI];
|miz}));;

let SUPPORT_EMPTY = Miz3_inline.prove
 (`!op (f:A->B) s. (!x. x IN s ==> f(x) = neutral op) <=> support op f s = {}`,
  ("@binding:iterate.ml:315:4:SUPPORT_EMPTY:0", {miz|!op (f:A->B) s. ((forall x. x IN s ==> f x = neutral op) <=> support op f s = {}) by (REWRITE_TAC [IN_SUPPORT; EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN MESON_TAC []);
|miz}));;

let SUPPORT_SUBSET = Miz3_inline.prove
 (`!op (f:A->B) s. (support op f s) SUBSET s`,
  ("@binding:iterate.ml:320:4:SUPPORT_SUBSET:0", {miz|!op (f:A->B) s. (support op f s SUBSET s) by SIMP_TAC [SUBSET; IN_SUPPORT];
|miz}));;

let FINITE_SUPPORT = Miz3_inline.prove
 (`!op (f:A->B) s. FINITE s ==> FINITE(support op f s)`,
  ("@binding:iterate.ml:324:4:FINITE_SUPPORT:0", {miz|!op (f:A->B) s. (FINITE s ==> FINITE (support op f s)) by MESON_TAC [SUPPORT_SUBSET; FINITE_SUBSET];
|miz}));;

let SUPPORT_CLAUSES = Miz3_inline.prove
 (`(!(f:A->C). support op f {} = {}) /\
   (!(f:A->C) x s. support op f (x INSERT s) =
        if f(x) = neutral op then support op f s
        else x INSERT (support op f s)) /\
   (!(f:A->C) x s. support op f (s DELETE x) = (support op f s) DELETE x) /\
   (!(f:A->C) s t. support op f (s UNION t) =
                   (support op f s) UNION (support op f t)) /\
   (!(f:A->C) s t. support op f (s INTER t) =
                   (support op f s) INTER (support op f t)) /\
   (!(f:A->C) s t. support op f (s DIFF t) =
                   (support op f s) DIFF (support op f t)) /\
   (!(f:A->B) (g:B->C) s.
                   support op g (IMAGE f s) = IMAGE f (support op (g o f) s))`,
  ("@binding:iterate.ml:328:4:SUPPORT_CLAUSES:0", {miz|parameter op be C->C->C;
(forall (f :A->C). support op (f :A->C) {} = {}) /\
(forall (f :A->C) x (s :A->bool).
     support op (f :A->C) (x INSERT (s :A->bool)) =
     (if (f :A->C) x = neutral op
      then support op (f :A->C) (s :A->bool)
      else x INSERT support op (f :A->C) (s :A->bool))) /\
(forall (f :A->C) x (s :A->bool).
     support op (f :A->C) ((s :A->bool) DELETE x) =
     support op (f :A->C) (s :A->bool) DELETE x) /\
(forall (f :A->C) (s :A->bool) t.
     support op (f :A->C) ((s :A->bool) UNION t) =
     support op (f :A->C) (s :A->bool) UNION support op (f :A->C) t) /\
(forall (f :A->C) (s :A->bool) t.
     support op (f :A->C) ((s :A->bool) INTER t) =
     support op (f :A->C) (s :A->bool) INTER support op (f :A->C) t) /\
(forall (f :A->C) (s :A->bool) t.
     support op (f :A->C) ((s :A->bool) DIFF t) =
     support op (f :A->C) (s :A->bool) DIFF support op (f :A->C) t) /\
(forall f (g :B->C) (s :A->bool).
     support op (g :B->C) (IMAGE f (s :A->bool)) =
     IMAGE f (support op ((g :B->C) o f) (s :A->bool)))
proof
  (forall (f :A->C) x s (x' :A).
       if (f :A->C) x = neutral op
       then ((x' :A) = x \/ (x' :A) IN s) /\
            ~((f :A->C) (x' :A) = neutral op) <=>
            (x' :A) IN s /\ ~((f :A->C) (x' :A) = neutral op)
       else ((x' :A) = x \/ (x' :A) IN s) /\
            ~((f :A->C) (x' :A) = neutral op) <=>
            (x' :A) = x \/
            (x' :A) IN s /\ ~((f :A->C) (x' :A) = neutral op)) /\
  (forall (f :A->C) x s (x' :A).
       ((x' :A) IN s /\ ~((x' :A) = x)) /\
       ~((f :A->C) (x' :A) = neutral op) <=>
       ((x' :A) IN s /\ ~((f :A->C) (x' :A) = neutral op)) /\
       ~((x' :A) = x)) /\
  (forall (f :A->C) s t x.
       (x IN s \/ x IN t) /\ ~((f :A->C) x = neutral op) <=>
       x IN s /\ ~((f :A->C) x = neutral op) \/
       x IN t /\ ~((f :A->C) x = neutral op)) /\
  (forall (f :A->C) s t x.
       (x IN s /\ x IN t) /\ ~((f :A->C) x = neutral op) <=>
       (x IN s /\ ~((f :A->C) x = neutral op)) /\
       x IN t /\
       ~((f :A->C) x = neutral op)) /\
  (forall (f :A->C) s t x.
       (x IN s /\ ~(x IN t)) /\ ~((f :A->C) x = neutral op) <=>
       (x IN s /\ ~((f :A->C) x = neutral op)) /\
       ~(x IN t /\ ~((f :A->C) x = neutral op))) /\
  (forall f g s (x :B).
       (exists (x' :A). (x :B) = f (x' :A) /\ (x' :A) IN s) /\
       ~(g (x :B) = neutral op) <=>
       (exists (x' :A).
            (x :B) = f (x' :A) /\
            (x' :A) IN s /\
            ~(g (f (x' :A)) = neutral op))) [sufficient]
  proof
    now [branch]
      let x x' be A;
      let s be A->bool;
      let f be A->C;
      thus if f x = neutral op
       then (x' = x \/ x' IN s) /\ ~(f x' = neutral op) <=>
           x' IN s /\ ~(f x' = neutral op)
       else (x' = x \/ x' IN s) /\ ~(f x' = neutral op) <=>
           x' = x \/ x' IN s /\ ~(f x' = neutral op)
      proof
        cases;
        suppose f x = neutral op [case_hyp];
          (x' = x \/ x' IN s) /\ ~(f x' = neutral op) <=>
          x' IN s /\ ~(f x' = neutral op) [reduced] by ASM_MESON_TAC [], case_hyp;
        qed by REWRITE_TAC, case_hyp, reduced;
        suppose ~(f x = neutral op) [case_hyp2];
          (x' = x \/ x' IN s) /\ ~(f x' = neutral op) <=>
          x' = x \/ x' IN s /\ ~(f x' = neutral op) [reduced2] by ASM_MESON_TAC [], case_hyp2;
        qed by REWRITE_TAC, case_hyp2, reduced2;
      end;
    end;
    now [branch2]
      let s be A->bool;
      let f be A->C;
      let x' x be A;
      thus (x' IN s /\ ~(x' = x)) /\ ~(f x' = neutral op) <=>
      (x' IN s /\ ~(f x' = neutral op)) /\ ~(x' = x) by ASM_MESON_TAC [];
    end;
    now [branch3]
      let s t be A->bool;
      let f be A->C;
      let x be A;
      thus (x IN s \/ x IN t) /\ ~(f x = neutral op) <=>
      x IN s /\ ~(f x = neutral op) \/ x IN t /\ ~(f x = neutral op) by ASM_MESON_TAC [];
    end;
    now [branch4]
      let s t be A->bool;
      let f be A->C;
      let x be A;
      thus (x IN s /\ x IN t) /\ ~(f x = neutral op) <=>
      (x IN s /\ ~(f x = neutral op)) /\ x IN t /\ ~(f x = neutral op) by ASM_MESON_TAC [];
    end;
    now [branch5]
      let s t be A->bool;
      let f be A->C;
      let x be A;
      thus (x IN s /\ ~(x IN t)) /\ ~(f x = neutral op) <=>
      (x IN s /\ ~(f x = neutral op)) /\ ~(x IN t /\ ~(f x = neutral op)) by ASM_MESON_TAC [];
    end;
    now [branch6]
      let x be B;
      let s be A->bool;
      let g be B->C;
      let f be A->B;
      thus (exists x'. x = f x' /\ x' IN s) /\ ~(g x = neutral op) <=>
      (exists x'. x = f x' /\ x' IN s /\ ~(g (f x') = neutral op)) by ASM_MESON_TAC [];
    end;
  qed by REPEAT STRIP_TAC, branch, branch2, branch3, branch4, branch5, branch6;
qed by REWRITE_TAC
  [support;
  EXTENSION;
  IN_ELIM_THM;
  IN_INSERT;
  IN_DELETE;
  o_THM;
  IN_IMAGE;
  NOT_IN_EMPTY;
  IN_UNION;
  IN_INTER;
  IN_DIFF;
  COND_RAND], sufficient;
|miz}));;

let SUPPORT_DELTA = Miz3_inline.prove
 (`!op s (f:A->B) a.
        support op (\x. if x = a then f(x) else neutral op) s =
        if a IN s then support op f {a} else {}`,
  ("@binding:iterate.ml:346:4:SUPPORT_DELTA:0", {miz|!(op:B->B->B) (s:A->bool) (f:A->B) (a:A).
    (support:(B->B->B)->(A->B)->(A->bool)->A->bool) (op:B->B->B)
    (\(x:A).
         if (x:A) = (a:A)
         then (f:A->B) (x:A)
         else (neutral:(B->B->B)->B) (op:B->B->B))
    (s:A->bool) =
    (if (a:A) IN (s:A->bool)
     then (support:(B->B->B)->(A->B)->(A->bool)->A->bool) (op:B->B->B)
          (f:A->B)
          {(a:A)}
     else {}) [1]
proof
  !(x:A) (a:A) (s:A->bool) (f:A->B) (op:B->B->B).
      ((x:A) IN (s:A->bool) /\
       ~((if (x:A) = (a:A)
          then (f:A->B) (x:A)
          else (neutral:(B->B->B)->B) (op:B->B->B)) =
         (neutral:(B->B->B)->B) (op:B->B->B))) =
      ((x:A) IN
       (if (a:A) IN (s:A->bool)
        then {(x:A) | (x:A) = (a:A) /\
                      ~((f:A->B) (x:A) =
                        (neutral:(B->B->B)->B) (op:B->B->B))}
        else {})) [2]
  proof
    let x a be A;
    let s be A->bool;
    let f be A->B;
    let op be B->B->B;
    (a:A) IN (s:A->bool)
    ==> (x:A) = (a:A)
    ==> ((x:A) IN (s:A->bool) /\
         ~((f:A->B) (x:A) = (neutral:(B->B->B)->B) (op:B->B->B))) =
        ((x:A) IN
         {(x:A) | (x:A) = (a:A) /\
                  ~((f:A->B) (x:A) =
                    (neutral:(B->B->B)->B) (op:B->B->B))}) [3]
    proof
      assume (a:A) IN (s:A->bool) [4];
      assume (x:A) = (a:A) [5];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [IN_ELIM_THM; NOT_IN_EMPTY]),5,4;
    ~((a:A) IN (s:A->bool))
    ==> (x:A) = (a:A)
    ==> ((x:A) IN (s:A->bool) /\
         ~((f:A->B) (x:A) = (neutral:(B->B->B)->B) (op:B->B->B))) =
        ((x:A) IN {}) [6]
    proof
      assume ~((a:A) IN (s:A->bool)) [7];
      assume (x:A) = (a:A) [8];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [IN_ELIM_THM; NOT_IN_EMPTY]),8,7;
    (a:A) IN (s:A->bool)
    ==> ~((x:A) = (a:A))
    ==> ((x:A) IN (s:A->bool) /\
         ~((neutral:(B->B->B)->B) (op:B->B->B) =
           (neutral:(B->B->B)->B) (op:B->B->B))) =
        ((x:A) IN
         {(x:A) | (x:A) = (a:A) /\
                  ~((f:A->B) (x:A) =
                    (neutral:(B->B->B)->B) (op:B->B->B))}) [9]
    proof
      assume (a:A) IN (s:A->bool) [10];
      assume ~((x:A) = (a:A)) [11];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [IN_ELIM_THM; NOT_IN_EMPTY]),11,10;
    ~((a:A) IN (s:A->bool))
    ==> ~((x:A) = (a:A))
    ==> ((x:A) IN (s:A->bool) /\
         ~((neutral:(B->B->B)->B) (op:B->B->B) =
           (neutral:(B->B->B)->B) (op:B->B->B))) =
        ((x:A) IN {}) [12]
    proof
      assume ~((a:A) IN (s:A->bool)) [13];
      assume ~((x:A) = (a:A)) [14];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [IN_ELIM_THM; NOT_IN_EMPTY]),14,13;
  qed by MIZ3_HOL_BRANCHES [] 4 (REPEAT COND_CASES_TAC),3,6,9,12;
  !(op:B->B->B) (s:A->bool) (f:A->B) (a:A) (x:A).
      ((x:A) IN (s:A->bool) /\
       ~((if (x:A) = (a:A)
          then (f:A->B) (x:A)
          else (neutral:(B->B->B)->B) (op:B->B->B)) =
         (neutral:(B->B->B)->B) (op:B->B->B))) =
      ((x:A) IN
       (if (a:A) IN (s:A->bool)
        then {(x:A) | (x:A) = (a:A) /\
                      ~((f:A->B) (x:A) =
                        (neutral:(B->B->B)->B) (op:B->B->B))}
        else {})) [15] by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXTENSION; support; IN_ELIM_THM; IN_SING]),15;
|miz}));;

let FINITE_SUPPORT_DELTA = Miz3_inline.prove
 (`!op (f:A->B) a.
        FINITE(support op (\x. if x = a then f(x) else neutral op) s)`,
  ("@binding:iterate.ml:354:4:FINITE_SUPPORT_DELTA:0", {miz|parameter s be A->bool;
!(op:B->B->B) f a. (FINITE (support op (\x. if x = a then f x else neutral op) s))
proof
  forall (op :B->B->B) f a.
      FINITE (if a IN s then support (op :B->B->B) f {a} else {}) [sufficient]
  proof
    let op be B->B->B;
    let f be A->B;
    let a be A;
    cases;
    suppose a IN s [case_hyp];
    qed by (ASM_REWRITE_TAC [] THEN SIMP_TAC [FINITE_RULES; FINITE_SUPPORT]), case_hyp;
    suppose ~(a IN s) [case_hyp2];
    qed by (ASM_REWRITE_TAC [] THEN SIMP_TAC [FINITE_RULES; FINITE_SUPPORT]), case_hyp2;
  end;
qed by REWRITE_TAC [SUPPORT_DELTA], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Key lemmas about the generic notion.                                      *)
(* ------------------------------------------------------------------------- *)

let ITERATE_SUPPORT = Miz3_inline.prove
 (`!op (f:A->B) s. iterate op (support op f s) f = iterate op s f`,
  ("@binding:iterate.ml:364:4:ITERATE_SUPPORT:0", {miz|!op (f:A->B) s. (iterate op (support op f s) f = iterate op s f) by SIMP_TAC [iterate; SUPPORT_SUPPORT];
|miz}));;

let ITERATE_EXPAND_CASES = Miz3_inline.prove
 (`!op (f:A->B) s.
        iterate op s f =
        if FINITE(support op f s) then iterate op (support op f s) f
        else neutral op`,
  ("@binding:iterate.ml:368:4:ITERATE_EXPAND_CASES:0", {miz|!op (f:A->B) s. (iterate op s f =
(if FINITE (support op f s)
 then iterate op (support op f s) f
 else neutral op)) by SIMP_TAC [iterate; SUPPORT_SUPPORT];
|miz}));;

let ITERATE_CLAUSES_GEN = Miz3_inline.prove
 (`!op. monoidal op
        ==> (!(f:A->B). iterate op {} f = neutral op) /\
            (!f x s. FINITE(support op (f:A->B) s)
                     ==> (iterate op (x INSERT s) f =
                                if x IN s then iterate op s f
                                else op (f x) (iterate op s f)))`,
  ("@binding:iterate.ml:375:4:ITERATE_CLAUSES_GEN:0", {miz|!(op:B->B->B).
    (monoidal:(B->B->B)->bool) (op:B->B->B)
    ==> (!(f:A->B).
             (iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B) {}
             (f:A->B) =
             (neutral:(B->B->B)->B) (op:B->B->B)) /\
        (!(f:A->B) (x:A) (s:A->bool).
             (FINITE:(A->bool)->bool)
             ((support:(B->B->B)->(A->B)->(A->bool)->A->bool)
              (op:B->B->B)
              (f:A->B)
             (s:A->bool))
             ==> (iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
                 ((x:A) INSERT (s:A->bool))
                 (f:A->B) =
                 (if (x:A) IN (s:A->bool)
                  then (iterate:(B->B->B)->(A->bool)->(A->B)->B)
                       (op:B->B->B)
                       (s:A->bool)
                       (f:A->B)
                  else (op:B->B->B) ((f:A->B) (x:A))
                       ((iterate:(B->B->B)->(A->bool)->(A->B)->B)
                        (op:B->B->B)
                        (s:A->bool)
                       (f:A->B)))) [1]
proof
  let op be B->B->B;
  (monoidal:(B->B->B)->bool) (op:B->B->B)
  ==> (!(f:A->B).
           (iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B) {}
           (f:A->B) =
           (neutral:(B->B->B)->B) (op:B->B->B)) /\
      (!(f:A->B) (x:A) (s:A->bool).
           (FINITE:(A->bool)->bool)
           ((support:(B->B->B)->(A->B)->(A->bool)->A->bool)
            (op:B->B->B)
            (f:A->B)
           (s:A->bool))
           ==> (iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
               ((x:A) INSERT (s:A->bool))
               (f:A->B) =
               (if (x:A) IN (s:A->bool)
                then (iterate:(B->B->B)->(A->bool)->(A->B)->B)
                     (op:B->B->B)
                     (s:A->bool)
                     (f:A->B)
                else (op:B->B->B) ((f:A->B) (x:A))
                     ((iterate:(B->B->B)->(A->bool)->(A->B)->B)
                      (op:B->B->B)
                      (s:A->bool)
                     (f:A->B)))) [2]
  proof
    assume (monoidal:(B->B->B)->bool) (op:B->B->B) [3];
    !(f:A->B).
        (iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B) {}
        (f:A->B) =
        (neutral:(B->B->B)->B) (op:B->B->B) /\
        (!(x:A) (s:A->bool).
             (FINITE:(A->bool)->bool)
             ((support:(B->B->B)->(A->B)->(A->bool)->A->bool)
              (op:B->B->B)
              (f:A->B)
             (s:A->bool))
             ==> (iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
                 ((x:A) INSERT (s:A->bool))
                 (f:A->B) =
                 (if (x:A) IN (s:A->bool)
                  then (iterate:(B->B->B)->(A->bool)->(A->B)->B)
                       (op:B->B->B)
                       (s:A->bool)
                       (f:A->B)
                  else (op:B->B->B) ((f:A->B) (x:A))
                       ((iterate:(B->B->B)->(A->bool)->(A->B)->B)
                        (op:B->B->B)
                        (s:A->bool)
                       (f:A->B)))) [4]
    proof
      let f be A->B;
      !(x:A) (y:A) (s:B).
          ~((x:A) = (y:A))
          ==> (\(x:A) (a:B). (op:B->B->B) ((f:A->B) (x:A)) (a:B)) (x:A)
              ((\(x:A) (a:B). (op:B->B->B) ((f:A->B) (x:A)) (a:B))
               (y:A)
              (s:B)) =
              (\(x:A) (a:B). (op:B->B->B) ((f:A->B) (x:A)) (a:B)) (y:A)
              ((\(x:A) (a:B). (op:B->B->B) ((f:A->B) (x:A)) (a:B))
               (x:A)
              (s:B)) [5]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [monoidal])),3;
      (!(x:A) (s:A->bool).
           (FINITE:(A->bool)->bool) (s:A->bool)
           ==> (ITSET:(A->B->B)->(A->bool)->B->B)
               (\(x:A) (a:B). (op:B->B->B) ((f:A->B) (x:A)) (a:B))
               ((x:A) INSERT (s:A->bool))
               ((neutral:(B->B->B)->B) (op:B->B->B)) =
               (if (x:A) IN (s:A->bool)
                then (ITSET:(A->B->B)->(A->bool)->B->B)
                     (\(x:A) (a:B).
                          (op:B->B->B) ((f:A->B) (x:A)) (a:B))
                     (s:A->bool)
                     ((neutral:(B->B->B)->B) (op:B->B->B))
                else (\(x:A) (a:B).
                          (op:B->B->B) ((f:A->B) (x:A)) (a:B))
                     (x:A)
                     ((ITSET:(A->B->B)->(A->bool)->B->B)
                      (\(x:A) (a:B).
                           (op:B->B->B) ((f:A->B) (x:A)) (a:B))
                      (s:A->bool)
                     ((neutral:(B->B->B)->B) (op:B->B->B)))))
      ==> (ITSET:(A->B->B)->(A->bool)->B->B)
          (\(x:A) (a:B). (op:B->B->B) ((f:A->B) (x:A)) (a:B))
          {}
          ((neutral:(B->B->B)->B) (op:B->B->B)) =
          (neutral:(B->B->B)->B) (op:B->B->B)
      ==> (iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B) {}
          (f:A->B) =
          (neutral:(B->B->B)->B) (op:B->B->B) [6]
      proof
        assume !(x:A) (s:A->bool).
                   (FINITE:(A->bool)->bool) (s:A->bool)
                   ==> (ITSET:(A->B->B)->(A->bool)->B->B)
                       (\(x:A) (a:B).
                            (op:B->B->B) ((f:A->B) (x:A)) (a:B))
                       ((x:A) INSERT (s:A->bool))
                       ((neutral:(B->B->B)->B) (op:B->B->B)) =
                       (if (x:A) IN (s:A->bool)
                        then (ITSET:(A->B->B)->(A->bool)->B->B)
                             (\(x:A) (a:B).
                                  (op:B->B->B) ((f:A->B) (x:A)) (a:B))
                             (s:A->bool)
                             ((neutral:(B->B->B)->B) (op:B->B->B))
                        else (\(x:A) (a:B).
                                  (op:B->B->B) ((f:A->B) (x:A)) (a:B))
                             (x:A)
                             ((ITSET:(A->B->B)->(A->bool)->B->B)
                              (\(x:A) (a:B).
                                   (op:B->B->B) ((f:A->B) (x:A)) (a:B))
                              (s:A->bool)
                             ((neutral:(B->B->B)->B) (op:B->B->B)))) [7];
        assume (ITSET:(A->B->B)->(A->bool)->B->B)
               (\(x:A) (a:B). (op:B->B->B) ((f:A->B) (x:A)) (a:B))
               {}
               ((neutral:(B->B->B)->B) (op:B->B->B)) =
               (neutral:(B->B->B)->B) (op:B->B->B) [8];
      qed
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [iterate; SUPPORT_CLAUSES; FINITE_RULES])),3,8,7;
      !(x:A) (s:A->bool).
          (FINITE:(A->bool)->bool)
          ((support:(B->B->B)->(A->B)->(A->bool)->A->bool) (op:B->B->B)
           (f:A->B)
          (s:A->bool))
          ==> (!(x:A) (s:A->bool).
                   (FINITE:(A->bool)->bool) (s:A->bool)
                   ==> (ITSET:(A->B->B)->(A->bool)->B->B)
                       (\(x:A) (a:B).
                            (op:B->B->B) ((f:A->B) (x:A)) (a:B))
                       ((x:A) INSERT (s:A->bool))
                       ((neutral:(B->B->B)->B) (op:B->B->B)) =
                       (if (x:A) IN (s:A->bool)
                        then (ITSET:(A->B->B)->(A->bool)->B->B)
                             (\(x:A) (a:B).
                                  (op:B->B->B) ((f:A->B) (x:A)) (a:B))
                             (s:A->bool)
                             ((neutral:(B->B->B)->B) (op:B->B->B))
                        else (\(x:A) (a:B).
                                  (op:B->B->B) ((f:A->B) (x:A)) (a:B))
                             (x:A)
                             ((ITSET:(A->B->B)->(A->bool)->B->B)
                              (\(x:A) (a:B).
                                   (op:B->B->B) ((f:A->B) (x:A)) (a:B))
                              (s:A->bool)
                             ((neutral:(B->B->B)->B) (op:B->B->B)))))
          ==> (ITSET:(A->B->B)->(A->bool)->B->B)
              (\(x:A) (a:B). (op:B->B->B) ((f:A->B) (x:A)) (a:B))
              {}
              ((neutral:(B->B->B)->B) (op:B->B->B)) =
              (neutral:(B->B->B)->B) (op:B->B->B)
          ==> (iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
              ((x:A) INSERT (s:A->bool))
              (f:A->B) =
              (if (x:A) IN (s:A->bool)
               then (iterate:(B->B->B)->(A->bool)->(A->B)->B)
                    (op:B->B->B)
                    (s:A->bool)
                    (f:A->B)
               else (op:B->B->B) ((f:A->B) (x:A))
                    ((iterate:(B->B->B)->(A->bool)->(A->B)->B)
                     (op:B->B->B)
                     (s:A->bool)
                    (f:A->B))) [9]
      proof
        let x be A;
        let s be A->bool;
        assume (FINITE:(A->bool)->bool)
               ((support:(B->B->B)->(A->B)->(A->bool)->A->bool)
                (op:B->B->B)
                (f:A->B)
               (s:A->bool)) [10];
        assume !(x:A) (s:A->bool).
                   (FINITE:(A->bool)->bool) (s:A->bool)
                   ==> (ITSET:(A->B->B)->(A->bool)->B->B)
                       (\(x:A) (a:B).
                            (op:B->B->B) ((f:A->B) (x:A)) (a:B))
                       ((x:A) INSERT (s:A->bool))
                       ((neutral:(B->B->B)->B) (op:B->B->B)) =
                       (if (x:A) IN (s:A->bool)
                        then (ITSET:(A->B->B)->(A->bool)->B->B)
                             (\(x:A) (a:B).
                                  (op:B->B->B) ((f:A->B) (x:A)) (a:B))
                             (s:A->bool)
                             ((neutral:(B->B->B)->B) (op:B->B->B))
                        else (\(x:A) (a:B).
                                  (op:B->B->B) ((f:A->B) (x:A)) (a:B))
                             (x:A)
                             ((ITSET:(A->B->B)->(A->bool)->B->B)
                              (\(x:A) (a:B).
                                   (op:B->B->B) ((f:A->B) (x:A)) (a:B))
                              (s:A->bool)
                             ((neutral:(B->B->B)->B) (op:B->B->B)))) [11];
        assume (ITSET:(A->B->B)->(A->bool)->B->B)
               (\(x:A) (a:B). (op:B->B->B) ((f:A->B) (x:A)) (a:B))
               {}
               ((neutral:(B->B->B)->B) (op:B->B->B)) =
               (neutral:(B->B->B)->B) (op:B->B->B) [12];
        (f:A->B) (x:A) = (neutral:(B->B->B)->B) (op:B->B->B)
        ==> (ITSET:(A->B->B)->(A->bool)->B->B)
            (\(x:A) (a:B). (op:B->B->B) ((f:A->B) (x:A)) (a:B))
            (if (f:A->B) (x:A) = (neutral:(B->B->B)->B) (op:B->B->B)
             then (support:(B->B->B)->(A->B)->(A->bool)->A->bool)
                  (op:B->B->B)
                  (f:A->B)
                  (s:A->bool)
             else (x:A) INSERT
                  (support:(B->B->B)->(A->B)->(A->bool)->A->bool)
                  (op:B->B->B)
                  (f:A->B)
                  (s:A->bool))
            ((neutral:(B->B->B)->B) (op:B->B->B)) =
            (if (x:A) IN (s:A->bool)
             then (ITSET:(A->B->B)->(A->bool)->B->B)
                  (\(x:A) (a:B). (op:B->B->B) ((f:A->B) (x:A)) (a:B))
                  ((support:(B->B->B)->(A->B)->(A->bool)->A->bool)
                   (op:B->B->B)
                   (f:A->B)
                  (s:A->bool))
                  ((neutral:(B->B->B)->B) (op:B->B->B))
             else (op:B->B->B) ((f:A->B) (x:A))
                  ((ITSET:(A->B->B)->(A->bool)->B->B)
                   (\(x:A) (a:B). (op:B->B->B) ((f:A->B) (x:A)) (a:B))
                   ((support:(B->B->B)->(A->B)->(A->bool)->A->bool)
                    (op:B->B->B)
                    (f:A->B)
                   (s:A->bool))
                  ((neutral:(B->B->B)->B) (op:B->B->B)))) [13]
        proof
          assume (f:A->B) (x:A) = (neutral:(B->B->B)->B) (op:B->B->B) [14];
          (x:A) IN (s:A->bool)
          ==> (ITSET:(A->B->B)->(A->bool)->B->B)
              (\(x:A) (a:B). (op:B->B->B) ((f:A->B) (x:A)) (a:B))
              ((support:(B->B->B)->(A->B)->(A->bool)->A->bool)
               (op:B->B->B)
               (f:A->B)
              (s:A->bool))
              ((neutral:(B->B->B)->B) (op:B->B->B)) =
              (ITSET:(A->B->B)->(A->bool)->B->B)
              (\(x:A) (a:B). (op:B->B->B) ((f:A->B) (x:A)) (a:B))
              ((support:(B->B->B)->(A->B)->(A->bool)->A->bool)
               (op:B->B->B)
               (f:A->B)
              (s:A->bool))
              ((neutral:(B->B->B)->B) (op:B->B->B)) [15]
          proof
            assume (x:A) IN (s:A->bool) [16];
          qed
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [monoidal])),3,12,11,10,14,16;
          ~((x:A) IN (s:A->bool))
          ==> (ITSET:(A->B->B)->(A->bool)->B->B)
              (\(x:A) (a:B). (op:B->B->B) ((f:A->B) (x:A)) (a:B))
              ((support:(B->B->B)->(A->B)->(A->bool)->A->bool)
               (op:B->B->B)
               (f:A->B)
              (s:A->bool))
              ((neutral:(B->B->B)->B) (op:B->B->B)) =
              (op:B->B->B) ((neutral:(B->B->B)->B) (op:B->B->B))
              ((ITSET:(A->B->B)->(A->bool)->B->B)
               (\(x:A) (a:B). (op:B->B->B) ((f:A->B) (x:A)) (a:B))
               ((support:(B->B->B)->(A->B)->(A->bool)->A->bool)
                (op:B->B->B)
                (f:A->B)
               (s:A->bool))
              ((neutral:(B->B->B)->B) (op:B->B->B))) [17]
          proof
            assume ~((x:A) IN (s:A->bool)) [18];
          qed
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [monoidal])),3,12,11,10,14,18;
          (ITSET:(A->B->B)->(A->bool)->B->B)
          (\(x:A) (a:B). (op:B->B->B) ((f:A->B) (x:A)) (a:B))
          ((support:(B->B->B)->(A->B)->(A->bool)->A->bool) (op:B->B->B)
           (f:A->B)
          (s:A->bool))
          ((neutral:(B->B->B)->B) (op:B->B->B)) =
          (if (x:A) IN (s:A->bool)
           then (ITSET:(A->B->B)->(A->bool)->B->B)
                (\(x:A) (a:B). (op:B->B->B) ((f:A->B) (x:A)) (a:B))
                ((support:(B->B->B)->(A->B)->(A->bool)->A->bool)
                 (op:B->B->B)
                 (f:A->B)
                (s:A->bool))
                ((neutral:(B->B->B)->B) (op:B->B->B))
           else (op:B->B->B) ((neutral:(B->B->B)->B) (op:B->B->B))
                ((ITSET:(A->B->B)->(A->bool)->B->B)
                 (\(x:A) (a:B). (op:B->B->B) ((f:A->B) (x:A)) (a:B))
                 ((support:(B->B->B)->(A->B)->(A->bool)->A->bool)
                  (op:B->B->B)
                  (f:A->B)
                 (s:A->bool))
                ((neutral:(B->B->B)->B) (op:B->B->B)))) [19]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC)),3,12,11,10,14,15,17;
        qed
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [IN_SUPPORT])),3,12,11,10,14,19;
        ~((f:A->B) (x:A) = (neutral:(B->B->B)->B) (op:B->B->B))
        ==> (ITSET:(A->B->B)->(A->bool)->B->B)
            (\(x:A) (a:B). (op:B->B->B) ((f:A->B) (x:A)) (a:B))
            (if (f:A->B) (x:A) = (neutral:(B->B->B)->B) (op:B->B->B)
             then (support:(B->B->B)->(A->B)->(A->bool)->A->bool)
                  (op:B->B->B)
                  (f:A->B)
                  (s:A->bool)
             else (x:A) INSERT
                  (support:(B->B->B)->(A->B)->(A->bool)->A->bool)
                  (op:B->B->B)
                  (f:A->B)
                  (s:A->bool))
            ((neutral:(B->B->B)->B) (op:B->B->B)) =
            (if (x:A) IN (s:A->bool)
             then (ITSET:(A->B->B)->(A->bool)->B->B)
                  (\(x:A) (a:B). (op:B->B->B) ((f:A->B) (x:A)) (a:B))
                  ((support:(B->B->B)->(A->B)->(A->bool)->A->bool)
                   (op:B->B->B)
                   (f:A->B)
                  (s:A->bool))
                  ((neutral:(B->B->B)->B) (op:B->B->B))
             else (op:B->B->B) ((f:A->B) (x:A))
                  ((ITSET:(A->B->B)->(A->bool)->B->B)
                   (\(x:A) (a:B). (op:B->B->B) ((f:A->B) (x:A)) (a:B))
                   ((support:(B->B->B)->(A->B)->(A->bool)->A->bool)
                    (op:B->B->B)
                    (f:A->B)
                   (s:A->bool))
                  ((neutral:(B->B->B)->B) (op:B->B->B)))) [20]
        proof
          assume ~((f:A->B) (x:A) =
                   (neutral:(B->B->B)->B) (op:B->B->B)) [21];
        qed
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [IN_SUPPORT])),3,12,11,10,21;
        (ITSET:(A->B->B)->(A->bool)->B->B)
        (\(x:A) (a:B). (op:B->B->B) ((f:A->B) (x:A)) (a:B))
        (if (f:A->B) (x:A) = (neutral:(B->B->B)->B) (op:B->B->B)
         then (support:(B->B->B)->(A->B)->(A->bool)->A->bool)
              (op:B->B->B)
              (f:A->B)
              (s:A->bool)
         else (x:A) INSERT
              (support:(B->B->B)->(A->B)->(A->bool)->A->bool)
              (op:B->B->B)
              (f:A->B)
              (s:A->bool))
        ((neutral:(B->B->B)->B) (op:B->B->B)) =
        (if (x:A) IN (s:A->bool)
         then (ITSET:(A->B->B)->(A->bool)->B->B)
              (\(x:A) (a:B). (op:B->B->B) ((f:A->B) (x:A)) (a:B))
              ((support:(B->B->B)->(A->B)->(A->bool)->A->bool)
               (op:B->B->B)
               (f:A->B)
              (s:A->bool))
              ((neutral:(B->B->B)->B) (op:B->B->B))
         else (op:B->B->B) ((f:A->B) (x:A))
              ((ITSET:(A->B->B)->(A->bool)->B->B)
               (\(x:A) (a:B). (op:B->B->B) ((f:A->B) (x:A)) (a:B))
               ((support:(B->B->B)->(A->B)->(A->bool)->A->bool)
                (op:B->B->B)
                (f:A->B)
               (s:A->bool))
              ((neutral:(B->B->B)->B) (op:B->B->B)))) [22]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(f:A->B) x = neutral op"))),3,12,11,10,13,20;
        (if if (f:A->B) (x:A) = (neutral:(B->B->B)->B) (op:B->B->B)
            then (FINITE:(A->bool)->bool)
                 ((support:(B->B->B)->(A->B)->(A->bool)->A->bool)
                  (op:B->B->B)
                  (f:A->B)
                 (s:A->bool))
            else (FINITE:(A->bool)->bool)
                 ((x:A) INSERT
                  (support:(B->B->B)->(A->B)->(A->bool)->A->bool)
                  (op:B->B->B)
                  (f:A->B)
                  (s:A->bool))
         then (ITSET:(A->B->B)->(A->bool)->B->B)
              (\(x:A) (a:B). (op:B->B->B) ((f:A->B) (x:A)) (a:B))
              (if (f:A->B) (x:A) = (neutral:(B->B->B)->B) (op:B->B->B)
               then (support:(B->B->B)->(A->B)->(A->bool)->A->bool)
                    (op:B->B->B)
                    (f:A->B)
                    (s:A->bool)
               else (x:A) INSERT
                    (support:(B->B->B)->(A->B)->(A->bool)->A->bool)
                    (op:B->B->B)
                    (f:A->B)
                    (s:A->bool))
              ((neutral:(B->B->B)->B) (op:B->B->B))
         else (neutral:(B->B->B)->B) (op:B->B->B)) =
        (if (x:A) IN (s:A->bool)
         then (ITSET:(A->B->B)->(A->bool)->B->B)
              (\(x:A) (a:B). (op:B->B->B) ((f:A->B) (x:A)) (a:B))
              ((support:(B->B->B)->(A->B)->(A->bool)->A->bool)
               (op:B->B->B)
               (f:A->B)
              (s:A->bool))
              ((neutral:(B->B->B)->B) (op:B->B->B))
         else (op:B->B->B) ((f:A->B) (x:A))
              ((ITSET:(A->B->B)->(A->bool)->B->B)
               (\(x:A) (a:B). (op:B->B->B) ((f:A->B) (x:A)) (a:B))
               ((support:(B->B->B)->(A->B)->(A->bool)->A->bool)
                (op:B->B->B)
                (f:A->B)
               (s:A->bool))
              ((neutral:(B->B->B)->B) (op:B->B->B)))) [23]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SUPPORT_CLAUSES; FINITE_INSERT; COND_ID])),3,12,11,10,22;
        (if (FINITE:(A->bool)->bool)
            (if (f:A->B) (x:A) = (neutral:(B->B->B)->B) (op:B->B->B)
             then (support:(B->B->B)->(A->B)->(A->bool)->A->bool)
                  (op:B->B->B)
                  (f:A->B)
                  (s:A->bool)
             else (x:A) INSERT
                  (support:(B->B->B)->(A->B)->(A->bool)->A->bool)
                  (op:B->B->B)
                  (f:A->B)
                  (s:A->bool))
         then (ITSET:(A->B->B)->(A->bool)->B->B)
              (\(x:A) (a:B). (op:B->B->B) ((f:A->B) (x:A)) (a:B))
              (if (f:A->B) (x:A) = (neutral:(B->B->B)->B) (op:B->B->B)
               then (support:(B->B->B)->(A->B)->(A->bool)->A->bool)
                    (op:B->B->B)
                    (f:A->B)
                    (s:A->bool)
               else (x:A) INSERT
                    (support:(B->B->B)->(A->B)->(A->bool)->A->bool)
                    (op:B->B->B)
                    (f:A->B)
                    (s:A->bool))
              ((neutral:(B->B->B)->B) (op:B->B->B))
         else (neutral:(B->B->B)->B) (op:B->B->B)) =
        (if (x:A) IN (s:A->bool)
         then (ITSET:(A->B->B)->(A->bool)->B->B)
              (\(x:A) (a:B). (op:B->B->B) ((f:A->B) (x:A)) (a:B))
              ((support:(B->B->B)->(A->B)->(A->bool)->A->bool)
               (op:B->B->B)
               (f:A->B)
              (s:A->bool))
              ((neutral:(B->B->B)->B) (op:B->B->B))
         else (op:B->B->B) ((f:A->B) (x:A))
              ((ITSET:(A->B->B)->(A->bool)->B->B)
               (\(x:A) (a:B). (op:B->B->B) ((f:A->B) (x:A)) (a:B))
               ((support:(B->B->B)->(A->B)->(A->bool)->A->bool)
                (op:B->B->B)
                (f:A->B)
               (s:A->bool))
              ((neutral:(B->B->B)->B) (op:B->B->B)))) [24]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) ((o) LAND_CONV RATOR_CONV) LAND_CONV) [COND_RAND])),3,12,11,10,23;
      qed
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [iterate; SUPPORT_CLAUSES; FINITE_RULES])),3,12,11,10,24;
      (ITSET:(A->B->B)->(A->bool)->B->B)
      (\(x:A) (a:B). (op:B->B->B) ((f:A->B) (x:A)) (a:B))
      {}
      ((neutral:(B->B->B)->B) (op:B->B->B)) =
      (neutral:(B->B->B)->B) (op:B->B->B) /\
      (!(x:A) (s:A->bool).
           (FINITE:(A->bool)->bool) (s:A->bool)
           ==> (ITSET:(A->B->B)->(A->bool)->B->B)
               (\(x:A) (a:B). (op:B->B->B) ((f:A->B) (x:A)) (a:B))
               ((x:A) INSERT (s:A->bool))
               ((neutral:(B->B->B)->B) (op:B->B->B)) =
               (if (x:A) IN (s:A->bool)
                then (ITSET:(A->B->B)->(A->bool)->B->B)
                     (\(x:A) (a:B).
                          (op:B->B->B) ((f:A->B) (x:A)) (a:B))
                     (s:A->bool)
                     ((neutral:(B->B->B)->B) (op:B->B->B))
                else (\(x:A) (a:B).
                          (op:B->B->B) ((f:A->B) (x:A)) (a:B))
                     (x:A)
                     ((ITSET:(A->B->B)->(A->bool)->B->B)
                      (\(x:A) (a:B).
                           (op:B->B->B) ((f:A->B) (x:A)) (a:B))
                      (s:A->bool)
                     ((neutral:(B->B->B)->B) (op:B->B->B)))))
      ==> (iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B) {}
          (f:A->B) =
          (neutral:(B->B->B)->B) (op:B->B->B) /\
          (!(x:A) (s:A->bool).
               (FINITE:(A->bool)->bool)
               ((support:(B->B->B)->(A->B)->(A->bool)->A->bool)
                (op:B->B->B)
                (f:A->B)
               (s:A->bool))
               ==> (iterate:(B->B->B)->(A->bool)->(A->B)->B)
                   (op:B->B->B)
                   ((x:A) INSERT (s:A->bool))
                   (f:A->B) =
                   (if (x:A) IN (s:A->bool)
                    then (iterate:(B->B->B)->(A->bool)->(A->B)->B)
                         (op:B->B->B)
                         (s:A->bool)
                         (f:A->B)
                    else (op:B->B->B) ((f:A->B) (x:A))
                         ((iterate:(B->B->B)->(A->bool)->(A->B)->B)
                          (op:B->B->B)
                          (s:A->bool)
                         (f:A->B)))) [25]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 2 (REPEAT STRIP_TAC)),3,6,9;
      ((!(x:A) (y:A) (s:B).
            ~((x:A) = (y:A))
            ==> (\(x:A) (a:B). (op:B->B->B) ((f:A->B) (x:A)) (a:B))
                (x:A)
                ((\(x:A) (a:B). (op:B->B->B) ((f:A->B) (x:A)) (a:B))
                 (y:A)
                (s:B)) =
                (\(x:A) (a:B). (op:B->B->B) ((f:A->B) (x:A)) (a:B))
                (y:A)
                ((\(x:A) (a:B). (op:B->B->B) ((f:A->B) (x:A)) (a:B))
                 (x:A)
                (s:B)))
       ==> (ITSET:(A->B->B)->(A->bool)->B->B)
           (\(x:A) (a:B). (op:B->B->B) ((f:A->B) (x:A)) (a:B))
           {}
           ((neutral:(B->B->B)->B) (op:B->B->B)) =
           (neutral:(B->B->B)->B) (op:B->B->B) /\
           (!(x:A) (s:A->bool).
                (FINITE:(A->bool)->bool) (s:A->bool)
                ==> (ITSET:(A->B->B)->(A->bool)->B->B)
                    (\(x:A) (a:B). (op:B->B->B) ((f:A->B) (x:A)) (a:B))
                    ((x:A) INSERT (s:A->bool))
                    ((neutral:(B->B->B)->B) (op:B->B->B)) =
                    (if (x:A) IN (s:A->bool)
                     then (ITSET:(A->B->B)->(A->bool)->B->B)
                          (\(x:A) (a:B).
                               (op:B->B->B) ((f:A->B) (x:A)) (a:B))
                          (s:A->bool)
                          ((neutral:(B->B->B)->B) (op:B->B->B))
                     else (\(x:A) (a:B).
                               (op:B->B->B) ((f:A->B) (x:A)) (a:B))
                          (x:A)
                          ((ITSET:(A->B->B)->(A->bool)->B->B)
                           (\(x:A) (a:B).
                                (op:B->B->B) ((f:A->B) (x:A)) (a:B))
                           (s:A->bool)
                          ((neutral:(B->B->B)->B) (op:B->B->B))))))
      ==> (iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B) {}
          (f:A->B) =
          (neutral:(B->B->B)->B) (op:B->B->B) /\
          (!(x:A) (s:A->bool).
               (FINITE:(A->bool)->bool)
               ((support:(B->B->B)->(A->B)->(A->bool)->A->bool)
                (op:B->B->B)
                (f:A->B)
               (s:A->bool))
               ==> (iterate:(B->B->B)->(A->bool)->(A->B)->B)
                   (op:B->B->B)
                   ((x:A) INSERT (s:A->bool))
                   (f:A->B) =
                   (if (x:A) IN (s:A->bool)
                    then (iterate:(B->B->B)->(A->bool)->(A->B)->B)
                         (op:B->B->B)
                         (s:A->bool)
                         (f:A->B)
                    else (op:B->B->B) ((f:A->B) (x:A))
                         ((iterate:(B->B->B)->(A->bool)->(A->B)->B)
                          (op:B->B->B)
                          (s:A->bool)
                         (f:A->B)))) [26]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 2 (ANTS_TAC)),3,5,25;
    qed by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (ISPECL
     [parse_term "\\x a. (op:B->B->B) ((f:A->B)(x)) a";
     parse_term "neutral op :B"] FINITE_RECURSION)),3,26;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [AND_FORALL_THM]),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

let ITERATE_CLAUSES = Miz3_inline.prove
 (`!op. monoidal op
        ==> (!(f:A->C). iterate op {} f = neutral op) /\
            (!(f:B->C) x s.
                FINITE(s)
                ==> (iterate op (x INSERT s) f =
                     if x IN s then iterate op s f
                     else op (f x) (iterate op s f)))`,
  ("@binding:iterate.ml:394:4:ITERATE_CLAUSES:0", {miz|!op. (monoidal op
==> (forall (f :A->C). iterate op {} (f :A->C) = neutral op) /\
    (forall f x (s :B->bool).
         FINITE (s :B->bool)
         ==> iterate op (x INSERT (s :B->bool)) f =
             (if x IN (s :B->bool)
              then iterate op (s :B->bool) f
              else op (f x) (iterate op (s :B->bool) f)))) by SIMP_TAC [ITERATE_CLAUSES_GEN; FINITE_SUPPORT];
|miz}));;

let ITERATE_UNION = Miz3_inline.prove
 (`!op. monoidal op
        ==> !(f:A->B) s t.
                FINITE s /\ FINITE t /\ DISJOINT s t
                ==> (iterate op (s UNION t) f =
                     op (iterate op s f) (iterate op t f))`,
  ("@binding:iterate.ml:404:4:ITERATE_UNION:0", {miz|!(op:B->B->B).
    (monoidal:(B->B->B)->bool) (op:B->B->B)
    ==> (!(f:A->B) (s:A->bool) (t:A->bool).
             (FINITE:(A->bool)->bool) (s:A->bool) /\
             (FINITE:(A->bool)->bool) (t:A->bool) /\
             (DISJOINT:(A->bool)->(A->bool)->bool) (s:A->bool)
             (t:A->bool)
             ==> (iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
                 ((s:A->bool) UNION (t:A->bool))
                 (f:A->B) =
                 (op:B->B->B)
                 ((iterate:(B->B->B)->(A->bool)->(A->B)->B)
                  (op:B->B->B)
                  (s:A->bool)
                 (f:A->B))
                 ((iterate:(B->B->B)->(A->bool)->(A->B)->B)
                  (op:B->B->B)
                  (t:A->bool)
                 (f:A->B))) [1]
proof
  let op be B->B->B;
  (monoidal:(B->B->B)->bool) (op:B->B->B)
  ==> (!(f:A->B) (s:A->bool) (t:A->bool).
           (FINITE:(A->bool)->bool) (s:A->bool) /\
           (FINITE:(A->bool)->bool) (t:A->bool) /\
           (DISJOINT:(A->bool)->(A->bool)->bool) (s:A->bool)
           (t:A->bool)
           ==> (iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
               ((s:A->bool) UNION (t:A->bool))
               (f:A->B) =
               (op:B->B->B)
               ((iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
                (s:A->bool)
               (f:A->B))
               ((iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
                (t:A->bool)
               (f:A->B))) [2]
  proof
    assume (monoidal:(B->B->B)->bool) (op:B->B->B) [3];
    !(f:A->B) (s:A->bool) (t:A->bool).
        (FINITE:(A->bool)->bool) (s:A->bool) /\
        (FINITE:(A->bool)->bool) (t:A->bool) /\
        (DISJOINT:(A->bool)->(A->bool)->bool) (s:A->bool) (t:A->bool)
        ==> (iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
            ((s:A->bool) UNION (t:A->bool))
            (f:A->B) =
            (op:B->B->B)
            ((iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
             (s:A->bool)
            (f:A->B))
            ((iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
             (t:A->bool)
            (f:A->B)) [4]
    proof
      let f be A->B;
      !(s:A->bool) (t:A->bool).
          (FINITE:(A->bool)->bool) (s:A->bool) /\
          (FINITE:(A->bool)->bool) (t:A->bool) /\
          (DISJOINT:(A->bool)->(A->bool)->bool) (s:A->bool) (t:A->bool)
          ==> (iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
              ((s:A->bool) UNION (t:A->bool))
              (f:A->B) =
              (op:B->B->B)
              ((iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
               (s:A->bool)
              (f:A->B))
              ((iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
               (t:A->bool)
              (f:A->B)) [5]
      proof
        let s be A->bool;
        (FINITE:(A->bool)->bool) (s:A->bool)
        ==> (!(t:A->bool).
                 (FINITE:(A->bool)->bool) (t:A->bool)
                 ==> (DISJOINT:(A->bool)->(A->bool)->bool) (s:A->bool)
                     (t:A->bool)
                 ==> (iterate:(B->B->B)->(A->bool)->(A->B)->B)
                     (op:B->B->B)
                     ((s:A->bool) UNION (t:A->bool))
                     (f:A->B) =
                     (op:B->B->B)
                     ((iterate:(B->B->B)->(A->bool)->(A->B)->B)
                      (op:B->B->B)
                      (s:A->bool)
                     (f:A->B))
                     ((iterate:(B->B->B)->(A->bool)->(A->B)->B)
                      (op:B->B->B)
                      (t:A->bool)
                     (f:A->B))) [6]
        proof
          assume (FINITE:(A->bool)->bool) (s:A->bool) [7];
          ((DISJOINT:(A->bool)->(A->bool)->bool) (s:A->bool) {}
           ==> (iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
               (s:A->bool)
               (f:A->B) =
               (op:B->B->B)
               ((iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
                (s:A->bool)
               (f:A->B))
               ((neutral:(B->B->B)->B) (op:B->B->B))) /\
          (!(x:A) (t:A->bool).
               ((DISJOINT:(A->bool)->(A->bool)->bool) (s:A->bool)
                (t:A->bool)
                ==> (iterate:(B->B->B)->(A->bool)->(A->B)->B)
                    (op:B->B->B)
                    ((s:A->bool) UNION (t:A->bool))
                    (f:A->B) =
                    (op:B->B->B)
                    ((iterate:(B->B->B)->(A->bool)->(A->B)->B)
                     (op:B->B->B)
                     (s:A->bool)
                    (f:A->B))
                    ((iterate:(B->B->B)->(A->bool)->(A->B)->B)
                     (op:B->B->B)
                     (t:A->bool)
                    (f:A->B))) /\
               ~((x:A) IN (t:A->bool)) /\
               (FINITE:(A->bool)->bool) (t:A->bool)
               ==> ~((x:A) IN (s:A->bool)) /\
                   (DISJOINT:(A->bool)->(A->bool)->bool) (s:A->bool)
                   (t:A->bool)
               ==> (op:B->B->B) ((f:A->B) (x:A))
                   ((op:B->B->B)
                    ((iterate:(B->B->B)->(A->bool)->(A->B)->B)
                     (op:B->B->B)
                     (s:A->bool)
                    (f:A->B))
                   ((iterate:(B->B->B)->(A->bool)->(A->B)->B)
                    (op:B->B->B)
                    (t:A->bool)
                   (f:A->B))) =
                   (op:B->B->B)
                   ((iterate:(B->B->B)->(A->bool)->(A->B)->B)
                    (op:B->B->B)
                    (s:A->bool)
                   (f:A->B))
                   ((op:B->B->B) ((f:A->B) (x:A))
                   ((iterate:(B->B->B)->(A->bool)->(A->B)->B)
                    (op:B->B->B)
                    (t:A->bool)
                   (f:A->B)))) [8]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [monoidal]),3,7;
          ((DISJOINT:(A->bool)->(A->bool)->bool) (s:A->bool) {}
           ==> (iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
               ((s:A->bool) UNION {})
               (f:A->B) =
               (op:B->B->B)
               ((iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
                (s:A->bool)
               (f:A->B))
               ((iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
                {}
               (f:A->B))) /\
          (!(x:A) (t:A->bool).
               ((DISJOINT:(A->bool)->(A->bool)->bool) (s:A->bool)
                (t:A->bool)
                ==> (iterate:(B->B->B)->(A->bool)->(A->B)->B)
                    (op:B->B->B)
                    ((s:A->bool) UNION (t:A->bool))
                    (f:A->B) =
                    (op:B->B->B)
                    ((iterate:(B->B->B)->(A->bool)->(A->B)->B)
                     (op:B->B->B)
                     (s:A->bool)
                    (f:A->B))
                    ((iterate:(B->B->B)->(A->bool)->(A->B)->B)
                     (op:B->B->B)
                     (t:A->bool)
                    (f:A->B))) /\
               ~((x:A) IN (t:A->bool)) /\
               (FINITE:(A->bool)->bool) (t:A->bool)
               ==> (DISJOINT:(A->bool)->(A->bool)->bool) (s:A->bool)
                   ((x:A) INSERT (t:A->bool))
               ==> (iterate:(B->B->B)->(A->bool)->(A->B)->B)
                   (op:B->B->B)
                   ((s:A->bool) UNION (x:A) INSERT (t:A->bool))
                   (f:A->B) =
                   (op:B->B->B)
                   ((iterate:(B->B->B)->(A->bool)->(A->B)->B)
                    (op:B->B->B)
                    (s:A->bool)
                   (f:A->B))
                   ((iterate:(B->B->B)->(A->bool)->(A->B)->B)
                    (op:B->B->B)
                    ((x:A) INSERT (t:A->bool))
                   (f:A->B))) [9]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"(s UNION (x INSERT t) = x INSERT (s UNION t)) /\\\\\\n     (DISJOINT s (x INSERT t) <=> ~(x IN s) /\\\\ DISJOINT s t)\"),\n      (SET_TAC [])) in\nASM_SIMP_TAC\n  [ITERATE_CLAUSES; IN_UNION; UNION_EMPTY; REAL_ADD_RID; lemma; FINITE_UNION]"),3,7,8;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),3,7,9;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),3,6;
    qed by MIZ3_HOL_BRANCHES [""] 1 (GEN_TAC),3,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (GEN_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz}));;

let ITERATE_UNION_GEN = Miz3_inline.prove
 (`!op. monoidal op
        ==> !(f:A->B) s t. FINITE(support op f s) /\ FINITE(support op f t) /\
                           DISJOINT (support op f s) (support op f t)
                           ==> (iterate op (s UNION t) f =
                                op (iterate op s f) (iterate op t f))`,
  ("@binding:iterate.ml:421:4:ITERATE_UNION_GEN:0", {miz|!op. (monoidal op
==> (forall (f :A->B) s t.
         FINITE (support op (f :A->B) s) /\
         FINITE (support op (f :A->B) t) /\
         DISJOINT (support op (f :A->B) s) (support op (f :A->B) t)
         ==> iterate op (s UNION t) (f :A->B) =
             op (iterate op s (f :A->B)) (iterate op t (f :A->B)))) by (ONCE_REWRITE_TAC [GSYM ITERATE_SUPPORT] THEN SIMP_TAC [SUPPORT_CLAUSES; ITERATE_UNION]);
|miz}));;

let ITERATE_DIFF = Miz3_inline.prove
 (`!op. monoidal op
        ==> !(f:A->B) s t.
                FINITE s /\ t SUBSET s
                ==> (op (iterate op (s DIFF t) f) (iterate op t f) =
                     iterate op s f)`,
  ("@binding:iterate.ml:430:4:ITERATE_DIFF:0", {miz|!(op:B->B->B).
    (monoidal:(B->B->B)->bool) (op:B->B->B)
    ==> (!(f:A->B) (s:A->bool) (t:A->bool).
             (FINITE:(A->bool)->bool) (s:A->bool) /\
             (t:A->bool) SUBSET (s:A->bool)
             ==> (op:B->B->B)
                 ((iterate:(B->B->B)->(A->bool)->(A->B)->B)
                  (op:B->B->B)
                  ((s:A->bool) DIFF (t:A->bool))
                 (f:A->B))
                 ((iterate:(B->B->B)->(A->bool)->(A->B)->B)
                  (op:B->B->B)
                  (t:A->bool)
                 (f:A->B)) =
                 (iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
                 (s:A->bool)
                 (f:A->B)) [1] by exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"t SUBSET s ==> (s = (s DIFF t) UNION t) /\\\\ DISJOINT (s DIFF t) t\"),\n      (SET_TAC [])) in\nMESON_TAC [lemma; ITERATE_UNION; FINITE_UNION; FINITE_SUBSET; SUBSET_DIFF]";
|miz}));;

let ITERATE_DIFF_GEN = Miz3_inline.prove
 (`!op. monoidal op
        ==> !f:A->B s t. FINITE (support op f s) /\
                         (support op f t) SUBSET (support op f s)
                         ==> (op (iterate op (s DIFF t) f) (iterate op t f) =
                              iterate op s f)`,
  ("@binding:iterate.ml:441:4:ITERATE_DIFF_GEN:0", {miz|!op. (monoidal op
==> (forall (f :A->B) s t.
         FINITE (support op (f :A->B) s) /\
         support op (f :A->B) t SUBSET support op (f :A->B) s
         ==> op (iterate op (s DIFF t) (f :A->B))
             (iterate op t (f :A->B)) =
             iterate op s (f :A->B))) by (ONCE_REWRITE_TAC [GSYM ITERATE_SUPPORT] THEN SIMP_TAC [SUPPORT_CLAUSES; ITERATE_DIFF]);
|miz}));;

let ITERATE_INCL_EXCL = Miz3_inline.prove
 (`!op. monoidal op
        ==> !s t (f:A->B).
                FINITE s /\ FINITE t
                ==> op (iterate op s f) (iterate op t f) =
                    op (iterate op (s UNION t) f)
                       (iterate op (s INTER t) f)`,
  ("@binding:iterate.ml:450:4:ITERATE_INCL_EXCL:0", {miz|!(op:B->B->B). (monoidal op
==> (forall (s :A->bool) t f.
         FINITE (s :A->bool) /\ FINITE t
         ==> op (iterate op (s :A->bool) f) (iterate op t f) =
             op (iterate op ((s :A->bool) UNION t) f)
             (iterate op ((s :A->bool) INTER t) f)))
proof
  let op be B->B->B;
  assume monoidal op [hyp];
  let s t be A->bool;
  let f be A->B;
  assume FINITE s /\ FINITE t [hyp2];
  op (op (iterate op (s DIFF t) f) (iterate op (s INTER t) f))
  (op (iterate op (t DIFF s) f) (iterate op (s INTER t) f)) =
  op
  (op (op (iterate op (s DIFF t) f) (iterate op (t DIFF s) f))
  (iterate op (s INTER t) f))
  (iterate op (s INTER t) f) [sufficient4] by FIRST_X_ASSUM (fun th -> REWRITE_TAC [MATCH_MP MONOIDAL_AC th]), hyp, hyp2;
  op (iterate op (s DIFF t UNION s INTER t) f)
  (iterate op (t DIFF s UNION s INTER t) f) =
  op (iterate op ((s DIFF t UNION t DIFF s) UNION s INTER t) f)
  (iterate op (s INTER t) f) [sufficient3] by ASM_SIMP_TAC
    [ITERATE_UNION;
    FINITE_UNION;
    FINITE_DIFF;
    FINITE_INTER;
    SET_RULE `DISJOINT (s DIFF s' UNION s' DIFF s) (s INTER s')`;
    SET_RULE `DISJOINT (s DIFF s') (s' DIFF s)`;
    SET_RULE `DISJOINT (s DIFF s') (s' INTER s)`;
    SET_RULE `DISJOINT (s DIFF s') (s INTER s')`], hyp, hyp2, sufficient4;
  op (iterate op (s DIFF t UNION s INTER t) f) (iterate op t f) =
  op (iterate op ((s DIFF t UNION t DIFF s) UNION s INTER t) f)
  (iterate op (s INTER t) f) [sufficient2] by GEN_REWRITE_TAC ((o) ((o) LAND_CONV RAND_CONV) ONCE_DEPTH_CONV)
    [SET_RULE `t:A->bool = t DIFF s UNION s INTER t`], hyp, hyp2, sufficient3;
  op (iterate op s f) (iterate op t f) =
  op (iterate op ((s DIFF t UNION t DIFF s) UNION s INTER t) f)
  (iterate op (s INTER t) f) [sufficient] by GEN_REWRITE_TAC ((o) ((o) LAND_CONV LAND_CONV) ONCE_DEPTH_CONV)
    [SET_RULE `s:A->bool = s DIFF t UNION s INTER t`], hyp, hyp2, sufficient2;
qed by ONCE_REWRITE_TAC
  [SET_RULE
     `a UNION b = ((a DIFF b) UNION (b DIFF a)) UNION (a INTER b)`], sufficient;
|miz}));;

let ITERATE_CLOSED = Miz3_inline.prove
 (`!op. monoidal op
        ==> !P. P(neutral op) /\ (!x y. P x /\ P y ==> P (op x y))
                ==> !f:A->B s. (!x. x IN s /\ ~(f x = neutral op) ==> P(f x))
                               ==> P(iterate op s f)`,
  ("@binding:iterate.ml:471:4:ITERATE_CLOSED:0", {miz|!(op:B->B->B).
    (monoidal:(B->B->B)->bool) (op:B->B->B)
    ==> (!(P:B->bool).
             (P:B->bool) ((neutral:(B->B->B)->B) (op:B->B->B)) /\
             (!(x:B) (y:B).
                  (P:B->bool) (x:B) /\ (P:B->bool) (y:B)
                  ==> (P:B->bool) ((op:B->B->B) (x:B) (y:B)))
             ==> (!(f:A->B) (s:A->bool).
                      (!(x:A).
                           (x:A) IN (s:A->bool) /\
                           ~((f:A->B) (x:A) =
                             (neutral:(B->B->B)->B) (op:B->B->B))
                           ==> (P:B->bool) ((f:A->B) (x:A)))
                      ==> (P:B->bool)
                          ((iterate:(B->B->B)->(A->bool)->(A->B)->B)
                           (op:B->B->B)
                           (s:A->bool)
                          (f:A->B)))) [1]
proof
  !(P:B->bool) (op:B->B->B) (s:A->bool) (f:A->B).
      (!(x:A).
           (x:A) IN (s:A->bool) /\
           ~((f:A->B) (x:A) = (neutral:(B->B->B)->B) (op:B->B->B))
           ==> (P:B->bool) ((f:A->B) (x:A)))
      ==> (!(x:B) (y:B).
               (P:B->bool) (x:B) /\ (P:B->bool) (y:B)
               ==> (P:B->bool) ((op:B->B->B) (x:B) (y:B)))
      ==> (P:B->bool) ((neutral:(B->B->B)->B) (op:B->B->B))
      ==> (monoidal:(B->B->B)->bool) (op:B->B->B)
      ==> (P:B->bool)
          ((iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
           (s:A->bool)
          (f:A->B)) [2]
  proof
    let P be B->bool;
    let op be B->B->B;
    let s be A->bool;
    let f be A->B;
    assume !(x:A).
               (x:A) IN (s:A->bool) /\
               ~((f:A->B) (x:A) = (neutral:(B->B->B)->B) (op:B->B->B))
               ==> (P:B->bool) ((f:A->B) (x:A)) [3];
    assume !(x:B) (y:B).
               (P:B->bool) (x:B) /\ (P:B->bool) (y:B)
               ==> (P:B->bool) ((op:B->B->B) (x:B) (y:B)) [4];
    assume (P:B->bool) ((neutral:(B->B->B)->B) (op:B->B->B)) [5];
    assume (monoidal:(B->B->B)->bool) (op:B->B->B) [6];
    (FINITE:(A->bool)->bool)
    ((support:(B->B->B)->(A->B)->(A->bool)->A->bool) (op:B->B->B)
     (f:A->B)
    (s:A->bool))
    ==> (monoidal:(B->B->B)->bool) (op:B->B->B)
    ==> (P:B->bool) ((neutral:(B->B->B)->B) (op:B->B->B))
    ==> (!(x:B) (y:B).
             (P:B->bool) (x:B) /\ (P:B->bool) (y:B)
             ==> (P:B->bool) ((op:B->B->B) (x:B) (y:B)))
    ==> (!(x:A).
             (x:A) IN
             (support:(B->B->B)->(A->B)->(A->bool)->A->bool)
             (op:B->B->B)
             (f:A->B)
             (s:A->bool)
             ==> (P:B->bool) ((f:A->B) (x:A)))
    ==> (P:B->bool)
        ((iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
         ((support:(B->B->B)->(A->B)->(A->bool)->A->bool) (op:B->B->B)
          (f:A->B)
         (s:A->bool))
        (f:A->B)) [7]
    proof
      assume (FINITE:(A->bool)->bool)
             ((support:(B->B->B)->(A->B)->(A->bool)->A->bool)
             (op:B->B->B)
             (f:A->B)
             (s:A->bool)) [8];
      ((monoidal:(B->B->B)->bool) (op:B->B->B)
       ==> (P:B->bool) ((neutral:(B->B->B)->B) (op:B->B->B))
       ==> (!(x:B) (y:B).
                (P:B->bool) (x:B) /\ (P:B->bool) (y:B)
                ==> (P:B->bool) ((op:B->B->B) (x:B) (y:B)))
       ==> (!(x:A). (x:A) IN {} ==> (P:B->bool) ((f:A->B) (x:A)))
       ==> (P:B->bool)
           ((iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B) {}
           (f:A->B))) /\
      (!(x:A) (s:A->bool).
           ((monoidal:(B->B->B)->bool) (op:B->B->B)
            ==> (P:B->bool) ((neutral:(B->B->B)->B) (op:B->B->B))
            ==> (!(x:B) (y:B).
                     (P:B->bool) (x:B) /\ (P:B->bool) (y:B)
                     ==> (P:B->bool) ((op:B->B->B) (x:B) (y:B)))
            ==> (!(x:A).
                     (x:A) IN (s:A->bool)
                     ==> (P:B->bool) ((f:A->B) (x:A)))
            ==> (P:B->bool)
                ((iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
                 (s:A->bool)
                (f:A->B))) /\
           ~((x:A) IN (s:A->bool)) /\
           (FINITE:(A->bool)->bool) (s:A->bool)
           ==> (monoidal:(B->B->B)->bool) (op:B->B->B)
           ==> (P:B->bool) ((neutral:(B->B->B)->B) (op:B->B->B))
           ==> (!(x:B) (y:B).
                    (P:B->bool) (x:B) /\ (P:B->bool) (y:B)
                    ==> (P:B->bool) ((op:B->B->B) (x:B) (y:B)))
           ==> (!(x':A).
                    (x':A) IN (x:A) INSERT (s:A->bool)
                    ==> (P:B->bool) ((f:A->B) (x':A)))
           ==> (P:B->bool)
               ((iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
                ((x:A) INSERT (s:A->bool))
               (f:A->B))) [9]
        from ASM_SIMP_TAC [ITERATE_CLAUSES; FINITE_INSERT; IN_INSERT];
      !(s:A->bool).
          (FINITE:(A->bool)->bool) (s:A->bool)
          ==> (monoidal:(B->B->B)->bool) (op:B->B->B)
          ==> (P:B->bool) ((neutral:(B->B->B)->B) (op:B->B->B))
          ==> (!(x:B) (y:B).
                   (P:B->bool) (x:B) /\ (P:B->bool) (y:B)
                   ==> (P:B->bool) ((op:B->B->B) (x:B) (y:B)))
          ==> (!(x:A).
                   (x:A) IN (s:A->bool)
                   ==> (P:B->bool) ((f:A->B) (x:A)))
          ==> (P:B->bool)
              ((iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
               (s:A->bool)
              (f:A->B)) [10]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),9;
      (FINITE:(A->bool)->bool)
      ((support:(B->B->B)->(A->B)->(A->bool)->A->bool) (op:B->B->B)
       (f:A->B)
      (s:A->bool))
      ==> (monoidal:(B->B->B)->bool) (op:B->B->B)
      ==> (P:B->bool) ((neutral:(B->B->B)->B) (op:B->B->B))
      ==> (!(x:B) (y:B).
               (P:B->bool) (x:B) /\ (P:B->bool) (y:B)
               ==> (P:B->bool) ((op:B->B->B) (x:B) (y:B)))
      ==> (!(x:A).
               (x:A) IN
               (support:(B->B->B)->(A->B)->(A->bool)->A->bool)
               (op:B->B->B)
               (f:A->B)
               (s:A->bool)
               ==> (P:B->bool) ((f:A->B) (x:A)))
      ==> (P:B->bool)
          ((iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
           ((support:(B->B->B)->(A->B)->(A->bool)->A->bool)
            (op:B->B->B)
            (f:A->B)
           (s:A->bool))
          (f:A->B)) [11]
        by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "support op (f:A->B) s"), (parse_term "s:A->bool"))),10;
      (monoidal:(B->B->B)->bool) (op:B->B->B)
      ==> (P:B->bool) ((neutral:(B->B->B)->B) (op:B->B->B))
      ==> (!(x:B) (y:B).
               (P:B->bool) (x:B) /\ (P:B->bool) (y:B)
               ==> (P:B->bool) ((op:B->B->B) (x:B) (y:B)))
      ==> (!(x:A).
               (x:A) IN
               (support:(B->B->B)->(A->B)->(A->bool)->A->bool)
               (op:B->B->B)
               (f:A->B)
               (s:A->bool)
               ==> (P:B->bool) ((f:A->B) (x:A)))
      ==> (P:B->bool)
          ((iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
           ((support:(B->B->B)->(A->B)->(A->bool)->A->bool)
            (op:B->B->B)
            (f:A->B)
           (s:A->bool))
          (f:A->B)) [12]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),8,11;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC []),8,12;
    ~(FINITE:(A->bool)->bool)
     ((support:(B->B->B)->(A->B)->(A->bool)->A->bool) (op:B->B->B)
      (f:A->B)
     (s:A->bool))
    ==> (monoidal:(B->B->B)->bool) (op:B->B->B)
    ==> (P:B->bool) ((neutral:(B->B->B)->B) (op:B->B->B))
    ==> (!(x:B) (y:B).
             (P:B->bool) (x:B) /\ (P:B->bool) (y:B)
             ==> (P:B->bool) ((op:B->B->B) (x:B) (y:B)))
    ==> (!(x:A).
             (x:A) IN
             (support:(B->B->B)->(A->B)->(A->bool)->A->bool)
             (op:B->B->B)
             (f:A->B)
             (s:A->bool)
             ==> (P:B->bool) ((f:A->B) (x:A)))
    ==> (P:B->bool) ((neutral:(B->B->B)->B) (op:B->B->B)) [13]
    proof
      assume ~(FINITE:(A->bool)->bool)
             ((support:(B->B->B)->(A->B)->(A->bool)->A->bool) (op:B->B->B)
             (f:A->B)
             (s:A->bool)) [14];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC []),14;
    (monoidal:(B->B->B)->bool) (op:B->B->B)
    ==> (P:B->bool) ((neutral:(B->B->B)->B) (op:B->B->B))
    ==> (!(x:B) (y:B).
             (P:B->bool) (x:B) /\ (P:B->bool) (y:B)
             ==> (P:B->bool) ((op:B->B->B) (x:B) (y:B)))
    ==> (!(x:A).
             (x:A) IN
             (support:(B->B->B)->(A->B)->(A->bool)->A->bool)
             (op:B->B->B)
             (f:A->B)
             (s:A->bool)
             ==> (P:B->bool) ((f:A->B) (x:A)))
    ==> (P:B->bool)
        (if (FINITE:(A->bool)->bool)
            ((support:(B->B->B)->(A->B)->(A->bool)->A->bool)
             (op:B->B->B)
             (f:A->B)
            (s:A->bool))
         then (iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
              ((support:(B->B->B)->(A->B)->(A->bool)->A->bool)
               (op:B->B->B)
               (f:A->B)
              (s:A->bool))
              (f:A->B)
         else (neutral:(B->B->B)->B) (op:B->B->B)) [15]
      by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),7,13;
    (monoidal:(B->B->B)->bool) (op:B->B->B)
    ==> (P:B->bool) ((neutral:(B->B->B)->B) (op:B->B->B))
    ==> (!(x:B) (y:B).
             (P:B->bool) (x:B) /\ (P:B->bool) (y:B)
             ==> (P:B->bool) ((op:B->B->B) (x:B) (y:B)))
    ==> (!(x:A).
             (x:A) IN (s:A->bool) /\
             ~((f:A->B) (x:A) = (neutral:(B->B->B)->B) (op:B->B->B))
             ==> (P:B->bool) ((f:A->B) (x:A)))
    ==> (P:B->bool)
        (if (FINITE:(A->bool)->bool)
            ((support:(B->B->B)->(A->B)->(A->bool)->A->bool)
             (op:B->B->B)
             (f:A->B)
            (s:A->bool))
         then (iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
              ((support:(B->B->B)->(A->B)->(A->bool)->A->bool)
               (op:B->B->B)
               (f:A->B)
              (s:A->bool))
              (f:A->B)
         else (neutral:(B->B->B)->B) (op:B->B->B)) [16]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM IN_SUPPORT]),15;
    (P:B->bool)
    (if (FINITE:(A->bool)->bool)
        ((support:(B->B->B)->(A->B)->(A->bool)->A->bool) (op:B->B->B)
         (f:A->B)
        (s:A->bool))
     then (iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
          ((support:(B->B->B)->(A->B)->(A->bool)->A->bool) (op:B->B->B)
           (f:A->B)
          (s:A->bool))
          (f:A->B)
     else (neutral:(B->B->B)->B) (op:B->B->B)) [17]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),6,5,4,3,16;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ITERATE_EXPAND_CASES]),6,5,4,3,17;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let ITERATE_RELATED = Miz3_inline.prove
 (`!op. monoidal op
        ==> !R. R (neutral op) (neutral op) /\
                (!x1 y1 x2 y2. R x1 x2 /\ R y1 y2 ==> R (op x1 y1) (op x2 y2))
                ==> !f:A->B g s.
                      FINITE s /\
                      (!x. x IN s ==> R (f x) (g x))
                      ==> R (iterate op s f) (iterate op s g)`,
  ("@binding:iterate.ml:483:4:ITERATE_RELATED:0", {miz|!(op:B->B->B). (monoidal op
==> (forall R.
         R (neutral op) (neutral op) /\
         (forall x1 y1 x2 y2.
              R x1 x2 /\ R y1 y2 ==> R (op x1 y1) (op x2 y2))
         ==> (forall f g (s :A->bool).
                  FINITE (s :A->bool) /\
                  (forall x. x IN (s :A->bool) ==> R (f x) (g x))
                  ==> R (iterate op (s :A->bool) f)
                      (iterate op (s :A->bool) g))))
proof
  let op be B->B->B;
  assume monoidal op [hyp];
  let R be B->B->bool;
  assume R (neutral op) (neutral op) /\
  (forall x1 y1 x2 y2. R x1 x2 /\ R y1 y2 ==> R (op x1 y1) (op x2 y2)) [hyp2];
  let f be A->B;
  let g be A->B;
  ((forall x. x IN {} ==> R (f x) (g x))
   ==> R (iterate op {} f) (iterate op {} g)) /\
  (forall x s.
       ((forall x. x IN s ==> R (f x) (g x))
        ==> R (iterate op s f) (iterate op s g)) /\
       ~(x IN s) /\
       FINITE s
       ==> (forall x'. x' IN x INSERT s ==> R (f x') (g x'))
       ==> R (iterate op (x INSERT s) f) (iterate op (x INSERT s) g)) [sufficient2] by ASM_SIMP_TAC [ITERATE_CLAUSES; FINITE_INSERT; IN_INSERT], hyp, hyp2;
  forall s.
      FINITE s
      ==> (forall x. x IN s ==> R (f x) (g x))
      ==> R (iterate op s f) (iterate op s g) [sufficient] by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let ITERATE_EQ_NEUTRAL = Miz3_inline.prove
 (`!op. monoidal op
        ==> !f:A->B s. (!x. x IN s ==> (f(x) = neutral op))
                       ==> (iterate op s f = neutral op)`,
  ("@binding:iterate.ml:496:4:ITERATE_EQ_NEUTRAL:0", {miz|!(op:B->B->B). (monoidal op
==> (forall f s.
         (forall (x :A). (x :A) IN s ==> f (x :A) = neutral op)
         ==> iterate op s f = neutral op))
proof
  let op be B->B->B;
  assume monoidal op [hyp];
  let f be A->B;
  let s be A->bool;
  assume forall x. x IN s ==> f x = neutral op [hyp2];
  support op f s = {} [fact] by ASM_MESON_TAC [EXTENSION; NOT_IN_EMPTY; IN_SUPPORT], hyp, hyp2;
qed by ASM_MESON_TAC [ITERATE_CLAUSES; FINITE_RULES; ITERATE_SUPPORT], hyp, hyp2, fact;
|miz}));;

let ITERATE_SING = Miz3_inline.prove
 (`!op. monoidal op ==> !f:A->B x. (iterate op {x} f = f x)`,
  ("@binding:iterate.ml:505:4:ITERATE_SING:0", {miz|!(op:B->B->B). (monoidal op ==> (forall f (x :A). iterate op {(x :A)} f = f (x :A))) by (SIMP_TAC [ITERATE_CLAUSES; FINITE_RULES; NOT_IN_EMPTY] THEN MESON_TAC [monoidal]);
|miz}));;

let ITERATE_CLOSED_NONEMPTY = Miz3_inline.prove
 (`!op. monoidal op
        ==> !P. (!x y. P x /\ P y ==> P (op x y))
                ==> !f:A->B s. FINITE s /\ ~(s = {}) /\
                               (!x. x IN s ==> P(f x))
                               ==> P(iterate op s f)`,
  ("@binding:iterate.ml:510:4:ITERATE_CLOSED_NONEMPTY:0", {miz|!(op:B->B->B). (monoidal op
==> (forall P.
         (forall x y. P x /\ P y ==> P (op x y))
         ==> (forall f (s :A->bool).
                  FINITE (s :A->bool) /\
                  ~((s :A->bool) = {}) /\
                  (forall x. x IN (s :A->bool) ==> P (f x))
                  ==> P (iterate op (s :A->bool) f))))
proof
  let op be B->B->B;
  assume monoidal op [hyp];
  let P be B->bool;
  assume forall x y. P x /\ P y ==> P (op x y) [hyp2];
  let f be A->B;
  forall s.
      FINITE s
      ==> ~(s = {})
      ==> (forall x. x IN s ==> P (f x))
      ==> P (iterate op s f) [sufficient]
  proof
    ((((/\) :bool->bool->bool)
      ((((==>) :bool->bool->bool)
        (((~) :bool->bool)
         ((((=) :(A->bool)->(A->bool)->bool) (EMPTY :A->bool))
          (EMPTY :A->bool))))
       ((((==>) :bool->bool->bool)
         (((!) :(A->bool)->bool)
          (\(x :A).
           ((((==>) :bool->bool->bool)
             ((((IN) :A->(A->bool)->bool) (x :A)) (EMPTY :A->bool)))
            ((P :B->bool) ((f :A->B) (x :A)))))))
        ((P :B->bool)
         ((((iterate :(B->B->B)->(A->bool)->(A->B)->B) (op :B->B->B))
           (EMPTY :A->bool)) (f :A->B))))))
     (((!) :(A->bool)->bool)
      (\(x :A).
       (((!) :((A->bool)->bool)->bool)
        (\(s :A->bool).
         ((((==>) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             ((((==>) :bool->bool->bool)
               (((~) :bool->bool)
                ((((=) :(A->bool)->(A->bool)->bool) (s :A->bool))
                 (EMPTY :A->bool))))
              ((((==>) :bool->bool->bool)
                (((!) :(A->bool)->bool)
                 (\(x :A).
                  ((((==>) :bool->bool->bool)
                    ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))
                   ((P :B->bool) ((f :A->B) (x :A)))))))
               ((P :B->bool)
                ((((iterate :(B->B->B)->(A->bool)->(A->B)->B)
                   (op :B->B->B)) (s :A->bool)) (f :A->B))))))
            ((((/\) :bool->bool->bool)
              (((~) :bool->bool)
               ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool))))
             ((FINITE :(A->bool)->bool) (s :A->bool)))))
          ((((==>) :bool->bool->bool)
            (((~) :bool->bool)
             ((((=) :(A->bool)->(A->bool)->bool)
               ((((INSERT) :A->(A->bool)->A->bool) (x :A)) (s :A->bool)))
              (EMPTY :A->bool))))
           ((((==>) :bool->bool->bool)
             (((!) :(A->bool)->bool)
              (\(x' :A).
               ((((==>) :bool->bool->bool)
                 ((((IN) :A->(A->bool)->bool) (x' :A))
                  ((((INSERT) :A->(A->bool)->A->bool) (x :A)) (s :A->bool))))
                ((P :B->bool) ((f :A->B) (x' :A)))))))
            ((P :B->bool)
             ((((iterate :(B->B->B)->(A->bool)->(A->B)->B) (op :B->B->B))
               ((((INSERT) :A->(A->bool)->A->bool) (x :A)) (s :A->bool)))
              (f :A->B))))))))))) [sufficient2]
    proof
      forall x s.
          (~(s = {})
           ==> (forall x. x IN s ==> P (f x))
           ==> P (iterate op s f)) /\
          ~(x IN s) /\
          FINITE s
          ==> P (f x) /\ (forall x'. x' IN s ==> P (f x'))
          ==> P (iterate op (x INSERT s) f) [sufficient3]
      proof
        now [sufficient4]
          let a be A;
          let t be A->bool;
          thus (~(t = {}) ==> (forall x. x IN t ==> P (f x)) ==> P (iterate op t f)) /\
          ~(a IN t) /\
          FINITE t
          ==> P (f a) /\ (forall x'. x' IN t ==> P (f x'))
          ==> P (iterate op (a INSERT t) f)
          proof
            cases;
            suppose t = {} [case_hyp];
            qed by ASM_SIMP_TAC [ITERATE_SING], hyp, case_hyp;
            suppose ~(t = {}) [case_hyp2];
            qed by ASM_SIMP_TAC [ITERATE_SING; ITERATE_CLAUSES], hyp, hyp2, case_hyp2;
          end;
        end;
      qed by MAP_EVERY X_GEN_TAC [`a:A`; `t:A->bool`], hyp, hyp2, sufficient4;
    qed by REWRITE_TAC [FORALL_IN_INSERT; NOT_IN_EMPTY; NOT_INSERT_EMPTY], sufficient3;
  qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let ITERATE_RELATED_NONEMPTY = Miz3_inline.prove
 (`!op. monoidal op
        ==> !R. (!x1 y1 x2 y2. R x1 x2 /\ R y1 y2 ==> R (op x1 y1) (op x2 y2))
                ==> !f:A->B g s.
                      FINITE s /\
                      ~(s = {}) /\
                      (!x. x IN s ==> R (f x) (g x))
                      ==> R (iterate op s f) (iterate op s g)`,
  ("@binding:iterate.ml:523:4:ITERATE_RELATED_NONEMPTY:0", {miz|!(op:B->B->B). (monoidal op
==> (forall R.
         (forall x1 y1 x2 y2.
              R x1 x2 /\ R y1 y2 ==> R (op x1 y1) (op x2 y2))
         ==> (forall f g (s :A->bool).
                  FINITE (s :A->bool) /\
                  ~((s :A->bool) = {}) /\
                  (forall x. x IN (s :A->bool) ==> R (f x) (g x))
                  ==> R (iterate op (s :A->bool) f)
                      (iterate op (s :A->bool) g))))
proof
  let op be B->B->B;
  assume monoidal op [hyp];
  let R be B->B->bool;
  assume forall x1 y1 x2 y2. R x1 x2 /\ R y1 y2 ==> R (op x1 y1) (op x2 y2) [hyp2];
  let f be A->B;
  let g be A->B;
  forall s.
      FINITE s
      ==> ~(s = {})
      ==> (forall x. x IN s ==> R (f x) (g x))
      ==> R (iterate op s f) (iterate op s g) [sufficient]
  proof
    ((((/\) :bool->bool->bool)
      ((((==>) :bool->bool->bool)
        (((~) :bool->bool)
         ((((=) :(A->bool)->(A->bool)->bool) (EMPTY :A->bool))
          (EMPTY :A->bool))))
       ((((==>) :bool->bool->bool)
         (((!) :(A->bool)->bool)
          (\(x :A).
           ((((==>) :bool->bool->bool)
             ((((IN) :A->(A->bool)->bool) (x :A)) (EMPTY :A->bool)))
            (((R :B->B->bool) ((f :A->B) (x :A))) ((g :A->B) (x :A)))))))
        (((R :B->B->bool)
          ((((iterate :(B->B->B)->(A->bool)->(A->B)->B) (op :B->B->B))
            (EMPTY :A->bool)) (f :A->B)))
         ((((iterate :(B->B->B)->(A->bool)->(A->B)->B) (op :B->B->B))
           (EMPTY :A->bool)) (g :A->B))))))
     (((!) :(A->bool)->bool)
      (\(x :A).
       (((!) :((A->bool)->bool)->bool)
        (\(s :A->bool).
         ((((==>) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             ((((==>) :bool->bool->bool)
               (((~) :bool->bool)
                ((((=) :(A->bool)->(A->bool)->bool) (s :A->bool))
                 (EMPTY :A->bool))))
              ((((==>) :bool->bool->bool)
                (((!) :(A->bool)->bool)
                 (\(x :A).
                  ((((==>) :bool->bool->bool)
                    ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))
                   (((R :B->B->bool) ((f :A->B) (x :A)))
                    ((g :A->B) (x :A)))))))
               (((R :B->B->bool)
                 ((((iterate :(B->B->B)->(A->bool)->(A->B)->B)
                    (op :B->B->B)) (s :A->bool)) (f :A->B)))
                ((((iterate :(B->B->B)->(A->bool)->(A->B)->B)
                   (op :B->B->B)) (s :A->bool)) (g :A->B))))))
            ((((/\) :bool->bool->bool)
              (((~) :bool->bool)
               ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool))))
             ((FINITE :(A->bool)->bool) (s :A->bool)))))
          ((((==>) :bool->bool->bool)
            (((~) :bool->bool)
             ((((=) :(A->bool)->(A->bool)->bool)
               ((((INSERT) :A->(A->bool)->A->bool) (x :A)) (s :A->bool)))
              (EMPTY :A->bool))))
           ((((==>) :bool->bool->bool)
             (((!) :(A->bool)->bool)
              (\(x' :A).
               ((((==>) :bool->bool->bool)
                 ((((IN) :A->(A->bool)->bool) (x' :A))
                  ((((INSERT) :A->(A->bool)->A->bool) (x :A)) (s :A->bool))))
                (((R :B->B->bool) ((f :A->B) (x' :A))) ((g :A->B) (x' :A)))))))
            (((R :B->B->bool)
              ((((iterate :(B->B->B)->(A->bool)->(A->B)->B) (op :B->B->B))
                ((((INSERT) :A->(A->bool)->A->bool) (x :A)) (s :A->bool)))
               (f :A->B)))
             ((((iterate :(B->B->B)->(A->bool)->(A->B)->B) (op :B->B->B))
               ((((INSERT) :A->(A->bool)->A->bool) (x :A)) (s :A->bool)))
              (g :A->B))))))))))) [sufficient2]
    proof
      forall x s.
          (~(s = {})
           ==> (forall x. x IN s ==> R (f x) (g x))
           ==> R (iterate op s f) (iterate op s g)) /\
          ~(x IN s) /\
          FINITE s
          ==> R (f x) (g x) /\ (forall x'. x' IN s ==> R (f x') (g x'))
          ==> R (iterate op (x INSERT s) f) (iterate op (x INSERT s) g) [sufficient3]
      proof
        now [sufficient4]
          let a be A;
          let t be A->bool;
          thus (~(t = {})
           ==> (forall x. x IN t ==> R (f x) (g x))
           ==> R (iterate op t f) (iterate op t g)) /\
          ~(a IN t) /\
          FINITE t
          ==> R (f a) (g a) /\ (forall x'. x' IN t ==> R (f x') (g x'))
          ==> R (iterate op (a INSERT t) f) (iterate op (a INSERT t) g)
          proof
            cases;
            suppose t = {} [case_hyp];
            qed by ASM_SIMP_TAC [ITERATE_SING], hyp, case_hyp;
            suppose ~(t = {}) [case_hyp2];
            qed by ASM_SIMP_TAC [ITERATE_SING; ITERATE_CLAUSES], hyp, hyp2, case_hyp2;
          end;
        end;
      qed by MAP_EVERY X_GEN_TAC [`a:A`; `t:A->bool`], hyp, hyp2, sufficient4;
    qed by REWRITE_TAC [FORALL_IN_INSERT; NOT_IN_EMPTY; NOT_INSERT_EMPTY], sufficient3;
  qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let ITERATE_DELETE = Miz3_inline.prove
 (`!op. monoidal op
        ==> !f:A->B s a. FINITE s /\ a IN s
                         ==> op (f a) (iterate op (s DELETE a) f) =
                             iterate op s f`,
  ("@binding:iterate.ml:539:4:ITERATE_DELETE:0", {miz|!(op:B->B->B). (monoidal op
==> (forall f (s :A->bool) a.
         FINITE (s :A->bool) /\ a IN (s :A->bool)
         ==> op (f a) (iterate op ((s :A->bool) DELETE a) f) =
             iterate op (s :A->bool) f)) by MESON_TAC [ITERATE_CLAUSES; FINITE_DELETE; IN_DELETE; INSERT_DELETE];
|miz}));;

let ITERATE_DELTA = Miz3_inline.prove
 (`!op. monoidal op
        ==> !(f:A->B) a s.
                iterate op s (\x. if x = a then f(x) else neutral op) =
                if a IN s then f(a) else neutral op`,
  ("@binding:iterate.ml:546:4:ITERATE_DELTA:0", {miz|!(op:B->B->B). (monoidal op
==> (forall f a (s :A->bool).
         iterate op (s :A->bool)
         (\x. if x = a then f x else neutral op) =
         (if a IN (s :A->bool) then f a else neutral op)))
proof
  let op be B->B->B;
  assume monoidal op [hyp];
  forall f a s.
      iterate op
      (support op (\(x :A). if (x :A) = a then f (x :A) else neutral op)
      s)
      (\(x :A). if (x :A) = a then f (x :A) else neutral op) =
      (if a IN s then f a else neutral op) [sufficient]
  proof
    forall f (a :A) s.
        iterate op (if (a :A) IN s then support op f {(a :A)} else {})
        (\x. if x = (a :A) then f x else neutral op) =
        (if (a :A) IN s then f (a :A) else neutral op) [sufficient2]
    proof
      let f be A->B;
      let a be A;
      let s be A->bool;
      cases;
      suppose a IN s [case_hyp];
        iterate op (support op f {a}) (\x. if x = a then f x else neutral op) =
        (if true then f a else neutral op) [reduced]
        proof
          iterate op (support op f {a}) (\x. if x = a then f a else neutral op) =
          f a [sufficient3]
          proof
            iterate op (if f a = neutral op then {} else {a})
            (\x. if x = a then f a else neutral op) =
            f a [sufficient4]
            proof
              cases;
              suppose f a = neutral op [case_hyp2];
              qed by ASM_SIMP_TAC [ITERATE_CLAUSES; ITERATE_SING], hyp, case_hyp2;
              suppose ~(f a = neutral op) [case_hyp3];
              qed by ASM_SIMP_TAC [ITERATE_CLAUSES; ITERATE_SING], hyp, case_hyp3;
            end;
          qed by REWRITE_TAC [SUPPORT_CLAUSES], sufficient4;
        qed by ASM_SIMP_TAC [ITERATE_CLAUSES], hyp, case_hyp, sufficient3;
      qed by REWRITE_TAC, case_hyp, reduced;
      suppose ~(a IN s) [case_hyp4];
      qed by ASM_SIMP_TAC [ITERATE_CLAUSES], hyp, case_hyp4;
    end;
  qed by REWRITE_TAC [SUPPORT_DELTA], sufficient2;
qed by ONCE_REWRITE_TAC [GSYM ITERATE_SUPPORT], sufficient;
|miz}));;

let ITERATE_IMAGE = Miz3_inline.prove
 (`!op. monoidal op
       ==> !f:A->B g:B->C s.
                (!x y. x IN s /\ y IN s /\ (f x = f y) ==> (x = y))
                ==> (iterate op (IMAGE f s) g = iterate op s (g o f))`,
  ("@binding:iterate.ml:556:4:ITERATE_IMAGE:0", {miz|!(op:C->C->C).
    (monoidal:(C->C->C)->bool) (op:C->C->C)
    ==> (!(f:A->B) (g:B->C) (s:A->bool).
             (!(x:A) (y:A).
                  (x:A) IN (s:A->bool) /\
                  (y:A) IN (s:A->bool) /\
                  (f:A->B) (x:A) = (f:A->B) (y:A)
                  ==> (x:A) = (y:A))
             ==> (iterate:(C->C->C)->(B->bool)->(B->C)->C) (op:C->C->C)
                 ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                 (s:A->bool))
                 (g:B->C) =
                 (iterate:(C->C->C)->(A->bool)->(A->C)->C) (op:C->C->C)
                 (s:A->bool)
                 ((g:B->C) o (f:A->B))) [1]
proof
  let op be C->C->C;
  (monoidal:(C->C->C)->bool) (op:C->C->C)
  ==> (!(f:A->B) (g:B->C) (s:A->bool).
           (!(x:A) (y:A).
                (x:A) IN (s:A->bool) /\
                (y:A) IN (s:A->bool) /\
                (f:A->B) (x:A) = (f:A->B) (y:A)
                ==> (x:A) = (y:A))
           ==> (iterate:(C->C->C)->(B->bool)->(B->C)->C) (op:C->C->C)
               ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
               (s:A->bool))
               (g:B->C) =
               (iterate:(C->C->C)->(A->bool)->(A->C)->C) (op:C->C->C)
               (s:A->bool)
               ((g:B->C) o (f:A->B))) [2]
  proof
    assume (monoidal:(C->C->C)->bool) (op:C->C->C) [3];
    !(f:A->B) (g:B->C) (s:A->bool).
        (!(x:A) (y:A).
             (x:A) IN (s:A->bool) /\
             (y:A) IN (s:A->bool) /\
             (f:A->B) (x:A) = (f:A->B) (y:A)
             ==> (x:A) = (y:A))
        ==> (iterate:(C->C->C)->(B->bool)->(B->C)->C) (op:C->C->C)
            ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool))
            (g:B->C) =
            (iterate:(C->C->C)->(A->bool)->(A->C)->C) (op:C->C->C)
            (s:A->bool)
            ((g:B->C) o (f:A->B)) [4]
    proof
      let f be A->B;
      !(g:B->C) (s:A->bool).
          (!(x:A) (y:A).
               (x:A) IN (s:A->bool) /\
               (y:A) IN (s:A->bool) /\
               (f:A->B) (x:A) = (f:A->B) (y:A)
               ==> (x:A) = (y:A))
          ==> (iterate:(C->C->C)->(B->bool)->(B->C)->C) (op:C->C->C)
              ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool))
              (g:B->C) =
              (iterate:(C->C->C)->(A->bool)->(A->C)->C) (op:C->C->C)
              (s:A->bool)
              ((g:B->C) o (f:A->B)) [5]
      proof
        let g be B->C;
        !(x:A) (s:A->bool).
            ((!(x:A) (y:A).
                  (x:A) IN (s:A->bool)
                  ==> (y:A) IN (s:A->bool)
                  ==> (f:A->B) (x:A) = (f:A->B) (y:A)
                  ==> (x:A) = (y:A))
             ==> (iterate:(C->C->C)->(B->bool)->(B->C)->C) (op:C->C->C)
                 ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                 (s:A->bool))
                 (g:B->C) =
                 (iterate:(C->C->C)->(A->bool)->(A->C)->C) (op:C->C->C)
                 (s:A->bool)
                 ((g:B->C) o (f:A->B))) /\
            ~((x:A) IN (s:A->bool)) /\
            (FINITE:(A->bool)->bool) (s:A->bool)
            ==> (!(x':A) (y:A).
                     (x':A) = (x:A) \/ (x':A) IN (s:A->bool)
                     ==> (y:A) = (x:A) \/ (y:A) IN (s:A->bool)
                     ==> (f:A->B) (x':A) = (f:A->B) (y:A)
                     ==> (x':A) = (y:A))
            ==> (if (f:A->B) (x:A) IN
                    (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                    (s:A->bool)
                 then (iterate:(C->C->C)->(B->bool)->(B->C)->C)
                      (op:C->C->C)
                      ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                      (s:A->bool))
                      (g:B->C)
                 else (op:C->C->C) ((g:B->C) ((f:A->B) (x:A)))
                      ((iterate:(C->C->C)->(B->bool)->(B->C)->C)
                       (op:C->C->C)
                       ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                       (s:A->bool))
                      (g:B->C))) =
                (op:C->C->C) ((g:B->C) ((f:A->B) (x:A)))
                ((iterate:(C->C->C)->(A->bool)->(A->C)->C) (op:C->C->C)
                 (s:A->bool)
                ((g:B->C) o (f:A->B))) [6]
          by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [IN_IMAGE]),3;
        !(x:A) (s:A->bool).
            ((!(x:A) (y:A).
                  (x:A) IN (s:A->bool)
                  ==> (y:A) IN (s:A->bool)
                  ==> (f:A->B) (x:A) = (f:A->B) (y:A)
                  ==> (x:A) = (y:A))
             ==> (iterate:(C->C->C)->(B->bool)->(B->C)->C) (op:C->C->C)
                 ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                 (s:A->bool))
                 (g:B->C) =
                 (iterate:(C->C->C)->(A->bool)->(A->C)->C) (op:C->C->C)
                 (s:A->bool)
                 ((g:B->C) o (f:A->B))) /\
            ~((x:A) IN (s:A->bool)) /\
            (FINITE:(A->bool)->bool) (s:A->bool)
            ==> (!(x':A) (y:A).
                     (x':A) IN (x:A) INSERT (s:A->bool)
                     ==> (y:A) IN (x:A) INSERT (s:A->bool)
                     ==> (f:A->B) (x':A) = (f:A->B) (y:A)
                     ==> (x':A) = (y:A))
            ==> (if (f:A->B) (x:A) IN
                    (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                    (s:A->bool)
                 then (iterate:(C->C->C)->(B->bool)->(B->C)->C)
                      (op:C->C->C)
                      ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                      (s:A->bool))
                      (g:B->C)
                 else (op:C->C->C) ((g:B->C) ((f:A->B) (x:A)))
                      ((iterate:(C->C->C)->(B->bool)->(B->C)->C)
                       (op:C->C->C)
                       ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                       (s:A->bool))
                      (g:B->C))) =
                (op:C->C->C) (((g:B->C) o (f:A->B)) (x:A))
                ((iterate:(C->C->C)->(A->bool)->(A->C)->C) (op:C->C->C)
                 (s:A->bool)
                ((g:B->C) o (f:A->B))) [7]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [o_THM; IN_INSERT]),3,6;
        ((!(x:A) (y:A).
              (x:A) IN {}
              ==> (y:A) IN {}
              ==> (f:A->B) (x:A) = (f:A->B) (y:A)
              ==> (x:A) = (y:A))
         ==> (iterate:(C->C->C)->(B->bool)->(B->C)->C) (op:C->C->C)
             ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) {})
             (g:B->C) =
             (iterate:(C->C->C)->(A->bool)->(A->C)->C) (op:C->C->C) {}
             ((g:B->C) o (f:A->B))) /\
        (!(x:A) (s:A->bool).
             ((!(x:A) (y:A).
                   (x:A) IN (s:A->bool)
                   ==> (y:A) IN (s:A->bool)
                   ==> (f:A->B) (x:A) = (f:A->B) (y:A)
                   ==> (x:A) = (y:A))
              ==> (iterate:(C->C->C)->(B->bool)->(B->C)->C)
                  (op:C->C->C)
                  ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                  (s:A->bool))
                  (g:B->C) =
                  (iterate:(C->C->C)->(A->bool)->(A->C)->C)
                  (op:C->C->C)
                  (s:A->bool)
                  ((g:B->C) o (f:A->B))) /\
             ~((x:A) IN (s:A->bool)) /\
             (FINITE:(A->bool)->bool) (s:A->bool)
             ==> (!(x':A) (y:A).
                      (x':A) IN (x:A) INSERT (s:A->bool)
                      ==> (y:A) IN (x:A) INSERT (s:A->bool)
                      ==> (f:A->B) (x':A) = (f:A->B) (y:A)
                      ==> (x':A) = (y:A))
             ==> (iterate:(C->C->C)->(B->bool)->(B->C)->C) (op:C->C->C)
                 ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                 ((x:A) INSERT (s:A->bool)))
                 (g:B->C) =
                 (iterate:(C->C->C)->(A->bool)->(A->C)->C) (op:C->C->C)
                 ((x:A) INSERT (s:A->bool))
                 ((g:B->C) o (f:A->B))) [8]
          by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [ITERATE_CLAUSES; IMAGE_CLAUSES; FINITE_IMAGE]),3,7;
        !(s:A->bool).
            (FINITE:(A->bool)->bool) (s:A->bool)
            ==> (!(x:A) (y:A).
                     (x:A) IN (s:A->bool)
                     ==> (y:A) IN (s:A->bool)
                     ==> (f:A->B) (x:A) = (f:A->B) (y:A)
                     ==> (x:A) = (y:A))
            ==> (iterate:(C->C->C)->(B->bool)->(B->C)->C) (op:C->C->C)
                ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                (s:A->bool))
                (g:B->C) =
                (iterate:(C->C->C)->(A->bool)->(A->C)->C) (op:C->C->C)
                (s:A->bool)
                ((g:B->C) o (f:A->B)) [9]
          by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),3,8;
        !(s:A->bool).
            (FINITE:(A->bool)->bool) (s:A->bool) /\
            (!(x:A) (y:A).
                 (x:A) IN (s:A->bool) /\
                 (y:A) IN (s:A->bool) /\
                 (f:A->B) (x:A) = (f:A->B) (y:A)
                 ==> (x:A) = (y:A))
            ==> (iterate:(C->C->C)->(B->bool)->(B->C)->C) (op:C->C->C)
                ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                (s:A->bool))
                (g:B->C) =
                (iterate:(C->C->C)->(A->bool)->(A->C)->C) (op:C->C->C)
                (s:A->bool)
                ((g:B->C) o (f:A->B)) [10]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IMP_CONJ]),3,9;
        (!(s:A->bool).
             (FINITE:(A->bool)->bool) (s:A->bool) /\
             (!(x:A) (y:A).
                  (x:A) IN (s:A->bool) /\
                  (y:A) IN (s:A->bool) /\
                  (f:A->B) (x:A) = (f:A->B) (y:A)
                  ==> (x:A) = (y:A))
             ==> (iterate:(C->C->C)->(B->bool)->(B->C)->C) (op:C->C->C)
                 ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                 (s:A->bool))
                 (g:B->C) =
                 (iterate:(C->C->C)->(A->bool)->(A->C)->C) (op:C->C->C)
                 (s:A->bool)
                 ((g:B->C) o (f:A->B)))
        ==> (!(s:A->bool).
                 (!(x:A) (y:A).
                      (x:A) IN (s:A->bool) /\
                      (y:A) IN (s:A->bool) /\
                      (f:A->B) (x:A) = (f:A->B) (y:A)
                      ==> (x:A) = (y:A))
                 ==> (iterate:(C->C->C)->(B->bool)->(B->C)->C)
                     (op:C->C->C)
                     ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                     (s:A->bool))
                     (g:B->C) =
                     (iterate:(C->C->C)->(A->bool)->(A->C)->C)
                     (op:C->C->C)
                     (s:A->bool)
                     ((g:B->C) o (f:A->B))) [11]
        proof
          assume !(s:A->bool).
                     (FINITE:(A->bool)->bool) (s:A->bool) /\
                     (!(x:A) (y:A).
                          (x:A) IN (s:A->bool) /\
                          (y:A) IN (s:A->bool) /\
                          (f:A->B) (x:A) = (f:A->B) (y:A)
                          ==> (x:A) = (y:A))
                     ==> (iterate:(C->C->C)->(B->bool)->(B->C)->C)
                         (op:C->C->C)
                         ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                         (s:A->bool))
                         (g:B->C) =
                         (iterate:(C->C->C)->(A->bool)->(A->C)->C)
                         (op:C->C->C)
                         (s:A->bool)
                         ((g:B->C) o (f:A->B)) [12];
          !(s:A->bool).
              (!(x:A) (y:A).
                   (x:A) IN (s:A->bool) /\
                   (y:A) IN (s:A->bool) /\
                   (f:A->B) (x:A) = (f:A->B) (y:A)
                   ==> (x:A) = (y:A))
              ==> (iterate:(C->C->C)->(B->bool)->(B->C)->C)
                  (op:C->C->C)
                  ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                  (s:A->bool))
                  (g:B->C) =
                  (iterate:(C->C->C)->(A->bool)->(A->C)->C)
                  (op:C->C->C)
                  (s:A->bool)
                  ((g:B->C) o (f:A->B)) [13]
          proof
            let s be A->bool;
            (!(x:A) (y:A).
                 (x:A) IN (s:A->bool) /\
                 (y:A) IN (s:A->bool) /\
                 (f:A->B) (x:A) = (f:A->B) (y:A)
                 ==> (x:A) = (y:A))
            ==> (iterate:(C->C->C)->(B->bool)->(B->C)->C) (op:C->C->C)
                ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                (s:A->bool))
                (g:B->C) =
                (iterate:(C->C->C)->(A->bool)->(A->C)->C) (op:C->C->C)
                (s:A->bool)
                ((g:B->C) o (f:A->B)) [14]
            proof
              assume !(x:A) (y:A).
                         (x:A) IN (s:A->bool) /\
                         (y:A) IN (s:A->bool) /\
                         (f:A->B) (x:A) = (f:A->B) (y:A)
                         ==> (x:A) = (y:A) [15];
              !(x:A) (y:A).
                  (x:A) IN
                  (support:(C->C->C)->(A->C)->(A->bool)->A->bool)
                  (op:C->C->C)
                  ((g:B->C) o (f:A->B))
                  (s:A->bool) /\
                  (y:A) IN
                  (support:(C->C->C)->(A->C)->(A->bool)->A->bool)
                  (op:C->C->C)
                  ((g:B->C) o (f:A->B))
                  (s:A->bool) /\
                  (f:A->B) (x:A) = (f:A->B) (y:A)
                  ==> (x:A) = (y:A) [16]
                by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [IN_SUPPORT]),3,12,15;
              (FINITE:(B->bool)->bool)
              ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
              ((support:(C->C->C)->(A->C)->(A->bool)->A->bool)
               (op:C->C->C)
               ((g:B->C) o (f:A->B))
              (s:A->bool))) =
              (FINITE:(A->bool)->bool)
              ((support:(C->C->C)->(A->C)->(A->bool)->A->bool)
               (op:C->C->C)
               ((g:B->C) o (f:A->B))
              (s:A->bool)) [17]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC FINITE_IMAGE_INJ_EQ),3,12,15,16;
              (FINITE:(A->bool)->bool)
              ((support:(C->C->C)->(A->C)->(A->bool)->A->bool)
               (op:C->C->C)
               ((g:B->C) o (f:A->B))
              (s:A->bool))
              ==> (iterate:(C->C->C)->(B->bool)->(B->C)->C)
                  (op:C->C->C)
                  ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                  ((support:(C->C->C)->(A->C)->(A->bool)->A->bool)
                   (op:C->C->C)
                   ((g:B->C) o (f:A->B))
                  (s:A->bool)))
                  (g:B->C) =
                  (iterate:(C->C->C)->(A->bool)->(A->C)->C)
                  (op:C->C->C)
                  ((support:(C->C->C)->(A->C)->(A->bool)->A->bool)
                   (op:C->C->C)
                   ((g:B->C) o (f:A->B))
                  (s:A->bool))
                  ((g:B->C) o (f:A->B)) [18]
              proof
                assume (FINITE:(A->bool)->bool)
                       ((support:(C->C->C)->(A->C)->(A->bool)->A->bool)
                        (op:C->C->C)
                        ((g:B->C) o (f:A->B))
                       (s:A->bool)) [19];
                (FINITE:(A->bool)->bool)
                ((support:(C->C->C)->(A->C)->(A->bool)->A->bool)
                 (op:C->C->C)
                 ((g:B->C) o (f:A->B))
                (s:A->bool)) /\
                (!(x:A) (y:A).
                     (x:A) IN
                     (support:(C->C->C)->(A->C)->(A->bool)->A->bool)
                     (op:C->C->C)
                     ((g:B->C) o (f:A->B))
                     (s:A->bool) /\
                     (y:A) IN
                     (support:(C->C->C)->(A->C)->(A->bool)->A->bool)
                     (op:C->C->C)
                     ((g:B->C) o (f:A->B))
                     (s:A->bool) /\
                     (f:A->B) (x:A) = (f:A->B) (y:A)
                     ==> (x:A) = (y:A)) [20]
                  by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [IN_SUPPORT]),3,15,19;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),3,12,15,19,20;
              (FINITE:(B->bool)->bool)
              ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
              ((support:(C->C->C)->(A->C)->(A->bool)->A->bool)
               (op:C->C->C)
               ((g:B->C) o (f:A->B))
              (s:A->bool))) =
              (FINITE:(A->bool)->bool)
              ((support:(C->C->C)->(A->C)->(A->bool)->A->bool)
               (op:C->C->C)
               ((g:B->C) o (f:A->B))
              (s:A->bool)) /\
              ((FINITE:(A->bool)->bool)
               ((support:(C->C->C)->(A->C)->(A->bool)->A->bool)
                (op:C->C->C)
                ((g:B->C) o (f:A->B))
               (s:A->bool))
               ==> (iterate:(C->C->C)->(B->bool)->(B->C)->C)
                   (op:C->C->C)
                   ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                   ((support:(C->C->C)->(A->C)->(A->bool)->A->bool)
                    (op:C->C->C)
                    ((g:B->C) o (f:A->B))
                   (s:A->bool)))
                   (g:B->C) =
                   (iterate:(C->C->C)->(A->bool)->(A->C)->C)
                   (op:C->C->C)
                   ((support:(C->C->C)->(A->C)->(A->bool)->A->bool)
                    (op:C->C->C)
                    ((g:B->C) o (f:A->B))
                   (s:A->bool))
                   ((g:B->C) o (f:A->B))) [21]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (REPEAT STRIP_TAC),3,12,15,17,18;
              (FINITE:(B->bool)->bool)
              ((support:(C->C->C)->(B->C)->(B->bool)->B->bool)
               (op:C->C->C)
               (g:B->C)
              ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool))) =
              (FINITE:(A->bool)->bool)
              ((support:(C->C->C)->(A->C)->(A->bool)->A->bool)
               (op:C->C->C)
               ((g:B->C) o (f:A->B))
              (s:A->bool)) /\
              ((FINITE:(A->bool)->bool)
               ((support:(C->C->C)->(A->C)->(A->bool)->A->bool)
                (op:C->C->C)
                ((g:B->C) o (f:A->B))
               (s:A->bool))
               ==> (iterate:(C->C->C)->(B->bool)->(B->C)->C)
                   (op:C->C->C)
                   ((support:(C->C->C)->(B->C)->(B->bool)->B->bool)
                    (op:C->C->C)
                    (g:B->C)
                   ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                   (s:A->bool)))
                   (g:B->C) =
                   (iterate:(C->C->C)->(A->bool)->(A->C)->C)
                   (op:C->C->C)
                   ((support:(C->C->C)->(A->C)->(A->bool)->A->bool)
                    (op:C->C->C)
                    ((g:B->C) o (f:A->B))
                   (s:A->bool))
                   ((g:B->C) o (f:A->B))) [22]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SUPPORT_CLAUSES]),3,12,15,21;
              (if (FINITE:(B->bool)->bool)
                  ((support:(C->C->C)->(B->C)->(B->bool)->B->bool)
                   (op:C->C->C)
                   (g:B->C)
                  ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                  (s:A->bool)))
               then (iterate:(C->C->C)->(B->bool)->(B->C)->C)
                    (op:C->C->C)
                    ((support:(C->C->C)->(B->C)->(B->bool)->B->bool)
                     (op:C->C->C)
                     (g:B->C)
                    ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                    (s:A->bool)))
                    (g:B->C)
               else (neutral:(C->C->C)->C) (op:C->C->C)) =
              (if (FINITE:(A->bool)->bool)
                  ((support:(C->C->C)->(A->C)->(A->bool)->A->bool)
                   (op:C->C->C)
                   ((g:B->C) o (f:A->B))
                  (s:A->bool))
               then (iterate:(C->C->C)->(A->bool)->(A->C)->C)
                    (op:C->C->C)
                    ((support:(C->C->C)->(A->C)->(A->bool)->A->bool)
                     (op:C->C->C)
                     ((g:B->C) o (f:A->B))
                    (s:A->bool))
                    ((g:B->C) o (f:A->B))
               else (neutral:(C->C->C)->C) (op:C->C->C)) [23]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(a <=> a') /\\ (a' ==> (b = b'))\n      ==> (if a then b else c) = (if a' then b' else c)"))),3,12,15,22;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [ITERATE_EXPAND_CASES]),3,12,15,23;
          qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),3,12,14;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_TAC),3,12,13;
      qed by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term
     "!s. FINITE s /\\\n        (!x y:A. x IN s /\\ y IN s /\\ (f x = f y) ==> (x = y))\n        ==> (iterate op (IMAGE f s) (g:B->C) = iterate op s (g o f))")
  ASSUME_TAC),3,10,11;
    qed by MIZ3_HOL_BRANCHES [""] 1 (GEN_TAC),3,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (GEN_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz}));;

let ITERATE_BIJECTION = Miz3_inline.prove
 (`!op. monoidal op
        ==>  !f:A->B p s.
                (!x. x IN s ==> p(x) IN s) /\
                (!y. y IN s ==> ?!x. x IN s /\ p(x) = y)
                ==> iterate op s f = iterate op s (f o p)`,
  ("@binding:iterate.ml:578:4:ITERATE_BIJECTION:0", {miz|!(op:B->B->B). (monoidal op
==> (forall f p s.
         (forall (x :A). (x :A) IN s ==> p (x :A) IN s) /\
         (forall y.
              y IN s
              ==> (existsunique (x :A). (x :A) IN s /\ p (x :A) = y))
         ==> iterate op s f = iterate op s (f o p)))
proof
  let op be B->B->B;
  assume monoidal op [hyp];
  let f be A->B;
  let p be A->A;
  let s be A->bool;
  assume (forall x. x IN s ==> p x IN s) /\
  (forall y. y IN s ==> (existsunique x. x IN s /\ p x = y)) [hyp2];
  exists y. iterate op s f = y /\ y = iterate op s (f o p) [sufficient]
  proof
    take iterate op (IMAGE p s) f;
    thus iterate op s f = iterate op (IMAGE p s) f
    proof
      s = IMAGE p s [sufficient4] by (REWRITE_TAC [EXTENSION; IN_IMAGE] THEN ASM_MESON_TAC []), hyp, hyp2;
      iterate op s = iterate op (IMAGE p s) [sufficient3] by AP_TERM_TAC, sufficient4;
    qed by AP_THM_TAC, hyp, hyp2, sufficient3;
    thus iterate op (IMAGE p s) f = iterate op s (f o p)
    proof
      forall x y. x IN s /\ y IN s /\ p x = p y ==> x = y [sufficient2] by ASM_MESON_TAC [], hyp2;
    qed by FIRST_X_ASSUM
      ((o) MATCH_MP_TAC (MATCH_MP (INST_TYPE [(aty, bty)] ITERATE_IMAGE))), hyp, hyp2, sufficient2;
  end;
qed by MATCH_MP_TAC EQ_TRANS, sufficient;
|miz}));;

let ITERATE_ITERATE_PRODUCT = Miz3_inline.prove
 (`!op. monoidal op
        ==> !s:A->bool t:A->B->bool x:A->B->C.
                FINITE s /\ (!i. i IN s ==> FINITE(t i))
                ==> iterate op s (\i. iterate op (t i) (x i)) =
                    iterate op {i,j | i IN s /\ j IN t i} (\(i,j). x i j)`,
  ("@binding:iterate.ml:591:4:ITERATE_ITERATE_PRODUCT:0", {miz|!(op:C->C->C). (monoidal op
==> (forall s (t :A->B->bool) x.
         FINITE s /\ (forall i. i IN s ==> FINITE ((t :A->B->bool) i))
         ==> iterate op s (\i. iterate op ((t :A->B->bool) i) (x i)) =
             iterate op {i,j | i IN s /\ j IN (t :A->B->bool) i}
             (\(i,j). x i j)))
proof
  let op be C->C->C;
  assume monoidal op [hyp];
  forall s.
      FINITE s
      ==> (forall (t :A->B->bool).
               (forall i. i IN s ==> FINITE ((t :A->B->bool) i))
               ==> (forall x.
                        iterate op s
                        (\i. iterate op ((t :A->B->bool) i) (x i)) =
                        iterate op
                        {i,j | i IN s /\ j IN (t :A->B->bool) i}
                        (\(i,j). x i j))) [sufficient]
  proof
    (forall (t :A->B->bool).
         (forall i. i IN {} ==> FINITE ((t :A->B->bool) i))
         ==> (forall x.
                  iterate op {} (\i. iterate op ((t :A->B->bool) i) (x i)) =
                  iterate op {i,j | i IN {} /\ j IN (t :A->B->bool) i}
                  (\(i,j). x i j))) /\
    (forall x s.
         (forall (t :A->B->bool).
              (forall i. i IN s ==> FINITE ((t :A->B->bool) i))
              ==> (forall x.
                       iterate op s
                       (\i. iterate op ((t :A->B->bool) i) (x i)) =
                       iterate op {i,j | i IN s /\ j IN (t :A->B->bool) i}
                       (\(i,j). x i j))) /\
         ~(x IN s) /\
         FINITE s
         ==> (forall (t :A->B->bool).
                  (forall i.
                       i IN x INSERT s ==> FINITE ((t :A->B->bool) i))
                  ==> (forall x'.
                           iterate op (x INSERT s)
                           (\i. iterate op ((t :A->B->bool) i) (x' i)) =
                           iterate op
                           {i,j | i IN x INSERT s /\ j IN (t :A->B->bool) i}
                           (\(i,j). x' i j)))) [sufficient2]
    proof
      forall x s.
          (forall (t :A->B->bool).
               (forall i. i IN s ==> FINITE ((t :A->B->bool) i))
               ==> (forall x.
                        iterate op s
                        (\i. iterate op ((t :A->B->bool) i) (x i)) =
                        iterate op {i,j | i IN s /\ j IN (t :A->B->bool) i}
                        (\(i,j). x i j))) /\
          ~(x IN s) /\
          FINITE s
          ==> (forall (t :A->B->bool).
                   (forall i. i IN x INSERT s ==> FINITE ((t :A->B->bool) i))
                   ==> (forall x'.
                            op (iterate op ((t :A->B->bool) x) (x' x))
                            (iterate op s
                            (\i. iterate op ((t :A->B->bool) i) (x' i))) =
                            iterate op
                            {i,j | i IN x INSERT s /\ j IN (t :A->B->bool) i}
                            (\(i,j). x' i j))) [sufficient3]
      proof
        forall x s.
            (forall (t :A->B->bool).
                 (forall i. i IN s ==> FINITE ((t :A->B->bool) i))
                 ==> (forall x.
                          iterate op s
                          (\i. iterate op ((t :A->B->bool) i) (x i)) =
                          iterate op {i,j | i IN s /\ j IN (t :A->B->bool) i}
                          (\(i,j). x i j))) /\
            ~(x IN s) /\
            FINITE s
            ==> (forall (t :A->B->bool).
                     (forall i. i IN x INSERT s ==> FINITE ((t :A->B->bool) i))
                     ==> (forall x'.
                              op (iterate op ((t :A->B->bool) x) (x' x))
                              (iterate op s
                              (\i. iterate op ((t :A->B->bool) i) (x' i))) =
                              iterate op
                              (IMAGE (\j. x,j) ((t :A->B->bool) x) UNION
                               {i,j | i IN s /\ j IN (t :A->B->bool) i})
                              (\(i,j). x' i j))) [sufficient4]
        proof
          forall x s.
              (forall (t :A->B->bool).
                   (forall i. i IN s ==> FINITE ((t :A->B->bool) i))
                   ==> (forall x.
                            iterate op s
                            (\i. iterate op ((t :A->B->bool) i) (x i)) =
                            iterate op {i,j | i IN s /\ j IN (t :A->B->bool) i}
                            (\(i,j). x i j))) /\
              ~(x IN s) /\
              FINITE s
              ==> (forall (t :A->B->bool).
                       (forall i. i = x \/ i IN s ==> FINITE ((t :A->B->bool) i))
                       ==> (forall x'.
                                op (iterate op ((t :A->B->bool) x) (x' x))
                                (iterate op
                                 {i,j | i IN s /\ j IN (t :A->B->bool) i}
                                (\(i,j). x' i j)) =
                                iterate op
                                (IMAGE (\j. x,j) ((t :A->B->bool) x) UNION
                                 {i,j | i IN s /\ j IN (t :A->B->bool) i})
                                (\(i,j). x' i j))) [sufficient5]
          proof
            now [sufficient6]
              let x be A;
              let s be A->bool;
              let t be A->B->bool;
              let x' be A->B->C;
              assume forall (t :A->B->bool).
                  (forall i. i IN s ==> FINITE ((t :A->B->bool) i))
                  ==> (forall x.
                           iterate op s (\i. iterate op ((t :A->B->bool) i) (x i)) =
                           iterate op {i,j | i IN s /\ j IN (t :A->B->bool) i}
                           (\(i,j). x i j)) [hyp2];
              assume ~(x IN s) [hyp3];
              assume FINITE s [hyp4];
              assume forall i. i = x \/ i IN s ==> FINITE (t i) [hyp5];
              thus op (iterate op (t x) (x' x))
              (iterate op {i,j | i IN s /\ j IN t i} (\(i,j). x' i j)) =
              iterate op (IMAGE (\j. x,j) (t x) UNION {i,j | i IN s /\ j IN t i})
              (\(i,j). x' i j)
              proof
                (FINITE (IMAGE (\j. x,j) (t x)) /\
                 FINITE {i,j | i IN s /\ j IN t i} /\
                 DISJOINT (IMAGE (\j. x,j) (t x)) {i,j | i IN s /\ j IN t i}
                 ==> iterate op
                     (IMAGE (\j. x,j) (t x) UNION {i,j | i IN s /\ j IN t i})
                     (\(i,j). x' i j) =
                     op (iterate op (IMAGE (\j. x,j) (t x)) (\(i,j). x' i j))
                     (iterate op {i,j | i IN s /\ j IN t i} (\(i,j). x' i j)))
                ==> op (iterate op (t x) (x' x))
                    (iterate op {i,j | i IN s /\ j IN t i} (\(i,j). x' i j)) =
                    iterate op (IMAGE (\j. x,j) (t x) UNION {i,j | i IN s /\ j IN t i})
                    (\(i,j). x' i j) [sufficient7]
                proof
                  FINITE (IMAGE (\j. x,j) (t x)) /\
                  FINITE {i,j | i IN s /\ j IN t i} /\
                  DISJOINT (IMAGE (\j. x,j) (t x)) {i,j | i IN s /\ j IN t i} [first]
                  proof
                    forall p1 p2.
                        ~((exists x'. (p1 = x /\ p2 = x') /\ x' IN t x) /\
                          (exists i j. (i IN s /\ j IN t i) /\ p1 = i /\ p2 = j)) [sufficient9] by ASM_MESON_TAC [], hyp, hyp2, hyp3, hyp4, hyp5;
                    DISJOINT (IMAGE (\j. x,j) (t x)) {i,j | i IN s /\ j IN t i} [sufficient8] by REWRITE_TAC
                      [DISJOINT;
                      EXTENSION;
                      IN_IMAGE;
                      IN_INTER;
                      NOT_IN_EMPTY;
                      IN_ELIM_THM;
                      EXISTS_PAIR_THM;
                      FORALL_PAIR_THM;
                      PAIR_EQ], sufficient9;
                  qed by ASM_SIMP_TAC [FINITE_IMAGE; FINITE_PRODUCT_DEPENDENT; IN_INSERT], hyp, hyp2, hyp3, hyp4, hyp5, sufficient8;
                  iterate op (IMAGE (\j. x,j) (t x) UNION {i,j | i IN s /\ j IN t i})
                  (\(i,j). x' i j) =
                  op (iterate op (IMAGE (\j. x,j) (t x)) (\(i,j). x' i j))
                  (iterate op {i,j | i IN s /\ j IN t i} (\(i,j). x' i j))
                  ==> op (iterate op (t x) (x' x))
                      (iterate op {i,j | i IN s /\ j IN t i} (\(i,j). x' i j)) =
                      iterate op (IMAGE (\j. x,j) (t x) UNION {i,j | i IN s /\ j IN t i})
                      (\(i,j). x' i j) [second]
                  proof
                    op (iterate op (t x) (x' x))
                    (iterate op {i,j | i IN s /\ j IN t i} (\(i,j). x' i j)) =
                    op (iterate op (IMAGE (\j. x,j) (t x)) (\(i,j). x' i j))
                    (iterate op {i,j | i IN s /\ j IN t i} (\(i,j). x' i j)) [sufficient10]
                    proof
                      op (iterate op (t x) (x' x)) =
                      op (iterate op (IMAGE (\j. x,j) (t x)) (\(i,j). x' i j)) [sufficient11]
                      proof
                        iterate op (t x) (x' x) =
                        iterate op (IMAGE (\j. x,j) (t x)) (\(i,j). x' i j) [sufficient12]
                        proof
                          ((forall x' y.
                                x' IN t x /\ y IN t x /\ (\j. x,j) x' = (\j. x,j) y ==> x' = y)
                           ==> iterate op (IMAGE (\j. x,j) (t x)) (\(i,j). x' i j) =
                               iterate op (t x) ((\(i,j). x' i j) o (\j. x,j)))
                          ==> iterate op (t x) (x' x) =
                              iterate op (IMAGE (\j. x,j) (t x)) (\(i,j). x' i j) [sufficient13]
                          proof
                            forall x' y.
                                x' IN t x /\ y IN t x /\ (\j. x,j) x' = (\j. x,j) y ==> x' = y [first2]
                            proof
                              forall x' y. x' IN t x /\ y IN t x /\ x,x' = x,y ==> x' = y [sufficient14] by ASM_SIMP_TAC [PAIR_EQ];
                            qed by SIMP_TAC [FORALL_PAIR_THM], hyp, hyp2, hyp3, hyp4, hyp5, sufficient14;
                            iterate op (IMAGE (\j. x,j) (t x)) (\(i,j). x' i j) =
                            iterate op (t x) ((\(i,j). x' i j) o (\j. x,j))
                            ==> iterate op (t x) (x' x) =
                                iterate op (IMAGE (\j. x,j) (t x)) (\(i,j). x' i j) [second2]
                            proof
                              iterate op (t x) (x' x) = iterate op (t x) (\x''. x' x x'') [sufficient16] by REWRITE_TAC [ETA_AX];
                              iterate op (t x) (x' x) =
                              iterate op (t x) ((\(i,j). x' i j) o (\j. x,j)) [sufficient15] by REWRITE_TAC [o_DEF], sufficient16;
                            qed by DISCH_THEN SUBST1_TAC, hyp, hyp2, hyp3, hyp4, hyp5, sufficient15;
                          qed by ANTS_TAC, hyp, hyp2, hyp3, hyp4, hyp5, first2, second2;
                        qed by FIRST_ASSUM
                          (fun th ->
                             W
                               ((o)
                                  ((o)
                                     ((o) MP_TAC
                                        (PART_MATCH ((o) lhand rand) (MATCH_MP ITERATE_IMAGE th)))
                                     rand) snd)), hyp, hyp2, hyp3, hyp4, hyp5, sufficient13;
                      qed by AP_TERM_TAC, sufficient12;
                    qed by AP_THM_TAC, hyp, hyp2, hyp3, hyp4, hyp5, sufficient11;
                  qed by DISCH_THEN SUBST1_TAC, hyp, hyp2, hyp3, hyp4, hyp5, sufficient10;
                qed by ANTS_TAC, hyp, hyp2, hyp3, hyp4, hyp5, first, second;
              qed by FIRST_ASSUM
                (fun th ->
                   W
                     ((o)
                        ((o)
                           ((o) MP_TAC
                              (PART_MATCH ((o) lhand rand) (MATCH_MP ITERATE_UNION th)))
                           rand) snd)), hyp, hyp2, hyp3, hyp4, hyp5, sufficient7;
            end;
          qed by REPEAT STRIP_TAC, hyp, sufficient6;
        qed by ASM_SIMP_TAC [FINITE_INSERT; ITERATE_CLAUSES; IN_INSERT], hyp, sufficient5;
      qed by REWRITE_TAC
        [SET_RULE
           `{i,j | i IN a INSERT s /\ j IN t i} =
                  IMAGE (\j. a,j) (t a) UNION {i,j | i IN s /\ j IN t i}`], sufficient4;
    qed by ASM_SIMP_TAC
      [NOT_IN_EMPTY; SET_RULE `{a,b | F} = {}`; ITERATE_CLAUSES], hyp, sufficient3;
  qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let ITERATE_EQ = Miz3_inline.prove
 (`!op. monoidal op
        ==> !f:A->B g s.
              (!x. x IN s ==> f x = g x) ==> iterate op s f = iterate op s g`,
  ("@binding:iterate.ml:624:4:ITERATE_EQ:0", {miz|!(op:B->B->B). (monoidal op
==> (forall f g s.
         (forall (x :A). (x :A) IN s ==> f (x :A) = g (x :A))
         ==> iterate op s f = iterate op s g))
proof
  let op be B->B->B;
  assume monoidal op [hyp];
  let f g be A->B;
  let s be A->bool;
  assume forall x. x IN s ==> f x = g x [hyp2];
  (if FINITE (support op f s)
   then iterate op (support op f s) f
   else neutral op) =
  (if FINITE (support op g s)
   then iterate op (support op g s) g
   else neutral op) [sufficient]
  proof
    support op g s = support op f s [first] by (REWRITE_TAC [EXTENSION; IN_SUPPORT] THEN ASM_MESON_TAC []), hyp, hyp2;
    (if FINITE (support op f s)
     then iterate op (support op f s) f
     else neutral op) =
    (if FINITE (support op f s)
     then iterate op (support op f s) g
     else neutral op) [second]
    proof
      cases;
      suppose FINITE (support op f s) [case_hyp];
        iterate op (support op f s) f =
        (if true then iterate op (support op f s) g else neutral op) [reduced]
        proof
          iterate op (support op f s) f = iterate op (support op f s) g [sufficient2]
          proof
            FINITE (support op f s) /\
            (forall x. x IN support op f s ==> f x = g x) [first2] by ASM_MESON_TAC [IN_SUPPORT], hyp, hyp2, case_hyp;
            FINITE (support op f s) /\
            (forall x. x IN support op f s ==> f x = g x)
            ==> iterate op (support op f s) f = iterate op (support op f s) g [second2]
            proof
              ((forall x. x IN {} ==> f x = g x)
               ==> iterate op {} f = iterate op {} g) /\
              (forall x t.
                   ((forall x. x IN t ==> f x = g x)
                    ==> iterate op t f = iterate op t g) /\
                   ~(x IN t) /\
                   FINITE t
                   ==> (forall x'. x' IN x INSERT t ==> f x' = g x')
                   ==> iterate op (x INSERT t) f = iterate op (x INSERT t) g) [sufficient5] by (ASM_SIMP_TAC [ITERATE_CLAUSES] THEN MESON_TAC [IN_INSERT]), hyp, hyp2, case_hyp;
              forall t.
                  FINITE t
                  ==> (forall x. x IN t ==> f x = g x)
                  ==> iterate op t f = iterate op t g [sufficient4] by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient5;
              FINITE (support op f s)
              ==> (forall x. x IN support op f s ==> f x = g x)
              ==> iterate op (support op f s) f = iterate op (support op f s) g [sufficient3] by SPEC_TAC (`support op (f:A->B) s`, `t:A->bool`), hyp, hyp2, case_hyp, sufficient4;
            qed by REWRITE_TAC [IMP_CONJ], sufficient3;
          qed by SUBGOAL_THEN
            `FINITE(support op (f:A->B) s) /\
              (!x. x IN (support op f s) ==> f x = g x)`
            MP_TAC, hyp, hyp2, case_hyp, first2, second2;
        qed by ASM_REWRITE_TAC [], hyp, hyp2, case_hyp, sufficient2;
      qed by REWRITE_TAC, case_hyp, reduced;
      suppose ~FINITE (support op f s) [case_hyp2];
      qed by REWRITE_TAC, case_hyp2;
    end;
  qed by SUBGOAL_THEN `support op g s = support op (f:A->B) s` SUBST1_TAC, hyp, hyp2, first, second;
qed by ONCE_REWRITE_TAC [ITERATE_EXPAND_CASES], sufficient;
|miz}));;

let ITERATE_RESTRICT_SET = Miz3_inline.prove
 (`!op. monoidal op
        ==> !P s f:A->B. iterate op {x | x IN s /\ P x} f =
                         iterate op s (\x. if P x then f x else neutral op)`,
  ("@binding:iterate.ml:640:4:ITERATE_RESTRICT_SET:0", {miz|!(op:B->B->B). (monoidal op
==> (forall P s f.
         iterate op {(x :A) | (x :A) IN s /\ P (x :A)} f =
         iterate op s
         (\(x :A). if P (x :A) then f (x :A) else neutral op)))
proof
  let op be B->B->B;
  assume monoidal op [hyp];
  let P s be A->bool;
  let f be A->B;
  forall x.
      x IN {x | x IN s /\ P x /\ ~(f x = neutral op)}
      ==> f x = (\x. if P x then f x else neutral op) x [sufficient4] by SIMP_TAC [IN_ELIM_THM];
  iterate op {x | x IN s /\ P x /\ ~(f x = neutral op)} f =
  iterate op {x | x IN s /\ P x /\ ~(f x = neutral op)}
  (\x. if P x then f x else neutral op) [sufficient3] by FIRST_X_ASSUM ((o) MATCH_MP_TAC (MATCH_MP ITERATE_EQ)), hyp, sufficient4;
  iterate op {x | (x IN s /\ P x) /\ ~(f x = neutral op)} f =
  iterate op
  {x | x IN s /\ ~((if P x then f x else neutral op) = neutral op)}
  (\x. if P x then f x else neutral op) [sufficient2] by REWRITE_TAC
    [MESON []
       `~((if P x then f x else a) = a) <=> P x /\ ~(f x = a)`;
    GSYM CONJ_ASSOC], sufficient3;
  iterate op (support op f {x | x IN s /\ P x}) f =
  iterate op (support op (\x. if P x then f x else neutral op) s)
  (\x. if P x then f x else neutral op) [sufficient] by REWRITE_TAC [support; IN_ELIM_THM], sufficient2;
qed by ONCE_REWRITE_TAC [GSYM ITERATE_SUPPORT], sufficient;
|miz}));;

let ITERATE_EQ_GENERAL = Miz3_inline.prove
 (`!op. monoidal op
        ==> !s:A->bool t:B->bool f:A->C g h.
                (!y. y IN t ==> ?!x. x IN s /\ h(x) = y) /\
                (!x. x IN s ==> h(x) IN t /\ g(h x) = f x)
                ==> iterate op s f = iterate op t g`,
  ("@binding:iterate.ml:652:4:ITERATE_EQ_GENERAL:0", {miz|!(op:C->C->C). (monoidal op
==> (forall s t f g h.
         (forall (y :B).
              (y :B) IN t
              ==> (existsunique (x :A).
                       (x :A) IN s /\ h (x :A) = (y :B))) /\
         (forall (x :A).
              (x :A) IN s ==> h (x :A) IN t /\ g (h (x :A)) = f (x :A))
         ==> iterate op s f = iterate op t g))
proof
  let op be C->C->C;
  assume monoidal op [hyp];
  let s be A->bool;
  let t be B->bool;
  let f be A->C;
  let g be B->C;
  let h be A->B;
  assume (forall y. y IN t ==> (existsunique x. x IN s /\ h x = y)) /\
  (forall x. x IN s ==> h x IN t /\ g (h x) = f x) [hyp2];
  t = IMAGE h s [first] by (REWRITE_TAC [EXTENSION; IN_IMAGE] THEN ASM_MESON_TAC []), hyp, hyp2;
  iterate op s f = iterate op (IMAGE h s) g [second]
  proof
    exists y. iterate op s f = y /\ y = iterate op (IMAGE h s) g [sufficient]
    proof
      take iterate op s (g o h);
      thus iterate op s f = iterate op s (g o h) by ASM_MESON_TAC [ITERATE_EQ; o_THM], hyp, hyp2;
      thus iterate op s (g o h) = iterate op (IMAGE h s) g
      proof
        forall x y. x IN s /\ y IN s /\ h x = h y ==> x = y [sufficient3] by ASM_MESON_TAC [], hyp2;
        iterate op (IMAGE h s) g = iterate op s (g o h) [sufficient2] by FIRST_X_ASSUM ((o) MATCH_MP_TAC (MATCH_MP ITERATE_IMAGE)), hyp, hyp2, sufficient3;
      qed by CONV_TAC SYM_CONV, hyp, hyp2, sufficient2;
    end;
  qed by MATCH_MP_TAC EQ_TRANS, sufficient;
qed by SUBGOAL_THEN `t = IMAGE (h:A->B) s` SUBST1_TAC, hyp, hyp2, first, second;
|miz}));;

let ITERATE_EQ_GENERAL_INVERSES = Miz3_inline.prove
 (`!op. monoidal op
        ==> !s:A->bool t:B->bool f:A->C g h k.
                (!y. y IN t ==> k(y) IN s /\ h(k y) = y) /\
                (!x. x IN s ==> h(x) IN t /\ k(h x) = x /\ g(h x) = f x)
                ==> iterate op s f = iterate op t g`,
  ("@binding:iterate.ml:668:4:ITERATE_EQ_GENERAL_INVERSES:0", {miz|!(op:C->C->C). (monoidal op
==> (forall s t f g h (k :B->A).
         (forall y. y IN t ==> (k :B->A) y IN s /\ h ((k :B->A) y) = y) /\
         (forall x.
              x IN s
              ==> h x IN t /\ (k :B->A) (h x) = x /\ g (h x) = f x)
         ==> iterate op s f = iterate op t g))
proof
  let op be C->C->C;
  assume monoidal op [hyp];
  let s be A->bool;
  let t be B->bool;
  let f be A->C;
  let g be B->C;
  let h be A->B;
  let k be B->A;
  assume (forall y. y IN t ==> k y IN s /\ h (k y) = y) /\
  (forall x. x IN s ==> h x IN t /\ k (h x) = x /\ g (h x) = f x) [hyp2];
  exists h.
      (forall y. y IN t ==> (existsunique x. x IN s /\ h x = y)) /\
      (forall x. x IN s ==> h x IN t /\ g (h x) = f x) [sufficient] by (EXISTS_TAC `h:A->B` THEN ASM_MESON_TAC []), hyp2;
qed by FIRST_X_ASSUM ((o) MATCH_MP_TAC (MATCH_MP ITERATE_EQ_GENERAL)), hyp, hyp2, sufficient;
|miz}));;

let ITERATE_INJECTION = Miz3_inline.prove
 (`!op. monoidal op
          ==> !f:A->B p:A->A s.
                      FINITE s /\
                      (!x. x IN s ==> p x IN s) /\
                      (!x y. x IN s /\ y IN s /\ p x = p y ==> x = y)
                      ==> iterate op s (f o p) = iterate op s f`,
  ("@binding:iterate.ml:678:4:ITERATE_INJECTION:0", {miz|!(op:B->B->B). (monoidal op
==> (forall f p (s :A->bool).
         FINITE (s :A->bool) /\
         (forall x. x IN (s :A->bool) ==> p x IN (s :A->bool)) /\
         (forall x y.
              x IN (s :A->bool) /\ y IN (s :A->bool) /\ p x = p y
              ==> x = y)
         ==> iterate op (s :A->bool) (f o p) =
             iterate op (s :A->bool) f))
proof
  let op be B->B->B;
  assume monoidal op [hyp];
  let f be A->B;
  let p be A->A;
  let s be A->bool;
  assume FINITE s /\
  (forall x. x IN s ==> p x IN s) /\
  (forall x y. x IN s /\ y IN s /\ p x = p y ==> x = y) [hyp2];
  (FINITE s /\ IMAGE p s SUBSET s
   ==> ((forall y. y IN s ==> (exists x. x IN s /\ p x = y)) <=>
        (forall x y. x IN s /\ y IN s /\ p x = p y ==> x = y)))
  ==> (forall x. x IN s ==> p x IN s) /\
      (forall y. y IN s ==> (existsunique x. x IN s /\ p x = y)) [sufficient3] by (ASM_REWRITE_TAC [SUBSET; IN_IMAGE] THEN ASM_MESON_TAC []), hyp2;
  (forall x. x IN s ==> p x IN s) /\
  (forall y. y IN s ==> (existsunique x. x IN s /\ p x = y)) [sufficient2] by MP_TAC
    (ISPECL [`s:A->bool`; `p:A->A`]
       SURJECTIVE_IFF_INJECTIVE), hyp2, sufficient3;
  iterate op s f = iterate op s (f o p) [sufficient] by FIRST_X_ASSUM ((o) MATCH_MP_TAC (MATCH_MP ITERATE_BIJECTION)), hyp, hyp2, sufficient2;
qed by CONV_TAC SYM_CONV, hyp, hyp2, sufficient;
|miz}));;

let ITERATE_UNION_NONZERO = Miz3_inline.prove
 (`!op. monoidal op
        ==> !f:A->B s t.
                FINITE(s) /\ FINITE(t) /\
                (!x. x IN (s INTER t) ==> f x = neutral(op))
                ==> iterate op (s UNION t) f =
                    op (iterate op s f) (iterate op t f)`,
  ("@binding:iterate.ml:690:4:ITERATE_UNION_NONZERO:0", {miz|!(op:B->B->B). (monoidal op
==> (forall f (s :A->bool) t.
         FINITE (s :A->bool) /\
         FINITE t /\
         (forall x. x IN (s :A->bool) INTER t ==> f x = neutral op)
         ==> iterate op ((s :A->bool) UNION t) f =
             op (iterate op (s :A->bool) f) (iterate op t f)))
proof
  let op be B->B->B;
  assume monoidal op [hyp];
  let f be A->B;
  let s t be A->bool;
  assume FINITE s /\ FINITE t /\ (forall x. x IN s INTER t ==> f x = neutral op) [hyp2];
  FINITE (support op f s) /\
  FINITE (support op f t) /\
  DISJOINT (support op f s) (support op f t) [sufficient3] by (ASM_SIMP_TAC [FINITE_SUPPORT; DISJOINT; IN_INTER; IN_SUPPORT; EXTENSION] THEN ASM_MESON_TAC [IN_INTER; NOT_IN_EMPTY]), hyp, hyp2;
  iterate op (support op f s UNION support op f t) f =
  op (iterate op (support op f s) f) (iterate op (support op f t) f) [sufficient2] by FIRST_ASSUM ((o) MATCH_MP_TAC (MATCH_MP ITERATE_UNION)), hyp, hyp2, sufficient3;
  iterate op (support op f (s UNION t)) f =
  op (iterate op (support op f s) f) (iterate op (support op f t) f) [sufficient] by REWRITE_TAC [SUPPORT_CLAUSES], sufficient2;
qed by ONCE_REWRITE_TAC [GSYM ITERATE_SUPPORT], sufficient;
|miz}));;

let ITERATE_OP = Miz3_inline.prove
 (`!op. monoidal op
        ==> !(f:A->B) g s.
                FINITE s
                ==> iterate op s (\x. op (f x) (g x)) =
                    op (iterate op s f) (iterate op s g)`,
  ("@binding:iterate.ml:703:4:ITERATE_OP:0", {miz|!(op:B->B->B). (monoidal op
==> (forall f g (s :A->bool).
         FINITE (s :A->bool)
         ==> iterate op (s :A->bool) (\x. op (f x) (g x)) =
             op (iterate op (s :A->bool) f) (iterate op (s :A->bool) g)))
proof
  let op be B->B->B;
  assume monoidal op [hyp];
  let f be A->B;
  let g be A->B;
  iterate op {} (\x. op (f x) (g x)) =
  op (iterate op {} f) (iterate op {} g) /\
  (forall x s.
       iterate op s (\x. op (f x) (g x)) =
       op (iterate op s f) (iterate op s g) /\
       ~(x IN s) /\
       FINITE s
       ==> iterate op (x INSERT s) (\x. op (f x) (g x)) =
           op (iterate op (x INSERT s) f) (iterate op (x INSERT s) g)) [sufficient] by ASM_SIMP_TAC [ITERATE_CLAUSES; MONOIDAL_AC], hyp;
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let ITERATE_SUPERSET = Miz3_inline.prove
 (`!op. monoidal op
        ==> !f:A->B u v.
                u SUBSET v /\
                (!x. x IN v /\ ~(x IN u) ==> f(x) = neutral op)
                ==> iterate op v f = iterate op u f`,
  ("@binding:iterate.ml:713:4:ITERATE_SUPERSET:0", {miz|!(op:B->B->B). (monoidal op
==> (forall f (u :A->bool) v.
         (u :A->bool) SUBSET v /\
         (forall x.
              x IN v /\ ~(x IN (u :A->bool)) ==> f x = neutral op)
         ==> iterate op v f = iterate op (u :A->bool) f))
proof
  let op be B->B->B;
  assume monoidal op [hyp];
  let f be A->B;
  let u v be A->bool;
  assume u SUBSET v /\ (forall x. x IN v /\ ~(x IN u) ==> f x = neutral op) [hyp2];
  support op f v = support op f u [sufficient3] by (REWRITE_TAC [support; EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC [SUBSET]), hyp, hyp2;
  iterate op (support op f v) = iterate op (support op f u) [sufficient2] by AP_TERM_TAC, sufficient3;
  iterate op (support op f v) f = iterate op (support op f u) f [sufficient] by AP_THM_TAC, hyp, hyp2, sufficient2;
qed by ONCE_REWRITE_TAC [GSYM ITERATE_SUPPORT], sufficient;
|miz}));;

let ITERATE_UNIV = Miz3_inline.prove
 (`!op. monoidal op
        ==> !f:A->B s. support op f UNIV SUBSET s
                  ==> iterate op s f = iterate op UNIV f`,
  ("@binding:iterate.ml:723:4:ITERATE_UNIV:0", {miz|!(op:B->B->B). (monoidal op
==> (forall f s.
         support op f (:A) SUBSET s
         ==> iterate op s f = iterate op (:A) f))
proof
  forall (op :B->B->B).
      monoidal (op :B->B->B)
      ==> (forall f s.
               (forall x.
                    x IN (:A) /\ ~(f x = neutral (op :B->B->B))
                    ==> x IN s)
               ==> iterate (op :B->B->B) s f =
                   iterate (op :B->B->B) (:A) f) [sufficient]
  proof
    let op be B->B->B;
    assume monoidal op [hyp];
    let f be A->B;
    let s be A->bool;
    assume forall x. x IN (:A) /\ ~(f x = neutral op) ==> x IN s [hyp2];
    s SUBSET (:A) /\
    (forall x. x IN (:A) /\ ~(x IN s) ==> f x = neutral op) [sufficient3] by ASM SET_TAC [], hyp2;
    iterate op (:A) f = iterate op s f [sufficient2] by FIRST_X_ASSUM ((o) MATCH_MP_TAC (MATCH_MP ITERATE_SUPERSET)), hyp, hyp2, sufficient3;
  qed by CONV_TAC SYM_CONV, hyp, hyp2, sufficient2;
qed by REWRITE_TAC [support; SUBSET; IN_ELIM_THM], sufficient;
|miz}));;

let ITERATE_SWAP = Miz3_inline.prove
 (`!op. monoidal op
        ==> !f:A->B->C s t.
                FINITE s /\ FINITE t
                ==> iterate op s (\i. iterate op t (f i)) =
                    iterate op t (\j. iterate op s (\i. f i j))`,
  ("@binding:iterate.ml:732:4:ITERATE_SWAP:0", {miz|!(op:C->C->C). (monoidal op
==> (forall f (s :A->bool) (t :B->bool).
         FINITE (s :A->bool) /\ FINITE (t :B->bool)
         ==> iterate op (s :A->bool)
             (\i. iterate op (t :B->bool) (f i)) =
             iterate op (t :B->bool)
             (\j. iterate op (s :A->bool) (\i. f i j))))
proof
  let op be C->C->C;
  assume monoidal op [hyp];
  let f be A->B->C;
  (forall t.
       FINITE t
       ==> iterate op {} (\i. iterate op t (f i)) =
           iterate op t (\j. iterate op {} (\i. f i j))) /\
  (forall x s.
       (forall t.
            FINITE t
            ==> iterate op s (\i. iterate op t (f i)) =
                iterate op t (\j. iterate op s (\i. f i j))) /\
       ~(x IN s) /\
       FINITE s
       ==> (forall t.
                FINITE t
                ==> iterate op (x INSERT s) (\i. iterate op t (f i)) =
                    iterate op t
                    (\j. iterate op (x INSERT s) (\i. f i j)))) [sufficient2] by (ASM_SIMP_TAC [ITERATE_CLAUSES] THEN ASM_SIMP_TAC [ITERATE_EQ_NEUTRAL; GSYM ITERATE_OP]), hyp;
  forall s.
      FINITE s
      ==> (forall t.
               FINITE t
               ==> iterate op s (\i. iterate op t (f i)) =
                   iterate op t (\j. iterate op s (\i. f i j))) [sufficient] by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let ITERATE_IMAGE_NONZERO = Miz3_inline.prove
 (`!op. monoidal op
        ==> !g:B->C f:A->B s.
                    FINITE s /\
                    (!x y. x IN s /\ y IN s /\ ~(x = y) /\ f x = f y
                           ==> g(f x) = neutral op)
                    ==> iterate op (IMAGE f s) g = iterate op s (g o f)`,
  ("@binding:iterate.ml:744:4:ITERATE_IMAGE_NONZERO:0", {miz|!(op:C->C->C). (monoidal op
==> (forall g (f :A->B) s.
         FINITE s /\
         (forall x y.
              x IN s /\ y IN s /\ ~(x = y) /\ (f :A->B) x = (f :A->B) y
              ==> g ((f :A->B) x) = neutral op)
         ==> iterate op (IMAGE (f :A->B) s) g =
             iterate op s (g o (f :A->B))))
proof
  let op be C->C->C;
  assume monoidal op [hyp];
  let g be B->C;
  let f be A->B;
  forall s.
      FINITE s
      ==> (forall x y.
               x IN s /\ y IN s /\ ~(x = y) /\ f x = f y
               ==> g (f x) = neutral op)
      ==> iterate op (IMAGE f s) g = iterate op s (g o f) [sufficient]
  proof
    ((forall x y.
          x IN {} /\ y IN {} /\ ~(x = y) /\ f x = f y
          ==> g (f x) = neutral op)
     ==> iterate op (IMAGE f {}) g = iterate op {} (g o f)) /\
    (forall x s.
         ((forall x y.
               x IN s /\ y IN s /\ ~(x = y) /\ f x = f y
               ==> g (f x) = neutral op)
          ==> iterate op (IMAGE f s) g = iterate op s (g o f)) /\
         ~(x IN s) /\
         FINITE s
         ==> (forall x' y.
                  x' IN x INSERT s /\
                  y IN x INSERT s /\
                  ~(x' = y) /\
                  f x' = f y
                  ==> g (f x') = neutral op)
         ==> iterate op (IMAGE f (x INSERT s)) g =
             iterate op (x INSERT s) (g o f)) [sufficient2]
    proof
      forall x s.
          ((forall x y.
                x IN s /\ y IN s /\ ~(x = y) /\ f x = f y
                ==> g (f y) = neutral op)
           ==> iterate op (IMAGE f s) g = iterate op s (g o f)) /\
          ~(x IN s) /\
          FINITE s
          ==> (forall x' y.
                   x' IN x INSERT s /\
                   y IN x INSERT s /\
                   ~(x' = y) /\
                   f x' = f y
                   ==> g (f y) = neutral op)
          ==> (if f x IN IMAGE f s
               then iterate op (IMAGE f s) g
               else op (g (f x)) (iterate op (IMAGE f s) g)) =
              op ((g o f) x) (iterate op s (g o f)) [sufficient3]
      proof
        now [sufficient4]
          let a be A;
          let s be A->bool;
          thus ((forall x y.
                x IN s /\ y IN s /\ ~(x = y) /\ f x = f y
                ==> g (f y) = neutral op)
           ==> iterate op (IMAGE f s) g = iterate op s (g o f)) /\
          ~(a IN s) /\
          FINITE s
          ==> (forall x' y.
                   x' IN a INSERT s /\ y IN a INSERT s /\ ~(x' = y) /\ f x' = f y
                   ==> g (f y) = neutral op)
          ==> (if f a IN IMAGE f s
               then iterate op (IMAGE f s) g
               else op (g (f a)) (iterate op (IMAGE f s) g)) =
              op ((g o f) a) (iterate op s (g o f))
          proof
            ((forall x y.
                  x IN s /\ y IN s /\ ~(x = y) /\ f x = f y
                  ==> g (f y) = neutral op)
             ==> iterate op (IMAGE f s) g = iterate op s (g o f)) /\
            ~(a IN s) /\
            FINITE s
            ==> (forall x' y.
                     (x' = a \/ x' IN s) /\
                     (y = a \/ y IN s) /\
                     ~(x' = y) /\
                     f x' = f y
                     ==> g (f y) = neutral op)
            ==> (if f a IN IMAGE f s
                 then iterate op (IMAGE f s) g
                 else op (g (f a)) (iterate op (IMAGE f s) g)) =
                op ((g o f) a) (iterate op s (g o f)) [sufficient5]
            proof
              assume ((forall x y.
                    x IN s /\ y IN s /\ ~(x = y) /\ f x = f y
                    ==> g (f y) = neutral op)
               ==> iterate op (IMAGE f s) g = iterate op s (g o f)) /\
              ~(a IN s) /\
              FINITE s [hyp2];
              assume forall x' y.
                  (x' = a \/ x' IN s) /\ (y = a \/ y IN s) /\ ~(x' = y) /\ f x' = f y
                  ==> g (f y) = neutral op [hyp3];
              iterate op s (g o f) = iterate op (IMAGE f s) g [first] by ASM_MESON_TAC [], hyp, hyp2, hyp3;
              (if f a IN IMAGE f s
               then iterate op (IMAGE f s) g
               else op (g (f a)) (iterate op (IMAGE f s) g)) =
              op ((g o f) a) (iterate op (IMAGE f s) g) [second]
              proof
                (if exists x. f a = f x /\ x IN s
                 then iterate op (IMAGE f s) g
                 else op (g (f a)) (iterate op (IMAGE f s) g)) =
                op ((g o f) a) (iterate op (IMAGE f s) g) [sufficient6]
                proof
                  cases;
                  suppose exists x. f a = f x /\ x IN s [case_hyp];
                    g (f a) = neutral op [first2] by ASM_MESON_TAC [MONOIDAL_AC], hyp, hyp2, hyp3, case_hyp;
                    iterate op (IMAGE f s) g = op (neutral op) (iterate op (IMAGE f s) g) [second2] by ASM_MESON_TAC [MONOIDAL_AC], hyp, hyp2, hyp3, case_hyp;
                    iterate op (IMAGE f s) g = op (g (f a)) (iterate op (IMAGE f s) g) [sufficient7] by SUBGOAL_THEN `(g:B->C) ((f:A->B) a) = neutral op` SUBST1_TAC, hyp, hyp2, hyp3, case_hyp, first2, second2;
                    iterate op (IMAGE f s) g = op ((g o f) a) (iterate op (IMAGE f s) g) [reduced] by ASM_REWRITE_TAC [o_THM], hyp, hyp2, hyp3, case_hyp, sufficient7;
                  qed by REWRITE_TAC, case_hyp, reduced;
                  suppose ~(exists x. f a = f x /\ x IN s) [case_hyp2];
                  qed by ASM_REWRITE_TAC [o_THM], hyp, hyp2, hyp3, case_hyp2;
                end;
              qed by REWRITE_TAC [IN_IMAGE], sufficient6;
            qed by SUBGOAL_THEN
              `iterate op s ((g:B->C) o (f:A->B)) = iterate op (IMAGE f s) g`
              SUBST1_TAC, hyp, hyp2, hyp3, first, second;
          qed by REWRITE_TAC [IN_INSERT], sufficient5;
        end;
      qed by MAP_EVERY X_GEN_TAC [`a:A`; `s:A->bool`], hyp, sufficient4;
    qed by ASM_SIMP_TAC [IMAGE_CLAUSES; ITERATE_CLAUSES; FINITE_IMAGE], hyp, sufficient3;
  qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by ONCE_REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let ITERATE_IMAGE_GEN = Miz3_inline.prove
 (`!op. monoidal op
        ==> !f:A->B g:A->C s.
                FINITE s
                ==> iterate op s g =
                    iterate op (IMAGE f s)
                       (\y. iterate op {x | x IN s /\ f x = y} g)`,
  ("@binding:iterate.ml:763:4:ITERATE_IMAGE_GEN:0", {miz|!(op:C->C->C).
    (monoidal:(C->C->C)->bool) (op:C->C->C)
    ==> (!(f:A->B) (g:A->C) (s:A->bool).
             (FINITE:(A->bool)->bool) (s:A->bool)
             ==> (iterate:(C->C->C)->(A->bool)->(A->C)->C) (op:C->C->C)
                 (s:A->bool)
                 (g:A->C) =
                 (iterate:(C->C->C)->(B->bool)->(B->C)->C) (op:C->C->C)
                 ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                 (s:A->bool))
                 (\(y:B).
                      (iterate:(C->C->C)->(A->bool)->(A->C)->C)
                      (op:C->C->C)
                      {(x:A) | (x:A) IN (s:A->bool) /\
                               (f:A->B) (x:A) = (y:B)}
                      (g:A->C))) [1]
proof
  !(op:C->C->C) (s:A->bool) (f:A->B) (g:A->C).
      (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (monoidal:(C->C->C)->bool) (op:C->C->C)
      ==> (iterate:(C->C->C)->(A->bool)->(A->C)->C) (op:C->C->C)
          (s:A->bool)
          (g:A->C) =
          (iterate:(C->C->C)->(B->bool)->(B->C)->C) (op:C->C->C)
          ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool))
          (\(y:B).
               (iterate:(C->C->C)->(A->bool)->(A->C)->C) (op:C->C->C)
               {(x:A) | (x:A) IN (s:A->bool) /\ (f:A->B) (x:A) = (y:B)}
               (g:A->C)) [2]
  proof
    let op be C->C->C;
    let s be A->bool;
    let f be A->B;
    let g be A->C;
    assume (FINITE:(A->bool)->bool) (s:A->bool) [3];
    assume (monoidal:(C->C->C)->bool) (op:C->C->C) [4];
    !(x:A).
        (x:A) IN (s:A->bool)
        ==> (g:A->C) (x:A) =
            (iterate:(C->C->C)->(B->bool)->(B->C)->C) (op:C->C->C)
            {(y:B) | (y:B) IN
                     (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                     (s:A->bool) /\
                     (f:A->B) (x:A) = (y:B)}
            (\(y:B). (g:A->C) (x:A)) [5]
    proof
      let x be A;
      (x:A) IN (s:A->bool)
      ==> (g:A->C) (x:A) =
          (iterate:(C->C->C)->(B->bool)->(B->C)->C) (op:C->C->C)
          {(y:B) | (y:B) IN
                   (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                   (s:A->bool) /\
                   (f:A->B) (x:A) = (y:B)}
          (\(y:B). (g:A->C) (x:A)) [6]
      proof
        assume (x:A) IN (s:A->bool) [7];
        {(y:B) | (y:B) IN
                 (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                 (s:A->bool) /\
                 (f:A->B) (x:A) = (y:B)} =
        {(f:A->B) (x:A)} [8]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM SET_TAC []),4,3,7;
        (g:A->C) (x:A) =
        (iterate:(C->C->C)->(B->bool)->(B->C)->C) (op:C->C->C)
        {(f:A->B) (x:A)}
        (\(y:B). (g:A->C) (x:A)) [9]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [ITERATE_SING]),4,3,7;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "{y | y IN IMAGE (f:A->B) s /\\ f x = y} = {(f x)}")
  SUBST1_TAC),4,3,7,8,9;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),4,3,6;
    !(x:A).
        (x:A) IN (s:A->bool)
        ==> (g:A->C) (x:A) =
            (\(x:A).
                 (iterate:(C->C->C)->(B->bool)->(B->C)->C) (op:C->C->C)
                 {(y:B) | (y:B) IN
                          (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                          (s:A->bool) /\
                          (f:A->B) (x:A) = (y:B)}
                 (\(y:B). (g:A->C) (x:A)))
            (x:A) [10]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [])),4,3,5;
    (iterate:(C->C->C)->(A->bool)->(A->C)->C) (op:C->C->C) (s:A->bool)
    (g:A->C) =
    (iterate:(C->C->C)->(A->bool)->(A->C)->C) (op:C->C->C) (s:A->bool)
    (\(x:A).
         (iterate:(C->C->C)->(B->bool)->(B->C)->C) (op:C->C->C)
         {(y:B) | (y:B) IN
                  (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                  (s:A->bool) /\
                  (f:A->B) (x:A) = (y:B)}
         (\(y:B). (g:A->C) (x:A))) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MATCH_MP_TAC (MATCH_MP ITERATE_EQ))),4,3,10;
    ((FINITE:(A->bool)->bool) (s:A->bool) /\
     (FINITE:(B->bool)->bool)
     ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool))
     ==> (iterate:(C->C->C)->(A->bool)->(A->C)->C) (op:C->C->C)
         (s:A->bool)
         (\(x:A).
              (iterate:(C->C->C)->(B->bool)->(B->C)->C) (op:C->C->C)
              ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool))
              (\(y:B).
                   if (f:A->B) (x:A) = (y:B)
                   then (g:A->C) (x:A)
                   else (neutral:(C->C->C)->C) (op:C->C->C))) =
         (iterate:(C->C->C)->(B->bool)->(B->C)->C) (op:C->C->C)
         ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool))
         (\(j:B).
              (iterate:(C->C->C)->(A->bool)->(A->C)->C) (op:C->C->C)
              (s:A->bool)
              (\(x:A).
                   (\(y:B).
                        if (f:A->B) (x:A) = (y:B)
                        then (g:A->C) (x:A)
                        else (neutral:(C->C->C)->C) (op:C->C->C))
                   (j:B))))
    ==> (iterate:(C->C->C)->(A->bool)->(A->C)->C) (op:C->C->C)
        (s:A->bool)
        (\(x:A).
             (iterate:(C->C->C)->(B->bool)->(B->C)->C) (op:C->C->C)
             ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool))
             (\(y:B).
                  if (f:A->B) (x:A) = (y:B)
                  then (g:A->C) (x:A)
                  else (neutral:(C->C->C)->C) (op:C->C->C))) =
        (iterate:(C->C->C)->(B->bool)->(B->C)->C) (op:C->C->C)
        ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool))
        (\(y:B).
             (iterate:(C->C->C)->(A->bool)->(A->C)->C) (op:C->C->C)
             (s:A->bool)
             (\(x:A).
                  if (f:A->B) (x:A) = (y:B)
                  then (g:A->C) (x:A)
                  else (neutral:(C->C->C)->C) (op:C->C->C))) [12]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [FINITE_IMAGE])),4,3;
    (iterate:(C->C->C)->(A->bool)->(A->C)->C) (op:C->C->C) (s:A->bool)
    (\(x:A).
         (iterate:(C->C->C)->(B->bool)->(B->C)->C) (op:C->C->C)
         ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool))
         (\(y:B).
              if (f:A->B) (x:A) = (y:B)
              then (g:A->C) (x:A)
              else (neutral:(C->C->C)->C) (op:C->C->C))) =
    (iterate:(C->C->C)->(B->bool)->(B->C)->C) (op:C->C->C)
    ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool))
    (\(y:B).
         (iterate:(C->C->C)->(A->bool)->(A->C)->C) (op:C->C->C)
         (s:A->bool)
         (\(x:A).
              if (f:A->B) (x:A) = (y:B)
              then (g:A->C) (x:A)
              else (neutral:(C->C->C)->C) (op:C->C->C))) [13] by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM
  (fun th ->
     W
       ((o)
          ((o)
             ((o) MP_TAC
                (PART_MATCH ((o) lhand rand) (MATCH_MP ITERATE_SWAP th)))
             lhand) snd))),4,3,12;
    (iterate:(C->C->C)->(A->bool)->(A->C)->C) (op:C->C->C) (s:A->bool)
    (\(x:A).
         (iterate:(C->C->C)->(B->bool)->(B->C)->C) (op:C->C->C)
         {(y:B) | (y:B) IN
                  (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                  (s:A->bool) /\
                  (f:A->B) (x:A) = (y:B)}
         (\(y:B). (g:A->C) (x:A))) =
    (iterate:(C->C->C)->(B->bool)->(B->C)->C) (op:C->C->C)
    ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool))
    (\(y:B).
         (iterate:(C->C->C)->(A->bool)->(A->C)->C) (op:C->C->C)
         {(x:A) | (x:A) IN (s:A->bool) /\ (f:A->B) (x:A) = (y:B)}
         (g:A->C)) [14]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [ITERATE_RESTRICT_SET]),4,3,13;
    (iterate:(C->C->C)->(A->bool)->(A->C)->C) (op:C->C->C) (s:A->bool)
    (g:A->C) =
    (iterate:(C->C->C)->(A->bool)->(A->C)->C) (op:C->C->C) (s:A->bool)
    (\(x:A).
         (iterate:(C->C->C)->(B->bool)->(B->C)->C) (op:C->C->C)
         {(y:B) | (y:B) IN
                  (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                  (s:A->bool) /\
                  (f:A->B) (x:A) = (y:B)}
         (\(y:B). (g:A->C) (x:A))) /\
    (iterate:(C->C->C)->(A->bool)->(A->C)->C) (op:C->C->C) (s:A->bool)
    (\(x:A).
         (iterate:(C->C->C)->(B->bool)->(B->C)->C) (op:C->C->C)
         {(y:B) | (y:B) IN
                  (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                  (s:A->bool) /\
                  (f:A->B) (x:A) = (y:B)}
         (\(y:B). (g:A->C) (x:A))) =
    (iterate:(C->C->C)->(B->bool)->(B->C)->C) (op:C->C->C)
    ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool))
    (\(y:B).
         (iterate:(C->C->C)->(A->bool)->(A->C)->C) (op:C->C->C)
         {(x:A) | (x:A) IN (s:A->bool) /\ (f:A->B) (x:A) = (y:B)}
         (g:A->C)) [15]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,11,14;
    ?(y:C).
        (iterate:(C->C->C)->(A->bool)->(A->C)->C) (op:C->C->C)
        (s:A->bool)
        (g:A->C) =
        (y:C) /\
        (y:C) =
        (iterate:(C->C->C)->(B->bool)->(B->C)->C) (op:C->C->C)
        ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool))
        (\(y:B).
             (iterate:(C->C->C)->(A->bool)->(A->C)->C) (op:C->C->C)
             {(x:A) | (x:A) IN (s:A->bool) /\ (f:A->B) (x:A) = (y:B)}
             (g:A->C)) [16]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC
  (parse_term
     "iterate op s (\\x:A. iterate op {y:B | y IN IMAGE f s /\\ (f x = y)}\n       (\\y. (g:A->C) x))")),4,3,15;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC EQ_TRANS),4,3,16;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let ITERATE_CASES = Miz3_inline.prove
 (`!op. monoidal op
        ==> !s P f g:A->B.
                FINITE s
                ==> iterate op s (\x. if P x then f x else g x) =
                    op (iterate op {x | x IN s /\ P x} f)
                       (iterate op {x | x IN s /\ ~P x} g)`,
  ("@binding:iterate.ml:783:4:ITERATE_CASES:0", {miz|!(op:B->B->B).
    (monoidal:(B->B->B)->bool) (op:B->B->B)
    ==> (!(s:A->bool) (P:A->bool) (f:A->B) (g:A->B).
             (FINITE:(A->bool)->bool) (s:A->bool)
             ==> (iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
                 (s:A->bool)
                 (\(x:A).
                      if (P:A->bool) (x:A)
                      then (f:A->B) (x:A)
                      else (g:A->B) (x:A)) =
                 (op:B->B->B)
                 ((iterate:(B->B->B)->(A->bool)->(A->B)->B)
                  (op:B->B->B)
                  {(x:A) | (x:A) IN (s:A->bool) /\ (P:A->bool) (x:A)}
                 (f:A->B))
                 ((iterate:(B->B->B)->(A->bool)->(A->B)->B)
                  (op:B->B->B)
                  {(x:A) | (x:A) IN (s:A->bool) /\ ~(P:A->bool) (x:A)}
                 (g:A->B))) [1]
proof
  !(f:A->B) (g:A->B) (op:B->B->B) (s:A->bool) (P:A->bool).
      (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (monoidal:(B->B->B)->bool) (op:B->B->B)
      ==> (iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
          (s:A->bool)
          (\(x:A).
               if (P:A->bool) (x:A)
               then (f:A->B) (x:A)
               else (g:A->B) (x:A)) =
          (op:B->B->B)
          ((iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
           {(x:A) | (x:A) IN (s:A->bool) /\ (P:A->bool) (x:A)}
          (f:A->B))
          ((iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
           {(x:A) | (x:A) IN (s:A->bool) /\ ~(P:A->bool) (x:A)}
          (g:A->B)) [2]
  proof
    let f g be A->B;
    let op be B->B->B;
    let s P be A->bool;
    assume (FINITE:(A->bool)->bool) (s:A->bool) [3];
    assume (monoidal:(B->B->B)->bool) (op:B->B->B) [4];
    (s:A->bool) =
    {(x:A) | (x:A) IN (s:A->bool) /\ (P:A->bool) (x:A)} UNION
    {(x:A) | (x:A) IN (s:A->bool) /\ ~(P:A->bool) (x:A)} [5]
      by MIZ3_HOL_CONTEXT [""; ""] (SET_TAC []),4,3;
    (iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B) (s:A->bool) =
    (iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
    ({(x:A) | (x:A) IN (s:A->bool) /\ (P:A->bool) (x:A)} UNION
     {(x:A) | (x:A) IN (s:A->bool) /\ ~(P:A->bool) (x:A)}) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_TERM_TAC),4,3,5;
    (iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B) (s:A->bool)
    (\(x:A).
         if (P:A->bool) (x:A) then (f:A->B) (x:A) else (g:A->B) (x:A)) =
    (iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
    ({(x:A) | (x:A) IN (s:A->bool) /\ (P:A->bool) (x:A)} UNION
     {(x:A) | (x:A) IN (s:A->bool) /\ ~(P:A->bool) (x:A)})
    (\(x:A).
         if (P:A->bool) (x:A) then (f:A->B) (x:A) else (g:A->B) (x:A)) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_THM_TAC),4,3,6;
    (iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B) (s:A->bool)
    (\(x:A).
         if (P:A->bool) (x:A) then (f:A->B) (x:A) else (g:A->B) (x:A)) =
    (op:B->B->B)
    ((iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
     {(x:A) | (x:A) IN (s:A->bool) /\ (P:A->bool) (x:A)}
    (\(x:A).
         if (P:A->bool) (x:A) then (f:A->B) (x:A) else (g:A->B) (x:A)))
    ((iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
     {(x:A) | (x:A) IN (s:A->bool) /\ ~(P:A->bool) (x:A)}
    (\(x:A).
         if (P:A->bool) (x:A) then (f:A->B) (x:A) else (g:A->B) (x:A))) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM
  (fun th ->
     ASM_SIMP_TAC
       [GSYM (MATCH_MP ITERATE_UNION th);
       FINITE_RESTRICT;
       SET_RULE
         (parse_term "DISJOINT {x | x IN s /\\ P x} {x | x IN s /\\ ~P x}")])),4,3,7;
    !(x:A).
        (x:A) IN {(x:A) | (x:A) IN (s:A->bool) /\ (P:A->bool) (x:A)}
        ==> (\(x:A).
                 if (P:A->bool) (x:A)
                 then (f:A->B) (x:A)
                 else (g:A->B) (x:A))
            (x:A) =
            (f:A->B) (x:A) [9]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC [IN_ELIM_THM])),4,3;
    (iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
    {(x:A) | (x:A) IN (s:A->bool) /\ (P:A->bool) (x:A)}
    (\(x:A).
         if (P:A->bool) (x:A) then (f:A->B) (x:A) else (g:A->B) (x:A)) =
    (iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
    {(x:A) | (x:A) IN (s:A->bool) /\ (P:A->bool) (x:A)}
    (f:A->B) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MATCH_MP_TAC (MATCH_MP ITERATE_EQ))),4,3,9;
    !(x:A).
        (x:A) IN {(x:A) | (x:A) IN (s:A->bool) /\ ~(P:A->bool) (x:A)}
        ==> (\(x:A).
                 if (P:A->bool) (x:A)
                 then (f:A->B) (x:A)
                 else (g:A->B) (x:A))
            (x:A) =
            (g:A->B) (x:A) [11]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC [IN_ELIM_THM])),4,3;
    (iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
    {(x:A) | (x:A) IN (s:A->bool) /\ ~(P:A->bool) (x:A)}
    (\(x:A).
         if (P:A->bool) (x:A) then (f:A->B) (x:A) else (g:A->B) (x:A)) =
    (iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
    {(x:A) | (x:A) IN (s:A->bool) /\ ~(P:A->bool) (x:A)}
    (g:A->B) [12]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MATCH_MP_TAC (MATCH_MP ITERATE_EQ))),4,3,11;
    (op:B->B->B)
    ((iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
     {(x:A) | (x:A) IN (s:A->bool) /\ (P:A->bool) (x:A)}
    (\(x:A).
         if (P:A->bool) (x:A) then (f:A->B) (x:A) else (g:A->B) (x:A)))
    ((iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
     {(x:A) | (x:A) IN (s:A->bool) /\ ~(P:A->bool) (x:A)}
    (\(x:A).
         if (P:A->bool) (x:A) then (f:A->B) (x:A) else (g:A->B) (x:A))) =
    (op:B->B->B)
    ((iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
     {(x:A) | (x:A) IN (s:A->bool) /\ (P:A->bool) (x:A)}
    (f:A->B))
    ((iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
     {(x:A) | (x:A) IN (s:A->bool) /\ ~(P:A->bool) (x:A)}
    (g:A->B)) [13] by MIZ3_HOL_BRANCHES [""; ""] 2 (BINOP_TAC),4,3,10,12;
    (iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B) (s:A->bool)
    (\(x:A).
         if (P:A->bool) (x:A) then (f:A->B) (x:A) else (g:A->B) (x:A)) =
    (op:B->B->B)
    ((iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
     {(x:A) | (x:A) IN (s:A->bool) /\ (P:A->bool) (x:A)}
    (\(x:A).
         if (P:A->bool) (x:A) then (f:A->B) (x:A) else (g:A->B) (x:A)))
    ((iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
     {(x:A) | (x:A) IN (s:A->bool) /\ ~(P:A->bool) (x:A)}
    (\(x:A).
         if (P:A->bool) (x:A) then (f:A->B) (x:A) else (g:A->B) (x:A))) /\
    (op:B->B->B)
    ((iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
     {(x:A) | (x:A) IN (s:A->bool) /\ (P:A->bool) (x:A)}
    (\(x:A).
         if (P:A->bool) (x:A) then (f:A->B) (x:A) else (g:A->B) (x:A)))
    ((iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
     {(x:A) | (x:A) IN (s:A->bool) /\ ~(P:A->bool) (x:A)}
    (\(x:A).
         if (P:A->bool) (x:A) then (f:A->B) (x:A) else (g:A->B) (x:A))) =
    (op:B->B->B)
    ((iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
     {(x:A) | (x:A) IN (s:A->bool) /\ (P:A->bool) (x:A)}
    (f:A->B))
    ((iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
     {(x:A) | (x:A) IN (s:A->bool) /\ ~(P:A->bool) (x:A)}
    (g:A->B)) [14] by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,8,13;
    ?(y:B).
        (iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
        (s:A->bool)
        (\(x:A).
             if (P:A->bool) (x:A)
             then (f:A->B) (x:A)
             else (g:A->B) (x:A)) =
        (y:B) /\
        (y:B) =
        (op:B->B->B)
        ((iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
         {(x:A) | (x:A) IN (s:A->bool) /\ (P:A->bool) (x:A)}
        (f:A->B))
        ((iterate:(B->B->B)->(A->bool)->(A->B)->B) (op:B->B->B)
         {(x:A) | (x:A) IN (s:A->bool) /\ ~(P:A->bool) (x:A)}
        (g:A->B)) [15]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC
  (parse_term
     "op (iterate op {x | x IN s /\\ P x} (\\x. if P x then f x else (g:A->B) x))\n       (iterate op {x | x IN s /\\ ~P x} (\\x. if P x then f x else g x))")),4,3,14;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC EQ_TRANS),4,3,15;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let ITERATE_OP_GEN = Miz3_inline.prove
 (`!op. monoidal op
        ==> !f g:A->B s.
                FINITE(support op f s) /\ FINITE(support op g s)
                ==> iterate op s (\x. op (f x) (g x)) =
                    op (iterate op s f) (iterate op s g)`,
  ("@binding:iterate.ml:802:4:ITERATE_OP_GEN:0", {miz|!op. (monoidal op
==> (forall (f :A->B) g s.
         FINITE (support op (f :A->B) s) /\ FINITE (support op g s)
         ==> iterate op s (\x. op ((f :A->B) x) (g x)) =
             op (iterate op s (f :A->B)) (iterate op s g)))
proof
  let op be B->B->B;
  assume monoidal op [hyp];
  let f g be A->B;
  let s be A->bool;
  assume FINITE (support op f s) /\ FINITE (support op g s) [hyp2];
  iterate op (support op (\x. op (f x) (g x)) s) (\x. op (f x) (g x)) =
  op (iterate op (support op f s) f) (iterate op (support op g s) g) [sufficient]
  proof
    exists y.
        iterate op (support op (\x. op (f x) (g x)) s) (\x. op (f x) (g x)) =
        y /\
        y =
        op (iterate op (support op f s) f) (iterate op (support op g s) g) [sufficient2]
    proof
      take iterate op (support op f s UNION support op g s) (\x. op (f x) (g x));
      thus iterate op (support op (\x. op (f x) (g x)) s) (\x. op (f x) (g x)) =
      iterate op (support op f s UNION support op g s) (\x. op (f x) (g x))
      proof
        support op (\x. op (f x) (g x)) s SUBSET
        support op f s UNION support op g s /\
        (forall x.
             x IN support op f s UNION support op g s /\
             ~(x IN support op (\x. op (f x) (g x)) s)
             ==> (\x. op (f x) (g x)) x = neutral op) [sufficient7] by (REWRITE_TAC [support; IN_ELIM_THM; SUBSET; IN_UNION] THEN ASM_MESON_TAC [monoidal]), hyp, hyp2;
        iterate op (support op f s UNION support op g s) (\x. op (f x) (g x)) =
        iterate op (support op (\x. op (f x) (g x)) s) (\x. op (f x) (g x)) [sufficient6] by FIRST_ASSUM ((o) MATCH_MP_TAC (MATCH_MP ITERATE_SUPERSET)), hyp, hyp2, sufficient7;
      qed by CONV_TAC SYM_CONV, hyp, hyp2, sufficient6;
      thus iterate op (support op f s UNION support op g s) (\x. op (f x) (g x)) =
      op (iterate op (support op f s) f) (iterate op (support op g s) g)
      proof
        op (iterate op (support op f s UNION support op g s) f)
        (iterate op (support op f s UNION support op g s) g) =
        op (iterate op (support op f s) f) (iterate op (support op g s) g) [sufficient3]
        proof
          iterate op (support op f s UNION support op g s) f =
          iterate op (support op f s) f [first]
          proof
            support op f s SUBSET support op f s UNION support op g s /\
            (forall x.
                 x IN support op f s UNION support op g s /\ ~(x IN support op f s)
                 ==> f x = neutral op) [sufficient4] by (REWRITE_TAC [support; IN_ELIM_THM; SUBSET; IN_UNION] THEN ASM_MESON_TAC [monoidal]), hyp, hyp2;
          qed by FIRST_ASSUM ((o) MATCH_MP_TAC (MATCH_MP ITERATE_SUPERSET)), hyp, hyp2, sufficient4;
          iterate op (support op f s UNION support op g s) g =
          iterate op (support op g s) g [second]
          proof
            support op g s SUBSET support op f s UNION support op g s /\
            (forall x.
                 x IN support op f s UNION support op g s /\ ~(x IN support op g s)
                 ==> g x = neutral op) [sufficient5] by (REWRITE_TAC [support; IN_ELIM_THM; SUBSET; IN_UNION] THEN ASM_MESON_TAC [monoidal]), hyp, hyp2;
          qed by FIRST_ASSUM ((o) MATCH_MP_TAC (MATCH_MP ITERATE_SUPERSET)), hyp, hyp2, sufficient5;
        qed by BINOP_TAC, hyp, hyp2, first, second;
      qed by ASM_SIMP_TAC [ITERATE_OP; FINITE_UNION], hyp, hyp2, sufficient3;
    end;
  qed by MATCH_MP_TAC EQ_TRANS, sufficient2;
qed by ONCE_REWRITE_TAC [GSYM ITERATE_SUPPORT], sufficient;
|miz}));;

let ITERATE_CLAUSES_NUMSEG = Miz3_inline.prove
 (`!op. monoidal op
        ==> (!m. iterate op (m..0) f = if m = 0 then f(0) else neutral op) /\
            (!m n. iterate op (m..SUC n) f :A =
                   if m <= SUC n then op (iterate op (m..n) f) (f(SUC n))
                   else iterate op (m..n) f)`,
  ("@binding:iterate.ml:819:4:ITERATE_CLAUSES_NUMSEG:0", {miz|parameter f be num->A;
!op. (monoidal op
==> (forall m.
         iterate op (m..0) f = (if m = 0 then f 0 else neutral op)) /\
    (forall m n.
         iterate op (m..SUC n) f =
         (if m <= SUC n
          then op (iterate op (m..n) f) (f (SUC n))
          else iterate op (m..n) f)))
proof
  forall op.
      monoidal op
      ==> (forall m.
               iterate op (if m = 0 then {0} else {}) f =
               (if m = 0 then f 0 else neutral op)) /\
          (forall m n.
               iterate op
               (if m <= SUC n then SUC n INSERT (m..n) else m..n)
               f =
               (if m <= SUC n
                then op (iterate op (m..n) f) (f (SUC n))
                else iterate op (m..n) f)) [sufficient]
  proof
    now [first]
      let m be num;
      let op be A->A->A;
      assume monoidal op [hyp];
      thus iterate op (if m = 0 then {0} else {}) f =
      (if m = 0 then f 0 else neutral op)
      proof
        cases;
        suppose m = 0 [case_hyp];
          (if 0 IN {} then neutral op else op (f 0) (neutral op)) = f 0 [sufficient2] by (REWRITE_TAC [ARITH_RULE `~(SUC n <= n)`; NOT_IN_EMPTY] THEN ASM_MESON_TAC [monoidal]), hyp, case_hyp;
          iterate op {0} f = (if true then f 0 else neutral op) [reduced] by ASM_SIMP_TAC [ITERATE_CLAUSES; FINITE_NUMSEG; IN_NUMSEG; FINITE_EMPTY], hyp, case_hyp, sufficient2;
        qed by REWRITE_TAC, case_hyp, reduced;
        suppose ~(m = 0) [case_hyp2];
        qed by ASM_SIMP_TAC [ITERATE_CLAUSES; FINITE_NUMSEG; IN_NUMSEG; FINITE_EMPTY], hyp, case_hyp2;
      end;
    end;
    now [second]
      let op be A->A->A;
      let m n be num;
      assume monoidal op [hyp2];
      thus iterate op (if m <= SUC n then SUC n INSERT (m..n) else m..n) f =
      (if m <= SUC n
       then op (iterate op (m..n) f) (f (SUC n))
       else iterate op (m..n) f)
      proof
        cases;
        suppose m <= SUC n [case_hyp3];
          (if SUC n <= n
           then iterate op (m..n) f
           else op (f (SUC n)) (iterate op (m..n) f)) =
          op (iterate op (m..n) f) (f (SUC n)) [sufficient3] by (REWRITE_TAC [ARITH_RULE `~(SUC n <= n)`; NOT_IN_EMPTY] THEN ASM_MESON_TAC [monoidal]), hyp2, case_hyp3;
          iterate op (SUC n INSERT (m..n)) f =
          (if true
           then op (iterate op (m..n) f) (f (SUC n))
           else iterate op (m..n) f) [reduced2] by ASM_SIMP_TAC [ITERATE_CLAUSES; FINITE_NUMSEG; IN_NUMSEG; FINITE_EMPTY], hyp2, case_hyp3, sufficient3;
        qed by REWRITE_TAC, case_hyp3, reduced2;
        suppose ~(m <= SUC n) [case_hyp4];
        qed by REWRITE_TAC, case_hyp4;
      end;
    end;
  qed by REPEAT STRIP_TAC, first, second;
qed by REWRITE_TAC [NUMSEG_CLAUSES], sufficient;
|miz}));;

let ITERATE_CLAUSES_NUMSEG_LT = Miz3_inline.prove
 (`!op. monoidal op
        ==> iterate op {i | i < 0} f :A = neutral op /\
            (!k. iterate op {i | i < SUC k} f =
                 op (iterate op {i | i < k} f) (f k))`,
  ("@binding:iterate.ml:831:4:ITERATE_CLAUSES_NUMSEG_LT:0", {miz|parameter f be num->A;
!op. (monoidal op
==> iterate op {i | i < 0} f = neutral op /\
    (forall k.
         iterate op {i | i < SUC k} f =
         op (iterate op {i | i < k} f) (f k)))
proof
  forall op.
      monoidal op
      ==> (forall k.
               (if k IN {i | i < k}
                then iterate op {i | i < k} f
                else op (f k) (iterate op {i | i < k} f)) =
               op (iterate op {i | i < k} f) (f k)) [sufficient] by (REWRITE_TAC [IN_ELIM_THM; LT_REFL; monoidal] THEN MESON_TAC []);
qed by SIMP_TAC [NUMSEG_CLAUSES_LT; ITERATE_CLAUSES; FINITE_NUMSEG_LT], sufficient;
|miz}));;

let ITERATE_CLAUSES_NUMSEG_LE = Miz3_inline.prove
 (`!op. monoidal op
        ==> iterate op {i | i <= 0} f :A = f 0 /\
            (!k. iterate op {i | i <= SUC k} f =
                 op (iterate op {i | i <= k} f) (f(SUC k)))`,
  ("@binding:iterate.ml:839:4:ITERATE_CLAUSES_NUMSEG_LE:0", {miz|parameter f be num->A;
!op. (monoidal op
==> iterate op {i | i <= 0} f = f 0 /\
    (forall k.
         iterate op {i | i <= SUC k} f =
         op (iterate op {i | i <= k} f) (f (SUC k))))
proof
  forall op.
      monoidal op
      ==> (forall k.
               (if SUC k IN {i | i <= k}
                then iterate op {i | i <= k} f
                else op (f (SUC k)) (iterate op {i | i <= k} f)) =
               op (iterate op {i | i <= k} f) (f (SUC k))) [sufficient] by (REWRITE_TAC [monoidal; IN_ELIM_THM; ARITH_RULE `~(SUC k <= k)`] THEN MESON_TAC []);
qed by SIMP_TAC [NUMSEG_CLAUSES_LE; ITERATE_CLAUSES; FINITE_NUMSEG_LE; ITERATE_SING], sufficient;
|miz}));;

let ITERATE_PAIR = Miz3_inline.prove
 (`!op. monoidal op
        ==> !f m n. iterate op (2*m..2*n+1) f :A =
                    iterate op (m..n) (\i. op (f(2*i)) (f(2*i+1)))`,
  ("@binding:iterate.ml:849:4:ITERATE_PAIR:0", {miz|!(op:A->A->A).
    (monoidal:(A->A->A)->bool) (op:A->A->A)
    ==> (!(f:num->A) (m:num) (n:num).
             (iterate:(A->A->A)->(num->bool)->(num->A)->A) (op:A->A->A)
             (2 * (m:num)..2 * (n:num) + 1)
             (f:num->A) =
             (iterate:(A->A->A)->(num->bool)->(num->A)->A) (op:A->A->A)
             ((m:num)..(n:num))
             (\(i:num).
                  (op:A->A->A) ((f:num->A) (2 * (i:num)))
                  ((f:num->A) (2 * (i:num) + 1)))) [1]
proof
  let op be A->A->A;
  (monoidal:(A->A->A)->bool) (op:A->A->A)
  ==> (!(f:num->A) (m:num) (n:num).
           (iterate:(A->A->A)->(num->bool)->(num->A)->A) (op:A->A->A)
           (2 * (m:num)..2 * (n:num) + 1)
           (f:num->A) =
           (iterate:(A->A->A)->(num->bool)->(num->A)->A) (op:A->A->A)
           ((m:num)..(n:num))
           (\(i:num).
                (op:A->A->A) ((f:num->A) (2 * (i:num)))
                ((f:num->A) (2 * (i:num) + 1)))) [2]
  proof
    assume (monoidal:(A->A->A)->bool) (op:A->A->A) [3];
    !(f:num->A) (m:num) (n:num).
        (iterate:(A->A->A)->(num->bool)->(num->A)->A) (op:A->A->A)
        (2 * (m:num)..2 * (n:num) + 1)
        (f:num->A) =
        (iterate:(A->A->A)->(num->bool)->(num->A)->A) (op:A->A->A)
        ((m:num)..(n:num))
        (\(i:num).
             (op:A->A->A) ((f:num->A) (2 * (i:num)))
             ((f:num->A) (2 * (i:num) + 1))) [4]
    proof
      let f be num->A;
      !(m:num) (n:num).
          (iterate:(A->A->A)->(num->bool)->(num->A)->A) (op:A->A->A)
          (2 * (m:num)..2 * (n:num) + 1)
          (f:num->A) =
          (iterate:(A->A->A)->(num->bool)->(num->A)->A) (op:A->A->A)
          ((m:num)..(n:num))
          (\(i:num).
               (op:A->A->A) ((f:num->A) (2 * (i:num)))
               ((f:num->A) (2 * (i:num) + 1))) [5]
      proof
        let m be num;
        (m:num) = 0
        ==> (op:A->A->A)
            (if 2 * (m:num) = 0
             then (f:num->A) 0
             else (neutral:(A->A->A)->A) (op:A->A->A))
            ((f:num->A) ((SUC:num->num) 0)) =
            (if (T:bool)
             then (op:A->A->A) ((f:num->A) (2 * 0))
                  ((f:num->A) (2 * 0 + (SUC:num->num) 0))
             else (neutral:(A->A->A)->A) (op:A->A->A)) [6]
        proof
          assume (m:num) = 0 [7];
        qed
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [MULT_EQ_0; ARITH]),3,7;
        ~((m:num) = 0)
        ==> (if 2 * (m:num) = 0
             then (f:num->A) 0
             else (neutral:(A->A->A)->A) (op:A->A->A)) =
            (if (F:bool)
             then (op:A->A->A) ((f:num->A) (2 * 0))
                  ((f:num->A) (2 * 0 + (SUC:num->num) 0))
             else (neutral:(A->A->A)->A) (op:A->A->A)) [8]
        proof
          assume ~((m:num) = 0) [9];
        qed
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [MULT_EQ_0; ARITH]),3,9;
        (if (m:num) = 0
         then (op:A->A->A)
              (if 2 * (m:num) = 0
               then (f:num->A) 0
               else (neutral:(A->A->A)->A) (op:A->A->A))
              ((f:num->A) ((SUC:num->num) 0))
         else if 2 * (m:num) = 0
              then (f:num->A) 0
              else (neutral:(A->A->A)->A) (op:A->A->A)) =
        (if (m:num) = 0
         then (op:A->A->A) ((f:num->A) (2 * 0))
              ((f:num->A) (2 * 0 + (SUC:num->num) 0))
         else (neutral:(A->A->A)->A) (op:A->A->A)) [10]
          by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),3,6,8;
        (if 2 * (m:num) <= (SUC:num->num) 0
         then (op:A->A->A)
              (if 2 * (m:num) = 0
               then (f:num->A) 0
               else (neutral:(A->A->A)->A) (op:A->A->A))
              ((f:num->A) ((SUC:num->num) 0))
         else if 2 * (m:num) = 0
              then (f:num->A) 0
              else (neutral:(A->A->A)->A) (op:A->A->A)) =
        (if (m:num) = 0
         then (op:A->A->A) ((f:num->A) (2 * 0))
              ((f:num->A) (2 * 0 + (SUC:num->num) 0))
         else (neutral:(A->A->A)->A) (op:A->A->A)) [11]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "2 * m <= SUC 0 <=> m = 0")]),3,10;
        (iterate:(A->A->A)->(num->bool)->(num->A)->A) (op:A->A->A)
        (2 * (m:num)..1)
        (f:num->A) =
        (iterate:(A->A->A)->(num->bool)->(num->A)->A) (op:A->A->A)
        ((m:num)..0)
        (\(i:num).
             (op:A->A->A) ((f:num->A) (2 * (i:num)))
             ((f:num->A) (2 * (i:num) + 1))) [12]
          by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [num_CONV (parse_term "1"); ITERATE_CLAUSES_NUMSEG]),3,11;
        (iterate:(A->A->A)->(num->bool)->(num->A)->A) (op:A->A->A)
        (2 * (m:num)..2 * 0 + 1)
        (f:num->A) =
        (iterate:(A->A->A)->(num->bool)->(num->A)->A) (op:A->A->A)
        ((m:num)..0)
        (\(i:num).
             (op:A->A->A) ((f:num->A) (2 * (i:num)))
             ((f:num->A) (2 * (i:num) + 1))) [13]
          by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC NUM_REDUCE_CONV),3,12;
        !(n:num).
            (iterate:(A->A->A)->(num->bool)->(num->A)->A) (op:A->A->A)
            (2 * (m:num)..2 * (n:num) + 1)
            (f:num->A) =
            (iterate:(A->A->A)->(num->bool)->(num->A)->A) (op:A->A->A)
            ((m:num)..(n:num))
            (\(i:num).
                 (op:A->A->A) ((f:num->A) (2 * (i:num)))
                 ((f:num->A) (2 * (i:num) + 1)))
            ==> (iterate:(A->A->A)->(num->bool)->(num->A)->A)
                (op:A->A->A)
                (2 * (m:num)..2 * (SUC:num->num) (n:num) + 1)
                (f:num->A) =
                (iterate:(A->A->A)->(num->bool)->(num->A)->A)
                (op:A->A->A)
                ((m:num)..(SUC:num->num) (n:num))
                (\(i:num).
                     (op:A->A->A) ((f:num->A) (2 * (i:num)))
                     ((f:num->A) (2 * (i:num) + 1))) [14]
        proof
          let n be num;
          assume (iterate:(A->A->A)->(num->bool)->(num->A)->A)
                 (op:A->A->A)
                 (2 * (m:num)..2 * (n:num) + 1)
                 (f:num->A) =
                 (iterate:(A->A->A)->(num->bool)->(num->A)->A)
                 (op:A->A->A)
                 ((m:num)..(n:num))
                 (\(i:num).
                      (op:A->A->A) ((f:num->A) (2 * (i:num)))
                      ((f:num->A) (2 * (i:num) + 1))) [15];
          (m:num) <= (SUC:num->num) (n:num)
          ==> (op:A->A->A)
              (if (T:bool)
               then (op:A->A->A)
                    ((iterate:(A->A->A)->(num->bool)->(num->A)->A)
                     (op:A->A->A)
                     ((m:num)..(n:num))
                    (\(i:num).
                         (op:A->A->A) ((f:num->A) (2 * (i:num)))
                         ((f:num->A) (2 * (i:num) + 1))))
                    ((f:num->A) ((SUC:num->num) (2 * (n:num) + 1)))
               else (iterate:(A->A->A)->(num->bool)->(num->A)->A)
                    (op:A->A->A)
                    ((m:num)..(n:num))
                    (\(i:num).
                         (op:A->A->A) ((f:num->A) (2 * (i:num)))
                         ((f:num->A) (2 * (i:num) + 1))))
              ((f:num->A)
              ((SUC:num->num) ((SUC:num->num) (2 * (n:num) + 1)))) =
              (if (T:bool)
               then (op:A->A->A)
                    ((iterate:(A->A->A)->(num->bool)->(num->A)->A)
                     (op:A->A->A)
                     ((m:num)..(n:num))
                    (\(i:num).
                         (op:A->A->A) ((f:num->A) (2 * (i:num)))
                         ((f:num->A) (2 * (i:num) + 1))))
                    ((op:A->A->A)
                     ((f:num->A) (2 * (SUC:num->num) (n:num)))
                    ((f:num->A) (2 * (SUC:num->num) (n:num) + 1)))
               else (iterate:(A->A->A)->(num->bool)->(num->A)->A)
                    (op:A->A->A)
                    ((m:num)..(n:num))
                    (\(i:num).
                         (op:A->A->A) ((f:num->A) (2 * (i:num)))
                         ((f:num->A) (2 * (i:num) + 1)))) [16]
          proof
            assume (m:num) <= (SUC:num->num) (n:num) [17];
            (op:A->A->A)
            ((op:A->A->A)
             ((iterate:(A->A->A)->(num->bool)->(num->A)->A)
              (op:A->A->A)
              ((m:num)..(n:num))
             (\(i:num).
                  (op:A->A->A) ((f:num->A) (2 * (i:num)))
                  ((f:num->A) (2 * (i:num) + 1))))
            ((f:num->A) ((SUC:num->num) (2 * (n:num) + 1))))
            ((f:num->A)
            ((SUC:num->num) ((SUC:num->num) (2 * (n:num) + 1)))) =
            (op:A->A->A)
            ((iterate:(A->A->A)->(num->bool)->(num->A)->A) (op:A->A->A)
             ((m:num)..(n:num))
            (\(i:num).
                 (op:A->A->A) ((f:num->A) (2 * (i:num)))
                 ((f:num->A) (2 * (i:num) + 1))))
            ((op:A->A->A)
             ((f:num->A) ((SUC:num->num) (2 * (n:num) + 1)))
            ((f:num->A)
            ((SUC:num->num) ((SUC:num->num) (2 * (n:num) + 1))))) [18]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [monoidal]),3,15,17;
            (op:A->A->A)
            ((op:A->A->A)
             ((iterate:(A->A->A)->(num->bool)->(num->A)->A)
              (op:A->A->A)
              ((m:num)..(n:num))
             (\(i:num).
                  (op:A->A->A) ((f:num->A) (2 * (i:num)))
                  ((f:num->A) (2 * (i:num) + 1))))
            ((f:num->A) ((SUC:num->num) (2 * (n:num) + 1))))
            ((f:num->A)
            ((SUC:num->num) ((SUC:num->num) (2 * (n:num) + 1)))) =
            (op:A->A->A)
            ((iterate:(A->A->A)->(num->bool)->(num->A)->A) (op:A->A->A)
             ((m:num)..(n:num))
            (\(i:num).
                 (op:A->A->A) ((f:num->A) (2 * (i:num)))
                 ((f:num->A) (2 * (i:num) + 1))))
            ((op:A->A->A) ((f:num->A) (2 * (SUC:num->num) (n:num)))
            ((f:num->A) (2 * (SUC:num->num) (n:num) + 1))) [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC
  [ARITH_RULE (parse_term "2 * SUC n = SUC(2 * n + 1)");
  ARITH_RULE (parse_term "2 * SUC n + 1 = SUC(SUC(2 * n + 1))")]),3,15,17,18;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),3,15,17,19;
          ~((m:num) <= (SUC:num->num) (n:num))
          ==> (if (F:bool)
               then (op:A->A->A)
                    ((iterate:(A->A->A)->(num->bool)->(num->A)->A)
                     (op:A->A->A)
                     ((m:num)..(n:num))
                    (\(i:num).
                         (op:A->A->A) ((f:num->A) (2 * (i:num)))
                         ((f:num->A) (2 * (i:num) + 1))))
                    ((f:num->A) ((SUC:num->num) (2 * (n:num) + 1)))
               else (iterate:(A->A->A)->(num->bool)->(num->A)->A)
                    (op:A->A->A)
                    ((m:num)..(n:num))
                    (\(i:num).
                         (op:A->A->A) ((f:num->A) (2 * (i:num)))
                         ((f:num->A) (2 * (i:num) + 1)))) =
              (if (F:bool)
               then (op:A->A->A)
                    ((iterate:(A->A->A)->(num->bool)->(num->A)->A)
                     (op:A->A->A)
                     ((m:num)..(n:num))
                    (\(i:num).
                         (op:A->A->A) ((f:num->A) (2 * (i:num)))
                         ((f:num->A) (2 * (i:num) + 1))))
                    ((op:A->A->A)
                     ((f:num->A) (2 * (SUC:num->num) (n:num)))
                    ((f:num->A) (2 * (SUC:num->num) (n:num) + 1)))
               else (iterate:(A->A->A)->(num->bool)->(num->A)->A)
                    (op:A->A->A)
                    ((m:num)..(n:num))
                    (\(i:num).
                         (op:A->A->A) ((f:num->A) (2 * (i:num)))
                         ((f:num->A) (2 * (i:num) + 1)))) [20]
          proof
            assume ~((m:num) <= (SUC:num->num) (n:num)) [21];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),3,15,21;
          (if (m:num) <= (SUC:num->num) (n:num)
           then (op:A->A->A)
                (if (m:num) <= (SUC:num->num) (n:num)
                 then (op:A->A->A)
                      ((iterate:(A->A->A)->(num->bool)->(num->A)->A)
                       (op:A->A->A)
                       ((m:num)..(n:num))
                      (\(i:num).
                           (op:A->A->A) ((f:num->A) (2 * (i:num)))
                           ((f:num->A) (2 * (i:num) + 1))))
                      ((f:num->A) ((SUC:num->num) (2 * (n:num) + 1)))
                 else (iterate:(A->A->A)->(num->bool)->(num->A)->A)
                      (op:A->A->A)
                      ((m:num)..(n:num))
                      (\(i:num).
                           (op:A->A->A) ((f:num->A) (2 * (i:num)))
                           ((f:num->A) (2 * (i:num) + 1))))
                ((f:num->A)
                ((SUC:num->num) ((SUC:num->num) (2 * (n:num) + 1))))
           else if (m:num) <= (SUC:num->num) (n:num)
                then (op:A->A->A)
                     ((iterate:(A->A->A)->(num->bool)->(num->A)->A)
                      (op:A->A->A)
                      ((m:num)..(n:num))
                     (\(i:num).
                          (op:A->A->A) ((f:num->A) (2 * (i:num)))
                          ((f:num->A) (2 * (i:num) + 1))))
                     ((f:num->A) ((SUC:num->num) (2 * (n:num) + 1)))
                else (iterate:(A->A->A)->(num->bool)->(num->A)->A)
                     (op:A->A->A)
                     ((m:num)..(n:num))
                     (\(i:num).
                          (op:A->A->A) ((f:num->A) (2 * (i:num)))
                          ((f:num->A) (2 * (i:num) + 1)))) =
          (if (m:num) <= (SUC:num->num) (n:num)
           then (op:A->A->A)
                ((iterate:(A->A->A)->(num->bool)->(num->A)->A)
                 (op:A->A->A)
                 ((m:num)..(n:num))
                (\(i:num).
                     (op:A->A->A) ((f:num->A) (2 * (i:num)))
                     ((f:num->A) (2 * (i:num) + 1))))
                ((op:A->A->A) ((f:num->A) (2 * (SUC:num->num) (n:num)))
                ((f:num->A) (2 * (SUC:num->num) (n:num) + 1)))
           else (iterate:(A->A->A)->(num->bool)->(num->A)->A)
                (op:A->A->A)
                ((m:num)..(n:num))
                (\(i:num).
                     (op:A->A->A) ((f:num->A) (2 * (i:num)))
                     ((f:num->A) (2 * (i:num) + 1)))) [22]
            by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),3,15,16,20;
          (if 2 * (m:num) <=
              (SUC:num->num) ((SUC:num->num) (2 * (n:num) + 1))
           then (op:A->A->A)
                (if 2 * (m:num) <= (SUC:num->num) (2 * (n:num) + 1)
                 then (op:A->A->A)
                      ((iterate:(A->A->A)->(num->bool)->(num->A)->A)
                       (op:A->A->A)
                       ((m:num)..(n:num))
                      (\(i:num).
                           (op:A->A->A) ((f:num->A) (2 * (i:num)))
                           ((f:num->A) (2 * (i:num) + 1))))
                      ((f:num->A) ((SUC:num->num) (2 * (n:num) + 1)))
                 else (iterate:(A->A->A)->(num->bool)->(num->A)->A)
                      (op:A->A->A)
                      ((m:num)..(n:num))
                      (\(i:num).
                           (op:A->A->A) ((f:num->A) (2 * (i:num)))
                           ((f:num->A) (2 * (i:num) + 1))))
                ((f:num->A)
                ((SUC:num->num) ((SUC:num->num) (2 * (n:num) + 1))))
           else if 2 * (m:num) <= (SUC:num->num) (2 * (n:num) + 1)
                then (op:A->A->A)
                     ((iterate:(A->A->A)->(num->bool)->(num->A)->A)
                      (op:A->A->A)
                      ((m:num)..(n:num))
                     (\(i:num).
                          (op:A->A->A) ((f:num->A) (2 * (i:num)))
                          ((f:num->A) (2 * (i:num) + 1))))
                     ((f:num->A) ((SUC:num->num) (2 * (n:num) + 1)))
                else (iterate:(A->A->A)->(num->bool)->(num->A)->A)
                     (op:A->A->A)
                     ((m:num)..(n:num))
                     (\(i:num).
                          (op:A->A->A) ((f:num->A) (2 * (i:num)))
                          ((f:num->A) (2 * (i:num) + 1)))) =
          (if (m:num) <= (SUC:num->num) (n:num)
           then (op:A->A->A)
                ((iterate:(A->A->A)->(num->bool)->(num->A)->A)
                 (op:A->A->A)
                 ((m:num)..(n:num))
                (\(i:num).
                     (op:A->A->A) ((f:num->A) (2 * (i:num)))
                     ((f:num->A) (2 * (i:num) + 1))))
                ((op:A->A->A) ((f:num->A) (2 * (SUC:num->num) (n:num)))
                ((f:num->A) (2 * (SUC:num->num) (n:num) + 1)))
           else (iterate:(A->A->A)->(num->bool)->(num->A)->A)
                (op:A->A->A)
                ((m:num)..(n:num))
                (\(i:num).
                     (op:A->A->A) ((f:num->A) (2 * (i:num)))
                     ((f:num->A) (2 * (i:num) + 1)))) [23]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [ARITH_RULE (parse_term "2 * m <= SUC(SUC(2 * n + 1)) <=> m <= SUC n");
  ARITH_RULE (parse_term "2 * m <= SUC(2 * n + 1) <=> m <= SUC n")]),3,15,22;
          (iterate:(A->A->A)->(num->bool)->(num->A)->A) (op:A->A->A)
          (2 * (m:num)..
           (SUC:num->num) ((SUC:num->num) (2 * (n:num) + 1)))
          (f:num->A) =
          (iterate:(A->A->A)->(num->bool)->(num->A)->A) (op:A->A->A)
          ((m:num)..(SUC:num->num) (n:num))
          (\(i:num).
               (op:A->A->A) ((f:num->A) (2 * (i:num)))
               ((f:num->A) (2 * (i:num) + 1))) [24]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [ITERATE_CLAUSES_NUMSEG]),3,15,23;
          (iterate:(A->A->A)->(num->bool)->(num->A)->A) (op:A->A->A)
          (2 * (m:num)..2 * (SUC:num->num) (n:num) + 1)
          (f:num->A) =
          (iterate:(A->A->A)->(num->bool)->(num->A)->A) (op:A->A->A)
          ((m:num)..(SUC:num->num) (n:num))
          (\(i:num).
               (op:A->A->A) ((f:num->A) (2 * (i:num)))
               ((f:num->A) (2 * (i:num) + 1))) [25]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "2 * SUC n + 1 = SUC(SUC(2 * n + 1))")]),3,15,24;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC NUM_REDUCE_CONV),3,15,25;
      qed by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),3,13,14;
    qed by MIZ3_HOL_BRANCHES [""] 1 (GEN_TAC),3,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (GEN_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz}));;

let ITERATE_REFLECT = Miz3_inline.prove
 (`!op:A->A->A.
        monoidal op
        ==> !x m n. iterate op (m..n) x =
                    if n < m then neutral op
                    else iterate op (0..n-m) (\i. x(n - i))`,
  ("@binding:iterate.ml:867:4:ITERATE_REFLECT:0", {miz|!(op:A->A->A). (monoidal op
==> (forall x m n.
         iterate op (m..n) x =
         (if n < m
          then neutral op
          else iterate op (0..n - m) (\i. x (n - i)))))
proof
  forall (op :A->A->A).
      monoidal (op :A->A->A)
      ==> (forall x m n.
               iterate (op :A->A->A) (m..n) x =
               (if m..n = {}
                then neutral (op :A->A->A)
                else iterate (op :A->A->A) (0..n - m) (\i. x (n - i)))) [sufficient]
  proof
    let op be A->A->A;
    assume monoidal op [hyp];
    let x be num->A;
    let m n be num;
    cases;
    suppose m..n = {} [case_hyp];
      iterate op (m..n) x = neutral op [reduced] by ASM_MESON_TAC [ITERATE_CLAUSES], hyp, case_hyp;
    qed by REWRITE_TAC, case_hyp, reduced;
    suppose ~(m..n = {}) [case_hyp2];
      iterate op (m..n) x = iterate op (0..n - m) (\i. x (n - i)) [reduced2]
      proof
        now [sufficient2]
          assume m <= n [hyp2];
          thus iterate op (m..n) x = iterate op (0..n - m) (\i. x (n - i))
          proof
            ((forall x y.
                  x IN 0..n - m /\ y IN 0..n - m /\ (\i. n - i) x = (\i. n - i) y
                  ==> x = y)
             ==> iterate op (IMAGE (\i. n - i) (0..n - m)) x =
                 iterate op (0..n - m) (x o (\i. n - i)))
            ==> iterate op (m..n) x = iterate op (0..n - m) (\i. x (n - i)) [sufficient3]
            proof
              ((forall x y.
                    (0 <= x /\ x <= n - m) /\ (0 <= y /\ y <= n - m) /\ n - x = n - y
                    ==> x = y)
               ==> iterate op (IMAGE (\i. n - i) (0..n - m)) x =
                   iterate op (0..n - m) (\x'. x (n - x')))
              ==> iterate op (m..n) x = iterate op (0..n - m) (\i. x (n - i)) [sufficient4]
              proof
                forall x y.
                    (0 <= x /\ x <= n - m) /\ (0 <= y /\ y <= n - m) /\ n - x = n - y
                    ==> x = y [first] by ARITH_TAC, hyp, hyp2;
                iterate op (IMAGE (\i. n - i) (0..n - m)) x =
                iterate op (0..n - m) (\x'. x (n - x'))
                ==> iterate op (m..n) x = iterate op (0..n - m) (\i. x (n - i)) [second]
                proof
                  forall x. m <= x /\ x <= n <=> x <= n /\ n - x <= n - m [sufficient9] by ASM_ARITH_TAC, hyp, hyp2;
                  forall x.
                      m <= x /\ x <= n <=>
                      (exists x'. x = n - x' /\ 0 <= x' /\ x' <= n - m) [sufficient8] by REWRITE_TAC
                    [UNWIND_THM2;
                    ARITH_RULE
                      `x = n - y /\ 0 <= y /\ y <= n - m <=>
                       y = n - x /\ x <= n /\ y <= n - m`], sufficient9;
                  m..n = IMAGE (\i. n - i) (0..n - m) [sufficient7] by REWRITE_TAC [EXTENSION; IN_IMAGE; IN_NUMSEG], sufficient8;
                  iterate op (m..n) = iterate op (IMAGE (\i. n - i) (0..n - m)) [sufficient6] by AP_TERM_TAC, sufficient7;
                  iterate op (m..n) x = iterate op (IMAGE (\i. n - i) (0..n - m)) x [sufficient5] by AP_THM_TAC, hyp, hyp2, sufficient6;
                qed by DISCH_THEN ((o) SUBST1_TAC SYM), hyp, hyp2, sufficient5;
              qed by ANTS_TAC, hyp, hyp2, first, second;
            qed by REWRITE_TAC [o_DEF; IN_NUMSEG], sufficient4;
          qed by FIRST_ASSUM
            ((o)
               ((o) MP_TAC
                  (ISPECL
                     [`\i:num. n - i`;
                     `x:num->A`;
                     `0..n-m`]))
               (MATCH_MP
                  (INST_TYPE [((parse_type "X"), (parse_type "A"))] ITERATE_IMAGE))), hyp, hyp2, sufficient3;
        end;
      qed by RULE_ASSUM_TAC (REWRITE_RULE [NUMSEG_EMPTY; NOT_LT]), hyp, case_hyp2, sufficient2;
    qed by REWRITE_TAC, case_hyp2, reduced2;
  end;
qed by REWRITE_TAC [GSYM NUMSEG_EMPTY], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A more general notion of iteration, using a specific order (<<=)          *)
(* and hence applying to non-commutative operations, as well as giving       *)
(* more refined notions of domain ("dom") and neutral element ("neut").      *)
(* Otherwise it tries to be stylistically similar to "iterate" above.        *)
(* ------------------------------------------------------------------------- *)

let iterato = (new_specification ["iterato"] o prove)
 (`?itty.
      !dom neut op (<<=) k (f:K->A).
         itty dom neut op (<<=) k f =
         if FINITE {i | i IN k /\ f i IN dom DIFF {neut}} /\
            ~({i | i IN k /\ f i IN dom DIFF {neut}} = {})
         then let i = if ?i. i IN k /\ f i IN dom DIFF {neut} /\
                             !j. j <<= i /\ j IN k /\ f j IN dom DIFF {neut}
                                 ==> j = i
                       then @i. i IN k /\ f i IN dom DIFF {neut} /\
                                !j. j <<= i /\ j IN k /\
                                    f j IN dom DIFF {neut}
                                    ==> j = i
                       else @i. i IN k /\ f i IN dom DIFF {neut} in
              op (f i) (itty dom neut op (<<=)
                          {j | j IN k DELETE i /\ f j IN dom DIFF {neut}} f)
         else neut`,
  REPLICATE_TAC 4 (ONCE_REWRITE_TAC[GSYM SKOLEM_THM]) THEN REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC I [EXISTS_SWAP_FUN_THM] THEN REWRITE_TAC[] THEN
  GEN_REWRITE_TAC BINDER_CONV [SWAP_FORALL_THM] THEN
  ONCE_REWRITE_TAC[GSYM SKOLEM_THM] THEN GEN_TAC THEN
  MATCH_MP_TAC(MATCH_MP WF_REC (ISPEC
   `\k. CARD {i | i IN k /\ (f:K->A) i IN dom DIFF {neut}}` WF_MEASURE)) THEN
  REWRITE_TAC[MEASURE] THEN REPEAT STRIP_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  LET_TAC THEN CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[SET_RULE
   `{i | i IN k DIFF {a} /\ P i} = {i | i IN k /\ P i} DELETE a`] THEN
  MATCH_MP_TAC CARD_PSUBSET THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[PSUBSET_ALT] THEN CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_DELETE; GSYM CONJ_ASSOC] THEN
  REWRITE_TAC[SET_RULE `p /\ q /\ ~(p /\ ~r /\ q) <=> r /\ p /\ q`] THEN
  REWRITE_TAC[UNWIND_THM2] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY] o CONJUNCT2) THEN
  REWRITE_TAC[IN_ELIM_THM; IN_DELETE] THEN ASM_MESON_TAC[]);;

let ITERATO_SUPPORT = Miz3_inline.prove
 (`!dom neut op (<<=) k (f:K->A).
        iterato dom neut op (<<=) {i | i IN k /\ f i IN dom DIFF {neut}} f =
        iterato dom neut op (<<=) k f`,
  ("@binding:iterate.ml:933:4:ITERATO_SUPPORT:0", {miz|!(dom:A->bool) neut op (v:K->K->bool) k f. (iterato dom neut op v {i | i IN k /\ f i IN dom DIFF {neut}} f =
iterato dom neut op v k f)
proof
  let dom be A->bool;
  let neut be A;
  let op be A->A->A;
  let <<= be K->K->bool;
  let k be K->bool;
  let f be K->A;
  (if FINITE
      {i | i IN {i | i IN k /\ f i IN dom DIFF {neut}} /\
           f i IN dom DIFF {neut}} /\
      ~({i | i IN {i | i IN k /\ f i IN dom DIFF {neut}} /\
             f i IN dom DIFF {neut}} =
        {})
   then let i =
            (if exists i.
                    i IN {i | i IN k /\ f i IN dom DIFF {neut}} /\
                    f i IN dom DIFF {neut} /\
                    (forall j.
                         j <<= i /\
                         j IN {i | i IN k /\ f i IN dom DIFF {neut}} /\
                         f j IN dom DIFF {neut}
                         ==> j = i)
             then @i.
                      i IN {i | i IN k /\ f i IN dom DIFF {neut}} /\
                      f i IN dom DIFF {neut} /\
                      (forall j.
                           j <<= i /\
                           j IN {i | i IN k /\ f i IN dom DIFF {neut}} /\
                           f j IN dom DIFF {neut}
                           ==> j = i)
             else @i.
                      i IN {i | i IN k /\ f i IN dom DIFF {neut}} /\
                      f i IN dom DIFF {neut}) in
        op (f i)
        (iterato dom neut op (<<=)
         {j | j IN {i | i IN k /\ f i IN dom DIFF {neut}} DELETE i /\
              f j IN dom DIFF {neut}}
        f)
   else neut) =
  (if FINITE {i | i IN k /\ f i IN dom DIFF {neut}} /\
      ~({i | i IN k /\ f i IN dom DIFF {neut}} = {})
   then let i =
            (if exists i.
                    i IN k /\
                    f i IN dom DIFF {neut} /\
                    (forall j.
                         j <<= i /\ j IN k /\ f j IN dom DIFF {neut}
                         ==> j = i)
             then @i.
                      i IN k /\
                      f i IN dom DIFF {neut} /\
                      (forall j.
                           j <<= i /\ j IN k /\ f j IN dom DIFF {neut}
                           ==> j = i)
             else @i. i IN k /\ f i IN dom DIFF {neut}) in
        op (f i)
        (iterato dom neut op (<<=)
         {j | j IN k DELETE i /\ f j IN dom DIFF {neut}}
        f)
   else neut) [sufficient]
  proof
    (if FINITE {i | i IN {i | i IN k /\ f i IN dom DIFF {neut}}} /\
        ~({i | i IN {i | i IN k /\ f i IN dom DIFF {neut}}} = {})
     then let i =
              (if exists i.
                      i IN {i | i IN k /\ f i IN dom DIFF {neut}} /\
                      (forall j.
                           (j <<= i /\
                            j IN {i | i IN k /\ f i IN dom DIFF {neut}}) /\
                           f j IN dom DIFF {neut}
                           ==> j = i)
               then @i.
                        i IN {i | i IN k /\ f i IN dom DIFF {neut}} /\
                        (forall j.
                             (j <<= i /\
                              j IN {i | i IN k /\ f i IN dom DIFF {neut}}) /\
                             f j IN dom DIFF {neut}
                             ==> j = i)
               else @i. i IN {i | i IN k /\ f i IN dom DIFF {neut}}) in
          op (f i)
          (iterato dom neut op (<<=)
           {j | j IN {i | i IN k /\ f i IN dom DIFF {neut}} DELETE i /\
                f j IN dom DIFF {neut}}
          f)
     else neut) =
    (if FINITE {i | i IN k /\ f i IN dom DIFF {neut}} /\
        ~({i | i IN k /\ f i IN dom DIFF {neut}} = {})
     then let i =
              (if exists i.
                      (i IN k /\ f i IN dom DIFF {neut}) /\
                      (forall j.
                           (j <<= i /\ j IN k) /\ f j IN dom DIFF {neut}
                           ==> j = i)
               then @i.
                        (i IN k /\ f i IN dom DIFF {neut}) /\
                        (forall j.
                             (j <<= i /\ j IN k) /\ f j IN dom DIFF {neut}
                             ==> j = i)
               else @i. i IN k /\ f i IN dom DIFF {neut}) in
          op (f i)
          (iterato dom neut op (<<=)
           {j | j IN k DELETE i /\ f j IN dom DIFF {neut}}
          f)
     else neut) [sufficient2]
    proof
      (if FINITE {i | i IN k /\ f i IN dom DIFF {neut}} /\
          ~({i | i IN k /\ f i IN dom DIFF {neut}} = {})
       then let i =
                (if exists i.
                        i IN k /\
                        f i IN dom DIFF {neut} /\
                        (forall j.
                             j <<= i /\ j IN k /\ f j IN dom DIFF {neut}
                             ==> j = i)
                 then @i.
                          i IN k /\
                          f i IN dom DIFF {neut} /\
                          (forall j.
                               j <<= i /\ j IN k /\ f j IN dom DIFF {neut}
                               ==> j = i)
                 else @i. i IN k /\ f i IN dom DIFF {neut}) in
            op (f i)
            (iterato dom neut op (<<=)
             {j | j IN {i | i IN k /\ f i IN dom DIFF {neut}} DELETE i /\
                  f j IN dom DIFF {neut}}
            f)
       else neut) =
      (if FINITE {i | i IN k /\ f i IN dom DIFF {neut}} /\
          ~({i | i IN k /\ f i IN dom DIFF {neut}} = {})
       then let i =
                (if exists i.
                        i IN k /\
                        f i IN dom DIFF {neut} /\
                        (forall j.
                             j <<= i /\ j IN k /\ f j IN dom DIFF {neut}
                             ==> j = i)
                 then @i.
                          i IN k /\
                          f i IN dom DIFF {neut} /\
                          (forall j.
                               j <<= i /\ j IN k /\ f j IN dom DIFF {neut}
                               ==> j = i)
                 else @i. i IN k /\ f i IN dom DIFF {neut}) in
            op (f i)
            (iterato dom neut op (<<=)
             {j | j IN k DELETE i /\ f j IN dom DIFF {neut}}
            f)
       else neut) [sufficient3]
      proof
        cases;
        suppose FINITE {i | i IN k /\ f i IN dom DIFF {neut}} /\
        ~({i | i IN k /\ f i IN dom DIFF {neut}} = {}) [case_hyp];
          (let i =
               (if exists i.
                       i IN k /\
                       f i IN dom DIFF {neut} /\
                       (forall j.
                            j <<= i /\ j IN k /\ f j IN dom DIFF {neut} ==> j = i)
                then @i.
                         i IN k /\
                         f i IN dom DIFF {neut} /\
                         (forall j.
                              j <<= i /\ j IN k /\ f j IN dom DIFF {neut}
                              ==> j = i)
                else @i. i IN k /\ f i IN dom DIFF {neut}) in
           op (f i)
           (iterato dom neut op (<<=)
            {j | j IN {i | i IN k /\ f i IN dom DIFF {neut}} DELETE i /\
                 f j IN dom DIFF {neut}}
           f)) =
          (if true
           then let i =
                    (if exists i.
                            i IN k /\
                            f i IN dom DIFF {neut} /\
                            (forall j.
                                 j <<= i /\ j IN k /\ f j IN dom DIFF {neut}
                                 ==> j = i)
                     then @i.
                              i IN k /\
                              f i IN dom DIFF {neut} /\
                              (forall j.
                                   j <<= i /\ j IN k /\ f j IN dom DIFF {neut}
                                   ==> j = i)
                     else @i. i IN k /\ f i IN dom DIFF {neut}) in
                op (f i)
                (iterato dom neut op (<<=)
                 {j | j IN k DELETE i /\ f j IN dom DIFF {neut}}
                f)
           else neut) [reduced]
          proof
            (let i =
                 (if exists i.
                         i IN k /\
                         f i IN dom DIFF {neut} /\
                         (forall j.
                              j <<= i /\ j IN k /\ f j IN dom DIFF {neut} ==> j = i)
                  then @i.
                           i IN k /\
                           f i IN dom DIFF {neut} /\
                           (forall j.
                                j <<= i /\ j IN k /\ f j IN dom DIFF {neut}
                                ==> j = i)
                  else @i. i IN k /\ f i IN dom DIFF {neut}) in
             op (f i)
             (iterato dom neut op (<<=)
              {j | j IN {i | i IN k /\ f i IN dom DIFF {neut}} DELETE i /\
                   f j IN dom DIFF {neut}}
             f)) =
            (let i =
                 (if exists i.
                         i IN k /\
                         f i IN dom DIFF {neut} /\
                         (forall j.
                              j <<= i /\ j IN k /\ f j IN dom DIFF {neut} ==> j = i)
                  then @i.
                           i IN k /\
                           f i IN dom DIFF {neut} /\
                           (forall j.
                                j <<= i /\ j IN k /\ f j IN dom DIFF {neut}
                                ==> j = i)
                  else @i. i IN k /\ f i IN dom DIFF {neut}) in
             op (f i)
             (iterato dom neut op (<<=)
              {j | j IN k DELETE i /\ f j IN dom DIFF {neut}}
             f)) [sufficient4]
            proof
              now [sufficient5]
                let i be K;
                assume (if exists i.
                        i IN k /\
                        f i IN dom DIFF {neut} /\
                        (forall j.
                             j <<= i /\ j IN k /\ f j IN dom DIFF {neut} ==> j = i)
                 then @i.
                          i IN k /\
                          f i IN dom DIFF {neut} /\
                          (forall j.
                               j <<= i /\ j IN k /\ f j IN dom DIFF {neut} ==> j = i)
                 else @i. i IN k /\ f i IN dom DIFF {neut}) =
                i [hyp];
                thus (let i = i in
                 op (f i)
                 (iterato dom neut op (<<=)
                  {j | j IN {i | i IN k /\ f i IN dom DIFF {neut}} DELETE i /\
                       f j IN dom DIFF {neut}}
                 f)) =
                op (f i)
                (iterato dom neut op (<<=)
                 {j | j IN k DELETE i /\ f j IN dom DIFF {neut}}
                f)
                proof
                  {j | j IN {i | i IN k /\ f i IN dom DIFF {neut}} DELETE i /\
                       f j IN dom DIFF {neut}} =
                  {j | j IN k DELETE i /\ f j IN dom DIFF {neut}} [sufficient9] by ASM SET_TAC [], case_hyp, hyp;
                  iterato dom neut op (<<=)
                  {j | j IN {i | i IN k /\ f i IN dom DIFF {neut}} DELETE i /\
                       f j IN dom DIFF {neut}} =
                  iterato dom neut op (<<=)
                  {j | j IN k DELETE i /\ f j IN dom DIFF {neut}} [sufficient8] by AP_TERM_TAC, sufficient9;
                  iterato dom neut op (<<=)
                  {j | j IN {i | i IN k /\ f i IN dom DIFF {neut}} DELETE i /\
                       f j IN dom DIFF {neut}}
                  f =
                  iterato dom neut op (<<=)
                  {j | j IN k DELETE i /\ f j IN dom DIFF {neut}}
                  f [sufficient7] by AP_THM_TAC, case_hyp, hyp, sufficient8;
                  op (f i)
                  (iterato dom neut op (<<=)
                   {j | j IN {i | i IN k /\ f i IN dom DIFF {neut}} DELETE i /\
                        f j IN dom DIFF {neut}}
                  f) =
                  op (f i)
                  (iterato dom neut op (<<=)
                   {j | j IN k DELETE i /\ f j IN dom DIFF {neut}}
                  f) [sufficient6] by AP_TERM_TAC, sufficient7;
                qed by CONV_TAC (ONCE_DEPTH_CONV let_CONV), case_hyp, hyp, sufficient6;
              end;
            qed by LET_TAC, case_hyp, sufficient5;
          qed by ASM_REWRITE_TAC [], case_hyp, sufficient4;
        qed by REWRITE_TAC, case_hyp, reduced;
        suppose ~(FINITE {i | i IN k /\ f i IN dom DIFF {neut}} /\
          ~({i | i IN k /\ f i IN dom DIFF {neut}} = {})) [case_hyp2];
        qed by REWRITE_TAC, case_hyp2;
      end;
    qed by REWRITE_TAC [IN_ELIM_THM; GSYM CONJ_ASSOC], sufficient3;
  qed by REWRITE_TAC
    [CONJ_ASSOC;
    SET_RULE
      `y IN {x | x IN s /\ P x} /\ P y <=>
                          y IN {x | x IN s /\ P x}`], sufficient2;
qed by ONCE_REWRITE_TAC [iterato], sufficient;
|miz}));;

let ITERATO_EXPAND_CASES = Miz3_inline.prove
 (`!dom neut op (<<=) k (f:K->A).
        iterato dom neut op (<<=) k f =
        if FINITE {i | i IN k /\ f i IN dom DIFF {neut}}
        then iterato dom neut op (<<=) {i | i IN k /\ f i IN dom DIFF {neut}} f
        else neut`,
  ("@binding:iterate.ml:945:4:ITERATO_EXPAND_CASES:0", {miz|!(dom:A->bool) neut op (v:K->K->bool) k f. (iterato dom neut op v k f =
(if FINITE {i | i IN k /\ f i IN dom DIFF {neut}}
 then iterato dom neut op v {i | i IN k /\ f i IN dom DIFF {neut}} f
 else neut))
proof
  let dom be A->bool;
  let neut be A;
  let op be A->A->A;
  let <<= be K->K->bool;
  let k be K->bool;
  let f be K->A;
  cases;
  suppose FINITE {i | i IN k /\ f i IN dom DIFF {neut}} [case_hyp];
  qed by (ASM_REWRITE_TAC [] THEN REWRITE_TAC [ITERATO_SUPPORT]), case_hyp;
  suppose ~FINITE {i | i IN k /\ f i IN dom DIFF {neut}} [case_hyp2];
    iterato dom neut op (<<=) k f = neut [reduced] by (GEN_REWRITE_TAC LAND_CONV [iterato] THEN ASM_REWRITE_TAC []), case_hyp2;
  qed by REWRITE_TAC, case_hyp2, reduced;
end;
|miz}));;

let ITERATO_CLAUSES_GEN = Miz3_inline.prove
 (`!dom neut op (<<=) (f:K->A).
        (iterato dom neut op (<<=) {} f = neut) /\
        (!i k. FINITE {j | j IN k /\ f j IN dom DIFF {neut}} /\
               (!j. j IN k ==> i = j \/ i <<= j \/ j <<= i) /\
               (!j. j <<= i /\ j IN k /\ f j IN dom DIFF {neut} ==> j = i)
               ==> iterato dom neut op (<<=) (i INSERT k) f =
                   if f i IN dom ==> f i = neut \/ i IN k
                   then iterato dom neut op (<<=) k f
                   else op (f i) (iterato dom neut op (<<=) k f))`,
  ("@binding:iterate.ml:955:4:ITERATO_CLAUSES_GEN:0", {miz|!(dom:A->bool) (neut:A) (op:A->A->A) (v:K->K->bool) 
    (f:K->A).
    (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
    (dom:A->bool)
    (neut:A)
    (op:A->A->A)
    (v:K->K->bool)
    {}
    (f:K->A) =
    (neut:A) /\
    (!(i:K) (k:K->bool).
         (FINITE:(K->bool)->bool)
         {(j:K) | (j:K) IN (k:K->bool) /\
                  (f:K->A) (j:K) IN (dom:A->bool) DIFF {(neut:A)}} /\
         (!(j:K).
              (j:K) IN (k:K->bool)
              ==> (i:K) = (j:K) \/
                  (v:K->K->bool) (i:K) (j:K) \/
                  (v:K->K->bool) (j:K) (i:K)) /\
         (!(j:K).
              (v:K->K->bool) (j:K) (i:K) /\
              (j:K) IN (k:K->bool) /\
              (f:K->A) (j:K) IN (dom:A->bool) DIFF {(neut:A)}
              ==> (j:K) = (i:K))
         ==> (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
             (dom:A->bool)
             (neut:A)
             (op:A->A->A)
             (v:K->K->bool)
             ((i:K) INSERT (k:K->bool))
             (f:K->A) =
             (if (f:K->A) (i:K) IN (dom:A->bool)
                 ==> (f:K->A) (i:K) = (neut:A) \/ (i:K) IN (k:K->bool)
              then (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                   (dom:A->bool)
                   (neut:A)
                   (op:A->A->A)
                   (v:K->K->bool)
                   (k:K->bool)
                   (f:K->A)
              else (op:A->A->A) ((f:K->A) (i:K))
                   ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                    (dom:A->bool)
                    (neut:A)
                    (op:A->A->A)
                    (v:K->K->bool)
                    (k:K->bool)
                   (f:K->A)))) [1]
proof
  let dom be A->bool;
  let neut be A;
  let op be A->A->A;
  let <<= be K->K->bool;
  let f be K->A;
  (if (FINITE:(K->bool)->bool)
      {(i:K) | (i:K) IN {} /\
               (f:K->A) (i:K) IN (dom:A->bool) DIFF {(neut:A)}} /\
      ~({(i:K) | (i:K) IN {} /\
                 (f:K->A) (i:K) IN (dom:A->bool) DIFF {(neut:A)}} =
        {})
   then let (i:K) =
            (if ?(i:K).
                    (i:K) IN {} /\
                    (f:K->A) (i:K) IN (dom:A->bool) DIFF {(neut:A)} /\
                    (!(j:K).
                         (j:K) <<= (i:K) /\
                         (j:K) IN {} /\
                         (f:K->A) (j:K) IN
                         (dom:A->bool) DIFF {(neut:A)}
                         ==> (j:K) = (i:K))
             then @(i:K).
                      (i:K) IN {} /\
                      (f:K->A) (i:K) IN (dom:A->bool) DIFF {(neut:A)} /\
                      (!(j:K).
                           (j:K) <<= (i:K) /\
                           (j:K) IN {} /\
                           (f:K->A) (j:K) IN
                           (dom:A->bool) DIFF {(neut:A)}
                           ==> (j:K) = (i:K))
             else @(i:K).
                      (i:K) IN {} /\
                      (f:K->A) (i:K) IN (dom:A->bool) DIFF {(neut:A)}) in
        (op:A->A->A) ((f:K->A) (i:K))
        ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
         (dom:A->bool)
         (neut:A)
         (op:A->A->A)
         ((<<=):K->K->bool)
         {(j:K) | (j:K) IN {} DELETE (i:K) /\
                  (f:K->A) (j:K) IN (dom:A->bool) DIFF {(neut:A)}}
        (f:K->A))
   else (neut:A)) =
  (neut:A) [2] by ASM_REWRITE_TAC [NOT_IN_EMPTY; EMPTY_GSPEC];
  (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
  (dom:A->bool)
  (neut:A)
  (op:A->A->A)
  ((<<=):K->K->bool)
  {}
  (f:K->A) =
  (neut:A) [3]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [iterato]),2;
  !(i:K) (k:K->bool).
      (FINITE:(K->bool)->bool)
      {(j:K) | (j:K) IN (k:K->bool) /\
               (f:K->A) (j:K) IN (dom:A->bool) DIFF {(neut:A)}} /\
      (!(j:K).
           (j:K) IN (k:K->bool)
           ==> (i:K) = (j:K) \/ (i:K) <<= (j:K) \/ (j:K) <<= (i:K)) /\
      (!(j:K).
           (j:K) <<= (i:K) /\
           (j:K) IN (k:K->bool) /\
           (f:K->A) (j:K) IN (dom:A->bool) DIFF {(neut:A)}
           ==> (j:K) = (i:K))
      ==> (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
          (dom:A->bool)
          (neut:A)
          (op:A->A->A)
          ((<<=):K->K->bool)
          ((i:K) INSERT (k:K->bool))
          (f:K->A) =
          (if (f:K->A) (i:K) IN (dom:A->bool)
              ==> (f:K->A) (i:K) = (neut:A) \/ (i:K) IN (k:K->bool)
           then (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                (dom:A->bool)
                (neut:A)
                (op:A->A->A)
                ((<<=):K->K->bool)
                (k:K->bool)
                (f:K->A)
           else (op:A->A->A) ((f:K->A) (i:K))
                ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                 (dom:A->bool)
                 (neut:A)
                 (op:A->A->A)
                 ((<<=):K->K->bool)
                 (k:K->bool)
                (f:K->A))) [4]
  proof
    let i be K;
    let k be K->bool;
    (!(j:K).
         (j:K) <<= (i:K) /\
         (j:K) IN (k:K->bool) /\
         (f:K->A) (j:K) IN (dom:A->bool) DIFF {(neut:A)}
         ==> (j:K) = (i:K))
    ==> (!(j:K).
             (j:K) IN (k:K->bool)
             ==> (i:K) = (j:K) \/ (i:K) <<= (j:K) \/ (j:K) <<= (i:K))
    ==> (FINITE:(K->bool)->bool)
        {(j:K) | (j:K) IN (k:K->bool) /\
                 (f:K->A) (j:K) IN (dom:A->bool) DIFF {(neut:A)}}
    ==> (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
        (dom:A->bool)
        (neut:A)
        (op:A->A->A)
        ((<<=):K->K->bool)
        ((i:K) INSERT (k:K->bool))
        (f:K->A) =
        (if (f:K->A) (i:K) IN (dom:A->bool)
            ==> (f:K->A) (i:K) = (neut:A) \/ (i:K) IN (k:K->bool)
         then (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
              (dom:A->bool)
              (neut:A)
              (op:A->A->A)
              ((<<=):K->K->bool)
              (k:K->bool)
              (f:K->A)
         else (op:A->A->A) ((f:K->A) (i:K))
              ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
               (dom:A->bool)
               (neut:A)
               (op:A->A->A)
               ((<<=):K->K->bool)
               (k:K->bool)
              (f:K->A))) [5]
    proof
      assume !(j:K).
                 (j:K) <<= (i:K) /\
                 (j:K) IN (k:K->bool) /\
                 (f:K->A) (j:K) IN (dom:A->bool) DIFF {(neut:A)}
                 ==> (j:K) = (i:K) [6];
      assume !(j:K).
                 (j:K) IN (k:K->bool)
                 ==> (i:K) = (j:K) \/
                     (i:K) <<= (j:K) \/
                     (j:K) <<= (i:K) [7];
      assume (FINITE:(K->bool)->bool)
             {(j:K) | (j:K) IN (k:K->bool) /\
                      (f:K->A) (j:K) IN (dom:A->bool) DIFF {(neut:A)}} [8];
      (i:K) IN (k:K->bool)
      ==> (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
          (dom:A->bool)
          (neut:A)
          (op:A->A->A)
          ((<<=):K->K->bool)
          ((i:K) INSERT (k:K->bool))
          (f:K->A) =
          (if (f:K->A) (i:K) IN (dom:A->bool)
              ==> (f:K->A) (i:K) = (neut:A) \/ (i:K) IN (k:K->bool)
           then (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                (dom:A->bool)
                (neut:A)
                (op:A->A->A)
                ((<<=):K->K->bool)
                (k:K->bool)
                (f:K->A)
           else (op:A->A->A) ((f:K->A) (i:K))
                ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                 (dom:A->bool)
                 (neut:A)
                 (op:A->A->A)
                 ((<<=):K->K->bool)
                 (k:K->bool)
                (f:K->A))) [9]
      proof
        assume (i:K) IN (k:K->bool) [10];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [COND_SWAP; SET_RULE (parse_term "i IN k ==> i INSERT k = k")]),8,7,6,10;
      ~((i:K) IN (k:K->bool))
      ==> (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
          (dom:A->bool)
          (neut:A)
          (op:A->A->A)
          ((<<=):K->K->bool)
          ((i:K) INSERT (k:K->bool))
          (f:K->A) =
          (if (f:K->A) (i:K) IN (dom:A->bool)
              ==> (f:K->A) (i:K) = (neut:A) \/ (i:K) IN (k:K->bool)
           then (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                (dom:A->bool)
                (neut:A)
                (op:A->A->A)
                ((<<=):K->K->bool)
                (k:K->bool)
                (f:K->A)
           else (op:A->A->A) ((f:K->A) (i:K))
                ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                 (dom:A->bool)
                 (neut:A)
                 (op:A->A->A)
                 ((<<=):K->K->bool)
                 (k:K->bool)
                (f:K->A))) [11]
      proof
        assume ~((i:K) IN (k:K->bool)) [12];
        (f:K->A) (i:K) IN (dom:A->bool) DIFF {(neut:A)}
        ==> (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
            (dom:A->bool)
            (neut:A)
            (op:A->A->A)
            ((<<=):K->K->bool)
            ((i:K) INSERT (k:K->bool))
            (f:K->A) =
            (op:A->A->A) ((f:K->A) (i:K))
            ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
             (dom:A->bool)
             (neut:A)
             (op:A->A->A)
             ((<<=):K->K->bool)
             (k:K->bool)
            (f:K->A)) [13]
        proof
          assume (f:K->A) (i:K) IN (dom:A->bool) DIFF {(neut:A)} [14];
          ~((f:K->A) (i:K) = (neut:A))
          ==> (f:K->A) (i:K) IN (dom:A->bool)
          ==> (if (FINITE:(K->bool)->bool)
                  {(i':K) | (i':K) IN (i:K) INSERT (k:K->bool) /\
                            (f:K->A) (i':K) IN
                            (dom:A->bool) DIFF {(neut:A)}} /\
                  ~({(i':K) | (i':K) IN (i:K) INSERT (k:K->bool) /\
                              (f:K->A) (i':K) IN
                              (dom:A->bool) DIFF {(neut:A)}} =
                    {})
               then let (i':K) =
                        (if ?(i':K).
                                (i':K) IN (i:K) INSERT (k:K->bool) /\
                                (f:K->A) (i':K) IN
                                (dom:A->bool) DIFF {(neut:A)} /\
                                (!(j:K).
                                     (j:K) <<= (i':K) /\
                                     (j:K) IN (i:K) INSERT (k:K->bool) /\
                                     (f:K->A) (j:K) IN
                                     (dom:A->bool) DIFF {(neut:A)}
                                     ==> (j:K) = (i':K))
                         then @(i':K).
                                  (i':K) IN (i:K) INSERT (k:K->bool) /\
                                  (f:K->A) (i':K) IN
                                  (dom:A->bool) DIFF {(neut:A)} /\
                                  (!(j:K).
                                       (j:K) <<= (i':K) /\
                                       (j:K) IN
                                       (i:K) INSERT (k:K->bool) /\
                                       (f:K->A) (j:K) IN
                                       (dom:A->bool) DIFF {(neut:A)}
                                       ==> (j:K) = (i':K))
                         else @(i':K).
                                  (i':K) IN (i:K) INSERT (k:K->bool) /\
                                  (f:K->A) (i':K) IN
                                  (dom:A->bool) DIFF {(neut:A)}) in
                    (op:A->A->A) ((f:K->A) (i':K))
                    ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                     (dom:A->bool)
                     (neut:A)
                     (op:A->A->A)
                     ((<<=):K->K->bool)
                     {(j:K) | (j:K) IN
                              ((i:K) INSERT (k:K->bool)) DELETE (i':K) /\
                              (f:K->A) (j:K) IN
                              (dom:A->bool) DIFF {(neut:A)}}
                    (f:K->A))
               else (neut:A)) =
              (op:A->A->A) ((f:K->A) (i:K))
              ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
               (dom:A->bool)
               (neut:A)
               (op:A->A->A)
               ((<<=):K->K->bool)
               (k:K->bool)
              (f:K->A)) [15]
          proof
            assume ~((f:K->A) (i:K) = (neut:A)) [16];
            assume (f:K->A) (i:K) IN (dom:A->bool) [17];
            ~({(i':K) | (i':K) IN (i:K) INSERT (k:K->bool) /\
                        (f:K->A) (i':K) IN
                        (dom:A->bool) DIFF {(neut:A)}} =
              {}) [18]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM SET_TAC []),8,7,6,12,17,16;
            {(i':K) | (i':K) IN (i:K) INSERT (k:K->bool) /\
                      (f:K->A) (i':K) IN (dom:A->bool) DIFF {(neut:A)}} SUBSET
            (i:K) INSERT
            {(j:K) | (j:K) IN (k:K->bool) /\
                     (f:K->A) (j:K) IN (dom:A->bool) DIFF {(neut:A)}} [19]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM SET_TAC []),8,7,6,12,17,16;
            (FINITE:(K->bool)->bool)
            ((i:K) INSERT
             {(j:K) | (j:K) IN (k:K->bool) /\
                      (f:K->A) (j:K) IN (dom:A->bool) DIFF {(neut:A)}}) /\
            {(i':K) | (i':K) IN (i:K) INSERT (k:K->bool) /\
                      (f:K->A) (i':K) IN (dom:A->bool) DIFF {(neut:A)}} SUBSET
            (i:K) INSERT
            {(j:K) | (j:K) IN (k:K->bool) /\
                     (f:K->A) (j:K) IN (dom:A->bool) DIFF {(neut:A)}} [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FINITE_INSERT]),8,7,6,12,17,16,19;
            ?(t:K->bool).
                (FINITE:(K->bool)->bool) (t:K->bool) /\
                {(i':K) | (i':K) IN (i:K) INSERT (k:K->bool) /\
                          (f:K->A) (i':K) IN
                          (dom:A->bool) DIFF {(neut:A)}} SUBSET
                (t:K->bool) [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term "i INSERT {j | j IN k /\\ (f:K->A) j IN dom DIFF {neut}}")),8,7,6,12,17,16,20;
            (FINITE:(K->bool)->bool)
            {(i':K) | (i':K) IN (i:K) INSERT (k:K->bool) /\
                      (f:K->A) (i':K) IN (dom:A->bool) DIFF {(neut:A)}} [22]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),8,7,6,12,17,16,21;
            (?(i':K).
                 (i':K) IN (i:K) INSERT (k:K->bool) /\
                 (f:K->A) (i':K) IN (dom:A->bool) DIFF {(neut:A)} /\
                 (!(j:K).
                      (j:K) <<= (i':K) /\
                      (j:K) IN (i:K) INSERT (k:K->bool) /\
                      (f:K->A) (j:K) IN (dom:A->bool) DIFF {(neut:A)}
                      ==> (j:K) = (i':K)))
            ==> (let (i':K) =
                     (@(i':K).
                          (i':K) IN (i:K) INSERT (k:K->bool) /\
                          (f:K->A) (i':K) IN
                          (dom:A->bool) DIFF {(neut:A)} /\
                          (!(j:K).
                               (j:K) <<= (i':K) /\
                               (j:K) IN (i:K) INSERT (k:K->bool) /\
                               (f:K->A) (j:K) IN
                               (dom:A->bool) DIFF {(neut:A)}
                               ==> (j:K) = (i':K))) in
                 (op:A->A->A) ((f:K->A) (i':K))
                 ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                  (dom:A->bool)
                  (neut:A)
                  (op:A->A->A)
                  ((<<=):K->K->bool)
                  {(j:K) | (j:K) IN
                           ((i:K) INSERT (k:K->bool)) DELETE (i':K) /\
                           (f:K->A) (j:K) IN
                           (dom:A->bool) DIFF {(neut:A)}}
                 (f:K->A))) =
                (op:A->A->A) ((f:K->A) (i:K))
                ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                 (dom:A->bool)
                 (neut:A)
                 (op:A->A->A)
                 ((<<=):K->K->bool)
                 (k:K->bool)
                (f:K->A)) [23]
            proof
              assume ?(i':K).
                         (i':K) IN (i:K) INSERT (k:K->bool) /\
                         (f:K->A) (i':K) IN
                         (dom:A->bool) DIFF {(neut:A)} /\
                         (!(j:K).
                              (j:K) <<= (i':K) /\
                              (j:K) IN (i:K) INSERT (k:K->bool) /\
                              (f:K->A) (j:K) IN
                              (dom:A->bool) DIFF {(neut:A)}
                              ==> (j:K) = (i':K)) [24];
              !(j:K).
                  (\(i':K).
                       (i':K) IN (i:K) INSERT (k:K->bool) /\
                       (f:K->A) (i':K) IN (dom:A->bool) DIFF {(neut:A)} /\
                       (!(j:K).
                            (j:K) <<= (i':K) /\
                            (j:K) IN (i:K) INSERT (k:K->bool) /\
                            (f:K->A) (j:K) IN
                            (dom:A->bool) DIFF {(neut:A)}
                            ==> (j:K) = (i':K)))
                  (j:K) =
                  (j:K) =
                  (i:K) [25]
              proof
                let j be K;
                (j:K) = (i:K)
                ==> (j:K) IN (i:K) INSERT (k:K->bool) /\
                    (f:K->A) (j:K) IN (dom:A->bool) DIFF {(neut:A)} /\
                    (!(j':K).
                         (j':K) <<= (j:K) /\
                         (j':K) IN (i:K) INSERT (k:K->bool) /\
                         (f:K->A) (j':K) IN
                         (dom:A->bool) DIFF {(neut:A)}
                         ==> (j':K) = (j:K))
                ==> (j:K) = (i:K) [26]
                proof
                  assume (j:K) = (i:K) [27];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [IN_INSERT]),8,7,6,12,17,16,27;
                ~((j:K) = (i:K))
                ==> (j:K) IN (i:K) INSERT (k:K->bool) /\
                    (f:K->A) (j:K) IN (dom:A->bool) DIFF {(neut:A)} /\
                    (!(j':K).
                         (j':K) <<= (j:K) /\
                         (j':K) IN (i:K) INSERT (k:K->bool) /\
                         (f:K->A) (j':K) IN
                         (dom:A->bool) DIFF {(neut:A)}
                         ==> (j':K) = (j:K))
                ==> (j:K) = (i:K) [28]
                proof
                  assume ~((j:K) = (i:K)) [29];
                  ~((j:K) IN (k:K->bool) /\
                    (f:K->A) (j:K) IN (dom:A->bool) DIFF {(neut:A)} /\
                    (!(j':K).
                         (j':K) <<= (j:K) /\
                         ((j':K) = (i:K) \/ (j':K) IN (k:K->bool)) /\
                         (f:K->A) (j':K) IN
                         (dom:A->bool) DIFF {(neut:A)}
                         ==> (j':K) = (j:K))) [30]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),8,7,6,12,17,16,29;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_INSERT]),8,7,6,12,17,16,29,30;
                (j:K) IN (i:K) INSERT (k:K->bool) /\
                (f:K->A) (j:K) IN (dom:A->bool) DIFF {(neut:A)} /\
                (!(j':K).
                     (j':K) <<= (j:K) /\
                     (j':K) IN (i:K) INSERT (k:K->bool) /\
                     (f:K->A) (j':K) IN (dom:A->bool) DIFF {(neut:A)}
                     ==> (j':K) = (j:K))
                ==> (j:K) = (i:K) [31]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "j:K = i")),8,7,6,12,17,16,26,28;
                (j:K) = (i:K)
                ==> (i:K) IN (i:K) INSERT (k:K->bool) /\
                    (f:K->A) (i:K) IN (dom:A->bool) DIFF {(neut:A)} /\
                    (!(j':K).
                         (j':K) <<= (i:K) /\
                         (j':K) IN (i:K) INSERT (k:K->bool) /\
                         (f:K->A) (j':K) IN
                         (dom:A->bool) DIFF {(neut:A)}
                         ==> (j':K) = (i:K)) [32]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM SET_TAC []),8,7,6,12,17,16;
                (j:K) = (i:K)
                ==> (j:K) IN (i:K) INSERT (k:K->bool) /\
                    (f:K->A) (j:K) IN (dom:A->bool) DIFF {(neut:A)} /\
                    (!(j':K).
                         (j':K) <<= (j:K) /\
                         (j':K) IN (i:K) INSERT (k:K->bool) /\
                         (f:K->A) (j':K) IN
                         (dom:A->bool) DIFF {(neut:A)}
                         ==> (j':K) = (j:K)) [33]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SIMP_TAC []),8,7,6,12,17,16,32;
                ((j:K) IN (i:K) INSERT (k:K->bool) /\
                 (f:K->A) (j:K) IN (dom:A->bool) DIFF {(neut:A)} /\
                 (!(j':K).
                      (j':K) <<= (j:K) /\
                      (j':K) IN (i:K) INSERT (k:K->bool) /\
                      (f:K->A) (j':K) IN (dom:A->bool) DIFF {(neut:A)}
                      ==> (j':K) = (j:K))) =
                (j:K) =
                (i:K) [34]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (EQ_TAC),8,7,6,12,17,16,31,33;
              qed
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),8,7,6,12,17,16,34;
              !(y:K).
                  (\(i':K).
                       (i':K) IN (i:K) INSERT (k:K->bool) /\
                       (f:K->A) (i':K) IN (dom:A->bool) DIFF {(neut:A)} /\
                       (!(j:K).
                            (j:K) <<= (i':K) /\
                            (j:K) IN (i:K) INSERT (k:K->bool) /\
                            (f:K->A) (j:K) IN
                            (dom:A->bool) DIFF {(neut:A)}
                            ==> (j:K) = (i':K)))
                  (y:K) =
                  (y:K) =
                  (i:K) [35]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "j:K"))),8,7,6,12,17,16,25;
              (@(i':K).
                   (i':K) IN (i:K) INSERT (k:K->bool) /\
                   (f:K->A) (i':K) IN (dom:A->bool) DIFF {(neut:A)} /\
                   (!(j:K).
                        (j:K) <<= (i':K) /\
                        (j:K) IN (i:K) INSERT (k:K->bool) /\
                        (f:K->A) (j:K) IN (dom:A->bool) DIFF {(neut:A)}
                        ==> (j:K) = (i':K))) =
              (i:K) [36]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SELECT_UNIQUE),8,7,6,12,17,16,35;
              (op:A->A->A) ((f:K->A) (i:K))
              ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
               (dom:A->bool)
               (neut:A)
               (op:A->A->A)
               ((<<=):K->K->bool)
               {(j:K) | (j:K) IN (k:K->bool) /\
                        (f:K->A) (j:K) IN (dom:A->bool) DIFF {(neut:A)}}
              (f:K->A)) =
              (op:A->A->A) ((f:K->A) (i:K))
              ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
               (dom:A->bool)
               (neut:A)
               (op:A->A->A)
               ((<<=):K->K->bool)
               (k:K->bool)
              (f:K->A)) [37]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC [ITERATO_SUPPORT]),8,7,6,12,17,16;
              (op:A->A->A) ((f:K->A) (i:K))
              ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
               (dom:A->bool)
               (neut:A)
               (op:A->A->A)
               ((<<=):K->K->bool)
               {(j:K) | (j:K) IN
                        ((i:K) INSERT (k:K->bool)) DELETE (i:K) /\
                        (f:K->A) (j:K) IN (dom:A->bool) DIFF {(neut:A)}}
              (f:K->A)) =
              (op:A->A->A) ((f:K->A) (i:K))
              ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
               (dom:A->bool)
               (neut:A)
               (op:A->A->A)
               ((<<=):K->K->bool)
               (k:K->bool)
              (f:K->A)) [38]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [SET_RULE (parse_term "~(i IN k) ==> (i INSERT k) DELETE i = k")]),8,7,6,12,17,16,37;
              (let (i':K) = (i:K) in
               (op:A->A->A) ((f:K->A) (i':K))
               ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                (dom:A->bool)
                (neut:A)
                (op:A->A->A)
                ((<<=):K->K->bool)
                {(j:K) | (j:K) IN
                         ((i:K) INSERT (k:K->bool)) DELETE (i':K) /\
                         (f:K->A) (j:K) IN
                         (dom:A->bool) DIFF {(neut:A)}}
               (f:K->A))) =
              (op:A->A->A) ((f:K->A) (i:K))
              ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
               (dom:A->bool)
               (neut:A)
               (op:A->A->A)
               ((<<=):K->K->bool)
               (k:K->bool)
              (f:K->A)) [39]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV let_CONV)),8,7,6,12,17,16,38;
              (let (i':K) =
                   (@(i':K).
                        (i':K) IN (i:K) INSERT (k:K->bool) /\
                        (f:K->A) (i':K) IN
                        (dom:A->bool) DIFF {(neut:A)} /\
                        (!(j:K).
                             (j:K) <<= (i':K) /\
                             (j:K) IN (i:K) INSERT (k:K->bool) /\
                             (f:K->A) (j:K) IN
                             (dom:A->bool) DIFF {(neut:A)}
                             ==> (j:K) = (i':K))) in
               (op:A->A->A) ((f:K->A) (i':K))
               ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                (dom:A->bool)
                (neut:A)
                (op:A->A->A)
                ((<<=):K->K->bool)
                {(j:K) | (j:K) IN
                         ((i:K) INSERT (k:K->bool)) DELETE (i':K) /\
                         (f:K->A) (j:K) IN
                         (dom:A->bool) DIFF {(neut:A)}}
               (f:K->A))) =
              (op:A->A->A) ((f:K->A) (i:K))
              ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
               (dom:A->bool)
               (neut:A)
               (op:A->A->A)
               ((<<=):K->K->bool)
               (k:K->bool)
              (f:K->A)) [40] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(@i'. i' IN i INSERT k /\\\n          (f:K->A) i' IN dom DIFF {neut} /\\\n          (!j. j <<= i' /\\ j IN i INSERT k /\\ f j IN dom DIFF {neut}\n               ==> j = i')) = i")
  SUBST1_TAC),8,7,6,12,17,16,36,39;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) (K ALL_TAC) (check ((o) is_exists concl)))),8,7,6,12,17,16,24,40;
            ~(?(i':K).
                  (i':K) IN (i:K) INSERT (k:K->bool) /\
                  (f:K->A) (i':K) IN (dom:A->bool) DIFF {(neut:A)} /\
                  (!(j:K).
                       (j:K) <<= (i':K) /\
                       (j:K) IN (i:K) INSERT (k:K->bool) /\
                       (f:K->A) (j:K) IN (dom:A->bool) DIFF {(neut:A)}
                       ==> (j:K) = (i':K)))
            ==> (let (i':K) =
                     (@(i':K).
                          (i':K) IN (i:K) INSERT (k:K->bool) /\
                          (f:K->A) (i':K) IN
                          (dom:A->bool) DIFF {(neut:A)}) in
                 (op:A->A->A) ((f:K->A) (i':K))
                 ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                  (dom:A->bool)
                  (neut:A)
                  (op:A->A->A)
                  ((<<=):K->K->bool)
                  {(j:K) | (j:K) IN
                           ((i:K) INSERT (k:K->bool)) DELETE (i':K) /\
                           (f:K->A) (j:K) IN
                           (dom:A->bool) DIFF {(neut:A)}}
                 (f:K->A))) =
                (op:A->A->A) ((f:K->A) (i:K))
                ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                 (dom:A->bool)
                 (neut:A)
                 (op:A->A->A)
                 ((<<=):K->K->bool)
                 (k:K->bool)
                (f:K->A)) [41]
            proof
              assume ~(?(i':K).
                           (i':K) IN (i:K) INSERT (k:K->bool) /\
                           (f:K->A) (i':K) IN
                           (dom:A->bool) DIFF {(neut:A)} /\
                           (!(j:K).
                                (j:K) <<= (i':K) /\
                                (j:K) IN (i:K) INSERT (k:K->bool) /\
                                (f:K->A) (j:K) IN
                                (dom:A->bool) DIFF {(neut:A)}
                                ==> (j:K) = (i':K))) [42];
              ~((i:K) IN (i:K) INSERT (k:K->bool) /\
                (f:K->A) (i:K) IN (dom:A->bool) DIFF {(neut:A)} /\
                (!(j:K).
                     (j:K) <<= (i:K) /\
                     (j:K) IN (i:K) INSERT (k:K->bool) /\
                     (f:K->A) (j:K) IN (dom:A->bool) DIFF {(neut:A)}
                     ==> (j:K) = (i:K)))
              ==> (let (i':K) =
                       (@(i':K).
                            (i':K) IN (i:K) INSERT (k:K->bool) /\
                            (f:K->A) (i':K) IN
                            (dom:A->bool) DIFF {(neut:A)}) in
                   (op:A->A->A) ((f:K->A) (i':K))
                   ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                    (dom:A->bool)
                    (neut:A)
                    (op:A->A->A)
                    ((<<=):K->K->bool)
                    {(j:K) | (j:K) IN
                             ((i:K) INSERT (k:K->bool)) DELETE (i':K) /\
                             (f:K->A) (j:K) IN
                             (dom:A->bool) DIFF {(neut:A)}}
                   (f:K->A))) =
                  (op:A->A->A) ((f:K->A) (i:K))
                  ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                   (dom:A->bool)
                   (neut:A)
                   (op:A->A->A)
                   ((<<=):K->K->bool)
                   (k:K->bool)
                  (f:K->A)) [43]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM SET_TAC []),8,7,6,12,17,16;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "i:K"))) (REWRITE_RULE [NOT_EXISTS_THM]))),8,7,6,12,17,16,42,43;
            (let (i':K) =
                 (if ?(i':K).
                         (i':K) IN (i:K) INSERT (k:K->bool) /\
                         (f:K->A) (i':K) IN
                         (dom:A->bool) DIFF {(neut:A)} /\
                         (!(j:K).
                              (j:K) <<= (i':K) /\
                              (j:K) IN (i:K) INSERT (k:K->bool) /\
                              (f:K->A) (j:K) IN
                              (dom:A->bool) DIFF {(neut:A)}
                              ==> (j:K) = (i':K))
                  then @(i':K).
                           (i':K) IN (i:K) INSERT (k:K->bool) /\
                           (f:K->A) (i':K) IN
                           (dom:A->bool) DIFF {(neut:A)} /\
                           (!(j:K).
                                (j:K) <<= (i':K) /\
                                (j:K) IN (i:K) INSERT (k:K->bool) /\
                                (f:K->A) (j:K) IN
                                (dom:A->bool) DIFF {(neut:A)}
                                ==> (j:K) = (i':K))
                  else @(i':K).
                           (i':K) IN (i:K) INSERT (k:K->bool) /\
                           (f:K->A) (i':K) IN
                           (dom:A->bool) DIFF {(neut:A)}) in
             (op:A->A->A) ((f:K->A) (i':K))
             ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
              (dom:A->bool)
              (neut:A)
              (op:A->A->A)
              ((<<=):K->K->bool)
              {(j:K) | (j:K) IN
                       ((i:K) INSERT (k:K->bool)) DELETE (i':K) /\
                       (f:K->A) (j:K) IN (dom:A->bool) DIFF {(neut:A)}}
             (f:K->A))) =
            (op:A->A->A) ((f:K->A) (i:K))
            ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
             (dom:A->bool)
             (neut:A)
             (op:A->A->A)
             ((<<=):K->K->bool)
             (k:K->bool)
            (f:K->A)) [44]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),8,7,6,12,17,16,23,41;
            ~({(i':K) | (i':K) IN (i:K) INSERT (k:K->bool) /\
                        (f:K->A) (i':K) IN
                        (dom:A->bool) DIFF {(neut:A)}} =
              {}) /\
            (FINITE:(K->bool)->bool)
            {(i':K) | (i':K) IN (i:K) INSERT (k:K->bool) /\
                      (f:K->A) (i':K) IN (dom:A->bool) DIFF {(neut:A)}} /\
            (let (i':K) =
                 (if ?(i':K).
                         (i':K) IN (i:K) INSERT (k:K->bool) /\
                         (f:K->A) (i':K) IN
                         (dom:A->bool) DIFF {(neut:A)} /\
                         (!(j:K).
                              (j:K) <<= (i':K) /\
                              (j:K) IN (i:K) INSERT (k:K->bool) /\
                              (f:K->A) (j:K) IN
                              (dom:A->bool) DIFF {(neut:A)}
                              ==> (j:K) = (i':K))
                  then @(i':K).
                           (i':K) IN (i:K) INSERT (k:K->bool) /\
                           (f:K->A) (i':K) IN
                           (dom:A->bool) DIFF {(neut:A)} /\
                           (!(j:K).
                                (j:K) <<= (i':K) /\
                                (j:K) IN (i:K) INSERT (k:K->bool) /\
                                (f:K->A) (j:K) IN
                                (dom:A->bool) DIFF {(neut:A)}
                                ==> (j:K) = (i':K))
                  else @(i':K).
                           (i':K) IN (i:K) INSERT (k:K->bool) /\
                           (f:K->A) (i':K) IN
                           (dom:A->bool) DIFF {(neut:A)}) in
             (op:A->A->A) ((f:K->A) (i':K))
             ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
              (dom:A->bool)
              (neut:A)
              (op:A->A->A)
              ((<<=):K->K->bool)
              {(j:K) | (j:K) IN
                       ((i:K) INSERT (k:K->bool)) DELETE (i':K) /\
                       (f:K->A) (j:K) IN (dom:A->bool) DIFF {(neut:A)}}
             (f:K->A))) =
            (op:A->A->A) ((f:K->A) (i:K))
            ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
             (dom:A->bool)
             (neut:A)
             (op:A->A->A)
             ((<<=):K->K->bool)
             (k:K->bool)
            (f:K->A)) [45]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),8,7,6,12,17,16,18,22,44;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (MESON []
     (parse_term "q /\\ p /\\ x = z ==> (if p /\\ q then x else y) = z"))),8,7,6,12,17,16,45;
          (f:K->A) (i:K) IN (dom:A->bool) /\
          ~((f:K->A) (i:K) = (neut:A))
          ==> (if (FINITE:(K->bool)->bool)
                  {(i':K) | (i':K) IN (i:K) INSERT (k:K->bool) /\
                            (f:K->A) (i':K) IN
                            (dom:A->bool) DIFF {(neut:A)}} /\
                  ~({(i':K) | (i':K) IN (i:K) INSERT (k:K->bool) /\
                              (f:K->A) (i':K) IN
                              (dom:A->bool) DIFF {(neut:A)}} =
                    {})
               then let (i':K) =
                        (if ?(i':K).
                                (i':K) IN (i:K) INSERT (k:K->bool) /\
                                (f:K->A) (i':K) IN
                                (dom:A->bool) DIFF {(neut:A)} /\
                                (!(j:K).
                                     (j:K) <<= (i':K) /\
                                     (j:K) IN (i:K) INSERT (k:K->bool) /\
                                     (f:K->A) (j:K) IN
                                     (dom:A->bool) DIFF {(neut:A)}
                                     ==> (j:K) = (i':K))
                         then @(i':K).
                                  (i':K) IN (i:K) INSERT (k:K->bool) /\
                                  (f:K->A) (i':K) IN
                                  (dom:A->bool) DIFF {(neut:A)} /\
                                  (!(j:K).
                                       (j:K) <<= (i':K) /\
                                       (j:K) IN
                                       (i:K) INSERT (k:K->bool) /\
                                       (f:K->A) (j:K) IN
                                       (dom:A->bool) DIFF {(neut:A)}
                                       ==> (j:K) = (i':K))
                         else @(i':K).
                                  (i':K) IN (i:K) INSERT (k:K->bool) /\
                                  (f:K->A) (i':K) IN
                                  (dom:A->bool) DIFF {(neut:A)}) in
                    (op:A->A->A) ((f:K->A) (i':K))
                    ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                     (dom:A->bool)
                     (neut:A)
                     (op:A->A->A)
                     ((<<=):K->K->bool)
                     {(j:K) | (j:K) IN
                              ((i:K) INSERT (k:K->bool)) DELETE (i':K) /\
                              (f:K->A) (j:K) IN
                              (dom:A->bool) DIFF {(neut:A)}}
                    (f:K->A))
               else (neut:A)) =
              (op:A->A->A) ((f:K->A) (i:K))
              ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
               (dom:A->bool)
               (neut:A)
               (op:A->A->A)
               ((<<=):K->K->bool)
               (k:K->bool)
              (f:K->A)) [46]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),8,7,6,12,15;
          (f:K->A) (i:K) IN (dom:A->bool) /\
          ~((f:K->A) (i:K) IN {(neut:A)})
          ==> (if (FINITE:(K->bool)->bool)
                  {(i':K) | (i':K) IN (i:K) INSERT (k:K->bool) /\
                            (f:K->A) (i':K) IN
                            (dom:A->bool) DIFF {(neut:A)}} /\
                  ~({(i':K) | (i':K) IN (i:K) INSERT (k:K->bool) /\
                              (f:K->A) (i':K) IN
                              (dom:A->bool) DIFF {(neut:A)}} =
                    {})
               then let (i':K) =
                        (if ?(i':K).
                                (i':K) IN (i:K) INSERT (k:K->bool) /\
                                (f:K->A) (i':K) IN
                                (dom:A->bool) DIFF {(neut:A)} /\
                                (!(j:K).
                                     (j:K) <<= (i':K) /\
                                     (j:K) IN (i:K) INSERT (k:K->bool) /\
                                     (f:K->A) (j:K) IN
                                     (dom:A->bool) DIFF {(neut:A)}
                                     ==> (j:K) = (i':K))
                         then @(i':K).
                                  (i':K) IN (i:K) INSERT (k:K->bool) /\
                                  (f:K->A) (i':K) IN
                                  (dom:A->bool) DIFF {(neut:A)} /\
                                  (!(j:K).
                                       (j:K) <<= (i':K) /\
                                       (j:K) IN
                                       (i:K) INSERT (k:K->bool) /\
                                       (f:K->A) (j:K) IN
                                       (dom:A->bool) DIFF {(neut:A)}
                                       ==> (j:K) = (i':K))
                         else @(i':K).
                                  (i':K) IN (i:K) INSERT (k:K->bool) /\
                                  (f:K->A) (i':K) IN
                                  (dom:A->bool) DIFF {(neut:A)}) in
                    (op:A->A->A) ((f:K->A) (i':K))
                    ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                     (dom:A->bool)
                     (neut:A)
                     (op:A->A->A)
                     ((<<=):K->K->bool)
                     {(j:K) | (j:K) IN
                              ((i:K) INSERT (k:K->bool)) DELETE (i':K) /\
                              (f:K->A) (j:K) IN
                              (dom:A->bool) DIFF {(neut:A)}}
                    (f:K->A))
               else (neut:A)) =
              (op:A->A->A) ((f:K->A) (i:K))
              ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
               (dom:A->bool)
               (neut:A)
               (op:A->A->A)
               ((<<=):K->K->bool)
               (k:K->bool)
              (f:K->A)) [47]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IN_SING]),8,7,6,12,46;
          (if (FINITE:(K->bool)->bool)
              {(i':K) | (i':K) IN (i:K) INSERT (k:K->bool) /\
                        (f:K->A) (i':K) IN
                        (dom:A->bool) DIFF {(neut:A)}} /\
              ~({(i':K) | (i':K) IN (i:K) INSERT (k:K->bool) /\
                          (f:K->A) (i':K) IN
                          (dom:A->bool) DIFF {(neut:A)}} =
                {})
           then let (i':K) =
                    (if ?(i':K).
                            (i':K) IN (i:K) INSERT (k:K->bool) /\
                            (f:K->A) (i':K) IN
                            (dom:A->bool) DIFF {(neut:A)} /\
                            (!(j:K).
                                 (j:K) <<= (i':K) /\
                                 (j:K) IN (i:K) INSERT (k:K->bool) /\
                                 (f:K->A) (j:K) IN
                                 (dom:A->bool) DIFF {(neut:A)}
                                 ==> (j:K) = (i':K))
                     then @(i':K).
                              (i':K) IN (i:K) INSERT (k:K->bool) /\
                              (f:K->A) (i':K) IN
                              (dom:A->bool) DIFF {(neut:A)} /\
                              (!(j:K).
                                   (j:K) <<= (i':K) /\
                                   (j:K) IN (i:K) INSERT (k:K->bool) /\
                                   (f:K->A) (j:K) IN
                                   (dom:A->bool) DIFF {(neut:A)}
                                   ==> (j:K) = (i':K))
                     else @(i':K).
                              (i':K) IN (i:K) INSERT (k:K->bool) /\
                              (f:K->A) (i':K) IN
                              (dom:A->bool) DIFF {(neut:A)}) in
                (op:A->A->A) ((f:K->A) (i':K))
                ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                 (dom:A->bool)
                 (neut:A)
                 (op:A->A->A)
                 ((<<=):K->K->bool)
                 {(j:K) | (j:K) IN
                          ((i:K) INSERT (k:K->bool)) DELETE (i':K) /\
                          (f:K->A) (j:K) IN
                          (dom:A->bool) DIFF {(neut:A)}}
                (f:K->A))
           else (neut:A)) =
          (op:A->A->A) ((f:K->A) (i:K))
          ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
           (dom:A->bool)
           (neut:A)
           (op:A->A->A)
           ((<<=):K->K->bool)
           (k:K->bool)
          (f:K->A)) [48]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [IN_DIFF]))),8,7,6,12,14,47;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [iterato]),8,7,6,12,14,48;
        ~((f:K->A) (i:K) IN (dom:A->bool) DIFF {(neut:A)})
        ==> (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
            (dom:A->bool)
            (neut:A)
            (op:A->A->A)
            ((<<=):K->K->bool)
            ((i:K) INSERT (k:K->bool))
            (f:K->A) =
            (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
            (dom:A->bool)
            (neut:A)
            (op:A->A->A)
            ((<<=):K->K->bool)
            (k:K->bool)
            (f:K->A) [49]
        proof
          assume ~((f:K->A) (i:K) IN (dom:A->bool) DIFF {(neut:A)}) [50];
          {(i':K) | (i':K) IN (i:K) INSERT (k:K->bool) /\
                    (f:K->A) (i':K) IN (dom:A->bool) DIFF {(neut:A)}} =
          {(i:K) | (i:K) IN (k:K->bool) /\
                   (f:K->A) (i:K) IN (dom:A->bool) DIFF {(neut:A)}} [51]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM SET_TAC []),8,7,6,12,50;
          (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
          (dom:A->bool)
          (neut:A)
          (op:A->A->A)
          ((<<=):K->K->bool)
          {(i':K) | (i':K) IN (i:K) INSERT (k:K->bool) /\
                    (f:K->A) (i':K) IN (dom:A->bool) DIFF {(neut:A)}} =
          (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
          (dom:A->bool)
          (neut:A)
          (op:A->A->A)
          ((<<=):K->K->bool)
          {(i:K) | (i:K) IN (k:K->bool) /\
                   (f:K->A) (i:K) IN (dom:A->bool) DIFF {(neut:A)}} [52]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),8,7,6,12,50,51;
          (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
          (dom:A->bool)
          (neut:A)
          (op:A->A->A)
          ((<<=):K->K->bool)
          {(i':K) | (i':K) IN (i:K) INSERT (k:K->bool) /\
                    (f:K->A) (i':K) IN (dom:A->bool) DIFF {(neut:A)}}
          (f:K->A) =
          (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
          (dom:A->bool)
          (neut:A)
          (op:A->A->A)
          ((<<=):K->K->bool)
          {(i:K) | (i:K) IN (k:K->bool) /\
                   (f:K->A) (i:K) IN (dom:A->bool) DIFF {(neut:A)}}
          (f:K->A) [53]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_THM_TAC),8,7,6,12,50,52;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM ITERATO_SUPPORT]),8,7,6,12,50,53;
        (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
        (dom:A->bool)
        (neut:A)
        (op:A->A->A)
        ((<<=):K->K->bool)
        ((i:K) INSERT (k:K->bool))
        (f:K->A) =
        (if (f:K->A) (i:K) IN (dom:A->bool) DIFF {(neut:A)}
         then (op:A->A->A) ((f:K->A) (i:K))
              ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
               (dom:A->bool)
               (neut:A)
               (op:A->A->A)
               ((<<=):K->K->bool)
               (k:K->bool)
              (f:K->A))
         else (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
              (dom:A->bool)
              (neut:A)
              (op:A->A->A)
              ((<<=):K->K->bool)
              (k:K->bool)
              (f:K->A)) [54]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (COND_CASES_TAC),8,7,6,12,13,49;
        (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
        (dom:A->bool)
        (neut:A)
        (op:A->A->A)
        ((<<=):K->K->bool)
        ((i:K) INSERT (k:K->bool))
        (f:K->A) =
        (if ~((f:K->A) (i:K) IN (dom:A->bool) DIFF {(neut:A)})
         then (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
              (dom:A->bool)
              (neut:A)
              (op:A->A->A)
              ((<<=):K->K->bool)
              (k:K->bool)
              (f:K->A)
         else (op:A->A->A) ((f:K->A) (i:K))
              ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
               (dom:A->bool)
               (neut:A)
               (op:A->A->A)
               ((<<=):K->K->bool)
               (k:K->bool)
              (f:K->A))) [55]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [COND_SWAP]),8,7,6,12,54;
        (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
        (dom:A->bool)
        (neut:A)
        (op:A->A->A)
        ((<<=):K->K->bool)
        ((i:K) INSERT (k:K->bool))
        (f:K->A) =
        (if (f:K->A) (i:K) IN (dom:A->bool)
            ==> (f:K->A) (i:K) = (neut:A)
         then (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
              (dom:A->bool)
              (neut:A)
              (op:A->A->A)
              ((<<=):K->K->bool)
              (k:K->bool)
              (f:K->A)
         else (op:A->A->A) ((f:K->A) (i:K))
              ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
               (dom:A->bool)
               (neut:A)
               (op:A->A->A)
               ((<<=):K->K->bool)
               (k:K->bool)
              (f:K->A))) [56]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC
  [SET_RULE (parse_term "x IN dom ==> x = a <=> ~(x IN dom DIFF {a})")]),8,7,6,12,55;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [COND_SWAP; SET_RULE (parse_term "i IN k ==> i INSERT k = k")]),8,7,6,12,56;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(i:K) IN k")),8,7,6,9,11;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),5;
qed by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),3,4;
|miz}));;

let ITERATO_CLAUSES = Miz3_inline.prove
 (`!dom neut op (<<=) (f:K->A).
        (iterato dom neut op (<<=) {} f = neut) /\
        (!i k. FINITE {i | i IN k /\ f i IN dom DIFF {neut}} /\
               (!j. j IN k ==> i <<= j /\ ~(j <<= i))
               ==> iterato dom neut op (<<=) (i INSERT k) f =
                   if f i IN dom ==> f i = neut \/ i IN k
                   then iterato dom neut op (<<=) k f
                   else op (f i) (iterato dom neut op (<<=) k f))`,
  ("@binding:iterate.ml:1004:4:ITERATO_CLAUSES:0", {miz|!(dom:A->bool) neut op (v:K->K->bool) f. (iterato dom neut op v {} f = neut /\
(forall i k.
     FINITE {i | i IN k /\ f i IN dom DIFF {neut}} /\
     (forall j. j IN k ==> v i j /\ ~v j i)
     ==> iterato dom neut op v (i INSERT k) f =
         (if f i IN dom ==> f i = neut \/ i IN k
          then iterato dom neut op v k f
          else op (f i) (iterato dom neut op v k f))))
proof
  now [first]
    let dom be A->bool;
    let op be A->A->A;
    let <<= be K->K->bool;
    let f be K->A;
    let neut be A;
    thus iterato dom neut op (<<=) {} f = neut by REWRITE_TAC [ITERATO_CLAUSES_GEN];
  end;
  now [second]
    let i be K;
    let dom be A->bool;
    let neut be A;
    let op be A->A->A;
    let <<= be K->K->bool;
    let k be K->bool;
    let f be K->A;
    assume FINITE {i | i IN k /\ f i IN dom DIFF {neut}} [hyp];
    assume forall j. j IN k ==> i <<= j /\ ~(j <<= i) [hyp2];
    thus iterato dom neut op (<<=) (i INSERT k) f =
    (if f i IN dom ==> f i = neut \/ i IN k
     then iterato dom neut op (<<=) k f
     else op (f i) (iterato dom neut op (<<=) k f))
    proof
      FINITE {j | j IN k /\ f j IN dom DIFF {neut}} /\
      (forall j. j IN k ==> i = j \/ i <<= j \/ j <<= i) /\
      (forall j. j <<= i /\ j IN k /\ f j IN dom DIFF {neut} ==> j = i) [sufficient] by ASM_MESON_TAC [], hyp, hyp2;
    qed by MATCH_MP_TAC (CONJUNCT2 (SPEC_ALL ITERATO_CLAUSES_GEN)), sufficient;
  end;
qed by REPEAT STRIP_TAC, first, second;
|miz}));;

let ITERATO_CLAUSES_EXISTS = Miz3_inline.prove
 (`!dom neut op (<<=) (f:K->A).
        (iterato dom neut op (<<=) {} f = neut) /\
        (!k. FINITE {i | i IN k /\ f i IN dom DIFF {neut}} /\
             ~({i | i IN k /\ f i IN dom DIFF {neut}} = {})
             ==> ?i. i IN k /\ f i IN dom DIFF {neut} /\
                     iterato dom neut op (<<=) k f =
                     op (f i) (iterato dom neut op (<<=) (k DELETE i) f))`,
  ("@binding:iterate.ml:1017:4:ITERATO_CLAUSES_EXISTS:0", {miz|!(dom:A->bool) neut op (v:K->K->bool) f. (iterato dom neut op v {} f = neut /\
(forall k.
     FINITE {i | i IN k /\ f i IN dom DIFF {neut}} /\
     ~({i | i IN k /\ f i IN dom DIFF {neut}} = {})
     ==> (exists i.
              i IN k /\
              f i IN dom DIFF {neut} /\
              iterato dom neut op v k f =
              op (f i) (iterato dom neut op v (k DELETE i) f))))
proof
  let dom be A->bool;
  let neut be A;
  let op be A->A->A;
  let <<= be K->K->bool;
  let f be K->A;
  thus iterato dom neut op (<<=) {} f = neut by (GEN_REWRITE_TAC LAND_CONV [iterato] THEN ASM_REWRITE_TAC [NOT_IN_EMPTY; EMPTY_GSPEC]);
  thus forall k.
      FINITE {i | i IN k /\ f i IN dom DIFF {neut}} /\
      ~({i | i IN k /\ f i IN dom DIFF {neut}} = {})
      ==> (exists i.
               i IN k /\
               f i IN dom DIFF {neut} /\
               iterato dom neut op (<<=) k f =
               op (f i) (iterato dom neut op (<<=) (k DELETE i) f))
  proof
    let k be K->bool;
    assume FINITE {i | i IN k /\ f i IN dom DIFF {neut}} /\
    ~({i | i IN k /\ f i IN dom DIFF {neut}} = {}) [hyp];
    exists i.
        i IN k /\
        f i IN dom DIFF {neut} /\
        (if FINITE {i | i IN k /\ f i IN dom DIFF {neut}} /\
            ~({i | i IN k /\ f i IN dom DIFF {neut}} = {})
         then let i =
                  (if exists i.
                          i IN k /\
                          f i IN dom DIFF {neut} /\
                          (forall j.
                               j <<= i /\ j IN k /\ f j IN dom DIFF {neut}
                               ==> j = i)
                   then @i.
                            i IN k /\
                            f i IN dom DIFF {neut} /\
                            (forall j.
                                 j <<= i /\
                                 j IN k /\
                                 f j IN dom DIFF {neut}
                                 ==> j = i)
                   else @i. i IN k /\ f i IN dom DIFF {neut}) in
              op (f i)
              (iterato dom neut op (<<=)
               {j | j IN k DELETE i /\ f j IN dom DIFF {neut}}
              f)
         else neut) =
        op (f i) (iterato dom neut op (<<=) (k DELETE i) f) [sufficient]
    proof
      exists i.
          i IN k /\
          f i IN dom DIFF {neut} /\
          (let i =
               (if exists i.
                       i IN k /\
                       f i IN dom DIFF {neut} /\
                       (forall j.
                            j <<= i /\ j IN k /\ f j IN dom DIFF {neut}
                            ==> j = i)
                then @i.
                         i IN k /\
                         f i IN dom DIFF {neut} /\
                         (forall j.
                              j <<= i /\ j IN k /\ f j IN dom DIFF {neut}
                              ==> j = i)
                else @i. i IN k /\ f i IN dom DIFF {neut}) in
           op (f i)
           (iterato dom neut op (<<=)
            {j | j IN k DELETE i /\ f j IN dom DIFF {neut}}
           f)) =
          op (f i) (iterato dom neut op (<<=) (k DELETE i) f) [sufficient2]
      proof
        now [sufficient3]
          let i be K;
          assume (if exists i.
                  i IN k /\
                  f i IN dom DIFF {neut} /\
                  (forall j.
                       j <<= i /\ j IN k /\ f j IN dom DIFF {neut} ==> j = i)
           then @i.
                    i IN k /\
                    f i IN dom DIFF {neut} /\
                    (forall j.
                         j <<= i /\ j IN k /\ f j IN dom DIFF {neut} ==> j = i)
           else @i. i IN k /\ f i IN dom DIFF {neut}) =
          i [hyp2];
          thus exists i'.
              i' IN k /\
              f i' IN dom DIFF {neut} /\
              op (f i)
              (iterato dom neut op (<<=)
               {j | j IN k DELETE i /\ f j IN dom DIFF {neut}}
              f) =
              op (f i') (iterato dom neut op (<<=) (k DELETE i') f)
          proof
            exists i'.
                i' IN k /\
                f i' IN dom DIFF {neut} /\
                op (f i)
                (iterato dom neut op (<<=)
                 {j | j IN k DELETE i /\ f j IN dom DIFF {neut}}
                f) =
                op (f i')
                (iterato dom neut op (<<=)
                 {i | i IN k DELETE i' /\ f i IN dom DIFF {neut}}
                f) [sufficient4]
            proof
              (if exists i.
                      i IN k /\
                      f i IN dom DIFF {neut} /\
                      (forall i'.
                           i' <<= i /\ i' IN k /\ f i' IN dom DIFF {neut} ==> i' = i)
               then @i.
                        i IN k /\
                        f i IN dom DIFF {neut} /\
                        (forall i'.
                             i' <<= i /\ i' IN k /\ f i' IN dom DIFF {neut}
                             ==> i' = i)
               else @i. i IN k /\ f i IN dom DIFF {neut}) =
              i
              ==> i IN k /\
                  f i IN dom DIFF {neut} /\
                  op (f i)
                  (iterato dom neut op (<<=)
                   {j | j IN k DELETE i /\ f j IN dom DIFF {neut}}
                  f) =
                  op (f i)
                  (iterato dom neut op (<<=)
                   {i' | i' IN k DELETE i /\ f i' IN dom DIFF {neut}}
                  f) [sufficient5]
              proof
                (if exists i.
                        i IN k /\
                        f i IN dom DIFF {neut} /\
                        (forall i'.
                             i' <<= i /\ i' IN k /\ f i' IN dom DIFF {neut} ==> i' = i)
                 then @i.
                          i IN k /\
                          f i IN dom DIFF {neut} /\
                          (forall i'.
                               i' <<= i /\ i' IN k /\ f i' IN dom DIFF {neut}
                               ==> i' = i)
                 else @i. i IN k /\ f i IN dom DIFF {neut}) =
                i
                ==> i IN k /\ f i IN dom DIFF {neut} [sufficient6]
                proof
                  cases;
                  suppose exists i.
                      i IN k /\
                      f i IN dom DIFF {neut} /\
                      (forall i'.
                           i' <<= i /\ i' IN k /\ f i' IN dom DIFF {neut} ==> i' = i) [case_hyp];
                    (@i.
                         i IN k /\
                         f i IN dom DIFF {neut} /\
                         (forall i'.
                              i' <<= i /\ i' IN k /\ f i' IN dom DIFF {neut} ==> i' = i)) =
                    i
                    ==> i IN k /\ f i IN dom DIFF {neut} [reduced]
                    proof
                      assume (@i.
                           i IN k /\
                           f i IN dom DIFF {neut} /\
                           (forall i'.
                                i' <<= i /\ i' IN k /\ f i' IN dom DIFF {neut} ==> i' = i)) =
                      i [hyp3];
                      (@i.
                           i IN k /\
                           f i IN dom DIFF {neut} /\
                           (forall i'.
                                i' <<= i /\ i' IN k /\ f i' IN dom DIFF {neut} ==> i' = i)) IN
                      k /\
                      f
                      (@i.
                           i IN k /\
                           f i IN dom DIFF {neut} /\
                           (forall i'.
                                i' <<= i /\ i' IN k /\ f i' IN dom DIFF {neut} ==> i' = i)) IN
                      dom DIFF {neut} /\
                      (forall i'.
                           i' <<=
                           (@i.
                                i IN k /\
                                f i IN dom DIFF {neut} /\
                                (forall i'.
                                     i' <<= i /\ i' IN k /\ f i' IN dom DIFF {neut}
                                     ==> i' = i)) /\
                           i' IN k /\
                           f i' IN dom DIFF {neut}
                           ==> i' =
                               (@i.
                                    i IN k /\
                                    f i IN dom DIFF {neut} /\
                                    (forall i'.
                                         i' <<= i /\ i' IN k /\ f i' IN dom DIFF {neut}
                                         ==> i' = i)))
                      ==> i IN k /\ f i IN dom DIFF {neut} [sufficient7] by (ASM_REWRITE_TAC [] THEN SIMP_TAC []), hyp, hyp3;
                    qed by FIRST_X_ASSUM ((o) MP_TAC SELECT_RULE), hyp, case_hyp, hyp3, sufficient7;
                  qed by REWRITE_TAC, case_hyp, reduced;
                  suppose ~(exists i.
                        i IN k /\
                        f i IN dom DIFF {neut} /\
                        (forall i'.
                             i' <<= i /\ i' IN k /\ f i' IN dom DIFF {neut} ==> i' = i)) [case_hyp2];
                    (@i. i IN k /\ f i IN dom DIFF {neut}) = i
                    ==> i IN k /\ f i IN dom DIFF {neut} [reduced2] by ASM SET_TAC [], hyp, case_hyp2;
                  qed by REWRITE_TAC, case_hyp2, reduced2;
                end;
              qed by REWRITE_TAC [], sufficient6;
            qed by FIRST_X_ASSUM
              ((o) MATCH_MP_TAC
                 (MATCH_MP
                    (MESON [] `t = i ==> (t = i ==> P i) ==> ?j. P j`))), hyp, hyp2, sufficient5;
          qed by GEN_REWRITE_TAC ((o) BINDER_CONV (funpow 4 RAND_CONV)) [GSYM ITERATO_SUPPORT], hyp, hyp2, sufficient4;
        end;
      qed by LET_TAC, hyp, sufficient3;
    qed by ASM_REWRITE_TAC [], hyp, sufficient2;
  qed by GEN_REWRITE_TAC ((o) ((o) ((o) BINDER_CONV RAND_CONV) RAND_CONV) LAND_CONV)
    [iterato], hyp, sufficient;
end;
|miz}));;

let ITERATO_EQ = Miz3_inline.prove
 (`!dom neut op (<<=) k f (g:K->A).
        (!i. i IN k ==> f i = g i)
        ==> iterato dom neut op (<<=) k f = iterato dom neut op (<<=) k g`,
  ("@binding:iterate.ml:1039:4:ITERATO_EQ:0", {miz|!(dom:A->bool) (neut:A) (op:A->A->A) (v:K->K->bool) 
    (k:K->bool) (f:K->A) (g:K->A).
    (!(i:K). (i:K) IN (k:K->bool) ==> (f:K->A) (i:K) = (g:K->A) (i:K))
    ==> (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
        (dom:A->bool)
        (neut:A)
        (op:A->A->A)
        (v:K->K->bool)
        (k:K->bool)
        (f:K->A) =
        (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
        (dom:A->bool)
        (neut:A)
        (op:A->A->A)
        (v:K->K->bool)
        (k:K->bool)
        (g:K->A) [1]
proof
  !(f:K->A) (g:K->A) (dom:A->bool) (neut:A) 
      (op:A->A->A) (v:K->K->bool) (k:K->bool).
      (!(i:K).
           (i:K) IN (k:K->bool) ==> (f:K->A) (i:K) = (g:K->A) (i:K))
      ==> (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
          (dom:A->bool)
          (neut:A)
          (op:A->A->A)
          (v:K->K->bool)
          (k:K->bool)
          (f:K->A) =
          (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
          (dom:A->bool)
          (neut:A)
          (op:A->A->A)
          (v:K->K->bool)
          (k:K->bool)
          (g:K->A) [2]
  proof
    let f g be K->A;
    let dom be A->bool;
    let neut be A;
    let op be A->A->A;
    let <<= be K->K->bool;
    let k be K->bool;
    assume !(i:K).
               (i:K) IN (k:K->bool) ==> (f:K->A) (i:K) = (g:K->A) (i:K) [3];
    (FINITE:(K->bool)->bool)
    {(i:K) | (i:K) IN (k:K->bool) /\
             (g:K->A) (i:K) IN (dom:A->bool) DIFF {(neut:A)}}
    ==> (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
        (dom:A->bool)
        (neut:A)
        (op:A->A->A)
        ((<<=):K->K->bool)
        {(i:K) | (i:K) IN (k:K->bool) /\
                 (g:K->A) (i:K) IN (dom:A->bool) DIFF {(neut:A)}}
        (f:K->A) =
        (if (T:bool)
         then (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
              (dom:A->bool)
              (neut:A)
              (op:A->A->A)
              ((<<=):K->K->bool)
              {(i:K) | (i:K) IN (k:K->bool) /\
                       (g:K->A) (i:K) IN (dom:A->bool) DIFF {(neut:A)}}
              (g:K->A)
         else (neut:A)) [4]
    proof
      assume (FINITE:(K->bool)->bool)
             {(i:K) | (i:K) IN (k:K->bool) /\
                      (g:K->A) (i:K) IN (dom:A->bool) DIFF {(neut:A)}} [5];
      !(i:K).
          (i:K) IN
          {(i:K) | (i:K) IN (k:K->bool) /\
                   (g:K->A) (i:K) IN (dom:A->bool) DIFF {(neut:A)}}
          ==> (f:K->A) (i:K) = (g:K->A) (i:K) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM SET_TAC []),3,5;
      !(n:num).
          (!(m:num).
               (m:num) < (n:num)
               ==> (!(k:K->bool).
                        ((FINITE:(K->bool)->bool) (k:K->bool) /\
                         (CARD:(K->bool)->num) (k:K->bool) = (m:num)) /\
                        (!(i:K).
                             (i:K) IN (k:K->bool)
                             ==> (f:K->A) (i:K) = (g:K->A) (i:K))
                        ==> (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                            (dom:A->bool)
                            (neut:A)
                            (op:A->A->A)
                            ((<<=):K->K->bool)
                            (k:K->bool)
                            (f:K->A) =
                            (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                            (dom:A->bool)
                            (neut:A)
                            (op:A->A->A)
                            ((<<=):K->K->bool)
                            (k:K->bool)
                            (g:K->A)))
          ==> (!(k:K->bool).
                   ((FINITE:(K->bool)->bool) (k:K->bool) /\
                    (CARD:(K->bool)->num) (k:K->bool) = (n:num)) /\
                   (!(i:K).
                        (i:K) IN (k:K->bool)
                        ==> (f:K->A) (i:K) = (g:K->A) (i:K))
                   ==> (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                       (dom:A->bool)
                       (neut:A)
                       (op:A->A->A)
                       ((<<=):K->K->bool)
                       (k:K->bool)
                       (f:K->A) =
                       (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                       (dom:A->bool)
                       (neut:A)
                       (op:A->A->A)
                       ((<<=):K->K->bool)
                       (k:K->bool)
                       (g:K->A)) [7]
      proof
        let n be num;
        (!(m:num).
             (m:num) < (n:num)
             ==> (!(k:K->bool).
                      ((FINITE:(K->bool)->bool) (k:K->bool) /\
                       (CARD:(K->bool)->num) (k:K->bool) = (m:num)) /\
                      (!(i:K).
                           (i:K) IN (k:K->bool)
                           ==> (f:K->A) (i:K) = (g:K->A) (i:K))
                      ==> (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                          (dom:A->bool)
                          (neut:A)
                          (op:A->A->A)
                          ((<<=):K->K->bool)
                          (k:K->bool)
                          (f:K->A) =
                          (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                          (dom:A->bool)
                          (neut:A)
                          (op:A->A->A)
                          ((<<=):K->K->bool)
                          (k:K->bool)
                          (g:K->A)))
        ==> (!(k:K->bool).
                 ((FINITE:(K->bool)->bool) (k:K->bool) /\
                  (CARD:(K->bool)->num) (k:K->bool) = (n:num)) /\
                 (!(i:K).
                      (i:K) IN (k:K->bool)
                      ==> (f:K->A) (i:K) = (g:K->A) (i:K))
                 ==> (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                     (dom:A->bool)
                     (neut:A)
                     (op:A->A->A)
                     ((<<=):K->K->bool)
                     (k:K->bool)
                     (f:K->A) =
                     (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                     (dom:A->bool)
                     (neut:A)
                     (op:A->A->A)
                     ((<<=):K->K->bool)
                     (k:K->bool)
                     (g:K->A)) [8]
        proof
          assume !(m:num).
                     (m:num) < (n:num)
                     ==> (!(k:K->bool).
                              ((FINITE:(K->bool)->bool) (k:K->bool) /\
                               (CARD:(K->bool)->num) (k:K->bool) =
                               (m:num)) /\
                              (!(i:K).
                                   (i:K) IN (k:K->bool)
                                   ==> (f:K->A) (i:K) = (g:K->A) (i:K))
                              ==> (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                                  (dom:A->bool)
                                  (neut:A)
                                  (op:A->A->A)
                                  ((<<=):K->K->bool)
                                  (k:K->bool)
                                  (f:K->A) =
                                  (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                                  (dom:A->bool)
                                  (neut:A)
                                  (op:A->A->A)
                                  ((<<=):K->K->bool)
                                  (k:K->bool)
                                  (g:K->A)) [9];
          !(k:K->bool).
              ((FINITE:(K->bool)->bool) (k:K->bool) /\
               (CARD:(K->bool)->num) (k:K->bool) = (n:num)) /\
              (!(i:K).
                   (i:K) IN (k:K->bool)
                   ==> (f:K->A) (i:K) = (g:K->A) (i:K))
              ==> (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                  (dom:A->bool)
                  (neut:A)
                  (op:A->A->A)
                  ((<<=):K->K->bool)
                  (k:K->bool)
                  (f:K->A) =
                  (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                  (dom:A->bool)
                  (neut:A)
                  (op:A->A->A)
                  ((<<=):K->K->bool)
                  (k:K->bool)
                  (g:K->A) [10]
          proof
            let k be K->bool;
            (!(i:K).
                 (i:K) IN (k:K->bool)
                 ==> (f:K->A) (i:K) = (g:K->A) (i:K))
            ==> (CARD:(K->bool)->num) (k:K->bool) = (n:num)
            ==> (FINITE:(K->bool)->bool) (k:K->bool)
            ==> (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                (dom:A->bool)
                (neut:A)
                (op:A->A->A)
                ((<<=):K->K->bool)
                (k:K->bool)
                (f:K->A) =
                (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                (dom:A->bool)
                (neut:A)
                (op:A->A->A)
                ((<<=):K->K->bool)
                (k:K->bool)
                (g:K->A) [11]
            proof
              assume !(i:K).
                         (i:K) IN (k:K->bool)
                         ==> (f:K->A) (i:K) = (g:K->A) (i:K) [12];
              assume (CARD:(K->bool)->num) (k:K->bool) = (n:num) [13];
              assume (FINITE:(K->bool)->bool) (k:K->bool) [14];
              (!(i:K).
                   (i:K) IN (k:K->bool)
                   ==> (f:K->A) (i:K) = (g:K->A) (i:K))
              ==> (CARD:(K->bool)->num) (k:K->bool) = (n:num)
              ==> (FINITE:(K->bool)->bool) (k:K->bool)
              ==> (!(m:num) (k:K->bool).
                       (m:num) < (n:num) /\
                       (FINITE:(K->bool)->bool) (k:K->bool) /\
                       (CARD:(K->bool)->num) (k:K->bool) = (m:num) /\
                       (!(i:K).
                            (i:K) IN (k:K->bool)
                            ==> (f:K->A) (i:K) = (g:K->A) (i:K))
                       ==> (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                           (dom:A->bool)
                           (neut:A)
                           (op:A->A->A)
                           ((<<=):K->K->bool)
                           (k:K->bool)
                           (f:K->A) =
                           (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                           (dom:A->bool)
                           (neut:A)
                           (op:A->A->A)
                           ((<<=):K->K->bool)
                           (k:K->bool)
                           (g:K->A))
              ==> (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                  (dom:A->bool)
                  (neut:A)
                  (op:A->A->A)
                  ((<<=):K->K->bool)
                  (k:K->bool)
                  (f:K->A) =
                  (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                  (dom:A->bool)
                  (neut:A)
                  (op:A->A->A)
                  ((<<=):K->K->bool)
                  (k:K->bool)
                  (g:K->A) [15]
              proof
                assume !(i:K).
                           (i:K) IN (k:K->bool)
                           ==> (f:K->A) (i:K) = (g:K->A) (i:K) [16];
                assume (CARD:(K->bool)->num) (k:K->bool) = (n:num) [17];
                assume (FINITE:(K->bool)->bool) (k:K->bool) [18];
                assume !(m:num) (k:K->bool).
                           (m:num) < (n:num) /\
                           (FINITE:(K->bool)->bool) (k:K->bool) /\
                           (CARD:(K->bool)->num) (k:K->bool) = (m:num) /\
                           (!(i:K).
                                (i:K) IN (k:K->bool)
                                ==> (f:K->A) (i:K) = (g:K->A) (i:K))
                           ==> (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                               (dom:A->bool)
                               (neut:A)
                               (op:A->A->A)
                               ((<<=):K->K->bool)
                               (k:K->bool)
                               (f:K->A) =
                               (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                               (dom:A->bool)
                               (neut:A)
                               (op:A->A->A)
                               ((<<=):K->K->bool)
                               (k:K->bool)
                               (g:K->A) [19];
                (k:K->bool) = {}
                ==> (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                    (dom:A->bool)
                    (neut:A)
                    (op:A->A->A)
                    ((<<=):K->K->bool)
                    (k:K->bool)
                    (f:K->A) =
                    (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                    (dom:A->bool)
                    (neut:A)
                    (op:A->A->A)
                    ((<<=):K->K->bool)
                    (k:K->bool)
                    (g:K->A) [20]
                proof
                  assume (k:K->bool) = {} [21];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ITERATO_CLAUSES_EXISTS]),19,18,17,16,21;
                ~((k:K->bool) = {})
                ==> (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                    (dom:A->bool)
                    (neut:A)
                    (op:A->A->A)
                    ((<<=):K->K->bool)
                    (k:K->bool)
                    (f:K->A) =
                    (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                    (dom:A->bool)
                    (neut:A)
                    (op:A->A->A)
                    ((<<=):K->K->bool)
                    (k:K->bool)
                    (g:K->A) [22]
                proof
                  assume ~((k:K->bool) = {}) [23];
                  !(s:A->bool) (i:K).
                      ((i:K) IN (k:K->bool) /\
                       (f:K->A) (i:K) IN (s:A->bool)) =
                      ((i:K) IN (k:K->bool) /\
                       (g:K->A) (i:K) IN (s:A->bool)) [24]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),19,18,17,16,23;
                  (!(s:A->bool) (i:K).
                       ((i:K) IN (k:K->bool) /\
                        (f:K->A) (i:K) IN (s:A->bool)) =
                       ((i:K) IN (k:K->bool) /\
                        (g:K->A) (i:K) IN (s:A->bool)))
                  ==> (if (FINITE:(K->bool)->bool)
                          {(i:K) | (i:K) IN (k:K->bool) /\
                                   (f:K->A) (i:K) IN
                                   (dom:A->bool) DIFF {(neut:A)}} /\
                          ~({(i:K) | (i:K) IN (k:K->bool) /\
                                     (f:K->A) (i:K) IN
                                     (dom:A->bool) DIFF {(neut:A)}} =
                            {})
                       then let (i:K) =
                                (if ?(i:K).
                                        (i:K) IN (k:K->bool) /\
                                        (f:K->A) (i:K) IN
                                        (dom:A->bool) DIFF {(neut:A)} /\
                                        (!(j:K).
                                             (j:K) <<= (i:K) /\
                                             (j:K) IN (k:K->bool) /\
                                             (f:K->A) (j:K) IN
                                             (dom:A->bool) DIFF
                                             {(neut:A)}
                                             ==> (j:K) = (i:K))
                                 then @(i:K).
                                          (i:K) IN (k:K->bool) /\
                                          (f:K->A) (i:K) IN
                                          (dom:A->bool) DIFF {(neut:A)} /\
                                          (!(j:K).
                                               (j:K) <<= (i:K) /\
                                               (j:K) IN (k:K->bool) /\
                                               (f:K->A) (j:K) IN
                                               (dom:A->bool) DIFF
                                               {(neut:A)}
                                               ==> (j:K) = (i:K))
                                 else @(i:K).
                                          (i:K) IN (k:K->bool) /\
                                          (f:K->A) (i:K) IN
                                          (dom:A->bool) DIFF {(neut:A)}) in
                            (op:A->A->A) ((f:K->A) (i:K))
                            ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                             (dom:A->bool)
                             (neut:A)
                             (op:A->A->A)
                             ((<<=):K->K->bool)
                             {(j:K) | (j:K) IN (k:K->bool) DELETE (i:K) /\
                                      (f:K->A) (j:K) IN
                                      (dom:A->bool) DIFF {(neut:A)}}
                            (f:K->A))
                       else (neut:A)) =
                      (if (FINITE:(K->bool)->bool)
                          {(i:K) | (i:K) IN (k:K->bool) /\
                                   (g:K->A) (i:K) IN
                                   (dom:A->bool) DIFF {(neut:A)}} /\
                          ~({(i:K) | (i:K) IN (k:K->bool) /\
                                     (g:K->A) (i:K) IN
                                     (dom:A->bool) DIFF {(neut:A)}} =
                            {})
                       then let (i:K) =
                                (if ?(i:K).
                                        (i:K) IN (k:K->bool) /\
                                        (g:K->A) (i:K) IN
                                        (dom:A->bool) DIFF {(neut:A)} /\
                                        (!(j:K).
                                             (j:K) <<= (i:K) /\
                                             (j:K) IN (k:K->bool) /\
                                             (g:K->A) (j:K) IN
                                             (dom:A->bool) DIFF
                                             {(neut:A)}
                                             ==> (j:K) = (i:K))
                                 then @(i:K).
                                          (i:K) IN (k:K->bool) /\
                                          (g:K->A) (i:K) IN
                                          (dom:A->bool) DIFF {(neut:A)} /\
                                          (!(j:K).
                                               (j:K) <<= (i:K) /\
                                               (j:K) IN (k:K->bool) /\
                                               (g:K->A) (j:K) IN
                                               (dom:A->bool) DIFF
                                               {(neut:A)}
                                               ==> (j:K) = (i:K))
                                 else @(i:K).
                                          (i:K) IN (k:K->bool) /\
                                          (g:K->A) (i:K) IN
                                          (dom:A->bool) DIFF {(neut:A)}) in
                            (op:A->A->A) ((g:K->A) (i:K))
                            ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                             (dom:A->bool)
                             (neut:A)
                             (op:A->A->A)
                             ((<<=):K->K->bool)
                             {(j:K) | (j:K) IN (k:K->bool) DELETE (i:K) /\
                                      (g:K->A) (j:K) IN
                                      (dom:A->bool) DIFF {(neut:A)}}
                            (g:K->A))
                       else (neut:A)) [25]
                  proof
                    assume !(s:A->bool) (i:K).
                               ((i:K) IN (k:K->bool) /\
                                (f:K->A) (i:K) IN (s:A->bool)) =
                               ((i:K) IN (k:K->bool) /\
                                (g:K->A) (i:K) IN (s:A->bool)) [26];
                    (FINITE:(K->bool)->bool)
                    {(i:K) | (i:K) IN (k:K->bool) /\
                             (g:K->A) (i:K) IN
                             (dom:A->bool) DIFF {(neut:A)}} /\
                    ~({(i:K) | (i:K) IN (k:K->bool) /\
                               (g:K->A) (i:K) IN
                               (dom:A->bool) DIFF {(neut:A)}} =
                      {})
                    ==> (let (i:K) =
                             (if ?(i:K).
                                     (i:K) IN (k:K->bool) /\
                                     (g:K->A) (i:K) IN
                                     (dom:A->bool) DIFF {(neut:A)} /\
                                     (!(j:K).
                                          (j:K) <<= (i:K) /\
                                          (j:K) IN (k:K->bool) /\
                                          (g:K->A) (j:K) IN
                                          (dom:A->bool) DIFF {(neut:A)}
                                          ==> (j:K) = (i:K))
                              then @(i:K).
                                       (i:K) IN (k:K->bool) /\
                                       (g:K->A) (i:K) IN
                                       (dom:A->bool) DIFF {(neut:A)} /\
                                       (!(j:K).
                                            (j:K) <<= (i:K) /\
                                            (j:K) IN (k:K->bool) /\
                                            (g:K->A) (j:K) IN
                                            (dom:A->bool) DIFF
                                            {(neut:A)}
                                            ==> (j:K) = (i:K))
                              else @(i:K).
                                       (i:K) IN (k:K->bool) /\
                                       (g:K->A) (i:K) IN
                                       (dom:A->bool) DIFF {(neut:A)}) in
                         (op:A->A->A) ((f:K->A) (i:K))
                         ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                          (dom:A->bool)
                          (neut:A)
                          (op:A->A->A)
                          ((<<=):K->K->bool)
                          {(j:K) | (j:K) IN (k:K->bool) DELETE (i:K) /\
                                   (f:K->A) (j:K) IN
                                   (dom:A->bool) DIFF {(neut:A)}}
                         (f:K->A))) =
                        (if (T:bool)
                         then let (i:K) =
                                  (if ?(i:K).
                                          (i:K) IN (k:K->bool) /\
                                          (g:K->A) (i:K) IN
                                          (dom:A->bool) DIFF {(neut:A)} /\
                                          (!(j:K).
                                               (j:K) <<= (i:K) /\
                                               (j:K) IN (k:K->bool) /\
                                               (g:K->A) (j:K) IN
                                               (dom:A->bool) DIFF
                                               {(neut:A)}
                                               ==> (j:K) = (i:K))
                                   then @(i:K).
                                            (i:K) IN (k:K->bool) /\
                                            (g:K->A) (i:K) IN
                                            (dom:A->bool) DIFF
                                            {(neut:A)} /\
                                            (!(j:K).
                                                 (j:K) <<= (i:K) /\
                                                 (j:K) IN (k:K->bool) /\
                                                 (g:K->A) (j:K) IN
                                                 (dom:A->bool) DIFF
                                                 {(neut:A)}
                                                 ==> (j:K) = (i:K))
                                   else @(i:K).
                                            (i:K) IN (k:K->bool) /\
                                            (g:K->A) (i:K) IN
                                            (dom:A->bool) DIFF
                                            {(neut:A)}) in
                              (op:A->A->A) ((g:K->A) (i:K))
                              ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                               (dom:A->bool)
                               (neut:A)
                               (op:A->A->A)
                               ((<<=):K->K->bool)
                               {(j:K) | (j:K) IN
                                        (k:K->bool) DELETE (i:K) /\
                                        (g:K->A) (j:K) IN
                                        (dom:A->bool) DIFF {(neut:A)}}
                              (g:K->A))
                         else (neut:A)) [27]
                    proof
                      assume (FINITE:(K->bool)->bool)
                             {(i:K) | (i:K) IN (k:K->bool) /\
                                      (g:K->A) (i:K) IN
                                      (dom:A->bool) DIFF {(neut:A)}} /\
                             ~({(i:K) | (i:K) IN (k:K->bool) /\
                                        (g:K->A) (i:K) IN
                                        (dom:A->bool) DIFF {(neut:A)}} =
                               {}) [28];
                      !(i:K).
                          (if ?(i:K).
                                  (i:K) IN (k:K->bool) /\
                                  (g:K->A) (i:K) IN
                                  (dom:A->bool) DIFF {(neut:A)} /\
                                  (!(j:K).
                                       (j:K) <<= (i:K) /\
                                       (j:K) IN (k:K->bool) /\
                                       (g:K->A) (j:K) IN
                                       (dom:A->bool) DIFF {(neut:A)}
                                       ==> (j:K) = (i:K))
                           then @(i:K).
                                    (i:K) IN (k:K->bool) /\
                                    (g:K->A) (i:K) IN
                                    (dom:A->bool) DIFF {(neut:A)} /\
                                    (!(j:K).
                                         (j:K) <<= (i:K) /\
                                         (j:K) IN (k:K->bool) /\
                                         (g:K->A) (j:K) IN
                                         (dom:A->bool) DIFF {(neut:A)}
                                         ==> (j:K) = (i:K))
                           else @(i:K).
                                    (i:K) IN (k:K->bool) /\
                                    (g:K->A) (i:K) IN
                                    (dom:A->bool) DIFF {(neut:A)}) =
                          (i:K)
                          ==> (let (i:K) = (i:K) in
                               (op:A->A->A) ((f:K->A) (i:K))
                               ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                                (dom:A->bool)
                                (neut:A)
                                (op:A->A->A)
                                ((<<=):K->K->bool)
                                {(j:K) | (j:K) IN
                                         (k:K->bool) DELETE (i:K) /\
                                         (f:K->A) (j:K) IN
                                         (dom:A->bool) DIFF {(neut:A)}}
                               (f:K->A))) =
                              (op:A->A->A) ((g:K->A) (i:K))
                              ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                               (dom:A->bool)
                               (neut:A)
                               (op:A->A->A)
                               ((<<=):K->K->bool)
                               {(j:K) | (j:K) IN
                                        (k:K->bool) DELETE (i:K) /\
                                        (g:K->A) (j:K) IN
                                        (dom:A->bool) DIFF {(neut:A)}}
                              (g:K->A)) [29]
                      proof
                        let i be K;
                        assume (if ?(i:K).
                                       (i:K) IN (k:K->bool) /\
                                       (g:K->A) (i:K) IN
                                       (dom:A->bool) DIFF {(neut:A)} /\
                                       (!(j:K).
                                            (j:K) <<= (i:K) /\
                                            (j:K) IN (k:K->bool) /\
                                            (g:K->A) (j:K) IN
                                            (dom:A->bool) DIFF
                                            {(neut:A)}
                                            ==> (j:K) = (i:K))
                                then @(i:K).
                                         (i:K) IN (k:K->bool) /\
                                         (g:K->A) (i:K) IN
                                         (dom:A->bool) DIFF {(neut:A)} /\
                                         (!(j:K).
                                              (j:K) <<= (i:K) /\
                                              (j:K) IN (k:K->bool) /\
                                              (g:K->A) (j:K) IN
                                              (dom:A->bool) DIFF
                                              {(neut:A)}
                                              ==> (j:K) = (i:K))
                                else @(i:K).
                                         (i:K) IN (k:K->bool) /\
                                         (g:K->A) (i:K) IN
                                         (dom:A->bool) DIFF {(neut:A)}) =
                               (i:K) [30];
                        (if ?(i:K).
                                (i:K) IN (k:K->bool) /\
                                (g:K->A) (i:K) IN
                                (dom:A->bool) DIFF {(neut:A)} /\
                                (!(j:K).
                                     (j:K) <<= (i:K) /\
                                     (j:K) IN (k:K->bool) /\
                                     (g:K->A) (j:K) IN
                                     (dom:A->bool) DIFF {(neut:A)}
                                     ==> (j:K) = (i:K))
                         then @(i:K).
                                  (i:K) IN (k:K->bool) /\
                                  (g:K->A) (i:K) IN
                                  (dom:A->bool) DIFF {(neut:A)} /\
                                  (!(j:K).
                                       (j:K) <<= (i:K) /\
                                       (j:K) IN (k:K->bool) /\
                                       (g:K->A) (j:K) IN
                                       (dom:A->bool) DIFF {(neut:A)}
                                       ==> (j:K) = (i:K))
                         else @(i:K).
                                  (i:K) IN (k:K->bool) /\
                                  (g:K->A) (i:K) IN
                                  (dom:A->bool) DIFF {(neut:A)}) =
                        (i:K)
                        ==> (FINITE:(K->bool)->bool)
                            {(i:K) | (i:K) IN (k:K->bool) /\
                                     (g:K->A) (i:K) IN
                                     (dom:A->bool) DIFF {(neut:A)}} /\
                            (?(x:K).
                                 (x:K) IN (k:K->bool) /\
                                 (g:K->A) (x:K) IN
                                 (dom:A->bool) DIFF {(neut:A)})
                        ==> (!(s:A->bool) (i:K).
                                 ((i:K) IN (k:K->bool) /\
                                  (f:K->A) (i:K) IN (s:A->bool)) =
                                 ((i:K) IN (k:K->bool) /\
                                  (g:K->A) (i:K) IN (s:A->bool)))
                        ==> (?(x:K). (x:K) IN (k:K->bool))
                        ==> (if ?(i:K).
                                    (i:K) IN (k:K->bool) /\
                                    (g:K->A) (i:K) IN
                                    (dom:A->bool) DIFF {(neut:A)} /\
                                    (!(j:K).
                                         (j:K) <<= (i:K) /\
                                         (j:K) IN (k:K->bool) /\
                                         (g:K->A) (j:K) IN
                                         (dom:A->bool) DIFF {(neut:A)}
                                         ==> (j:K) = (i:K))
                             then @(i:K).
                                      (i:K) IN (k:K->bool) /\
                                      (g:K->A) (i:K) IN
                                      (dom:A->bool) DIFF {(neut:A)} /\
                                      (!(j:K).
                                           (j:K) <<= (i:K) /\
                                           (j:K) IN (k:K->bool) /\
                                           (g:K->A) (j:K) IN
                                           (dom:A->bool) DIFF
                                           {(neut:A)}
                                           ==> (j:K) = (i:K))
                             else @(i:K).
                                      (i:K) IN (k:K->bool) /\
                                      (g:K->A) (i:K) IN
                                      (dom:A->bool) DIFF {(neut:A)}) IN
                            (k:K->bool) [31]
                        proof
                          assume (if ?(i:K).
                                         (i:K) IN (k:K->bool) /\
                                         (g:K->A) (i:K) IN
                                         (dom:A->bool) DIFF {(neut:A)} /\
                                         (!(j:K).
                                              (j:K) <<= (i:K) /\
                                              (j:K) IN (k:K->bool) /\
                                              (g:K->A) (j:K) IN
                                              (dom:A->bool) DIFF
                                              {(neut:A)}
                                              ==> (j:K) = (i:K))
                                  then @(i:K).
                                           (i:K) IN (k:K->bool) /\
                                           (g:K->A) (i:K) IN
                                           (dom:A->bool) DIFF
                                           {(neut:A)} /\
                                           (!(j:K).
                                                (j:K) <<= (i:K) /\
                                                (j:K) IN (k:K->bool) /\
                                                (g:K->A) (j:K) IN
                                                (dom:A->bool) DIFF
                                                {(neut:A)}
                                                ==> (j:K) = (i:K))
                                  else @(i:K).
                                           (i:K) IN (k:K->bool) /\
                                           (g:K->A) (i:K) IN
                                           (dom:A->bool) DIFF
                                           {(neut:A)}) =
                                 (i:K) [32];
                          assume (FINITE:(K->bool)->bool)
                                 {(i:K) | (i:K) IN (k:K->bool) /\
                                          (g:K->A) (i:K) IN
                                          (dom:A->bool) DIFF {(neut:A)}} /\
                                 (?(x:K).
                                      (x:K) IN (k:K->bool) /\
                                      (g:K->A) (x:K) IN
                                      (dom:A->bool) DIFF {(neut:A)}) [33];
                          assume !(s:A->bool) (i:K).
                                     ((i:K) IN (k:K->bool) /\
                                      (f:K->A) (i:K) IN (s:A->bool)) =
                                     ((i:K) IN (k:K->bool) /\
                                      (g:K->A) (i:K) IN (s:A->bool)) [34];
                          assume ?(x:K). (x:K) IN (k:K->bool) [35];
                          (?(x:K).
                               (x:K) IN (k:K->bool) /\
                               (g:K->A) (x:K) IN
                               (dom:A->bool) DIFF {(neut:A)})
                          ==> (if ?(i:K).
                                      (i:K) IN (k:K->bool) /\
                                      (g:K->A) (i:K) IN
                                      (dom:A->bool) DIFF {(neut:A)} /\
                                      (!(j:K).
                                           (j:K) <<= (i:K) /\
                                           (j:K) IN (k:K->bool) /\
                                           (g:K->A) (j:K) IN
                                           (dom:A->bool) DIFF
                                           {(neut:A)}
                                           ==> (j:K) = (i:K))
                               then @(i:K).
                                        (i:K) IN (k:K->bool) /\
                                        (g:K->A) (i:K) IN
                                        (dom:A->bool) DIFF {(neut:A)} /\
                                        (!(j:K).
                                             (j:K) <<= (i:K) /\
                                             (j:K) IN (k:K->bool) /\
                                             (g:K->A) (j:K) IN
                                             (dom:A->bool) DIFF
                                             {(neut:A)}
                                             ==> (j:K) = (i:K))
                               else @(i:K).
                                        (i:K) IN (k:K->bool) /\
                                        (g:K->A) (i:K) IN
                                        (dom:A->bool) DIFF {(neut:A)}) IN
                              (k:K->bool) [36]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),19,18,17,16,35,34,32;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC CONJUNCT2)),19,18,17,16,35,34,33,32,36;
                        (if ?(i:K).
                                (i:K) IN (k:K->bool) /\
                                (g:K->A) (i:K) IN
                                (dom:A->bool) DIFF {(neut:A)} /\
                                (!(j:K).
                                     (j:K) <<= (i:K) /\
                                     (j:K) IN (k:K->bool) /\
                                     (g:K->A) (j:K) IN
                                     (dom:A->bool) DIFF {(neut:A)}
                                     ==> (j:K) = (i:K))
                         then @(i:K).
                                  (i:K) IN (k:K->bool) /\
                                  (g:K->A) (i:K) IN
                                  (dom:A->bool) DIFF {(neut:A)} /\
                                  (!(j:K).
                                       (j:K) <<= (i:K) /\
                                       (j:K) IN (k:K->bool) /\
                                       (g:K->A) (j:K) IN
                                       (dom:A->bool) DIFF {(neut:A)}
                                       ==> (j:K) = (i:K))
                         else @(i:K).
                                  (i:K) IN (k:K->bool) /\
                                  (g:K->A) (i:K) IN
                                  (dom:A->bool) DIFF {(neut:A)}) IN
                        (k:K->bool) [37]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM])),19,18,17,16,23,26,28,30,31;
                        (i:K) IN (k:K->bool) [38]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "i"),19,18,17,16,23,26,28,30,37;
                        (i:K) IN (k:K->bool)
                        ==> (op:A->A->A) ((f:K->A) (i:K))
                            ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                             (dom:A->bool)
                             (neut:A)
                             (op:A->A->A)
                             ((<<=):K->K->bool)
                             {(j:K) | (j:K) IN (k:K->bool) DELETE (i:K) /\
                                      (f:K->A) (j:K) IN
                                      (dom:A->bool) DIFF {(neut:A)}}
                            (f:K->A)) =
                            (op:A->A->A) ((g:K->A) (i:K))
                            ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                             (dom:A->bool)
                             (neut:A)
                             (op:A->A->A)
                             ((<<=):K->K->bool)
                             {(j:K) | (j:K) IN (k:K->bool) DELETE (i:K) /\
                                      (g:K->A) (j:K) IN
                                      (dom:A->bool) DIFF {(neut:A)}}
                            (g:K->A)) [39]
                        proof
                          assume (i:K) IN (k:K->bool) [40];
                          (f:K->A) (i:K) = (g:K->A) (i:K) [41]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),19,18,17,16,23,26,28,30,40;
                          {(j:K) | (j:K) IN (k:K->bool) /\
                                   (g:K->A) (j:K) IN
                                   (dom:A->bool) DIFF {(neut:A)}} DELETE
                          (i:K) PSUBSET
                          (k:K->bool) /\
                          (FINITE:(K->bool)->bool) (k:K->bool) [42]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),18,16,23,26,28,30,40;
                          (CARD:(K->bool)->num)
                          ({(j:K) | (j:K) IN (k:K->bool) /\
                                    (g:K->A) (j:K) IN
                                    (dom:A->bool) DIFF {(neut:A)}} DELETE
                           (i:K)) <
                          (CARD:(K->bool)->num) (k:K->bool) [43]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_PSUBSET),18,16,23,26,28,30,40,42;
                          (CARD:(K->bool)->num)
                          ({(j:K) | (j:K) IN (k:K->bool) /\
                                    (g:K->A) (j:K) IN
                                    (dom:A->bool) DIFF {(neut:A)}} DELETE
                           (i:K)) <
                          (n:num) [44]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th])),18,17,16,23,26,28,30,40,43;
                          ?(m:num).
                              (m:num) < (n:num) /\
                              (CARD:(K->bool)->num)
                              ({(j:K) | (j:K) IN (k:K->bool) /\
                                        (g:K->A) (j:K) IN
                                        (dom:A->bool) DIFF {(neut:A)}} DELETE
                               (i:K)) =
                              (m:num) [45]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ONCE_REWRITE_RULE [CONJ_SYM] UNWIND_THM1]),18,17,16,23,26,28,30,40,44;
                          ?(m:num).
                              (m:num) < (n:num) /\
                              (FINITE:(K->bool)->bool)
                              ({(j:K) | (j:K) IN (k:K->bool) /\
                                        (g:K->A) (j:K) IN
                                        (dom:A->bool) DIFF {(neut:A)}} DELETE
                               (i:K)) /\
                              (CARD:(K->bool)->num)
                              ({(j:K) | (j:K) IN (k:K->bool) /\
                                        (g:K->A) (j:K) IN
                                        (dom:A->bool) DIFF {(neut:A)}} DELETE
                               (i:K)) =
                              (m:num) /\
                              (!(i':K).
                                   (i':K) IN
                                   {(j:K) | (j:K) IN (k:K->bool) /\
                                            (g:K->A) (j:K) IN
                                            (dom:A->bool) DIFF
                                            {(neut:A)}} DELETE
                                   (i:K)
                                   ==> (f:K->A) (i':K) =
                                       (g:K->A) (i':K)) [46]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_DELETE; FINITE_RESTRICT; IN_DELETE; IN_ELIM_THM]),18,17,16,23,26,28,30,40,45;
                          (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                          (dom:A->bool)
                          (neut:A)
                          (op:A->A->A)
                          ((<<=):K->K->bool)
                          ({(j:K) | (j:K) IN (k:K->bool) /\
                                    (g:K->A) (j:K) IN
                                    (dom:A->bool) DIFF {(neut:A)}} DELETE
                           (i:K))
                          (f:K->A) =
                          (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                          (dom:A->bool)
                          (neut:A)
                          (op:A->A->A)
                          ((<<=):K->K->bool)
                          ({(j:K) | (j:K) IN (k:K->bool) /\
                                    (g:K->A) (j:K) IN
                                    (dom:A->bool) DIFF {(neut:A)}} DELETE
                           (i:K))
                          (g:K->A) [47]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),19,18,17,16,23,26,28,30,40,46;
                          (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                          (dom:A->bool)
                          (neut:A)
                          (op:A->A->A)
                          ((<<=):K->K->bool)
                          {(j:K) | (j:K) IN (k:K->bool) DELETE (i:K) /\
                                   (f:K->A) (j:K) IN
                                   (dom:A->bool) DIFF {(neut:A)}}
                          (f:K->A) =
                          (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                          (dom:A->bool)
                          (neut:A)
                          (op:A->A->A)
                          ((<<=):K->K->bool)
                          {(j:K) | (j:K) IN (k:K->bool) DELETE (i:K) /\
                                   (g:K->A) (j:K) IN
                                   (dom:A->bool) DIFF {(neut:A)}}
                          (g:K->A) [48]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [SET_RULE
     (parse_term
        "{j | j IN s DELETE i /\\ P j} = {j | j IN s /\\ P j} DELETE i")]),19,18,17,16,23,26,28,30,40,47;
                          (op:A->A->A) ((f:K->A) (i:K))
                          ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                           (dom:A->bool)
                           (neut:A)
                           (op:A->A->A)
                           ((<<=):K->K->bool)
                           {(j:K) | (j:K) IN (k:K->bool) DELETE (i:K) /\
                                    (f:K->A) (j:K) IN
                                    (dom:A->bool) DIFF {(neut:A)}}
                          (f:K->A)) =
                          (op:A->A->A) ((g:K->A) (i:K))
                          ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                           (dom:A->bool)
                           (neut:A)
                           (op:A->A->A)
                           ((<<=):K->K->bool)
                           {(j:K) | (j:K) IN (k:K->bool) DELETE (i:K) /\
                                    (g:K->A) (j:K) IN
                                    (dom:A->bool) DIFF {(neut:A)}}
                          (g:K->A)) [49]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (BINOP_TAC),19,18,17,16,23,26,28,30,40,41,48;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),19,18,17,16,23,26,28,30,40,49;
                        (op:A->A->A) ((f:K->A) (i:K))
                        ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                         (dom:A->bool)
                         (neut:A)
                         (op:A->A->A)
                         ((<<=):K->K->bool)
                         {(j:K) | (j:K) IN (k:K->bool) DELETE (i:K) /\
                                  (f:K->A) (j:K) IN
                                  (dom:A->bool) DIFF {(neut:A)}}
                        (f:K->A)) =
                        (op:A->A->A) ((g:K->A) (i:K))
                        ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                         (dom:A->bool)
                         (neut:A)
                         (op:A->A->A)
                         ((<<=):K->K->bool)
                         {(j:K) | (j:K) IN (k:K->bool) DELETE (i:K) /\
                                  (g:K->A) (j:K) IN
                                  (dom:A->bool) DIFF {(neut:A)}}
                        (g:K->A)) [50]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(i:K) IN k") ASSUME_TAC),19,18,17,16,23,26,28,30,38,39;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (TOP_DEPTH_CONV let_CONV)),19,18,17,16,23,26,28,30,50;
                      (let (i:K) =
                           (if ?(i:K).
                                   (i:K) IN (k:K->bool) /\
                                   (g:K->A) (i:K) IN
                                   (dom:A->bool) DIFF {(neut:A)} /\
                                   (!(j:K).
                                        (j:K) <<= (i:K) /\
                                        (j:K) IN (k:K->bool) /\
                                        (g:K->A) (j:K) IN
                                        (dom:A->bool) DIFF {(neut:A)}
                                        ==> (j:K) = (i:K))
                            then @(i:K).
                                     (i:K) IN (k:K->bool) /\
                                     (g:K->A) (i:K) IN
                                     (dom:A->bool) DIFF {(neut:A)} /\
                                     (!(j:K).
                                          (j:K) <<= (i:K) /\
                                          (j:K) IN (k:K->bool) /\
                                          (g:K->A) (j:K) IN
                                          (dom:A->bool) DIFF {(neut:A)}
                                          ==> (j:K) = (i:K))
                            else @(i:K).
                                     (i:K) IN (k:K->bool) /\
                                     (g:K->A) (i:K) IN
                                     (dom:A->bool) DIFF {(neut:A)}) in
                       (op:A->A->A) ((f:K->A) (i:K))
                       ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                        (dom:A->bool)
                        (neut:A)
                        (op:A->A->A)
                        ((<<=):K->K->bool)
                        {(j:K) | (j:K) IN (k:K->bool) DELETE (i:K) /\
                                 (f:K->A) (j:K) IN
                                 (dom:A->bool) DIFF {(neut:A)}}
                       (f:K->A))) =
                      (let (i:K) =
                           (if ?(i:K).
                                   (i:K) IN (k:K->bool) /\
                                   (g:K->A) (i:K) IN
                                   (dom:A->bool) DIFF {(neut:A)} /\
                                   (!(j:K).
                                        (j:K) <<= (i:K) /\
                                        (j:K) IN (k:K->bool) /\
                                        (g:K->A) (j:K) IN
                                        (dom:A->bool) DIFF {(neut:A)}
                                        ==> (j:K) = (i:K))
                            then @(i:K).
                                     (i:K) IN (k:K->bool) /\
                                     (g:K->A) (i:K) IN
                                     (dom:A->bool) DIFF {(neut:A)} /\
                                     (!(j:K).
                                          (j:K) <<= (i:K) /\
                                          (j:K) IN (k:K->bool) /\
                                          (g:K->A) (j:K) IN
                                          (dom:A->bool) DIFF {(neut:A)}
                                          ==> (j:K) = (i:K))
                            else @(i:K).
                                     (i:K) IN (k:K->bool) /\
                                     (g:K->A) (i:K) IN
                                     (dom:A->bool) DIFF {(neut:A)}) in
                       (op:A->A->A) ((g:K->A) (i:K))
                       ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                        (dom:A->bool)
                        (neut:A)
                        (op:A->A->A)
                        ((<<=):K->K->bool)
                        {(j:K) | (j:K) IN (k:K->bool) DELETE (i:K) /\
                                 (g:K->A) (j:K) IN
                                 (dom:A->bool) DIFF {(neut:A)}}
                       (g:K->A))) [51]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (LET_TAC),19,18,17,16,23,26,28,29;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),19,18,17,16,23,26,28,51;
                    ~((FINITE:(K->bool)->bool)
                      {(i:K) | (i:K) IN (k:K->bool) /\
                               (g:K->A) (i:K) IN
                               (dom:A->bool) DIFF {(neut:A)}} /\
                      ~({(i:K) | (i:K) IN (k:K->bool) /\
                                 (g:K->A) (i:K) IN
                                 (dom:A->bool) DIFF {(neut:A)}} =
                        {}))
                    ==> (neut:A) =
                        (if (F:bool)
                         then let (i:K) =
                                  (if ?(i:K).
                                          (i:K) IN (k:K->bool) /\
                                          (g:K->A) (i:K) IN
                                          (dom:A->bool) DIFF {(neut:A)} /\
                                          (!(j:K).
                                               (j:K) <<= (i:K) /\
                                               (j:K) IN (k:K->bool) /\
                                               (g:K->A) (j:K) IN
                                               (dom:A->bool) DIFF
                                               {(neut:A)}
                                               ==> (j:K) = (i:K))
                                   then @(i:K).
                                            (i:K) IN (k:K->bool) /\
                                            (g:K->A) (i:K) IN
                                            (dom:A->bool) DIFF
                                            {(neut:A)} /\
                                            (!(j:K).
                                                 (j:K) <<= (i:K) /\
                                                 (j:K) IN (k:K->bool) /\
                                                 (g:K->A) (j:K) IN
                                                 (dom:A->bool) DIFF
                                                 {(neut:A)}
                                                 ==> (j:K) = (i:K))
                                   else @(i:K).
                                            (i:K) IN (k:K->bool) /\
                                            (g:K->A) (i:K) IN
                                            (dom:A->bool) DIFF
                                            {(neut:A)}) in
                              (op:A->A->A) ((g:K->A) (i:K))
                              ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                               (dom:A->bool)
                               (neut:A)
                               (op:A->A->A)
                               ((<<=):K->K->bool)
                               {(j:K) | (j:K) IN
                                        (k:K->bool) DELETE (i:K) /\
                                        (g:K->A) (j:K) IN
                                        (dom:A->bool) DIFF {(neut:A)}}
                              (g:K->A))
                         else (neut:A)) [52]
                    proof
                      assume ~((FINITE:(K->bool)->bool)
                               {(i:K) | (i:K) IN (k:K->bool) /\
                                        (g:K->A) (i:K) IN
                                        (dom:A->bool) DIFF {(neut:A)}} /\
                               ~({(i:K) | (i:K) IN (k:K->bool) /\
                                          (g:K->A) (i:K) IN
                                          (dom:A->bool) DIFF {(neut:A)}} =
                                 {})) [53];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),19,18,17,16,23,26,53;
                    (if (FINITE:(K->bool)->bool)
                        {(i:K) | (i:K) IN (k:K->bool) /\
                                 (g:K->A) (i:K) IN
                                 (dom:A->bool) DIFF {(neut:A)}} /\
                        ~({(i:K) | (i:K) IN (k:K->bool) /\
                                   (g:K->A) (i:K) IN
                                   (dom:A->bool) DIFF {(neut:A)}} =
                          {})
                     then let (i:K) =
                              (if ?(i:K).
                                      (i:K) IN (k:K->bool) /\
                                      (g:K->A) (i:K) IN
                                      (dom:A->bool) DIFF {(neut:A)} /\
                                      (!(j:K).
                                           (j:K) <<= (i:K) /\
                                           (j:K) IN (k:K->bool) /\
                                           (g:K->A) (j:K) IN
                                           (dom:A->bool) DIFF
                                           {(neut:A)}
                                           ==> (j:K) = (i:K))
                               then @(i:K).
                                        (i:K) IN (k:K->bool) /\
                                        (g:K->A) (i:K) IN
                                        (dom:A->bool) DIFF {(neut:A)} /\
                                        (!(j:K).
                                             (j:K) <<= (i:K) /\
                                             (j:K) IN (k:K->bool) /\
                                             (g:K->A) (j:K) IN
                                             (dom:A->bool) DIFF
                                             {(neut:A)}
                                             ==> (j:K) = (i:K))
                               else @(i:K).
                                        (i:K) IN (k:K->bool) /\
                                        (g:K->A) (i:K) IN
                                        (dom:A->bool) DIFF {(neut:A)}) in
                          (op:A->A->A) ((f:K->A) (i:K))
                          ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                           (dom:A->bool)
                           (neut:A)
                           (op:A->A->A)
                           ((<<=):K->K->bool)
                           {(j:K) | (j:K) IN (k:K->bool) DELETE (i:K) /\
                                    (f:K->A) (j:K) IN
                                    (dom:A->bool) DIFF {(neut:A)}}
                          (f:K->A))
                     else (neut:A)) =
                    (if (FINITE:(K->bool)->bool)
                        {(i:K) | (i:K) IN (k:K->bool) /\
                                 (g:K->A) (i:K) IN
                                 (dom:A->bool) DIFF {(neut:A)}} /\
                        ~({(i:K) | (i:K) IN (k:K->bool) /\
                                   (g:K->A) (i:K) IN
                                   (dom:A->bool) DIFF {(neut:A)}} =
                          {})
                     then let (i:K) =
                              (if ?(i:K).
                                      (i:K) IN (k:K->bool) /\
                                      (g:K->A) (i:K) IN
                                      (dom:A->bool) DIFF {(neut:A)} /\
                                      (!(j:K).
                                           (j:K) <<= (i:K) /\
                                           (j:K) IN (k:K->bool) /\
                                           (g:K->A) (j:K) IN
                                           (dom:A->bool) DIFF
                                           {(neut:A)}
                                           ==> (j:K) = (i:K))
                               then @(i:K).
                                        (i:K) IN (k:K->bool) /\
                                        (g:K->A) (i:K) IN
                                        (dom:A->bool) DIFF {(neut:A)} /\
                                        (!(j:K).
                                             (j:K) <<= (i:K) /\
                                             (j:K) IN (k:K->bool) /\
                                             (g:K->A) (j:K) IN
                                             (dom:A->bool) DIFF
                                             {(neut:A)}
                                             ==> (j:K) = (i:K))
                               else @(i:K).
                                        (i:K) IN (k:K->bool) /\
                                        (g:K->A) (i:K) IN
                                        (dom:A->bool) DIFF {(neut:A)}) in
                          (op:A->A->A) ((g:K->A) (i:K))
                          ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                           (dom:A->bool)
                           (neut:A)
                           (op:A->A->A)
                           ((<<=):K->K->bool)
                           {(j:K) | (j:K) IN (k:K->bool) DELETE (i:K) /\
                                    (g:K->A) (j:K) IN
                                    (dom:A->bool) DIFF {(neut:A)}}
                          (g:K->A))
                     else (neut:A)) [54]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),19,18,17,16,23,26,27,52;
                    (if (FINITE:(K->bool)->bool)
                        {(i:K) | (i:K) IN (k:K->bool) /\
                                 (g:K->A) (i:K) IN
                                 (dom:A->bool) DIFF {(neut:A)}} /\
                        ~({(i:K) | (i:K) IN (k:K->bool) /\
                                   (g:K->A) (i:K) IN
                                   (dom:A->bool) DIFF {(neut:A)}} =
                          {})
                     then let (i:K) =
                              (if ?(i:K).
                                      ((i:K) IN (k:K->bool) /\
                                       (g:K->A) (i:K) IN
                                       (dom:A->bool) DIFF {(neut:A)}) /\
                                      (!(j:K).
                                           ((j:K) <<= (i:K) /\
                                            (j:K) IN (k:K->bool)) /\
                                           (f:K->A) (j:K) IN
                                           (dom:A->bool) DIFF
                                           {(neut:A)}
                                           ==> (j:K) = (i:K))
                               then @(i:K).
                                        ((i:K) IN (k:K->bool) /\
                                         (g:K->A) (i:K) IN
                                         (dom:A->bool) DIFF {(neut:A)}) /\
                                        (!(j:K).
                                             ((j:K) <<= (i:K) /\
                                              (j:K) IN (k:K->bool)) /\
                                             (f:K->A) (j:K) IN
                                             (dom:A->bool) DIFF
                                             {(neut:A)}
                                             ==> (j:K) = (i:K))
                               else @(i:K).
                                        (i:K) IN (k:K->bool) /\
                                        (g:K->A) (i:K) IN
                                        (dom:A->bool) DIFF {(neut:A)}) in
                          (op:A->A->A) ((f:K->A) (i:K))
                          ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                           (dom:A->bool)
                           (neut:A)
                           (op:A->A->A)
                           ((<<=):K->K->bool)
                           {(j:K) | (j:K) IN (k:K->bool) DELETE (i:K) /\
                                    (f:K->A) (j:K) IN
                                    (dom:A->bool) DIFF {(neut:A)}}
                          (f:K->A))
                     else (neut:A)) =
                    (if (FINITE:(K->bool)->bool)
                        {(i:K) | (i:K) IN (k:K->bool) /\
                                 (g:K->A) (i:K) IN
                                 (dom:A->bool) DIFF {(neut:A)}} /\
                        ~({(i:K) | (i:K) IN (k:K->bool) /\
                                   (g:K->A) (i:K) IN
                                   (dom:A->bool) DIFF {(neut:A)}} =
                          {})
                     then let (i:K) =
                              (if ?(i:K).
                                      ((i:K) IN (k:K->bool) /\
                                       (g:K->A) (i:K) IN
                                       (dom:A->bool) DIFF {(neut:A)}) /\
                                      (!(j:K).
                                           ((j:K) <<= (i:K) /\
                                            (j:K) IN (k:K->bool)) /\
                                           (g:K->A) (j:K) IN
                                           (dom:A->bool) DIFF
                                           {(neut:A)}
                                           ==> (j:K) = (i:K))
                               then @(i:K).
                                        ((i:K) IN (k:K->bool) /\
                                         (g:K->A) (i:K) IN
                                         (dom:A->bool) DIFF {(neut:A)}) /\
                                        (!(j:K).
                                             ((j:K) <<= (i:K) /\
                                              (j:K) IN (k:K->bool)) /\
                                             (g:K->A) (j:K) IN
                                             (dom:A->bool) DIFF
                                             {(neut:A)}
                                             ==> (j:K) = (i:K))
                               else @(i:K).
                                        (i:K) IN (k:K->bool) /\
                                        (g:K->A) (i:K) IN
                                        (dom:A->bool) DIFF {(neut:A)}) in
                          (op:A->A->A) ((g:K->A) (i:K))
                          ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                           (dom:A->bool)
                           (neut:A)
                           (op:A->A->A)
                           ((<<=):K->K->bool)
                           {(j:K) | (j:K) IN (k:K->bool) DELETE (i:K) /\
                                    (g:K->A) (j:K) IN
                                    (dom:A->bool) DIFF {(neut:A)}}
                          (g:K->A))
                     else (neut:A)) [55]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM CONJ_ASSOC]),19,18,17,16,23,26,54;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [CONJ_ASSOC]),19,18,17,16,23,26,55;
                  (if (FINITE:(K->bool)->bool)
                      {(i:K) | (i:K) IN (k:K->bool) /\
                               (f:K->A) (i:K) IN
                               (dom:A->bool) DIFF {(neut:A)}} /\
                      ~({(i:K) | (i:K) IN (k:K->bool) /\
                                 (f:K->A) (i:K) IN
                                 (dom:A->bool) DIFF {(neut:A)}} =
                        {})
                   then let (i:K) =
                            (if ?(i:K).
                                    (i:K) IN (k:K->bool) /\
                                    (f:K->A) (i:K) IN
                                    (dom:A->bool) DIFF {(neut:A)} /\
                                    (!(j:K).
                                         (j:K) <<= (i:K) /\
                                         (j:K) IN (k:K->bool) /\
                                         (f:K->A) (j:K) IN
                                         (dom:A->bool) DIFF {(neut:A)}
                                         ==> (j:K) = (i:K))
                             then @(i:K).
                                      (i:K) IN (k:K->bool) /\
                                      (f:K->A) (i:K) IN
                                      (dom:A->bool) DIFF {(neut:A)} /\
                                      (!(j:K).
                                           (j:K) <<= (i:K) /\
                                           (j:K) IN (k:K->bool) /\
                                           (f:K->A) (j:K) IN
                                           (dom:A->bool) DIFF
                                           {(neut:A)}
                                           ==> (j:K) = (i:K))
                             else @(i:K).
                                      (i:K) IN (k:K->bool) /\
                                      (f:K->A) (i:K) IN
                                      (dom:A->bool) DIFF {(neut:A)}) in
                        (op:A->A->A) ((f:K->A) (i:K))
                        ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                         (dom:A->bool)
                         (neut:A)
                         (op:A->A->A)
                         ((<<=):K->K->bool)
                         {(j:K) | (j:K) IN (k:K->bool) DELETE (i:K) /\
                                  (f:K->A) (j:K) IN
                                  (dom:A->bool) DIFF {(neut:A)}}
                        (f:K->A))
                   else (neut:A)) =
                  (if (FINITE:(K->bool)->bool)
                      {(i:K) | (i:K) IN (k:K->bool) /\
                               (g:K->A) (i:K) IN
                               (dom:A->bool) DIFF {(neut:A)}} /\
                      ~({(i:K) | (i:K) IN (k:K->bool) /\
                                 (g:K->A) (i:K) IN
                                 (dom:A->bool) DIFF {(neut:A)}} =
                        {})
                   then let (i:K) =
                            (if ?(i:K).
                                    (i:K) IN (k:K->bool) /\
                                    (g:K->A) (i:K) IN
                                    (dom:A->bool) DIFF {(neut:A)} /\
                                    (!(j:K).
                                         (j:K) <<= (i:K) /\
                                         (j:K) IN (k:K->bool) /\
                                         (g:K->A) (j:K) IN
                                         (dom:A->bool) DIFF {(neut:A)}
                                         ==> (j:K) = (i:K))
                             then @(i:K).
                                      (i:K) IN (k:K->bool) /\
                                      (g:K->A) (i:K) IN
                                      (dom:A->bool) DIFF {(neut:A)} /\
                                      (!(j:K).
                                           (j:K) <<= (i:K) /\
                                           (j:K) IN (k:K->bool) /\
                                           (g:K->A) (j:K) IN
                                           (dom:A->bool) DIFF
                                           {(neut:A)}
                                           ==> (j:K) = (i:K))
                             else @(i:K).
                                      (i:K) IN (k:K->bool) /\
                                      (g:K->A) (i:K) IN
                                      (dom:A->bool) DIFF {(neut:A)}) in
                        (op:A->A->A) ((g:K->A) (i:K))
                        ((iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                         (dom:A->bool)
                         (neut:A)
                         (op:A->A->A)
                         ((<<=):K->K->bool)
                         {(j:K) | (j:K) IN (k:K->bool) DELETE (i:K) /\
                                  (g:K->A) (j:K) IN
                                  (dom:A->bool) DIFF {(neut:A)}}
                        (g:K->A))
                   else (neut:A)) [56] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!s i. i IN k /\\ (f:K->A) i IN s <=> i IN k /\\ g i IN s")
  ASSUME_TAC),19,18,17,16,23,24,25;
                  (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                  (dom:A->bool)
                  (neut:A)
                  (op:A->A->A)
                  ((<<=):K->K->bool)
                  (k:K->bool)
                  (f:K->A) =
                  (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
                  (dom:A->bool)
                  (neut:A)
                  (op:A->A->A)
                  ((<<=):K->K->bool)
                  (k:K->bool)
                  (g:K->A) [57]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [iterato]),19,18,17,16,23,56;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ITERATO_CLAUSES_EXISTS]),19,18,17,16,23,57;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "k:K->bool = {}")),19,18,17,16,20,22;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (RULE_ASSUM_TAC
  (REWRITE_RULE [IMP_IMP; RIGHT_IMP_FORALL_THM; GSYM CONJ_ASSOC])),9,14,13,12,15;
          qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),9,11;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "k:K->bool")),9,10;
      qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),8;
      !(n:num) (k:K->bool).
          ((FINITE:(K->bool)->bool) (k:K->bool) /\
           (CARD:(K->bool)->num) (k:K->bool) = (n:num)) /\
          (!(i:K).
               (i:K) IN (k:K->bool) ==> (f:K->A) (i:K) = (g:K->A) (i:K))
          ==> (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
              (dom:A->bool)
              (neut:A)
              (op:A->A->A)
              ((<<=):K->K->bool)
              (k:K->bool)
              (f:K->A) =
              (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
              (dom:A->bool)
              (neut:A)
              (op:A->A->A)
              ((<<=):K->K->bool)
              (k:K->bool)
              (g:K->A) [58]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC num_WF),7;
      !(n:num) (k:K->bool).
          (FINITE:(K->bool)->bool) (k:K->bool) /\
          (CARD:(K->bool)->num) (k:K->bool) = (n:num)
          ==> (!(i:K).
                   (i:K) IN (k:K->bool)
                   ==> (f:K->A) (i:K) = (g:K->A) (i:K))
          ==> (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
              (dom:A->bool)
              (neut:A)
              (op:A->A->A)
              ((<<=):K->K->bool)
              (k:K->bool)
              (f:K->A) =
              (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
              (dom:A->bool)
              (neut:A)
              (op:A->A->A)
              ((<<=):K->K->bool)
              (k:K->bool)
              (g:K->A) [59]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_IMP]),58;
      !(k:K->bool).
          (FINITE:(K->bool)->bool) (k:K->bool)
          ==> (!(i:K).
                   (i:K) IN (k:K->bool)
                   ==> (f:K->A) (i:K) = (g:K->A) (i:K))
          ==> (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
              (dom:A->bool)
              (neut:A)
              (op:A->A->A)
              ((<<=):K->K->bool)
              (k:K->bool)
              (f:K->A) =
              (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
              (dom:A->bool)
              (neut:A)
              (op:A->A->A)
              ((<<=):K->K->bool)
              (k:K->bool)
              (g:K->A) [60]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (MESON []
     (parse_term
        "(!n k. FINITE k /\\ CARD k = n ==> P k) ==> (!k. FINITE k ==> P k)"))),59;
      (FINITE:(K->bool)->bool)
      {(i:K) | (i:K) IN (k:K->bool) /\
               (g:K->A) (i:K) IN (dom:A->bool) DIFF {(neut:A)}}
      ==> (!(i:K).
               (i:K) IN
               {(i:K) | (i:K) IN (k:K->bool) /\
                        (g:K->A) (i:K) IN (dom:A->bool) DIFF {(neut:A)}}
               ==> (f:K->A) (i:K) = (g:K->A) (i:K))
      ==> (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
          (dom:A->bool)
          (neut:A)
          (op:A->A->A)
          ((<<=):K->K->bool)
          {(i:K) | (i:K) IN (k:K->bool) /\
                   (g:K->A) (i:K) IN (dom:A->bool) DIFF {(neut:A)}}
          (f:K->A) =
          (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
          (dom:A->bool)
          (neut:A)
          (op:A->A->A)
          ((<<=):K->K->bool)
          {(i:K) | (i:K) IN (k:K->bool) /\
                   (g:K->A) (i:K) IN (dom:A->bool) DIFF {(neut:A)}}
          (g:K->A) [61] by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC
  ((parse_term "{i | i IN k /\\ (g:K->A) i IN dom DIFF {neut}}"),
    (parse_term "k:K->bool"))),3,60;
      (!(i:K).
           (i:K) IN
           {(i:K) | (i:K) IN (k:K->bool) /\
                    (g:K->A) (i:K) IN (dom:A->bool) DIFF {(neut:A)}}
           ==> (f:K->A) (i:K) = (g:K->A) (i:K))
      ==> (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
          (dom:A->bool)
          (neut:A)
          (op:A->A->A)
          ((<<=):K->K->bool)
          {(i:K) | (i:K) IN (k:K->bool) /\
                   (g:K->A) (i:K) IN (dom:A->bool) DIFF {(neut:A)}}
          (f:K->A) =
          (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
          (dom:A->bool)
          (neut:A)
          (op:A->A->A)
          ((<<=):K->K->bool)
          {(i:K) | (i:K) IN (k:K->bool) /\
                   (g:K->A) (i:K) IN (dom:A->bool) DIFF {(neut:A)}}
          (g:K->A) [62]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC
  (parse_term "FINITE {i | i IN k /\\ (g:K->A) i IN dom DIFF {neut}}")),3,5,61;
      (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
      (dom:A->bool)
      (neut:A)
      (op:A->A->A)
      ((<<=):K->K->bool)
      {(i:K) | (i:K) IN (k:K->bool) /\
               (g:K->A) (i:K) IN (dom:A->bool) DIFF {(neut:A)}}
      (f:K->A) =
      (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
      (dom:A->bool)
      (neut:A)
      (op:A->A->A)
      ((<<=):K->K->bool)
      {(i:K) | (i:K) IN (k:K->bool) /\
               (g:K->A) (i:K) IN (dom:A->bool) DIFF {(neut:A)}}
      (g:K->A) [63] by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!i. i IN {i | i IN k /\\ (g:K->A) i IN dom DIFF {neut}} ==> f i = g i")
  MP_TAC),3,5,6,62;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,5,63;
    ~(FINITE:(K->bool)->bool)
     {(i:K) | (i:K) IN (k:K->bool) /\
              (g:K->A) (i:K) IN (dom:A->bool) DIFF {(neut:A)}}
    ==> (neut:A) =
        (if (F:bool)
         then (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
              (dom:A->bool)
              (neut:A)
              (op:A->A->A)
              ((<<=):K->K->bool)
              {(i:K) | (i:K) IN (k:K->bool) /\
                       (g:K->A) (i:K) IN (dom:A->bool) DIFF {(neut:A)}}
              (g:K->A)
         else (neut:A)) [64]
    proof
      assume ~(FINITE:(K->bool)->bool)
              {(i:K) | (i:K) IN (k:K->bool) /\
                       (g:K->A) (i:K) IN (dom:A->bool) DIFF {(neut:A)}} [65];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),3,65;
    (if (FINITE:(K->bool)->bool)
        {(i:K) | (i:K) IN (k:K->bool) /\
                 (g:K->A) (i:K) IN (dom:A->bool) DIFF {(neut:A)}}
     then (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
          (dom:A->bool)
          (neut:A)
          (op:A->A->A)
          ((<<=):K->K->bool)
          {(i:K) | (i:K) IN (k:K->bool) /\
                   (g:K->A) (i:K) IN (dom:A->bool) DIFF {(neut:A)}}
          (f:K->A)
     else (neut:A)) =
    (if (FINITE:(K->bool)->bool)
        {(i:K) | (i:K) IN (k:K->bool) /\
                 (g:K->A) (i:K) IN (dom:A->bool) DIFF {(neut:A)}}
     then (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
          (dom:A->bool)
          (neut:A)
          (op:A->A->A)
          ((<<=):K->K->bool)
          {(i:K) | (i:K) IN (k:K->bool) /\
                   (g:K->A) (i:K) IN (dom:A->bool) DIFF {(neut:A)}}
          (g:K->A)
     else (neut:A)) [66]
      by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),3,4,64;
    (if (FINITE:(K->bool)->bool)
        {(i:K) | ~((i:K) IN (k:K->bool)
                   ==> ~((g:K->A) (i:K) IN
                         (dom:A->bool) DIFF {(neut:A)}))}
     then (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
          (dom:A->bool)
          (neut:A)
          (op:A->A->A)
          ((<<=):K->K->bool)
          {(i:K) | ~((i:K) IN (k:K->bool)
                     ==> ~((g:K->A) (i:K) IN
                           (dom:A->bool) DIFF {(neut:A)}))}
          (f:K->A)
     else (neut:A)) =
    (if (FINITE:(K->bool)->bool)
        {(i:K) | ~((i:K) IN (k:K->bool)
                   ==> ~((g:K->A) (i:K) IN
                         (dom:A->bool) DIFF {(neut:A)}))}
     then (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
          (dom:A->bool)
          (neut:A)
          (op:A->A->A)
          ((<<=):K->K->bool)
          {(i:K) | ~((i:K) IN (k:K->bool)
                     ==> ~((g:K->A) (i:K) IN
                           (dom:A->bool) DIFF {(neut:A)}))}
          (g:K->A)
     else (neut:A)) [67]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NOT_IMP]),3,66;
    (if (FINITE:(K->bool)->bool)
        {(i:K) | (i:K) IN (k:K->bool) /\
                 (f:K->A) (i:K) IN (dom:A->bool) DIFF {(neut:A)}}
     then (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
          (dom:A->bool)
          (neut:A)
          (op:A->A->A)
          ((<<=):K->K->bool)
          {(i:K) | (i:K) IN (k:K->bool) /\
                   (f:K->A) (i:K) IN (dom:A->bool) DIFF {(neut:A)}}
          (f:K->A)
     else (neut:A)) =
    (if (FINITE:(K->bool)->bool)
        {(i:K) | (i:K) IN (k:K->bool) /\
                 (g:K->A) (i:K) IN (dom:A->bool) DIFF {(neut:A)}}
     then (iterato:(A->bool)->A->(A->A->A)->(K->K->bool)->(K->bool)->(K->A)->A)
          (dom:A->bool)
          (neut:A)
          (op:A->A->A)
          ((<<=):K->K->bool)
          {(i:K) | (i:K) IN (k:K->bool) /\
                   (g:K->A) (i:K) IN (dom:A->bool) DIFF {(neut:A)}}
          (g:K->A)
     else (neut:A)) [68]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [TAUT (parse_term "p /\\ q <=> ~(p ==> ~q)")]),3,67;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [ITERATO_EXPAND_CASES]),3,68;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let ITERATO_INDUCT = Miz3_inline.prove
 (`!dom neut op (<<=) k (f:K->A) P.
        P neut /\
        (!i x. i IN k /\ f i IN dom /\ ~(f i = neut) /\ P x ==> P (op (f i) x))
        ==> P(iterato dom neut op (<<=) k f)`,
  ("@binding:iterate.ml:1078:4:ITERATO_INDUCT:0", {miz|!(dom:A->bool) neut op (v:K->K->bool) k f P. (P neut /\
(forall i x.
     i IN k /\ f i IN dom /\ ~(f i = neut) /\ P x ==> P (op (f i) x))
==> P (iterato dom neut op v k f))
proof
  let dom be A->bool;
  let neut be A;
  let op be A->A->A;
  let <<= be K->K->bool;
  let k be K->bool;
  let f be K->A;
  let P be A->bool;
  P neut /\
  (forall i x.
       i IN {j | j IN k /\ f j IN dom DIFF {neut}} /\ P x
       ==> P (op (f i) x))
  ==> P (iterato dom neut op (<<=) k f) [sufficient]
  proof
    P neut /\
    (forall i x.
         i IN {j | j IN k /\ f j IN dom DIFF {neut}} /\ P x
         ==> P (op (f i) x))
    ==> P
        (if FINITE {i | i IN k /\ f i IN dom DIFF {neut}}
         then iterato dom neut op (<<=)
              {i | i IN k /\ f i IN dom DIFF {neut}}
              f
         else neut) [sufficient2]
    proof
      P neut /\
      (forall i x.
           i IN {j | j IN k /\ f j IN dom DIFF {neut}} /\ P x
           ==> P (op (f i) x))
      ==> (if FINITE {i | i IN k /\ f i IN dom DIFF {neut}}
           then P
                (iterato dom neut op (<<=)
                 {i | i IN k /\ f i IN dom DIFF {neut}}
                f)
           else P neut) [sufficient3]
      proof
        P neut /\
        (forall i x.
             i IN {j | j IN k /\ f j IN dom DIFF {neut}} /\ P x
             ==> P (op (f i) x))
        ==> (if FINITE {i | i IN k /\ f i IN dom DIFF {neut}}
             then P
                  (iterato dom neut op (<<=)
                   {i | i IN k /\ f i IN dom DIFF {neut}}
                  f)
             else true) [sufficient4]
        proof
          P neut
          ==> FINITE {i | i IN k /\ f i IN dom DIFF {neut}}
          ==> (forall i x.
                   i IN {j | j IN k /\ f j IN dom DIFF {neut}} /\ P x
                   ==> P (op (f i) x))
          ==> P
              (iterato dom neut op (<<=) {i | i IN k /\ f i IN dom DIFF {neut}}
              f) [sufficient5]
          proof
            assume P neut [hyp];
            forall k.
                FINITE k
                ==> (forall i x. i IN k /\ P x ==> P (op (f i) x))
                ==> P (iterato dom neut op (<<=) k f) [sufficient6]
            proof
              forall n k.
                  FINITE k /\ CARD k = n
                  ==> (forall i x. i IN k /\ P x ==> P (op (f i) x))
                  ==> P (iterato dom neut op (<<=) k f) [sufficient7]
              proof
                forall n k.
                    (FINITE k /\ CARD k = n) /\
                    (forall i x. i IN k /\ P x ==> P (op (f i) x))
                    ==> P (iterato dom neut op (<<=) k f) [sufficient8]
                proof
                  forall n.
                      (forall m.
                           m < n
                           ==> (forall k.
                                    (FINITE k /\ CARD k = m) /\
                                    (forall i x. i IN k /\ P x ==> P (op (f i) x))
                                    ==> P (iterato dom neut op (<<=) k f)))
                      ==> (forall k.
                               (FINITE k /\ CARD k = n) /\
                               (forall i x. i IN k /\ P x ==> P (op (f i) x))
                               ==> P (iterato dom neut op (<<=) k f)) [sufficient9]
                  proof
                    let n be num;
                    assume forall m.
                        m < n
                        ==> (forall k.
                                 (FINITE k /\ CARD k = m) /\
                                 (forall i x. i IN k /\ P x ==> P (op (f i) x))
                                 ==> P (iterato dom neut op (<<=) k f)) [hyp2];
                    let k be K->bool;
                    assume (FINITE k /\ CARD k = n) /\
                    (forall i x. i IN k /\ P x ==> P (op (f i) x)) [hyp3];
                    FINITE k [part] by MESON_TAC, hyp3;
                    CARD k = n [part2] by MESON_TAC, hyp3;
                    forall i x. i IN k /\ P x ==> P (op (f i) x) [part3] by MESON_TAC, hyp3;
                    now [sufficient10]
                      assume forall m k.
                          m < n /\
                          FINITE k /\
                          CARD k = m /\
                          (forall i x. i IN k /\ P x ==> P (op (f i) x))
                          ==> P (iterato dom neut op (<<=) k f) [hyp4];
                      thus P (iterato dom neut op (<<=) k f)
                      proof
                        cases;
                        suppose k = {} [case_hyp];
                        qed by ASM_REWRITE_TAC [ITERATO_CLAUSES_EXISTS], hyp, hyp4, part, part2, part3, case_hyp;
                        suppose ~(k = {}) [case_hyp2];
                          iterato dom neut op (<<=) {} f = neut /\
                          (forall k.
                               FINITE {i | i IN k /\ f i IN dom DIFF {neut}} /\
                               ~({i | i IN k /\ f i IN dom DIFF {neut}} = {})
                               ==> (exists i.
                                        i IN k /\
                                        f i IN dom DIFF {neut} /\
                                        iterato dom neut op (<<=) k f =
                                        op (f i) (iterato dom neut op (<<=) (k DELETE i) f)))
                          ==> P (iterato dom neut op (<<=) k f) [sufficient11]
                          proof
                            (FINITE {i | i IN k /\ f i IN dom DIFF {neut}} /\
                             ~({i | i IN k /\ f i IN dom DIFF {neut}} = {})
                             ==> (exists i.
                                      i IN k /\
                                      f i IN dom DIFF {neut} /\
                                      iterato dom neut op (<<=) k f =
                                      op (f i) (iterato dom neut op (<<=) (k DELETE i) f)))
                            ==> P (iterato dom neut op (<<=) k f) [sufficient12]
                            proof
                              (~({i | i IN k /\ f i IN dom DIFF {neut}} = {})
                               ==> (exists i.
                                        i IN k /\
                                        f i IN dom DIFF {neut} /\
                                        iterato dom neut op (<<=) k f =
                                        op (f i) (iterato dom neut op (<<=) (k DELETE i) f)))
                              ==> P (iterato dom neut op (<<=) k f) [sufficient13]
                              proof
                                ({i | i IN k /\ f i IN dom DIFF {neut}} = {}
                                 ==> P (iterato dom neut op (<<=) k f)) /\
                                ((exists i.
                                      i IN k /\
                                      f i IN dom DIFF {neut} /\
                                      iterato dom neut op (<<=) k f =
                                      op (f i) (iterato dom neut op (<<=) (k DELETE i) f))
                                 ==> P (iterato dom neut op (<<=) k f)) [sufficient14]
                                proof
                                  thus {i | i IN k /\ f i IN dom DIFF {neut}} = {}
                                  ==> P (iterato dom neut op (<<=) k f)
                                  proof
                                    {i | i IN k /\ f i IN dom DIFF {neut}} = {}
                                    ==> P
                                        (iterato dom neut op (<<=) {i | i IN k /\ f i IN dom DIFF {neut}}
                                        f) [sufficient22] by (SIMP_TAC [] THEN ASM_REWRITE_TAC [ITERATO_CLAUSES_EXISTS]), hyp, hyp4, part, part2, part3, case_hyp2;
                                  qed by ONCE_REWRITE_TAC [GSYM ITERATO_SUPPORT], sufficient22;
                                  thus (exists i.
                                       i IN k /\
                                       f i IN dom DIFF {neut} /\
                                       iterato dom neut op (<<=) k f =
                                       op (f i) (iterato dom neut op (<<=) (k DELETE i) f))
                                  ==> P (iterato dom neut op (<<=) k f)
                                  proof
                                    now [sufficient15]
                                      let i be K;
                                      thus i IN k /\
                                      f i IN dom DIFF {neut} /\
                                      iterato dom neut op (<<=) k f =
                                      op (f i) (iterato dom neut op (<<=) (k DELETE i) f)
                                      ==> P (iterato dom neut op (<<=) k f)
                                      proof
                                        i IN k /\
                                        (f i IN dom /\ ~(f i = neut)) /\
                                        iterato dom neut op (<<=) k f =
                                        op (f i) (iterato dom neut op (<<=) (k DELETE i) f)
                                        ==> P (iterato dom neut op (<<=) k f) [sufficient16]
                                        proof
                                          assume i IN k /\
                                          (f i IN dom /\ ~(f i = neut)) /\
                                          iterato dom neut op (<<=) k f =
                                          op (f i) (iterato dom neut op (<<=) (k DELETE i) f) [hyp5];
                                          i IN k [part4] by MESON_TAC, hyp5;
                                          f i IN dom [part5] by MESON_TAC, hyp5;
                                          ~(f i = neut) [part6] by MESON_TAC, hyp5;
                                          iterato dom neut op (<<=) k f =
                                          op (f i) (iterato dom neut op (<<=) (k DELETE i) f) [part7] by MESON_TAC, hyp5;
                                          P (op (f i) (iterato dom neut op (<<=) (k DELETE i) f)) [sufficient17]
                                          proof
                                            i IN k /\ P (iterato dom neut op (<<=) (k DELETE i) f) [sufficient18]
                                            proof
                                              P (iterato dom neut op (<<=) (k DELETE i) f) [sufficient19]
                                              proof
                                                exists m.
                                                    m < n /\
                                                    FINITE (k DELETE i) /\
                                                    CARD (k DELETE i) = m /\
                                                    (forall i' x. i' IN k DELETE i /\ P x ==> P (op (f i') x)) [sufficient20]
                                                proof
                                                  take n - 1;
                                                  n - 1 < n [sufficient21] by (REWRITE_TAC [ARITH_RULE `n - 1 < n <=> ~(n = 0)`] THEN ASM_MESON_TAC [CARD_EQ_0]), hyp, part, part2, part3, case_hyp2, part4, part5, part6;
                                                qed by ASM_SIMP_TAC [CARD_DELETE; FINITE_DELETE; IN_DELETE], hyp, part, part2, part3, case_hyp2, part4, part5, part6, sufficient21;
                                              qed by FIRST_X_ASSUM MATCH_MP_TAC, hyp, hyp4, part, part2, part3, case_hyp2, part4, part5, part6, sufficient20;
                                            qed by ASM_REWRITE_TAC [], hyp, hyp4, part, part2, part3, case_hyp2, part4, part5, part6, sufficient19;
                                          qed by FIRST_ASSUM MATCH_MP_TAC, hyp, hyp4, part, part2, part3, case_hyp2, part4, part5, part6, sufficient18;
                                        qed by FIRST_X_ASSUM SUBST1_TAC, hyp, hyp4, part, part2, part3, case_hyp2, part4, part5, part6, part7, sufficient17;
                                      qed by REWRITE_TAC [IN_DIFF; IN_SING], sufficient16;
                                    end;
                                  qed by DISCH_THEN (X_CHOOSE_THEN `i:K` MP_TAC), hyp, hyp4, part, part2, part3, case_hyp2, sufficient15;
                                end;
                              qed by MATCH_MP_TAC
                                (TAUT `(p ==> r) /\ (q ==> r) ==> (~p ==> q) ==> r`), sufficient14;
                            qed by ASM_SIMP_TAC [FINITE_RESTRICT], hyp, hyp4, part, part2, part3, case_hyp2, sufficient13;
                          qed by DISCH_THEN ((o) ((o) MP_TAC (SPEC `k:K->bool`)) CONJUNCT2), hyp, hyp4, part, part2, part3, case_hyp2, sufficient12;
                        qed by MP_TAC
                          (ISPECL
                             [`dom:A->bool`;
                             `neut:A`;
                             `op:A->A->A`;
                             `(<<=):K->K->bool`;
                             `f:K->A`] ITERATO_CLAUSES_EXISTS), hyp, hyp4, part, part2, part3, case_hyp2, sufficient11;
                      end;
                    end;
                  qed by RULE_ASSUM_TAC
                    (REWRITE_RULE [IMP_IMP; RIGHT_IMP_FORALL_THM; GSYM CONJ_ASSOC]), hyp, hyp2, part, part2, part3, sufficient10;
                qed by MATCH_MP_TAC num_WF, sufficient9;
              qed by REWRITE_TAC [IMP_IMP], sufficient8;
            qed by MATCH_MP_TAC
              (MESON []
                 `(!n k. FINITE k /\ CARD k = n ==> P k) ==> (!k. FINITE k ==> P k)`), sufficient7;
          qed by SPEC_TAC
            (`{i | i IN k /\ (f:K->A) i IN dom DIFF {neut}}`,
              `k:K->bool`), hyp, sufficient6;
        qed by REWRITE_TAC
          [TAUT
             `(a /\ p ==> if q then r else T) <=> a ==> q ==> p ==> r`], sufficient5;
      qed by SIMP_TAC [], sufficient4;
    qed by ONCE_REWRITE_TAC [COND_RAND], sufficient3;
  qed by ONCE_REWRITE_TAC [ITERATO_EXPAND_CASES], sufficient2;
qed by REWRITE_TAC
  [SET_RULE
     `i IN k /\ f i IN s /\ ~(f i = z) /\ Q <=>
    i IN {j | j IN k /\ f j IN s DIFF {z}} /\ Q`], sufficient;
|miz}));;

let ITERATO_CLOSED = Miz3_inline.prove
 (`!dom neut op (<<=) k (f:K->A) P.
        P neut /\
        (!x y. P x /\ P y ==> P(op x y)) /\
        (!i. i IN k /\ f i IN dom /\ ~(f i = neut) ==> P(f i))
        ==> P(iterato dom neut op (<<=) k f)`,
  ("@binding:iterate.ml:1119:4:ITERATO_CLOSED:0", {miz|!(dom:A->bool) neut op (v:K->K->bool) k f P. (P neut /\
(forall x y. P x /\ P y ==> P (op x y)) /\
(forall i. i IN k /\ f i IN dom /\ ~(f i = neut) ==> P (f i))
==> P (iterato dom neut op v k f))
proof
  let dom be A->bool;
  let neut be A;
  let op be A->A->A;
  let <<= be K->K->bool;
  let k be K->bool;
  let f be K->A;
  let P be A->bool;
  assume P neut /\
  (forall x y. P x /\ P y ==> P (op x y)) /\
  (forall i. i IN k /\ f i IN dom /\ ~(f i = neut) ==> P (f i)) [hyp];
  P neut /\
  (forall i x.
       i IN k /\ f i IN dom /\ ~(f i = neut) /\ P x ==> P (op (f i) x)) [sufficient] by ASM_SIMP_TAC [], hyp;
qed by MATCH_MP_TAC ITERATO_INDUCT, sufficient;
|miz}));;

let ITERATO_ITERATE = Miz3_inline.prove
 (`!(op:A->A->A) ((<<=):K->K->bool).
        monoidal op ==> iterato (:A) (neutral op) op (<<=) = iterate op`,
  ("@binding:iterate.ml:1127:4:ITERATO_ITERATE:0", {miz|!op (v:K->K->bool). (monoidal op ==> iterato (:A) (neutral op) op v = iterate op)
proof
  let op be A->A->A;
  let <<= be K->K->bool;
  assume monoidal op [hyp];
  forall x x'. iterato (:A) (neutral op) op (<<=) x x' = iterate op x x' [sufficient]
  proof
    now [sufficient2]
      let k be K->bool;
      let f be K->A;
      thus iterato (:A) (neutral op) op (<<=) k f = iterate op k f
      proof
        (if FINITE {i | i IN k /\ f i IN (:A) DIFF {neutral op}}
         then iterato (:A) (neutral op) op (<<=)
              {i | i IN k /\ f i IN (:A) DIFF {neutral op}}
              f
         else neutral op) =
        (if FINITE (support op f k)
         then iterate op (support op f k) f
         else neutral op) [sufficient3]
        proof
          (if FINITE {i | i IN k /\ ~(f i = neutral op)}
           then iterato (:A) (neutral op) op (<<=)
                {i | i IN k /\ ~(f i = neutral op)}
                f
           else neutral op) =
          (if FINITE {x | x IN k /\ ~(f x = neutral op)}
           then iterate op {x | x IN k /\ ~(f x = neutral op)} f
           else neutral op) [sufficient4]
          proof
            FINITE {i | i IN k /\ ~(f i = neutral op)}
            ==> iterato (:A) (neutral op) op (<<=)
                {i | i IN k /\ ~(f i = neutral op)}
                f =
                iterate op {x | x IN k /\ ~(f x = neutral op)} f [sufficient5]
            proof
              forall k.
                  FINITE k
                  ==> iterato (:A) (neutral op) op (<<=) k f = iterate op k f [sufficient6]
              proof
                forall n k.
                    FINITE k /\ CARD k = n
                    ==> iterato (:A) (neutral op) op (<<=) k f = iterate op k f [sufficient7]
                proof
                  forall n.
                      (forall m.
                           m < n
                           ==> (forall k.
                                    FINITE k /\ CARD k = m
                                    ==> iterato (:A) (neutral op) op (<<=) k f =
                                        iterate op k f))
                      ==> (forall k.
                               FINITE k /\ CARD k = n
                               ==> iterato (:A) (neutral op) op (<<=) k f =
                                   iterate op k f) [sufficient8]
                  proof
                    let n be num;
                    assume forall m.
                        m < n
                        ==> (forall k.
                                 FINITE k /\ CARD k = m
                                 ==> iterato (:A) (neutral op) op (<<=) k f =
                                     iterate op k f) [hyp2];
                    let k be K->bool;
                    assume FINITE k /\ CARD k = n [hyp3];
                    now [sufficient9]
                      assume forall m k.
                          m < n /\ FINITE k /\ CARD k = m
                          ==> iterato (:A) (neutral op) op (<<=) k f = iterate op k f [hyp4];
                      thus iterato (:A) (neutral op) op (<<=) k f = iterate op k f
                      proof
                        cases;
                        suppose k = {} [case_hyp];
                        qed by ASM_SIMP_TAC [ITERATE_CLAUSES; ITERATO_CLAUSES_EXISTS], hyp, case_hyp;
                        suppose ~(k = {}) [case_hyp2];
                          iterato (:A) (neutral op) op (<<=) {} f = neutral op /\
                          (forall k.
                               FINITE {i | i IN k /\ f i IN (:A) DIFF {neutral op}} /\
                               ~({i | i IN k /\ f i IN (:A) DIFF {neutral op}} = {})
                               ==> (exists i.
                                        i IN k /\
                                        f i IN (:A) DIFF {neutral op} /\
                                        iterato (:A) (neutral op) op (<<=) k f =
                                        op (f i)
                                        (iterato (:A) (neutral op) op (<<=) (k DELETE i) f)))
                          ==> iterato (:A) (neutral op) op (<<=) k f = iterate op k f [sufficient10]
                          proof
                            (FINITE {i | i IN k /\ f i IN (:A) DIFF {neutral op}} /\
                             ~({i | i IN k /\ f i IN (:A) DIFF {neutral op}} = {})
                             ==> (exists i.
                                      i IN k /\
                                      f i IN (:A) DIFF {neutral op} /\
                                      iterato (:A) (neutral op) op (<<=) k f =
                                      op (f i) (iterato (:A) (neutral op) op (<<=) (k DELETE i) f)))
                            ==> iterato (:A) (neutral op) op (<<=) k f = iterate op k f [sufficient11]
                            proof
                              (~({i | i IN k /\ f i IN (:A) DIFF {neutral op}} = {})
                               ==> (exists i.
                                        i IN k /\
                                        f i IN (:A) DIFF {neutral op} /\
                                        iterato (:A) (neutral op) op (<<=) k f =
                                        op (f i) (iterato (:A) (neutral op) op (<<=) (k DELETE i) f)))
                              ==> iterato (:A) (neutral op) op (<<=) k f = iterate op k f [sufficient12]
                              proof
                                ({i | i IN k /\ f i IN (:A) DIFF {neutral op}} = {}
                                 ==> iterato (:A) (neutral op) op (<<=) k f = iterate op k f) /\
                                ((exists i.
                                      i IN k /\
                                      f i IN (:A) DIFF {neutral op} /\
                                      iterato (:A) (neutral op) op (<<=) k f =
                                      op (f i) (iterato (:A) (neutral op) op (<<=) (k DELETE i) f))
                                 ==> iterato (:A) (neutral op) op (<<=) k f = iterate op k f) [sufficient13]
                                proof
                                  thus {i | i IN k /\ f i IN (:A) DIFF {neutral op}} = {}
                                  ==> iterato (:A) (neutral op) op (<<=) k f = iterate op k f
                                  proof
                                    {i | i IN k /\ f i IN (:A) DIFF {neutral op}} = {}
                                    ==> iterato (:A) (neutral op) op (<<=)
                                        {i | i IN k /\ f i IN (:A) DIFF {neutral op}}
                                        f =
                                        iterate op (support op f k) f [sufficient22] by (REWRITE_TAC [support; IN_UNIV; IN_DIFF; IN_SING] THEN ASM_SIMP_TAC [ITERATE_CLAUSES; ITERATO_CLAUSES_EXISTS]), hyp, hyp4, hyp3, case_hyp2;
                                  qed by ONCE_REWRITE_TAC [GSYM ITERATO_SUPPORT; GSYM ITERATE_SUPPORT], sufficient22;
                                  thus (exists i.
                                       i IN k /\
                                       f i IN (:A) DIFF {neutral op} /\
                                       iterato (:A) (neutral op) op (<<=) k f =
                                       op (f i) (iterato (:A) (neutral op) op (<<=) (k DELETE i) f))
                                  ==> iterato (:A) (neutral op) op (<<=) k f = iterate op k f
                                  proof
                                    now [sufficient14]
                                      let i be K;
                                      thus i IN k /\
                                      f i IN (:A) DIFF {neutral op} /\
                                      iterato (:A) (neutral op) op (<<=) k f =
                                      op (f i) (iterato (:A) (neutral op) op (<<=) (k DELETE i) f)
                                      ==> iterato (:A) (neutral op) op (<<=) k f = iterate op k f
                                      proof
                                        i IN k /\
                                        (f i IN (:A) /\ ~(f i = neutral op)) /\
                                        iterato (:A) (neutral op) op (<<=) k f =
                                        op (f i) (iterato (:A) (neutral op) op (<<=) (k DELETE i) f)
                                        ==> iterato (:A) (neutral op) op (<<=) k f = iterate op k f [sufficient15]
                                        proof
                                          assume i IN k /\
                                          (f i IN (:A) /\ ~(f i = neutral op)) /\
                                          iterato (:A) (neutral op) op (<<=) k f =
                                          op (f i) (iterato (:A) (neutral op) op (<<=) (k DELETE i) f) [hyp5];
                                          op (f i) (iterato (:A) (neutral op) op (<<=) (k DELETE i) f) =
                                          iterate op k f [sufficient16]
                                          proof
                                            n - 1 < n /\ FINITE (k DELETE i) /\ CARD (k DELETE i) = n - 1
                                            ==> iterato (:A) (neutral op) op (<<=) (k DELETE i) f =
                                                iterate op (k DELETE i) f [fact] by SPECL [`n - 1`; `k DELETE (i:K)`], hyp4;
                                            (n - 1 < n /\ FINITE (k DELETE i) /\ CARD (k DELETE i) = n - 1
                                             ==> iterato (:A) (neutral op) op (<<=) (k DELETE i) f =
                                                 iterate op (k DELETE i) f)
                                            ==> op (f i) (iterato (:A) (neutral op) op (<<=) (k DELETE i) f) =
                                                iterate op k f [sufficient17]
                                            proof
                                              (~(n = 0) /\ FINITE (k DELETE i) /\ CARD (k DELETE i) = n - 1
                                               ==> iterato (:A) (neutral op) op (<<=) (k DELETE i) f =
                                                   iterate op (k DELETE i) f)
                                              ==> op (f i) (iterato (:A) (neutral op) op (<<=) (k DELETE i) f) =
                                                  iterate op k f [sufficient18]
                                              proof
                                                (~(n = 0)
                                                 ==> iterato (:A) (neutral op) op (<<=) (k DELETE i) f =
                                                     iterate op (k DELETE i) f)
                                                ==> op (f i) (iterato (:A) (neutral op) op (<<=) (k DELETE i) f) =
                                                    iterate op k f [sufficient19]
                                                proof
                                                  ~(n = 0) [first] by ASM_MESON_TAC [CARD_EQ_0], hyp, hyp3, case_hyp2, hyp5;
                                                  iterato (:A) (neutral op) op (<<=) (k DELETE i) f =
                                                  iterate op (k DELETE i) f
                                                  ==> op (f i) (iterato (:A) (neutral op) op (<<=) (k DELETE i) f) =
                                                      iterate op k f [second]
                                                  proof
                                                    (FINITE (k DELETE i)
                                                     ==> iterate op (i INSERT (k DELETE i)) f =
                                                         (if i IN k DELETE i
                                                          then iterate op (k DELETE i) f
                                                          else op (f i) (iterate op (k DELETE i) f)))
                                                    ==> op (f i) (iterate op (k DELETE i) f) = iterate op k f [sufficient21] by (ASM_REWRITE_TAC [FINITE_DELETE; IN_DELETE] THEN ASM_SIMP_TAC [SET_RULE `i IN k ==> i INSERT (k DELETE i) = k`]), hyp3, case_hyp2, hyp5;
                                                    op (f i) (iterate op (k DELETE i) f) = iterate op k f [sufficient20] by FIRST_X_ASSUM
                                                      ((o)
                                                         ((o)
                                                            ((o) MP_TAC
                                                               (ISPECL
                                                                  [`f:K->A`;
                                                                  `i:K`;
                                                                  `k DELETE (i:K)`])) CONJUNCT2)
                                                         (MATCH_MP ITERATE_CLAUSES)), hyp, hyp3, case_hyp2, hyp5, sufficient21;
                                                  qed by DISCH_THEN SUBST1_TAC, hyp, hyp3, case_hyp2, hyp5, sufficient20;
                                                qed by ANTS_TAC, hyp, hyp3, case_hyp2, hyp5, first, second;
                                              qed by ASM_SIMP_TAC [FINITE_DELETE; CARD_DELETE], hyp, hyp3, case_hyp2, hyp5, sufficient19;
                                            qed by REWRITE_TAC [ARITH_RULE `n - 1 < n <=> ~(n = 0)`], sufficient18;
                                          qed by MATCH_MP_TAC, sufficient17, fact;
                                        qed by FIRST_X_ASSUM SUBST1_TAC, hyp, hyp4, hyp3, case_hyp2, hyp5, sufficient16;
                                      qed by REWRITE_TAC [IN_DIFF; IN_SING], sufficient15;
                                    end;
                                  qed by DISCH_THEN (X_CHOOSE_THEN `i:K` MP_TAC), hyp, hyp4, hyp3, case_hyp2, sufficient14;
                                end;
                              qed by MATCH_MP_TAC
                                (TAUT `(p ==> r) /\ (q ==> r) ==> (~p ==> q) ==> r`), sufficient13;
                            qed by ASM_SIMP_TAC [FINITE_RESTRICT], hyp, hyp4, hyp3, case_hyp2, sufficient12;
                          qed by DISCH_THEN ((o) ((o) MP_TAC (SPEC `k:K->bool`)) CONJUNCT2), hyp, hyp4, hyp3, case_hyp2, sufficient11;
                        qed by MP_TAC
                          (ISPECL
                             [`(:A)`;
                             `neutral op:A`;
                             `op:A->A->A`;
                             `(<<=):K->K->bool`;
                             `f:K->A`] ITERATO_CLAUSES_EXISTS), hyp, hyp4, hyp3, case_hyp2, sufficient10;
                      end;
                    end;
                  qed by RULE_ASSUM_TAC
                    (REWRITE_RULE [IMP_IMP; RIGHT_IMP_FORALL_THM; GSYM CONJ_ASSOC]), hyp, hyp2, hyp3, sufficient9;
                qed by MATCH_MP_TAC num_WF, sufficient8;
              qed by MATCH_MP_TAC
                (MESON []
                   `(!n k. FINITE k /\ CARD k = n ==> P k) ==> (!k. FINITE k ==> P k)`), sufficient7;
            qed by SPEC_TAC
              (`{i | i IN k /\ ~((f:K->A) i = neutral op)}`,
                `k:K->bool`), hyp, sufficient6;
          qed by MATCH_MP_TAC
            (MESON []
               `(p ==> x = y) ==> (if p then x else z) = (if p then y else z)`), sufficient5;
        qed by REWRITE_TAC [support; IN_UNIV; IN_DIFF; IN_SING], sufficient4;
      qed by ONCE_REWRITE_TAC [ITERATE_EXPAND_CASES; ITERATO_EXPAND_CASES], sufficient3;
    end;
  qed by MAP_EVERY X_GEN_TAC [`k:K->bool`; `f:K->A`], hyp, sufficient2;
qed by REWRITE_TAC [FUN_EQ_THM], sufficient;
|miz}));;

let ITERATO_CLAUSES_NUMSEG_LEFT = Miz3_inline.prove
 (`!dom neut op (f:num->A) m n.
       iterato dom neut op (<=) (m..n) f =
         if m <= n then
           if f m IN dom ==> f m = neut
           then iterato dom neut op (<=) (m+1..n) f
           else op (f m) (iterato dom neut op (<=) (m+1..n) f)
         else neut`,
  ("@binding:iterate.ml:1167:4:ITERATO_CLAUSES_NUMSEG_LEFT:0", {miz|!(dom:A->bool) neut op f m n. (iterato dom neut op (<=) (m..n) f =
(if m <= n
 then if f m IN dom ==> f m = neut
      then iterato dom neut op (<=) (m + 1..n) f
      else op (f m) (iterato dom neut op (<=) (m + 1..n) f)
 else neut))
proof
  let dom be A->bool;
  let neut be A;
  let op be A->A->A;
  let f be num->A;
  let m n be num;
  iterato dom neut op (<=) {} f = neut /\
  (forall i k.
       FINITE {j | j IN k /\ f j IN dom DIFF {neut}} /\
       (forall j. j IN k ==> i = j \/ i <= j \/ j <= i) /\
       (forall j. j <= i /\ j IN k /\ f j IN dom DIFF {neut} ==> j = i)
       ==> iterato dom neut op (<=) (i INSERT k) f =
           (if f i IN dom ==> f i = neut \/ i IN k
            then iterato dom neut op (<=) k f
            else op (f i) (iterato dom neut op (<=) k f)))
  ==> iterato dom neut op (<=) (m..n) f =
      (if m <= n
       then if f m IN dom ==> f m = neut
            then iterato dom neut op (<=) (m + 1..n) f
            else op (f m) (iterato dom neut op (<=) (m + 1..n) f)
       else neut) [sufficient]
  proof
    cases;
    suppose m <= n [case_hyp];
      FINITE {j | j IN m + 1..n /\ f j IN dom DIFF {neut}} /\
      (forall j. j IN m + 1..n ==> m = j \/ m <= j \/ j <= m) /\
      (forall j. j <= m /\ j IN m + 1..n /\ f j IN dom DIFF {neut} ==> j = m) [first] by (SIMP_TAC [FINITE_RESTRICT; FINITE_NUMSEG; IN_NUMSEG] THEN ARITH_TAC), case_hyp;
      iterato dom neut op (<=) (m INSERT (m + 1..n)) f =
      (if f m IN dom ==> f m = neut \/ m IN m + 1..n
       then iterato dom neut op (<=) (m + 1..n) f
       else op (f m) (iterato dom neut op (<=) (m + 1..n) f))
      ==> iterato dom neut op (<=) (m INSERT (m + 1..n)) f =
          (if f m IN dom ==> f m = neut
           then iterato dom neut op (<=) (m + 1..n) f
           else op (f m) (iterato dom neut op (<=) (m + 1..n) f)) [second] by REWRITE_TAC [IN_NUMSEG; ARITH_RULE `~(m + 1 <= m)`];
      (FINITE {j | j IN m + 1..n /\ f j IN dom DIFF {neut}} /\
       (forall j. j IN m + 1..n ==> m = j \/ m <= j \/ j <= m) /\
       (forall j.
            j <= m /\ j IN m + 1..n /\ f j IN dom DIFF {neut} ==> j = m)
       ==> iterato dom neut op (<=) (m INSERT (m + 1..n)) f =
           (if f m IN dom ==> f m = neut \/ m IN m + 1..n
            then iterato dom neut op (<=) (m + 1..n) f
            else op (f m) (iterato dom neut op (<=) (m + 1..n) f)))
      ==> iterato dom neut op (<=) (m INSERT (m + 1..n)) f =
          (if f m IN dom ==> f m = neut
           then iterato dom neut op (<=) (m + 1..n) f
           else op (f m) (iterato dom neut op (<=) (m + 1..n) f)) [sufficient3] by ANTS_TAC, case_hyp, first, second;
      iterato dom neut op (<=) {} f = neut /\
      (forall i k.
           FINITE {j | j IN k /\ f j IN dom DIFF {neut}} /\
           (forall j. j IN k ==> i = j \/ i <= j \/ j <= i) /\
           (forall j. j <= i /\ j IN k /\ f j IN dom DIFF {neut} ==> j = i)
           ==> iterato dom neut op (<=) (i INSERT k) f =
               (if f i IN dom ==> f i = neut \/ i IN k
                then iterato dom neut op (<=) k f
                else op (f i) (iterato dom neut op (<=) k f)))
      ==> iterato dom neut op (<=) (m INSERT (m + 1..n)) f =
          (if f m IN dom ==> f m = neut
           then iterato dom neut op (<=) (m + 1..n) f
           else op (f m) (iterato dom neut op (<=) (m + 1..n) f)) [sufficient2] by DISCH_THEN
        ((o) ((o) MP_TAC (SPECL [`m:num`; `m+1..n`]))
           CONJUNCT2), case_hyp, sufficient3;
      iterato dom neut op (<=) {} f = neut /\
      (forall i k.
           FINITE {j | j IN k /\ f j IN dom DIFF {neut}} /\
           (forall j. j IN k ==> i = j \/ i <= j \/ j <= i) /\
           (forall j. j <= i /\ j IN k /\ f j IN dom DIFF {neut} ==> j = i)
           ==> iterato dom neut op (<=) (i INSERT k) f =
               (if f i IN dom ==> f i = neut \/ i IN k
                then iterato dom neut op (<=) k f
                else op (f i) (iterato dom neut op (<=) k f)))
      ==> iterato dom neut op (<=) (m..n) f =
          (if f m IN dom ==> f m = neut
           then iterato dom neut op (<=) (m + 1..n) f
           else op (f m) (iterato dom neut op (<=) (m + 1..n) f)) [reduced] by DISCH_THEN (fun th -> then_ (ASM_SIMP_TAC [GSYM NUMSEG_LREC]) (MP_TAC th)), case_hyp, sufficient2;
    qed by REWRITE_TAC, case_hyp, reduced;
    suppose ~(m <= n) [case_hyp2];
      iterato dom neut op (<=) {} f = neut /\
      (forall i k.
           FINITE {j | j IN k /\ f j IN dom DIFF {neut}} /\
           (forall j. j IN k ==> i = j \/ i <= j \/ j <= i) /\
           (forall j. j <= i /\ j IN k /\ f j IN dom DIFF {neut} ==> j = i)
           ==> iterato dom neut op (<=) (i INSERT k) f =
               (if f i IN dom ==> f i = neut \/ i IN k
                then iterato dom neut op (<=) k f
                else op (f i) (iterato dom neut op (<=) k f)))
      ==> iterato dom neut op (<=) (m..n) f = neut [reduced2] by (DISCH_THEN ((o) MP_TAC CONJUNCT1) THEN ASM_MESON_TAC [NUMSEG_EMPTY; NOT_LE]), case_hyp2;
    qed by REWRITE_TAC, case_hyp2, reduced2;
  end;
qed by MP_TAC
  (ISPECL
     [`dom:A->bool`;
     `neut:A`;
     `op:A->A->A`;
     `(<=):num->num->bool`;
     `f:num->A`] ITERATO_CLAUSES_GEN), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Four iterated operations where we just more or less express the basic     *)
(* definition and clausal form of the recursion, but don't develop any       *)
(* more lemmas; for products load "Library/products.ml" and for sums of      *)
(* intgers load "Library/isum.ml".                                           *)
(* ------------------------------------------------------------------------- *)

let nproduct = new_definition
  `nproduct:(A->bool)->(A->num)->num = iterate(( * ):num->num->num)`;;

let NEUTRAL_MUL = Miz3_inline.prove
 (`neutral(( * ):num->num->num) = 1`,
  ("@binding:iterate.ml:1197:4:NEUTRAL_MUL:0", {miz|neutral (*) = 1
proof
  forall y. (\x. forall y. x * y = y /\ y * x = y) y <=> y = 1 [sufficient2] by MESON_TAC [MULT_CLAUSES; MULT_EQ_1];
  (@x. forall y. x * y = y /\ y * x = y) = 1 [sufficient] by MATCH_MP_TAC SELECT_UNIQUE, sufficient2;
qed by REWRITE_TAC [neutral], sufficient;
|miz}));;

let MONOIDAL_MUL = Miz3_inline.prove
 (`monoidal(( * ):num->num->num)`,
  ("@binding:iterate.ml:1202:4:MONOIDAL_MUL:0", {miz|monoidal (*) by (REWRITE_TAC [monoidal; NEUTRAL_MUL] THEN ARITH_TAC);
|miz}));;

let NPRODUCT_CLAUSES = Miz3_inline.prove
 (`(!f:A->num. nproduct {} f = 1) /\
   (!x (f:B->num) s.
        FINITE(s)
        ==> (nproduct (x INSERT s) f =
             if x IN s then nproduct s f else f(x) * nproduct s f))`,
  ("@binding:iterate.ml:1206:4:NPRODUCT_CLAUSES:0", {miz|(forall (f :A->num). nproduct {} (f :A->num) = 1) /\
(forall x f (s :B->bool).
     FINITE (s :B->bool)
     ==> nproduct (x INSERT (s :B->bool)) f =
         (if x IN (s :B->bool)
          then nproduct (s :B->bool) f
          else f x * nproduct (s :B->bool) f))
proof
  monoidal (*) [sufficient3] by REWRITE_TAC [MONOIDAL_MUL];
  (forall (f :A->num). iterate (*) {} (f :A->num) = neutral (*)) /\
  (forall f x (s :B->bool).
       FINITE (s :B->bool)
       ==> iterate (*) (x INSERT (s :B->bool)) f =
           (if x IN (s :B->bool)
            then iterate (*) (s :B->bool) f
            else f x * iterate (*) (s :B->bool) f)) [sufficient2] by MATCH_MP_TAC ITERATE_CLAUSES, sufficient3;
  (forall (f :A->num). iterate (*) {} (f :A->num) = neutral (*)) /\
  (forall x f (s :B->bool).
       FINITE (s :B->bool)
       ==> iterate (*) (x INSERT (s :B->bool)) f =
           (if x IN (s :B->bool)
            then iterate (*) (s :B->bool) f
            else f x * iterate (*) (s :B->bool) f)) [sufficient] by ONCE_REWRITE_TAC [SWAP_FORALL_THM], sufficient2;
qed by REWRITE_TAC [nproduct; GSYM NEUTRAL_MUL], sufficient;
|miz}));;

let iproduct = new_definition
  `iproduct:(A->bool)->(A->int)->int = iterate (( * ):int->int->int)`;;

let NEUTRAL_INT_MUL = Miz3_inline.prove
 (`neutral(( * ):int->int->int) = &1`,
  ("@binding:iterate.ml:1219:4:NEUTRAL_INT_MUL:0", {miz|neutral (*) = (&1 :int)
proof
  forall y. (\x. forall y. x * y = y /\ y * x = y) y <=> y = (&1 :int) [sufficient2] by MESON_TAC [INT_MUL_LID; INT_MUL_RID];
  (@x. forall y. x * y = y /\ y * x = y) = (&1 :int) [sufficient] by MATCH_MP_TAC SELECT_UNIQUE, sufficient2;
qed by REWRITE_TAC [neutral], sufficient;
|miz}));;

let MONOIDAL_INT_MUL = Miz3_inline.prove
 (`monoidal(( * ):int->int->int)`,
  ("@binding:iterate.ml:1224:4:MONOIDAL_INT_MUL:0", {miz|(monoidal :(int->int->int)->bool) (*) by (REWRITE_TAC [monoidal; NEUTRAL_INT_MUL] THEN INT_ARITH_TAC);
|miz}));;

let IPRODUCT_CLAUSES = Miz3_inline.prove
 (`(!f:A->int. iproduct {} f = &1) /\
   (!x (f:B->int) s.
        FINITE(s)
        ==> (iproduct (x INSERT s) f =
             if x IN s then iproduct s f else f(x) * iproduct s f))`,
  ("@binding:iterate.ml:1228:4:IPRODUCT_CLAUSES:0", {miz|(forall (f :A->int). iproduct {} (f :A->int) = &1) /\
(forall x f (s :B->bool).
     FINITE (s :B->bool)
     ==> iproduct (x INSERT (s :B->bool)) f =
         (if x IN (s :B->bool)
          then iproduct (s :B->bool) f
          else f x * iproduct (s :B->bool) f))
proof
  (monoidal :(int->int->int)->bool) (*) [sufficient3] by REWRITE_TAC [MONOIDAL_INT_MUL];
  (forall (f :A->int). iterate (*) {} (f :A->int) = neutral (*)) /\
  (forall (f :B->int) x s.
       FINITE s
       ==> iterate (*) (x INSERT s) (f :B->int) =
           (if x IN s
            then iterate (*) s (f :B->int)
            else (f :B->int) x * iterate (*) s (f :B->int))) [sufficient2] by MATCH_MP_TAC ITERATE_CLAUSES, sufficient3;
  (forall (f :A->int). iterate (*) {} (f :A->int) = neutral (*)) /\
  (forall x (f :B->int) s.
       FINITE s
       ==> iterate (*) (x INSERT s) (f :B->int) =
           (if x IN s
            then iterate (*) s (f :B->int)
            else (f :B->int) x * iterate (*) s (f :B->int))) [sufficient] by ONCE_REWRITE_TAC [SWAP_FORALL_THM], sufficient2;
qed by REWRITE_TAC [iproduct; GSYM NEUTRAL_INT_MUL], sufficient;
|miz}));;

let product = new_definition
  `product:(A->bool)->(A->real)->real = iterate (( * ):real->real->real)`;;

let NEUTRAL_REAL_MUL = Miz3_inline.prove
 (`neutral(( * ):real->real->real) = &1`,
  ("@binding:iterate.ml:1241:4:NEUTRAL_REAL_MUL:0", {miz|neutral (*) = (&1 :real)
proof
  forall y. (\x. forall y. x * y = y /\ y * x = y) y <=> y = (&1 :real) [sufficient2] by MESON_TAC [REAL_MUL_LID; REAL_MUL_RID];
  (@x. forall y. x * y = y /\ y * x = y) = (&1 :real) [sufficient] by MATCH_MP_TAC SELECT_UNIQUE, sufficient2;
qed by REWRITE_TAC [neutral], sufficient;
|miz}));;

let MONOIDAL_REAL_MUL = Miz3_inline.prove
 (`monoidal(( * ):real->real->real)`,
  ("@binding:iterate.ml:1246:4:MONOIDAL_REAL_MUL:0", {miz|(monoidal :(real->real->real)->bool) (*) by (REWRITE_TAC [monoidal; NEUTRAL_REAL_MUL] THEN REAL_ARITH_TAC);
|miz}));;

let PRODUCT_CLAUSES = Miz3_inline.prove
 (`(!f:A->real. product {} f = &1) /\
   (!x (f:B->real) s.
        FINITE(s)
        ==> (product (x INSERT s) f =
             if x IN s then product s f else f(x) * product s f))`,
  ("@binding:iterate.ml:1250:4:PRODUCT_CLAUSES:0", {miz|(forall (f :A->real). product {} (f :A->real) = &1) /\
(forall x f (s :B->bool).
     FINITE (s :B->bool)
     ==> product (x INSERT (s :B->bool)) f =
         (if x IN (s :B->bool)
          then product (s :B->bool) f
          else f x * product (s :B->bool) f))
proof
  (monoidal :(real->real->real)->bool) (*) [sufficient3] by REWRITE_TAC [MONOIDAL_REAL_MUL];
  (forall (f :A->real). iterate (*) {} (f :A->real) = neutral (*)) /\
  (forall (f :B->real) x s.
       FINITE s
       ==> iterate (*) (x INSERT s) (f :B->real) =
           (if x IN s
            then iterate (*) s (f :B->real)
            else (f :B->real) x * iterate (*) s (f :B->real))) [sufficient2] by MATCH_MP_TAC ITERATE_CLAUSES, sufficient3;
  (forall (f :A->real). iterate (*) {} (f :A->real) = neutral (*)) /\
  (forall x (f :B->real) s.
       FINITE s
       ==> iterate (*) (x INSERT s) (f :B->real) =
           (if x IN s
            then iterate (*) s (f :B->real)
            else (f :B->real) x * iterate (*) s (f :B->real))) [sufficient] by ONCE_REWRITE_TAC [SWAP_FORALL_THM], sufficient2;
qed by REWRITE_TAC [product; GSYM NEUTRAL_REAL_MUL], sufficient;
|miz}));;

let isum = new_definition
 `isum:(A->bool)->(A->int)->int = iterate((+):int->int->int)`;;

let NEUTRAL_INT_ADD = Miz3_inline.prove
 (`neutral((+):int->int->int) = &0`,
  ("@binding:iterate.ml:1263:4:NEUTRAL_INT_ADD:0", {miz|neutral (+) = (&0 :int)
proof
  forall y. (\x. forall y. x + y = y /\ y + x = y) y <=> y = (&0 :int) [sufficient2] by MESON_TAC [INT_ADD_LID; INT_ADD_RID];
  (@x. forall y. x + y = y /\ y + x = y) = (&0 :int) [sufficient] by MATCH_MP_TAC SELECT_UNIQUE, sufficient2;
qed by REWRITE_TAC [neutral], sufficient;
|miz}));;

let MONOIDAL_INT_ADD = Miz3_inline.prove
 (`monoidal((+):int->int->int)`,
  ("@binding:iterate.ml:1268:4:MONOIDAL_INT_ADD:0", {miz|(monoidal :(int->int->int)->bool) (+) by (REWRITE_TAC [monoidal; NEUTRAL_INT_ADD] THEN INT_ARITH_TAC);
|miz}));;

let ISUM_CLAUSES = Miz3_inline.prove
 (`(!f:A->int. isum {} f = &0) /\
   (!x (f:B->int) s.
        FINITE(s)
        ==> (isum (x INSERT s) f =
             if x IN s then isum s f else f(x) + isum s f))`,
  ("@binding:iterate.ml:1272:4:ISUM_CLAUSES:0", {miz|(forall (f :A->int). isum {} (f :A->int) = &0) /\
(forall x f (s :B->bool).
     FINITE (s :B->bool)
     ==> isum (x INSERT (s :B->bool)) f =
         (if x IN (s :B->bool)
          then isum (s :B->bool) f
          else f x + isum (s :B->bool) f))
proof
  (monoidal :(int->int->int)->bool) (+) [sufficient3] by REWRITE_TAC [MONOIDAL_INT_ADD];
  (forall (f :A->int). iterate (+) {} (f :A->int) = neutral (+)) /\
  (forall (f :B->int) x s.
       FINITE s
       ==> iterate (+) (x INSERT s) (f :B->int) =
           (if x IN s
            then iterate (+) s (f :B->int)
            else (f :B->int) x + iterate (+) s (f :B->int))) [sufficient2] by MATCH_MP_TAC ITERATE_CLAUSES, sufficient3;
  (forall (f :A->int). iterate (+) {} (f :A->int) = neutral (+)) /\
  (forall x (f :B->int) s.
       FINITE s
       ==> iterate (+) (x INSERT s) (f :B->int) =
           (if x IN s
            then iterate (+) s (f :B->int)
            else (f :B->int) x + iterate (+) s (f :B->int))) [sufficient] by ONCE_REWRITE_TAC [SWAP_FORALL_THM], sufficient2;
qed by REWRITE_TAC [isum; GSYM NEUTRAL_INT_ADD], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Sums of natural numbers.                                                  *)
(* ------------------------------------------------------------------------- *)

prioritize_num();;

let nsum = new_definition
  `nsum:(A->bool)->(A->num)->num = iterate (+)`;;

let NEUTRAL_ADD = Miz3_inline.prove
 (`neutral((+):num->num->num) = 0`,
  ("@binding:iterate.ml:1291:4:NEUTRAL_ADD:0", {miz|neutral (+) = 0
proof
  forall y. (\x. forall y. x + y = y /\ y + x = y) y <=> y = 0 [sufficient2] by MESON_TAC [ADD_CLAUSES];
  (@x. forall y. x + y = y /\ y + x = y) = 0 [sufficient] by MATCH_MP_TAC SELECT_UNIQUE, sufficient2;
qed by REWRITE_TAC [neutral], sufficient;
|miz}));;

let MONOIDAL_ADD = Miz3_inline.prove
 (`monoidal((+):num->num->num)`,
  ("@binding:iterate.ml:1296:4:MONOIDAL_ADD:0", {miz|monoidal (+) by (REWRITE_TAC [monoidal; NEUTRAL_ADD] THEN ARITH_TAC);
|miz}));;

let NSUM_DEGENERATE = Miz3_inline.prove
 (`!f s:A->bool. ~(FINITE {x | x IN s /\ ~(f x = 0)}) ==> nsum s f = 0`,
  ("@binding:iterate.ml:1300:4:NSUM_DEGENERATE:0", {miz|!(f:A->num) s. (~FINITE {x | x IN s /\ ~(f x = 0)} ==> nsum s f = 0)
proof
  let f be A->num;
  let s be A->bool;
qed by (REWRITE_TAC [nsum] THEN SIMP_TAC [iterate; support; NEUTRAL_ADD]);
|miz}));;

let NSUM_CLAUSES = Miz3_inline.prove
 (`(!f:A->num. nsum {} f = 0) /\
   (!x (f:B->num) s.
        FINITE(s)
        ==> (nsum (x INSERT s) f =
             if x IN s then nsum s f else f(x) + nsum s f))`,
  ("@binding:iterate.ml:1305:4:NSUM_CLAUSES:0", {miz|(forall (f :A->num). nsum {} (f :A->num) = 0) /\
(forall x f (s :B->bool).
     FINITE (s :B->bool)
     ==> nsum (x INSERT (s :B->bool)) f =
         (if x IN (s :B->bool)
          then nsum (s :B->bool) f
          else f x + nsum (s :B->bool) f))
proof
  monoidal (+) [sufficient3] by REWRITE_TAC [MONOIDAL_ADD];
  (forall (f :A->num). iterate (+) {} (f :A->num) = neutral (+)) /\
  (forall f x (s :B->bool).
       FINITE (s :B->bool)
       ==> iterate (+) (x INSERT (s :B->bool)) f =
           (if x IN (s :B->bool)
            then iterate (+) (s :B->bool) f
            else f x + iterate (+) (s :B->bool) f)) [sufficient2] by MATCH_MP_TAC ITERATE_CLAUSES, sufficient3;
  (forall (f :A->num). iterate (+) {} (f :A->num) = neutral (+)) /\
  (forall x f (s :B->bool).
       FINITE (s :B->bool)
       ==> iterate (+) (x INSERT (s :B->bool)) f =
           (if x IN (s :B->bool)
            then iterate (+) (s :B->bool) f
            else f x + iterate (+) (s :B->bool) f)) [sufficient] by ONCE_REWRITE_TAC [SWAP_FORALL_THM], sufficient2;
qed by REWRITE_TAC [nsum; GSYM NEUTRAL_ADD], sufficient;
|miz}));;

let NSUM_UNION = Miz3_inline.prove
 (`!f s t:A->bool.
        FINITE s /\ FINITE t /\ DISJOINT s t
        ==> nsum (s UNION t) f = nsum s f + nsum t f`,
  ("@binding:iterate.ml:1315:4:NSUM_UNION:0", {miz|!(f:A->num) s t. (FINITE s /\ FINITE t /\ DISJOINT s t
==> nsum (s UNION t) f = nsum s f + nsum t f) by SIMP_TAC [nsum; ITERATE_UNION; MONOIDAL_ADD];
|miz}));;

let NSUM_DIFF = Miz3_inline.prove
 (`!f s t:A->bool.
        FINITE s /\ t SUBSET s
        ==> nsum (s DIFF t) f = nsum s f - nsum t f`,
  ("@binding:iterate.ml:1321:4:NSUM_DIFF:0", {miz|!(f:A->num) s t. (FINITE s /\ t SUBSET s ==> nsum (s DIFF t) f = nsum s f - nsum t f)
proof
  let f be A->num;
  let s t be A->bool;
  assume FINITE s /\ t SUBSET s [hyp];
  nsum (s DIFF t) f + nsum t f = nsum s f [sufficient] by ASM_SIMP_TAC [nsum; ITERATE_DIFF; MONOIDAL_ADD], hyp;
qed by MATCH_MP_TAC (ARITH_RULE `(x + z = y:num) ==> (x = y - z)`), sufficient;
|miz}));;

let NSUM_INCL_EXCL = Miz3_inline.prove
 (`!s t (f:A->num).
     FINITE s /\ FINITE t
     ==> nsum s f + nsum t f = nsum (s UNION t) f + nsum (s INTER t) f`,
  ("@binding:iterate.ml:1329:4:NSUM_INCL_EXCL:0", {miz|!(s:A->bool) t f. (FINITE s /\ FINITE t
==> nsum s f + nsum t f = nsum (s UNION t) f + nsum (s INTER t) f)
proof
  monoidal (+) [sufficient2] by REWRITE_TAC [MONOIDAL_ADD];
  forall (s :A->bool) t f.
      FINITE (s :A->bool) /\ FINITE t
      ==> iterate (+) (s :A->bool) f + iterate (+) t f =
          iterate (+) ((s :A->bool) UNION t) f +
          iterate (+) ((s :A->bool) INTER t) f [sufficient] by MATCH_MP_TAC ITERATE_INCL_EXCL, sufficient2;
qed by REWRITE_TAC [nsum; GSYM NEUTRAL_ADD], sufficient;
|miz}));;

let NSUM_SUPPORT = Miz3_inline.prove
 (`!f s:A->bool. nsum (support (+) f s) f = nsum s f`,
  ("@binding:iterate.ml:1336:4:NSUM_SUPPORT:0", {miz|!(f:A->num) s. (nsum (support (+) f s) f = nsum s f) by SIMP_TAC [nsum; iterate; SUPPORT_SUPPORT];
|miz}));;

let NSUM_ADD = Miz3_inline.prove
 (`!f g s:A->bool.
        FINITE s ==> (nsum s (\x. f(x) + g(x)) = nsum s f + nsum s g)`,
  ("@binding:iterate.ml:1340:4:NSUM_ADD:0", {miz|!(f:A->num) g s. (FINITE s ==> nsum s (\x. f x + g x) = nsum s f + nsum s g) by SIMP_TAC [nsum; ITERATE_OP; MONOIDAL_ADD];
|miz}));;

let NSUM_ADD_GEN = Miz3_inline.prove
 (`!f g s:A->bool.
        FINITE {x | x IN s /\ ~(f x = 0)} /\ FINITE {x | x IN s /\ ~(g x = 0)}
        ==> nsum s (\x. f x + g x) = nsum s f + nsum s g`,
  ("@binding:iterate.ml:1345:4:NSUM_ADD_GEN:0", {miz|!(f:A->num) g s. (FINITE {x | x IN s /\ ~(f x = 0)} /\ FINITE {x | x IN s /\ ~(g x = 0)}
==> nsum s (\x. f x + g x) = nsum s f + nsum s g)
proof
  monoidal (+) [sufficient2] by ACCEPT_TAC MONOIDAL_ADD;
  forall (f :A->num) g s.
      FINITE (support (+) (f :A->num) s) /\ FINITE (support (+) g s)
      ==> iterate (+) s (\x. (f :A->num) x + g x) =
          iterate (+) s (f :A->num) + iterate (+) s g [sufficient] by MATCH_MP_TAC ITERATE_OP_GEN, sufficient2;
qed by REWRITE_TAC [GSYM NEUTRAL_ADD; GSYM support; nsum], sufficient;
|miz}));;

let NSUM_EQ_0 = Miz3_inline.prove
 (`!f s:A->bool. (!x. x IN s ==> f(x) = 0) ==> nsum s f = 0`,
  ("@binding:iterate.ml:1352:4:NSUM_EQ_0:0", {miz|!(f:A->num) s. ((forall x. x IN s ==> f x = 0) ==> nsum s f = 0) by (REWRITE_TAC [nsum; GSYM NEUTRAL_ADD] THEN SIMP_TAC [ITERATE_EQ_NEUTRAL; MONOIDAL_ADD]);
|miz}));;

let NSUM_0 = Miz3_inline.prove
 (`!s:A->bool. nsum s (\n. 0) = 0`,
  ("@binding:iterate.ml:1357:4:NSUM_0:0", {miz|!(s:A->bool). (nsum s (\n. 0) = 0) by SIMP_TAC [NSUM_EQ_0];
|miz}));;

let NSUM_LMUL = Miz3_inline.prove
 (`!f c s:A->bool. nsum s (\x. c * f(x)) = c * nsum s f`,
  ("@binding:iterate.ml:1361:4:NSUM_LMUL:0", {miz|!(f:A->num) c s. (nsum s (\x. c * f x) = c * nsum s f)
proof
  let f be A->num;
  let c be num;
  let s be A->bool;
  cases;
  suppose c = 0 [case_hyp];
  qed by ASM_REWRITE_TAC [MULT_CLAUSES; NSUM_0], case_hyp;
  suppose ~(c = 0) [case_hyp2];
    iterate (+) s (\x. c * f x) = c * iterate (+) s f [sufficient]
    proof
      (if FINITE (support (+) (\x. c * f x) s)
       then iterate (+) (support (+) (\x. c * f x) s) (\x. c * f x)
       else neutral (+)) =
      c *
      (if FINITE (support (+) f s)
       then iterate (+) (support (+) f s) f
       else neutral (+)) [sufficient2]
      proof
        support (+) (\x. c * f x) s = support (+) f s [first] by ASM_SIMP_TAC [support; MULT_EQ_0; NEUTRAL_ADD], case_hyp2;
        (if FINITE (support (+) f s)
         then iterate (+) (support (+) f s) (\x. c * f x)
         else neutral (+)) =
        c *
        (if FINITE (support (+) f s)
         then iterate (+) (support (+) f s) f
         else neutral (+)) [second]
        proof
          cases;
          suppose FINITE (support (+) f s) [case_hyp3];
            nsum {} (\x. c * f x) = c * nsum {} f /\
            (forall x t.
                 nsum t (\x. c * f x) = c * nsum t f /\ ~(x IN t) /\ FINITE t
                 ==> nsum (x INSERT t) (\x. c * f x) = c * nsum (x INSERT t) f) [sufficient7] by SIMP_TAC [NSUM_CLAUSES; MULT_CLAUSES; LEFT_ADD_DISTRIB];
            forall t. FINITE t ==> nsum t (\x. c * f x) = c * nsum t f [sufficient6] by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient7;
            forall t.
                FINITE t ==> iterate (+) t (\x. c * f x) = c * iterate (+) t f [sufficient5] by REWRITE_TAC [GSYM nsum], sufficient6;
            FINITE (support (+) f s)
            ==> iterate (+) (support (+) f s) (\x. c * f x) =
                c * iterate (+) (support (+) f s) f [sufficient4] by SPEC_TAC (`support (+) f (s:A->bool)`, `t:A->bool`), case_hyp2, sufficient5;
            iterate (+) (support (+) f s) (\x. c * f x) =
            c * iterate (+) (support (+) f s) f [sufficient3] by MATCH_MP_TAC, sufficient4, case_hyp3;
            iterate (+) (support (+) f s) (\x. c * f x) =
            c * (if true then iterate (+) (support (+) f s) f else neutral (+)) [reduced] by REWRITE_TAC [NEUTRAL_ADD; MULT_CLAUSES], sufficient3;
          qed by REWRITE_TAC, case_hyp3, reduced;
          suppose ~FINITE (support (+) f s) [case_hyp4];
          qed by (ASM_REWRITE_TAC [] THEN REWRITE_TAC [NEUTRAL_ADD; MULT_CLAUSES]), case_hyp2, case_hyp4;
        end;
      qed by SUBGOAL_THEN `support (+) (\x:A. c * f(x)) s = support (+) f s`
        SUBST1_TAC, case_hyp2, first, second;
    qed by ONCE_REWRITE_TAC [ITERATE_EXPAND_CASES], sufficient2;
  qed by REWRITE_TAC [nsum], sufficient;
end;
|miz}));;

let NSUM_RMUL = Miz3_inline.prove
 (`!f c s:A->bool. nsum s (\x. f(x) * c) = nsum s f * c`,
  ("@binding:iterate.ml:1374:4:NSUM_RMUL:0", {miz|!(f:A->num) c s. (nsum s (\x. f x * c) = nsum s f * c) by (ONCE_REWRITE_TAC [MULT_SYM] THEN REWRITE_TAC [NSUM_LMUL]);
|miz}));;

let NSUM_LE = Miz3_inline.prove
 (`!f g s:A->bool.
        FINITE(s) /\ (!x. x IN s ==> f(x) <= g(x))
        ==> nsum s f <= nsum s g`,
  ("@binding:iterate.ml:1378:4:NSUM_LE:0", {miz|!(f:A->num) g s. (FINITE s /\ (forall x. x IN s ==> f x <= g x) ==> nsum s f <= nsum s g)
proof
  forall f g (s :A->bool).
      FINITE (s :A->bool)
      ==> (forall x. x IN (s :A->bool) ==> f x <= g x)
      ==> nsum (s :A->bool) f <= nsum (s :A->bool) g [sufficient]
  proof
    let f be A->num;
    let g be A->num;
    ((forall x. x IN {} ==> f x <= g x) ==> nsum {} f <= nsum {} g) /\
    (forall x s.
         ((forall x. x IN s ==> f x <= g x) ==> nsum s f <= nsum s g) /\
         ~(x IN s) /\
         FINITE s
         ==> (forall x'. x' IN x INSERT s ==> f x' <= g x')
         ==> nsum (x INSERT s) f <= nsum (x INSERT s) g) [sufficient2] by SIMP_TAC [NSUM_CLAUSES; LE_REFL; LE_ADD2; IN_INSERT];
  qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by ONCE_REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let NSUM_LT = Miz3_inline.prove
 (`!f g s:A->bool.
         FINITE(s) /\ (!x. x IN s ==> f(x) <= g(x)) /\
         (?x. x IN s /\ f(x) < g(x))
         ==> nsum s f < nsum s g`,
  ("@binding:iterate.ml:1386:4:NSUM_LT:0", {miz|!(f:A->num) g s. (FINITE s /\
(forall x. x IN s ==> f x <= g x) /\
(exists x. x IN s /\ f x < g x)
==> nsum s f < nsum s g)
proof
  let f g be A->num;
  let s be A->bool;
  now [sufficient]
    assume FINITE s [hyp];
    assume forall x. x IN s ==> f x <= g x [hyp2];
    thus (exists x. x IN s /\ f x < g x) ==> nsum s f < nsum s g
    proof
      now [sufficient2]
        let a be A;
        assume a IN s [hyp3];
        assume f a < g a [hyp4];
        thus nsum s f < nsum s g
        proof
          s = a INSERT (s DELETE a) [first] by SET_TAC, hyp3;
          nsum (a INSERT (s DELETE a)) f < nsum (a INSERT (s DELETE a)) g [second] by ASM_SIMP_TAC [NSUM_CLAUSES; FINITE_DELETE; IN_DELETE; LTE_ADD2; NSUM_LE], hyp, hyp2, hyp4;
        qed by SUBGOAL_THEN `s = (a:A) INSERT (s DELETE a)` SUBST1_TAC, hyp, hyp2, hyp3, hyp4, first, second;
      end;
    qed by DISCH_THEN (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC), hyp, hyp2, sufficient2;
  end;
qed by REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)), sufficient;
|miz}));;

let NSUM_LT_ALL = Miz3_inline.prove
 (`!f g s:A->bool.
        FINITE s /\ ~(s = {}) /\ (!x. x IN s ==> f(x) < g(x))
        ==> nsum s f < nsum s g`,
  ("@binding:iterate.ml:1399:4:NSUM_LT_ALL:0", {miz|!(f:A->num) g s. (FINITE s /\ ~(s = {}) /\ (forall x. x IN s ==> f x < g x)
==> nsum s f < nsum s g) by MESON_TAC [MEMBER_NOT_EMPTY; LT_IMP_LE; NSUM_LT];
|miz}));;

let NSUM_EQ = Miz3_inline.prove
 (`!f g s:A->bool. (!x. x IN s ==> f x = g x) ==> nsum s f = nsum s g`,
  ("@binding:iterate.ml:1405:4:NSUM_EQ:0", {miz|!(f:A->num) g s. ((forall x. x IN s ==> f x = g x) ==> nsum s f = nsum s g)
proof
  monoidal (+) [sufficient2] by REWRITE_TAC [MONOIDAL_ADD];
  forall f g s.
      (forall (x :A). (x :A) IN s ==> f (x :A) = g (x :A))
      ==> iterate (+) s f = iterate (+) s g [sufficient] by MATCH_MP_TAC ITERATE_EQ, sufficient2;
qed by REWRITE_TAC [nsum], sufficient;
|miz}));;

let NSUM_CONST = Miz3_inline.prove
 (`!c s:A->bool. FINITE s ==> (nsum s (\n. c) = (CARD s) * c)`,
  ("@binding:iterate.ml:1410:4:NSUM_CONST:0", {miz|!c (s:A->bool). (FINITE s ==> nsum s (\n. c) = CARD s * c)
proof
  let c be num;
  (nsum :(A->bool)->(A->num)->num) ({} :A->bool) (\n. c) =
  CARD ({} :A->bool) * c /\
  (forall x s.
       (nsum :(A->bool)->(A->num)->num) s (\n. c) = CARD s * c /\
       ~(x IN s) /\
       FINITE s
       ==> (nsum :(A->bool)->(A->num)->num) (x INSERT s) (\n. c) =
           CARD (x INSERT s) * c) [sufficient]
  proof
    0 = 0 * c /\
    (forall x (s :A->bool).
         nsum (s :A->bool) (\n. c) = CARD (s :A->bool) * c /\
         ~(x IN (s :A->bool)) /\
         FINITE (s :A->bool)
         ==> c + CARD (s :A->bool) * c = SUC (CARD (s :A->bool)) * c) [sufficient2]
    proof
      0 = 0 * c [first] by ARITH_TAC;
      now [second]
        let x be A;
        let s be A->bool;
        assume nsum s (\n. c) = CARD s * c [hyp];
        assume ~(x IN s) [hyp2];
        assume FINITE s [hyp3];
        thus c + CARD s * c = SUC (CARD s) * c by ARITH_TAC, hyp, hyp2, hyp3;
      end;
    qed by REPEAT STRIP_TAC, first, second;
  qed by SIMP_TAC [NSUM_CLAUSES; CARD_CLAUSES], sufficient2;
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let NSUM_POS_BOUND = Miz3_inline.prove
 (`!f b s:A->bool. FINITE s /\ nsum s f <= b ==> !x:A. x IN s ==> f x <= b`,
  ("@binding:iterate.ml:1416:4:NSUM_POS_BOUND:0", {miz|!(f:A->num) b s. (FINITE s /\ nsum s f <= b ==> (forall x. x IN s ==> f x <= b))
proof
  let f be A->num;
  let b be num;
  forall x s.
      (nsum s f <= b ==> (forall x. x IN s ==> f x <= b)) /\
      ~(x IN s) /\
      FINITE s
      ==> f x + nsum s f <= b
      ==> (forall x'. x' = x \/ x' IN s ==> f x' <= b) [sufficient3] by MESON_TAC
    [LE_0;
    ARITH_RULE
      `0 <= x /\ 0 <= y /\ x + y <= b ==> x <= b /\ y <= b`];
  (nsum {} f <= b ==> (forall x. x IN {} ==> f x <= b)) /\
  (forall x s.
       (nsum s f <= b ==> (forall x. x IN s ==> f x <= b)) /\
       ~(x IN s) /\
       FINITE s
       ==> nsum (x INSERT s) f <= b
       ==> (forall x'. x' IN x INSERT s ==> f x' <= b)) [sufficient2] by SIMP_TAC [NSUM_CLAUSES; NOT_IN_EMPTY; IN_INSERT], sufficient3;
  forall s.
      FINITE s ==> nsum s f <= b ==> (forall x. x IN s ==> f x <= b) [sufficient] by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let NSUM_EQ_0_IFF = Miz3_inline.prove
 (`!s:A->bool. FINITE s ==> (nsum s f = 0 <=> !x. x IN s ==> f x = 0)`,
  ("@binding:iterate.ml:1424:4:NSUM_EQ_0_IFF:0", {miz|parameter f be A->num;
forall s.
    FINITE s ==> (nsum s f = 0 <=> (forall x. x IN s ==> f x = 0))
proof
  let s be A->bool;
  assume FINITE s [hyp];
  nsum s f = 0 ==> (forall x. x IN s ==> f x = 0) [forward] by ASM_MESON_TAC [ARITH_RULE `n = 0 <=> n <= 0`; NSUM_POS_BOUND], hyp;
  (forall x. x IN s ==> f x = 0) ==> nsum s f = 0 [backward] by ASM_SIMP_TAC [NSUM_EQ_0];
qed by EQ_TAC, forward, backward;
|miz}));;

let NSUM_POS_LT = Miz3_inline.prove
 (`!f s:A->bool.
        FINITE s /\ (?x. x IN s /\ 0 < f x)
        ==> 0 < nsum s f`,
  ("@binding:iterate.ml:1429:4:NSUM_POS_LT:0", {miz|!(f:A->num) s. (FINITE s /\ (exists x. x IN s /\ 0 < f x) ==> 0 < nsum s f) by (SIMP_TAC [ARITH_RULE `0 < n <=> ~(n = 0)`; NSUM_EQ_0_IFF] THEN MESON_TAC []);
|miz}));;

let NSUM_POS_LT_ALL = Miz3_inline.prove
 (`!s f:A->num.
     FINITE s /\ ~(s = {}) /\ (!i. i IN s ==> 0 < f i) ==> 0 < nsum s f`,
  ("@binding:iterate.ml:1435:4:NSUM_POS_LT_ALL:0", {miz|!(s:A->bool) f. (FINITE s /\ ~(s = {}) /\ (forall i. i IN s ==> 0 < f i)
==> 0 < nsum s f)
proof
  let s be A->bool;
  let f be A->num;
  assume FINITE s /\ ~(s = {}) /\ (forall i. i IN s ==> 0 < f i) [hyp];
  FINITE s /\ (exists x. x IN s /\ 0 < f x) [sufficient] by ASM_MESON_TAC [MEMBER_NOT_EMPTY; REAL_LT_IMP_LE], hyp;
qed by MATCH_MP_TAC NSUM_POS_LT, sufficient;
|miz}));;

let NSUM_DELETE = Miz3_inline.prove
 (`!f s a:A. FINITE s /\ a IN s ==> f(a) + nsum(s DELETE a) f = nsum s f`,
  ("@binding:iterate.ml:1441:4:NSUM_DELETE:0", {miz|!(f:A->num) s a. (FINITE s /\ a IN s ==> f a + nsum (s DELETE a) f = nsum s f) by SIMP_TAC [nsum; ITERATE_DELETE; MONOIDAL_ADD];
|miz}));;

let NSUM_SING = Miz3_inline.prove
 (`!f x:A. nsum {x} f = f(x)`,
  ("@binding:iterate.ml:1445:4:NSUM_SING:0", {miz|!(f:A->num) x. (nsum {x} f = f x) by SIMP_TAC [NSUM_CLAUSES; FINITE_RULES; NOT_IN_EMPTY; ADD_CLAUSES];
|miz}));;

let NSUM_DELTA = Miz3_inline.prove
 (`!s a. nsum s (\x. if x = a:A then b else 0) = if a IN s then b else 0`,
  ("@binding:iterate.ml:1449:4:NSUM_DELTA:0", {miz|parameter b be num;
!(s:A->bool) a. (nsum s (\x. if x = a then b else 0) = (if a IN s then b else 0)) by (REWRITE_TAC [nsum; GSYM NEUTRAL_ADD] THEN SIMP_TAC [ITERATE_DELTA; MONOIDAL_ADD]);
|miz}));;

let NSUM_SWAP = Miz3_inline.prove
 (`!f:A->B->num s t.
      FINITE(s) /\ FINITE(t)
      ==> (nsum s (\i. nsum t (f i)) = nsum t (\j. nsum s (\i. f i j)))`,
  ("@binding:iterate.ml:1454:4:NSUM_SWAP:0", {miz|!(f:A->B->num) s t. (FINITE s /\ FINITE t
==> nsum s (\i. nsum t (f i)) = nsum t (\j. nsum s (\i. f i j)))
proof
  let f be A->B->num;
  (forall t.
       FINITE t
       ==> nsum {} (\i. nsum t (f i)) = nsum t (\j. nsum {} (\i. f i j))) /\
  (forall x s.
       (forall t.
            FINITE t
            ==> nsum s (\i. nsum t (f i)) =
                nsum t (\j. nsum s (\i. f i j))) /\
       ~(x IN s) /\
       FINITE s
       ==> (forall t.
                FINITE t
                ==> nsum (x INSERT s) (\i. nsum t (f i)) =
                    nsum t (\j. nsum (x INSERT s) (\i. f i j)))) [sufficient2] by SIMP_TAC [NSUM_CLAUSES; NSUM_0; NSUM_ADD; ETA_AX];
  forall s.
      FINITE s
      ==> (forall t.
               FINITE t
               ==> nsum s (\i. nsum t (f i)) =
                   nsum t (\j. nsum s (\i. f i j))) [sufficient] by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let NSUM_IMAGE = Miz3_inline.prove
 (`!(f:A->B) g s.
        (!x y. x IN s /\ y IN s /\ (f x = f y) ==> (x = y))
        ==> (nsum (IMAGE f s) g = nsum s (g o f))`,
  ("@binding:iterate.ml:1462:4:NSUM_IMAGE:0", {miz|!(f:A->B) g s. ((forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
==> nsum (IMAGE f s) g = nsum s (g o f))
proof
  monoidal (+) [sufficient2] by REWRITE_TAC [MONOIDAL_ADD];
  forall (f :A->B) g s.
      (forall x y.
           x IN s /\ y IN s /\ (f :A->B) x = (f :A->B) y ==> x = y)
      ==> iterate (+) (IMAGE (f :A->B) s) g =
          iterate (+) s (g o (f :A->B)) [sufficient] by MATCH_MP_TAC ITERATE_IMAGE, sufficient2;
qed by REWRITE_TAC [nsum; GSYM NEUTRAL_ADD], sufficient;
|miz}));;

let NSUM_SUPERSET = Miz3_inline.prove
 (`!f:A->num u v.
        u SUBSET v /\ (!x. x IN v /\ ~(x IN u) ==> (f(x) = 0))
        ==> (nsum v f = nsum u f)`,
  ("@binding:iterate.ml:1469:4:NSUM_SUPERSET:0", {miz|!(f:A->num) u v. (u SUBSET v /\ (forall x. x IN v /\ ~(x IN u) ==> f x = 0)
==> nsum v f = nsum u f) by SIMP_TAC [nsum; GSYM NEUTRAL_ADD; ITERATE_SUPERSET; MONOIDAL_ADD];
|miz}));;

let NSUM_UNIV = Miz3_inline.prove
 (`!f:A->num s. support (+) f (:A) SUBSET s ==> nsum s f = nsum (:A) f`,
  ("@binding:iterate.ml:1475:4:NSUM_UNIV:0", {miz|!f s. (support (+) f (:A) SUBSET s ==> nsum s f = nsum (:A) f)
proof
  monoidal (+) [sufficient2] by REWRITE_TAC [MONOIDAL_ADD];
  forall f s.
      support (+) f (:A) SUBSET s
      ==> iterate (+) s f = iterate (+) (:A) f [sufficient] by MATCH_MP_TAC ITERATE_UNIV, sufficient2;
qed by REWRITE_TAC [nsum], sufficient;
|miz}));;

let NSUM_UNION_RZERO = Miz3_inline.prove
 (`!f:A->num u v.
        FINITE u /\ (!x. x IN v /\ ~(x IN u) ==> (f(x) = 0))
        ==> nsum (u UNION v) f = nsum u f`,
  ("@binding:iterate.ml:1480:4:NSUM_UNION_RZERO:0", {miz|!(f:A->num) (u:A->bool) (v:A->bool).
    (FINITE:(A->bool)->bool) (u:A->bool) /\
    (!(x:A).
         (x:A) IN (v:A->bool) /\ ~((x:A) IN (u:A->bool))
         ==> (f:A->num) (x:A) = 0)
    ==> (nsum:(A->bool)->(A->num)->num) ((u:A->bool) UNION (v:A->bool))
        (f:A->num) =
        (nsum:(A->bool)->(A->num)->num) (u:A->bool) (f:A->num) [1]
proof
  !(v:A->bool) (u:A->bool) (f:A->num).
      (!(x:A).
           (x:A) IN (v:A->bool) /\ ~((x:A) IN (u:A->bool))
           ==> (f:A->num) (x:A) = 0)
      ==> (FINITE:(A->bool)->bool) (u:A->bool)
      ==> (nsum:(A->bool)->(A->num)->num)
          ((u:A->bool) UNION (v:A->bool))
          (f:A->num) =
          (nsum:(A->bool)->(A->num)->num) (u:A->bool) (f:A->num) [2]
  proof
    let v u be A->bool;
    let f be A->num;
    assume !(x:A).
               (x:A) IN (v:A->bool) /\ ~((x:A) IN (u:A->bool))
               ==> (f:A->num) (x:A) = 0 [3];
    assume (FINITE:(A->bool)->bool) (u:A->bool) [4];
    (u:A->bool) SUBSET (u:A->bool) UNION (v:A->bool) DIFF (u:A->bool) /\
    (!(x:A).
         (x:A) IN (u:A->bool) UNION (v:A->bool) DIFF (u:A->bool) /\
         ~((x:A) IN (u:A->bool))
         ==> (f:A->num) (x:A) = 0) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [IN_UNION; IN_DIFF; SUBSET]),4,3;
    (nsum:(A->bool)->(A->num)->num)
    ((u:A->bool) UNION (v:A->bool) DIFF (u:A->bool))
    (f:A->num) =
    (nsum:(A->bool)->(A->num)->num) (u:A->bool) (f:A->num) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC NSUM_SUPERSET),4,3,5;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lemma =\n  prove ((parse_term \"u UNION v = u UNION (v DIFF u)\"), (SET_TAC [])) in\nONCE_REWRITE_TAC [lemma]"),4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let NSUM_UNION_LZERO = Miz3_inline.prove
 (`!f:A->num u v.
        FINITE v /\ (!x. x IN u /\ ~(x IN v) ==> (f(x) = 0))
        ==> nsum (u UNION v) f = nsum v f`,
  ("@binding:iterate.ml:1488:4:NSUM_UNION_LZERO:0", {miz|!(f:A->num) u v. (FINITE v /\ (forall x. x IN u /\ ~(x IN v) ==> f x = 0)
==> nsum (u UNION v) f = nsum v f) by MESON_TAC [NSUM_UNION_RZERO; UNION_COMM];
|miz}));;

let NSUM_RESTRICT = Miz3_inline.prove
 (`!f s:A->bool.
        FINITE s ==> nsum s (\x. if x IN s then f(x) else 0) = nsum s f`,
  ("@binding:iterate.ml:1494:4:NSUM_RESTRICT:0", {miz|!(f:A->num) s. (FINITE s ==> nsum s (\x. if x IN s then f x else 0) = nsum s f)
proof
  let f be A->num;
  let s be A->bool;
  assume FINITE s [hyp];
  forall x. x IN s ==> (\x. if x IN s then f x else 0) x = f x [sufficient] by ASM_SIMP_TAC [];
qed by MATCH_MP_TAC NSUM_EQ, sufficient;
|miz}));;

let NSUM_BOUND = Miz3_inline.prove
 (`!s f b. FINITE s /\ (!x:A. x IN s ==> f(x) <= b)
           ==> nsum s f <= (CARD s) * b`,
  ("@binding:iterate.ml:1499:4:NSUM_BOUND:0", {miz|!(s:A->bool) f b. (FINITE s /\ (forall x. x IN s ==> f x <= b) ==> nsum s f <= CARD s * b) by SIMP_TAC [GSYM NSUM_CONST; NSUM_LE];
|miz}));;

let NSUM_BOUND_GEN = Miz3_inline.prove
 (`!s f b. FINITE s /\ ~(s = {}) /\ (!x:A. x IN s ==> f(x) <= b DIV (CARD s))
           ==> nsum s f <= b`,
  ("@binding:iterate.ml:1504:4:NSUM_BOUND_GEN:0", {miz|!(s:A->bool) (f:A->num) (b:num).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    ~((s:A->bool) = {}) /\
    (!(x:A).
         (x:A) IN (s:A->bool)
         ==> (f:A->num) (x:A) <=
             (b:num) DIV (CARD:(A->bool)->num) (s:A->bool))
    ==> (nsum:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num) <=
        (b:num) [1]
proof
  !(s:A->bool) (f:A->num) (b:num).
      (!(x:A).
           (x:A) IN (s:A->bool)
           ==> (CARD:(A->bool)->num) (s:A->bool) * (f:A->num) (x:A) <=
               (b:num))
      ==> ~((s:A->bool) = {})
      ==> (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (nsum:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num) <=
          (b:num) [2]
  proof
    let s be A->bool;
    let f be A->num;
    let b be num;
    assume !(x:A).
               (x:A) IN (s:A->bool)
               ==> (CARD:(A->bool)->num) (s:A->bool) * (f:A->num) (x:A) <=
                   (b:num) [3];
    assume ~((s:A->bool) = {}) [4];
    assume (FINITE:(A->bool)->bool) (s:A->bool) [5];
    (nsum:(A->bool)->(A->num)->num) (s:A->bool)
    (\(x:A). (CARD:(A->bool)->num) (s:A->bool) * (f:A->num) (x:A)) <=
    (CARD:(A->bool)->num) (s:A->bool) * (b:num) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [NSUM_BOUND]),5,4,3;
    (nsum:(A->bool)->(A->num)->num) (s:A->bool)
    (\(x:A). (CARD:(A->bool)->num) (s:A->bool) * (f:A->num) (x:A)) <=
    (CARD:(A->bool)->num) (s:A->bool) * (b:num)
    ==> (nsum:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num) <=
        (b:num) [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [NSUM_LMUL; LE_MULT_LCANCEL; CARD_EQ_0]),5,4,3;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "nsum s (\\x. CARD(s:A->bool) * f x) <= CARD s * b")
  MP_TAC),5,4,3,6,7;
  !(s:A->bool) (f:A->num) (b:num).
      (FINITE:(A->bool)->bool) (s:A->bool)
      ==> ~((s:A->bool) = {})
      ==> (!(x:A).
               (x:A) IN (s:A->bool)
               ==> (CARD:(A->bool)->num) (s:A->bool) * (f:A->num) (x:A) <=
                   (b:num))
      ==> (nsum:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num) <=
          (b:num) [8] by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [IMP_CONJ; CARD_EQ_0; LE_RDIV_EQ]),8;
|miz}));;

let NSUM_BOUND_LT = Miz3_inline.prove
 (`!s f b. FINITE s /\ (!x:A. x IN s ==> f x <= b) /\ (?x. x IN s /\ f x < b)
           ==> nsum s f < (CARD s) * b`,
  ("@binding:iterate.ml:1512:4:NSUM_BOUND_LT:0", {miz|!(s:A->bool) f b. (FINITE s /\
(forall x. x IN s ==> f x <= b) /\
(exists x. x IN s /\ f x < b)
==> nsum s f < CARD s * b)
proof
  now [sufficient]
    let x be A;
    let f be A->num;
    let s be A->bool;
    let b be num;
    assume FINITE s [hyp];
    assume forall x. x IN s ==> f x <= b [hyp2];
    assume x IN s [hyp3];
    assume f x < b [hyp4];
    thus nsum s f < CARD s * b
    proof
      exists n. nsum s f < n /\ n <= CARD s * b [sufficient2]
      proof
        take nsum s (\x. b);
        thus nsum s f < nsum s (\x. b)
        proof
          FINITE s /\
          (forall x. x IN s ==> f x <= (\x. b) x) /\
          (exists x. x IN s /\ f x < (\x. b) x) [sufficient3] by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC []), hyp, hyp2, hyp3, hyp4;
        qed by MATCH_MP_TAC NSUM_LT, sufficient3;
        thus nsum s (\x. b) <= CARD s * b by ASM_SIMP_TAC [NSUM_CONST; LE_REFL], hyp;
      end;
    qed by MATCH_MP_TAC LTE_TRANS, sufficient2;
  end;
qed by REPEAT STRIP_TAC, sufficient;
|miz}));;

let NSUM_BOUND_LT_ALL = Miz3_inline.prove
 (`!s f b. FINITE s /\ ~(s = {}) /\ (!x:A. x IN s ==> f(x) < b)
           ==> nsum s f < (CARD s) * b`,
  ("@binding:iterate.ml:1520:4:NSUM_BOUND_LT_ALL:0", {miz|!(s:A->bool) f b. (FINITE s /\ ~(s = {}) /\ (forall x. x IN s ==> f x < b)
==> nsum s f < CARD s * b) by MESON_TAC [MEMBER_NOT_EMPTY; LT_IMP_LE; NSUM_BOUND_LT];
|miz}));;

let NSUM_BOUND_LT_GEN = Miz3_inline.prove
 (`!s f b. FINITE s /\ ~(s = {}) /\ (!x:A. x IN s ==> f(x) < b DIV (CARD s))
           ==> nsum s f < b`,
  ("@binding:iterate.ml:1525:4:NSUM_BOUND_LT_GEN:0", {miz|!(s:A->bool) f b. (FINITE s /\ ~(s = {}) /\ (forall x. x IN s ==> f x < b DIV CARD s)
==> nsum s f < b)
proof
  let s be A->bool;
  let f be A->num;
  let b be num;
  assume FINITE s /\ ~(s = {}) /\ (forall x. x IN s ==> f x < b DIV CARD s) [hyp];
  exists n. nsum s f < n /\ n <= b [sufficient]
  proof
    take nsum s (\a. f a + 1);
    thus nsum s f < nsum s (\a. f a + 1)
    proof
      FINITE s /\ ~(s = {}) /\ (forall x. x IN s ==> f x < (\a. f a + 1) x) [sufficient3] by (ASM_SIMP_TAC [] THEN ARITH_TAC), hyp;
    qed by MATCH_MP_TAC NSUM_LT_ALL, sufficient3;
    thus nsum s (\a. f a + 1) <= b
    proof
      FINITE s /\
      ~(s = {}) /\
      (forall x. x IN s ==> (\a. f a + 1) x <= b DIV CARD s) [sufficient2] by ASM_REWRITE_TAC [ARITH_RULE `a + 1 <= b <=> a < b`], hyp;
    qed by MATCH_MP_TAC NSUM_BOUND_GEN, sufficient2;
  end;
qed by MATCH_MP_TAC LTE_TRANS, sufficient;
|miz}));;

let NSUM_UNION_EQ = Miz3_inline.prove
 (`!s t u:A->bool.
        FINITE u /\ (s INTER t = {}) /\ (s UNION t = u)
        ==> nsum s f + nsum t f = nsum u f`,
  ("@binding:iterate.ml:1534:4:NSUM_UNION_EQ:0", {miz|parameter f be A->num;
forall s t u.
    FINITE u /\ s INTER t = {} /\ s UNION t = u
    ==> nsum s f + nsum t f = nsum u f by MESON_TAC [NSUM_UNION; DISJOINT; FINITE_SUBSET; SUBSET_UNION];
|miz}));;

let NSUM_EQ_SUPERSET = Miz3_inline.prove
 (`!f s t:A->bool.
        FINITE t /\ t SUBSET s /\
        (!x. x IN t ==> (f x = g x)) /\
        (!x. x IN s /\ ~(x IN t) ==> (f(x) = 0))
        ==> (nsum s f = nsum t g)`,
  ("@binding:iterate.ml:1540:4:NSUM_EQ_SUPERSET:0", {miz|parameter g be A->num;
forall f s t.
    FINITE t /\
    t SUBSET s /\
    (forall x. x IN t ==> f x = g x) /\
    (forall x. x IN s /\ ~(x IN t) ==> f x = 0)
    ==> nsum s f = nsum t g by MESON_TAC [NSUM_SUPERSET; NSUM_EQ];
|miz}));;

let NSUM_RESTRICT_SET = Miz3_inline.prove
 (`!P s f. nsum {x:A | x IN s /\ P x} f = nsum s (\x. if P x then f(x) else 0)`,
  ("@binding:iterate.ml:1548:4:NSUM_RESTRICT_SET:0", {miz|!(P:A->bool) s f. (nsum {x | x IN s /\ P x} f = nsum s (\x. if P x then f x else 0))
proof
  monoidal (+) [sufficient2] by REWRITE_TAC [MONOIDAL_ADD];
  forall P s f.
      iterate (+) {(x :A) | (x :A) IN s /\ P (x :A)} f =
      iterate (+) s (\(x :A). if P (x :A) then f (x :A) else neutral (+)) [sufficient] by MATCH_MP_TAC ITERATE_RESTRICT_SET, sufficient2;
qed by REWRITE_TAC [nsum; GSYM NEUTRAL_ADD], sufficient;
|miz}));;

let NSUM_NSUM_RESTRICT = Miz3_inline.prove
 (`!(R:A->B->bool) f s t.
        FINITE s /\ FINITE t
        ==> (nsum s (\x. nsum {y | y IN t /\ R x y} (\y. f x y)) =
             nsum t (\y. nsum {x | x IN s /\ R x y} (\x. f x y)))`,
  ("@binding:iterate.ml:1553:4:NSUM_NSUM_RESTRICT:0", {miz|!(R:A->B->bool) f s t. (FINITE s /\ FINITE t
==> nsum s (\x. nsum {y | y IN t /\ R x y} (\y. f x y)) =
    nsum t (\y. nsum {x | x IN s /\ R x y} (\x. f x y)))
proof
  let R be A->B->bool;
  let f be A->B->num;
  let s be A->bool;
  let t be B->bool;
qed by (SIMP_TAC [NSUM_RESTRICT_SET] THEN DISCH_THEN (fun th -> REWRITE_TAC [MATCH_MP NSUM_SWAP th]));
|miz}));;

let CARD_EQ_NSUM = Miz3_inline.prove
 (`!s:A->bool. FINITE s ==> ((CARD s) = nsum s (\x. 1))`,
  ("@binding:iterate.ml:1561:4:CARD_EQ_NSUM:0", {miz|!(s:A->bool). (FINITE s ==> CARD s = nsum s (\x. 1)) by SIMP_TAC [NSUM_CONST; MULT_CLAUSES];
|miz}));;

let NSUM_MULTICOUNT_GEN = Miz3_inline.prove
 (`!R:A->B->bool s t k.
        FINITE s /\ FINITE t /\
        (!j. j IN t ==> (CARD {i | i IN s /\ R i j} = k(j)))
        ==> (nsum s (\i. (CARD {j | j IN t /\ R i j})) =
             nsum t (\i. (k i)))`,
  ("@binding:iterate.ml:1565:4:NSUM_MULTICOUNT_GEN:0", {miz|!(R:A->B->bool) s t k. (FINITE s /\
FINITE t /\
(forall j. j IN t ==> CARD {i | i IN s /\ R i j} = k j)
==> nsum s (\i. CARD {j | j IN t /\ R i j}) = nsum t (\i. k i))
proof
  let R be A->B->bool;
  let s be A->bool;
  let t be B->bool;
  let k be B->num;
  (FINITE s /\ FINITE t) /\
  (forall j. j IN t ==> CARD {i | i IN s /\ R i j} = k j)
  ==> nsum s (\i. CARD {j | j IN t /\ R i j}) = nsum t (\i. k i) [sufficient]
  proof
    now [sufficient2]
      assume FINITE s /\ FINITE t [hyp];
      assume forall j. j IN t ==> CARD {i | i IN s /\ R i j} = k j [hyp2];
      thus nsum s (\i. CARD {j | j IN t /\ R i j}) = nsum t (\i. k i)
      proof
        exists y.
            nsum s (\i. CARD {j | j IN t /\ R i j}) = y /\ y = nsum t (\i. k i) [sufficient3]
        proof
          take nsum s (\i. nsum {j | j IN t /\ R i j} (\j. 1));
          thus nsum s (\i. CARD {j | j IN t /\ R i j}) =
          nsum s (\i. nsum {j | j IN t /\ R i j} (\j. 1))
          proof
            forall x.
                x IN s
                ==> (\i. CARD {j | j IN t /\ R i j}) x =
                    (\i. nsum {j | j IN t /\ R i j} (\j. 1)) x [sufficient6]
            proof
              forall x.
                  x IN s
                  ==> CARD {j | j IN t /\ R x j} = nsum {j | j IN t /\ R x j} (\j. 1) [sufficient7]
              proof
                let x be A;
                assume x IN s [hyp3];
              qed by ASM_SIMP_TAC [CARD_EQ_NSUM; FINITE_RESTRICT], hyp;
            qed by ASM_REWRITE_TAC [], hyp, hyp2, sufficient7;
          qed by MATCH_MP_TAC NSUM_EQ, sufficient6;
          thus nsum s (\i. nsum {j | j IN t /\ R i j} (\j. 1)) = nsum t (\i. k i)
          proof
            forall x.
                x IN t ==> (\j. nsum {i | i IN s /\ R i j} (\i. 1)) x = (\i. k i) x [sufficient5] by (ASM_SIMP_TAC [NSUM_CONST; FINITE_RESTRICT] THEN REWRITE_TAC [MULT_CLAUSES]), hyp, hyp2;
            nsum t (\j. nsum {i | i IN s /\ R i j} (\i. 1)) = nsum t (\i. k i) [sufficient4] by MATCH_MP_TAC NSUM_EQ, sufficient5;
          qed by FIRST_ASSUM (fun t -> ONCE_REWRITE_TAC [MATCH_MP NSUM_NSUM_RESTRICT t]), hyp, hyp2, sufficient4;
        end;
      qed by MATCH_MP_TAC EQ_TRANS, sufficient3;
    end;
  qed by DISCH_THEN (CONJUNCTS_THEN ASSUME_TAC), sufficient2;
qed by REWRITE_TAC [CONJ_ASSOC], sufficient;
|miz}));;

let NSUM_MULTICOUNT = Miz3_inline.prove
 (`!R:A->B->bool s t k.
        FINITE s /\ FINITE t /\
        (!j. j IN t ==> (CARD {i | i IN s /\ R i j} = k))
        ==> (nsum s (\i. (CARD {j | j IN t /\ R i j})) = (k * CARD t))`,
  ("@binding:iterate.ml:1582:4:NSUM_MULTICOUNT:0", {miz|!(R:A->B->bool) s t k. (FINITE s /\
FINITE t /\
(forall j. j IN t ==> CARD {i | i IN s /\ R i j} = k)
==> nsum s (\i. CARD {j | j IN t /\ R i j}) = k * CARD t)
proof
  let R be A->B->bool;
  let s be A->bool;
  let t be B->bool;
  let k be num;
  assume FINITE s /\
  FINITE t /\
  (forall j. j IN t ==> CARD {i | i IN s /\ R i j} = k) [hyp];
  exists y. nsum s (\i. CARD {j | j IN t /\ R i j}) = y /\ y = k * CARD t [sufficient]
  proof
    take nsum t (\i. k);
    thus nsum s (\i. CARD {j | j IN t /\ R i j}) = nsum t (\i. k) by MATCH_MP_TAC NSUM_MULTICOUNT_GEN, hyp;
    thus nsum t (\i. k) = k * CARD t by (ASM_SIMP_TAC [NSUM_CONST] THEN REWRITE_TAC [MULT_AC]), hyp;
  end;
qed by MATCH_MP_TAC EQ_TRANS, sufficient;
|miz}));;

let NSUM_IMAGE_GEN = Miz3_inline.prove
 (`!f:A->B g s.
        FINITE s
        ==> nsum s g =
            nsum (IMAGE f s) (\y. nsum {x | x IN s /\ f x = y} g)`,
  ("@binding:iterate.ml:1592:4:NSUM_IMAGE_GEN:0", {miz|!(f:A->B) g s. (FINITE s
==> nsum s g = nsum (IMAGE f s) (\y. nsum {x | x IN s /\ f x = y} g))
proof
  monoidal (+) [sufficient2] by REWRITE_TAC [MONOIDAL_ADD];
  forall (f :A->B) g s.
      FINITE s
      ==> iterate (+) s g =
          iterate (+) (IMAGE (f :A->B) s)
          (\y. iterate (+) {x | x IN s /\ (f :A->B) x = y} g) [sufficient] by MATCH_MP_TAC ITERATE_IMAGE_GEN, sufficient2;
qed by REWRITE_TAC [nsum], sufficient;
|miz}));;

let NSUM_GROUP = Miz3_inline.prove
 (`!f:A->B g s t.
        FINITE s /\ IMAGE f s SUBSET t
        ==> nsum t (\y. nsum {x | x IN s /\ f(x) = y} g) = nsum s g`,
  ("@binding:iterate.ml:1600:4:NSUM_GROUP:0", {miz|!(f:A->B) g s t. (FINITE s /\ IMAGE f s SUBSET t
==> nsum t (\y. nsum {x | x IN s /\ f x = y} g) = nsum s g)
proof
  let f be A->B;
  let g be A->num;
  let s be A->bool;
  let t be B->bool;
  assume FINITE s /\ IMAGE f s SUBSET t [hyp];
  (FINITE s
   ==> nsum s g = nsum (IMAGE f s) (\y. nsum {x | x IN s /\ f x = y} g))
  ==> nsum t (\y. nsum {x | x IN s /\ f x = y} g) = nsum s g [sufficient]
  proof
    nsum s g = nsum (IMAGE f s) (\y. nsum {x | x IN s /\ f x = y} g)
    ==> nsum t (\y. nsum {x | x IN s /\ f x = y} g) = nsum s g [sufficient2]
    proof
      nsum t (\y. nsum {x | x IN s /\ f x = y} g) =
      nsum (IMAGE f s) (\y. nsum {x | x IN s /\ f x = y} g) [sufficient3]
      proof
        IMAGE f s SUBSET t /\
        (forall x.
             x IN t /\ ~(x IN IMAGE f s)
             ==> (\y. nsum {x | x IN s /\ f x = y} g) x = 0) [sufficient4]
        proof
          forall x.
              x IN t /\ ~(x IN IMAGE f s)
              ==> nsum {x' | x' IN s /\ f x' = x} g = 0 [sufficient5]
          proof
            let x be B;
            assume x IN t /\ ~(x IN IMAGE f s) [hyp2];
            forall x'. x' IN {x' | x' IN s /\ f x' = x} ==> g x' = 0 [sufficient6] by ASM SET_TAC [], hyp, hyp2;
          qed by MATCH_MP_TAC NSUM_EQ_0, sufficient6;
        qed by ASM_REWRITE_TAC [], hyp, sufficient5;
      qed by MATCH_MP_TAC NSUM_SUPERSET, sufficient4;
    qed by DISCH_THEN SUBST1_TAC, hyp, sufficient3;
  qed by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by MP_TAC
  (ISPECL
     [`f:A->B`; `g:A->num`; `s:A->bool`]
     NSUM_IMAGE_GEN), hyp, sufficient;
|miz}));;

let NSUM_GROUP_RELATION = Miz3_inline.prove
 (`!R:A->B->bool g s t.
         FINITE s /\
         (!x. x IN s ==> ?!y. y IN t /\ R x y)
         ==> nsum t (\y. nsum {x | x IN s /\ R x y} g) = nsum s g`,
  ("@binding:iterate.ml:1610:4:NSUM_GROUP_RELATION:0", {miz|!(R:A->B->bool) (g:A->num) (s:A->bool) (t:B->bool).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (!(x:A).
         (x:A) IN (s:A->bool)
         ==> (?!(y:B).
                  (y:B) IN (t:B->bool) /\ (R:A->B->bool) (x:A) (y:B)))
    ==> (nsum:(B->bool)->(B->num)->num) (t:B->bool)
        (\(y:B).
             (nsum:(A->bool)->(A->num)->num)
             {(x:A) | (x:A) IN (s:A->bool) /\
                      (R:A->B->bool) (x:A) (y:B)}
             (g:A->num)) =
        (nsum:(A->bool)->(A->num)->num) (s:A->bool) (g:A->num) [1]
proof
  !(t:B->bool) (R:A->B->bool) (s:A->bool) (g:A->num).
      (!(x:A).
           (x:A) IN (s:A->bool)
           ==> (?!(y:B).
                    (y:B) IN (t:B->bool) /\ (R:A->B->bool) (x:A) (y:B)))
      ==> (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (nsum:(B->bool)->(B->num)->num) (t:B->bool)
          (\(y:B).
               (nsum:(A->bool)->(A->num)->num)
               {(x:A) | (x:A) IN (s:A->bool) /\
                        (R:A->B->bool) (x:A) (y:B)}
               (g:A->num)) =
          (nsum:(A->bool)->(A->num)->num) (s:A->bool) (g:A->num) [2]
  proof
    let t be B->bool;
    let R be A->B->bool;
    let s be A->bool;
    let g be A->num;
    assume !(x:A).
               (x:A) IN (s:A->bool)
               ==> (?!(y:B).
                        (y:B) IN (t:B->bool) /\
                        (R:A->B->bool) (x:A) (y:B)) [3];
    assume (FINITE:(A->bool)->bool) (s:A->bool) [4];
    !(x:A).
        (x:A) IN (s:A->bool)
        ==> (@(y:B).
                 (y:B) IN (t:B->bool) /\ (R:A->B->bool) (x:A) (y:B)) IN
            (t:B->bool) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),4,3;
    !(x:B).
        (x:B) IN (t:B->bool)
        ==> (\(y:B).
                 (nsum:(A->bool)->(A->num)->num)
                 {(x:A) | (x:A) IN (s:A->bool) /\
                          (R:A->B->bool) (x:A) (y:B)}
                 (g:A->num))
            (x:B) =
            (\(y:B).
                 (nsum:(A->bool)->(A->num)->num)
                 {(x:A) | (x:A) IN (s:A->bool) /\
                          (@(y:B).
                               (y:B) IN (t:B->bool) /\
                               (R:A->B->bool) (x:A) (y:B)) =
                          (y:B)}
                 (g:A->num))
            (x:B) [6]
    proof
      let x be B;
      assume (x:B) IN (t:B->bool) [7];
      {(x':A) | (x':A) IN (s:A->bool) /\ (R:A->B->bool) (x':A) (x:B)} =
      {(x':A) | (x':A) IN (s:A->bool) /\
                (@(y:B).
                     (y:B) IN (t:B->bool) /\
                     (R:A->B->bool) (x':A) (y:B)) =
                (x:B)} [8]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM SET_TAC []),4,3,7;
      (nsum:(A->bool)->(A->num)->num)
      {(x':A) | (x':A) IN (s:A->bool) /\ (R:A->B->bool) (x':A) (x:B)} =
      (nsum:(A->bool)->(A->num)->num)
      {(x':A) | (x':A) IN (s:A->bool) /\
                (@(y:B).
                     (y:B) IN (t:B->bool) /\
                     (R:A->B->bool) (x':A) (y:B)) =
                (x:B)} [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),4,3,7,8;
      (nsum:(A->bool)->(A->num)->num)
      {(x':A) | (x':A) IN (s:A->bool) /\ (R:A->B->bool) (x':A) (x:B)}
      (g:A->num) =
      (nsum:(A->bool)->(A->num)->num)
      {(x':A) | (x':A) IN (s:A->bool) /\
                (@(y:B).
                     (y:B) IN (t:B->bool) /\
                     (R:A->B->bool) (x':A) (y:B)) =
                (x:B)}
      (g:A->num) [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_THM_TAC),4,3,7,9;
    qed
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [])),4,3,7,10;
    (nsum:(B->bool)->(B->num)->num) (t:B->bool)
    (\(y:B).
         (nsum:(A->bool)->(A->num)->num)
         {(x:A) | (x:A) IN (s:A->bool) /\ (R:A->B->bool) (x:A) (y:B)}
         (g:A->num)) =
    (nsum:(B->bool)->(B->num)->num) (t:B->bool)
    (\(y:B).
         (nsum:(A->bool)->(A->num)->num)
         {(x:A) | (x:A) IN (s:A->bool) /\
                  (@(y:B).
                       (y:B) IN (t:B->bool) /\
                       (R:A->B->bool) (x:A) (y:B)) =
                  (y:B)}
         (g:A->num)) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC NSUM_EQ),4,3,6;
    (nsum:(B->bool)->(B->num)->num) (t:B->bool)
    (\(y:B).
         (nsum:(A->bool)->(A->num)->num)
         {(x:A) | (x:A) IN (s:A->bool) /\
                  (@(y:B).
                       (y:B) IN (t:B->bool) /\
                       (R:A->B->bool) (x:A) (y:B)) =
                  (y:B)}
         (g:A->num)) =
    (nsum:(A->bool)->(A->num)->num) (s:A->bool) (g:A->num)
    ==> (nsum:(B->bool)->(B->num)->num) (t:B->bool)
        (\(y:B).
             (nsum:(A->bool)->(A->num)->num)
             {(x:A) | (x:A) IN (s:A->bool) /\
                      (R:A->B->bool) (x:A) (y:B)}
             (g:A->num)) =
        (nsum:(A->bool)->(A->num)->num) (s:A->bool) (g:A->num) [12]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),4,3,11;
    ((!(x:A).
          (x:A) IN (s:A->bool)
          ==> (@(y:B).
                   (y:B) IN (t:B->bool) /\ (R:A->B->bool) (x:A) (y:B)) IN
              (t:B->bool))
     ==> (nsum:(B->bool)->(B->num)->num) (t:B->bool)
         (\(y:B).
              (nsum:(A->bool)->(A->num)->num)
              {(x:A) | (x:A) IN (s:A->bool) /\
                       (@(y:B).
                            (y:B) IN (t:B->bool) /\
                            (R:A->B->bool) (x:A) (y:B)) =
                       (y:B)}
              (g:A->num)) =
         (nsum:(A->bool)->(A->num)->num) (s:A->bool) (g:A->num))
    ==> (nsum:(B->bool)->(B->num)->num) (t:B->bool)
        (\(y:B).
             (nsum:(A->bool)->(A->num)->num)
             {(x:A) | (x:A) IN (s:A->bool) /\
                      (R:A->B->bool) (x:A) (y:B)}
             (g:A->num)) =
        (nsum:(A->bool)->(A->num)->num) (s:A->bool) (g:A->num) [13]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ANTS_TAC),4,3,5,12;
    ((FINITE:(A->bool)->bool) (s:A->bool) /\
     (IMAGE:(A->B)->(A->bool)->B->bool)
     (\(x:A).
          @(y:B). (y:B) IN (t:B->bool) /\ (R:A->B->bool) (x:A) (y:B))
     (s:A->bool) SUBSET
     (t:B->bool)
     ==> (nsum:(B->bool)->(B->num)->num) (t:B->bool)
         (\(y:B).
              (nsum:(A->bool)->(A->num)->num)
              {(x:A) | (x:A) IN (s:A->bool) /\
                       (\(x:A).
                            @(y:B).
                                (y:B) IN (t:B->bool) /\
                                (R:A->B->bool) (x:A) (y:B))
                       (x:A) =
                       (y:B)}
              (g:A->num)) =
         (nsum:(A->bool)->(A->num)->num) (s:A->bool) (g:A->num))
    ==> (nsum:(B->bool)->(B->num)->num) (t:B->bool)
        (\(y:B).
             (nsum:(A->bool)->(A->num)->num)
             {(x:A) | (x:A) IN (s:A->bool) /\
                      (R:A->B->bool) (x:A) (y:B)}
             (g:A->num)) =
        (nsum:(A->bool)->(A->num)->num) (s:A->bool) (g:A->num) [14]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [SUBSET; FORALL_IN_IMAGE])),4,3,13;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "\\x:A. @y:B. y IN t /\\ R x y";
     parse_term "g:A->num";
     parse_term "s:A->bool";
     parse_term "t:B->bool"] NSUM_GROUP)),4,3,14;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let NSUM_SUBSET = Miz3_inline.prove
 (`!u v f. FINITE u /\ FINITE v /\ (!x:A. x IN (u DIFF v) ==> f(x) = 0)
           ==> nsum u f <= nsum v f`,
  ("@binding:iterate.ml:1624:4:NSUM_SUBSET:0", {miz|!(u:A->bool) v f. (FINITE u /\ FINITE v /\ (forall x. x IN u DIFF v ==> f x = 0)
==> nsum u f <= nsum v f)
proof
  let u v be A->bool;
  let f be A->num;
  assume FINITE u /\ FINITE v /\ (forall x. x IN u DIFF v ==> f x = 0) [hyp];
  nsum (u INTER v) f + nsum (u DIFF v) f <=
  nsum (u INTER v) f + nsum (v DIFF u) f [sufficient5] by (ASM_SIMP_TAC [NSUM_EQ_0] THEN ARITH_TAC), hyp;
  (DISJOINT (u INTER v) (u DIFF v)
   ==> nsum u f = nsum (u INTER v) f + nsum (u DIFF v) f)
  ==> (DISJOINT (u INTER v) (v DIFF u)
       ==> nsum v f = nsum (u INTER v) f + nsum (v DIFF u) f)
  ==> nsum u f <= nsum v f [sufficient4] by REPEAT (thenl_ ANTS_TAC [SET_TAC []; DISCH_THEN SUBST1_TAC]), hyp, sufficient5;
  (FINITE (u INTER v) /\
   FINITE (u DIFF v) /\
   DISJOINT (u INTER v) (u DIFF v)
   ==> nsum u f = nsum (u INTER v) f + nsum (u DIFF v) f)
  ==> (FINITE (u INTER v) /\
       FINITE (v DIFF u) /\
       DISJOINT (u INTER v) (v DIFF u)
       ==> nsum v f = nsum (u INTER v) f + nsum (v DIFF u) f)
  ==> nsum u f <= nsum v f [sufficient3] by ASM_SIMP_TAC [FINITE_DIFF; FINITE_INTER], hyp, sufficient4;
  (FINITE (u INTER v) /\
   FINITE (u DIFF v) /\
   DISJOINT (u INTER v) (u DIFF v)
   ==> nsum (u INTER v UNION u DIFF v) f =
       nsum (u INTER v) f + nsum (u DIFF v) f)
  ==> (FINITE (u INTER v) /\
       FINITE (v DIFF u) /\
       DISJOINT (u INTER v) (v DIFF u)
       ==> nsum (u INTER v UNION v DIFF u) f =
           nsum (u INTER v) f + nsum (v DIFF u) f)
  ==> nsum u f <= nsum v f [sufficient2] by REWRITE_TAC
    [SET_RULE `(u INTER v) UNION (u DIFF v) = u`;
    SET_RULE `(u INTER v) UNION (v DIFF u) = v`], sufficient3;
  (forall t.
       FINITE (u INTER v) /\ FINITE t /\ DISJOINT (u INTER v) t
       ==> nsum (u INTER v UNION t) f = nsum (u INTER v) f + nsum t f)
  ==> nsum u f <= nsum v f [sufficient] by DISCH_THEN
    (fun th ->
       then_ (MP_TAC (SPEC `v DIFF u :A->bool` th))
         (MP_TAC (SPEC `u DIFF v :A->bool` th))), hyp, sufficient2;
qed by MP_TAC
  (ISPECL [`f:A->num`; `u INTER v :A->bool`] NSUM_UNION), hyp, sufficient;
|miz}));;

let NSUM_SUBSET_SIMPLE = Miz3_inline.prove
 (`!u v f:A->num. FINITE v /\ u SUBSET v ==> nsum u f <= nsum v f`,
  ("@binding:iterate.ml:1637:4:NSUM_SUBSET_SIMPLE:0", {miz|!(u:A->bool) v f. (FINITE v /\ u SUBSET v ==> nsum u f <= nsum v f)
proof
  let u v be A->bool;
  let f be A->num;
  assume FINITE v /\ u SUBSET v [hyp];
  FINITE u /\ FINITE v /\ (forall x. x IN u DIFF v ==> f x = 0) [sufficient] by ASM_MESON_TAC [IN_DIFF; SUBSET; FINITE_SUBSET], hyp;
qed by MATCH_MP_TAC NSUM_SUBSET, sufficient;
|miz}));;

let NSUM_LE_GEN = Miz3_inline.prove
 (`!f g s. (!x:A. x IN s ==> f x <= g x) /\ FINITE {x | x IN s /\ ~(g x = 0)}
           ==> nsum s f <= nsum s g`,
  ("@binding:iterate.ml:1642:4:NSUM_LE_GEN:0", {miz|!(f:A->num) g s. ((forall x. x IN s ==> f x <= g x) /\ FINITE {x | x IN s /\ ~(g x = 0)}
==> nsum s f <= nsum s g)
proof
  let f g be A->num;
  let s be A->bool;
  assume (forall x. x IN s ==> f x <= g x) /\ FINITE {x | x IN s /\ ~(g x = 0)} [hyp];
  forall x. x IN s ==> f x <= g x [part] by MESON_TAC, hyp;
  FINITE {x | x IN s /\ ~(g x = 0)} [part2] by MESON_TAC, hyp;
  nsum (support (+) f s) f <= nsum (support (+) g s) g [sufficient]
  proof
    nsum {x | x IN s /\ ~(f x = 0)} f <= nsum {x | x IN s /\ ~(g x = 0)} g [sufficient2]
    proof
      nsum {x | x IN s /\ ~(f x = 0)} f <= nsum {x | x IN s /\ ~(g x = 0)} f /\
      nsum {x | x IN s /\ ~(g x = 0)} f <= nsum {x | x IN s /\ ~(g x = 0)} g [sufficient3]
      proof
        thus nsum {x | x IN s /\ ~(f x = 0)} f <= nsum {x | x IN s /\ ~(g x = 0)} f
        proof
          FINITE {x | x IN s /\ ~(f x = 0)} /\
          FINITE {x | x IN s /\ ~(g x = 0)} /\
          (forall x.
               x IN {x | x IN s /\ ~(f x = 0)} DIFF {x | x IN s /\ ~(g x = 0)}
               ==> f x = 0) [sufficient5]
          proof
            FINITE {x | x IN s /\ ~(f x = 0)} /\
            (forall x.
                 (x IN s /\ ~(f x = 0)) /\ ~(x IN s /\ ~(g x = 0)) ==> f x = 0) [sufficient6]
            proof
              thus FINITE {x | x IN s /\ ~(f x = 0)}
              proof
                {x | x IN s /\ ~(f x = 0)} SUBSET {x | x IN s /\ ~(g x = 0)} [sufficient7] by (REWRITE_TAC [SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC [LE]), part;
              qed by FIRST_X_ASSUM
                ((o) MATCH_MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ] FINITE_SUBSET))), part, part2, sufficient7;
              thus forall x. (x IN s /\ ~(f x = 0)) /\ ~(x IN s /\ ~(g x = 0)) ==> f x = 0 by ASM_MESON_TAC [LE], part, part2;
            end;
          qed by ASM_REWRITE_TAC [IN_ELIM_THM; IN_DIFF], part, part2, sufficient6;
        qed by MATCH_MP_TAC NSUM_SUBSET, sufficient5;
        thus nsum {x | x IN s /\ ~(g x = 0)} f <= nsum {x | x IN s /\ ~(g x = 0)} g
        proof
          FINITE {x | x IN s /\ ~(g x = 0)} /\
          (forall x. x IN {x | x IN s /\ ~(g x = 0)} ==> f x <= g x) [sufficient4] by ASM_SIMP_TAC [IN_ELIM_THM], part, part2;
        qed by MATCH_MP_TAC NSUM_LE, sufficient4;
      end;
    qed by TRANS_TAC LE_TRANS `nsum {x | x IN s /\ ~(g(x:A) = 0)} f`, part, part2, sufficient3;
  qed by REWRITE_TAC [support; NEUTRAL_ADD], sufficient2;
qed by ONCE_REWRITE_TAC [GSYM NSUM_SUPPORT], sufficient;
|miz}));;

let NSUM_MUL_BOUND = Miz3_inline.prove
 (`!a b s:A->bool.
        FINITE s
        ==> nsum s (\i. a i * b i) <= nsum s a * nsum s b`,
  ("@binding:iterate.ml:1657:4:NSUM_MUL_BOUND:0", {miz|!(a:A->num) b s. (FINITE s ==> nsum s (\i. a i * b i) <= nsum s a * nsum s b)
proof
  let a b be A->num;
  let s be A->bool;
  assume FINITE s [hyp];
  nsum s (\i. a i * b i) <= nsum s (\x. nsum s a * b x) [sufficient]
  proof
    FINITE s /\
    (forall x. x IN s ==> (\i. a i * b i) x <= (\x. nsum s a * b x) x) [sufficient2]
    proof
      forall x. x IN s ==> a x <= nsum s a \/ b x = 0 [sufficient3]
      proof
        now [sufficient4]
          let i be A;
          thus i IN s ==> a i <= nsum s a \/ b i = 0
          proof
            assume i IN s [hyp2];
            FINITE s /\ {i} SUBSET s [sufficient7] by ASM_SIMP_TAC [SING_SUBSET; IN_DIFF], hyp, hyp2;
            nsum {i} a <= nsum s a [sufficient6] by MATCH_MP_TAC NSUM_SUBSET_SIMPLE, sufficient7;
            a i <= nsum s a [sufficient5] by GEN_REWRITE_TAC LAND_CONV [GSYM NSUM_SING], hyp, hyp2, sufficient6;
          qed by DISJ1_TAC, hyp, hyp2, sufficient5;
        end;
      qed by X_GEN_TAC `i:A`, hyp, sufficient4;
    qed by ASM_REWRITE_TAC [LE_MULT_RCANCEL], hyp, sufficient3;
  qed by MATCH_MP_TAC NSUM_LE, sufficient2;
qed by REWRITE_TAC [GSYM NSUM_LMUL], sufficient;
|miz}));;

let NSUM_IMAGE_NONZERO = Miz3_inline.prove
 (`!d:B->num i:A->B s.
    FINITE s /\
    (!x y. x IN s /\ y IN s /\ ~(x = y) /\ i x = i y ==> d(i x) = 0)
    ==> nsum (IMAGE i s) d = nsum s (d o i)`,
  ("@binding:iterate.ml:1668:4:NSUM_IMAGE_NONZERO:0", {miz|!d (i:A->B) s. (FINITE s /\
(forall x y. x IN s /\ y IN s /\ ~(x = y) /\ i x = i y ==> d (i x) = 0)
==> nsum (IMAGE i s) d = nsum s (d o i))
proof
  monoidal (+) [sufficient2] by REWRITE_TAC [MONOIDAL_ADD];
  forall d (i :A->B) s.
      FINITE s /\
      (forall x y.
           x IN s /\ y IN s /\ ~(x = y) /\ (i :A->B) x = (i :A->B) y
           ==> d ((i :A->B) x) = neutral (+))
      ==> iterate (+) (IMAGE (i :A->B) s) d =
          iterate (+) s (d o (i :A->B)) [sufficient] by MATCH_MP_TAC ITERATE_IMAGE_NONZERO, sufficient2;
qed by REWRITE_TAC [GSYM NEUTRAL_ADD; nsum], sufficient;
|miz}));;

let NSUM_BIJECTION = Miz3_inline.prove
 (`!f p s:A->bool.
        (!x. x IN s ==> p(x) IN s) /\
        (!y. y IN s ==> ?!x. x IN s /\ p(x) = y)
        ==> nsum s f = nsum s (f o p)`,
  ("@binding:iterate.ml:1676:4:NSUM_BIJECTION:0", {miz|!(f:A->num) p s. ((forall x. x IN s ==> p x IN s) /\
(forall y. y IN s ==> (existsunique x. x IN s /\ p x = y))
==> nsum s f = nsum s (f o p))
proof
  monoidal (+) [sufficient2] by REWRITE_TAC [MONOIDAL_ADD];
  forall f p s.
      (forall (x :A). (x :A) IN s ==> p (x :A) IN s) /\
      (forall y.
           y IN s ==> (existsunique (x :A). (x :A) IN s /\ p (x :A) = y))
      ==> iterate (+) s f = iterate (+) s (f o p) [sufficient] by MATCH_MP_TAC ITERATE_BIJECTION, sufficient2;
qed by REWRITE_TAC [nsum], sufficient;
|miz}));;

let NSUM_NSUM_PRODUCT = Miz3_inline.prove
 (`!s:A->bool t:A->B->bool x.
        FINITE s /\ (!i. i IN s ==> FINITE(t i))
        ==> nsum s (\i. nsum (t i) (x i)) =
            nsum {i,j | i IN s /\ j IN t i} (\(i,j). x i j)`,
  ("@binding:iterate.ml:1684:4:NSUM_NSUM_PRODUCT:0", {miz|!s (t:A->B->bool) x. (FINITE s /\ (forall i. i IN s ==> FINITE (t i))
==> nsum s (\i. nsum (t i) (x i)) =
    nsum {i,j | i IN s /\ j IN t i} (\(i,j). x i j))
proof
  monoidal (+) [sufficient2] by REWRITE_TAC [MONOIDAL_ADD];
  forall s (t :A->B->bool) x.
      FINITE s /\ (forall i. i IN s ==> FINITE ((t :A->B->bool) i))
      ==> iterate (+) s (\i. iterate (+) ((t :A->B->bool) i) (x i)) =
          iterate (+) {i,j | i IN s /\ j IN (t :A->B->bool) i}
          (\(i,j). x i j) [sufficient] by MATCH_MP_TAC ITERATE_ITERATE_PRODUCT, sufficient2;
qed by REWRITE_TAC [nsum], sufficient;
|miz}));;

let NSUM_EQ_GENERAL = Miz3_inline.prove
 (`!s:A->bool t:B->bool f g h.
        (!y. y IN t ==> ?!x. x IN s /\ h(x) = y) /\
        (!x. x IN s ==> h(x) IN t /\ g(h x) = f x)
        ==> nsum s f = nsum t g`,
  ("@binding:iterate.ml:1692:4:NSUM_EQ_GENERAL:0", {miz|!(s:A->bool) (t:B->bool) f g h. ((forall y. y IN t ==> (existsunique x. x IN s /\ h x = y)) /\
(forall x. x IN s ==> h x IN t /\ g (h x) = f x)
==> nsum s f = nsum t g)
proof
  monoidal (+) [sufficient2] by REWRITE_TAC [MONOIDAL_ADD];
  forall s t f g h.
      (forall (y :B).
           (y :B) IN t
           ==> (existsunique (x :A). (x :A) IN s /\ h (x :A) = (y :B))) /\
      (forall (x :A).
           (x :A) IN s ==> h (x :A) IN t /\ g (h (x :A)) = f (x :A))
      ==> iterate (+) s f = iterate (+) t g [sufficient] by MATCH_MP_TAC ITERATE_EQ_GENERAL, sufficient2;
qed by REWRITE_TAC [nsum], sufficient;
|miz}));;

let NSUM_EQ_GENERAL_INVERSES = Miz3_inline.prove
 (`!s:A->bool t:B->bool f g h k.
        (!y. y IN t ==> k(y) IN s /\ h(k y) = y) /\
        (!x. x IN s ==> h(x) IN t /\ k(h x) = x /\ g(h x) = f x)
        ==> nsum s f = nsum t g`,
  ("@binding:iterate.ml:1700:4:NSUM_EQ_GENERAL_INVERSES:0", {miz|!(s:A->bool) (t:B->bool) f g h k. ((forall y. y IN t ==> k y IN s /\ h (k y) = y) /\
(forall x. x IN s ==> h x IN t /\ k (h x) = x /\ g (h x) = f x)
==> nsum s f = nsum t g)
proof
  monoidal (+) [sufficient2] by REWRITE_TAC [MONOIDAL_ADD];
  forall s t f g h (k :B->A).
      (forall y. y IN t ==> (k :B->A) y IN s /\ h ((k :B->A) y) = y) /\
      (forall x.
           x IN s ==> h x IN t /\ (k :B->A) (h x) = x /\ g (h x) = f x)
      ==> iterate (+) s f = iterate (+) t g [sufficient] by MATCH_MP_TAC ITERATE_EQ_GENERAL_INVERSES, sufficient2;
qed by REWRITE_TAC [nsum], sufficient;
|miz}));;

let NSUM_INJECTION = Miz3_inline.prove
 (`!f p s:A->bool.
        FINITE s /\
        (!x. x IN s ==> p x IN s) /\
        (!x y. x IN s /\ y IN s /\ p x = p y ==> x = y)
        ==> nsum s (f o p) = nsum s f`,
  ("@binding:iterate.ml:1708:4:NSUM_INJECTION:0", {miz|!(f:A->num) p s. (FINITE s /\
(forall x. x IN s ==> p x IN s) /\
(forall x y. x IN s /\ y IN s /\ p x = p y ==> x = y)
==> nsum s (f o p) = nsum s f)
proof
  monoidal (+) [sufficient2] by REWRITE_TAC [MONOIDAL_ADD];
  forall f p (s :A->bool).
      FINITE (s :A->bool) /\
      (forall x. x IN (s :A->bool) ==> p x IN (s :A->bool)) /\
      (forall x y.
           x IN (s :A->bool) /\ y IN (s :A->bool) /\ p x = p y ==> x = y)
      ==> iterate (+) (s :A->bool) (f o p) = iterate (+) (s :A->bool) f [sufficient] by MATCH_MP_TAC ITERATE_INJECTION, sufficient2;
qed by REWRITE_TAC [nsum], sufficient;
|miz}));;

let NSUM_UNION_NONZERO = Miz3_inline.prove
 (`!f s t:A->bool.
        FINITE s /\ FINITE t /\ (!x. x IN s INTER t ==> f(x) = 0)
        ==> nsum (s UNION t) f = nsum s f + nsum t f`,
  ("@binding:iterate.ml:1717:4:NSUM_UNION_NONZERO:0", {miz|!(f:A->num) s t. (FINITE s /\ FINITE t /\ (forall x. x IN s INTER t ==> f x = 0)
==> nsum (s UNION t) f = nsum s f + nsum t f)
proof
  monoidal (+) [sufficient2] by REWRITE_TAC [MONOIDAL_ADD];
  forall f (s :A->bool) t.
      FINITE (s :A->bool) /\
      FINITE t /\
      (forall x. x IN (s :A->bool) INTER t ==> f x = neutral (+))
      ==> iterate (+) ((s :A->bool) UNION t) f =
          iterate (+) (s :A->bool) f + iterate (+) t f [sufficient] by MATCH_MP_TAC ITERATE_UNION_NONZERO, sufficient2;
qed by REWRITE_TAC [nsum; GSYM NEUTRAL_ADD], sufficient;
|miz}));;

let NSUM_UNIONS_NONZERO = Miz3_inline.prove
 (`!f s. FINITE s /\ (!t:A->bool. t IN s ==> FINITE t) /\
         (!t1 t2 x. t1 IN s /\ t2 IN s /\ ~(t1 = t2) /\ x IN t1 /\ x IN t2
                    ==> f x = 0)
         ==> nsum (UNIONS s) f = nsum s (\t. nsum t f)`,
  ("@binding:iterate.ml:1724:4:NSUM_UNIONS_NONZERO:0", {miz|!(f:A->num) s. (FINITE s /\
(forall t. t IN s ==> FINITE t) /\
(forall t1 t2 x.
     t1 IN s /\ t2 IN s /\ ~(t1 = t2) /\ x IN t1 /\ x IN t2 ==> f x = 0)
==> nsum (UNIONS s) f = nsum s (\t. nsum t f))
proof
  let f be A->num;
  forall s.
      FINITE s
      ==> (forall t. t IN s ==> FINITE t) /\
          (forall t1 t2 x.
               t1 IN s /\ t2 IN s /\ ~(t1 = t2) /\ x IN t1 /\ x IN t2
               ==> f x = 0)
      ==> nsum (UNIONS s) f = nsum s (\t. nsum t f) [sufficient]
  proof
    ((forall (t :A->bool). (t :A->bool) IN {} ==> FINITE (t :A->bool)) /\
     (forall t1 t2 x.
          t1 IN {} /\ t2 IN {} /\ ~(t1 = t2) /\ x IN t1 /\ x IN t2
          ==> f x = 0)
     ==> nsum (UNIONS {}) f = nsum {} (\(t :A->bool). nsum (t :A->bool) f)) /\
    (forall x s.
         ((forall (t :A->bool). (t :A->bool) IN s ==> FINITE (t :A->bool)) /\
          (forall t1 t2 x.
               t1 IN s /\ t2 IN s /\ ~(t1 = t2) /\ x IN t1 /\ x IN t2
               ==> f x = 0)
          ==> nsum (UNIONS s) f =
              nsum s (\(t :A->bool). nsum (t :A->bool) f)) /\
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
                  ==> f x' = 0)
         ==> nsum (UNIONS (x INSERT s)) f =
             nsum (x INSERT s) (\(t :A->bool). nsum (t :A->bool) f)) [sufficient2]
    proof
      forall x s.
          ((forall t. t IN s ==> FINITE t) /\
           (forall t1 t2 x.
                t1 IN s /\ t2 IN s /\ ~(t1 = t2) /\ x IN t1 /\ x IN t2
                ==> f x = 0)
           ==> nsum (UNIONS s) f = nsum s (\t. nsum t f)) /\
          ~(x IN s) /\
          FINITE s
          ==> (forall t. t = x \/ t IN s ==> FINITE t) /\
              (forall t1 t2 x'.
                   (t1 = x \/ t1 IN s) /\
                   (t2 = x \/ t2 IN s) /\
                   ~(t1 = t2) /\
                   x' IN t1 /\
                   x' IN t2
                   ==> f x' = 0)
          ==> nsum (x UNION UNIONS s) f = nsum (x INSERT s) (\t. nsum t f) [sufficient3]
      proof
        now [sufficient4]
          let t be A->bool;
          let s be (A->bool)->bool;
          thus ((forall t. t IN s ==> FINITE t) /\
           (forall t1 t2 x.
                t1 IN s /\ t2 IN s /\ ~(t1 = t2) /\ x IN t1 /\ x IN t2
                ==> f x = 0)
           ==> nsum (UNIONS s) f = nsum s (\t. nsum t f)) /\
          ~(t IN s) /\
          FINITE s
          ==> (forall t'. t' = t \/ t' IN s ==> FINITE t') /\
              (forall t1 t2 x.
                   (t1 = t \/ t1 IN s) /\
                   (t2 = t \/ t2 IN s) /\
                   ~(t1 = t2) /\
                   x IN t1 /\
                   x IN t2
                   ==> f x = 0)
          ==> nsum (t UNION UNIONS s) f = nsum (t INSERT s) (\t. nsum t f)
          proof
            now [sufficient5]
              assume forall t'. t' = t \/ t' IN s ==> FINITE t' [hyp];
              assume forall t1 t2 x.
                  (t1 = t \/ t1 IN s) /\
                  (t2 = t \/ t2 IN s) /\
                  ~(t1 = t2) /\
                  x IN t1 /\
                  x IN t2
                  ==> f x = 0 [hyp2];
              thus ((forall t. t IN s ==> FINITE t) /\
               (forall t1 t2 x.
                    t1 IN s /\ t2 IN s /\ ~(t1 = t2) /\ x IN t1 /\ x IN t2
                    ==> f x = 0)
               ==> nsum (UNIONS s) f = nsum s (\t. nsum t f)) /\
              ~(t IN s) /\
              FINITE s
              ==> nsum (t UNION UNIONS s) f = nsum (t INSERT s) (\t. nsum t f)
              proof
                ((forall t. t IN s ==> FINITE t) /\
                 (forall t1 t2 x.
                      t1 IN s /\ t2 IN s /\ ~(t1 = t2) /\ x IN t1 /\ x IN t2
                      ==> f x = 0)
                 ==> nsum (UNIONS s) f = nsum s (\t. nsum t f))
                ==> ~(t IN s) /\ FINITE s
                ==> nsum (t UNION UNIONS s) f = nsum (t INSERT s) (\t. nsum t f) [sufficient6]
                proof
                  ((forall t1 t2 x.
                        t1 IN s /\ t2 IN s /\ ~(t1 = t2) /\ x IN t1 /\ x IN t2
                        ==> f x = 0)
                   ==> nsum (UNIONS s) f = nsum s (\t. nsum t f))
                  ==> ~(t IN s) /\ FINITE s
                  ==> nsum (t UNION UNIONS s) f = nsum t f + nsum s (\t. nsum t f) [sufficient7]
                  proof
                    forall t1 t2 x.
                        t1 IN s /\ t2 IN s /\ ~(t1 = t2) /\ x IN t1 /\ x IN t2 ==> f x = 0 [first] by ASM_MESON_TAC [], hyp, hyp2;
                    nsum (UNIONS s) f = nsum s (\t. nsum t f)
                    ==> ~(t IN s) /\ FINITE s
                    ==> nsum (t UNION UNIONS s) f = nsum t f + nsum s (\t. nsum t f) [second]
                    proof
                      ~(t IN s) /\ FINITE s
                      ==> nsum (t UNION UNIONS s) f = nsum t f + nsum (UNIONS s) f [sufficient8]
                      proof
                        assume ~(t IN s) /\ FINITE s [hyp3];
                        FINITE t /\
                        FINITE (UNIONS s) /\
                        (forall x. x IN t INTER UNIONS s ==> f x = 0) [sufficient9] by (ASM_SIMP_TAC [FINITE_UNIONS; IN_INTER; IN_UNIONS] THEN ASM_MESON_TAC []), hyp, hyp2, hyp3;
                      qed by MATCH_MP_TAC NSUM_UNION_NONZERO, sufficient9;
                    qed by DISCH_THEN ((o) SUBST_ALL_TAC SYM), hyp, hyp2, sufficient8;
                  qed by ANTS_TAC, hyp, hyp2, first, second;
                qed by ASM_SIMP_TAC [NSUM_CLAUSES], hyp, hyp2, sufficient7;
              qed by ONCE_REWRITE_TAC [IMP_CONJ], sufficient6;
            end;
          qed by DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th)), sufficient5;
        end;
      qed by MAP_EVERY X_GEN_TAC [`t:A->bool`; `s:(A->bool)->bool`], sufficient4;
    qed by REWRITE_TAC [UNIONS_0; UNIONS_INSERT; NSUM_CLAUSES; IN_INSERT], sufficient3;
  qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by ONCE_REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let NSUM_CASES = Miz3_inline.prove
 (`!s P f g. FINITE s
             ==> nsum s (\x:A. if P x then f x else g x) =
                 nsum {x | x IN s /\ P x} f + nsum {x | x IN s /\ ~P x} g`,
  ("@binding:iterate.ml:1739:4:NSUM_CASES:0", {miz|!(s:A->bool) P f g. (FINITE s
==> nsum s (\x. if P x then f x else g x) =
    nsum {x | x IN s /\ P x} f + nsum {x | x IN s /\ ~P x} g)
proof
  monoidal (+) [sufficient2] by REWRITE_TAC [MONOIDAL_ADD];
  forall (s :A->bool) P f g.
      FINITE (s :A->bool)
      ==> iterate (+) (s :A->bool) (\x. if P x then f x else g x) =
          iterate (+) {x | x IN (s :A->bool) /\ P x} f +
          iterate (+) {x | x IN (s :A->bool) /\ ~P x} g [sufficient] by MATCH_MP_TAC ITERATE_CASES, sufficient2;
qed by REWRITE_TAC [nsum; GSYM NEUTRAL_ADD], sufficient;
|miz}));;

let NSUM_CLOSED = Miz3_inline.prove
 (`!P f:A->num s.
        P(0) /\ (!x y. P x /\ P y ==> P(x + y)) /\ (!a. a IN s ==> P(f a))
        ==> P(nsum s f)`,
  ("@binding:iterate.ml:1746:4:NSUM_CLOSED:0", {miz|!P (f:A->num) s. (P 0 /\
(forall x y. P x /\ P y ==> P (x + y)) /\
(forall a. a IN s ==> P (f a))
==> P (nsum s f))
proof
  let P be num->bool;
  let f be A->num;
  let s be A->bool;
  assume P 0 /\
  (forall x y. P x /\ P y ==> P (x + y)) /\
  (forall a. a IN s ==> P (f a)) [hyp];
  (forall P.
       P (neutral (+)) /\ (forall x y. P x /\ P y ==> P (x + y))
       ==> (forall f s.
                (forall (x :A).
                     (x :A) IN s /\ ~(f (x :A) = neutral (+))
                     ==> P (f (x :A)))
                ==> P (iterate (+) s f)))
  ==> P (nsum s f) [sufficient] by (DISCH_THEN ((o) MP_TAC (SPEC `P:num->bool`)) THEN ASM_SIMP_TAC [NEUTRAL_ADD; GSYM nsum]), hyp;
qed by MP_TAC (MATCH_MP ITERATE_CLOSED MONOIDAL_ADD), hyp, sufficient;
|miz}));;

let NSUM_RELATED = Miz3_inline.prove
 (`!R (f:A->num) g s.
        R 0 0 /\
        (!m n m' n'. R m n /\ R m' n' ==> R (m + m') (n + n')) /\
        FINITE s /\ (!x. x IN s ==> R (f x) (g x))
        ==> R (nsum s f) (nsum s g)`,
  ("@binding:iterate.ml:1754:4:NSUM_RELATED:0", {miz|!R (f:A->num) g s. (R 0 0 /\
(forall m n m' n'. R m n /\ R m' n' ==> R (m + m') (n + n')) /\
FINITE s /\
(forall x. x IN s ==> R (f x) (g x))
==> R (nsum s f) (nsum s g))
proof
  forall R.
      R 0 0
      ==> (forall m n.
               R m n ==> (forall m' n'. R m' n' ==> R (m + m') (n + n')))
      ==> (forall f g (s :A->bool).
               FINITE (s :A->bool)
               ==> (forall x. x IN (s :A->bool) ==> R (f x) (g x))
               ==> R (nsum (s :A->bool) f) (nsum (s :A->bool) g)) [sufficient]
  proof
    let R be num->num->bool;
    assume R 0 0 [hyp];
    assume forall m n. R m n ==> (forall m' n'. R m' n' ==> R (m + m') (n + n')) [hyp2];
    (R (neutral (+)) (neutral (+)) /\
     (forall x1 y1 x2 y2. R x1 x2 /\ R y1 y2 ==> R (x1 + y1) (x2 + y2))
     ==> (forall f g (s :A->bool).
              FINITE (s :A->bool) /\
              (forall x. x IN (s :A->bool) ==> R (f x) (g x))
              ==> R (iterate (+) (s :A->bool) f)
                  (iterate (+) (s :A->bool) g)))
    ==> (forall f g (s :A->bool).
             FINITE (s :A->bool)
             ==> (forall x. x IN (s :A->bool) ==> R (f x) (g x))
             ==> R (nsum (s :A->bool) f) (nsum (s :A->bool) g)) [sufficient2] by (ASM_REWRITE_TAC [GSYM nsum; NEUTRAL_ADD] THEN ASM_MESON_TAC []), hyp, hyp2;
  qed by MP_TAC
    (ISPEC `R:num->num->bool`
       (MATCH_MP ITERATE_RELATED MONOIDAL_ADD)), hyp, hyp2, sufficient2;
qed by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let NSUM_CLOSED_NONEMPTY = Miz3_inline.prove
 (`!P f:A->num s.
        FINITE s /\ ~(s = {}) /\
        (!x y. P x /\ P y ==> P(x + y)) /\ (!a. a IN s ==> P(f a))
        ==> P(nsum s f)`,
  ("@binding:iterate.ml:1766:4:NSUM_CLOSED_NONEMPTY:0", {miz|!P (f:A->num) s. (FINITE s /\
~(s = {}) /\
(forall x y. P x /\ P y ==> P (x + y)) /\
(forall a. a IN s ==> P (f a))
==> P (nsum s f))
proof
  let P be num->bool;
  let f be A->num;
  let s be A->bool;
  assume FINITE s /\
  ~(s = {}) /\
  (forall x y. P x /\ P y ==> P (x + y)) /\
  (forall a. a IN s ==> P (f a)) [hyp];
  (forall P.
       (forall x y. P x /\ P y ==> P (x + y))
       ==> (forall f (s :A->bool).
                FINITE (s :A->bool) /\
                ~((s :A->bool) = {}) /\
                (forall x. x IN (s :A->bool) ==> P (f x))
                ==> P (iterate (+) (s :A->bool) f)))
  ==> P (nsum (s :A->bool) f) [sufficient] by (DISCH_THEN ((o) MP_TAC (SPEC `P:num->bool`)) THEN ASM_SIMP_TAC [NEUTRAL_ADD; GSYM nsum]), hyp;
qed by MP_TAC (MATCH_MP ITERATE_CLOSED_NONEMPTY MONOIDAL_ADD), hyp, sufficient;
|miz}));;

let NSUM_RELATED_NONEMPTY = Miz3_inline.prove
 (`!R (f:A->num) g s.
        (!m n m' n'. R m n /\ R m' n' ==> R (m + m') (n + n')) /\
        FINITE s /\ ~(s = {}) /\ (!x. x IN s ==> R (f x) (g x))
        ==> R (nsum s f) (nsum s g)`,
  ("@binding:iterate.ml:1776:4:NSUM_RELATED_NONEMPTY:0", {miz|!R (f:A->num) g s. ((forall m n m' n'. R m n /\ R m' n' ==> R (m + m') (n + n')) /\
FINITE s /\
~(s = {}) /\
(forall x. x IN s ==> R (f x) (g x))
==> R (nsum s f) (nsum s g))
proof
  forall R.
      (forall m n.
           R m n ==> (forall m' n'. R m' n' ==> R (m + m') (n + n')))
      ==> (forall f g (s :A->bool).
               FINITE (s :A->bool)
               ==> ~((s :A->bool) = {})
               ==> (forall x. x IN (s :A->bool) ==> R (f x) (g x))
               ==> R (nsum (s :A->bool) f) (nsum (s :A->bool) g)) [sufficient]
  proof
    let R be num->num->bool;
    assume forall m n. R m n ==> (forall m' n'. R m' n' ==> R (m + m') (n + n')) [hyp];
    ((forall x1 y1 x2 y2. R x1 x2 /\ R y1 y2 ==> R (x1 + y1) (x2 + y2))
     ==> (forall f g (s :A->bool).
              FINITE (s :A->bool) /\
              ~((s :A->bool) = {}) /\
              (forall x. x IN (s :A->bool) ==> R (f x) (g x))
              ==> R (iterate (+) (s :A->bool) f)
                  (iterate (+) (s :A->bool) g)))
    ==> (forall f g (s :A->bool).
             FINITE (s :A->bool)
             ==> ~((s :A->bool) = {})
             ==> (forall x. x IN (s :A->bool) ==> R (f x) (g x))
             ==> R (nsum (s :A->bool) f) (nsum (s :A->bool) g)) [sufficient2] by (ASM_REWRITE_TAC [GSYM nsum; NEUTRAL_ADD] THEN ASM_MESON_TAC []), hyp;
  qed by MP_TAC
    (ISPEC `R:num->num->bool`
       (MATCH_MP ITERATE_RELATED_NONEMPTY MONOIDAL_ADD)), hyp, sufficient2;
qed by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let NSUM_ADD_NUMSEG = Miz3_inline.prove
 (`!f g m n. nsum(m..n) (\i. f(i) + g(i)) = nsum(m..n) f + nsum(m..n) g`,
  ("@binding:iterate.ml:1787:4:NSUM_ADD_NUMSEG:0", {miz|forall f g m n.
    nsum (m..n) (\i. f i + g i) = nsum (m..n) f + nsum (m..n) g by SIMP_TAC [NSUM_ADD; FINITE_NUMSEG];
|miz}));;

let NSUM_LE_NUMSEG = Miz3_inline.prove
 (`!f g m n. (!i. m <= i /\ i <= n ==> f(i) <= g(i))
             ==> nsum(m..n) f <= nsum(m..n) g`,
  ("@binding:iterate.ml:1791:4:NSUM_LE_NUMSEG:0", {miz|forall f g m n.
    (forall i. m <= i /\ i <= n ==> f i <= g i)
    ==> nsum (m..n) f <= nsum (m..n) g by SIMP_TAC [NSUM_LE; FINITE_NUMSEG; IN_NUMSEG];
|miz}));;

let NSUM_EQ_NUMSEG = Miz3_inline.prove
 (`!f g m n. (!i. m <= i /\ i <= n ==> (f(i) = g(i)))
             ==> (nsum(m..n) f = nsum(m..n) g)`,
  ("@binding:iterate.ml:1796:4:NSUM_EQ_NUMSEG:0", {miz|forall f g m n.
    (forall i. m <= i /\ i <= n ==> f i = g i)
    ==> nsum (m..n) f = nsum (m..n) g by MESON_TAC [NSUM_EQ; FINITE_NUMSEG; IN_NUMSEG];
|miz}));;

let NSUM_CONST_NUMSEG = Miz3_inline.prove
 (`!c m n. nsum(m..n) (\n. c) = ((n + 1) - m) * c`,
  ("@binding:iterate.ml:1801:4:NSUM_CONST_NUMSEG:0", {miz|forall c m n. nsum (m..n) (\n. c) = ((n + 1) - m) * c by SIMP_TAC [NSUM_CONST; FINITE_NUMSEG; CARD_NUMSEG];
|miz}));;

let NSUM_EQ_0_NUMSEG = Miz3_inline.prove
 (`!f m n. (!i. m <= i /\ i <= n ==> (f(i) = 0)) ==> (nsum(m..n) f = 0)`,
  ("@binding:iterate.ml:1805:4:NSUM_EQ_0_NUMSEG:0", {miz|forall f m n.
    (forall i. m <= i /\ i <= n ==> f i = 0) ==> nsum (m..n) f = 0 by SIMP_TAC [NSUM_EQ_0; IN_NUMSEG];
|miz}));;

let NSUM_EQ_0_IFF_NUMSEG = Miz3_inline.prove
 (`!f m n. nsum (m..n) f = 0 <=> !i. m <= i /\ i <= n ==> f i = 0`,
  ("@binding:iterate.ml:1809:4:NSUM_EQ_0_IFF_NUMSEG:0", {miz|forall f m n.
    nsum (m..n) f = 0 <=> (forall i. m <= i /\ i <= n ==> f i = 0) by SIMP_TAC [NSUM_EQ_0_IFF; FINITE_NUMSEG; IN_NUMSEG];
|miz}));;

let NSUM_TRIV_NUMSEG = Miz3_inline.prove
 (`!f m n. n < m ==> (nsum(m..n) f = 0)`,
  ("@binding:iterate.ml:1813:4:NSUM_TRIV_NUMSEG:0", {miz|forall f m n. n < m ==> nsum (m..n) f = 0 by MESON_TAC [NSUM_EQ_0_NUMSEG; LE_TRANS; NOT_LT];
|miz}));;

let NSUM_SING_NUMSEG = Miz3_inline.prove
 (`!f n. nsum(n..n) f = f(n)`,
  ("@binding:iterate.ml:1817:4:NSUM_SING_NUMSEG:0", {miz|forall f n. nsum (n..n) f = f n by SIMP_TAC [NSUM_SING; NUMSEG_SING];
|miz}));;

let NSUM_CLAUSES_NUMSEG = Miz3_inline.prove
 (`(!m. nsum(m..0) f = if m = 0 then f(0) else 0) /\
   (!m n. nsum(m..SUC n) f = if m <= SUC n then nsum(m..n) f + f(SUC n)
                             else nsum(m..n) f)`,
  ("@binding:iterate.ml:1821:4:NSUM_CLAUSES_NUMSEG:0", {miz|parameter f be num->num;
(forall m. nsum (m..0) f = (if m = 0 then f 0 else 0)) /\
(forall m n.
     nsum (m..SUC n) f =
     (if m <= SUC n then nsum (m..n) f + f (SUC n) else nsum (m..n) f)) by (MP_TAC (MATCH_MP ITERATE_CLAUSES_NUMSEG MONOIDAL_ADD) THEN REWRITE_TAC [NEUTRAL_ADD; nsum]);
|miz}));;

let NSUM_CLAUSES_NUMSEG_LT = Miz3_inline.prove
 (`nsum {i | i < 0} f = 0 /\
   (!k. nsum {i | i < SUC k} f = nsum {i | i < k} f + f k)`,
  ("@binding:iterate.ml:1828:4:NSUM_CLAUSES_NUMSEG_LT:0", {miz|parameter f be num->num;
nsum {i | i < 0} f = 0 /\
(forall k. nsum {i | i < SUC k} f = nsum {i | i < k} f + f k) by (MP_TAC (MATCH_MP ITERATE_CLAUSES_NUMSEG_LT MONOIDAL_ADD) THEN REWRITE_TAC [NEUTRAL_ADD; nsum]);
|miz}));;

let NSUM_CLAUSES_NUMSEG_LE = Miz3_inline.prove
 (`nsum {i | i <= 0} f = f 0 /\
   (!k. nsum {i | i <= SUC k} f = nsum {i | i <= k} f + f(SUC k))`,
  ("@binding:iterate.ml:1834:4:NSUM_CLAUSES_NUMSEG_LE:0", {miz|parameter f be num->num;
nsum {i | i <= 0} f = f 0 /\
(forall k. nsum {i | i <= SUC k} f = nsum {i | i <= k} f + f (SUC k)) by (MP_TAC (MATCH_MP ITERATE_CLAUSES_NUMSEG_LE MONOIDAL_ADD) THEN REWRITE_TAC [NEUTRAL_ADD; nsum]);
|miz}));;

let NSUM_SWAP_NUMSEG = Miz3_inline.prove
 (`!a b c d f.
     nsum(a..b) (\i. nsum(c..d) (f i)) =
     nsum(c..d) (\j. nsum(a..b) (\i. f i j))`,
  ("@binding:iterate.ml:1840:4:NSUM_SWAP_NUMSEG:0", {miz|forall a b c d f.
    nsum (a..b) (\i. nsum (c..d) (f i)) =
    nsum (c..d) (\j. nsum (a..b) (\i. f i j))
proof
  let a b c d be num;
  let f be num->num->num;
  FINITE (a..b) /\ FINITE (c..d) [sufficient] by REWRITE_TAC [FINITE_NUMSEG];
qed by MATCH_MP_TAC NSUM_SWAP, sufficient;
|miz}));;

let NSUM_ADD_SPLIT = Miz3_inline.prove
 (`!f m n p.
        m <= n + 1 ==> (nsum (m..(n+p)) f = nsum(m..n) f + nsum(n+1..n+p) f)`,
  ("@binding:iterate.ml:1846:4:NSUM_ADD_SPLIT:0", {miz|forall f m n p.
    m <= n + 1
    ==> nsum (m..n + p) f = nsum (m..n) f + nsum (n + 1..n + p) f by SIMP_TAC
  [NUMSEG_ADD_SPLIT;
  NSUM_UNION;
  DISJOINT_NUMSEG;
  FINITE_NUMSEG;
  ARITH_RULE `x < x + 1`];
|miz}));;

let NSUM_OFFSET = Miz3_inline.prove
 (`!p f m n. nsum(m+p..n+p) f = nsum(m..n) (\i. f(i + p))`,
  ("@binding:iterate.ml:1852:4:NSUM_OFFSET:0", {miz|forall p f m n. nsum (m + p..n + p) f = nsum (m..n) (\i. f (i + p)) by (SIMP_TAC [NUMSEG_OFFSET_IMAGE; NSUM_IMAGE; EQ_ADD_RCANCEL; FINITE_NUMSEG] THEN REWRITE_TAC [o_DEF]);
|miz}));;

let NSUM_OFFSET_0 = Miz3_inline.prove
 (`!f m n. m <= n ==> (nsum(m..n) f = nsum(0..n-m) (\i. f(i + m)))`,
  ("@binding:iterate.ml:1857:4:NSUM_OFFSET_0:0", {miz|forall f m n.
    m <= n ==> nsum (m..n) f = nsum (0..n - m) (\i. f (i + m)) by SIMP_TAC [GSYM NSUM_OFFSET; ADD_CLAUSES; SUB_ADD];
|miz}));;

let NSUM_CLAUSES_LEFT = Miz3_inline.prove
 (`!f m n. m <= n ==> nsum(m..n) f = f(m) + nsum(m+1..n) f`,
  ("@binding:iterate.ml:1861:4:NSUM_CLAUSES_LEFT:0", {miz|forall f m n. m <= n ==> nsum (m..n) f = f m + nsum (m + 1..n) f by (SIMP_TAC [GSYM NUMSEG_LREC; NSUM_CLAUSES; FINITE_NUMSEG; IN_NUMSEG] THEN ARITH_TAC);
|miz}));;

let NSUM_CLAUSES_RIGHT = Miz3_inline.prove
 (`!f m n. 0 < n /\ m <= n ==> nsum(m..n) f = nsum(m..n-1) f + f(n)`,
  ("@binding:iterate.ml:1866:4:NSUM_CLAUSES_RIGHT:0", {miz|forall f m n.
    0 < n /\ m <= n ==> nsum (m..n) f = nsum (m..n - 1) f + f n
proof
  let f be num->num;
  let m be num;
  0 < 0 /\ m <= 0 ==> nsum (m..0) f = nsum (m..0 - 1) f + f 0 [base] by SIMP_TAC [LT_REFL; NSUM_CLAUSES_NUMSEG; SUC_SUB1];
  now [step]
    let n be num;
    thus 0 < SUC n /\ m <= SUC n
    ==> nsum (m..SUC n) f = nsum (m..SUC n - 1) f + f (SUC n) by SIMP_TAC [LT_REFL; NSUM_CLAUSES_NUMSEG; SUC_SUB1];
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let NSUM_PAIR = Miz3_inline.prove
 (`!f m n. nsum(2*m..2*n+1) f = nsum(m..n) (\i. f(2*i) + f(2*i+1))`,
  ("@binding:iterate.ml:1871:4:NSUM_PAIR:0", {miz|forall f m n.
    nsum (2 * m..2 * n + 1) f =
    nsum (m..n) (\i. f (2 * i) + f (2 * i + 1)) by (MP_TAC (MATCH_MP ITERATE_PAIR MONOIDAL_ADD) THEN REWRITE_TAC [nsum; NEUTRAL_ADD]);
|miz}));;

let NSUM_REFLECT = Miz3_inline.prove
 (`!x m n. nsum(m..n) x = if n < m then 0 else nsum(0..n-m) (\i. x(n - i))`,
  ("@binding:iterate.ml:1876:4:NSUM_REFLECT:0", {miz|forall x m n.
    nsum (m..n) x =
    (if n < m then 0 else nsum (0..n - m) (\i. x (n - i)))
proof
  let x be num->num;
  let m n be num;
  iterate (+) (m..n) x =
  (if n < m then 0 else iterate (+) (0..n - m) (\i. x (n - i))) [sufficient] by (GEN_REWRITE_TAC LAND_CONV [MATCH_MP ITERATE_REFLECT MONOIDAL_ADD] THEN REWRITE_TAC [NEUTRAL_ADD]);
qed by REWRITE_TAC [nsum], sufficient;
|miz}));;

let MOD_NSUM_MOD = Miz3_inline.prove
 (`!f:A->num n s.
        FINITE s ==> (nsum s f) MOD n = nsum s (\i. f(i) MOD n) MOD n`,
  ("@binding:iterate.ml:1882:4:MOD_NSUM_MOD:0", {miz|!(f:A->num) n s. (FINITE s ==> nsum s f MOD n = nsum s (\i. f i MOD n) MOD n)
proof
  let f be A->num;
  let n be num;
  cases;
  suppose n = 0 [case_hyp];
  qed by ASM_REWRITE_TAC [MOD_ZERO; ETA_AX], case_hyp;
  suppose ~(n = 0) [case_hyp2];
    nsum {} f MOD n = nsum {} (\i. f i MOD n) MOD n /\
    (forall x s.
         nsum s f MOD n = nsum s (\i. f i MOD n) MOD n /\
         ~(x IN s) /\
         FINITE s
         ==> nsum (x INSERT s) f MOD n =
             nsum (x INSERT s) (\i. f i MOD n) MOD n) [sufficient]
    proof
      forall x s.
          nsum s f MOD n = nsum s (\i. f i MOD n) MOD n /\
          ~(x IN s) /\
          FINITE s
          ==> (f x + nsum s f) MOD n =
              (f x MOD n + nsum s (\i. f i MOD n)) MOD n [sufficient2]
      proof
        let x be A;
        let s be A->bool;
        assume nsum s f MOD n = nsum s (\i. f i MOD n) MOD n /\ ~(x IN s) /\ FINITE s [hyp];
        (f x MOD n + nsum s (\i. f i MOD n) MOD n) MOD n =
        (f x MOD n + nsum s (\i. f i MOD n)) MOD n [sufficient4] by (ONCE_REWRITE_TAC [GSYM MOD_ADD_MOD] THEN REWRITE_TAC [MOD_MOD_REFL]), case_hyp2, hyp;
        (f x MOD n + nsum s f MOD n) MOD n =
        (f x MOD n + nsum s (\i. f i MOD n)) MOD n [sufficient3] by ASM_REWRITE_TAC [], case_hyp2, hyp, sufficient4;
      qed by GEN_REWRITE_TAC LAND_CONV [GSYM MOD_ADD_MOD], case_hyp2, hyp, sufficient3;
    qed by SIMP_TAC [NSUM_CLAUSES], case_hyp2, sufficient2;
  qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
end;
|miz}));;

let MOD_NSUM_MOD_NUMSEG = Miz3_inline.prove
 (`!f a b n.
        (nsum(a..b) f) MOD n = nsum(a..b) (\i. f i MOD n) MOD n`,
  ("@binding:iterate.ml:1892:4:MOD_NSUM_MOD_NUMSEG:0", {miz|forall f a b n. nsum (a..b) f MOD n = nsum (a..b) (\i. f i MOD n) MOD n by MESON_TAC [MOD_NSUM_MOD; FINITE_NUMSEG];
|miz}));;

let CONG_NSUM = Miz3_inline.prove
 (`!n (f:A->num) g s.
        FINITE s /\ (!x. x IN s ==> (f x == g x) (mod n))
        ==> (nsum s f == nsum s g) (mod n)`,
  ("@binding:iterate.ml:1897:4:CONG_NSUM:0", {miz|!(n:num) (f:A->num) (g:A->num) (s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (!(x:A).
         (x:A) IN (s:A->bool)
         ==> ((f:A->num) (x:A) == (g:A->num) (x:A))
             ((num_mod:num->num->num->bool) (n:num)))
    ==> ((nsum:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num) ==
         (nsum:(A->bool)->(A->num)->num) (s:A->bool) (g:A->num))
        ((num_mod:num->num->num->bool) (n:num)) [1]
proof
  !(f:A->num) (g:A->num) (s:A->bool) (n:num).
      (!(x:A).
           (x:A) IN (s:A->bool)
           ==> ((f:A->num) (x:A) == (g:A->num) (x:A))
               ((num_mod:num->num->num->bool) (n:num)))
      ==> (FINITE:(A->bool)->bool) (s:A->bool)
      ==> ((nsum:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num) ==
           (nsum:(A->bool)->(A->num)->num) (s:A->bool) (g:A->num))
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
    (0 == 0) ((num_mod:num->num->num->bool) (n:num)) /\
    (!(m:num) (n':num) (m':num) (n'':num).
         ((m:num) == (n':num)) ((num_mod:num->num->num->bool) (n:num)) /\
         ((m':num) == (n'':num))
         ((num_mod:num->num->num->bool) (n:num))
         ==> ((m:num) + (m':num) == (n':num) + (n'':num))
             ((num_mod:num->num->num->bool) (n:num))) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC NUMBER_RULE),4,3;
    ((0 == 0) ((num_mod:num->num->num->bool) (n:num)) /\
     (!(m:num) (n':num) (m':num) (n'':num).
          ((m:num) == (n':num)) ((num_mod:num->num->num->bool) (n:num)) /\
          ((m':num) == (n'':num))
          ((num_mod:num->num->num->bool) (n:num))
          ==> ((m:num) + (m':num) == (n':num) + (n'':num))
              ((num_mod:num->num->num->bool) (n:num)))
     ==> ((nsum:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num) ==
          (nsum:(A->bool)->(A->num)->num) (s:A->bool) (g:A->num))
         ((num_mod:num->num->num->bool) (n:num)))
    ==> ((nsum:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num) ==
         (nsum:(A->bool)->(A->num)->num) (s:A->bool) (g:A->num))
        ((num_mod:num->num->num->bool) (n:num)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN MATCH_MP_TAC),4,3,5;
    ((\(x:num) (y:num).
          ((x:num) == (y:num)) ((num_mod:num->num->num->bool) (n:num)))
     0
     0 /\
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
              ((m:num) + (m':num))
              ((n':num) + (n'':num))) /\
     (FINITE:(A->bool)->bool) (s:A->bool) /\
     (!(x:A).
          (x:A) IN (s:A->bool)
          ==> (\(x:num) (y:num).
                   ((x:num) == (y:num))
                   ((num_mod:num->num->num->bool) (n:num)))
              ((f:A->num) (x:A))
              ((g:A->num) (x:A)))
     ==> (\(x:num) (y:num).
              ((x:num) == (y:num))
              ((num_mod:num->num->num->bool) (n:num)))
         ((nsum:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num))
         ((nsum:(A->bool)->(A->num)->num) (s:A->bool) (g:A->num)))
    ==> ((nsum:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num) ==
         (nsum:(A->bool)->(A->num)->num) (s:A->bool) (g:A->num))
        ((num_mod:num->num->num->bool) (n:num)) [7]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [])),4,3,6;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "\\x y:num. (x == y) (mod n)";
     parse_term "f:A->num";
     parse_term "g:A->num";
     parse_term "s:A->bool"] NSUM_RELATED)),4,3,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let th = Miz3_inline.prove
 (`(!f g s:A->bool.
        (!x. x IN s ==> f(x) = g(x))
        ==> nsum s (\i. f(i)) = nsum s g) /\
   (!f g a b. (!i. a <= i /\ i <= b ==> f(i) = g(i))
              ==> nsum(a..b) (\i. f(i)) = nsum(a..b) g) /\
   (!f g p. (!x. p x ==> f x = g x)
            ==> nsum {y | p y} (\i. f(i)) = nsum {y | p y} g)`,
  ("@binding:iterate.ml:1907:9:__miz3_local_81097:0", {miz|(forall f g s.
     (forall (x :A). (x :A) IN s ==> f (x :A) = g (x :A))
     ==> nsum s (\i. f i) = nsum s g) /\
(forall f g a b.
     (forall i. a <= i /\ i <= b ==> f i = g i)
     ==> nsum (a..b) (\i. f i) = nsum (a..b) g) /\
(forall f g (p :?126346->bool).
     (forall x. (p :?126346->bool) x ==> f x = g x)
     ==> nsum {y | (p :?126346->bool) y} (\i. f i) =
         nsum {y | (p :?126346->bool) y} g)
proof
  now [branch]
    let f g be A->num;
    let s be A->bool;
    assume forall x. x IN s ==> f x = g x [hyp];
    thus nsum s (\i. f i) = nsum s g
    proof
      forall x. x IN s ==> (\i. f i) x = g x [sufficient] by ASM_SIMP_TAC [IN_ELIM_THM; IN_NUMSEG], hyp;
    qed by MATCH_MP_TAC NSUM_EQ, sufficient;
  end;
  now [branch2]
    let f g be num->num;
    let a b be num;
    assume forall i. a <= i /\ i <= b ==> f i = g i [hyp2];
    thus nsum (a..b) (\i. f i) = nsum (a..b) g
    proof
      forall x. x IN a..b ==> (\i. f i) x = g x [sufficient2] by ASM_SIMP_TAC [IN_ELIM_THM; IN_NUMSEG], hyp2;
    qed by MATCH_MP_TAC NSUM_EQ, sufficient2;
  end;
  now [branch3]
    let f g be ?126346->num;
    let p be ?126346->bool;
    assume forall x. p x ==> f x = g x [hyp3];
    thus nsum {y | p y} (\i. f i) = nsum {y | p y} g
    proof
      forall x. x IN {y | p y} ==> (\i. f i) x = g x [sufficient3] by ASM_SIMP_TAC [IN_ELIM_THM; IN_NUMSEG], hyp3;
    qed by MATCH_MP_TAC NSUM_EQ, sufficient3;
  end;
qed by REPEAT STRIP_TAC, branch, branch2, branch3;
|miz})) in
  extend_basic_congs (map SPEC_ALL (CONJUNCTS th));;

(* ------------------------------------------------------------------------- *)
(* Thanks to finite sums, we can express cardinality of finite union.        *)
(* ------------------------------------------------------------------------- *)

let CARD_UNIONS_IMAGE = Miz3_inline.prove
 (`!(f:K->A->bool) s.
        FINITE s /\ (!t. t IN s ==> FINITE(f t)) /\
        (!t u. t IN s /\ u IN s /\ ~(t = u) ==> f t INTER f u = {})
        ==> CARD(UNIONS(IMAGE f s)) = nsum s (\i. CARD(f i))`,
  ("@binding:iterate.ml:1923:4:CARD_UNIONS_IMAGE:0", {miz|!(f:K->A->bool) s. (FINITE s /\
(forall t. t IN s ==> FINITE (f t)) /\
(forall t u. t IN s /\ u IN s /\ ~(t = u) ==> f t INTER f u = {})
==> CARD (UNIONS (IMAGE f s)) = nsum s (\i. CARD (f i)))
proof
  let f be K->A->bool;
  forall s.
      FINITE s
      ==> (forall t. t IN s ==> FINITE (f t)) /\
          (forall t u.
               t IN s /\ u IN s /\ ~(t = u) ==> f t INTER f u = {})
      ==> CARD (UNIONS (IMAGE f s)) = nsum s (\i. CARD (f i)) [sufficient]
  proof
    ((forall t. t IN {} ==> FINITE (f t)) /\
     (forall t u. t IN {} /\ u IN {} /\ ~(t = u) ==> f t INTER f u = {})
     ==> CARD (UNIONS (IMAGE f {})) = nsum {} (\i. CARD (f i))) /\
    (forall x s.
         ((forall t. t IN s ==> FINITE (f t)) /\
          (forall t u. t IN s /\ u IN s /\ ~(t = u) ==> f t INTER f u = {})
          ==> CARD (UNIONS (IMAGE f s)) = nsum s (\i. CARD (f i))) /\
         ~(x IN s) /\
         FINITE s
         ==> (forall t. t IN x INSERT s ==> FINITE (f t)) /\
             (forall t u.
                  t IN x INSERT s /\ u IN x INSERT s /\ ~(t = u)
                  ==> f t INTER f u = {})
         ==> CARD (UNIONS (IMAGE f (x INSERT s))) =
             nsum (x INSERT s) (\i. CARD (f i))) [sufficient2]
    proof
      ((((/\) :bool->bool->bool)
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((!) :(K->bool)->bool)
             (\(t :K).
              ((((==>) :bool->bool->bool)
                ((((IN) :K->(K->bool)->bool) (t :K)) (EMPTY :K->bool)))
               ((FINITE :(A->bool)->bool) ((f :K->A->bool) (t :K)))))))
           (((!) :(K->bool)->bool)
            (\(t :K).
             (((!) :(K->bool)->bool)
              (\(u :K).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((IN) :K->(K->bool)->bool) (t :K)) (EMPTY :K->bool)))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :K->(K->bool)->bool) (u :K)) (EMPTY :K->bool)))
                   (((~) :bool->bool) ((((=) :K->K->bool) (t :K)) (u :K))))))
                ((((=) :(A->bool)->(A->bool)->bool)
                  ((((INTER) :(A->bool)->(A->bool)->A->bool)
                    ((f :K->A->bool) (t :K))) ((f :K->A->bool) (u :K))))
                 (EMPTY :A->bool)))))))))
         ((((=) :num->num->bool)
           ((CARD :(A->bool)->num)
            ((UNIONS :((A->bool)->bool)->A->bool) (EMPTY :(A->bool)->bool))))
          (((nsum :(K->bool)->(K->num)->num) (EMPTY :K->bool))
           (\(i :K). ((CARD :(A->bool)->num) ((f :K->A->bool) (i :K))))))))
       (((!) :(K->bool)->bool)
        (\(x :K).
         (((!) :((K->bool)->bool)->bool)
          (\(s :K->bool).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   (((!) :(K->bool)->bool)
                    (\(t :K).
                     ((((==>) :bool->bool->bool)
                       ((((IN) :K->(K->bool)->bool) (t :K)) (s :K->bool)))
                      ((FINITE :(A->bool)->bool) ((f :K->A->bool) (t :K)))))))
                  (((!) :(K->bool)->bool)
                   (\(t :K).
                    (((!) :(K->bool)->bool)
                     (\(u :K).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((IN) :K->(K->bool)->bool) (t :K)) (s :K->bool)))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :K->(K->bool)->bool) (u :K)) (s :K->bool)))
                          (((~) :bool->bool)
                           ((((=) :K->K->bool) (t :K)) (u :K))))))
                       ((((=) :(A->bool)->(A->bool)->bool)
                         ((((INTER) :(A->bool)->(A->bool)->A->bool)
                           ((f :K->A->bool) (t :K)))
                          ((f :K->A->bool) (u :K)))) (EMPTY :A->bool)))))))))
                ((((=) :num->num->bool)
                  ((CARD :(A->bool)->num)
                   ((UNIONS :((A->bool)->bool)->A->bool)
                    (((IMAGE :(K->A->bool)->(K->bool)->(A->bool)->bool)
                      (f :K->A->bool)) (s :K->bool)))))
                 (((nsum :(K->bool)->(K->num)->num) (s :K->bool))
                  (\(i :K).
                   ((CARD :(A->bool)->num) ((f :K->A->bool) (i :K))))))))
              ((((/\) :bool->bool->bool)
                (((~) :bool->bool)
                 ((((IN) :K->(K->bool)->bool) (x :K)) (s :K->bool))))
               ((FINITE :(K->bool)->bool) (s :K->bool)))))
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                (((!) :(K->bool)->bool)
                 (\(t :K).
                  ((((==>) :bool->bool->bool)
                    ((((IN) :K->(K->bool)->bool) (t :K))
                     ((((INSERT) :K->(K->bool)->K->bool) (x :K))
                      (s :K->bool))))
                   ((FINITE :(A->bool)->bool) ((f :K->A->bool) (t :K)))))))
               (((!) :(K->bool)->bool)
                (\(t :K).
                 (((!) :(K->bool)->bool)
                  (\(u :K).
                   ((((==>) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((IN) :K->(K->bool)->bool) (t :K))
                        ((((INSERT) :K->(K->bool)->K->bool) (x :K))
                         (s :K->bool))))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :K->(K->bool)->bool) (u :K))
                         ((((INSERT) :K->(K->bool)->K->bool) (x :K))
                          (s :K->bool))))
                       (((~) :bool->bool)
                        ((((=) :K->K->bool) (t :K)) (u :K))))))
                    ((((=) :(A->bool)->(A->bool)->bool)
                      ((((INTER) :(A->bool)->(A->bool)->A->bool)
                        ((f :K->A->bool) (t :K))) ((f :K->A->bool) (u :K))))
                     (EMPTY :A->bool)))))))))
             ((((=) :num->num->bool)
               ((CARD :(A->bool)->num)
                ((UNIONS :((A->bool)->bool)->A->bool)
                 ((((INSERT) :(A->bool)->((A->bool)->bool)->(A->bool)->bool)
                   ((f :K->A->bool) (x :K)))
                  (((IMAGE :(K->A->bool)->(K->bool)->(A->bool)->bool)
                    (f :K->A->bool)) (s :K->bool))))))
              (((nsum :(K->bool)->(K->num)->num)
                ((((INSERT) :K->(K->bool)->K->bool) (x :K)) (s :K->bool)))
               (\(i :K). ((CARD :(A->bool)->num) ((f :K->A->bool) (i :K))))))))))))) [sufficient3]
      proof
        ((((/\) :bool->bool->bool)
          ((((=) :num->num->bool) ((CARD :(A->bool)->num) (EMPTY :A->bool)))
           (((nsum :(K->bool)->(K->num)->num) (EMPTY :K->bool))
            (\(i :K). ((CARD :(A->bool)->num) ((f :K->A->bool) (i :K)))))))
         (((!) :(K->bool)->bool)
          (\(x :K).
           (((!) :((K->bool)->bool)->bool)
            (\(s :K->bool).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     (((!) :(K->bool)->bool)
                      (\(t :K).
                       ((((==>) :bool->bool->bool)
                         ((((IN) :K->(K->bool)->bool) (t :K)) (s :K->bool)))
                        ((FINITE :(A->bool)->bool) ((f :K->A->bool) (t :K)))))))
                    (((!) :(K->bool)->bool)
                     (\(t :K).
                      (((!) :(K->bool)->bool)
                       (\(u :K).
                        ((((==>) :bool->bool->bool)
                          ((((/\) :bool->bool->bool)
                            ((((IN) :K->(K->bool)->bool) (t :K)) (s :K->bool)))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :K->(K->bool)->bool) (u :K)) (s :K->bool)))
                            (((~) :bool->bool)
                             ((((=) :K->K->bool) (t :K)) (u :K))))))
                         ((((=) :(A->bool)->(A->bool)->bool)
                           ((((INTER) :(A->bool)->(A->bool)->A->bool)
                             ((f :K->A->bool) (t :K)))
                            ((f :K->A->bool) (u :K)))) (EMPTY :A->bool)))))))))
                  ((((=) :num->num->bool)
                    ((CARD :(A->bool)->num)
                     ((UNIONS :((A->bool)->bool)->A->bool)
                      (((IMAGE :(K->A->bool)->(K->bool)->(A->bool)->bool)
                        (f :K->A->bool)) (s :K->bool)))))
                   (((nsum :(K->bool)->(K->num)->num) (s :K->bool))
                    (\(i :K).
                     ((CARD :(A->bool)->num) ((f :K->A->bool) (i :K))))))))
                ((((/\) :bool->bool->bool)
                  (((~) :bool->bool)
                   ((((IN) :K->(K->bool)->bool) (x :K)) (s :K->bool))))
                 ((FINITE :(K->bool)->bool) (s :K->bool)))))
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  (((!) :(K->bool)->bool)
                   (\(t :K).
                    ((((==>) :bool->bool->bool)
                      ((((\/) :bool->bool->bool)
                        ((((=) :K->K->bool) (t :K)) (x :K)))
                       ((((IN) :K->(K->bool)->bool) (t :K)) (s :K->bool))))
                     ((FINITE :(A->bool)->bool) ((f :K->A->bool) (t :K)))))))
                 (((!) :(K->bool)->bool)
                  (\(t :K).
                   (((!) :(K->bool)->bool)
                    (\(u :K).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((\/) :bool->bool->bool)
                           ((((=) :K->K->bool) (t :K)) (x :K)))
                          ((((IN) :K->(K->bool)->bool) (t :K)) (s :K->bool))))
                        ((((/\) :bool->bool->bool)
                          ((((\/) :bool->bool->bool)
                            ((((=) :K->K->bool) (u :K)) (x :K)))
                           ((((IN) :K->(K->bool)->bool) (u :K)) (s :K->bool))))
                         (((~) :bool->bool)
                          ((((=) :K->K->bool) (t :K)) (u :K))))))
                      ((((=) :(A->bool)->(A->bool)->bool)
                        ((((INTER) :(A->bool)->(A->bool)->A->bool)
                          ((f :K->A->bool) (t :K))) ((f :K->A->bool) (u :K))))
                       (EMPTY :A->bool)))))))))
               ((((=) :num->num->bool)
                 ((CARD :(A->bool)->num)
                  ((((UNION) :(A->bool)->(A->bool)->A->bool)
                    ((f :K->A->bool) (x :K)))
                   ((UNIONS :((A->bool)->bool)->A->bool)
                    (((IMAGE :(K->A->bool)->(K->bool)->(A->bool)->bool)
                      (f :K->A->bool)) (s :K->bool))))))
                (((nsum :(K->bool)->(K->num)->num)
                  ((((INSERT) :K->(K->bool)->K->bool) (x :K)) (s :K->bool)))
                 (\(i :K). ((CARD :(A->bool)->num) ((f :K->A->bool) (i :K))))))))))))) [sufficient4]
        proof
          forall x s.
              ((forall t. t IN s ==> FINITE (f t)) /\
               (forall t u. t IN s /\ u IN s /\ ~(t = u) ==> f t INTER f u = {})
               ==> CARD (UNIONS (IMAGE f s)) = nsum s (\i. CARD (f i))) /\
              ~(x IN s) /\
              FINITE s
              ==> (forall t. t = x \/ t IN s ==> FINITE (f t)) /\
                  (forall t u.
                       (t = x \/ t IN s) /\ (u = x \/ u IN s) /\ ~(t = u)
                       ==> f t INTER f u = {})
              ==> CARD (f x UNION UNIONS (IMAGE f s)) =
                  nsum (x INSERT s) (\i. CARD (f i)) [sufficient5]
          proof
            let x be K;
            let s be K->bool;
            now [sufficient6]
              assume forall t. t = x \/ t IN s ==> FINITE (f t) [hyp];
              assume forall t u.
                  (t = x \/ t IN s) /\ (u = x \/ u IN s) /\ ~(t = u)
                  ==> f t INTER f u = {} [hyp2];
              thus ((forall t. t IN s ==> FINITE (f t)) /\
               (forall t u. t IN s /\ u IN s /\ ~(t = u) ==> f t INTER f u = {})
               ==> CARD (UNIONS (IMAGE f s)) = nsum s (\i. CARD (f i))) /\
              ~(x IN s) /\
              FINITE s
              ==> CARD (f x UNION UNIONS (IMAGE f s)) =
                  nsum (x INSERT s) (\i. CARD (f i))
              proof
                CARD (UNIONS (IMAGE f s)) = nsum s (\i. CARD (f i)) /\
                ~(x IN s) /\
                FINITE s
                ==> CARD (f x UNION UNIONS (IMAGE f s)) =
                    CARD (f x) + nsum s (\i. CARD (f i)) [sufficient7]
                proof
                  now [sufficient8]
                    assume ~(x IN s) [hyp3];
                    assume FINITE s [hyp4];
                    thus CARD (f x UNION UNIONS (IMAGE f s)) =
                    CARD (f x) + CARD (UNIONS (IMAGE f s))
                    proof
                      FINITE (f x UNION UNIONS (IMAGE f s)) /\
                      f x INTER UNIONS (IMAGE f s) = {} /\
                      f x UNION UNIONS (IMAGE f s) = f x UNION UNIONS (IMAGE f s) [sufficient10] by (ASM_SIMP_TAC [FINITE_IMAGE; FINITE_UNIONS; FINITE_UNION; INTER_UNIONS] THEN ASM SET_TAC []), hyp, hyp2, hyp3, hyp4;
                      CARD (f x) + CARD (UNIONS (IMAGE f s)) =
                      CARD (f x UNION UNIONS (IMAGE f s)) [sufficient9] by MATCH_MP_TAC CARD_UNION_EQ, sufficient10;
                    qed by CONV_TAC SYM_CONV, hyp, hyp2, hyp3, hyp4, sufficient9;
                  end;
                qed by DISCH_THEN (CONJUNCTS_THEN2 ((o) SUBST1_TAC SYM) STRIP_ASSUME_TAC), hyp, hyp2, sufficient8;
              qed by ASM_SIMP_TAC [NSUM_CLAUSES], hyp, hyp2, sufficient7;
            end;
          qed by DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th)), sufficient6;
        qed by REWRITE_TAC [CARD_CLAUSES; NSUM_CLAUSES], sufficient5;
      qed by REWRITE_TAC [UNIONS_0; UNIONS_INSERT; NOT_IN_EMPTY; IN_INSERT], sufficient4;
    qed by REWRITE_TAC [IMAGE_CLAUSES], sufficient3;
  qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by ONCE_REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let CARD_UNIONS = Miz3_inline.prove
 (`!s:(A->bool)->bool.
        FINITE s /\ (!t. t IN s ==> FINITE t) /\
        (!t u. t IN s /\ u IN s /\ ~(t = u) ==> t INTER u = {})
        ==> CARD(UNIONS s) = nsum s CARD`,
  ("@binding:iterate.ml:1939:4:CARD_UNIONS:0", {miz|!(s:(A->bool)->bool). (FINITE s /\
(forall t. t IN s ==> FINITE t) /\
(forall t u. t IN s /\ u IN s /\ ~(t = u) ==> t INTER u = {})
==> CARD (UNIONS s) = nsum s CARD) by (MP_TAC (ISPEC `\x:A->bool. x` CARD_UNIONS_IMAGE) THEN REWRITE_TAC [IMAGE_ID; ETA_AX]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Expand "nsum (m..n) f" where m and n are numerals.                        *)
(* ------------------------------------------------------------------------- *)

let EXPAND_NSUM_CONV =
  let [pth_0; pth_1; pth_2] = (CONJUNCTS o prove)
   (`(n < m ==> nsum(m..n) f = 0) /\
     nsum(m..m) f = f m /\
     (m <= n ==> nsum (m..n) f = f m + nsum (m + 1..n) f)`,
    REWRITE_TAC[NSUM_CLAUSES_LEFT; NSUM_SING_NUMSEG; NSUM_TRIV_NUMSEG])
  and ns_tm = `..` and f_tm = `f:num->num`
  and m_tm = `m:num` and n_tm = `n:num` in
  let rec conv tm =
    let smn,ftm = dest_comb tm in
    let s,mn = dest_comb smn in
    if not(is_const s && fst(dest_const s) = "nsum")
    then failwith "EXPAND_NSUM_CONV" else
    let mtm,ntm = dest_binop ns_tm mn in
    let m = dest_numeral mtm and n = dest_numeral ntm in
    if n </ m then
      let th1 = INST [ftm,f_tm; mtm,m_tm; ntm,n_tm] pth_0 in
      MP th1 (EQT_ELIM(NUM_LT_CONV(lhand(concl th1))))
    else if n =/ m then CONV_RULE (RAND_CONV(TRY_CONV BETA_CONV))
                                 (INST [ftm,f_tm; mtm,m_tm] pth_1)
    else
      let th1 = INST [ftm,f_tm; mtm,m_tm; ntm,n_tm] pth_2 in
      let th2 = MP th1 (EQT_ELIM(NUM_LE_CONV(lhand(concl th1)))) in
      CONV_RULE (RAND_CONV(COMB2_CONV (RAND_CONV(TRY_CONV BETA_CONV))
       (LAND_CONV(LAND_CONV NUM_ADD_CONV) THENC conv))) th2 in
  conv;;

(* ------------------------------------------------------------------------- *)
(* Sums of real numbers.                                                     *)
(* ------------------------------------------------------------------------- *)

prioritize_real();;

let sum = new_definition
  `sum:(A->bool)->(A->real)->real = iterate (+)`;;

let NEUTRAL_REAL_ADD = Miz3_inline.prove
 (`neutral((+):real->real->real) = &0`,
  ("@binding:iterate.ml:1987:4:NEUTRAL_REAL_ADD:0", {miz|neutral (+) = &0
proof
  forall y. (\x. forall y. x + y = y /\ y + x = y) y <=> y = &0 [sufficient2] by MESON_TAC [REAL_ADD_LID; REAL_ADD_RID];
  (@x. forall y. x + y = y /\ y + x = y) = &0 [sufficient] by MATCH_MP_TAC SELECT_UNIQUE, sufficient2;
qed by REWRITE_TAC [neutral], sufficient;
|miz}));;

let MONOIDAL_REAL_ADD = Miz3_inline.prove
 (`monoidal((+):real->real->real)`,
  ("@binding:iterate.ml:1992:4:MONOIDAL_REAL_ADD:0", {miz|(monoidal :(real->real->real)->bool) (+) by (REWRITE_TAC [monoidal; NEUTRAL_REAL_ADD] THEN REAL_ARITH_TAC);
|miz}));;

let SUM_DEGENERATE = Miz3_inline.prove
 (`!f s:A->bool. ~(FINITE {x | x IN s /\ ~(f x = &0)}) ==> sum s f = &0`,
  ("@binding:iterate.ml:1996:4:SUM_DEGENERATE:0", {miz|!(f:A->real) s. (~FINITE {x | x IN s /\ ~(f x = &0)} ==> sum s f = &0)
proof
  let f be A->real;
  let s be A->bool;
qed by (REWRITE_TAC [sum] THEN SIMP_TAC [iterate; support; NEUTRAL_REAL_ADD]);
|miz}));;

let SUM_CLAUSES = Miz3_inline.prove
 (`(!f:A->real. sum {} f = &0) /\
   (!x (f:B->real) s.
        FINITE(s)
        ==> (sum (x INSERT s) f =
             if x IN s then sum s f else f(x) + sum s f))`,
  ("@binding:iterate.ml:2001:4:SUM_CLAUSES:0", {miz|(forall (f :A->real). sum {} (f :A->real) = &0) /\
(forall x f (s :B->bool).
     FINITE (s :B->bool)
     ==> sum (x INSERT (s :B->bool)) f =
         (if x IN (s :B->bool)
          then sum (s :B->bool) f
          else f x + sum (s :B->bool) f))
proof
  (monoidal :(real->real->real)->bool) (+) [sufficient3] by REWRITE_TAC [MONOIDAL_REAL_ADD];
  (forall (f :A->real). iterate (+) {} (f :A->real) = neutral (+)) /\
  (forall (f :B->real) x s.
       FINITE s
       ==> iterate (+) (x INSERT s) (f :B->real) =
           (if x IN s
            then iterate (+) s (f :B->real)
            else (f :B->real) x + iterate (+) s (f :B->real))) [sufficient2] by MATCH_MP_TAC ITERATE_CLAUSES, sufficient3;
  (forall (f :A->real). iterate (+) {} (f :A->real) = neutral (+)) /\
  (forall x (f :B->real) s.
       FINITE s
       ==> iterate (+) (x INSERT s) (f :B->real) =
           (if x IN s
            then iterate (+) s (f :B->real)
            else (f :B->real) x + iterate (+) s (f :B->real))) [sufficient] by ONCE_REWRITE_TAC [SWAP_FORALL_THM], sufficient2;
qed by REWRITE_TAC [sum; GSYM NEUTRAL_REAL_ADD], sufficient;
|miz}));;

let SUM_UNION = Miz3_inline.prove
 (`!f s t:A->bool.
        FINITE s /\ FINITE t /\ DISJOINT s t
        ==> sum (s UNION t) f = sum s f + sum t f`,
  ("@binding:iterate.ml:2011:4:SUM_UNION:0", {miz|!(f:A->real) s t. (FINITE s /\ FINITE t /\ DISJOINT s t
==> sum (s UNION t) f = sum s f + sum t f) by SIMP_TAC [sum; ITERATE_UNION; MONOIDAL_REAL_ADD];
|miz}));;

let SUM_DIFF = Miz3_inline.prove
 (`!f s t:A->bool. FINITE s /\ t SUBSET s ==> (sum (s DIFF t) f = sum s f - sum t f)`,
  ("@binding:iterate.ml:2017:4:SUM_DIFF:0", {miz|!(f:A->real) s t. (FINITE s /\ t SUBSET s ==> sum (s DIFF t) f = sum s f - sum t f) by SIMP_TAC [REAL_EQ_SUB_LADD; sum; ITERATE_DIFF; MONOIDAL_REAL_ADD];
|miz}));;

let SUM_INCL_EXCL = Miz3_inline.prove
 (`!s t (f:A->real).
     FINITE s /\ FINITE t
     ==> sum s f + sum t f = sum (s UNION t) f + sum (s INTER t) f`,
  ("@binding:iterate.ml:2021:4:SUM_INCL_EXCL:0", {miz|!(s:A->bool) t f. (FINITE s /\ FINITE t
==> sum s f + sum t f = sum (s UNION t) f + sum (s INTER t) f)
proof
  (monoidal :(real->real->real)->bool) (+) [sufficient2] by REWRITE_TAC [MONOIDAL_REAL_ADD];
  forall s t (f :A->real).
      FINITE s /\ FINITE t
      ==> iterate (+) s (f :A->real) + iterate (+) t (f :A->real) =
          iterate (+) (s UNION t) (f :A->real) +
          iterate (+) (s INTER t) (f :A->real) [sufficient] by MATCH_MP_TAC ITERATE_INCL_EXCL, sufficient2;
qed by REWRITE_TAC [sum; GSYM NEUTRAL_REAL_ADD], sufficient;
|miz}));;

let SUM_SUPPORT = Miz3_inline.prove
 (`!f s:A->bool. sum (support (+) f s) f = sum s f`,
  ("@binding:iterate.ml:2028:4:SUM_SUPPORT:0", {miz|!(f:A->real) s. (sum (support (+) f s) f = sum s f) by SIMP_TAC [sum; iterate; SUPPORT_SUPPORT];
|miz}));;

let SUM_ADD = Miz3_inline.prove
 (`!f g s:A->bool. FINITE s ==> (sum s (\x. f(x) + g(x)) = sum s f + sum s g)`,
  ("@binding:iterate.ml:2032:4:SUM_ADD:0", {miz|!(f:A->real) g s. (FINITE s ==> sum s (\x. f x + g x) = sum s f + sum s g) by SIMP_TAC [sum; ITERATE_OP; MONOIDAL_REAL_ADD];
|miz}));;

let SUM_ADD_GEN = Miz3_inline.prove
 (`!f g s:A->bool.
       FINITE {x | x IN s /\ ~(f x = &0)} /\ FINITE {x | x IN s /\ ~(g x = &0)}
       ==> sum s (\x. f x + g x) = sum s f + sum s g`,
  ("@binding:iterate.ml:2036:4:SUM_ADD_GEN:0", {miz|!(f:A->real) g s. (FINITE {x | x IN s /\ ~(f x = &0)} /\
FINITE {x | x IN s /\ ~(g x = &0)}
==> sum s (\x. f x + g x) = sum s f + sum s g)
proof
  (monoidal :(real->real->real)->bool) (+) [sufficient2] by ACCEPT_TAC MONOIDAL_REAL_ADD;
  forall (f :A->real) g s.
      FINITE (support (+) (f :A->real) s) /\ FINITE (support (+) g s)
      ==> iterate (+) s (\x. (f :A->real) x + g x) =
          iterate (+) s (f :A->real) + iterate (+) s g [sufficient] by MATCH_MP_TAC ITERATE_OP_GEN, sufficient2;
qed by REWRITE_TAC [GSYM NEUTRAL_REAL_ADD; GSYM support; sum], sufficient;
|miz}));;

let SUM_EQ_0 = Miz3_inline.prove
 (`!f s. (!x:A. x IN s ==> (f(x) = &0)) ==> (sum s f = &0)`,
  ("@binding:iterate.ml:2043:4:SUM_EQ_0:0", {miz|!(f:A->real) s. ((forall x. x IN s ==> f x = &0) ==> sum s f = &0) by (REWRITE_TAC [sum; GSYM NEUTRAL_REAL_ADD] THEN SIMP_TAC [ITERATE_EQ_NEUTRAL; MONOIDAL_REAL_ADD]);
|miz}));;

let SUM_0 = Miz3_inline.prove
 (`!s:A->bool. sum s (\n. &0) = &0`,
  ("@binding:iterate.ml:2048:4:SUM_0:0", {miz|!(s:A->bool). (sum s (\n. &0) = &0) by SIMP_TAC [SUM_EQ_0];
|miz}));;

let SUM_LMUL = Miz3_inline.prove
 (`!f c s:A->bool. sum s (\x. c * f(x)) = c * sum s f`,
  ("@binding:iterate.ml:2052:4:SUM_LMUL:0", {miz|!(f:A->real) c s. (sum s (\x. c * f x) = c * sum s f)
proof
  let f be A->real;
  let c be real;
  let s be A->bool;
  cases;
  suppose c = &0 [case_hyp];
  qed by ASM_REWRITE_TAC [REAL_MUL_LZERO; SUM_0], case_hyp;
  suppose ~(c = &0) [case_hyp2];
    iterate (+) s (\x. c * f x) = c * iterate (+) s f [sufficient]
    proof
      (if FINITE (support (+) (\x. c * f x) s)
       then iterate (+) (support (+) (\x. c * f x) s) (\x. c * f x)
       else neutral (+)) =
      c *
      (if FINITE (support (+) f s)
       then iterate (+) (support (+) f s) f
       else neutral (+)) [sufficient2]
      proof
        support (+) (\x. c * f x) s = support (+) f s [first] by ASM_SIMP_TAC [support; REAL_ENTIRE; NEUTRAL_REAL_ADD], case_hyp2;
        (if FINITE (support (+) f s)
         then iterate (+) (support (+) f s) (\x. c * f x)
         else neutral (+)) =
        c *
        (if FINITE (support (+) f s)
         then iterate (+) (support (+) f s) f
         else neutral (+)) [second]
        proof
          cases;
          suppose FINITE (support (+) f s) [case_hyp3];
            sum {} (\x. c * f x) = c * sum {} f /\
            (forall x t.
                 sum t (\x. c * f x) = c * sum t f /\ ~(x IN t) /\ FINITE t
                 ==> sum (x INSERT t) (\x. c * f x) = c * sum (x INSERT t) f) [sufficient7] by SIMP_TAC [SUM_CLAUSES; REAL_MUL_RZERO; REAL_MUL_LZERO; REAL_ADD_LDISTRIB];
            forall t. FINITE t ==> sum t (\x. c * f x) = c * sum t f [sufficient6] by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient7;
            forall t.
                FINITE t ==> iterate (+) t (\x. c * f x) = c * iterate (+) t f [sufficient5] by REWRITE_TAC [GSYM sum], sufficient6;
            FINITE (support (+) f s)
            ==> iterate (+) (support (+) f s) (\x. c * f x) =
                c * iterate (+) (support (+) f s) f [sufficient4] by SPEC_TAC
              (`(support:(real->real->real)->(A->real)->(A->bool)->A->bool)
            (real_add:real->real->real)
            (f:A->real)
            (s:A->bool)`,
                `t:A->bool`), case_hyp2, sufficient5;
            iterate (+) (support (+) f s) (\x. c * f x) =
            c * iterate (+) (support (+) f s) f [sufficient3] by MATCH_MP_TAC, sufficient4, case_hyp3;
            iterate (+) (support (+) f s) (\x. c * f x) =
            c * (if true then iterate (+) (support (+) f s) f else neutral (+)) [reduced] by REWRITE_TAC [NEUTRAL_REAL_ADD; REAL_MUL_RZERO], sufficient3;
          qed by REWRITE_TAC, case_hyp3, reduced;
          suppose ~FINITE (support (+) f s) [case_hyp4];
          qed by (ASM_REWRITE_TAC [] THEN REWRITE_TAC [NEUTRAL_REAL_ADD; REAL_MUL_RZERO]), case_hyp2, case_hyp4;
        end;
      qed by SUBGOAL_THEN
        `(support:(real->real->real)->(A->real)->(A->bool)->A->bool)
      (real_add:real->real->real)
      (\(x:A). (real_mul:real->real->real) (c:real) ((f:A->real) (x:A)))
      (s:A->bool) =
      (support:(real->real->real)->(A->real)->(A->bool)->A->bool)
      (real_add:real->real->real)
      (f:A->real)
      (s:A->bool)`
        SUBST1_TAC, case_hyp2, first, second;
    qed by ONCE_REWRITE_TAC [ITERATE_EXPAND_CASES], sufficient2;
  qed by REWRITE_TAC [sum], sufficient;
end;
|miz}));;

let SUM_RMUL = Miz3_inline.prove
 (`!f c s:A->bool. sum s (\x. f(x) * c) = sum s f * c`,
  ("@binding:iterate.ml:2066:4:SUM_RMUL:0", {miz|!(f:A->real) c s. (sum s (\x. f x * c) = sum s f * c) by (ONCE_REWRITE_TAC [REAL_MUL_SYM] THEN REWRITE_TAC [SUM_LMUL]);
|miz}));;

let SUM_NEG = Miz3_inline.prove
 (`!f s:A->bool. sum s (\x. --(f(x))) = --(sum s f)`,
  ("@binding:iterate.ml:2070:4:SUM_NEG:0", {miz|!(f:A->real) s. (sum s (\x. --f x) = --sum s f) by (ONCE_REWRITE_TAC [REAL_ARITH `--x = --(&1) * x`] THEN SIMP_TAC [SUM_LMUL]);
|miz}));;

let SUM_SUB = Miz3_inline.prove
 (`!f g s:A->bool. FINITE s ==> sum s (\x. f(x) - g(x)) = sum s f - sum s g`,
  ("@binding:iterate.ml:2075:4:SUM_SUB:0", {miz|!(f:A->real) g s. (FINITE s ==> sum s (\x. f x - g x) = sum s f - sum s g) by (ONCE_REWRITE_TAC [real_sub] THEN SIMP_TAC [SUM_NEG; SUM_ADD]);
|miz}));;

let SUM_LE = Miz3_inline.prove
 (`!f g s:A->bool.
        FINITE(s) /\ (!x. x IN s ==> f(x) <= g(x)) ==> sum s f <= sum s g`,
  ("@binding:iterate.ml:2079:4:SUM_LE:0", {miz|!(f:A->real) g s. (FINITE s /\ (forall x. x IN s ==> f x <= g x) ==> sum s f <= sum s g)
proof
  forall f g (s :A->bool).
      FINITE (s :A->bool)
      ==> (forall x. x IN (s :A->bool) ==> f x <= g x)
      ==> sum (s :A->bool) f <= sum (s :A->bool) g [sufficient]
  proof
    let f be A->real;
    let g be A->real;
    ((forall x. x IN {} ==> f x <= g x) ==> sum {} f <= sum {} g) /\
    (forall x s.
         ((forall x. x IN s ==> f x <= g x) ==> sum s f <= sum s g) /\
         ~(x IN s) /\
         FINITE s
         ==> (forall x'. x' IN x INSERT s ==> f x' <= g x')
         ==> sum (x INSERT s) f <= sum (x INSERT s) g) [sufficient2] by SIMP_TAC [SUM_CLAUSES; REAL_LE_REFL; REAL_LE_ADD2; IN_INSERT];
  qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by ONCE_REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let SUM_LT = Miz3_inline.prove
 (`!f g s:A->bool.
        FINITE(s) /\ (!x. x IN s ==> f(x) <= g(x)) /\
        (?x. x IN s /\ f(x) < g(x))
         ==> sum s f < sum s g`,
  ("@binding:iterate.ml:2086:4:SUM_LT:0", {miz|!(f:A->real) g s. (FINITE s /\
(forall x. x IN s ==> f x <= g x) /\
(exists x. x IN s /\ f x < g x)
==> sum s f < sum s g)
proof
  let f g be A->real;
  let s be A->bool;
  now [sufficient]
    assume FINITE s [hyp];
    assume forall x. x IN s ==> f x <= g x [hyp2];
    thus (exists x. x IN s /\ f x < g x) ==> sum s f < sum s g
    proof
      now [sufficient2]
        let a be A;
        assume a IN s [hyp3];
        assume f a < g a [hyp4];
        thus sum s f < sum s g
        proof
          s = a INSERT (s DELETE a) [first] by SET_TAC, hyp3;
          sum (a INSERT (s DELETE a)) f < sum (a INSERT (s DELETE a)) g [second] by ASM_SIMP_TAC [SUM_CLAUSES; FINITE_DELETE; IN_DELETE; REAL_LTE_ADD2; SUM_LE], hyp, hyp2, hyp4;
        qed by SUBGOAL_THEN `s = (a:A) INSERT (s DELETE a)` SUBST1_TAC, hyp, hyp2, hyp3, hyp4, first, second;
      end;
    qed by DISCH_THEN (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC), hyp, hyp2, sufficient2;
  end;
qed by REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)), sufficient;
|miz}));;

let SUM_LT_ALL = Miz3_inline.prove
 (`!f g s:A->bool.
        FINITE s /\ ~(s = {}) /\ (!x. x IN s ==> f(x) < g(x))
        ==> sum s f < sum s g`,
  ("@binding:iterate.ml:2099:4:SUM_LT_ALL:0", {miz|!(f:A->real) g s. (FINITE s /\ ~(s = {}) /\ (forall x. x IN s ==> f x < g x)
==> sum s f < sum s g) by MESON_TAC [MEMBER_NOT_EMPTY; REAL_LT_IMP_LE; SUM_LT];
|miz}));;

let SUM_POS_LT = Miz3_inline.prove
 (`!f s:A->bool.
        FINITE s /\
        (!x. x IN s ==> &0 <= f x) /\
        (?x. x IN s /\ &0 < f x)
        ==> &0 < sum s f`,
  ("@binding:iterate.ml:2105:4:SUM_POS_LT:0", {miz|!(f:A->real) s. (FINITE s /\
(forall x. x IN s ==> &0 <= f x) /\
(exists x. x IN s /\ &0 < f x)
==> &0 < sum s f)
proof
  now [sufficient]
    let x be A;
    let s be A->bool;
    let f be A->real;
    assume FINITE s [hyp];
    assume forall x. x IN s ==> &0 <= f x [hyp2];
    assume x IN s [hyp3];
    assume &0 < f x [hyp4];
    thus &0 < sum s f
    proof
      exists y. &0 <= y /\ y < sum s f [sufficient2]
      proof
        take sum s (\i. &0);
        thus &0 <= sum s (\i. &0) by REWRITE_TAC [SUM_0; REAL_LE_REFL];
        thus sum s (\i. &0) < sum s f
        proof
          FINITE s /\
          (forall x. x IN s ==> (\i. &0) x <= f x) /\
          (exists x. x IN s /\ (\i. &0) x < f x) [sufficient3] by ASM_MESON_TAC [], hyp, hyp2, hyp3, hyp4;
        qed by MATCH_MP_TAC SUM_LT, sufficient3;
      end;
    qed by MATCH_MP_TAC REAL_LET_TRANS, sufficient2;
  end;
qed by REPEAT STRIP_TAC, sufficient;
|miz}));;

let SUM_POS_LT_ALL = Miz3_inline.prove
 (`!s f:A->real.
     FINITE s /\ ~(s = {}) /\ (!i. i IN s ==> &0 < f i) ==> &0 < sum s f`,
  ("@binding:iterate.ml:2117:4:SUM_POS_LT_ALL:0", {miz|!(s:A->bool) f. (FINITE s /\ ~(s = {}) /\ (forall i. i IN s ==> &0 < f i)
==> &0 < sum s f)
proof
  let s be A->bool;
  let f be A->real;
  assume FINITE s /\ ~(s = {}) /\ (forall i. i IN s ==> &0 < f i) [hyp];
  FINITE s /\
  (forall x. x IN s ==> &0 <= f x) /\
  (exists x. x IN s /\ &0 < f x) [sufficient] by ASM_MESON_TAC [MEMBER_NOT_EMPTY; REAL_LT_IMP_LE], hyp;
qed by MATCH_MP_TAC SUM_POS_LT, sufficient;
|miz}));;

let SUM_EQ = Miz3_inline.prove
 (`!f g s:A->bool. (!x. x IN s ==> (f x = g x)) ==> (sum s f = sum s g)`,
  ("@binding:iterate.ml:2123:4:SUM_EQ:0", {miz|!(f:A->real) g s. ((forall x. x IN s ==> f x = g x) ==> sum s f = sum s g)
proof
  (monoidal :(real->real->real)->bool) (+) [sufficient2] by REWRITE_TAC [MONOIDAL_REAL_ADD];
  forall (f :A->real) g s.
      (forall x. x IN s ==> (f :A->real) x = g x)
      ==> iterate (+) s (f :A->real) = iterate (+) s g [sufficient] by MATCH_MP_TAC ITERATE_EQ, sufficient2;
qed by REWRITE_TAC [sum], sufficient;
|miz}));;

let SUM_ABS = Miz3_inline.prove
 (`!f s:A->bool. FINITE(s) ==> abs(sum s f) <= sum s (\x. abs(f x))`,
  ("@binding:iterate.ml:2128:4:SUM_ABS:0", {miz|!(f:A->real) s. (FINITE s ==> abs (sum s f) <= sum s (\x. abs (f x)))
proof
  let f be A->real;
  abs (sum {} f) <= sum {} (\x. abs (f x)) /\
  (forall x s.
       abs (sum s f) <= sum s (\x. abs (f x)) /\ ~(x IN s) /\ FINITE s
       ==> abs (sum (x INSERT s) f) <= sum (x INSERT s) (\x. abs (f x))) [sufficient] by SIMP_TAC
    [SUM_CLAUSES;
    REAL_ABS_NUM;
    REAL_LE_REFL;
    REAL_ARITH `abs(a) <= b ==> abs(x + a) <= abs(x) + b`];
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let SUM_ABS_LE = Miz3_inline.prove
 (`!f:A->real g s:A->bool.
        FINITE s /\ (!x. x IN s ==> abs(f x) <= g x)
        ==> abs(sum s f) <= sum s g`,
  ("@binding:iterate.ml:2134:4:SUM_ABS_LE:0", {miz|!(f:A->real) g s. (FINITE s /\ (forall x. x IN s ==> abs (f x) <= g x)
==> abs (sum s f) <= sum s g)
proof
  let f g be A->real;
  let s be A->bool;
  assume FINITE s /\ (forall x. x IN s ==> abs (f x) <= g x) [hyp];
  exists y. abs (sum s f) <= y /\ y <= sum s g [sufficient]
  proof
    take sum s (\x. abs (f x));
    FINITE s /\ (forall x. x IN s ==> (\x. abs (f x)) x <= g x) [sufficient3] by ASM_REWRITE_TAC [], hyp;
    sum s (\x. abs (f x)) <= sum s g [sufficient2] by MATCH_MP_TAC SUM_LE, sufficient3;
  qed by ASM_SIMP_TAC [SUM_ABS], hyp, sufficient2;
qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient;
|miz}));;

let SUM_CONST = Miz3_inline.prove
 (`!c s:A->bool. FINITE s ==> (sum s (\n. c) = &(CARD s) * c)`,
  ("@binding:iterate.ml:2143:4:SUM_CONST:0", {miz|!c (s:A->bool). (FINITE s ==> sum s (\n. c) = &(CARD s) * c)
proof
  let c be real;
  (sum :(A->bool)->(A->real)->real) ({} :A->bool) (\n. c) =
  &(CARD ({} :A->bool)) * c /\
  (forall x s.
       (sum :(A->bool)->(A->real)->real) s (\n. c) = &(CARD s) * c /\
       ~(x IN s) /\
       FINITE s
       ==> (sum :(A->bool)->(A->real)->real) (x INSERT s) (\n. c) =
           &(CARD (x INSERT s)) * c) [sufficient]
  proof
    &0 = &0 * c /\
    (forall x (s :A->bool).
         sum (s :A->bool) (\n. c) = &(CARD (s :A->bool)) * c /\
         ~(x IN (s :A->bool)) /\
         FINITE (s :A->bool)
         ==> c + &(CARD (s :A->bool)) * c = (&(CARD (s :A->bool)) + &1) * c) [sufficient2]
    proof
      &0 = &0 * c [first] by REAL_ARITH_TAC;
      now [second]
        let x be A;
        let s be A->bool;
        assume sum s (\n. c) = &(CARD s) * c [hyp];
        assume ~(x IN s) [hyp2];
        assume FINITE s [hyp3];
        thus c + &(CARD s) * c = (&(CARD s) + &1) * c by REAL_ARITH_TAC, hyp, hyp2, hyp3;
      end;
    qed by REPEAT STRIP_TAC, first, second;
  qed by SIMP_TAC [SUM_CLAUSES; CARD_CLAUSES; GSYM REAL_OF_NUM_SUC], sufficient2;
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let SUM_POS_LE = Miz3_inline.prove
 (`!s:A->bool. (!x. x IN s ==> &0 <= f x) ==> &0 <= sum s f`,
  ("@binding:iterate.ml:2149:4:SUM_POS_LE:0", {miz|parameter f be A->real;
!(s:A->bool).
    (!(x:A).
         (x:A) IN (s:A->bool)
         ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
             ((f:A->real) (x:A)))
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((sum:(A->bool)->(A->real)->real) (s:A->bool) (f:A->real)) [1]
proof
  let s be A->bool;
  assume !(x:A).
             (x:A) IN (s:A->bool)
             ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
                 ((f:A->real) (x:A)) [2];
  (FINITE:(A->bool)->bool)
  {(x:A) | (x:A) IN (s:A->bool) /\
           ~((f:A->real) (x:A) = (real_of_num:num->real)0)}
  ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((sum:(A->bool)->(A->real)->real) (s:A->bool) (f:A->real)) [3]
  proof
    assume (FINITE:(A->bool)->bool)
           {(x:A) | (x:A) IN (s:A->bool) /\
                    ~((f:A->real) (x:A) = (real_of_num:num->real)0)} [4];
    ((FINITE:(A->bool)->bool)
     {(x:A) | (x:A) IN (s:A->bool) /\
              ~((f:A->real) (x:A) = (real_of_num:num->real)0)} /\
     (!(x:A).
          (x:A) IN
          {(x:A) | (x:A) IN (s:A->bool) /\
                   ~((f:A->real) (x:A) = (real_of_num:num->real)0)}
          ==> (real_le:real->real->bool)
              ((\(x:A). (real_of_num:num->real)0) (x:A))
              ((f:A->real) (x:A)))
     ==> (real_le:real->real->bool)
         ((sum:(A->bool)->(A->real)->real)
          {(x:A) | (x:A) IN (s:A->bool) /\
                   ~((f:A->real) (x:A) = (real_of_num:num->real)0)}
         (\(x:A). (real_of_num:num->real)0))
         ((sum:(A->bool)->(A->real)->real)
          {(x:A) | (x:A) IN (s:A->bool) /\
                   ~((f:A->real) (x:A) = (real_of_num:num->real)0)}
         (f:A->real)))
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((sum:(A->bool)->(A->real)->real)
         {(x:A) | (x:A) IN (s:A->bool) /\
                  ~((f:A->real) (x:A) = (real_of_num:num->real)0)}
        (f:A->real)) [5]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [SUM_0; IN_ELIM_THM])),2,4;
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((sum:(A->bool)->(A->real)->real)
     {(x:A) | (x:A) IN (s:A->bool) /\
              ~((f:A->real) (x:A) = (real_of_num:num->real)0)}
    (f:A->real)) [6] by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "\\x:A. &0";
     parse_term "f:A->real";
     parse_term "{x:A | x IN s /\\ ~(f x = &0)}"] SUM_LE)),2,4,5;
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((sum:(A->bool)->(A->real)->real)
     ((support:(real->real->real)->(A->real)->(A->bool)->A->bool)
      (real_add:real->real->real)
      (f:A->real)
     (s:A->bool))
    (f:A->real)) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [support; NEUTRAL_REAL_ADD]),2,4,6;
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((sum:(A->bool)->(A->real)->real) (s:A->bool) (f:A->real)) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [GSYM SUM_SUPPORT]),2,4,7;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [SUM_DEGENERATE; REAL_LE_REFL]),2,4,8;
  ~(FINITE:(A->bool)->bool)
   {(x:A) | (x:A) IN (s:A->bool) /\
            ~((f:A->real) (x:A) = (real_of_num:num->real)0)}
  ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((sum:(A->bool)->(A->real)->real) (s:A->bool) (f:A->real)) [9]
  proof
    assume ~(FINITE:(A->bool)->bool)
            {(x:A) | (x:A) IN (s:A->bool) /\
                     ~((f:A->real) (x:A) = (real_of_num:num->real)0)} [10];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [SUM_DEGENERATE; REAL_LE_REFL]),2,10;
qed
  by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "FINITE {x:A | x IN s /\\ ~(f x = &0)}")),2,3,9;
|miz}));;

let SUM_POS_BOUND = Miz3_inline.prove
 (`!f b s:A->bool.
        FINITE s /\ (!x. x IN s ==> &0 <= f x) /\ sum s f <= b
        ==> !x:A. x IN s ==> f x <= b`,
  ("@binding:iterate.ml:2160:4:SUM_POS_BOUND:0", {miz|!(f:A->real) b s. (FINITE s /\ (forall x. x IN s ==> &0 <= f x) /\ sum s f <= b
==> (forall x. x IN s ==> f x <= b))
proof
  let f be A->real;
  let b be real;
  forall x s.
      ((forall x. x IN s ==> &0 <= f x)
       ==> sum s f <= b
       ==> (forall x. x IN s ==> f x <= b)) /\
      ~(x IN s) /\
      FINITE s
      ==> (forall x'. x' = x \/ x' IN s ==> &0 <= f x')
      ==> f x + sum s f <= b
      ==> (forall x'. x' = x \/ x' IN s ==> f x' <= b) [sufficient3] by MESON_TAC
    [SUM_POS_LE;
    REAL_ARITH
      `&0 <= x /\ &0 <= y /\ x + y <= b ==> x <= b /\ y <= b`];
  ((forall x. x IN {} ==> &0 <= f x)
   ==> sum {} f <= b
   ==> (forall x. x IN {} ==> f x <= b)) /\
  (forall x s.
       ((forall x. x IN s ==> &0 <= f x)
        ==> sum s f <= b
        ==> (forall x. x IN s ==> f x <= b)) /\
       ~(x IN s) /\
       FINITE s
       ==> (forall x'. x' IN x INSERT s ==> &0 <= f x')
       ==> sum (x INSERT s) f <= b
       ==> (forall x'. x' IN x INSERT s ==> f x' <= b)) [sufficient2] by SIMP_TAC [SUM_CLAUSES; NOT_IN_EMPTY; IN_INSERT], sufficient3;
  forall s.
      FINITE s
      ==> (forall x. x IN s ==> &0 <= f x)
      ==> sum s f <= b
      ==> (forall x. x IN s ==> f x <= b) [sufficient] by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let SUM_POS_EQ_0 = Miz3_inline.prove
 (`!f s:A->bool.
        FINITE s /\ (!x. x IN s ==> &0 <= f x) /\ (sum s f = &0)
        ==> !x. x IN s ==> f x = &0`,
  ("@binding:iterate.ml:2170:4:SUM_POS_EQ_0:0", {miz|!(f:A->real) s. (FINITE s /\ (forall x. x IN s ==> &0 <= f x) /\ sum s f = &0
==> (forall x. x IN s ==> f x = &0)) by (REWRITE_TAC [GSYM REAL_LE_ANTISYM] THEN MESON_TAC [SUM_POS_BOUND; SUM_POS_LE]);
|miz}));;

let SUM_ZERO_EXISTS = Miz3_inline.prove
 (`!(u:A->real) s.
         FINITE s /\ sum s u = &0
         ==> (!i. i IN s ==> u i = &0) \/
             (?j k. j IN s /\ u j < &0 /\ k IN s /\ u k > &0)`,
  ("@binding:iterate.ml:2177:4:SUM_ZERO_EXISTS:0", {miz|!(u:A->real) s. (FINITE s /\ sum s u = &0
==> (forall i. i IN s ==> u i = &0) \/
    (exists j k. j IN s /\ u j < &0 /\ k IN s /\ u k > &0))
proof
  let u be A->real;
  let s be A->bool;
  assume FINITE s /\ sum s u = &0 [hyp];
  now [branch]
    assume exists j k. j IN s /\ u j < &0 /\ k IN s /\ u k > &0 [hyp2];
    thus (forall i. i IN s ==> u i = &0) \/
    (exists j k. j IN s /\ u j < &0 /\ k IN s /\ u k > &0) by ASM_REWRITE_TAC [], hyp2;
  end;
  now [branch2]
    assume forall i. i IN s ==> &0 <= u i [hyp3];
    thus (forall i. i IN s ==> u i = &0) \/
    (exists j k. j IN s /\ u j < &0 /\ k IN s /\ u k > &0)
    proof
      FINITE s /\ (forall i. i IN s ==> &0 <= u i) /\ sum s u = &0 [sufficient2] by ASM_REWRITE_TAC [SUM_NEG; REAL_NEG_0], hyp, hyp3;
      forall i. i IN s ==> u i = &0 [sufficient] by MATCH_MP_TAC SUM_POS_EQ_0, sufficient2;
    qed by DISJ1_TAC, hyp, hyp3, sufficient;
  end;
  now [branch3]
    assume forall i. i IN s ==> &0 <= --u i [hyp4];
    thus (forall i. i IN s ==> u i = &0) \/
    (exists j k. j IN s /\ u j < &0 /\ k IN s /\ u k > &0)
    proof
      FINITE s /\
      (forall i. i IN s ==> &0 <= --u i) /\
      sum s (\i. --u i) = &0 [sufficient5] by ASM_REWRITE_TAC [SUM_NEG; REAL_NEG_0], hyp, hyp4;
      forall i. i IN s ==> --u i = &0 [sufficient4] by MATCH_MP_TAC SUM_POS_EQ_0, sufficient5;
      forall i. i IN s ==> u i = &0 [sufficient3] by ONCE_REWRITE_TAC [REAL_ARITH `x = &0 <=> --x = &0`], sufficient4;
    qed by DISJ1_TAC, hyp, hyp4, sufficient3;
  end;
qed by REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC
  (MESON
     [REAL_ARITH
        `(&0 <= --u <=> ~(u > &0)) /\ (&0 <= u <=> ~(u < &0))`]
     `(?j k:A. j IN s /\ u j < &0 /\ k IN s /\ u k > &0) \/
      (!i. i IN s ==> &0 <= u i) \/ (!i. i IN s ==> &0 <= --(u i))`), hyp, branch, branch2, branch3;
|miz}));;

let SUM_DELETE = Miz3_inline.prove
 (`!f s a:A. FINITE s /\ a IN s ==> sum (s DELETE a) f = sum s f - f(a)`,
  ("@binding:iterate.ml:2190:4:SUM_DELETE:0", {miz|!(f:A->real) s a. (FINITE s /\ a IN s ==> sum (s DELETE a) f = sum s f - f a) by SIMP_TAC
  [REAL_ARITH `y = z - x <=> x + y = z:real`;
  sum;
  ITERATE_DELETE;
  MONOIDAL_REAL_ADD];
|miz}));;

let SUM_DELETE_CASES = Miz3_inline.prove
 (`!f s a:A. FINITE s
             ==> sum (s DELETE a) f = if a IN s then sum s f - f(a)
                                      else sum s f`,
  ("@binding:iterate.ml:2195:4:SUM_DELETE_CASES:0", {miz|!(f:A->real) s a. (FINITE s
==> sum (s DELETE a) f = (if a IN s then sum s f - f a else sum s f))
proof
  let f be A->real;
  let s be A->bool;
  let a be A;
  assume FINITE s [hyp];
  cases;
  suppose a IN s [case_hyp];
  qed by ASM_SIMP_TAC
    [SET_RULE `~(a IN s) ==> (s DELETE a = s)`; SUM_DELETE], hyp, case_hyp;
  suppose ~(a IN s) [case_hyp2];
  qed by ASM_SIMP_TAC
    [SET_RULE `~(a IN s) ==> (s DELETE a = s)`; SUM_DELETE], case_hyp2;
end;
|miz}));;

let SUM_SING = Miz3_inline.prove
 (`!f x:A. sum {x} f = f(x)`,
  ("@binding:iterate.ml:2202:4:SUM_SING:0", {miz|!(f:A->real) x. (sum {x} f = f x) by SIMP_TAC [SUM_CLAUSES; FINITE_RULES; NOT_IN_EMPTY; REAL_ADD_RID];
|miz}));;

let SUM_DELTA = Miz3_inline.prove
 (`!s a. sum s (\x. if x = a:A then b else &0) = if a IN s then b else &0`,
  ("@binding:iterate.ml:2206:4:SUM_DELTA:0", {miz|parameter b be real;
!(s:A->bool) a. (sum s (\x. if x = a then b else &0) = (if a IN s then b else &0)) by (REWRITE_TAC [sum; GSYM NEUTRAL_REAL_ADD] THEN SIMP_TAC [ITERATE_DELTA; MONOIDAL_REAL_ADD]);
|miz}));;

let SUM_SWAP = Miz3_inline.prove
 (`!f:A->B->real s t.
      FINITE(s) /\ FINITE(t)
      ==> (sum s (\i. sum t (f i)) = sum t (\j. sum s (\i. f i j)))`,
  ("@binding:iterate.ml:2211:4:SUM_SWAP:0", {miz|!(f:A->B->real) s t. (FINITE s /\ FINITE t
==> sum s (\i. sum t (f i)) = sum t (\j. sum s (\i. f i j)))
proof
  let f be A->B->real;
  (forall t.
       FINITE t
       ==> sum {} (\i. sum t (f i)) = sum t (\j. sum {} (\i. f i j))) /\
  (forall x s.
       (forall t.
            FINITE t
            ==> sum s (\i. sum t (f i)) = sum t (\j. sum s (\i. f i j))) /\
       ~(x IN s) /\
       FINITE s
       ==> (forall t.
                FINITE t
                ==> sum (x INSERT s) (\i. sum t (f i)) =
                    sum t (\j. sum (x INSERT s) (\i. f i j)))) [sufficient2] by SIMP_TAC [SUM_CLAUSES; SUM_0; SUM_ADD; ETA_AX];
  forall s.
      FINITE s
      ==> (forall t.
               FINITE t
               ==> sum s (\i. sum t (f i)) =
                   sum t (\j. sum s (\i. f i j))) [sufficient] by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let SUM_IMAGE = Miz3_inline.prove
 (`!(f:A->B) g s.
        (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
        ==> sum (IMAGE f s) g = sum s (g o f)`,
  ("@binding:iterate.ml:2219:4:SUM_IMAGE:0", {miz|!(f:A->B) g s. ((forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
==> sum (IMAGE f s) g = sum s (g o f))
proof
  (monoidal :(real->real->real)->bool) (+) [sufficient2] by REWRITE_TAC [MONOIDAL_REAL_ADD];
  forall f (g :B->real) s.
      (forall (x :A) y.
           (x :A) IN s /\ y IN s /\ f (x :A) = f y ==> (x :A) = y)
      ==> iterate (+) (IMAGE f s) (g :B->real) =
          iterate (+) s ((g :B->real) o f) [sufficient] by MATCH_MP_TAC ITERATE_IMAGE, sufficient2;
qed by REWRITE_TAC [sum; GSYM NEUTRAL_REAL_ADD], sufficient;
|miz}));;

let SUM_SUPERSET = Miz3_inline.prove
 (`!f:A->real u v.
        u SUBSET v /\ (!x. x IN v /\ ~(x IN u) ==> (f(x) = &0))
        ==> (sum v f = sum u f)`,
  ("@binding:iterate.ml:2226:4:SUM_SUPERSET:0", {miz|!(f:A->real) u v. (u SUBSET v /\ (forall x. x IN v /\ ~(x IN u) ==> f x = &0)
==> sum v f = sum u f) by SIMP_TAC [sum; GSYM NEUTRAL_REAL_ADD; ITERATE_SUPERSET; MONOIDAL_REAL_ADD];
|miz}));;

let SUM_UNIV = Miz3_inline.prove
 (`!f:A->real s. support (+) f (:A) SUBSET s ==> sum s f = sum (:A) f`,
  ("@binding:iterate.ml:2232:4:SUM_UNIV:0", {miz|!f s. (support (+) f (:A) SUBSET s ==> sum s f = sum (:A) f)
proof
  (monoidal :(real->real->real)->bool) (+) [sufficient2] by REWRITE_TAC [MONOIDAL_REAL_ADD];
  forall (f :A->real) s.
      support (+) (f :A->real) (:A) SUBSET s
      ==> iterate (+) s (f :A->real) = iterate (+) (:A) (f :A->real) [sufficient] by MATCH_MP_TAC ITERATE_UNIV, sufficient2;
qed by REWRITE_TAC [sum], sufficient;
|miz}));;

let SUM_UNION_RZERO = Miz3_inline.prove
 (`!f:A->real u v.
        FINITE u /\ (!x. x IN v /\ ~(x IN u) ==> (f(x) = &0))
        ==> sum (u UNION v) f = sum u f`,
  ("@binding:iterate.ml:2237:4:SUM_UNION_RZERO:0", {miz|!(f:A->real) (u:A->bool) (v:A->bool).
    (FINITE:(A->bool)->bool) (u:A->bool) /\
    (!(x:A).
         (x:A) IN (v:A->bool) /\ ~((x:A) IN (u:A->bool))
         ==> (f:A->real) (x:A) = (real_of_num:num->real)0)
    ==> (sum:(A->bool)->(A->real)->real)
        ((u:A->bool) UNION (v:A->bool))
        (f:A->real) =
        (sum:(A->bool)->(A->real)->real) (u:A->bool) (f:A->real) [1]
proof
  !(v:A->bool) (u:A->bool) (f:A->real).
      (!(x:A).
           (x:A) IN (v:A->bool) /\ ~((x:A) IN (u:A->bool))
           ==> (f:A->real) (x:A) = (real_of_num:num->real)0)
      ==> (FINITE:(A->bool)->bool) (u:A->bool)
      ==> (sum:(A->bool)->(A->real)->real)
          ((u:A->bool) UNION (v:A->bool))
          (f:A->real) =
          (sum:(A->bool)->(A->real)->real) (u:A->bool) (f:A->real) [2]
  proof
    let v u be A->bool;
    let f be A->real;
    assume !(x:A).
               (x:A) IN (v:A->bool) /\ ~((x:A) IN (u:A->bool))
               ==> (f:A->real) (x:A) = (real_of_num:num->real)0 [3];
    assume (FINITE:(A->bool)->bool) (u:A->bool) [4];
    (u:A->bool) SUBSET (u:A->bool) UNION (v:A->bool) DIFF (u:A->bool) /\
    (!(x:A).
         (x:A) IN (u:A->bool) UNION (v:A->bool) DIFF (u:A->bool) /\
         ~((x:A) IN (u:A->bool))
         ==> (f:A->real) (x:A) = (real_of_num:num->real)0) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [IN_UNION; IN_DIFF; SUBSET]),4,3;
    (sum:(A->bool)->(A->real)->real)
    ((u:A->bool) UNION (v:A->bool) DIFF (u:A->bool))
    (f:A->real) =
    (sum:(A->bool)->(A->real)->real) (u:A->bool) (f:A->real) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SUM_SUPERSET),4,3,5;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lemma =\n  prove ((parse_term \"u UNION v = u UNION (v DIFF u)\"), (SET_TAC [])) in\nONCE_REWRITE_TAC [lemma]"),4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let SUM_UNION_LZERO = Miz3_inline.prove
 (`!f:A->real u v.
        FINITE v /\ (!x. x IN u /\ ~(x IN v) ==> (f(x) = &0))
        ==> sum (u UNION v) f = sum v f`,
  ("@binding:iterate.ml:2246:4:SUM_UNION_LZERO:0", {miz|!(f:A->real) u v. (FINITE v /\ (forall x. x IN u /\ ~(x IN v) ==> f x = &0)
==> sum (u UNION v) f = sum v f) by MESON_TAC [SUM_UNION_RZERO; UNION_COMM];
|miz}));;

let SUM_RESTRICT = Miz3_inline.prove
 (`!f s:A->bool.
        FINITE s ==> sum s (\x. if x IN s then f(x) else &0) = sum s f`,
  ("@binding:iterate.ml:2252:4:SUM_RESTRICT:0", {miz|!(f:A->real) s. (FINITE s ==> sum s (\x. if x IN s then f x else &0) = sum s f)
proof
  let f be A->real;
  let s be A->bool;
  assume FINITE s [hyp];
  forall x. x IN s ==> (\x. if x IN s then f x else &0) x = f x [sufficient] by ASM_SIMP_TAC [];
qed by MATCH_MP_TAC SUM_EQ, sufficient;
|miz}));;

let SUM_BOUND = Miz3_inline.prove
 (`!s f b. FINITE s /\ (!x:A. x IN s ==> f(x) <= b)
           ==> sum s f <= &(CARD s) * b`,
  ("@binding:iterate.ml:2257:4:SUM_BOUND:0", {miz|!(s:A->bool) f b. (FINITE s /\ (forall x. x IN s ==> f x <= b)
==> sum s f <= &(CARD s) * b) by SIMP_TAC [GSYM SUM_CONST; SUM_LE];
|miz}));;

let SUM_BOUND_GEN = Miz3_inline.prove
 (`!s f b. FINITE s /\ ~(s = {}) /\ (!x:A. x IN s ==> f(x) <= b / &(CARD s))
           ==> sum s f <= b`,
  ("@binding:iterate.ml:2262:4:SUM_BOUND_GEN:0", {miz|!(s:A->bool) f b. (FINITE s /\ ~(s = {}) /\ (forall x. x IN s ==> f x <= b / &(CARD s))
==> sum s f <= b) by MESON_TAC [SUM_BOUND; REAL_DIV_LMUL; REAL_OF_NUM_EQ; HAS_SIZE_0; HAS_SIZE];
|miz}));;

let SUM_ABS_BOUND = Miz3_inline.prove
 (`!s f b. FINITE s /\ (!x:A. x IN s ==> abs(f(x)) <= b)
           ==> abs(sum s f) <= &(CARD s) * b`,
  ("@binding:iterate.ml:2268:4:SUM_ABS_BOUND:0", {miz|!(s:A->bool) f b. (FINITE s /\ (forall x. x IN s ==> abs (f x) <= b)
==> abs (sum s f) <= &(CARD s) * b)
proof
  let s be A->bool;
  let f be A->real;
  let b be real;
  assume FINITE s /\ (forall x. x IN s ==> abs (f x) <= b) [hyp];
  exists y. abs (sum s f) <= y /\ y <= &(CARD s) * b [sufficient]
  proof
    take sum s (\x. abs (f x));
  qed by ASM_SIMP_TAC [SUM_BOUND; SUM_ABS], hyp;
qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient;
|miz}));;

let SUM_BOUND_LT = Miz3_inline.prove
 (`!s f b. FINITE s /\ (!x:A. x IN s ==> f x <= b) /\ (?x. x IN s /\ f x < b)
           ==> sum s f < &(CARD s) * b`,
  ("@binding:iterate.ml:2275:4:SUM_BOUND_LT:0", {miz|!(s:A->bool) f b. (FINITE s /\
(forall x. x IN s ==> f x <= b) /\
(exists x. x IN s /\ f x < b)
==> sum s f < &(CARD s) * b)
proof
  now [sufficient]
    let x be A;
    let f be A->real;
    let s be A->bool;
    let b be real;
    assume FINITE s [hyp];
    assume forall x. x IN s ==> f x <= b [hyp2];
    assume x IN s [hyp3];
    assume f x < b [hyp4];
    thus sum s f < &(CARD s) * b
    proof
      exists y. sum s f < y /\ y <= &(CARD s) * b [sufficient2]
      proof
        take sum s (\x. b);
        thus sum s f < sum s (\x. b)
        proof
          FINITE s /\
          (forall x. x IN s ==> f x <= (\x. b) x) /\
          (exists x. x IN s /\ f x < (\x. b) x) [sufficient3] by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC []), hyp, hyp2, hyp3, hyp4;
        qed by MATCH_MP_TAC SUM_LT, sufficient3;
        thus sum s (\x. b) <= &(CARD s) * b by ASM_SIMP_TAC [SUM_CONST; REAL_LE_REFL], hyp;
      end;
    qed by MATCH_MP_TAC REAL_LTE_TRANS, sufficient2;
  end;
qed by REPEAT STRIP_TAC, sufficient;
|miz}));;

let SUM_BOUND_LT_ALL = Miz3_inline.prove
 (`!s f b. FINITE s /\ ~(s = {}) /\ (!x:A. x IN s ==> f(x) < b)
           ==> sum s f <  &(CARD s) * b`,
  ("@binding:iterate.ml:2283:4:SUM_BOUND_LT_ALL:0", {miz|!(s:A->bool) f b. (FINITE s /\ ~(s = {}) /\ (forall x. x IN s ==> f x < b)
==> sum s f < &(CARD s) * b) by MESON_TAC [MEMBER_NOT_EMPTY; REAL_LT_IMP_LE; SUM_BOUND_LT];
|miz}));;

let SUM_BOUND_LT_GEN = Miz3_inline.prove
 (`!s f b. FINITE s /\ ~(s = {}) /\ (!x:A. x IN s ==> f(x) < b / &(CARD s))
           ==> sum s f < b`,
  ("@binding:iterate.ml:2288:4:SUM_BOUND_LT_GEN:0", {miz|!(s:A->bool) f b. (FINITE s /\ ~(s = {}) /\ (forall x. x IN s ==> f x < b / &(CARD s))
==> sum s f < b) by MESON_TAC
  [SUM_BOUND_LT_ALL; REAL_DIV_LMUL; REAL_OF_NUM_EQ; HAS_SIZE_0; HAS_SIZE];
|miz}));;

let SUM_UNION_EQ = Miz3_inline.prove
 (`!s t u:A->bool.
        FINITE u /\ s INTER t = {} /\ s UNION t = u
        ==> sum s f + sum t f = sum u f`,
  ("@binding:iterate.ml:2294:4:SUM_UNION_EQ:0", {miz|parameter f be A->real;
forall s t u.
    FINITE u /\ s INTER t = {} /\ s UNION t = u
    ==> sum s f + sum t f = sum u f by MESON_TAC [SUM_UNION; DISJOINT; FINITE_SUBSET; SUBSET_UNION];
|miz}));;

let SUM_EQ_SUPERSET = Miz3_inline.prove
 (`!f s t:A->bool.
        FINITE t /\ t SUBSET s /\
        (!x. x IN t ==> (f x = g x)) /\
        (!x. x IN s /\ ~(x IN t) ==> (f(x) = &0))
        ==> (sum s f = sum t g)`,
  ("@binding:iterate.ml:2300:4:SUM_EQ_SUPERSET:0", {miz|parameter g be A->real;
forall f s t.
    FINITE t /\
    t SUBSET s /\
    (forall x. x IN t ==> f x = g x) /\
    (forall x. x IN s /\ ~(x IN t) ==> f x = &0)
    ==> sum s f = sum t g by MESON_TAC [SUM_SUPERSET; SUM_EQ];
|miz}));;

let SUM_RESTRICT_SET = Miz3_inline.prove
 (`!P s f. sum {x:A | x IN s /\ P x} f = sum s (\x. if P x then f x else &0)`,
  ("@binding:iterate.ml:2308:4:SUM_RESTRICT_SET:0", {miz|!(P:A->bool) s f. (sum {x | x IN s /\ P x} f = sum s (\x. if P x then f x else &0))
proof
  (monoidal :(real->real->real)->bool) (+) [sufficient2] by REWRITE_TAC [MONOIDAL_REAL_ADD];
  forall P s (f :A->real).
      iterate (+) {x | x IN s /\ P x} (f :A->real) =
      iterate (+) s (\x. if P x then (f :A->real) x else neutral (+)) [sufficient] by MATCH_MP_TAC ITERATE_RESTRICT_SET, sufficient2;
qed by REWRITE_TAC [sum; GSYM NEUTRAL_REAL_ADD], sufficient;
|miz}));;

let SUM_SUM_RESTRICT = Miz3_inline.prove
 (`!(R:A->B->bool) f s t.
        FINITE s /\ FINITE t
        ==> (sum s (\x. sum {y | y IN t /\ R x y} (\y. f x y)) =
             sum t (\y. sum {x | x IN s /\ R x y} (\x. f x y)))`,
  ("@binding:iterate.ml:2313:4:SUM_SUM_RESTRICT:0", {miz|!(R:A->B->bool) f s t. (FINITE s /\ FINITE t
==> sum s (\x. sum {y | y IN t /\ R x y} (\y. f x y)) =
    sum t (\y. sum {x | x IN s /\ R x y} (\x. f x y)))
proof
  let R be A->B->bool;
  let f be A->B->real;
  let s be A->bool;
  let t be B->bool;
qed by (SIMP_TAC [SUM_RESTRICT_SET] THEN DISCH_THEN (fun th -> REWRITE_TAC [MATCH_MP SUM_SWAP th]));
|miz}));;

let CARD_EQ_SUM = Miz3_inline.prove
 (`!s:A->bool. FINITE s ==> (&(CARD s) = sum s (\x. &1))`,
  ("@binding:iterate.ml:2321:4:CARD_EQ_SUM:0", {miz|!(s:A->bool). (FINITE s ==> &(CARD s) = sum s (\x. &1)) by SIMP_TAC [SUM_CONST; REAL_MUL_RID];
|miz}));;

let SUM_MULTICOUNT_GEN = Miz3_inline.prove
 (`!R:A->B->bool s t k.
        FINITE s /\ FINITE t /\
        (!j. j IN t ==> (CARD {i | i IN s /\ R i j} = k(j)))
        ==> (sum s (\i. &(CARD {j | j IN t /\ R i j})) =
             sum t (\i. &(k i)))`,
  ("@binding:iterate.ml:2325:4:SUM_MULTICOUNT_GEN:0", {miz|!(R:A->B->bool) s t k. (FINITE s /\
FINITE t /\
(forall j. j IN t ==> CARD {i | i IN s /\ R i j} = k j)
==> sum s (\i. &(CARD {j | j IN t /\ R i j})) = sum t (\i. &(k i)))
proof
  let R be A->B->bool;
  let s be A->bool;
  let t be B->bool;
  let k be B->num;
  (FINITE s /\ FINITE t) /\
  (forall j. j IN t ==> CARD {i | i IN s /\ R i j} = k j)
  ==> sum s (\i. &(CARD {j | j IN t /\ R i j})) = sum t (\i. &(k i)) [sufficient]
  proof
    now [sufficient2]
      assume FINITE s /\ FINITE t [hyp];
      assume forall j. j IN t ==> CARD {i | i IN s /\ R i j} = k j [hyp2];
      thus sum s (\i. &(CARD {j | j IN t /\ R i j})) = sum t (\i. &(k i))
      proof
        exists y.
            sum s (\i. &(CARD {j | j IN t /\ R i j})) = y /\
            y = sum t (\i. &(k i)) [sufficient3]
        proof
          take sum s (\i. sum {j | j IN t /\ R i j} (\j. &1));
          thus sum s (\i. &(CARD {j | j IN t /\ R i j})) =
          sum s (\i. sum {j | j IN t /\ R i j} (\j. &1))
          proof
            forall x.
                x IN s
                ==> (\i. &(CARD {j | j IN t /\ R i j})) x =
                    (\i. sum {j | j IN t /\ R i j} (\j. &1)) x [sufficient6]
            proof
              forall x.
                  x IN s
                  ==> &(CARD {j | j IN t /\ R x j}) =
                      sum {j | j IN t /\ R x j} (\j. &1) [sufficient7]
              proof
                let x be A;
                assume x IN s [hyp3];
              qed by ASM_SIMP_TAC [CARD_EQ_SUM; FINITE_RESTRICT], hyp;
            qed by ASM_REWRITE_TAC [], hyp, hyp2, sufficient7;
          qed by MATCH_MP_TAC SUM_EQ, sufficient6;
          thus sum s (\i. sum {j | j IN t /\ R i j} (\j. &1)) = sum t (\i. &(k i))
          proof
            forall x.
                x IN t
                ==> (\j. sum {i | i IN s /\ R i j} (\i. &1)) x = (\i. &(k i)) x [sufficient5] by (ASM_SIMP_TAC [SUM_CONST; FINITE_RESTRICT] THEN REWRITE_TAC [REAL_MUL_RID]), hyp, hyp2;
            sum t (\j. sum {i | i IN s /\ R i j} (\i. &1)) = sum t (\i. &(k i)) [sufficient4] by MATCH_MP_TAC SUM_EQ, sufficient5;
          qed by FIRST_ASSUM (fun th -> ONCE_REWRITE_TAC [MATCH_MP SUM_SUM_RESTRICT th]), hyp, hyp2, sufficient4;
        end;
      qed by MATCH_MP_TAC EQ_TRANS, sufficient3;
    end;
  qed by DISCH_THEN (CONJUNCTS_THEN ASSUME_TAC), sufficient2;
qed by REWRITE_TAC [CONJ_ASSOC], sufficient;
|miz}));;

let SUM_MULTICOUNT = Miz3_inline.prove
 (`!R:A->B->bool s t k.
        FINITE s /\ FINITE t /\
        (!j. j IN t ==> (CARD {i | i IN s /\ R i j} = k))
        ==> (sum s (\i. &(CARD {j | j IN t /\ R i j})) = &(k * CARD t))`,
  ("@binding:iterate.ml:2344:4:SUM_MULTICOUNT:0", {miz|!(R:A->B->bool) s t k. (FINITE s /\
FINITE t /\
(forall j. j IN t ==> CARD {i | i IN s /\ R i j} = k)
==> sum s (\i. &(CARD {j | j IN t /\ R i j})) = &(k * CARD t))
proof
  let R be A->B->bool;
  let s be A->bool;
  let t be B->bool;
  let k be num;
  assume FINITE s /\
  FINITE t /\
  (forall j. j IN t ==> CARD {i | i IN s /\ R i j} = k) [hyp];
  exists y.
      sum s (\i. &(CARD {j | j IN t /\ R i j})) = y /\ y = &(k * CARD t) [sufficient]
  proof
    take sum t (\i. &k);
    thus sum s (\i. &(CARD {j | j IN t /\ R i j})) = sum t (\i. &k) by MATCH_MP_TAC SUM_MULTICOUNT_GEN, hyp;
    thus sum t (\i. &k) = &(k * CARD t) by (ASM_SIMP_TAC [SUM_CONST; REAL_OF_NUM_MUL] THEN REWRITE_TAC [MULT_AC]), hyp;
  end;
qed by MATCH_MP_TAC EQ_TRANS, sufficient;
|miz}));;

let SUM_IMAGE_GEN = Miz3_inline.prove
 (`!f:A->B g s.
        FINITE s
        ==> sum s g =
            sum (IMAGE f s) (\y. sum {x | x IN s /\ f x = y} g)`,
  ("@binding:iterate.ml:2354:4:SUM_IMAGE_GEN:0", {miz|!(f:A->B) g s. (FINITE s
==> sum s g = sum (IMAGE f s) (\y. sum {x | x IN s /\ f x = y} g))
proof
  (monoidal :(real->real->real)->bool) (+) [sufficient2] by REWRITE_TAC [MONOIDAL_REAL_ADD];
  forall (f :A->B) (g :A->real) s.
      FINITE s
      ==> iterate (+) s (g :A->real) =
          iterate (+) (IMAGE (f :A->B) s)
          (\y. iterate (+) {x | x IN s /\ (f :A->B) x = y} (g :A->real)) [sufficient] by MATCH_MP_TAC ITERATE_IMAGE_GEN, sufficient2;
qed by REWRITE_TAC [sum], sufficient;
|miz}));;

let SUM_GROUP = Miz3_inline.prove
 (`!f:A->B g s t.
        FINITE s /\ IMAGE f s SUBSET t
        ==> sum t (\y. sum {x | x IN s /\ f(x) = y} g) = sum s g`,
  ("@binding:iterate.ml:2362:4:SUM_GROUP:0", {miz|!(f:A->B) g s t. (FINITE s /\ IMAGE f s SUBSET t
==> sum t (\y. sum {x | x IN s /\ f x = y} g) = sum s g)
proof
  let f be A->B;
  let g be A->real;
  let s be A->bool;
  let t be B->bool;
  assume FINITE s /\ IMAGE f s SUBSET t [hyp];
  (FINITE s
   ==> sum s g = sum (IMAGE f s) (\y. sum {x | x IN s /\ f x = y} g))
  ==> sum t (\y. sum {x | x IN s /\ f x = y} g) = sum s g [sufficient]
  proof
    sum s g = sum (IMAGE f s) (\y. sum {x | x IN s /\ f x = y} g)
    ==> sum t (\y. sum {x | x IN s /\ f x = y} g) = sum s g [sufficient2]
    proof
      sum t (\y. sum {x | x IN s /\ f x = y} g) =
      sum (IMAGE f s) (\y. sum {x | x IN s /\ f x = y} g) [sufficient3]
      proof
        IMAGE f s SUBSET t /\
        (forall x.
             x IN t /\ ~(x IN IMAGE f s)
             ==> (\y. sum {x | x IN s /\ f x = y} g) x = &0) [sufficient4]
        proof
          forall x.
              x IN t /\ ~(x IN IMAGE f s)
              ==> sum {x' | x' IN s /\ f x' = x} g = &0 [sufficient5]
          proof
            let x be B;
            assume x IN t /\ ~(x IN IMAGE f s) [hyp2];
            forall x'. x' IN {x' | x' IN s /\ f x' = x} ==> g x' = &0 [sufficient6] by ASM SET_TAC [], hyp, hyp2;
          qed by MATCH_MP_TAC SUM_EQ_0, sufficient6;
        qed by ASM_REWRITE_TAC [], hyp, sufficient5;
      qed by MATCH_MP_TAC SUM_SUPERSET, sufficient4;
    qed by DISCH_THEN SUBST1_TAC, hyp, sufficient3;
  qed by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by MP_TAC
  (ISPECL
     [`f:A->B`; `g:A->real`; `s:A->bool`]
     SUM_IMAGE_GEN), hyp, sufficient;
|miz}));;

let SUM_GROUP_RELATION = Miz3_inline.prove
 (`!R:A->B->bool g s t.
         FINITE s /\
         (!x. x IN s ==> ?!y. y IN t /\ R x y)
         ==> sum t (\y. sum {x | x IN s /\ R x y} g) = sum s g`,
  ("@binding:iterate.ml:2372:4:SUM_GROUP_RELATION:0", {miz|!(R:A->B->bool) (g:A->real) (s:A->bool) (t:B->bool).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (!(x:A).
         (x:A) IN (s:A->bool)
         ==> (?!(y:B).
                  (y:B) IN (t:B->bool) /\ (R:A->B->bool) (x:A) (y:B)))
    ==> (sum:(B->bool)->(B->real)->real) (t:B->bool)
        (\(y:B).
             (sum:(A->bool)->(A->real)->real)
             {(x:A) | (x:A) IN (s:A->bool) /\
                      (R:A->B->bool) (x:A) (y:B)}
             (g:A->real)) =
        (sum:(A->bool)->(A->real)->real) (s:A->bool) (g:A->real) [1]
proof
  !(t:B->bool) (R:A->B->bool) (s:A->bool) (g:A->real).
      (!(x:A).
           (x:A) IN (s:A->bool)
           ==> (?!(y:B).
                    (y:B) IN (t:B->bool) /\ (R:A->B->bool) (x:A) (y:B)))
      ==> (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (sum:(B->bool)->(B->real)->real) (t:B->bool)
          (\(y:B).
               (sum:(A->bool)->(A->real)->real)
               {(x:A) | (x:A) IN (s:A->bool) /\
                        (R:A->B->bool) (x:A) (y:B)}
               (g:A->real)) =
          (sum:(A->bool)->(A->real)->real) (s:A->bool) (g:A->real) [2]
  proof
    let t be B->bool;
    let R be A->B->bool;
    let s be A->bool;
    let g be A->real;
    assume !(x:A).
               (x:A) IN (s:A->bool)
               ==> (?!(y:B).
                        (y:B) IN (t:B->bool) /\
                        (R:A->B->bool) (x:A) (y:B)) [3];
    assume (FINITE:(A->bool)->bool) (s:A->bool) [4];
    !(x:A).
        (x:A) IN (s:A->bool)
        ==> (@(y:B).
                 (y:B) IN (t:B->bool) /\ (R:A->B->bool) (x:A) (y:B)) IN
            (t:B->bool) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),4,3;
    !(x:B).
        (x:B) IN (t:B->bool)
        ==> (\(y:B).
                 (sum:(A->bool)->(A->real)->real)
                 {(x:A) | (x:A) IN (s:A->bool) /\
                          (R:A->B->bool) (x:A) (y:B)}
                 (g:A->real))
            (x:B) =
            (\(y:B).
                 (sum:(A->bool)->(A->real)->real)
                 {(x:A) | (x:A) IN (s:A->bool) /\
                          (@(y:B).
                               (y:B) IN (t:B->bool) /\
                               (R:A->B->bool) (x:A) (y:B)) =
                          (y:B)}
                 (g:A->real))
            (x:B) [6]
    proof
      let x be B;
      assume (x:B) IN (t:B->bool) [7];
      {(x':A) | (x':A) IN (s:A->bool) /\ (R:A->B->bool) (x':A) (x:B)} =
      {(x':A) | (x':A) IN (s:A->bool) /\
                (@(y:B).
                     (y:B) IN (t:B->bool) /\
                     (R:A->B->bool) (x':A) (y:B)) =
                (x:B)} [8]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM SET_TAC []),4,3,7;
      (sum:(A->bool)->(A->real)->real)
      {(x':A) | (x':A) IN (s:A->bool) /\ (R:A->B->bool) (x':A) (x:B)} =
      (sum:(A->bool)->(A->real)->real)
      {(x':A) | (x':A) IN (s:A->bool) /\
                (@(y:B).
                     (y:B) IN (t:B->bool) /\
                     (R:A->B->bool) (x':A) (y:B)) =
                (x:B)} [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),4,3,7,8;
      (sum:(A->bool)->(A->real)->real)
      {(x':A) | (x':A) IN (s:A->bool) /\ (R:A->B->bool) (x':A) (x:B)}
      (g:A->real) =
      (sum:(A->bool)->(A->real)->real)
      {(x':A) | (x':A) IN (s:A->bool) /\
                (@(y:B).
                     (y:B) IN (t:B->bool) /\
                     (R:A->B->bool) (x':A) (y:B)) =
                (x:B)}
      (g:A->real) [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_THM_TAC),4,3,7,9;
    qed
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [])),4,3,7,10;
    (sum:(B->bool)->(B->real)->real) (t:B->bool)
    (\(y:B).
         (sum:(A->bool)->(A->real)->real)
         {(x:A) | (x:A) IN (s:A->bool) /\ (R:A->B->bool) (x:A) (y:B)}
         (g:A->real)) =
    (sum:(B->bool)->(B->real)->real) (t:B->bool)
    (\(y:B).
         (sum:(A->bool)->(A->real)->real)
         {(x:A) | (x:A) IN (s:A->bool) /\
                  (@(y:B).
                       (y:B) IN (t:B->bool) /\
                       (R:A->B->bool) (x:A) (y:B)) =
                  (y:B)}
         (g:A->real)) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SUM_EQ),4,3,6;
    (sum:(B->bool)->(B->real)->real) (t:B->bool)
    (\(y:B).
         (sum:(A->bool)->(A->real)->real)
         {(x:A) | (x:A) IN (s:A->bool) /\
                  (@(y:B).
                       (y:B) IN (t:B->bool) /\
                       (R:A->B->bool) (x:A) (y:B)) =
                  (y:B)}
         (g:A->real)) =
    (sum:(A->bool)->(A->real)->real) (s:A->bool) (g:A->real)
    ==> (sum:(B->bool)->(B->real)->real) (t:B->bool)
        (\(y:B).
             (sum:(A->bool)->(A->real)->real)
             {(x:A) | (x:A) IN (s:A->bool) /\
                      (R:A->B->bool) (x:A) (y:B)}
             (g:A->real)) =
        (sum:(A->bool)->(A->real)->real) (s:A->bool) (g:A->real) [12]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),4,3,11;
    ((!(x:A).
          (x:A) IN (s:A->bool)
          ==> (@(y:B).
                   (y:B) IN (t:B->bool) /\ (R:A->B->bool) (x:A) (y:B)) IN
              (t:B->bool))
     ==> (sum:(B->bool)->(B->real)->real) (t:B->bool)
         (\(y:B).
              (sum:(A->bool)->(A->real)->real)
              {(x:A) | (x:A) IN (s:A->bool) /\
                       (@(y:B).
                            (y:B) IN (t:B->bool) /\
                            (R:A->B->bool) (x:A) (y:B)) =
                       (y:B)}
              (g:A->real)) =
         (sum:(A->bool)->(A->real)->real) (s:A->bool) (g:A->real))
    ==> (sum:(B->bool)->(B->real)->real) (t:B->bool)
        (\(y:B).
             (sum:(A->bool)->(A->real)->real)
             {(x:A) | (x:A) IN (s:A->bool) /\
                      (R:A->B->bool) (x:A) (y:B)}
             (g:A->real)) =
        (sum:(A->bool)->(A->real)->real) (s:A->bool) (g:A->real) [13]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ANTS_TAC),4,3,5,12;
    ((FINITE:(A->bool)->bool) (s:A->bool) /\
     (IMAGE:(A->B)->(A->bool)->B->bool)
     (\(x:A).
          @(y:B). (y:B) IN (t:B->bool) /\ (R:A->B->bool) (x:A) (y:B))
     (s:A->bool) SUBSET
     (t:B->bool)
     ==> (sum:(B->bool)->(B->real)->real) (t:B->bool)
         (\(y:B).
              (sum:(A->bool)->(A->real)->real)
              {(x:A) | (x:A) IN (s:A->bool) /\
                       (\(x:A).
                            @(y:B).
                                (y:B) IN (t:B->bool) /\
                                (R:A->B->bool) (x:A) (y:B))
                       (x:A) =
                       (y:B)}
              (g:A->real)) =
         (sum:(A->bool)->(A->real)->real) (s:A->bool) (g:A->real))
    ==> (sum:(B->bool)->(B->real)->real) (t:B->bool)
        (\(y:B).
             (sum:(A->bool)->(A->real)->real)
             {(x:A) | (x:A) IN (s:A->bool) /\
                      (R:A->B->bool) (x:A) (y:B)}
             (g:A->real)) =
        (sum:(A->bool)->(A->real)->real) (s:A->bool) (g:A->real) [14]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [SUBSET; FORALL_IN_IMAGE])),4,3,13;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "\\x:A. @y:B. y IN t /\\ R x y";
     parse_term "g:A->real";
     parse_term "s:A->bool";
     parse_term "t:B->bool"] SUM_GROUP)),4,3,14;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let REAL_OF_NUM_SUM = Miz3_inline.prove
 (`!f s:A->bool. FINITE s ==> (&(nsum s f) = sum s (\x. &(f x)))`,
  ("@binding:iterate.ml:2386:4:REAL_OF_NUM_SUM:0", {miz|!(f:A->num) s. (FINITE s ==> &(nsum s f) = sum s (\x. &(f x)))
proof
  let f be A->num;
  &(nsum {} f) = sum {} (\x. &(f x)) /\
  (forall x s.
       &(nsum s f) = sum s (\x. &(f x)) /\ ~(x IN s) /\ FINITE s
       ==> &(nsum (x INSERT s) f) = sum (x INSERT s) (\x. &(f x))) [sufficient] by SIMP_TAC [SUM_CLAUSES; NSUM_CLAUSES; GSYM REAL_OF_NUM_ADD];
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let SUM_SUBSET = Miz3_inline.prove
 (`!u v f. FINITE u /\ FINITE v /\
           (!x. x IN (u DIFF v) ==> f(x) <= &0) /\
           (!x:A. x IN (v DIFF u) ==> &0 <= f(x))
           ==> sum u f <= sum v f`,
  ("@binding:iterate.ml:2391:4:SUM_SUBSET:0", {miz|!(u:A->bool) v f. (FINITE u /\
FINITE v /\
(forall x. x IN u DIFF v ==> f x <= &0) /\
(forall x. x IN v DIFF u ==> &0 <= f x)
==> sum u f <= sum v f)
proof
  let u v be A->bool;
  let f be A->real;
  assume FINITE u /\
  FINITE v /\
  (forall x. x IN u DIFF v ==> f x <= &0) /\
  (forall x. x IN v DIFF u ==> &0 <= f x) [hyp];
  (forall t.
       FINITE (u INTER v) /\ FINITE t /\ DISJOINT (u INTER v) t
       ==> sum (u INTER v UNION t) f = sum (u INTER v) f + sum t f)
  ==> sum u f <= sum v f [sufficient]
  proof
    (FINITE (u INTER v) /\
     FINITE (u DIFF v) /\
     DISJOINT (u INTER v) (u DIFF v)
     ==> sum (u INTER v UNION u DIFF v) f =
         sum (u INTER v) f + sum (u DIFF v) f)
    ==> (FINITE (u INTER v) /\
         FINITE (v DIFF u) /\
         DISJOINT (u INTER v) (v DIFF u)
         ==> sum (u INTER v UNION v DIFF u) f =
             sum (u INTER v) f + sum (v DIFF u) f)
    ==> sum u f <= sum v f [sufficient2]
    proof
      (FINITE (u INTER v) /\
       FINITE (u DIFF v) /\
       DISJOINT (u INTER v) (u DIFF v)
       ==> sum u f = sum (u INTER v) f + sum (u DIFF v) f)
      ==> (FINITE (u INTER v) /\
           FINITE (v DIFF u) /\
           DISJOINT (u INTER v) (v DIFF u)
           ==> sum v f = sum (u INTER v) f + sum (v DIFF u) f)
      ==> sum u f <= sum v f [sufficient3]
      proof
        (DISJOINT (u INTER v) (u DIFF v)
         ==> sum u f = sum (u INTER v) f + sum (u DIFF v) f)
        ==> (DISJOINT (u INTER v) (v DIFF u)
             ==> sum v f = sum (u INTER v) f + sum (v DIFF u) f)
        ==> sum u f <= sum v f [sufficient4]
        proof
          sum (u INTER v) f + sum (u DIFF v) f <=
          sum (u INTER v) f + sum (v DIFF u) f [sufficient5]
          proof
            &0 <= --sum (u DIFF v) f /\ &0 <= sum (v DIFF u) f [sufficient6]
            proof
              &0 <= sum (u DIFF v) (\x. --f x) /\ &0 <= sum (v DIFF u) f [sufficient7]
              proof
                thus &0 <= sum (u DIFF v) (\x. --f x)
                proof
                  forall x. x IN u DIFF v ==> &0 <= (\x. --f x) x [sufficient8] by ASM_SIMP_TAC [FINITE_DIFF; REAL_LE_RNEG; REAL_ADD_LID], hyp;
                qed by MATCH_MP_TAC SUM_POS_LE, sufficient8;
                thus &0 <= sum (v DIFF u) f by MATCH_MP_TAC SUM_POS_LE, hyp;
              end;
            qed by ASM_SIMP_TAC [GSYM SUM_NEG; FINITE_DIFF], hyp, sufficient7;
          qed by MATCH_MP_TAC
            (REAL_ARITH `&0 <= --x /\ &0 <= y ==> a + x <= a + y`), sufficient6;
        qed by REPEAT (thenl_ ANTS_TAC [SET_TAC []; DISCH_THEN SUBST1_TAC]), hyp, sufficient5;
      qed by ASM_SIMP_TAC [FINITE_DIFF; FINITE_INTER], hyp, sufficient4;
    qed by REWRITE_TAC
      [SET_RULE `(u INTER v) UNION (u DIFF v) = u`;
      SET_RULE `(u INTER v) UNION (v DIFF u) = v`], sufficient3;
  qed by DISCH_THEN
    (fun th ->
       then_ (MP_TAC (SPEC `v DIFF u :A->bool` th))
         (MP_TAC (SPEC `u DIFF v :A->bool` th))), hyp, sufficient2;
qed by MP_TAC
  (ISPECL [`f:A->real`; `u INTER v :A->bool`] SUM_UNION), hyp, sufficient;
|miz}));;

let SUM_SUBSET_SIMPLE = Miz3_inline.prove
 (`!u v f.
        FINITE v /\ u SUBSET v /\ (!x:A. x IN (v DIFF u) ==> &0 <= f(x))
        ==> sum u f <= sum v f`,
  ("@binding:iterate.ml:2409:4:SUM_SUBSET_SIMPLE:0", {miz|!(u:A->bool) v f. (FINITE v /\ u SUBSET v /\ (forall x. x IN v DIFF u ==> &0 <= f x)
==> sum u f <= sum v f)
proof
  let u v be A->bool;
  let f be A->real;
  assume FINITE v /\ u SUBSET v /\ (forall x. x IN v DIFF u ==> &0 <= f x) [hyp];
  FINITE u /\
  FINITE v /\
  (forall x. x IN u DIFF v ==> f x <= &0) /\
  (forall x. x IN v DIFF u ==> &0 <= f x) [sufficient] by ASM_MESON_TAC [IN_DIFF; SUBSET; FINITE_SUBSET], hyp;
qed by MATCH_MP_TAC SUM_SUBSET, sufficient;
|miz}));;

let SUM_MUL_BOUND = Miz3_inline.prove
 (`!a b s:A->bool.
        FINITE s /\ (!i. i IN s ==> &0 <= a i /\ &0 <= b i)
        ==> sum s (\i. a i * b i) <= sum s a * sum s b`,
  ("@binding:iterate.ml:2416:4:SUM_MUL_BOUND:0", {miz|!(a:A->real) b s. (FINITE s /\ (forall i. i IN s ==> &0 <= a i /\ &0 <= b i)
==> sum s (\i. a i * b i) <= sum s a * sum s b)
proof
  let a b be A->real;
  let s be A->bool;
  assume FINITE s /\ (forall i. i IN s ==> &0 <= a i /\ &0 <= b i) [hyp];
  sum s (\i. a i * b i) <= sum s (\x. sum s a * b x) [sufficient]
  proof
    FINITE s /\
    (forall x. x IN s ==> (\i. a i * b i) x <= (\x. sum s a * b x) x) [sufficient2]
    proof
      forall x. x IN s ==> a x * b x <= sum s a * b x [sufficient3]
      proof
        now [sufficient4]
          let i be A;
          thus i IN s ==> a i * b i <= sum s a * b i
          proof
            assume i IN s [hyp2];
            FINITE s /\ {i} SUBSET s /\ (forall x. x IN s DIFF {i} ==> &0 <= a x) [sufficient8] by ASM_SIMP_TAC [SING_SUBSET; IN_DIFF], hyp, hyp2;
            sum {i} a <= sum s a [sufficient7] by MATCH_MP_TAC SUM_SUBSET_SIMPLE, sufficient8;
            a i <= sum s a [sufficient6] by GEN_REWRITE_TAC LAND_CONV [GSYM SUM_SING], hyp, hyp2, sufficient7;
            a i <= sum s a /\ &0 <= b i [sufficient5] by ASM_SIMP_TAC [], hyp, hyp2, sufficient6;
          qed by MATCH_MP_TAC REAL_LE_RMUL, sufficient5;
        end;
      qed by X_GEN_TAC `i:A`, hyp, sufficient4;
    qed by ASM_REWRITE_TAC [], hyp, sufficient3;
  qed by MATCH_MP_TAC SUM_LE, sufficient2;
qed by REWRITE_TAC [GSYM SUM_LMUL], sufficient;
|miz}));;

let SUM_IMAGE_NONZERO = Miz3_inline.prove
 (`!d:B->real i:A->B s.
    FINITE s /\
    (!x y. x IN s /\ y IN s /\ ~(x = y) /\ i x = i y ==> d(i x) = &0)
    ==> sum (IMAGE i s) d = sum s (d o i)`,
  ("@binding:iterate.ml:2427:4:SUM_IMAGE_NONZERO:0", {miz|!d (i:A->B) s. (FINITE s /\
(forall x y.
     x IN s /\ y IN s /\ ~(x = y) /\ i x = i y ==> d (i x) = &0)
==> sum (IMAGE i s) d = sum s (d o i))
proof
  (monoidal :(real->real->real)->bool) (+) [sufficient2] by REWRITE_TAC [MONOIDAL_REAL_ADD];
  forall (d :B->real) i (s :A->bool).
      FINITE (s :A->bool) /\
      (forall x y.
           x IN (s :A->bool) /\
           y IN (s :A->bool) /\
           ~(x = y) /\
           i x = i y
           ==> (d :B->real) (i x) = neutral (+))
      ==> iterate (+) (IMAGE i (s :A->bool)) (d :B->real) =
          iterate (+) (s :A->bool) ((d :B->real) o i) [sufficient] by MATCH_MP_TAC ITERATE_IMAGE_NONZERO, sufficient2;
qed by REWRITE_TAC [GSYM NEUTRAL_REAL_ADD; sum], sufficient;
|miz}));;

let SUM_BIJECTION = Miz3_inline.prove
 (`!f p s:A->bool.
        (!x. x IN s ==> p(x) IN s) /\
        (!y. y IN s ==> ?!x. x IN s /\ p(x) = y)
        ==> sum s f = sum s (f o p)`,
  ("@binding:iterate.ml:2435:4:SUM_BIJECTION:0", {miz|!(f:A->real) p s. ((forall x. x IN s ==> p x IN s) /\
(forall y. y IN s ==> (existsunique x. x IN s /\ p x = y))
==> sum s f = sum s (f o p))
proof
  (monoidal :(real->real->real)->bool) (+) [sufficient2] by REWRITE_TAC [MONOIDAL_REAL_ADD];
  forall (f :A->real) p s.
      (forall x. x IN s ==> p x IN s) /\
      (forall y. y IN s ==> (existsunique x. x IN s /\ p x = y))
      ==> iterate (+) s (f :A->real) = iterate (+) s ((f :A->real) o p) [sufficient] by MATCH_MP_TAC ITERATE_BIJECTION, sufficient2;
qed by REWRITE_TAC [sum], sufficient;
|miz}));;

let SUM_SUM_PRODUCT = Miz3_inline.prove
 (`!s:A->bool t:A->B->bool x.
        FINITE s /\ (!i. i IN s ==> FINITE(t i))
        ==> sum s (\i. sum (t i) (x i)) =
            sum {i,j | i IN s /\ j IN t i} (\(i,j). x i j)`,
  ("@binding:iterate.ml:2443:4:SUM_SUM_PRODUCT:0", {miz|!s (t:A->B->bool) x. (FINITE s /\ (forall i. i IN s ==> FINITE (t i))
==> sum s (\i. sum (t i) (x i)) =
    sum {i,j | i IN s /\ j IN t i} (\(i,j). x i j))
proof
  (monoidal :(real->real->real)->bool) (+) [sufficient2] by REWRITE_TAC [MONOIDAL_REAL_ADD];
  forall s t (x :A->B->real).
      FINITE s /\ (forall i. i IN s ==> FINITE (t i))
      ==> iterate (+) s (\i. iterate (+) (t i) ((x :A->B->real) i)) =
          iterate (+) {i,j | i IN s /\ j IN t i}
          (\(i,j). (x :A->B->real) i j) [sufficient] by MATCH_MP_TAC ITERATE_ITERATE_PRODUCT, sufficient2;
qed by REWRITE_TAC [sum], sufficient;
|miz}));;

let SUM_EQ_GENERAL = Miz3_inline.prove
 (`!s:A->bool t:B->bool f g h.
        (!y. y IN t ==> ?!x. x IN s /\ h(x) = y) /\
        (!x. x IN s ==> h(x) IN t /\ g(h x) = f x)
        ==> sum s f = sum t g`,
  ("@binding:iterate.ml:2451:4:SUM_EQ_GENERAL:0", {miz|!(s:A->bool) (t:B->bool) f g h. ((forall y. y IN t ==> (existsunique x. x IN s /\ h x = y)) /\
(forall x. x IN s ==> h x IN t /\ g (h x) = f x)
==> sum s f = sum t g)
proof
  (monoidal :(real->real->real)->bool) (+) [sufficient2] by REWRITE_TAC [MONOIDAL_REAL_ADD];
  forall s t f (g :B->real) h.
      (forall y.
           y IN t ==> (existsunique (x :A). (x :A) IN s /\ h (x :A) = y)) /\
      (forall (x :A).
           (x :A) IN s
           ==> h (x :A) IN t /\ (g :B->real) (h (x :A)) = f (x :A))
      ==> iterate (+) s f = iterate (+) t (g :B->real) [sufficient] by MATCH_MP_TAC ITERATE_EQ_GENERAL, sufficient2;
qed by REWRITE_TAC [sum], sufficient;
|miz}));;

let SUM_EQ_GENERAL_INVERSES = Miz3_inline.prove
 (`!s:A->bool t:B->bool f g h k.
        (!y. y IN t ==> k(y) IN s /\ h(k y) = y) /\
        (!x. x IN s ==> h(x) IN t /\ k(h x) = x /\ g(h x) = f x)
        ==> sum s f = sum t g`,
  ("@binding:iterate.ml:2459:4:SUM_EQ_GENERAL_INVERSES:0", {miz|!(s:A->bool) (t:B->bool) f g h k. ((forall y. y IN t ==> k y IN s /\ h (k y) = y) /\
(forall x. x IN s ==> h x IN t /\ k (h x) = x /\ g (h x) = f x)
==> sum s f = sum t g)
proof
  (monoidal :(real->real->real)->bool) (+) [sufficient2] by REWRITE_TAC [MONOIDAL_REAL_ADD];
  forall s t f (g :B->real) h (k :B->A).
      (forall y. y IN t ==> (k :B->A) y IN s /\ h ((k :B->A) y) = y) /\
      (forall x.
           x IN s
           ==> h x IN t /\
               (k :B->A) (h x) = x /\
               (g :B->real) (h x) = f x)
      ==> iterate (+) s f = iterate (+) t (g :B->real) [sufficient] by MATCH_MP_TAC ITERATE_EQ_GENERAL_INVERSES, sufficient2;
qed by REWRITE_TAC [sum], sufficient;
|miz}));;

let SUM_INJECTION = Miz3_inline.prove
 (`!f p s:A->bool.
           FINITE s /\
           (!x. x IN s ==> p x IN s) /\
           (!x y. x IN s /\ y IN s /\ p x = p y ==> x = y)
           ==> sum s (f o p) = sum s f`,
  ("@binding:iterate.ml:2467:4:SUM_INJECTION:0", {miz|!(f:A->real) p s. (FINITE s /\
(forall x. x IN s ==> p x IN s) /\
(forall x y. x IN s /\ y IN s /\ p x = p y ==> x = y)
==> sum s (f o p) = sum s f)
proof
  (monoidal :(real->real->real)->bool) (+) [sufficient2] by REWRITE_TAC [MONOIDAL_REAL_ADD];
  forall (f :A->real) p s.
      FINITE s /\
      (forall x. x IN s ==> p x IN s) /\
      (forall x y. x IN s /\ y IN s /\ p x = p y ==> x = y)
      ==> iterate (+) s ((f :A->real) o p) = iterate (+) s (f :A->real) [sufficient] by MATCH_MP_TAC ITERATE_INJECTION, sufficient2;
qed by REWRITE_TAC [sum], sufficient;
|miz}));;

let SUM_UNION_NONZERO = Miz3_inline.prove
 (`!f s t:A->bool.
        FINITE s /\ FINITE t /\ (!x. x IN s INTER t ==> f(x) = &0)
        ==> sum (s UNION t) f = sum s f + sum t f`,
  ("@binding:iterate.ml:2476:4:SUM_UNION_NONZERO:0", {miz|!(f:A->real) s t. (FINITE s /\ FINITE t /\ (forall x. x IN s INTER t ==> f x = &0)
==> sum (s UNION t) f = sum s f + sum t f)
proof
  (monoidal :(real->real->real)->bool) (+) [sufficient2] by REWRITE_TAC [MONOIDAL_REAL_ADD];
  forall (f :A->real) s t.
      FINITE s /\
      FINITE t /\
      (forall x. x IN s INTER t ==> (f :A->real) x = neutral (+))
      ==> iterate (+) (s UNION t) (f :A->real) =
          iterate (+) s (f :A->real) + iterate (+) t (f :A->real) [sufficient] by MATCH_MP_TAC ITERATE_UNION_NONZERO, sufficient2;
qed by REWRITE_TAC [sum; GSYM NEUTRAL_REAL_ADD], sufficient;
|miz}));;

let SUM_UNIONS_NONZERO = Miz3_inline.prove
 (`!f s. FINITE s /\ (!t:A->bool. t IN s ==> FINITE t) /\
         (!t1 t2 x. t1 IN s /\ t2 IN s /\ ~(t1 = t2) /\ x IN t1 /\ x IN t2
                    ==> f x = &0)
         ==> sum (UNIONS s) f = sum s (\t. sum t f)`,
  ("@binding:iterate.ml:2483:4:SUM_UNIONS_NONZERO:0", {miz|!(f:A->real) s. (FINITE s /\
(forall t. t IN s ==> FINITE t) /\
(forall t1 t2 x.
     t1 IN s /\ t2 IN s /\ ~(t1 = t2) /\ x IN t1 /\ x IN t2
     ==> f x = &0)
==> sum (UNIONS s) f = sum s (\t. sum t f))
proof
  let f be A->real;
  forall s.
      FINITE s
      ==> (forall t. t IN s ==> FINITE t) /\
          (forall t1 t2 x.
               t1 IN s /\ t2 IN s /\ ~(t1 = t2) /\ x IN t1 /\ x IN t2
               ==> f x = &0)
      ==> sum (UNIONS s) f = sum s (\t. sum t f) [sufficient]
  proof
    ((forall (t :A->bool). (t :A->bool) IN {} ==> FINITE (t :A->bool)) /\
     (forall t1 t2 x.
          t1 IN {} /\ t2 IN {} /\ ~(t1 = t2) /\ x IN t1 /\ x IN t2
          ==> f x = &0)
     ==> sum (UNIONS {}) f = sum {} (\(t :A->bool). sum (t :A->bool) f)) /\
    (forall x s.
         ((forall (t :A->bool). (t :A->bool) IN s ==> FINITE (t :A->bool)) /\
          (forall t1 t2 x.
               t1 IN s /\ t2 IN s /\ ~(t1 = t2) /\ x IN t1 /\ x IN t2
               ==> f x = &0)
          ==> sum (UNIONS s) f = sum s (\(t :A->bool). sum (t :A->bool) f)) /\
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
                  ==> f x' = &0)
         ==> sum (UNIONS (x INSERT s)) f =
             sum (x INSERT s) (\(t :A->bool). sum (t :A->bool) f)) [sufficient2]
    proof
      forall x s.
          ((forall t. t IN s ==> FINITE t) /\
           (forall t1 t2 x.
                t1 IN s /\ t2 IN s /\ ~(t1 = t2) /\ x IN t1 /\ x IN t2
                ==> f x = &0)
           ==> sum (UNIONS s) f = sum s (\t. sum t f)) /\
          ~(x IN s) /\
          FINITE s
          ==> (forall t. t = x \/ t IN s ==> FINITE t) /\
              (forall t1 t2 x'.
                   (t1 = x \/ t1 IN s) /\
                   (t2 = x \/ t2 IN s) /\
                   ~(t1 = t2) /\
                   x' IN t1 /\
                   x' IN t2
                   ==> f x' = &0)
          ==> sum (x UNION UNIONS s) f = sum (x INSERT s) (\t. sum t f) [sufficient3]
      proof
        now [sufficient4]
          let t be A->bool;
          let s be (A->bool)->bool;
          thus ((forall t. t IN s ==> FINITE t) /\
           (forall t1 t2 x.
                t1 IN s /\ t2 IN s /\ ~(t1 = t2) /\ x IN t1 /\ x IN t2
                ==> f x = &0)
           ==> sum (UNIONS s) f = sum s (\t. sum t f)) /\
          ~(t IN s) /\
          FINITE s
          ==> (forall t'. t' = t \/ t' IN s ==> FINITE t') /\
              (forall t1 t2 x.
                   (t1 = t \/ t1 IN s) /\
                   (t2 = t \/ t2 IN s) /\
                   ~(t1 = t2) /\
                   x IN t1 /\
                   x IN t2
                   ==> f x = &0)
          ==> sum (t UNION UNIONS s) f = sum (t INSERT s) (\t. sum t f)
          proof
            now [sufficient5]
              assume forall t'. t' = t \/ t' IN s ==> FINITE t' [hyp];
              assume forall t1 t2 x.
                  (t1 = t \/ t1 IN s) /\
                  (t2 = t \/ t2 IN s) /\
                  ~(t1 = t2) /\
                  x IN t1 /\
                  x IN t2
                  ==> f x = &0 [hyp2];
              thus ((forall t. t IN s ==> FINITE t) /\
               (forall t1 t2 x.
                    t1 IN s /\ t2 IN s /\ ~(t1 = t2) /\ x IN t1 /\ x IN t2
                    ==> f x = &0)
               ==> sum (UNIONS s) f = sum s (\t. sum t f)) /\
              ~(t IN s) /\
              FINITE s
              ==> sum (t UNION UNIONS s) f = sum (t INSERT s) (\t. sum t f)
              proof
                ((forall t. t IN s ==> FINITE t) /\
                 (forall t1 t2 x.
                      t1 IN s /\ t2 IN s /\ ~(t1 = t2) /\ x IN t1 /\ x IN t2
                      ==> f x = &0)
                 ==> sum (UNIONS s) f = sum s (\t. sum t f))
                ==> ~(t IN s) /\ FINITE s
                ==> sum (t UNION UNIONS s) f = sum (t INSERT s) (\t. sum t f) [sufficient6]
                proof
                  ((forall t1 t2 x.
                        t1 IN s /\ t2 IN s /\ ~(t1 = t2) /\ x IN t1 /\ x IN t2
                        ==> f x = &0)
                   ==> sum (UNIONS s) f = sum s (\t. sum t f))
                  ==> ~(t IN s) /\ FINITE s
                  ==> sum (t UNION UNIONS s) f = sum t f + sum s (\t. sum t f) [sufficient7]
                  proof
                    forall t1 t2 x.
                        t1 IN s /\ t2 IN s /\ ~(t1 = t2) /\ x IN t1 /\ x IN t2 ==> f x = &0 [first] by ASM_MESON_TAC [], hyp, hyp2;
                    sum (UNIONS s) f = sum s (\t. sum t f)
                    ==> ~(t IN s) /\ FINITE s
                    ==> sum (t UNION UNIONS s) f = sum t f + sum s (\t. sum t f) [second]
                    proof
                      ~(t IN s) /\ FINITE s
                      ==> sum (t UNION UNIONS s) f = sum t f + sum (UNIONS s) f [sufficient8]
                      proof
                        assume ~(t IN s) /\ FINITE s [hyp3];
                        FINITE t /\
                        FINITE (UNIONS s) /\
                        (forall x. x IN t INTER UNIONS s ==> f x = &0) [sufficient9] by (ASM_SIMP_TAC [FINITE_UNIONS; IN_INTER; IN_UNIONS] THEN ASM_MESON_TAC []), hyp, hyp2, hyp3;
                      qed by MATCH_MP_TAC SUM_UNION_NONZERO, sufficient9;
                    qed by DISCH_THEN ((o) SUBST_ALL_TAC SYM), hyp, hyp2, sufficient8;
                  qed by ANTS_TAC, hyp, hyp2, first, second;
                qed by ASM_SIMP_TAC [SUM_CLAUSES], hyp, hyp2, sufficient7;
              qed by ONCE_REWRITE_TAC [IMP_CONJ], sufficient6;
            end;
          qed by DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th)), sufficient5;
        end;
      qed by MAP_EVERY X_GEN_TAC [`t:A->bool`; `s:(A->bool)->bool`], sufficient4;
    qed by REWRITE_TAC [UNIONS_0; UNIONS_INSERT; SUM_CLAUSES; IN_INSERT], sufficient3;
  qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by ONCE_REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let SUM_CASES = Miz3_inline.prove
 (`!s P f g. FINITE s
             ==> sum s (\x:A. if P x then f x else g x) =
                 sum {x | x IN s /\ P x} f + sum {x | x IN s /\ ~P x} g`,
  ("@binding:iterate.ml:2498:4:SUM_CASES:0", {miz|!(s:A->bool) P f g. (FINITE s
==> sum s (\x. if P x then f x else g x) =
    sum {x | x IN s /\ P x} f + sum {x | x IN s /\ ~P x} g)
proof
  (monoidal :(real->real->real)->bool) (+) [sufficient2] by REWRITE_TAC [MONOIDAL_REAL_ADD];
  forall s P (f :A->real) g.
      FINITE s
      ==> iterate (+) s (\x. if P x then (f :A->real) x else g x) =
          iterate (+) {x | x IN s /\ P x} (f :A->real) +
          iterate (+) {x | x IN s /\ ~P x} g [sufficient] by MATCH_MP_TAC ITERATE_CASES, sufficient2;
qed by REWRITE_TAC [sum; GSYM NEUTRAL_REAL_ADD], sufficient;
|miz}));;

let SUM_CASES_1 = Miz3_inline.prove
 (`!s a:A. FINITE s /\ a IN s
           ==> sum s (\x. if x = a then y else f(x)) = sum s f + (y - f a)`,
  ("@binding:iterate.ml:2505:4:SUM_CASES_1:0", {miz|parameter y be real;
parameter f be A->real;
forall s a.
    FINITE s /\ a IN s
    ==> sum s (\x. if x = a then y else f x) = sum s f + y - f a
proof
  let s be A->bool;
  let a be A;
  assume FINITE s /\ a IN s [hyp];
  sum {a} (\x. y) + sum s f - f a = sum s f + y - f a [sufficient3] by (REWRITE_TAC [SUM_SING] THEN REAL_ARITH_TAC), hyp;
  sum {x | x IN s /\ x = a} (\x. y) + sum s f - f a = sum s f + y - f a [sufficient2] by ASM_SIMP_TAC
    [SET_RULE `a IN s ==> {x | x IN s /\ x = a} = {a}`], hyp, sufficient3;
  sum {x | x IN s /\ x = a} (\x. y) + sum {x | x IN s /\ ~(x = a)} f =
  sum s f + y - f a [sufficient] by ASM_SIMP_TAC [GSYM DELETE; SUM_DELETE], hyp, sufficient2;
qed by ASM_SIMP_TAC [SUM_CASES], hyp, sufficient;
|miz}));;

let SUM_LE_INCLUDED = Miz3_inline.prove
 (`!f:A->real g:B->real s t i.
        FINITE s /\ FINITE t /\
        (!y. y IN t ==> &0 <= g y) /\
        (!x. x IN s ==> ?y. y IN t /\ i y = x /\ f(x) <= g(y))
        ==> sum s f <= sum t g`,
  ("@binding:iterate.ml:2513:4:SUM_LE_INCLUDED:0", {miz|!(f:A->real) (g:B->real) s t i. (FINITE s /\
FINITE t /\
(forall y. y IN t ==> &0 <= g y) /\
(forall x. x IN s ==> (exists y. y IN t /\ i y = x /\ f x <= g y))
==> sum s f <= sum t g)
proof
  let f be A->real;
  let g be B->real;
  let s be A->bool;
  let t be B->bool;
  let i be B->A;
  assume FINITE s /\
  FINITE t /\
  (forall y. y IN t ==> &0 <= g y) /\
  (forall x. x IN s ==> (exists y. y IN t /\ i y = x /\ f x <= g y)) [hyp];
  FINITE s [part] by MESON_TAC, hyp;
  FINITE t [part2] by MESON_TAC, hyp;
  forall y. y IN t ==> &0 <= g y [part3] by MESON_TAC, hyp;
  forall x. x IN s ==> (exists y. y IN t /\ i y = x /\ f x <= g y) [part4] by MESON_TAC, hyp;
  exists y. sum s f <= y /\ y <= sum t g [sufficient]
  proof
    take sum (IMAGE i t) (\y. sum {x | x IN t /\ i x = y} g);
    thus sum s f <= sum (IMAGE i t) (\y. sum {x | x IN t /\ i x = y} g)
    proof
      exists y.
          sum s f <= y /\
          y <= sum (IMAGE i t) (\y. sum {x | x IN t /\ i x = y} g) [sufficient3]
      proof
        take sum s (\y. sum {x | x IN t /\ i x = y} g);
        thus sum s f <= sum s (\y. sum {x | x IN t /\ i x = y} g)
        proof
          FINITE s /\
          (forall x. x IN s ==> f x <= (\y. sum {x | x IN t /\ i x = y} g) x) [sufficient6]
          proof
            forall x. x IN s ==> f x <= sum {x' | x' IN t /\ i x' = x} g [sufficient7]
            proof
              let x be A;
              assume x IN s [hyp2];
              x IN s ==> (exists y. y IN t /\ i y = x /\ f x <= g y) [fact] by SPEC `x:A`, part4;
              (x IN s ==> (exists y. y IN t /\ i y = x /\ f x <= g y))
              ==> f x <= sum {x' | x' IN t /\ i x' = x} g [sufficient8]
              proof
                forall y.
                    y IN t /\ i y = x /\ f x <= g y
                    ==> f x <= sum {x' | x' IN t /\ i x' = x} g [sufficient9]
                proof
                  let y be B;
                  assume y IN t /\ i y = x /\ f x <= g y [hyp3];
                  y IN t [part5] by MESON_TAC, hyp3;
                  i y = x [part6] by MESON_TAC, hyp3;
                  f x <= g y [part7] by MESON_TAC, hyp3;
                  exists y. f x <= y /\ y <= sum {x' | x' IN t /\ i x' = x} g [sufficient10]
                  proof
                    take sum {y} g;
                    thus f x <= sum {y} g by ASM_REWRITE_TAC [SUM_SING], part, part2, part3, hyp2, part5, part6, part7;
                    thus sum {y} g <= sum {x' | x' IN t /\ i x' = x} g
                    proof
                      FINITE {x' | x' IN t /\ i x' = x} /\
                      {y} SUBSET {x' | x' IN t /\ i x' = x} /\
                      (forall x'. x' IN {x' | x' IN t /\ i x' = x} DIFF {y} ==> &0 <= g x') [sufficient11] by (ASM_SIMP_TAC [SUM_POS_LE; FINITE_RESTRICT; IN_ELIM_THM] THEN ASM SET_TAC []), part, part2, part3, hyp2, part5, part6, part7;
                    qed by MATCH_MP_TAC SUM_SUBSET_SIMPLE, sufficient11;
                  end;
                qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient10;
              qed by ASM_REWRITE_TAC [LEFT_IMP_EXISTS_THM], part, part2, part3, hyp2, sufficient9;
            qed by MATCH_MP_TAC, sufficient8, fact;
          qed by ASM_REWRITE_TAC [], part, part2, part3, part4, sufficient7;
        qed by MATCH_MP_TAC SUM_LE, sufficient6;
        thus sum s (\y. sum {x | x IN t /\ i x = y} g) <=
        sum (IMAGE i t) (\y. sum {x | x IN t /\ i x = y} g)
        proof
          s SUBSET IMAGE i t /\
          (forall x.
               x IN IMAGE i t DIFF s ==> &0 <= sum {x' | x' IN t /\ i x' = x} g) [sufficient5] by (ASM_SIMP_TAC [SUM_POS_LE; FINITE_RESTRICT; IN_ELIM_THM] THEN ASM SET_TAC []), part, part2, part3, part4;
          FINITE (IMAGE i t) /\
          s SUBSET IMAGE i t /\
          (forall x.
               x IN IMAGE i t DIFF s
               ==> &0 <= (\y. sum {x | x IN t /\ i x = y} g) x) [sufficient4] by ASM_SIMP_TAC [FINITE_IMAGE], part, part2, part3, part4, sufficient5;
        qed by MATCH_MP_TAC SUM_SUBSET_SIMPLE, sufficient4;
      end;
    qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient3;
    thus sum (IMAGE i t) (\y. sum {x | x IN t /\ i x = y} g) <= sum t g
    proof
      sum (IMAGE i t) (\y. sum {x | x IN t /\ i x = y} g) = sum t g [sufficient2] by MATCH_MP_TAC (GSYM SUM_IMAGE_GEN), part2;
    qed by MATCH_MP_TAC REAL_EQ_IMP_LE, sufficient2;
  end;
qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient;
|miz}));;

let SUM_IMAGE_LE = Miz3_inline.prove
 (`!f:A->B g s.
        FINITE s /\
        (!x. x IN s ==> &0 <= g(f x))
        ==> sum (IMAGE f s) g <= sum s (g o f)`,
  ("@binding:iterate.ml:2539:4:SUM_IMAGE_LE:0", {miz|!(f:A->B) g s. (FINITE s /\ (forall x. x IN s ==> &0 <= g (f x))
==> sum (IMAGE f s) g <= sum s (g o f))
proof
  let f be A->B;
  let g be B->real;
  let s be A->bool;
  assume FINITE s /\ (forall x. x IN s ==> &0 <= g (f x)) [hyp];
  exists i.
      FINITE (IMAGE f s) /\
      FINITE s /\
      (forall y. y IN s ==> &0 <= (g o f) y) /\
      (forall x.
           x IN IMAGE f s
           ==> (exists y. y IN s /\ i y = x /\ g x <= (g o f) y)) [sufficient]
  proof
    exists i.
        (forall y. y IN s ==> &0 <= (g o f) y) /\
        (forall x.
             x IN s
             ==> (exists y. y IN s /\ i y = f x /\ g (f x) <= (g o f) y)) [sufficient2]
    proof
      exists i.
          forall x.
              x IN s
              ==> (exists y. y IN s /\ i y = f x /\ g (f x) <= g (f y)) [sufficient3]
      proof
        take f;
      qed by MESON_TAC [REAL_LE_REFL], hyp;
    qed by ASM_REWRITE_TAC [o_THM], hyp, sufficient3;
  qed by ASM_SIMP_TAC [FINITE_IMAGE; FORALL_IN_IMAGE], hyp, sufficient2;
qed by MATCH_MP_TAC SUM_LE_INCLUDED, sufficient;
|miz}));;

let SUM_CLOSED = Miz3_inline.prove
 (`!P f:A->real s.
        P(&0) /\ (!x y. P x /\ P y ==> P(x + y)) /\ (!a. a IN s ==> P(f a))
        ==> P(sum s f)`,
  ("@binding:iterate.ml:2549:4:SUM_CLOSED:0", {miz|!P (f:A->real) s. (P (&0) /\
(forall x y. P x /\ P y ==> P (x + y)) /\
(forall a. a IN s ==> P (f a))
==> P (sum s f))
proof
  let P be real->bool;
  let f be A->real;
  let s be A->bool;
  assume P (&0) /\
  (forall x y. P x /\ P y ==> P (x + y)) /\
  (forall a. a IN s ==> P (f a)) [hyp];
  (forall P.
       P (neutral (+)) /\ (forall x y. P x /\ P y ==> P (x + y))
       ==> (forall (f :A->real) s.
                (forall x.
                     x IN s /\ ~((f :A->real) x = neutral (+))
                     ==> P ((f :A->real) x))
                ==> P (iterate (+) s (f :A->real))))
  ==> P (sum s (f :A->real)) [sufficient] by (DISCH_THEN ((o) MP_TAC (SPEC `P:real->bool`)) THEN ASM_SIMP_TAC [NEUTRAL_REAL_ADD; GSYM sum]), hyp;
qed by MP_TAC (MATCH_MP ITERATE_CLOSED MONOIDAL_REAL_ADD), hyp, sufficient;
|miz}));;

let SUM_RELATED = Miz3_inline.prove
 (`!R (f:A->real) g s.
        R (&0) (&0) /\
        (!m n m' n'. R m n /\ R m' n' ==> R (m + m') (n + n')) /\
        FINITE s /\ (!x. x IN s ==> R (f x) (g x))
        ==> R (sum s f) (sum s g)`,
  ("@binding:iterate.ml:2557:4:SUM_RELATED:0", {miz|!R (f:A->real) g s. (R (&0) (&0) /\
(forall m n m' n'. R m n /\ R m' n' ==> R (m + m') (n + n')) /\
FINITE s /\
(forall x. x IN s ==> R (f x) (g x))
==> R (sum s f) (sum s g))
proof
  forall R.
      R (&0) (&0)
      ==> (forall m n.
               R m n ==> (forall m' n'. R m' n' ==> R (m + m') (n + n')))
      ==> (forall f g (s :A->bool).
               FINITE (s :A->bool)
               ==> (forall x. x IN (s :A->bool) ==> R (f x) (g x))
               ==> R (sum (s :A->bool) f) (sum (s :A->bool) g)) [sufficient]
  proof
    let R be real->real->bool;
    assume R (&0) (&0) [hyp];
    assume forall m n. R m n ==> (forall m' n'. R m' n' ==> R (m + m') (n + n')) [hyp2];
    (R (neutral (+)) (neutral (+)) /\
     (forall x1 y1 x2 y2. R x1 x2 /\ R y1 y2 ==> R (x1 + y1) (x2 + y2))
     ==> (forall f g (s :A->bool).
              FINITE (s :A->bool) /\
              (forall x. x IN (s :A->bool) ==> R (f x) (g x))
              ==> R (iterate (+) (s :A->bool) f)
                  (iterate (+) (s :A->bool) g)))
    ==> (forall f g (s :A->bool).
             FINITE (s :A->bool)
             ==> (forall x. x IN (s :A->bool) ==> R (f x) (g x))
             ==> R (sum (s :A->bool) f) (sum (s :A->bool) g)) [sufficient2] by (ASM_REWRITE_TAC [GSYM sum; NEUTRAL_REAL_ADD] THEN ASM_MESON_TAC []), hyp, hyp2;
  qed by MP_TAC
    (ISPEC `R:real->real->bool`
       (MATCH_MP ITERATE_RELATED MONOIDAL_REAL_ADD)), hyp, hyp2, sufficient2;
qed by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let SUM_CLOSED_NONEMPTY = Miz3_inline.prove
 (`!P f:A->real s.
        FINITE s /\ ~(s = {}) /\
        (!x y. P x /\ P y ==> P(x + y)) /\ (!a. a IN s ==> P(f a))
        ==> P(sum s f)`,
  ("@binding:iterate.ml:2569:4:SUM_CLOSED_NONEMPTY:0", {miz|!P (f:A->real) s. (FINITE s /\
~(s = {}) /\
(forall x y. P x /\ P y ==> P (x + y)) /\
(forall a. a IN s ==> P (f a))
==> P (sum s f))
proof
  let P be real->bool;
  let f be A->real;
  let s be A->bool;
  assume FINITE s /\
  ~(s = {}) /\
  (forall x y. P x /\ P y ==> P (x + y)) /\
  (forall a. a IN s ==> P (f a)) [hyp];
  (forall P.
       (forall x y. P x /\ P y ==> P (x + y))
       ==> (forall (f :A->real) s.
                FINITE s /\
                ~(s = {}) /\
                (forall x. x IN s ==> P ((f :A->real) x))
                ==> P (iterate (+) s (f :A->real))))
  ==> P (sum s (f :A->real)) [sufficient] by (DISCH_THEN ((o) MP_TAC (SPEC `P:real->bool`)) THEN ASM_SIMP_TAC [NEUTRAL_REAL_ADD; GSYM sum]), hyp;
qed by MP_TAC (MATCH_MP ITERATE_CLOSED_NONEMPTY MONOIDAL_REAL_ADD), hyp, sufficient;
|miz}));;

let SUM_RELATED_NONEMPTY = Miz3_inline.prove
 (`!R (f:A->real) g s.
        (!m n m' n'. R m n /\ R m' n' ==> R (m + m') (n + n')) /\
        FINITE s /\ ~(s = {}) /\ (!x. x IN s ==> R (f x) (g x))
        ==> R (sum s f) (sum s g)`,
  ("@binding:iterate.ml:2579:4:SUM_RELATED_NONEMPTY:0", {miz|!R (f:A->real) g s. ((forall m n m' n'. R m n /\ R m' n' ==> R (m + m') (n + n')) /\
FINITE s /\
~(s = {}) /\
(forall x. x IN s ==> R (f x) (g x))
==> R (sum s f) (sum s g))
proof
  forall R.
      (forall m n.
           R m n ==> (forall m' n'. R m' n' ==> R (m + m') (n + n')))
      ==> (forall f g (s :A->bool).
               FINITE (s :A->bool)
               ==> ~((s :A->bool) = {})
               ==> (forall x. x IN (s :A->bool) ==> R (f x) (g x))
               ==> R (sum (s :A->bool) f) (sum (s :A->bool) g)) [sufficient]
  proof
    let R be real->real->bool;
    assume forall m n. R m n ==> (forall m' n'. R m' n' ==> R (m + m') (n + n')) [hyp];
    ((forall x1 y1 x2 y2. R x1 x2 /\ R y1 y2 ==> R (x1 + y1) (x2 + y2))
     ==> (forall f g (s :A->bool).
              FINITE (s :A->bool) /\
              ~((s :A->bool) = {}) /\
              (forall x. x IN (s :A->bool) ==> R (f x) (g x))
              ==> R (iterate (+) (s :A->bool) f)
                  (iterate (+) (s :A->bool) g)))
    ==> (forall f g (s :A->bool).
             FINITE (s :A->bool)
             ==> ~((s :A->bool) = {})
             ==> (forall x. x IN (s :A->bool) ==> R (f x) (g x))
             ==> R (sum (s :A->bool) f) (sum (s :A->bool) g)) [sufficient2] by (ASM_REWRITE_TAC [GSYM sum; NEUTRAL_REAL_ADD] THEN ASM_MESON_TAC []), hyp;
  qed by MP_TAC
    (ISPEC `R:real->real->bool`
       (MATCH_MP ITERATE_RELATED_NONEMPTY MONOIDAL_REAL_ADD)), hyp, sufficient2;
qed by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let REAL_OF_NUM_SUM_GEN = Miz3_inline.prove
 (`!f s:A->bool.
       FINITE {i | i IN s /\ ~(f i = 0)} ==> &(nsum s f) = sum s (\x. &(f x))`,
  ("@binding:iterate.ml:2590:4:REAL_OF_NUM_SUM_GEN:0", {miz|!(f:A->num) s. (FINITE {i | i IN s /\ ~(f i = 0)} ==> &(nsum s f) = sum s (\x. &(f x)))
proof
  let f be A->num;
  let s be A->bool;
  assume FINITE {i | i IN s /\ ~(f i = 0)} [hyp];
  &(nsum (support (+) f s) f) =
  sum (support (+) (\x. &(f x)) s) (\x. &(f x)) [sufficient] by (REWRITE_TAC [support; NEUTRAL_ADD; NEUTRAL_REAL_ADD; REAL_OF_NUM_EQ] THEN ASM_SIMP_TAC [REAL_OF_NUM_SUM]), hyp;
qed by ONCE_REWRITE_TAC [GSYM SUM_SUPPORT; GSYM NSUM_SUPPORT], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Specialize them to sums over intervals of numbers.                        *)
(* ------------------------------------------------------------------------- *)

let SUM_ADD_NUMSEG = Miz3_inline.prove
 (`!f g m n. sum(m..n) (\i. f(i) + g(i)) = sum(m..n) f + sum(m..n) g`,
  ("@binding:iterate.ml:2602:4:SUM_ADD_NUMSEG:0", {miz|forall f g m n.
    sum (m..n) (\i. f i + g i) = sum (m..n) f + sum (m..n) g by SIMP_TAC [SUM_ADD; FINITE_NUMSEG];
|miz}));;

let SUM_SUB_NUMSEG = Miz3_inline.prove
 (`!f g m n. sum(m..n) (\i. f(i) - g(i)) = sum(m..n) f - sum(m..n) g`,
   ("@binding:iterate.ml:2606:4:SUM_SUB_NUMSEG:0", {miz|forall f g m n.
    sum (m..n) (\i. f i - g i) = sum (m..n) f - sum (m..n) g by SIMP_TAC [SUM_SUB; FINITE_NUMSEG];
|miz}));;

let SUM_LE_NUMSEG = Miz3_inline.prove
 (`!f g m n. (!i. m <= i /\ i <= n ==> f(i) <= g(i))
             ==> sum(m..n) f <= sum(m..n) g`,
  ("@binding:iterate.ml:2610:4:SUM_LE_NUMSEG:0", {miz|forall f g m n.
    (forall i. m <= i /\ i <= n ==> f i <= g i)
    ==> sum (m..n) f <= sum (m..n) g by SIMP_TAC [SUM_LE; FINITE_NUMSEG; IN_NUMSEG];
|miz}));;

let SUM_EQ_NUMSEG = Miz3_inline.prove
 (`!f g m n. (!i. m <= i /\ i <= n ==> (f(i) = g(i)))
             ==> (sum(m..n) f = sum(m..n) g)`,
  ("@binding:iterate.ml:2615:4:SUM_EQ_NUMSEG:0", {miz|forall f g m n.
    (forall i. m <= i /\ i <= n ==> f i = g i)
    ==> sum (m..n) f = sum (m..n) g by MESON_TAC [SUM_EQ; FINITE_NUMSEG; IN_NUMSEG];
|miz}));;

let SUM_ABS_NUMSEG = Miz3_inline.prove
 (`!f m n. abs(sum(m..n) f) <= sum(m..n) (\i. abs(f i))`,
  ("@binding:iterate.ml:2620:4:SUM_ABS_NUMSEG:0", {miz|forall f m n. abs (sum (m..n) f) <= sum (m..n) (\i. abs (f i)) by SIMP_TAC [SUM_ABS; FINITE_NUMSEG];
|miz}));;

let SUM_CONST_NUMSEG = Miz3_inline.prove
 (`!c m n. sum(m..n) (\n. c) = &((n + 1) - m) * c`,
  ("@binding:iterate.ml:2624:4:SUM_CONST_NUMSEG:0", {miz|forall c m n. sum (m..n) (\n. c) = &((n + 1) - m) * c by SIMP_TAC [SUM_CONST; FINITE_NUMSEG; CARD_NUMSEG];
|miz}));;

let SUM_EQ_0_NUMSEG = Miz3_inline.prove
 (`!f m n. (!i. m <= i /\ i <= n ==> (f(i) = &0)) ==> (sum(m..n) f = &0)`,
  ("@binding:iterate.ml:2628:4:SUM_EQ_0_NUMSEG:0", {miz|forall f m n.
    (forall i. m <= i /\ i <= n ==> f i = &0) ==> sum (m..n) f = &0 by SIMP_TAC [SUM_EQ_0; IN_NUMSEG];
|miz}));;

let SUM_TRIV_NUMSEG = Miz3_inline.prove
 (`!f m n. n < m ==> (sum(m..n) f = &0)`,
  ("@binding:iterate.ml:2632:4:SUM_TRIV_NUMSEG:0", {miz|forall f m n. n < m ==> sum (m..n) f = &0 by MESON_TAC [SUM_EQ_0_NUMSEG; LE_TRANS; NOT_LT];
|miz}));;

let SUM_POS_LE_NUMSEG = Miz3_inline.prove
 (`!m n f. (!p. m <= p /\ p <= n ==> &0 <= f(p)) ==> &0 <= sum(m..n) f`,
  ("@binding:iterate.ml:2636:4:SUM_POS_LE_NUMSEG:0", {miz|forall m n f.
    (forall p. m <= p /\ p <= n ==> &0 <= f p) ==> &0 <= sum (m..n) f by SIMP_TAC [SUM_POS_LE; FINITE_NUMSEG; IN_NUMSEG];
|miz}));;

let SUM_POS_EQ_0_NUMSEG = Miz3_inline.prove
 (`!f m n. (!p. m <= p /\ p <= n ==> &0 <= f(p)) /\ (sum(m..n) f = &0)
           ==> !p. m <= p /\ p <= n ==> (f(p) = &0)`,
  ("@binding:iterate.ml:2640:4:SUM_POS_EQ_0_NUMSEG:0", {miz|forall f m n.
    (forall p. m <= p /\ p <= n ==> &0 <= f p) /\ sum (m..n) f = &0
    ==> (forall p. m <= p /\ p <= n ==> f p = &0) by MESON_TAC [SUM_POS_EQ_0; FINITE_NUMSEG; IN_NUMSEG];
|miz}));;

let SUM_SING_NUMSEG = Miz3_inline.prove
 (`!f n. sum(n..n) f = f(n)`,
  ("@binding:iterate.ml:2645:4:SUM_SING_NUMSEG:0", {miz|forall f n. sum (n..n) f = f n by SIMP_TAC [SUM_SING; NUMSEG_SING];
|miz}));;

let SUM_CLAUSES_NUMSEG = Miz3_inline.prove
 (`(!m. sum(m..0) f = if m = 0 then f(0) else &0) /\
   (!m n. sum(m..SUC n) f = if m <= SUC n then sum(m..n) f + f(SUC n)
                            else sum(m..n) f)`,
  ("@binding:iterate.ml:2649:4:SUM_CLAUSES_NUMSEG:0", {miz|parameter f be num->real;
(forall m. sum (m..0) f = (if m = 0 then f 0 else &0)) /\
(forall m n.
     sum (m..SUC n) f =
     (if m <= SUC n then sum (m..n) f + f (SUC n) else sum (m..n) f)) by (MP_TAC (MATCH_MP ITERATE_CLAUSES_NUMSEG MONOIDAL_REAL_ADD) THEN REWRITE_TAC [NEUTRAL_REAL_ADD; sum]);
|miz}));;

let SUM_CLAUSES_NUMSEG_LT = Miz3_inline.prove
 (`sum {i | i < 0} f = &0 /\
   (!k. sum {i | i < SUC k} f = sum {i | i < k} f + f k)`,
  ("@binding:iterate.ml:2656:4:SUM_CLAUSES_NUMSEG_LT:0", {miz|parameter f be num->real;
sum {i | i < 0} f = &0 /\
(forall k. sum {i | i < SUC k} f = sum {i | i < k} f + f k) by (MP_TAC (MATCH_MP ITERATE_CLAUSES_NUMSEG_LT MONOIDAL_REAL_ADD) THEN REWRITE_TAC [NEUTRAL_REAL_ADD; sum]);
|miz}));;

let SUM_CLAUSES_NUMSEG_LE = Miz3_inline.prove
 (`sum {i | i <= 0} f = f 0 /\
   (!k. sum {i | i <= SUC k} f = sum {i | i <= k} f + f(SUC k))`,
  ("@binding:iterate.ml:2662:4:SUM_CLAUSES_NUMSEG_LE:0", {miz|parameter f be num->real;
sum {i | i <= 0} f = f 0 /\
(forall k. sum {i | i <= SUC k} f = sum {i | i <= k} f + f (SUC k)) by (MP_TAC (MATCH_MP ITERATE_CLAUSES_NUMSEG_LE MONOIDAL_REAL_ADD) THEN REWRITE_TAC [NEUTRAL_REAL_ADD; sum]);
|miz}));;

let SUM_SWAP_NUMSEG = Miz3_inline.prove
 (`!a b c d f.
     sum(a..b) (\i. sum(c..d) (f i)) = sum(c..d) (\j. sum(a..b) (\i. f i j))`,
  ("@binding:iterate.ml:2668:4:SUM_SWAP_NUMSEG:0", {miz|forall a b c d f.
    sum (a..b) (\i. sum (c..d) (f i)) =
    sum (c..d) (\j. sum (a..b) (\i. f i j))
proof
  let a b c d be num;
  let f be num->num->real;
  FINITE (a..b) /\ FINITE (c..d) [sufficient] by REWRITE_TAC [FINITE_NUMSEG];
qed by MATCH_MP_TAC SUM_SWAP, sufficient;
|miz}));;

let SUM_ADD_SPLIT = Miz3_inline.prove
 (`!f m n p.
        m <= n + 1 ==> (sum (m..(n+p)) f = sum(m..n) f + sum(n+1..n+p) f)`,
  ("@binding:iterate.ml:2674:4:SUM_ADD_SPLIT:0", {miz|forall f m n p.
    m <= n + 1
    ==> sum (m..n + p) f = sum (m..n) f + sum (n + 1..n + p) f by SIMP_TAC
  [NUMSEG_ADD_SPLIT;
  SUM_UNION;
  DISJOINT_NUMSEG;
  FINITE_NUMSEG;
  ARITH_RULE `x < x + 1`];
|miz}));;

let SUM_OFFSET = Miz3_inline.prove
 (`!p f m n. sum(m+p..n+p) f = sum(m..n) (\i. f(i + p))`,
  ("@binding:iterate.ml:2680:4:SUM_OFFSET:0", {miz|forall p f m n. sum (m + p..n + p) f = sum (m..n) (\i. f (i + p)) by (SIMP_TAC [NUMSEG_OFFSET_IMAGE; SUM_IMAGE; EQ_ADD_RCANCEL; FINITE_NUMSEG] THEN REWRITE_TAC [o_DEF]);
|miz}));;

let SUM_OFFSET_0 = Miz3_inline.prove
 (`!f m n. m <= n ==> (sum(m..n) f = sum(0..n-m) (\i. f(i + m)))`,
  ("@binding:iterate.ml:2686:4:SUM_OFFSET_0:0", {miz|forall f m n. m <= n ==> sum (m..n) f = sum (0..n - m) (\i. f (i + m)) by SIMP_TAC [GSYM SUM_OFFSET; ADD_CLAUSES; SUB_ADD];
|miz}));;

let SUM_CLAUSES_LEFT = Miz3_inline.prove
 (`!f m n. m <= n ==> sum(m..n) f = f(m) + sum(m+1..n) f`,
  ("@binding:iterate.ml:2690:4:SUM_CLAUSES_LEFT:0", {miz|forall f m n. m <= n ==> sum (m..n) f = f m + sum (m + 1..n) f by (SIMP_TAC [GSYM NUMSEG_LREC; SUM_CLAUSES; FINITE_NUMSEG; IN_NUMSEG] THEN ARITH_TAC);
|miz}));;

let SUM_CLAUSES_RIGHT = Miz3_inline.prove
 (`!f m n. 0 < n /\ m <= n ==> sum(m..n) f = sum(m..n-1) f + f(n)`,
  ("@binding:iterate.ml:2695:4:SUM_CLAUSES_RIGHT:0", {miz|forall f m n. 0 < n /\ m <= n ==> sum (m..n) f = sum (m..n - 1) f + f n
proof
  let f be num->real;
  let m be num;
  0 < 0 /\ m <= 0 ==> sum (m..0) f = sum (m..0 - 1) f + f 0 [base] by SIMP_TAC [LT_REFL; SUM_CLAUSES_NUMSEG; SUC_SUB1];
  now [step]
    let n be num;
    thus 0 < SUC n /\ m <= SUC n
    ==> sum (m..SUC n) f = sum (m..SUC n - 1) f + f (SUC n) by SIMP_TAC [LT_REFL; SUM_CLAUSES_NUMSEG; SUC_SUB1];
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let SUM_PAIR = Miz3_inline.prove
 (`!f m n. sum(2*m..2*n+1) f = sum(m..n) (\i. f(2*i) + f(2*i+1))`,
  ("@binding:iterate.ml:2700:4:SUM_PAIR:0", {miz|forall f m n.
    sum (2 * m..2 * n + 1) f =
    sum (m..n) (\i. f (2 * i) + f (2 * i + 1)) by (MP_TAC (MATCH_MP ITERATE_PAIR MONOIDAL_REAL_ADD) THEN REWRITE_TAC [sum; NEUTRAL_REAL_ADD]);
|miz}));;

let SUM_REFLECT = Miz3_inline.prove
 (`!x m n. sum(m..n) x = if n < m then &0 else sum(0..n-m) (\i. x(n - i))`,
  ("@binding:iterate.ml:2705:4:SUM_REFLECT:0", {miz|forall x m n.
    sum (m..n) x =
    (if n < m then &0 else sum (0..n - m) (\i. x (n - i)))
proof
  let x be num->real;
  let m n be num;
  iterate (+) (m..n) x =
  (if n < m then &0 else iterate (+) (0..n - m) (\i. x (n - i))) [sufficient] by (GEN_REWRITE_TAC LAND_CONV [MATCH_MP ITERATE_REFLECT MONOIDAL_REAL_ADD] THEN REWRITE_TAC [NEUTRAL_REAL_ADD]);
qed by REWRITE_TAC [sum], sufficient;
|miz}));;

let REAL_OF_NUM_SUM_NUMSEG = Miz3_inline.prove
 (`!f m n. (&(nsum(m..n) f) = sum (m..n) (\i. &(f i)))`,
  ("@binding:iterate.ml:2711:4:REAL_OF_NUM_SUM_NUMSEG:0", {miz|forall f m n. &(nsum (m..n) f) = sum (m..n) (\i. &(f i)) by SIMP_TAC [REAL_OF_NUM_SUM; FINITE_NUMSEG];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Partial summation and other theorems specific to number segments.         *)
(* ------------------------------------------------------------------------- *)

let SUM_PARTIAL_SUC = Miz3_inline.prove
 (`!f g m n.
        sum (m..n) (\k. f(k) * (g(k + 1) - g(k))) =
            if m <= n then f(n + 1) * g(n + 1) - f(m) * g(m) -
                           sum (m..n) (\k. g(k + 1) * (f(k + 1) - f(k)))
            else &0`,
  ("@binding:iterate.ml:2719:4:SUM_PARTIAL_SUC:0", {miz|!(f:num->real) (g:num->real) (m:num) (n:num).
    (sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
    (\(k:num).
         (real_mul:real->real->real) ((f:num->real) (k:num))
         ((real_sub:real->real->real) ((g:num->real) ((k:num) + 1))
         ((g:num->real) (k:num)))) =
    (if (m:num) <= (n:num)
     then (real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((f:num->real) ((n:num) + 1))
           ((g:num->real) ((n:num) + 1)))
          ((real_mul:real->real->real) ((f:num->real) (m:num))
          ((g:num->real) (m:num))))
          ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
          (\(k:num).
               (real_mul:real->real->real)
               ((g:num->real) ((k:num) + 1))
               ((real_sub:real->real->real)
                ((f:num->real) ((k:num) + 1))
               ((f:num->real) (k:num)))))
     else (real_of_num:num->real)0) [1]
proof
  let f be num->real;
  !(g:num->real) (m:num) (n:num).
      (sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
      (\(k:num).
           (real_mul:real->real->real) ((f:num->real) (k:num))
           ((real_sub:real->real->real) ((g:num->real) ((k:num) + 1))
           ((g:num->real) (k:num)))) =
      (if (m:num) <= (n:num)
       then (real_sub:real->real->real)
            ((real_sub:real->real->real)
             ((real_mul:real->real->real) ((f:num->real) ((n:num) + 1))
             ((g:num->real) ((n:num) + 1)))
            ((real_mul:real->real->real) ((f:num->real) (m:num))
            ((g:num->real) (m:num))))
            ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
            (\(k:num).
                 (real_mul:real->real->real)
                 ((g:num->real) ((k:num) + 1))
                 ((real_sub:real->real->real)
                  ((f:num->real) ((k:num) + 1))
                 ((f:num->real) (k:num)))))
       else (real_of_num:num->real)0) [2]
  proof
    let g be num->real;
    !(m:num) (n:num).
        (sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
        (\(k:num).
             (real_mul:real->real->real) ((f:num->real) (k:num))
             ((real_sub:real->real->real) ((g:num->real) ((k:num) + 1))
             ((g:num->real) (k:num)))) =
        (if (m:num) <= (n:num)
         then (real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real)
                ((f:num->real) ((n:num) + 1))
               ((g:num->real) ((n:num) + 1)))
              ((real_mul:real->real->real) ((f:num->real) (m:num))
              ((g:num->real) (m:num))))
              ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
              (\(k:num).
                   (real_mul:real->real->real)
                   ((g:num->real) ((k:num) + 1))
                   ((real_sub:real->real->real)
                    ((f:num->real) ((k:num) + 1))
                   ((f:num->real) (k:num)))))
         else (real_of_num:num->real)0) [3]
    proof
      let m be num;
      (m:num) <= 0
      ==> (sum:(num->bool)->(num->real)->real) ((m:num)..0)
          (\(k:num).
               (real_mul:real->real->real) ((f:num->real) (k:num))
               ((real_sub:real->real->real)
                ((g:num->real) ((k:num) + 1))
               ((g:num->real) (k:num)))) =
          (real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((f:num->real) (0 + 1))
           ((g:num->real) (0 + 1)))
          ((real_mul:real->real->real) ((f:num->real) (m:num))
          ((g:num->real) (m:num))))
          ((sum:(num->bool)->(num->real)->real) ((m:num)..0)
          (\(k:num).
               (real_mul:real->real->real)
               ((g:num->real) ((k:num) + 1))
               ((real_sub:real->real->real)
                ((f:num->real) ((k:num) + 1))
               ((f:num->real) (k:num))))) [4]
      proof
        assume (m:num) <= 0 [5];
        (m:num) = 0
        ==> (real_mul:real->real->real) ((f:num->real) 0)
            ((real_sub:real->real->real) ((g:num->real) (0 + 1))
            ((g:num->real) 0)) =
            (real_sub:real->real->real)
            ((real_sub:real->real->real)
             ((real_mul:real->real->real) ((f:num->real) (0 + 1))
             ((g:num->real) (0 + 1)))
            ((real_mul:real->real->real) ((f:num->real) (m:num))
            ((g:num->real) (m:num))))
            (if (T:bool)
             then (real_mul:real->real->real) ((g:num->real) (0 + 1))
                  ((real_sub:real->real->real) ((f:num->real) (0 + 1))
                  ((f:num->real) 0))
             else (real_of_num:num->real)0) [6]
        proof
          assume (m:num) = 0 [7];
          (real_mul:real->real->real) ((f:num->real) 0)
          ((real_sub:real->real->real) ((g:num->real) (0 + 1))
          ((g:num->real) 0)) =
          (real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((f:num->real) (0 + 1))
           ((g:num->real) (0 + 1)))
          ((real_mul:real->real->real) ((f:num->real) 0)
          ((g:num->real) 0)))
          ((real_mul:real->real->real) ((g:num->real) (0 + 1))
          ((real_sub:real->real->real) ((f:num->real) (0 + 1))
          ((f:num->real) 0))) [8]
            by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),5,7;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC []),5,7,8;
        ~((m:num) = 0)
        ==> (real_of_num:num->real)0 =
            (real_sub:real->real->real)
            ((real_sub:real->real->real)
             ((real_mul:real->real->real) ((f:num->real) (0 + 1))
             ((g:num->real) (0 + 1)))
            ((real_mul:real->real->real) ((f:num->real) (m:num))
            ((g:num->real) (m:num))))
            (if (F:bool)
             then (real_mul:real->real->real) ((g:num->real) (0 + 1))
                  ((real_sub:real->real->real) ((f:num->real) (0 + 1))
                  ((f:num->real) 0))
             else (real_of_num:num->real)0) [9]
        proof
          assume ~((m:num) = 0) [10];
          (real_of_num:num->real)0 =
          (real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((f:num->real) (0 + 1))
           ((g:num->real) (0 + 1)))
          ((real_mul:real->real->real) ((f:num->real) (m:num))
          ((g:num->real) (m:num))))
          ((real_of_num:num->real)0) [11]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_ARITH_TAC),5,10;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC []),5,10,11;
        (if (m:num) = 0
         then (real_mul:real->real->real) ((f:num->real) 0)
              ((real_sub:real->real->real) ((g:num->real) (0 + 1))
              ((g:num->real) 0))
         else (real_of_num:num->real)0) =
        (real_sub:real->real->real)
        ((real_sub:real->real->real)
         ((real_mul:real->real->real) ((f:num->real) (0 + 1))
         ((g:num->real) (0 + 1)))
        ((real_mul:real->real->real) ((f:num->real) (m:num))
        ((g:num->real) (m:num))))
        (if (m:num) = 0
         then (real_mul:real->real->real) ((g:num->real) (0 + 1))
              ((real_sub:real->real->real) ((f:num->real) (0 + 1))
              ((f:num->real) 0))
         else (real_of_num:num->real)0) [12]
          by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),5,6,9;
        (sum:(num->bool)->(num->real)->real) ((m:num)..0)
        (\(k:num).
             (real_mul:real->real->real) ((f:num->real) (k:num))
             ((real_sub:real->real->real) ((g:num->real) ((k:num) + 1))
             ((g:num->real) (k:num)))) =
        (real_sub:real->real->real)
        ((real_sub:real->real->real)
         ((real_mul:real->real->real) ((f:num->real) (0 + 1))
         ((g:num->real) (0 + 1)))
        ((real_mul:real->real->real) ((f:num->real) (m:num))
        ((g:num->real) (m:num))))
        ((sum:(num->bool)->(num->real)->real) ((m:num)..0)
        (\(k:num).
             (real_mul:real->real->real) ((g:num->real) ((k:num) + 1))
             ((real_sub:real->real->real) ((f:num->real) ((k:num) + 1))
             ((f:num->real) (k:num))))) [13]
          by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [SUM_CLAUSES_NUMSEG]),5,12;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [SUM_TRIV_NUMSEG; GSYM NOT_LE]),5,13;
      ~((m:num) <= 0)
      ==> (sum:(num->bool)->(num->real)->real) ((m:num)..0)
          (\(k:num).
               (real_mul:real->real->real) ((f:num->real) (k:num))
               ((real_sub:real->real->real)
                ((g:num->real) ((k:num) + 1))
               ((g:num->real) (k:num)))) =
          (real_of_num:num->real)0 [14]
      proof
        assume ~((m:num) <= 0) [15];
      qed
        by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [SUM_TRIV_NUMSEG; GSYM NOT_LE]),15;
      (sum:(num->bool)->(num->real)->real) ((m:num)..0)
      (\(k:num).
           (real_mul:real->real->real) ((f:num->real) (k:num))
           ((real_sub:real->real->real) ((g:num->real) ((k:num) + 1))
           ((g:num->real) (k:num)))) =
      (if (m:num) <= 0
       then (real_sub:real->real->real)
            ((real_sub:real->real->real)
             ((real_mul:real->real->real) ((f:num->real) (0 + 1))
             ((g:num->real) (0 + 1)))
            ((real_mul:real->real->real) ((f:num->real) (m:num))
            ((g:num->real) (m:num))))
            ((sum:(num->bool)->(num->real)->real) ((m:num)..0)
            (\(k:num).
                 (real_mul:real->real->real)
                 ((g:num->real) ((k:num) + 1))
                 ((real_sub:real->real->real)
                  ((f:num->real) ((k:num) + 1))
                 ((f:num->real) (k:num)))))
       else (real_of_num:num->real)0) [16]
        by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),4,14;
      !(n:num).
          (sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
          (\(k:num).
               (real_mul:real->real->real) ((f:num->real) (k:num))
               ((real_sub:real->real->real)
                ((g:num->real) ((k:num) + 1))
               ((g:num->real) (k:num)))) =
          (if (m:num) <= (n:num)
           then (real_sub:real->real->real)
                ((real_sub:real->real->real)
                 ((real_mul:real->real->real)
                  ((f:num->real) ((n:num) + 1))
                 ((g:num->real) ((n:num) + 1)))
                ((real_mul:real->real->real) ((f:num->real) (m:num))
                ((g:num->real) (m:num))))
                ((sum:(num->bool)->(num->real)->real)
                 ((m:num)..(n:num))
                (\(k:num).
                     (real_mul:real->real->real)
                     ((g:num->real) ((k:num) + 1))
                     ((real_sub:real->real->real)
                      ((f:num->real) ((k:num) + 1))
                     ((f:num->real) (k:num)))))
           else (real_of_num:num->real)0)
          ==> (sum:(num->bool)->(num->real)->real)
              ((m:num)..(SUC:num->num) (n:num))
              (\(k:num).
                   (real_mul:real->real->real) ((f:num->real) (k:num))
                   ((real_sub:real->real->real)
                    ((g:num->real) ((k:num) + 1))
                   ((g:num->real) (k:num)))) =
              (if (m:num) <= (SUC:num->num) (n:num)
               then (real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((f:num->real) ((SUC:num->num) (n:num) + 1))
                     ((g:num->real) ((SUC:num->num) (n:num) + 1)))
                    ((real_mul:real->real->real)
                     ((f:num->real) (m:num))
                    ((g:num->real) (m:num))))
                    ((sum:(num->bool)->(num->real)->real)
                     ((m:num)..(SUC:num->num) (n:num))
                    (\(k:num).
                         (real_mul:real->real->real)
                         ((g:num->real) ((k:num) + 1))
                         ((real_sub:real->real->real)
                          ((f:num->real) ((k:num) + 1))
                         ((f:num->real) (k:num)))))
               else (real_of_num:num->real)0) [17]
      proof
        let n be num;
        assume (sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
               (\(k:num).
                    (real_mul:real->real->real) ((f:num->real) (k:num))
                    ((real_sub:real->real->real)
                     ((g:num->real) ((k:num) + 1))
                    ((g:num->real) (k:num)))) =
               (if (m:num) <= (n:num)
                then (real_sub:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_mul:real->real->real)
                       ((f:num->real) ((n:num) + 1))
                      ((g:num->real) ((n:num) + 1)))
                     ((real_mul:real->real->real)
                      ((f:num->real) (m:num))
                     ((g:num->real) (m:num))))
                     ((sum:(num->bool)->(num->real)->real)
                      ((m:num)..(n:num))
                     (\(k:num).
                          (real_mul:real->real->real)
                          ((g:num->real) ((k:num) + 1))
                          ((real_sub:real->real->real)
                           ((f:num->real) ((k:num) + 1))
                          ((f:num->real) (k:num)))))
                else (real_of_num:num->real)0) [18];
        (m:num) <= (SUC:num->num) (n:num)
        ==> (sum:(num->bool)->(num->real)->real)
            ((m:num)..(SUC:num->num) (n:num))
            (\(k:num).
                 (real_mul:real->real->real) ((f:num->real) (k:num))
                 ((real_sub:real->real->real)
                  ((g:num->real) ((k:num) + 1))
                 ((g:num->real) (k:num)))) =
            (real_sub:real->real->real)
            ((real_sub:real->real->real)
             ((real_mul:real->real->real)
              ((f:num->real) ((SUC:num->num) (n:num) + 1))
             ((g:num->real) ((SUC:num->num) (n:num) + 1)))
            ((real_mul:real->real->real) ((f:num->real) (m:num))
            ((g:num->real) (m:num))))
            ((sum:(num->bool)->(num->real)->real)
             ((m:num)..(SUC:num->num) (n:num))
            (\(k:num).
                 (real_mul:real->real->real)
                 ((g:num->real) ((k:num) + 1))
                 ((real_sub:real->real->real)
                  ((f:num->real) ((k:num) + 1))
                 ((f:num->real) (k:num))))) [19]
        proof
          assume (m:num) <= (SUC:num->num) (n:num) [20];
          (sum:(num->bool)->(num->real)->real)
          ((SUC:num->num) (n:num)..(n:num))
          (\(k:num).
               (real_mul:real->real->real) ((f:num->real) (k:num))
               ((real_sub:real->real->real)
                ((g:num->real) ((k:num) + 1))
               ((g:num->real) (k:num)))) =
          (if (SUC:num->num) (n:num) <= (n:num)
           then (real_sub:real->real->real)
                ((real_sub:real->real->real)
                 ((real_mul:real->real->real)
                  ((f:num->real) ((n:num) + 1))
                 ((g:num->real) ((n:num) + 1)))
                ((real_mul:real->real->real)
                 ((f:num->real) ((SUC:num->num) (n:num)))
                ((g:num->real) ((SUC:num->num) (n:num)))))
                ((sum:(num->bool)->(num->real)->real)
                 ((SUC:num->num) (n:num)..(n:num))
                (\(k:num).
                     (real_mul:real->real->real)
                     ((g:num->real) ((k:num) + 1))
                     ((real_sub:real->real->real)
                      ((f:num->real) ((k:num) + 1))
                     ((f:num->real) (k:num)))))
           else (real_of_num:num->real)0)
          ==> (real_add:real->real->real)
              (if (SUC:num->num) (n:num) <= (n:num)
               then (real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((f:num->real) ((n:num) + 1))
                     ((g:num->real) ((n:num) + 1)))
                    ((real_mul:real->real->real)
                     ((f:num->real) ((SUC:num->num) (n:num)))
                    ((g:num->real) ((SUC:num->num) (n:num)))))
                    ((sum:(num->bool)->(num->real)->real)
                     ((SUC:num->num) (n:num)..(n:num))
                    (\(k:num).
                         (real_mul:real->real->real)
                         ((g:num->real) ((k:num) + 1))
                         ((real_sub:real->real->real)
                          ((f:num->real) ((k:num) + 1))
                         ((f:num->real) (k:num)))))
               else (real_of_num:num->real)0)
              ((real_mul:real->real->real)
               ((f:num->real) ((SUC:num->num) (n:num)))
              ((real_sub:real->real->real)
               ((g:num->real) ((SUC:num->num) (n:num) + 1))
              ((g:num->real) ((SUC:num->num) (n:num))))) =
              (real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real)
                ((f:num->real) ((SUC:num->num) (n:num) + 1))
               ((g:num->real) ((SUC:num->num) (n:num) + 1)))
              ((real_mul:real->real->real)
               ((f:num->real) ((SUC:num->num) (n:num)))
              ((g:num->real) ((SUC:num->num) (n:num)))))
              ((real_add:real->real->real)
               ((sum:(num->bool)->(num->real)->real)
                ((SUC:num->num) (n:num)..(n:num))
               (\(k:num).
                    (real_mul:real->real->real)
                    ((g:num->real) ((k:num) + 1))
                    ((real_sub:real->real->real)
                     ((f:num->real) ((k:num) + 1))
                    ((f:num->real) (k:num)))))
              ((real_mul:real->real->real)
               ((g:num->real) ((SUC:num->num) (n:num) + 1))
              ((real_sub:real->real->real)
               ((f:num->real) ((SUC:num->num) (n:num) + 1))
              ((f:num->real) ((SUC:num->num) (n:num)))))) [21]
          proof
            assume (sum:(num->bool)->(num->real)->real)
                   ((SUC:num->num) (n:num)..(n:num))
                   (\(k:num).
                      (real_mul:real->real->real)
                      ((f:num->real) (k:num))
                      ((real_sub:real->real->real)
                       ((g:num->real) ((k:num) + 1))
                      ((g:num->real) (k:num)))) =
                   (if (SUC:num->num) (n:num) <= (n:num)
                    then (real_sub:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_mul:real->real->real)
                         ((f:num->real) ((n:num) + 1))
                        ((g:num->real) ((n:num) + 1)))
                       ((real_mul:real->real->real)
                        ((f:num->real) ((SUC:num->num) (n:num)))
                       ((g:num->real) ((SUC:num->num) (n:num)))))
                       ((sum:(num->bool)->(num->real)->real)
                        ((SUC:num->num) (n:num)..(n:num))
                       (\(k:num).
                            (real_mul:real->real->real)
                            ((g:num->real) ((k:num) + 1))
                            ((real_sub:real->real->real)
                             ((f:num->real) ((k:num) + 1))
                            ((f:num->real) (k:num)))))
                    else (real_of_num:num->real)0) [22];
            (real_add:real->real->real) ((real_of_num:num->real)0)
            ((real_mul:real->real->real)
             ((f:num->real) ((SUC:num->num) (n:num)))
            ((real_sub:real->real->real)
             ((g:num->real) ((SUC:num->num) ((SUC:num->num) (n:num))))
            ((g:num->real) ((SUC:num->num) (n:num))))) =
            (real_sub:real->real->real)
            ((real_sub:real->real->real)
             ((real_mul:real->real->real)
              ((f:num->real) ((SUC:num->num) ((SUC:num->num) (n:num))))
             ((g:num->real) ((SUC:num->num) ((SUC:num->num) (n:num)))))
            ((real_mul:real->real->real)
             ((f:num->real) ((SUC:num->num) (n:num)))
            ((g:num->real) ((SUC:num->num) (n:num)))))
            ((real_add:real->real->real) ((real_of_num:num->real)0)
            ((real_mul:real->real->real)
             ((g:num->real) ((SUC:num->num) ((SUC:num->num) (n:num))))
            ((real_sub:real->real->real)
             ((f:num->real) ((SUC:num->num) ((SUC:num->num) (n:num))))
            ((f:num->real) ((SUC:num->num) (n:num)))))) [23]
              by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),22;
            (real_add:real->real->real) ((real_of_num:num->real)0)
            ((real_mul:real->real->real)
             ((f:num->real) ((SUC:num->num) (n:num)))
            ((real_sub:real->real->real)
             ((g:num->real) ((SUC:num->num) (n:num) + 1))
            ((g:num->real) ((SUC:num->num) (n:num))))) =
            (real_sub:real->real->real)
            ((real_sub:real->real->real)
             ((real_mul:real->real->real)
              ((f:num->real) ((SUC:num->num) (n:num) + 1))
             ((g:num->real) ((SUC:num->num) (n:num) + 1)))
            ((real_mul:real->real->real)
             ((f:num->real) ((SUC:num->num) (n:num)))
            ((g:num->real) ((SUC:num->num) (n:num)))))
            ((real_add:real->real->real) ((real_of_num:num->real)0)
            ((real_mul:real->real->real)
             ((g:num->real) ((SUC:num->num) (n:num) + 1))
            ((real_sub:real->real->real)
             ((f:num->real) ((SUC:num->num) (n:num) + 1))
            ((f:num->real) ((SUC:num->num) (n:num)))))) [24]
              by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [GSYM ADD1; ADD_CLAUSES]),22,23;
          qed
            by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC
  [GSYM NOT_LT; SUM_TRIV_NUMSEG; ARITH_RULE (parse_term "n < SUC n")]),22,24;
          (m:num) <= (n:num)
          ==> (real_add:real->real->real)
              (if (m:num) <= (n:num)
               then (real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((f:num->real) ((n:num) + 1))
                     ((g:num->real) ((n:num) + 1)))
                    ((real_mul:real->real->real)
                     ((f:num->real) (m:num))
                    ((g:num->real) (m:num))))
                    ((sum:(num->bool)->(num->real)->real)
                     ((m:num)..(n:num))
                    (\(k:num).
                         (real_mul:real->real->real)
                         ((g:num->real) ((k:num) + 1))
                         ((real_sub:real->real->real)
                          ((f:num->real) ((k:num) + 1))
                         ((f:num->real) (k:num)))))
               else (real_of_num:num->real)0)
              ((real_mul:real->real->real)
               ((f:num->real) ((SUC:num->num) (n:num)))
              ((real_sub:real->real->real)
               ((g:num->real) ((SUC:num->num) (n:num) + 1))
              ((g:num->real) ((SUC:num->num) (n:num))))) =
              (real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real)
                ((f:num->real) ((SUC:num->num) (n:num) + 1))
               ((g:num->real) ((SUC:num->num) (n:num) + 1)))
              ((real_mul:real->real->real) ((f:num->real) (m:num))
              ((g:num->real) (m:num))))
              ((real_add:real->real->real)
               ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
               (\(k:num).
                    (real_mul:real->real->real)
                    ((g:num->real) ((k:num) + 1))
                    ((real_sub:real->real->real)
                     ((f:num->real) ((k:num) + 1))
                    ((f:num->real) (k:num)))))
              ((real_mul:real->real->real)
               ((g:num->real) ((SUC:num->num) (n:num) + 1))
              ((real_sub:real->real->real)
               ((f:num->real) ((SUC:num->num) (n:num) + 1))
              ((f:num->real) ((SUC:num->num) (n:num)))))) [25]
          proof
            assume (m:num) <= (n:num) [26];
            (real_add:real->real->real)
            ((real_sub:real->real->real)
             ((real_sub:real->real->real)
              ((real_mul:real->real->real)
               ((f:num->real) ((SUC:num->num) (n:num)))
              ((g:num->real) ((SUC:num->num) (n:num))))
             ((real_mul:real->real->real) ((f:num->real) (m:num))
             ((g:num->real) (m:num))))
            ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
            (\(k:num).
                 (real_mul:real->real->real)
                 ((g:num->real) ((SUC:num->num) (k:num)))
                 ((real_sub:real->real->real)
                  ((f:num->real) ((SUC:num->num) (k:num)))
                 ((f:num->real) (k:num))))))
            ((real_mul:real->real->real)
             ((f:num->real) ((SUC:num->num) (n:num)))
            ((real_sub:real->real->real)
             ((g:num->real) ((SUC:num->num) ((SUC:num->num) (n:num))))
            ((g:num->real) ((SUC:num->num) (n:num))))) =
            (real_sub:real->real->real)
            ((real_sub:real->real->real)
             ((real_mul:real->real->real)
              ((f:num->real) ((SUC:num->num) ((SUC:num->num) (n:num))))
             ((g:num->real) ((SUC:num->num) ((SUC:num->num) (n:num)))))
            ((real_mul:real->real->real) ((f:num->real) (m:num))
            ((g:num->real) (m:num))))
            ((real_add:real->real->real)
             ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
             (\(k:num).
                  (real_mul:real->real->real)
                  ((g:num->real) ((SUC:num->num) (k:num)))
                  ((real_sub:real->real->real)
                   ((f:num->real) ((SUC:num->num) (k:num)))
                  ((f:num->real) (k:num)))))
            ((real_mul:real->real->real)
             ((g:num->real) ((SUC:num->num) ((SUC:num->num) (n:num))))
            ((real_sub:real->real->real)
             ((f:num->real) ((SUC:num->num) ((SUC:num->num) (n:num))))
            ((f:num->real) ((SUC:num->num) (n:num)))))) [27]
              by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),18,26;
            (real_add:real->real->real)
            ((real_sub:real->real->real)
             ((real_sub:real->real->real)
              ((real_mul:real->real->real)
               ((f:num->real) ((n:num) + 1))
              ((g:num->real) ((n:num) + 1)))
             ((real_mul:real->real->real) ((f:num->real) (m:num))
             ((g:num->real) (m:num))))
            ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
            (\(k:num).
                 (real_mul:real->real->real)
                 ((g:num->real) ((k:num) + 1))
                 ((real_sub:real->real->real)
                  ((f:num->real) ((k:num) + 1))
                 ((f:num->real) (k:num))))))
            ((real_mul:real->real->real)
             ((f:num->real) ((SUC:num->num) (n:num)))
            ((real_sub:real->real->real)
             ((g:num->real) ((SUC:num->num) (n:num) + 1))
            ((g:num->real) ((SUC:num->num) (n:num))))) =
            (real_sub:real->real->real)
            ((real_sub:real->real->real)
             ((real_mul:real->real->real)
              ((f:num->real) ((SUC:num->num) (n:num) + 1))
             ((g:num->real) ((SUC:num->num) (n:num) + 1)))
            ((real_mul:real->real->real) ((f:num->real) (m:num))
            ((g:num->real) (m:num))))
            ((real_add:real->real->real)
             ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
             (\(k:num).
                  (real_mul:real->real->real)
                  ((g:num->real) ((k:num) + 1))
                  ((real_sub:real->real->real)
                   ((f:num->real) ((k:num) + 1))
                  ((f:num->real) (k:num)))))
            ((real_mul:real->real->real)
             ((g:num->real) ((SUC:num->num) (n:num) + 1))
            ((real_sub:real->real->real)
             ((f:num->real) ((SUC:num->num) (n:num) + 1))
            ((f:num->real) ((SUC:num->num) (n:num)))))) [28]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [GSYM ADD1; ADD_CLAUSES]),18,26,27;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [GSYM NOT_LT; SUM_TRIV_NUMSEG; ARITH_RULE (parse_term "n < SUC n")]),18,26,28;
          (m:num) = (SUC:num->num) (n:num) \/ (m:num) <= (n:num)
          ==> (real_add:real->real->real)
              (if (m:num) <= (n:num)
               then (real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((f:num->real) ((n:num) + 1))
                     ((g:num->real) ((n:num) + 1)))
                    ((real_mul:real->real->real)
                     ((f:num->real) (m:num))
                    ((g:num->real) (m:num))))
                    ((sum:(num->bool)->(num->real)->real)
                     ((m:num)..(n:num))
                    (\(k:num).
                         (real_mul:real->real->real)
                         ((g:num->real) ((k:num) + 1))
                         ((real_sub:real->real->real)
                          ((f:num->real) ((k:num) + 1))
                         ((f:num->real) (k:num)))))
               else (real_of_num:num->real)0)
              ((real_mul:real->real->real)
               ((f:num->real) ((SUC:num->num) (n:num)))
              ((real_sub:real->real->real)
               ((g:num->real) ((SUC:num->num) (n:num) + 1))
              ((g:num->real) ((SUC:num->num) (n:num))))) =
              (real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real)
                ((f:num->real) ((SUC:num->num) (n:num) + 1))
               ((g:num->real) ((SUC:num->num) (n:num) + 1)))
              ((real_mul:real->real->real) ((f:num->real) (m:num))
              ((g:num->real) (m:num))))
              ((real_add:real->real->real)
               ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
               (\(k:num).
                    (real_mul:real->real->real)
                    ((g:num->real) ((k:num) + 1))
                    ((real_sub:real->real->real)
                     ((f:num->real) ((k:num) + 1))
                    ((f:num->real) (k:num)))))
              ((real_mul:real->real->real)
               ((g:num->real) ((SUC:num->num) (n:num) + 1))
              ((real_sub:real->real->real)
               ((f:num->real) ((SUC:num->num) (n:num) + 1))
              ((f:num->real) ((SUC:num->num) (n:num)))))) [29]
            by MIZ3_HOL_BRANCHES [""] 2 (DISCH_THEN (DISJ_CASES_THEN2 SUBST_ALL_TAC ASSUME_TAC)),18,21,25;
          (real_add:real->real->real)
          (if (m:num) <= (n:num)
           then (real_sub:real->real->real)
                ((real_sub:real->real->real)
                 ((real_mul:real->real->real)
                  ((f:num->real) ((n:num) + 1))
                 ((g:num->real) ((n:num) + 1)))
                ((real_mul:real->real->real) ((f:num->real) (m:num))
                ((g:num->real) (m:num))))
                ((sum:(num->bool)->(num->real)->real)
                 ((m:num)..(n:num))
                (\(k:num).
                     (real_mul:real->real->real)
                     ((g:num->real) ((k:num) + 1))
                     ((real_sub:real->real->real)
                      ((f:num->real) ((k:num) + 1))
                     ((f:num->real) (k:num)))))
           else (real_of_num:num->real)0)
          ((real_mul:real->real->real)
           ((f:num->real) ((SUC:num->num) (n:num)))
          ((real_sub:real->real->real)
           ((g:num->real) ((SUC:num->num) (n:num) + 1))
          ((g:num->real) ((SUC:num->num) (n:num))))) =
          (real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real)
            ((f:num->real) ((SUC:num->num) (n:num) + 1))
           ((g:num->real) ((SUC:num->num) (n:num) + 1)))
          ((real_mul:real->real->real) ((f:num->real) (m:num))
          ((g:num->real) (m:num))))
          ((real_add:real->real->real)
           ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
           (\(k:num).
                (real_mul:real->real->real)
                ((g:num->real) ((k:num) + 1))
                ((real_sub:real->real->real)
                 ((f:num->real) ((k:num) + 1))
                ((f:num->real) (k:num)))))
          ((real_mul:real->real->real)
           ((g:num->real) ((SUC:num->num) (n:num) + 1))
          ((real_sub:real->real->real)
           ((f:num->real) ((SUC:num->num) (n:num) + 1))
          ((f:num->real) ((SUC:num->num) (n:num)))))) [30]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [LE]))),18,20,29;
          (sum:(num->bool)->(num->real)->real)
          ((m:num)..(SUC:num->num) (n:num))
          (\(k:num).
               (real_mul:real->real->real) ((f:num->real) (k:num))
               ((real_sub:real->real->real)
                ((g:num->real) ((k:num) + 1))
               ((g:num->real) (k:num)))) =
          (real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real)
            ((f:num->real) ((SUC:num->num) (n:num) + 1))
           ((g:num->real) ((SUC:num->num) (n:num) + 1)))
          ((real_mul:real->real->real) ((f:num->real) (m:num))
          ((g:num->real) (m:num))))
          ((sum:(num->bool)->(num->real)->real)
           ((m:num)..(SUC:num->num) (n:num))
          (\(k:num).
               (real_mul:real->real->real)
               ((g:num->real) ((k:num) + 1))
               ((real_sub:real->real->real)
                ((f:num->real) ((k:num) + 1))
               ((f:num->real) (k:num))))) [31]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [SUM_CLAUSES_NUMSEG]),18,20,30;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [SUM_TRIV_NUMSEG; GSYM NOT_LE]),18,20,31;
        ~((m:num) <= (SUC:num->num) (n:num))
        ==> (sum:(num->bool)->(num->real)->real)
            ((m:num)..(SUC:num->num) (n:num))
            (\(k:num).
                 (real_mul:real->real->real) ((f:num->real) (k:num))
                 ((real_sub:real->real->real)
                  ((g:num->real) ((k:num) + 1))
                 ((g:num->real) (k:num)))) =
            (real_of_num:num->real)0 [32]
        proof
          assume ~((m:num) <= (SUC:num->num) (n:num)) [33];
        qed
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [SUM_TRIV_NUMSEG; GSYM NOT_LE]),18,33;
      qed by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),18,19,32;
    qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),16,17;
  qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let SUM_PARTIAL_PRE = Miz3_inline.prove
 (`!f g m n.
        sum (m..n) (\k. f(k) * (g(k) - g(k - 1))) =
            if m <= n then f(n + 1) * g(n) - f(m) * g(m - 1) -
                           sum (m..n) (\k. g k * (f(k + 1) - f(k)))
            else &0`,
  ("@binding:iterate.ml:2735:4:SUM_PARTIAL_PRE:0", {miz|forall f g m n.
    sum (m..n) (\k. f k * (g k - g (k - 1))) =
    (if m <= n
     then f (n + 1) * g n -
          f m * g (m - 1) -
          sum (m..n) (\k. g k * (f (k + 1) - f k))
     else &0)
proof
  let f g be num->real;
  let m n be num;
  sum (m..n) (\k. f k * ((\k. g (k - 1)) (k + 1) - (\k. g (k - 1)) k)) =
  (if m <= n
   then f (n + 1) * (\k. g (k - 1)) (n + 1) -
        f m * (\k. g (k - 1)) m -
        sum (m..n) (\k. (\k. g (k - 1)) (k + 1) * (f (k + 1) - f k))
   else &0)
  ==> sum (m..n) (\k. f k * (g k - g (k - 1))) =
      (if m <= n
       then f (n + 1) * g n -
            f m * g (m - 1) -
            sum (m..n) (\k. g k * (f (k + 1) - f k))
       else &0) [sufficient] by REWRITE_TAC [ADD_SUB];
qed by MP_TAC
  (ISPECL
     [`f:num->real`;
     `\k. (g:num->real)(k - 1)`;
     `m:num`;
     `n:num`] SUM_PARTIAL_SUC), sufficient;
|miz}));;

let SUM_DIFFS = Miz3_inline.prove
 (`!m n. sum(m..n) (\k. f(k) - f(k + 1)) =
          if m <= n then f(m) - f(n + 1) else &0`,
  ("@binding:iterate.ml:2747:4:SUM_DIFFS:0", {miz|parameter f be num->real;
!m n. (sum (m..n) (\k. f k - f (k + 1)) =
(if m <= n then f m - f (n + 1) else &0))
proof
  forall m n.
      (if m <= n
       then -- &1 * f (n + 1) -
            -- &1 * f m -
            sum (m..n) (\k. f (k + 1) * (-- &1 - -- &1))
       else &0) =
      (if m <= n then -- &1 * (f (n + 1) - f m) else &0) [sufficient2] by (REWRITE_TAC [REAL_SUB_REFL; REAL_MUL_RZERO; SUM_0] THEN REAL_ARITH_TAC);
  forall m n.
      sum (m..n) (\k. -- &1 * (f (k + 1) - f k)) =
      (if m <= n then -- &1 * (f (n + 1) - f m) else &0) [sufficient] by ONCE_REWRITE_TAC [SUM_PARTIAL_SUC], sufficient2;
qed by ONCE_REWRITE_TAC [REAL_ARITH `a - b = -- &1 * (b - a)`], sufficient;
|miz}));;

let SUM_DIFFS_ALT = Miz3_inline.prove
 (`!m n. sum(m..n) (\k. f(k + 1) - f(k)) =
          if m <= n then f(n + 1) - f(m) else &0`,
  ("@binding:iterate.ml:2755:4:SUM_DIFFS_ALT:0", {miz|parameter f be num->real;
!m n. (sum (m..n) (\k. f (k + 1) - f k) =
(if m <= n then f (n + 1) - f m else &0))
proof
  let m n be num;
  sum (m..n) (\k. --(f k - f (k + 1))) =
  (if m <= n then --(f m - f (n + 1)) else &0) [sufficient]
  proof
    --(if m <= n then f m - f (n + 1) else &0) =
    (if m <= n then --(f m - f (n + 1)) else &0) [sufficient2]
    proof
      cases;
      suppose m <= n [case_hyp];
      qed by REWRITE_TAC, case_hyp;
      suppose ~(m <= n) [case_hyp2];
      qed by ASM_REWRITE_TAC [REAL_NEG_SUB; REAL_NEG_0], case_hyp2;
    end;
  qed by SIMP_TAC [SUM_NEG; SUM_DIFFS], sufficient2;
qed by ONCE_REWRITE_TAC [GSYM REAL_NEG_SUB], sufficient;
|miz}));;

let SUM_COMBINE_R = Miz3_inline.prove
 (`!f m n p. m <= n + 1 /\ n <= p
             ==> sum(m..n) f + sum(n+1..p) f = sum(m..p) f`,
  ("@binding:iterate.ml:2762:4:SUM_COMBINE_R:0", {miz|forall f m n p.
    m <= n + 1 /\ n <= p
    ==> sum (m..n) f + sum (n + 1..p) f = sum (m..p) f
proof
  let f be num->real;
  let m n p be num;
  assume m <= n + 1 /\ n <= p [hyp];
  FINITE (m..p) /\
  (m..n) INTER (n + 1..p) = {} /\
  (m..n) UNION (n + 1..p) = m..p [sufficient] by (REWRITE_TAC
    [FINITE_NUMSEG; EXTENSION; IN_INTER; IN_UNION; NOT_IN_EMPTY; IN_NUMSEG] THEN ASM_ARITH_TAC), hyp;
qed by MATCH_MP_TAC SUM_UNION_EQ, sufficient;
|miz}));;

let SUM_COMBINE_L = Miz3_inline.prove
 (`!f m n p. 0 < n /\ m <= n /\ n <= p + 1
             ==> sum(m..n-1) f + sum(n..p) f = sum(m..p) f`,
  ("@binding:iterate.ml:2770:4:SUM_COMBINE_L:0", {miz|forall f m n p.
    0 < n /\ m <= n /\ n <= p + 1
    ==> sum (m..n - 1) f + sum (n..p) f = sum (m..p) f
proof
  let f be num->real;
  let m n p be num;
  assume 0 < n /\ m <= n /\ n <= p + 1 [hyp];
  FINITE (m..p) /\
  (m..n - 1) INTER (n..p) = {} /\
  (m..n - 1) UNION (n..p) = m..p [sufficient] by (REWRITE_TAC
    [FINITE_NUMSEG; EXTENSION; IN_INTER; IN_UNION; NOT_IN_EMPTY; IN_NUMSEG] THEN ASM_ARITH_TAC), hyp;
qed by MATCH_MP_TAC SUM_UNION_EQ, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Extend congruences to deal with sum. Note that we must have the eta       *)
(* redex or we'll get a loop since f(x) will lambda-reduce recursively.      *)
(* ------------------------------------------------------------------------- *)

let th = Miz3_inline.prove
 (`(!f g s:A->bool.
        (!x. x IN s ==> f(x) = g(x))
        ==> sum s (\i. f(i)) = sum s g) /\
   (!f g a b. (!i. a <= i /\ i <= b ==> f(i) = g(i))
              ==> sum(a..b) (\i. f(i)) = sum(a..b) g) /\
   (!f g p. (!x. p x ==> f x = g x)
            ==> sum {y | p y} (\i. f(i)) = sum {y | p y} g)`,
  ("@binding:iterate.ml:2783:9:__miz3_local_116246:0", {miz|(forall f g s.
     (forall (x :A). (x :A) IN s ==> f (x :A) = g (x :A))
     ==> sum s (\i. f i) = sum s g) /\
(forall f g a b.
     (forall i. a <= i /\ i <= b ==> f i = g i)
     ==> sum (a..b) (\i. f i) = sum (a..b) g) /\
(forall f g (p :?132885->bool).
     (forall x. (p :?132885->bool) x ==> f x = g x)
     ==> sum {y | (p :?132885->bool) y} (\i. f i) =
         sum {y | (p :?132885->bool) y} g)
proof
  now [branch]
    let f g be A->real;
    let s be A->bool;
    assume forall x. x IN s ==> f x = g x [hyp];
    thus sum s (\i. f i) = sum s g
    proof
      forall x. x IN s ==> (\i. f i) x = g x [sufficient] by ASM_SIMP_TAC [IN_ELIM_THM; IN_NUMSEG], hyp;
    qed by MATCH_MP_TAC SUM_EQ, sufficient;
  end;
  now [branch2]
    let f g be num->real;
    let a b be num;
    assume forall i. a <= i /\ i <= b ==> f i = g i [hyp2];
    thus sum (a..b) (\i. f i) = sum (a..b) g
    proof
      forall x. x IN a..b ==> (\i. f i) x = g x [sufficient2] by ASM_SIMP_TAC [IN_ELIM_THM; IN_NUMSEG], hyp2;
    qed by MATCH_MP_TAC SUM_EQ, sufficient2;
  end;
  now [branch3]
    let f g be ?132885->real;
    let p be ?132885->bool;
    assume forall x. p x ==> f x = g x [hyp3];
    thus sum {y | p y} (\i. f i) = sum {y | p y} g
    proof
      forall x. x IN {y | p y} ==> (\i. f i) x = g x [sufficient3] by ASM_SIMP_TAC [IN_ELIM_THM; IN_NUMSEG], hyp3;
    qed by MATCH_MP_TAC SUM_EQ, sufficient3;
  end;
qed by REPEAT STRIP_TAC, branch, branch2, branch3;
|miz})) in
  extend_basic_congs (map SPEC_ALL (CONJUNCTS th));;

(* ------------------------------------------------------------------------- *)
(* Expand "sum (m..n) f" where m and n are numerals.                         *)
(* ------------------------------------------------------------------------- *)

let EXPAND_SUM_CONV =
  let [pth_0; pth_1; pth_2] = (CONJUNCTS o prove)
   (`(n < m ==> sum(m..n) f = &0) /\
     sum(m..m) f = f m /\
     (m <= n ==> sum (m..n) f = f m + sum (m + 1..n) f)`,
    REWRITE_TAC[SUM_CLAUSES_LEFT; SUM_SING_NUMSEG; SUM_TRIV_NUMSEG])
  and ns_tm = `..` and f_tm = `f:num->real`
  and m_tm = `m:num` and n_tm = `n:num` in
  let rec conv tm =
    let smn,ftm = dest_comb tm in
    let s,mn = dest_comb smn in
    if not(is_const s && fst(dest_const s) = "sum")
    then failwith "EXPAND_SUM_CONV" else
    let mtm,ntm = dest_binop ns_tm mn in
    let m = dest_numeral mtm and n = dest_numeral ntm in
    if n </ m then
      let th1 = INST [ftm,f_tm; mtm,m_tm; ntm,n_tm] pth_0 in
      MP th1 (EQT_ELIM(NUM_LT_CONV(lhand(concl th1))))
    else if n =/ m then CONV_RULE (RAND_CONV(TRY_CONV BETA_CONV))
                                 (INST [ftm,f_tm; mtm,m_tm] pth_1)
    else
      let th1 = INST [ftm,f_tm; mtm,m_tm; ntm,n_tm] pth_2 in
      let th2 = MP th1 (EQT_ELIM(NUM_LE_CONV(lhand(concl th1)))) in
      CONV_RULE (RAND_CONV(COMB2_CONV (RAND_CONV(TRY_CONV BETA_CONV))
       (LAND_CONV(LAND_CONV NUM_ADD_CONV) THENC conv))) th2 in
  conv;;

(* ------------------------------------------------------------------------- *)
(* Some special algebraic rearrangements.                                    *)
(* ------------------------------------------------------------------------- *)

let REAL_SUB_POW = Miz3_inline.prove
 (`!x y n.
        1 <= n ==> x pow n - y pow n =
                   (x - y) * sum(0..n-1) (\i. x pow i * y pow (n - 1 - i))`,
  ("@binding:iterate.ml:2830:4:REAL_SUB_POW:0", {miz|forall x y n.
    1 <= n
    ==> x pow n - y pow n =
        (x - y) * sum (0..n - 1) (\i. x pow i * y pow (n - 1 - i))
proof
  forall x y n.
      1 <= n
      ==> x pow n - y pow n =
          sum (0..n - 1)
          (\x'.
               x pow (x' + 1) * y pow (n - (x' + 1)) -
               x pow x' * y pow (n - x')) [sufficient3] by (REWRITE_TAC [SUM_DIFFS_ALT; LE_0] THEN SIMP_TAC [SUB_0; SUB_ADD; SUB_REFL; real_pow; REAL_MUL_LID; REAL_MUL_RID]);
  forall x y n.
      1 <= n
      ==> x pow n - y pow n =
          sum (0..n - 1)
          (\x'.
               (x * x pow x') * y pow (n - 1 - x') -
               x pow x' * y * y pow (n - 1 - x')) [sufficient2] by SIMP_TAC
    [GSYM real_pow;
    ADD1;
    ARITH_RULE
      `1 <= n /\ x <= n - 1
       ==> n - 1 - x = n - (x + 1) /\ SUC(n - 1 - x) = n - x`], sufficient3;
  forall x y n.
      1 <= n
      ==> x pow n - y pow n =
          sum (0..n - 1) (\x'. (x - y) * x pow x' * y pow (n - 1 - x')) [sufficient] by REWRITE_TAC
    [REAL_ARITH
       `(x - y) * (a * b):real = (x * a) * b - a * (y * b)`], sufficient2;
qed by REWRITE_TAC [GSYM SUM_LMUL], sufficient;
|miz}));;

let REAL_SUB_POW_R1 = Miz3_inline.prove
 (`!x n. 1 <= n ==> x pow n - &1 = (x - &1) * sum(0..n-1) (\i. x pow i)`,
  ("@binding:iterate.ml:2843:4:REAL_SUB_POW_R1:0", {miz|forall x n.
    1 <= n ==> x pow n - &1 = (x - &1) * sum (0..n - 1) (\i. x pow i)
proof
  let x be real;
  let n be num;
  x pow n - &1 pow n =
  (x - &1) * sum (0..n - 1) (\i. x pow i * &1 pow (n - 1 - i))
  ==> x pow n - &1 = (x - &1) * sum (0..n - 1) (\i. x pow i) [sufficient] by REWRITE_TAC [REAL_POW_ONE; REAL_MUL_RID];
qed by DISCH_THEN
  ((o) ((o) MP_TAC (SPECL [`x:real`; `&1`]))
     (MATCH_MP REAL_SUB_POW)), sufficient;
|miz}));;

let REAL_SUB_POW_L1 = Miz3_inline.prove
 (`!x n. 1 <= n ==> &1 - x pow n = (&1 - x) * sum(0..n-1) (\i. x pow i)`,
  ("@binding:iterate.ml:2849:4:REAL_SUB_POW_L1:0", {miz|forall x n.
    1 <= n ==> &1 - x pow n = (&1 - x) * sum (0..n - 1) (\i. x pow i)
proof
  forall x n.
      1 <= n
      ==> --(x pow n - &1) = --(x - &1) * sum (0..n - 1) (\i. x pow i) [sufficient] by (SIMP_TAC [REAL_SUB_POW_R1] THEN REWRITE_TAC [REAL_MUL_LNEG]);
qed by ONCE_REWRITE_TAC [GSYM REAL_NEG_SUB], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Some useful facts about real polynomial functions.                        *)
(* ------------------------------------------------------------------------- *)

let REAL_SUB_POLYFUN = Miz3_inline.prove
 (`!a x y n.
    1 <= n
    ==> sum(0..n) (\i. a i * x pow i) - sum(0..n) (\i. a i * y pow i) =
        (x - y) *
        sum(0..n-1) (\j. sum(j+1..n) (\i. a i * y pow (i - j - 1)) * x pow j)`,
  ("@binding:iterate.ml:2858:4:REAL_SUB_POLYFUN:0", {miz|forall a x y n.
    1 <= n
    ==> sum (0..n) (\i. a i * x pow i) - sum (0..n) (\i. a i * y pow i) =
        (x - y) *
        sum (0..n - 1)
        (\j. sum (j + 1..n) (\i. a i * y pow (i - j - 1)) * x pow j)
proof
  let a be num->real;
  let x y be real;
  let n be num;
  assume 1 <= n [hyp];
  (forall j j'.
       (0 <= j /\ j <= n - 1) /\ j + 1 <= j' /\ j' <= n
       ==> (1 <= j' /\ j' <= n) /\ 0 <= j /\ j <= j' - 1) /\
  (forall i j.
       (1 <= i /\ i <= n) /\ 0 <= j /\ j <= i - 1
       ==> (0 <= j /\ j <= n - 1) /\ j + 1 <= i /\ i <= n) [sufficient13] by ARITH_TAC, hyp;
  (forall j j'.
       (0 <= j /\ j <= n - 1) /\ j + 1 <= j' /\ j' <= n
       ==> (1 <= j' /\ j' <= n) /\ 0 <= j /\ j <= j' - 1) /\
  (forall i j.
       (1 <= i /\ i <= n) /\ 0 <= j /\ j <= i - 1
       ==> ((0 <= j /\ j <= n - 1) /\ j + 1 <= i /\ i <= n) /\
           (a i * y pow (i - (j + 1))) * x pow j =
           a i * x pow j * y pow (i - (j + 1))) [sufficient12] by REWRITE_TAC [REAL_MUL_AC], sufficient13;
  (forall j j'.
       (0 <= j /\ j <= n - 1) /\ j + 1 <= j' /\ j' <= n
       ==> (1 <= j' /\ j' <= n) /\ 0 <= j /\ j <= j' - 1) /\
  (forall i j.
       (1 <= i /\ i <= n) /\ 0 <= j /\ j <= i - 1
       ==> ((0 <= j /\ j <= n - 1) /\ j + 1 <= i /\ i <= n) /\
           (a i * y pow (i - j - 1)) * x pow j =
           a i * x pow j * y pow (i - 1 - j)) [sufficient11] by REWRITE_TAC [ARITH_RULE `a - b - c:num = a - (b + c)`; ADD_SYM], sufficient12;
  (forall y.
       y IN {j,j' | j IN 0..n - 1 /\ j' IN j + 1..n}
       ==> (\(x,y). y,x) y IN {i,j | i IN 1..n /\ j IN 0..i - 1} /\
           (\(x,y). y,x) ((\(x,y). y,x) y) = y) /\
  (forall x'.
       x' IN {i,j | i IN 1..n /\ j IN 0..i - 1}
       ==> (\(x,y). y,x) x' IN {j,j' | j IN 0..n - 1 /\ j' IN j + 1..n} /\
           (\(x,y). y,x) ((\(x,y). y,x) x') = x' /\
           (\(j,j'). (a j' * y pow (j' - j - 1)) * x pow j)
           ((\(x,y). y,x) x') =
           (\(i,j). a i * x pow j * y pow (i - 1 - j)) x') [sufficient10] by REWRITE_TAC [FORALL_IN_GSPEC; IN_ELIM_PAIR_THM; IN_NUMSEG], sufficient11;
  exists h k.
      (forall y.
           y IN {j,j' | j IN 0..n - 1 /\ j' IN j + 1..n}
           ==> k y IN {i,j | i IN 1..n /\ j IN 0..i - 1} /\ h (k y) = y) /\
      (forall x'.
           x' IN {i,j | i IN 1..n /\ j IN 0..i - 1}
           ==> h x' IN {j,j' | j IN 0..n - 1 /\ j' IN j + 1..n} /\
               k (h x') = x' /\
               (\(j,j'). (a j' * y pow (j' - j - 1)) * x pow j) (h x') =
               (\(i,j). a i * x pow j * y pow (i - 1 - j)) x') [sufficient9] by REPEAT (EXISTS_TAC `\(x:num,y:num). (y,x)`), hyp, sufficient10;
  sum {i,j | i IN 1..n /\ j IN 0..i - 1}
  (\(i,j). a i * x pow j * y pow (i - 1 - j)) =
  sum {j,j' | j IN 0..n - 1 /\ j' IN j + 1..n}
  (\(j,j'). (a j' * y pow (j' - j - 1)) * x pow j) [sufficient8] by MATCH_MP_TAC SUM_EQ_GENERAL_INVERSES, sufficient9;
  sum (1..n)
  (\i. a i * sum (0..i - 1) (\i'. x pow i' * y pow (i - 1 - i'))) =
  sum (0..n - 1)
  (\j. sum (j + 1..n) (\i. a i * y pow (i - j - 1)) * x pow j) [sufficient7] by SIMP_TAC [GSYM SUM_LMUL; GSYM SUM_RMUL; SUM_SUM_PRODUCT; FINITE_NUMSEG], hyp, sufficient8;
  (x - y) *
  sum (1..n)
  (\i. a i * sum (0..i - 1) (\i'. x pow i' * y pow (i - 1 - i'))) =
  (x - y) *
  sum (0..n - 1)
  (\j. sum (j + 1..n) (\i. a i * y pow (i - j - 1)) * x pow j) [sufficient6] by AP_TERM_TAC, sufficient7;
  sum (1..n)
  (\i.
       (x - y) *
       a i *
       sum (0..i - 1) (\i'. x pow i' * y pow (i - 1 - i'))) =
  (x - y) *
  sum (0..n - 1)
  (\j. sum (j + 1..n) (\i. a i * y pow (i - j - 1)) * x pow j) [sufficient5] by REWRITE_TAC [SUM_LMUL], sufficient6;
  sum (1..n)
  (\i.
       a i *
       (x - y) *
       sum (0..i - 1) (\i'. x pow i' * y pow (i - 1 - i'))) =
  (x - y) *
  sum (0..n - 1)
  (\j. sum (j + 1..n) (\i. a i * y pow (i - j - 1)) * x pow j) [sufficient4] by ONCE_REWRITE_TAC [REAL_ARITH `a * x * s:real = x * a * s`], sufficient5;
  sum (0 + 1..n) (\i. a i * (x pow i - y pow i)) =
  (x - y) *
  sum (0..n - 1)
  (\j. sum (j + 1..n) (\i. a i * y pow (i - j - 1)) * x pow j) [sufficient3] by SIMP_TAC [REAL_SUB_POW; ADD_CLAUSES], hyp, sufficient4;
  (\i. a i * (x pow i - y pow i)) 0 +
  sum (0 + 1..n) (\i. a i * (x pow i - y pow i)) =
  (x - y) *
  sum (0..n - 1)
  (\j. sum (j + 1..n) (\i. a i * y pow (i - j - 1)) * x pow j) [sufficient2] by REWRITE_TAC [REAL_SUB_REFL; real_pow; REAL_MUL_RZERO; REAL_ADD_LID], sufficient3;
  sum (0..n) (\i. a i * (x pow i - y pow i)) =
  (x - y) *
  sum (0..n - 1)
  (\j. sum (j + 1..n) (\i. a i * y pow (i - j - 1)) * x pow j) [sufficient] by GEN_REWRITE_TAC LAND_CONV [MATCH_MP SUM_CLAUSES_LEFT (SPEC_ALL LE_0)], hyp, sufficient2;
qed by REWRITE_TAC [GSYM SUM_SUB_NUMSEG; GSYM REAL_SUB_LDISTRIB], sufficient;
|miz}));;

let REAL_SUB_POLYFUN_ALT = Miz3_inline.prove
 (`!a x y n.
    1 <= n
    ==> sum(0..n) (\i. a i * x pow i) - sum(0..n) (\i. a i * y pow i) =
        (x - y) *
        sum(0..n-1) (\j. sum(0..n-j-1) (\k. a(j+k+1) * y pow k) * x pow j)`,
  ("@binding:iterate.ml:2878:4:REAL_SUB_POLYFUN_ALT:0", {miz|!a x y n. (1 <= n
==> sum (0..n) (\i. a i * x pow i) - sum (0..n) (\i. a i * y pow i) =
    (x - y) *
    sum (0..n - 1)
    (\j. sum (0..n - j - 1) (\k. a (j + k + 1) * y pow k) * x pow j))
proof
  let a be num->real;
  let x y be real;
  let n be num;
  assume 1 <= n [hyp];
  (x - y) *
  sum (0..n - 1)
  (\j. sum (j + 1..n) (\i. a i * y pow (i - j - 1)) * x pow j) =
  (x - y) *
  sum (0..n - 1)
  (\j. sum (0..n - j - 1) (\k. a (j + k + 1) * y pow k) * x pow j) [sufficient]
  proof
    sum (0..n - 1)
    (\j. sum (j + 1..n) (\i. a i * y pow (i - j - 1)) * x pow j) =
    sum (0..n - 1)
    (\j. sum (0..n - j - 1) (\k. a (j + k + 1) * y pow k) * x pow j) [sufficient2]
    proof
      forall i.
          0 <= i /\ i <= n - 1
          ==> (\j. sum (j + 1..n) (\i. a i * y pow (i - j - 1)) * x pow j) i =
              (\j.
                   sum (0..n - j - 1) (\k. a (j + k + 1) * y pow k) * x pow j)
              i [sufficient3]
      proof
        now [sufficient4]
          let j be num;
          thus 0 <= j /\ j <= n - 1
          ==> (\j. sum (j + 1..n) (\i. a i * y pow (i - j - 1)) * x pow j) j =
              (\j. sum (0..n - j - 1) (\k. a (j + k + 1) * y pow k) * x pow j) j
          proof
            assume 0 <= j /\ j <= n - 1 [hyp2];
            sum (j + 1..n) (\i. a i * y pow (i - j - 1)) * x pow j =
            sum (0..n - j - 1) (\k. a (j + k + 1) * y pow k) * x pow j [sufficient5]
            proof
              (*) (sum (j + 1..n) (\i. a i * y pow (i - j - 1))) =
              (*) (sum (0..n - j - 1) (\k. a (j + k + 1) * y pow k)) [sufficient6]
              proof
                sum (j + 1..n) (\i. a i * y pow (i - j - 1)) =
                sum (0..n - j - 1) (\k. a (j + k + 1) * y pow k) [sufficient7]
                proof
                  exists h k.
                      (forall y. y IN 0..n - j - 1 ==> k y IN j + 1..n /\ h (k y) = y) /\
                      (forall x.
                           x IN j + 1..n
                           ==> h x IN 0..n - j - 1 /\
                               k (h x) = x /\
                               (\k. a (j + k + 1) * y pow k) (h x) =
                               (\i. a i * y pow (i - j - 1)) x) [sufficient8]
                  proof
                    (forall y.
                         y IN 0..n - j - 1
                         ==> (\k. j + k + 1) y IN j + 1..n /\
                             (\i. i - (j + 1)) ((\k. j + k + 1) y) = y) /\
                    (forall x.
                         x IN j + 1..n
                         ==> (\i. i - (j + 1)) x IN 0..n - j - 1 /\
                             (\k. j + k + 1) ((\i. i - (j + 1)) x) = x /\
                             (\k. a (j + k + 1) * y pow k) ((\i. i - (j + 1)) x) =
                             (\i. a i * y pow (i - j - 1)) x) [sufficient9]
                    proof
                      (forall y.
                           0 <= y /\ y <= n - j - 1
                           ==> (j + 1 <= j + y + 1 /\ j + y + 1 <= n) /\
                               (j + y + 1) - (j + 1) = y) /\
                      (forall x.
                           j + 1 <= x /\ x <= n
                           ==> (0 <= x - (j + 1) /\ x - (j + 1) <= n - j - 1) /\
                               j + x - (j + 1) + 1 = x /\
                               a (j + x - (j + 1) + 1) * y pow (x - (j + 1)) =
                               a x * y pow (x - j - 1)) [sufficient10]
                      proof
                        now [branch]
                          let y be num;
                          assume 0 <= y [hyp3];
                          assume y <= n - j - 1 [hyp4];
                          thus j + 1 <= j + y + 1 by ASM_ARITH_TAC, hyp, hyp2, hyp3, hyp4;
                        end;
                        now [branch2]
                          let y be num;
                          assume 0 <= y [hyp5];
                          assume y <= n - j - 1 [hyp6];
                          thus j + y + 1 <= n by ASM_ARITH_TAC, hyp, hyp2, hyp5, hyp6;
                        end;
                        now [branch3]
                          let y be num;
                          assume 0 <= y [hyp7];
                          assume y <= n - j - 1 [hyp8];
                          thus (j + y + 1) - (j + 1) = y by ASM_ARITH_TAC, hyp, hyp2, hyp7, hyp8;
                        end;
                        now [branch4]
                          let x be num;
                          assume j + 1 <= x [hyp9];
                          assume x <= n [hyp10];
                          thus 0 <= x - (j + 1) by ASM_ARITH_TAC, hyp, hyp2, hyp9, hyp10;
                        end;
                        now [branch5]
                          let x be num;
                          assume j + 1 <= x [hyp11];
                          assume x <= n [hyp12];
                          thus x - (j + 1) <= n - j - 1 by ASM_ARITH_TAC, hyp, hyp2, hyp11, hyp12;
                        end;
                        now [branch6]
                          let x be num;
                          assume j + 1 <= x [hyp13];
                          assume x <= n [hyp14];
                          thus j + x - (j + 1) + 1 = x by ASM_ARITH_TAC, hyp, hyp2, hyp13, hyp14;
                        end;
                        now [branch7]
                          let x be num;
                          assume j + 1 <= x [hyp15];
                          assume x <= n [hyp16];
                          thus a (j + x - (j + 1) + 1) * y pow (x - (j + 1)) = a x * y pow (x - j - 1)
                          proof
                            j + x - (j + 1) + 1 = x [first] by ASM_ARITH_TAC, hyp, hyp2, hyp15, hyp16;
                            x - (j + 1) = x - j - 1 [second] by ASM_ARITH_TAC, hyp, hyp2, hyp15, hyp16;
                          qed by TRY (then_ BINOP_TAC AP_TERM_TAC), hyp, hyp2, hyp15, hyp16, first, second;
                        end;
                      qed by REPEAT STRIP_TAC, hyp, hyp2, branch, branch2, branch3, branch4, branch5, branch6, branch7;
                    qed by REWRITE_TAC [IN_NUMSEG], sufficient10;
                  qed by MAP_EVERY EXISTS_TAC
                    [`\i. i - (j + 1)`; `\k. j + k + 1`], hyp, hyp2, sufficient9;
                qed by MATCH_MP_TAC SUM_EQ_GENERAL_INVERSES, sufficient8;
              qed by AP_TERM_TAC, sufficient7;
            qed by AP_THM_TAC, hyp, hyp2, sufficient6;
          qed by REWRITE_TAC [], sufficient5;
        end;
      qed by X_GEN_TAC `j:num`, hyp, sufficient4;
    qed by MATCH_MP_TAC SUM_EQ_NUMSEG, sufficient3;
  qed by AP_TERM_TAC, sufficient2;
qed by ASM_SIMP_TAC [REAL_SUB_POLYFUN], hyp, sufficient;
|miz}));;

let REAL_POLYFUN_ROOTBOUND = Miz3_inline.prove
 (`!n c. ~(!i. i IN 0..n ==> c i = &0)
         ==> FINITE {x | sum(0..n) (\i. c i * x pow i) = &0} /\
             CARD {x | sum(0..n) (\i. c i * x pow i) = &0} <= n`,
  ("@binding:iterate.ml:2893:4:REAL_POLYFUN_ROOTBOUND:0", {miz|forall n c.
    ~(forall i. i IN 0..n ==> c i = &0)
    ==> FINITE {x | sum (0..n) (\i. c i * x pow i) = &0} /\
        CARD {x | sum (0..n) (\i. c i * x pow i) = &0} <= n
proof
  forall n c.
      (exists i. i IN 0..n /\ ~(c i = &0))
      ==> FINITE {x | sum (0..n) (\i. c i * x pow i) = &0} /\
          CARD {x | sum (0..n) (\i. c i * x pow i) = &0} <= n [sufficient]
  proof
    forall c.
        (exists i. i IN 0..0 /\ ~(c i = &0))
        ==> FINITE {x | sum (0..0) (\i. c i * x pow i) = &0} /\
            CARD {x | sum (0..0) (\i. c i * x pow i) = &0} <= 0 [base]
    proof
      forall c.
          ~(c 0 = &0)
          ==> FINITE {x | c 0 * x pow 0 = &0} /\
              CARD {x | c 0 * x pow 0 = &0} <= 0 [sufficient2] by SIMP_TAC
        [real_pow; REAL_MUL_RID; EMPTY_GSPEC; CARD_CLAUSES; FINITE_EMPTY; LE_REFL];
    qed by REWRITE_TAC [NUMSEG_SING; IN_SING; UNWIND_THM2; SUM_CLAUSES_NUMSEG], sufficient2;
    now [step]
      let n be num;
      assume forall c.
          (exists i. i IN 0..n /\ ~(c i = &0))
          ==> FINITE {x | sum (0..n) (\i. c i * x pow i) = &0} /\
              CARD {x | sum (0..n) (\i. c i * x pow i) = &0} <= n [hyp];
      thus forall c.
          (exists i. i IN 0..SUC n /\ ~(c i = &0))
          ==> FINITE {x | sum (0..SUC n) (\i. c i * x pow i) = &0} /\
              CARD {x | sum (0..SUC n) (\i. c i * x pow i) = &0} <= SUC n
      proof
        let c be num->real;
        (exists i. (0 <= i /\ i <= SUC n) /\ ~(c i = &0))
        ==> FINITE {x | sum (0..SUC n) (\i. c i * x pow i) = &0} /\
            CARD {x | sum (0..SUC n) (\i. c i * x pow i) = &0} <= SUC n [sufficient3]
        proof
          assume exists i. (0 <= i /\ i <= SUC n) /\ ~(c i = &0) [hyp2];
          cases;
          suppose c (SUC n) = &0 [case_hyp];
            exists i. i IN 0..n /\ ~(c i = &0) [sufficient7] by ASM_MESON_TAC [IN_NUMSEG; LE], hyp2, case_hyp;
            FINITE {x | sum (0..n) (\i. c i * x pow i) = &0} /\
            CARD {x | sum (0..n) (\i. c i * x pow i) = &0} <= n [sufficient6] by FIRST_X_ASSUM MATCH_MP_TAC, hyp, hyp2, case_hyp, sufficient7;
            FINITE {x | sum (0..n) (\i. c i * x pow i) = &0} /\
            CARD {x | sum (0..n) (\i. c i * x pow i) = &0} = SUC n \/
            FINITE {x | sum (0..n) (\i. c i * x pow i) = &0} /\
            CARD {x | sum (0..n) (\i. c i * x pow i) = &0} <= n [sufficient5] by DISJ2_TAC, hyp, hyp2, case_hyp, sufficient6;
            FINITE {x | sum (0..n) (\i. c i * x pow i) = &0} /\
            CARD {x | sum (0..n) (\i. c i * x pow i) = &0} <= SUC n [sufficient4] by REWRITE_TAC [LE; LEFT_OR_DISTRIB], sufficient5;
          qed by ASM_SIMP_TAC [SUM_CLAUSES_NUMSEG; LE_0; REAL_MUL_LZERO; REAL_ADD_RID], hyp, hyp2, case_hyp, sufficient4;
          suppose ~(c (SUC n) = &0) [case_hyp2];
            cases;
            suppose {x | sum (0..SUC n) (\i. c i * x pow i) = &0} = {} [case_hyp3];
            qed by ASM_REWRITE_TAC [FINITE_RULES; CARD_CLAUSES; LE_0], case_hyp3;
            suppose ~({x | sum (0..SUC n) (\i. c i * x pow i) = &0} = {}) [case_hyp4];
              (exists x. x IN {x | sum (0..SUC n) (\i. c i * x pow i) = &0})
              ==> FINITE {x | sum (0..SUC n) (\i. c i * x pow i) = &0} /\
                  CARD {x | sum (0..SUC n) (\i. c i * x pow i) = &0} <= SUC n [sufficient8]
              proof
                forall x.
                    sum (0..SUC n) (\i. c i * x pow i) = &0
                    ==> FINITE {x | sum (0..SUC n) (\i. c i * x pow i) = &0} /\
                        CARD {x | sum (0..SUC n) (\i. c i * x pow i) = &0} <= SUC n [sufficient9]
                proof
                  now [sufficient10]
                    let r be real;
                    thus sum (0..SUC n) (\i. c i * r pow i) = &0
                    ==> FINITE {x | sum (0..SUC n) (\i. c i * x pow i) = &0} /\
                        CARD {x | sum (0..SUC n) (\i. c i * x pow i) = &0} <= SUC n
                    proof
                      assume sum (0..SUC n) (\i. c i * r pow i) = &0 [hyp3];
                      (forall x.
                           1 <= SUC n
                           ==> sum (0..SUC n) (\i. c i * x pow i) -
                               sum (0..SUC n) (\i. c i * r pow i) =
                               (x - r) *
                               sum (0..SUC n - 1)
                               (\j.
                                    sum (j + 1..SUC n) (\i. c i * r pow (i - j - 1)) *
                                    x pow j))
                      ==> FINITE {x | sum (0..SUC n) (\i. c i * x pow i) = &0} /\
                          CARD {x | sum (0..SUC n) (\i. c i * x pow i) = &0} <= SUC n [sufficient11]
                      proof
                        (forall x.
                             sum (0..SUC n) (\i. c i * x pow i) =
                             (x - r) *
                             sum (0..SUC n - 1)
                             (\j. sum (j + 1..SUC n) (\i. c i * r pow (i - j - 1)) * x pow j))
                        ==> FINITE {x | sum (0..SUC n) (\i. c i * x pow i) = &0} /\
                            CARD {x | sum (0..SUC n) (\i. c i * x pow i) = &0} <= SUC n [sufficient12]
                        proof
                          FINITE
                          {x | x = r \/
                               sum (0..SUC n - 1)
                               (\j. sum (j + 1..SUC n) (\i. c i * r pow (i - j - 1)) * x pow j) =
                               &0} /\
                          CARD
                          {x | x = r \/
                               sum (0..SUC n - 1)
                               (\j. sum (j + 1..SUC n) (\i. c i * r pow (i - j - 1)) * x pow j) =
                               &0} <=
                          SUC n [sufficient13]
                          proof
                            FINITE
                            (r INSERT
                             {x | sum (0..SUC n - 1)
                                  (\j. sum (j + 1..SUC n) (\i. c i * r pow (i - j - 1)) * x pow j) =
                                  &0}) /\
                            CARD
                            (r INSERT
                             {x | sum (0..SUC n - 1)
                                  (\j. sum (j + 1..SUC n) (\i. c i * r pow (i - j - 1)) * x pow j) =
                                  &0}) <=
                            SUC n [sufficient14]
                            proof
                              FINITE
                              {x | sum (0..SUC n - 1)
                                   (\j. sum (j + 1..SUC n) (\i. c i * r pow (i - j - 1)) * x pow j) =
                                   &0} /\
                              CARD
                              {x | sum (0..SUC n - 1)
                                   (\j. sum (j + 1..SUC n) (\i. c i * r pow (i - j - 1)) * x pow j) =
                                   &0} <=
                              n [sufficient15]
                              proof
                                FINITE
                                {x | sum (0..n)
                                     (\j. sum (j + 1..SUC n) (\i. c i * r pow (i - j - 1)) * x pow j) =
                                     &0} /\
                                CARD
                                {x | sum (0..n)
                                     (\j. sum (j + 1..SUC n) (\i. c i * r pow (i - j - 1)) * x pow j) =
                                     &0} <=
                                n [sufficient16]
                                proof
                                  exists j.
                                      j IN 0..n /\
                                      ~(sum (j + 1..SUC n) (\i. c i * r pow (i - j - 1)) = &0) [sufficient17]
                                  proof
                                    take n;
                                    ~(sum (n + 1..n + 1) (\i. c i * r pow (i - n - 1)) = &0) [sufficient18] by (REWRITE_TAC [SUM_SING_NUMSEG; ARITH_RULE `(n + 1) - n - 1 = 0`] THEN ASM_REWRITE_TAC [GSYM ADD1; real_pow; REAL_MUL_RID]), hyp2, case_hyp2, hyp3;
                                  qed by REWRITE_TAC [IN_NUMSEG; ADD1; LE_REFL; LE_0], sufficient18;
                                qed by FIRST_X_ASSUM MATCH_MP_TAC, hyp, hyp2, case_hyp2, hyp3, sufficient17;
                              qed by REWRITE_TAC [SUC_SUB1], sufficient16;
                            qed by MATCH_MP_TAC
                              (MESON
                                 [FINITE_INSERT;
                                 CARD_CLAUSES;
                                 ARITH_RULE `x <= n ==> SUC x <= SUC n /\ x <= SUC n`]
                                 `FINITE s /\ CARD s <= n
                                     ==> FINITE(r INSERT s) /\ CARD(r INSERT s) <= SUC n`), sufficient15;
                          qed by REWRITE_TAC
                            [SET_RULE `{x | x = c \/ P x} = c INSERT {x | P x}`], sufficient14;
                        qed by DISCH_THEN (fun th -> REWRITE_TAC [th; REAL_ENTIRE; REAL_SUB_0]), hyp, hyp2, case_hyp2, hyp3, sufficient13;
                      qed by ASM_REWRITE_TAC [ARITH_RULE `1 <= SUC n`; REAL_SUB_RZERO], hyp, hyp2, case_hyp2, hyp3, sufficient12;
                    qed by MP_TAC
                      (GEN `x:real`
                         (ISPECL
                            [`c:num->real`;
                            `x:real`;
                            `r:real`;
                            `SUC n`] REAL_SUB_POLYFUN)), hyp, hyp2, case_hyp2, hyp3, sufficient11;
                  end;
                qed by X_GEN_TAC `r:real`, hyp, hyp2, case_hyp2, sufficient10;
              qed by REWRITE_TAC [IN_ELIM_THM; LEFT_IMP_EXISTS_THM], sufficient9;
            qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY])), hyp, hyp2, case_hyp2, case_hyp4, sufficient8;
          end;
        end;
      qed by REWRITE_TAC [IN_NUMSEG], sufficient3;
    end;
  qed by INDUCT_TAC, base, step;
qed by REWRITE_TAC [NOT_FORALL_THM; NOT_IMP], sufficient;
|miz}));;

let REAL_POLYFUN_FINITE_ROOTS = Miz3_inline.prove
 (`!n c. FINITE {x | sum(0..n) (\i. c i * x pow i) = &0} <=>
         ?i. i IN 0..n /\ ~(c i = &0)`,
  ("@binding:iterate.ml:2925:4:REAL_POLYFUN_FINITE_ROOTS:0", {miz|forall n c.
    FINITE {x | sum (0..n) (\i. c i * x pow i) = &0} <=>
    (exists i. i IN 0..n /\ ~(c i = &0))
proof
  let n be num;
  let c be num->real;
  FINITE {x | sum (0..n) (\i. c i * x pow i) = &0} <=>
  (exists i. ~(i IN 0..n ==> c i = &0)) [sufficient]
  proof
    FINITE {x | sum (0..n) (\i. c i * x pow i) = &0} <=>
    ~(forall i. i IN 0..n ==> c i = &0) [sufficient2]
    proof
      FINITE {x | sum (0..n) (\i. c i * x pow i) = &0}
      ==> ~(forall i. i IN 0..n ==> c i = &0) [forward]
      proof
        ~ ~(forall i. i IN 0..n ==> c i = &0)
        ==> ~FINITE {x | sum (0..n) (\i. c i * x pow i) = &0} [sufficient3] by (SIMP_TAC [REAL_MUL_LZERO; SUM_0] THEN REWRITE_TAC
          [SET_RULE `{x | T} = (:real)`; real_INFINITE; GSYM INFINITE]);
      qed by ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM], sufficient3;
      ~(forall i. i IN 0..n ==> c i = &0)
      ==> FINITE {x | sum (0..n) (\i. c i * x pow i) = &0} [backward] by SIMP_TAC [REAL_POLYFUN_ROOTBOUND];
    qed by EQ_TAC, forward, backward;
  qed by REWRITE_TAC [GSYM NOT_FORALL_THM], sufficient2;
qed by REWRITE_TAC [TAUT `a /\ ~b <=> ~(a ==> b)`], sufficient;
|miz}));;

let REAL_POLYFUN_EQ_0 = Miz3_inline.prove
 (`!n c. (!x. sum(0..n) (\i. c i * x pow i) = &0) <=>
         (!i. i IN 0..n ==> c i = &0)`,
  ("@binding:iterate.ml:2935:4:REAL_POLYFUN_EQ_0:0", {miz|forall n c.
    (forall x. sum (0..n) (\i. c i * x pow i) = &0) <=>
    (forall i. i IN 0..n ==> c i = &0)
proof
  let n be num;
  let c be num->real;
  now [forward]
    assume forall x. sum (0..n) (\i. c i * x pow i) = &0 [hyp];
    thus forall i. i IN 0..n ==> c i = &0
    proof
      FINITE {x | sum (0..n) (\i. c i * x pow i) = &0} /\
      CARD {x | sum (0..n) (\i. c i * x pow i) = &0} <= n
      ==> false [sufficient2] by ASM_REWRITE_TAC
        [real_INFINITE;
        GSYM INFINITE;
        DE_MORGAN_THM;
        SET_RULE `{x | T} = (:real)`], hyp;
      ~ ~(forall i. i IN 0..n ==> c i = &0) [sufficient] by DISCH_THEN ((o) MP_TAC (MATCH_MP REAL_POLYFUN_ROOTBOUND)), hyp, sufficient2;
    qed by GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`], hyp, sufficient;
  end;
  now [backward]
    assume forall i. i IN 0..n ==> c i = &0 [hyp2];
    thus forall x. sum (0..n) (\i. c i * x pow i) = &0 by ASM_SIMP_TAC [IN_NUMSEG; LE_0; REAL_MUL_LZERO; SUM_0], hyp2;
  end;
qed by EQ_TAC, forward, backward;
|miz}));;

let REAL_POLYFUN_EQ_CONST = Miz3_inline.prove
 (`!n c k. (!x. sum(0..n) (\i. c i * x pow i) = k) <=>
           c 0 = k /\ (!i. i IN 1..n ==> c i = &0)`,
  ("@binding:iterate.ml:2945:4:REAL_POLYFUN_EQ_CONST:0", {miz|forall n c k.
    (forall x. sum (0..n) (\i. c i * x pow i) = k) <=>
    c 0 = k /\ (forall i. i IN 1..n ==> c i = &0)
proof
  let n be num;
  let c be num->real;
  let k be real;
  exists y.
      ((forall x. sum (0..n) (\i. c i * x pow i) = k) <=> y) /\
      (y <=> c 0 = k /\ (forall i. i IN 1..n ==> c i = &0)) [sufficient]
  proof
    take forall x.
        sum (0..n) (\i. (if i = 0 then c 0 - k else c i) * x pow i) = &0;
    thus (forall x. sum (0..n) (\i. c i * x pow i) = k) <=>
    (forall x.
         sum (0..n) (\i. (if i = 0 then c 0 - k else c i) * x pow i) = &0)
    proof
      (forall x. c 0 + sum (0 + 1..n) (\i. c i * x pow i) = k) <=>
      (forall x.
           c 0 - k +
           sum (0 + 1..n) (\i. (if i = 0 then c 0 - k else c i) * x pow i) =
           &0) [sufficient4]
      proof
        (forall x. c 0 + sum (0 + 1..n) (\i. c i * x pow i) = k) <=>
        (forall x.
             c 0 +
             sum (0 + 1..n) (\i. (if i = 0 then c 0 - k else c i) * x pow i) =
             k) [sufficient5]
        proof
          (\x. c 0 + sum (0 + 1..n) (\i. c i * x pow i) = k) =
          (\x.
               c 0 +
               sum (0 + 1..n) (\i. (if i = 0 then c 0 - k else c i) * x pow i) =
               k) [sufficient6]
          proof
            now [sufficient7]
              let x be real;
              thus c 0 + sum (0 + 1..n) (\i. c i * x pow i) = k <=>
              c 0 + sum (0 + 1..n) (\i. (if i = 0 then c 0 - k else c i) * x pow i) =
              k
              proof
                (=) (c 0 + sum (0 + 1..n) (\i. c i * x pow i)) =
                (=)
                (c 0 + sum (0 + 1..n) (\i. (if i = 0 then c 0 - k else c i) * x pow i)) [sufficient8]
                proof
                  c 0 + sum (0 + 1..n) (\i. c i * x pow i) =
                  c 0 + sum (0 + 1..n) (\i. (if i = 0 then c 0 - k else c i) * x pow i) [sufficient9]
                  proof
                    sum (0 + 1..n) (\i. c i * x pow i) =
                    sum (0 + 1..n) (\i. (if i = 0 then c 0 - k else c i) * x pow i) [sufficient10]
                    proof
                      forall x'.
                          x' IN 0 + 1..n
                          ==> (\i. c i * x pow i) x' =
                              (\i. (if i = 0 then c 0 - k else c i) * x pow i) x' [sufficient11]
                      proof
                        now [sufficient12]
                          let x' be num;
                          thus x' IN 0 + 1..n
                          ==> (\i. c i * x pow i) x' =
                              (\i. (if i = 0 then c 0 - k else c i) * x pow i) x'
                          proof
                            0 + 1 <= x' /\ x' <= n
                            ==> c x' * x pow x' = (if x' = 0 then c 0 - k else c x') * x pow x' [sufficient13]
                            proof
                              cases;
                              suppose x' = 0 [case_hyp];
                              qed by ASM_REWRITE_TAC [ARITH], case_hyp;
                              suppose ~(x' = 0) [case_hyp2];
                              qed by REWRITE_TAC, case_hyp2;
                            end;
                          qed by REWRITE_TAC [IN_NUMSEG], sufficient13;
                        end;
                      qed by GEN_TAC, sufficient12;
                    qed by MATCH_MP_TAC SUM_EQ, sufficient11;
                  qed by AP_TERM_TAC, sufficient10;
                qed by AP_TERM_TAC, sufficient9;
              qed by AP_THM_TAC, sufficient8;
            end;
          qed by ABS_TAC, sufficient7;
        qed by AP_TERM_TAC, sufficient6;
      qed by REWRITE_TAC [REAL_ARITH `(c - k) + s = &0 <=> c + s = k`], sufficient5;
    qed by SIMP_TAC [SUM_CLAUSES_LEFT; LE_0; real_pow; REAL_MUL_RID], sufficient4;
    thus (forall x.
         sum (0..n) (\i. (if i = 0 then c 0 - k else c i) * x pow i) = &0) <=>
    c 0 = k /\ (forall i. i IN 1..n ==> c i = &0)
    proof
      (0 <= n ==> (if 0 = 0 then c 0 - k else c 0) = &0) /\
      (forall i.
           ~(i = 0) ==> i <= n ==> (if i = 0 then c 0 - k else c i) = &0) <=>
      c 0 = k /\ (forall i. 1 <= i /\ i <= n ==> c i = &0) [sufficient3] by (SIMP_TAC [LE_0; REAL_SUB_0] THEN MESON_TAC [LE_1]);
      (forall i. i <= n ==> (if i = 0 then c 0 - k else c i) = &0) <=>
      c 0 = k /\ (forall i. 1 <= i /\ i <= n ==> c i = &0) [sufficient2] by GEN_REWRITE_TAC LAND_CONV
        [MESON [] `(!n. P n) <=> P 0 /\ (!n. ~(n = 0) ==> P n)`], sufficient3;
    qed by REWRITE_TAC [REAL_POLYFUN_EQ_0; IN_NUMSEG; LE_0], sufficient2;
  end;
qed by MATCH_MP_TAC EQ_TRANS, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A general notion of polynomial function.                                  *)
(* ------------------------------------------------------------------------- *)

let polynomial_function = new_definition
 `polynomial_function p <=> ?m c. !x. p x = sum(0..m) (\i. c i * x pow i)`;;

let POLYNOMIAL_FUNCTION_CONST = Miz3_inline.prove
 (`!c. polynomial_function (\x. c)`,
  ("@binding:iterate.ml:2969:4:POLYNOMIAL_FUNCTION_CONST:0", {miz|forall c. polynomial_function (\x. c)
proof
  let c be real;
  exists m c'. forall x. c = sum (0..m) (\i. c' i * x pow i) [sufficient] by (MAP_EVERY EXISTS_TAC [`0`; `(\i. c):num->real`] THEN REWRITE_TAC [SUM_SING_NUMSEG; real_pow; REAL_MUL_RID]);
qed by REWRITE_TAC [polynomial_function], sufficient;
|miz}));;

let POLYNOMIAL_FUNCTION_ID = Miz3_inline.prove
 (`polynomial_function (\x. x)`,
  ("@binding:iterate.ml:2975:4:POLYNOMIAL_FUNCTION_ID:0", {miz|polynomial_function (\x. x)
proof
  forall x.
      x = sum (0..SUC 0) (\i. (\i. if i = 1 then &1 else &0) i * x pow i) [sufficient2] by (REWRITE_TAC [SUM_CLAUSES_NUMSEG; LE_0; ARITH] THEN REAL_ARITH_TAC);
  exists m c. forall x. x = sum (0..m) (\i. c i * x pow i) [sufficient] by MAP_EVERY EXISTS_TAC
    [`SUC 0`; `\i. if i = 1 then &1 else &0`], sufficient2;
qed by REWRITE_TAC [polynomial_function], sufficient;
|miz}));;

let POLYNOMIAL_FUNCTION_I = Miz3_inline.prove
 (`polynomial_function I`,
  ("@binding:iterate.ml:2981:4:POLYNOMIAL_FUNCTION_I:0", {miz|polynomial_function I by REWRITE_TAC [I_DEF; POLYNOMIAL_FUNCTION_ID];
|miz}));;

let POLYNOMIAL_FUNCTION_ADD = Miz3_inline.prove
 (`!p q. polynomial_function p /\ polynomial_function q
         ==> polynomial_function (\x. p x + q x)`,
  ("@binding:iterate.ml:2985:4:POLYNOMIAL_FUNCTION_ADD:0", {miz|forall p q.
    polynomial_function p /\ polynomial_function q
    ==> polynomial_function (\x. p x + q x)
proof
  let p q be real->real;
  forall m c.
      (forall x. p x = sum (0..m) (\i. c i * x pow i))
      ==> (forall m c.
               (forall x. q x = sum (0..m) (\i. c i * x pow i))
               ==> (exists m c.
                        forall x.
                            p x + q x = sum (0..m) (\i. c i * x pow i))) [sufficient]
  proof
    now [sufficient2]
      let m be num;
      let a be num->real;
      thus (forall x. p x = sum (0..m) (\i. a i * x pow i))
      ==> (forall m c.
               (forall x. q x = sum (0..m) (\i. c i * x pow i))
               ==> (exists m c.
                        forall x. p x + q x = sum (0..m) (\i. c i * x pow i)))
      proof
        assume forall x. p x = sum (0..m) (\i. a i * x pow i) [hyp];
        now [sufficient3]
          let n be num;
          let b be num->real;
          thus (forall x. q x = sum (0..n) (\i. b i * x pow i))
          ==> (exists m c. forall x. p x + q x = sum (0..m) (\i. c i * x pow i))
          proof
            assume forall x. q x = sum (0..n) (\i. b i * x pow i) [hyp2];
            exists m' c.
                forall x.
                    sum (0..m) (\i. a i * x pow i) + sum (0..n) (\i. b i * x pow i) =
                    sum (0..m') (\i. c i * x pow i) [sufficient4]
            proof
              take MAX m n;
              take \i. (if i <= m then a i else &0) + (if i <= n then b i else &0);
              let x be real;
              sum (0..m) (\i. a i * x pow i) + sum (0..n) (\i. b i * x pow i) =
              sum (0..MAX m n) (\i. (if i <= m then a i else &0) * x pow i) +
              sum (0..MAX m n) (\i. (if i <= n then b i else &0) * x pow i) [sufficient5]
              proof
                sum (0..m) (\i. a i * x pow i) + sum (0..n) (\i. b i * x pow i) =
                sum (0..MAX m n) (\i. if i <= m then a i * x pow i else &0) +
                sum (0..MAX m n) (\i. if i <= n then b i * x pow i else &0) [sufficient6]
                proof
                  sum (0..m) (\i. a i * x pow i) + sum (0..n) (\i. b i * x pow i) =
                  sum {i | i IN 0..MAX m n /\ i <= m} (\i. a i * x pow i) +
                  sum {i | i IN 0..MAX m n /\ i <= n} (\i. b i * x pow i) [sufficient7]
                  proof
                    sum (0..m) (\i. a i * x pow i) =
                    sum {i | i IN 0..MAX m n /\ i <= m} (\i. a i * x pow i) [first]
                    proof
                      0..m = {i | i IN 0..MAX m n /\ i <= m} [first2] by (REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN ARITH_TAC), hyp, hyp2;
                      (\i. a i * x pow i) = (\i. a i * x pow i) [second] by REWRITE_TAC [];
                    qed by BINOP_TAC, hyp, hyp2, first2, second;
                    sum (0..n) (\i. b i * x pow i) =
                    sum {i | i IN 0..MAX m n /\ i <= n} (\i. b i * x pow i) [second2]
                    proof
                      0..n = {i | i IN 0..MAX m n /\ i <= n} [first3] by (REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN ARITH_TAC), hyp, hyp2;
                      (\i. b i * x pow i) = (\i. b i * x pow i) [second3] by REWRITE_TAC [];
                    qed by BINOP_TAC, hyp, hyp2, first3, second3;
                  qed by BINOP_TAC, hyp, hyp2, first, second2;
                qed by REWRITE_TAC [GSYM SUM_RESTRICT_SET], sufficient7;
              qed by REWRITE_TAC [COND_RAND; COND_RATOR; REAL_MUL_LZERO], sufficient6;
            qed by REWRITE_TAC [REAL_ADD_RDISTRIB; SUM_ADD_NUMSEG], sufficient5;
          qed by ASM_REWRITE_TAC [], hyp, hyp2, sufficient4;
        end;
      qed by MAP_EVERY X_GEN_TAC [`n:num`; `b:num->real`], hyp, sufficient3;
    end;
  qed by MAP_EVERY X_GEN_TAC [`m:num`; `a:num->real`], sufficient2;
qed by REWRITE_TAC [IMP_CONJ; polynomial_function; LEFT_IMP_EXISTS_THM], sufficient;
|miz}));;

let POLYNOMIAL_FUNCTION_LMUL = Miz3_inline.prove
 (`!p c. polynomial_function p ==> polynomial_function (\x. c * p x)`,
  ("@binding:iterate.ml:3000:4:POLYNOMIAL_FUNCTION_LMUL:0", {miz|forall p c. polynomial_function p ==> polynomial_function (\x. c * p x)
proof
  let p be real->real;
  let c be real;
  forall m c'.
      (forall x. p x = sum (0..m) (\i. c' i * x pow i))
      ==> (exists m c'.
               forall x. c * p x = sum (0..m) (\i. c' i * x pow i)) [sufficient]
  proof
    now [sufficient2]
      let n be num;
      let a be num->real;
      thus (forall x. p x = sum (0..n) (\i. a i * x pow i))
      ==> (exists m c'. forall x. c * p x = sum (0..m) (\i. c' i * x pow i))
      proof
        assume forall x. p x = sum (0..n) (\i. a i * x pow i) [hyp];
      qed by (MAP_EVERY EXISTS_TAC
        [`n:num`; `\i. c * (a:num->real) i`] THEN ASM_REWRITE_TAC [SUM_LMUL; GSYM REAL_MUL_ASSOC]), hyp;
    end;
  qed by MAP_EVERY X_GEN_TAC [`n:num`; `a:num->real`], sufficient2;
qed by REWRITE_TAC [IMP_CONJ; polynomial_function; LEFT_IMP_EXISTS_THM], sufficient;
|miz}));;

let POLYNOMIAL_FUNCTION_RMUL = Miz3_inline.prove
 (`!p c. polynomial_function p ==> polynomial_function (\x. p x * c)`,
  ("@binding:iterate.ml:3008:4:POLYNOMIAL_FUNCTION_RMUL:0", {miz|forall p c. polynomial_function p ==> polynomial_function (\x. p x * c) by (ONCE_REWRITE_TAC [REAL_MUL_SYM] THEN REWRITE_TAC [POLYNOMIAL_FUNCTION_LMUL]);
|miz}));;

let POLYNOMIAL_FUNCTION_NEG = Miz3_inline.prove
 (`!p. polynomial_function(\x. --(p x)) <=> polynomial_function p`,
  ("@binding:iterate.ml:3012:4:POLYNOMIAL_FUNCTION_NEG:0", {miz|forall p. polynomial_function (\x. --p x) <=> polynomial_function p
proof
  let p be real->real;
  polynomial_function (\x. --p x) ==> polynomial_function p [forward]
  proof
    polynomial_function (\x. -- &1 * (\x. --p x) x)
    ==> polynomial_function p [sufficient] by REWRITE_TAC [REAL_MUL_LNEG; REAL_MUL_LID; ETA_AX; REAL_NEG_NEG];
  qed by DISCH_THEN
    ((o) ((o) MP_TAC (SPEC `--(&1)`))
       (MATCH_MP POLYNOMIAL_FUNCTION_LMUL)), sufficient;
  polynomial_function p ==> polynomial_function (\x. --p x) [backward]
  proof
    polynomial_function (\x. -- &1 * p x)
    ==> polynomial_function (\x. --p x) [sufficient2] by REWRITE_TAC [REAL_MUL_LNEG; REAL_MUL_LID; ETA_AX; REAL_NEG_NEG];
  qed by DISCH_THEN
    ((o) ((o) MP_TAC (SPEC `--(&1)`))
       (MATCH_MP POLYNOMIAL_FUNCTION_LMUL)), sufficient2;
qed by EQ_TAC, forward, backward;
|miz}));;

let POLYNOMIAL_FUNCTION_SUB = Miz3_inline.prove
 (`!p q. polynomial_function p /\ polynomial_function q
         ==> polynomial_function (\x. p x - q x)`,
  ("@binding:iterate.ml:3018:4:POLYNOMIAL_FUNCTION_SUB:0", {miz|forall p q.
    polynomial_function p /\ polynomial_function q
    ==> polynomial_function (\x. p x - q x) by SIMP_TAC [real_sub; POLYNOMIAL_FUNCTION_NEG; POLYNOMIAL_FUNCTION_ADD];
|miz}));;

let POLYNOMIAL_FUNCTION_MUL = Miz3_inline.prove
 (`!p q. polynomial_function p /\ polynomial_function q
         ==> polynomial_function (\x. p x * q x)`,
  ("@binding:iterate.ml:3023:4:POLYNOMIAL_FUNCTION_MUL:0", {miz|!(p:real->real) (q:real->real).
    (polynomial_function:(real->real)->bool) (p:real->real) /\
    (polynomial_function:(real->real)->bool) (q:real->real)
    ==> (polynomial_function:(real->real)->bool)
        (\(x:real).
             (real_mul:real->real->real) ((p:real->real) (x:real))
             ((q:real->real) (x:real))) [1]
proof
  !(p:real->real).
      (polynomial_function:(real->real)->bool) (p:real->real)
      ==> (!(q:real->real).
               (polynomial_function:(real->real)->bool) (q:real->real)
               ==> (polynomial_function:(real->real)->bool)
                   (\(x:real).
                        (real_mul:real->real->real)
                        ((p:real->real) (x:real))
                        ((q:real->real) (x:real)))) [2]
  proof
    let p be real->real;
    (polynomial_function:(real->real)->bool) (p:real->real)
    ==> (!(q:real->real).
             (polynomial_function:(real->real)->bool) (q:real->real)
             ==> (polynomial_function:(real->real)->bool)
                 (\(x:real).
                      (real_mul:real->real->real)
                      ((p:real->real) (x:real))
                      ((q:real->real) (x:real)))) [3]
    proof
      assume (polynomial_function:(real->real)->bool) (p:real->real) [4];
      !(c:num->real).
          (polynomial_function:(real->real)->bool)
          (\(x:real).
               (real_mul:real->real->real) ((p:real->real) (x:real))
               ((sum:(num->bool)->(num->real)->real) (0..0)
               (\(i:num).
                    (real_mul:real->real->real) ((c:num->real) (i:num))
                    ((real_pow:real->num->real) (x:real) (i:num))))) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [SUM_SING_NUMSEG; real_pow; POLYNOMIAL_FUNCTION_RMUL]),4;
      !(m:num).
          (!(c:num->real).
               (polynomial_function:(real->real)->bool)
               (\(x:real).
                    (real_mul:real->real->real)
                    ((p:real->real) (x:real))
                    ((sum:(num->bool)->(num->real)->real) (0..(m:num))
                    (\(i:num).
                         (real_mul:real->real->real)
                         ((c:num->real) (i:num))
                         ((real_pow:real->num->real) (x:real) (i:num))))))
          ==> (!(c:num->real).
                   (polynomial_function:(real->real)->bool)
                   (\(x:real).
                        (real_mul:real->real->real)
                        ((p:real->real) (x:real))
                        ((sum:(num->bool)->(num->real)->real)
                         (0..(SUC:num->num) (m:num))
                        (\(i:num).
                             (real_mul:real->real->real)
                             ((c:num->real) (i:num))
                             ((real_pow:real->num->real) (x:real)
                             (i:num)))))) [6]
      proof
        let m be num;
        assume !(c:num->real).
                   (polynomial_function:(real->real)->bool)
                   (\(x:real).
                        (real_mul:real->real->real)
                        ((p:real->real) (x:real))
                        ((sum:(num->bool)->(num->real)->real)
                         (0..(m:num))
                        (\(i:num).
                             (real_mul:real->real->real)
                             ((c:num->real) (i:num))
                             ((real_pow:real->num->real) (x:real)
                             (i:num))))) [7];
        !(c:num->real).
            (polynomial_function:(real->real)->bool)
            (\(x:real).
                 (real_mul:real->real->real) ((p:real->real) (x:real))
                 ((sum:(num->bool)->(num->real)->real)
                  (0..(SUC:num->num) (m:num))
                 (\(i:num).
                      (real_mul:real->real->real)
                      ((c:num->real) (i:num))
                      ((real_pow:real->num->real) (x:real) (i:num))))) [8]
        proof
          let c be num->real;
          !(q:real->real).
              (\(x:real).
                   (real_mul:real->real->real)
                   ((p:real->real) (x:real))
                   ((sum:(num->bool)->(num->real)->real) (0..(m:num))
                   (\(i:num).
                        (real_mul:real->real->real)
                        ((c:num->real) ((i:num) + 1))
                        ((real_pow:real->num->real) (x:real) (i:num))))) =
              (q:real->real)
              ==> (polynomial_function:(real->real)->bool)
                  (\(x:real).
                       (real_mul:real->real->real)
                       ((p:real->real) (x:real))
                       ((sum:(num->bool)->(num->real)->real)
                        (0..(m:num))
                       (\(i:num).
                            (real_mul:real->real->real)
                            ((\(i:num). (c:num->real) ((i:num) + 1))
                            (i:num))
                            ((real_pow:real->num->real) (x:real)
                            (i:num)))))
              ==> (polynomial_function:(real->real)->bool)
                  (\(x:real).
                       (real_mul:real->real->real)
                       ((real_mul:real->real->real)
                        ((p:real->real) (x:real))
                       ((sum:(num->bool)->(num->real)->real)
                        (0..(m:num))
                       (\(i:num).
                            (real_mul:real->real->real)
                            ((c:num->real) ((i:num) + 1))
                            ((real_pow:real->num->real) (x:real)
                            (i:num)))))
                       (x:real)) [9]
          proof
            let q be real->real;
            assume (\(x:real).
                        (real_mul:real->real->real)
                        ((p:real->real) (x:real))
                        ((sum:(num->bool)->(num->real)->real)
                         (0..(m:num))
                        (\(i:num).
                             (real_mul:real->real->real)
                             ((c:num->real) ((i:num) + 1))
                             ((real_pow:real->num->real) (x:real)
                             (i:num))))) =
                   (q:real->real) [10];
            (!(x:real).
                 (real_mul:real->real->real) ((p:real->real) (x:real))
                 ((sum:(num->bool)->(num->real)->real) (0..(m:num))
                 (\(i:num).
                      (real_mul:real->real->real)
                      ((c:num->real) ((i:num) + 1))
                      ((real_pow:real->num->real) (x:real) (i:num)))) =
                 (q:real->real) (x:real))
            ==> (polynomial_function:(real->real)->bool)
                (\(x:real).
                     (real_mul:real->real->real)
                     ((p:real->real) (x:real))
                     ((sum:(num->bool)->(num->real)->real) (0..(m:num))
                     (\(i:num).
                          (real_mul:real->real->real)
                          ((\(i:num). (c:num->real) ((i:num) + 1))
                          (i:num))
                          ((real_pow:real->num->real) (x:real) (i:num)))))
            ==> (polynomial_function:(real->real)->bool)
                (\(x:real).
                     (real_mul:real->real->real)
                     ((real_mul:real->real->real)
                      ((p:real->real) (x:real))
                     ((sum:(num->bool)->(num->real)->real) (0..(m:num))
                     (\(i:num).
                          (real_mul:real->real->real)
                          ((c:num->real) ((i:num) + 1))
                          ((real_pow:real->num->real) (x:real) (i:num)))))
                     (x:real)) [11]
            proof
              assume !(x:real).
                         (real_mul:real->real->real)
                         ((p:real->real) (x:real))
                         ((sum:(num->bool)->(num->real)->real)
                          (0..(m:num))
                         (\(i:num).
                              (real_mul:real->real->real)
                              ((c:num->real) ((i:num) + 1))
                              ((real_pow:real->num->real) (x:real)
                              (i:num)))) =
                         (q:real->real) (x:real) [12];
              !(n:num) (a:num->real).
                  (!(x:real).
                       (q:real->real) (x:real) =
                       (sum:(num->bool)->(num->real)->real)
                       (0..(n:num))
                       (\(i:num).
                            (real_mul:real->real->real)
                            ((a:num->real) (i:num))
                            ((real_pow:real->num->real) (x:real)
                            (i:num))))
                  ==> (?(m:num) (c:num->real).
                           !(x:real).
                               (real_mul:real->real->real)
                               ((q:real->real) (x:real))
                               (x:real) =
                               (sum:(num->bool)->(num->real)->real)
                               (0..(m:num))
                               (\(i:num).
                                    (real_mul:real->real->real)
                                    ((c:num->real) (i:num))
                                    ((real_pow:real->num->real)
                                     (x:real)
                                    (i:num)))) [13]
              proof
                let n be num;
                let a be num->real;
                (!(x:real).
                     (q:real->real) (x:real) =
                     (sum:(num->bool)->(num->real)->real) (0..(n:num))
                     (\(i:num).
                          (real_mul:real->real->real)
                          ((a:num->real) (i:num))
                          ((real_pow:real->num->real) (x:real) (i:num))))
                ==> (?(m:num) (c:num->real).
                         !(x:real).
                             (real_mul:real->real->real)
                             ((q:real->real) (x:real))
                             (x:real) =
                             (sum:(num->bool)->(num->real)->real)
                             (0..(m:num))
                             (\(i:num).
                                  (real_mul:real->real->real)
                                  ((c:num->real) (i:num))
                                  ((real_pow:real->num->real) (x:real)
                                  (i:num)))) [14]
                proof
                  assume !(x:real).
                         (q:real->real) (x:real) =
                         (sum:(num->bool)->(num->real)->real)
                         (0..(n:num))
                         (\(i:num).
                              (real_mul:real->real->real)
                              ((a:num->real) (i:num))
                              ((real_pow:real->num->real) (x:real)
                              (i:num))) [15];
                  !(x:real).
                      (real_mul:real->real->real)
                      ((sum:(num->bool)->(num->real)->real)
                       (0..(n:num))
                      (\(i:num).
                           (real_mul:real->real->real)
                           ((a:num->real) (i:num))
                           ((real_pow:real->num->real) (x:real)
                           (i:num))))
                      (x:real) =
                      (real_add:real->real->real)
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)0)
                      ((real_pow:real->num->real) (x:real) 0))
                      ((real_mul:real->real->real)
                       ((sum:(num->bool)->(num->real)->real)
                        (0..(n:num))
                       (\(i:num).
                            (real_mul:real->real->real)
                            ((a:num->real) (i:num))
                            ((real_pow:real->num->real) (x:real)
                            (i:num))))
                      ((real_pow:real->num->real) (x:real) 1)) [16]
                    by MIZ3_HOL_CONTEXT [""; ""; ""] (REAL_ARITH_TAC),4,12,15;
                  !(x:real).
                      (real_mul:real->real->real)
                      ((sum:(num->bool)->(num->real)->real)
                       (0..(n:num))
                      (\(i:num).
                           (real_mul:real->real->real)
                           ((a:num->real) (i:num))
                           ((real_pow:real->num->real) (x:real)
                           (i:num))))
                      (x:real) =
                      (real_add:real->real->real)
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)0)
                      ((real_pow:real->num->real) (x:real) 0))
                      ((sum:(num->bool)->(num->real)->real)
                       (0..(n:num))
                      (\(i:num).
                           (real_mul:real->real->real)
                           ((a:num->real) (i:num))
                           ((real_pow:real->num->real) (x:real)
                           ((i:num) + 1)))) [17]
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_POW_ADD; REAL_MUL_ASSOC; SUM_RMUL]),4,12,15,16;
                  !(x:real).
                      (real_mul:real->real->real)
                      ((q:real->real) (x:real))
                      (x:real) =
                      (real_add:real->real->real)
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)0)
                      ((real_pow:real->num->real) (x:real) 0))
                      ((sum:(num->bool)->(num->real)->real)
                       (0 + 1..(n:num) + 1)
                      (\(i:num).
                           (real_mul:real->real->real)
                           (if (i:num) = 0
                            then (real_of_num:num->real)0
                            else (a:num->real) ((i:num) - 1))
                           ((real_pow:real->num->real) (x:real)
                           (i:num)))) [18]
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC
  [SPEC (parse_term "1") SUM_OFFSET; ADD_EQ_0; ARITH_EQ; ADD_SUB]),4,12,15,17;
                  !(x:real).
                      (real_mul:real->real->real)
                      ((q:real->real) (x:real))
                      (x:real) =
                      (sum:(num->bool)->(num->real)->real)
                      (0..(n:num) + 1)
                      (\(i:num).
                           (real_mul:real->real->real)
                           ((\(i:num).
                                 if (i:num) = 0
                                 then (real_of_num:num->real)0
                                 else (a:num->real) ((i:num) - 1))
                           (i:num))
                           ((real_pow:real->num->real) (x:real)
                           (i:num))) [19]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [SUM_CLAUSES_LEFT; LE_0])),4,12,15,18;
                  ?(c:num->real).
                      !(x:real).
                          (real_mul:real->real->real)
                          ((q:real->real) (x:real))
                          (x:real) =
                          (sum:(num->bool)->(num->real)->real)
                          (0..(n:num) + 1)
                          (\(i:num).
                               (real_mul:real->real->real)
                               ((c:num->real) (i:num))
                               ((real_pow:real->num->real) (x:real)
                               (i:num))) [20]
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "\\i. if i = 0 then &0 else (a:num->real)(i - 1)")),4,12,15,19;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "n + 1")),4,12,15,20;
              qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),4,12,14;
              !(m:num) (c:num->real).
                  (!(x:real).
                       (q:real->real) (x:real) =
                       (sum:(num->bool)->(num->real)->real)
                       (0..(m:num))
                       (\(i:num).
                            (real_mul:real->real->real)
                            ((c:num->real) (i:num))
                            ((real_pow:real->num->real) (x:real)
                            (i:num))))
                  ==> (?(m:num) (c:num->real).
                           !(x:real).
                               (real_mul:real->real->real)
                               ((q:real->real) (x:real))
                               (x:real) =
                               (sum:(num->bool)->(num->real)->real)
                               (0..(m:num))
                               (\(i:num).
                                    (real_mul:real->real->real)
                                    ((c:num->real) (i:num))
                                    ((real_pow:real->num->real)
                                     (x:real)
                                    (i:num)))) [21]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "n:num"; parse_term "a:num->real"]),4,12,13;
              (polynomial_function:(real->real)->bool)
              (\(x:real). (q:real->real) (x:real))
              ==> (polynomial_function:(real->real)->bool)
                  (\(x:real).
                       (real_mul:real->real->real)
                       ((q:real->real) (x:real))
                       (x:real)) [22]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [polynomial_function; LEFT_IMP_EXISTS_THM]),4,12,21;
            qed
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [])),4,12,22;
          qed
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [FUN_EQ_THM]))),4,10,11;
          (polynomial_function:(real->real)->bool)
          (\(x:real).
               (real_mul:real->real->real) ((p:real->real) (x:real))
               ((sum:(num->bool)->(num->real)->real) (0..(m:num))
               (\(i:num).
                    (real_mul:real->real->real)
                    ((\(i:num). (c:num->real) ((i:num) + 1)) (i:num))
                    ((real_pow:real->num->real) (x:real) (i:num)))))
          ==> (polynomial_function:(real->real)->bool)
              (\(x:real).
                   (real_mul:real->real->real)
                   ((real_mul:real->real->real)
                    ((p:real->real) (x:real))
                   ((sum:(num->bool)->(num->real)->real) (0..(m:num))
                   (\(i:num).
                        (real_mul:real->real->real)
                        ((c:num->real) ((i:num) + 1))
                        ((real_pow:real->num->real) (x:real) (i:num)))))
                   (x:real)) [23]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (ABBREV_TAC
  (parse_term "q = \\x. p x * sum (0..m) (\\i. c (i + 1) * x pow i)"))),4,9;
          (polynomial_function:(real->real)->bool)
          (\(x:real).
               (real_mul:real->real->real)
               ((real_mul:real->real->real) ((p:real->real) (x:real))
               ((sum:(num->bool)->(num->real)->real) (0..(m:num))
               (\(i:num).
                    (real_mul:real->real->real)
                    ((c:num->real) ((i:num) + 1))
                    ((real_pow:real->num->real) (x:real) (i:num)))))
               (x:real)) [24]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "\\i. (c:num->real)(i + 1)")))),4,7,23;
          (polynomial_function:(real->real)->bool)
          (\(x:real).
               (real_mul:real->real->real) ((p:real->real) (x:real))
               ((sum:(num->bool)->(num->real)->real) (0..(m:num))
               (\(i:num).
                    (real_mul:real->real->real)
                    ((c:num->real) ((i:num) + 1))
                    ((real_pow:real->num->real) (x:real) ((i:num) + 1))))) [25]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_POW_ADD; REAL_POW_1; REAL_MUL_ASSOC; SUM_RMUL]),4,7,24;
          (polynomial_function:(real->real)->bool)
          (\(x:real).
               (real_mul:real->real->real) ((p:real->real) (x:real))
               ((sum:(num->bool)->(num->real)->real)
                (0 + 1..(m:num) + 1)
               (\(i:num).
                    (real_mul:real->real->real) ((c:num->real) (i:num))
                    ((real_pow:real->num->real) (x:real) (i:num))))) [26]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SPEC (parse_term "1") SUM_OFFSET]),4,7,25;
          (polynomial_function:(real->real)->bool)
          (\(x:real).
               (real_mul:real->real->real) ((p:real->real) (x:real))
               ((real_mul:real->real->real) ((c:num->real) 0)
               ((real_of_num:num->real)1))) /\
          (polynomial_function:(real->real)->bool)
          (\(x:real).
               (real_mul:real->real->real) ((p:real->real) (x:real))
               ((sum:(num->bool)->(num->real)->real)
                (0 + 1..(m:num) + 1)
               (\(i:num).
                    (real_mul:real->real->real) ((c:num->real) (i:num))
                    ((real_pow:real->num->real) (x:real) (i:num))))) [27]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [POLYNOMIAL_FUNCTION_RMUL]),4,7,26;
          (polynomial_function:(real->real)->bool)
          (\(x:real).
               (real_add:real->real->real)
               ((real_mul:real->real->real) ((p:real->real) (x:real))
               ((real_mul:real->real->real) ((c:num->real) 0)
               ((real_of_num:num->real)1)))
               ((real_mul:real->real->real) ((p:real->real) (x:real))
               ((sum:(num->bool)->(num->real)->real)
                (0 + 1..(m:num) + 1)
               (\(i:num).
                    (real_mul:real->real->real) ((c:num->real) (i:num))
                    ((real_pow:real->num->real) (x:real) (i:num)))))) [28]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC POLYNOMIAL_FUNCTION_ADD),4,7,27;
          (polynomial_function:(real->real)->bool)
          (\(x:real).
               (real_mul:real->real->real) ((p:real->real) (x:real))
               ((real_add:real->real->real)
                ((real_mul:real->real->real) ((c:num->real) 0)
                ((real_pow:real->num->real) (x:real) 0))
               ((sum:(num->bool)->(num->real)->real)
                (0 + 1..(m:num) + 1)
               (\(i:num).
                    (real_mul:real->real->real) ((c:num->real) (i:num))
                    ((real_pow:real->num->real) (x:real) (i:num)))))) [29]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_ADD_LDISTRIB; real_pow]),4,7,28;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [SUM_CLAUSES_LEFT; LE_0; ADD1]),4,7,29;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [SUM_SING_NUMSEG; real_pow; POLYNOMIAL_FUNCTION_RMUL]),4,7,8;
      !(m:num) (c:num->real).
          (polynomial_function:(real->real)->bool)
          (\(x:real).
               (real_mul:real->real->real) ((p:real->real) (x:real))
               ((sum:(num->bool)->(num->real)->real) (0..(m:num))
               (\(i:num).
                    (real_mul:real->real->real) ((c:num->real) (i:num))
                    ((real_pow:real->num->real) (x:real) (i:num))))) [30]
        by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),4,5,6;
      !(m:num) (c:num->real) (q:real->real).
          (q:real->real) =
          (\(x:real).
               (sum:(num->bool)->(num->real)->real) (0..(m:num))
               (\(i:num).
                    (real_mul:real->real->real) ((c:num->real) (i:num))
                    ((real_pow:real->num->real) (x:real) (i:num))))
          ==> (polynomial_function:(real->real)->bool)
              (\(x:real).
                   (real_mul:real->real->real)
                   ((p:real->real) (x:real))
                   ((sum:(num->bool)->(num->real)->real) (0..(m:num))
                   (\(i:num).
                        (real_mul:real->real->real)
                        ((c:num->real) (i:num))
                        ((real_pow:real->num->real) (x:real) (i:num))))) [31]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LEFT_FORALL_IMP_THM; EXISTS_REFL]),4,30;
      !(m:num) (c:num->real) (q:real->real).
          (!(x:real).
               (q:real->real) (x:real) =
               (sum:(num->bool)->(num->real)->real) (0..(m:num))
               (\(i:num).
                    (real_mul:real->real->real) ((c:num->real) (i:num))
                    ((real_pow:real->num->real) (x:real) (i:num))))
          ==> (polynomial_function:(real->real)->bool)
              (\(x:real).
                   (real_mul:real->real->real)
                   ((p:real->real) (x:real))
                   ((sum:(num->bool)->(num->real)->real) (0..(m:num))
                   (\(i:num).
                        (real_mul:real->real->real)
                        ((c:num->real) (i:num))
                        ((real_pow:real->num->real) (x:real) (i:num))))) [32]
        by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [GSYM FUN_EQ_THM]),4,31;
      !(q:real->real) (m:num) (c:num->real).
          (!(x:real).
               (q:real->real) (x:real) =
               (sum:(num->bool)->(num->real)->real) (0..(m:num))
               (\(i:num).
                    (real_mul:real->real->real) ((c:num->real) (i:num))
                    ((real_pow:real->num->real) (x:real) (i:num))))
          ==> (polynomial_function:(real->real)->bool)
              (\(x:real).
                   (real_mul:real->real->real)
                   ((p:real->real) (x:real))
                   ((sum:(num->bool)->(num->real)->real) (0..(m:num))
                   (\(i:num).
                        (real_mul:real->real->real)
                        ((c:num->real) (i:num))
                        ((real_pow:real->num->real) (x:real) (i:num))))) [33]
        by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC
  [MESON [] (parse_term "(!q m c. P q m c) <=> (!m c q. P q m c)")]),4,32;
      !(q:real->real).
          (?(m:num) (c:num->real).
               !(x:real).
                   (q:real->real) (x:real) =
                   (sum:(num->bool)->(num->real)->real) (0..(m:num))
                   (\(i:num).
                        (real_mul:real->real->real)
                        ((c:num->real) (i:num))
                        ((real_pow:real->num->real) (x:real) (i:num))))
          ==> (polynomial_function:(real->real)->bool)
              (\(x:real).
                   (real_mul:real->real->real)
                   ((p:real->real) (x:real))
                   ((q:real->real) (x:real))) [34]
        by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [LEFT_IMP_EXISTS_THM]),4,33;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC ((o) BINDER_CONV LAND_CONV) [polynomial_function]),4,34;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),2;
|miz}));;

let POLYNOMIAL_FUNCTION_SUM = Miz3_inline.prove
 (`!s:A->bool p.
        FINITE s /\ (!i. i IN s ==> polynomial_function(\x. p x i))
        ==> polynomial_function (\x. sum s (p x))`,
  ("@binding:iterate.ml:3052:4:POLYNOMIAL_FUNCTION_SUM:0", {miz|!(s:A->bool) p. (FINITE s /\ (forall i. i IN s ==> polynomial_function (\x. p x i))
==> polynomial_function (\x. sum s (p x)))
proof
  (forall p.
       (forall (i :A).
            (i :A) IN {} ==> polynomial_function (\x. p x (i :A)))
       ==> polynomial_function (\x. sum {} (p x))) /\
  (forall x s.
       (forall p.
            (forall (i :A).
                 (i :A) IN s ==> polynomial_function (\x. p x (i :A)))
            ==> polynomial_function (\x. sum s (p x))) /\
       ~(x IN s) /\
       FINITE s
       ==> (forall p.
                (forall (i :A).
                     (i :A) IN x INSERT s
                     ==> polynomial_function (\x. p x (i :A)))
                ==> polynomial_function (\x'. sum (x INSERT s) (p x')))) [sufficient2] by SIMP_TAC [SUM_CLAUSES; POLYNOMIAL_FUNCTION_CONST; FORALL_IN_INSERT; POLYNOMIAL_FUNCTION_ADD];
  forall (s :A->bool).
      FINITE (s :A->bool)
      ==> (forall p.
               (forall i.
                    i IN (s :A->bool) ==> polynomial_function (\x. p x i))
               ==> polynomial_function (\x. sum (s :A->bool) (p x))) [sufficient] by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let POLYNOMIAL_FUNCTION_POW = Miz3_inline.prove
 (`!p n. polynomial_function p ==> polynomial_function (\x. p x pow n)`,
  ("@binding:iterate.ml:3061:4:POLYNOMIAL_FUNCTION_POW:0", {miz|forall p n.
    polynomial_function p ==> polynomial_function (\x. p x pow n)
proof
  forall p.
      polynomial_function p
      ==> (forall n. polynomial_function (\x. p x pow n)) [sufficient]
  proof
    let p be real->real;
    assume polynomial_function p [hyp];
    polynomial_function (\x. p x pow 0) [base] by ASM_SIMP_TAC [real_pow; POLYNOMIAL_FUNCTION_CONST; POLYNOMIAL_FUNCTION_MUL];
    now [step]
      let n be num;
      assume polynomial_function (\x. p x pow n) [hyp2];
      thus polynomial_function (\x. p x pow SUC n) by ASM_SIMP_TAC [real_pow; POLYNOMIAL_FUNCTION_CONST; POLYNOMIAL_FUNCTION_MUL], hyp, hyp2;
    end;
  qed by INDUCT_TAC, base, step;
qed by REWRITE_TAC [RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let POLYNOMIAL_FUNCTION_INDUCT = Miz3_inline.prove
 (`!P. P (\x. x) /\ (!c. P (\x. c)) /\
      (!p q. P p /\ P q ==> P (\x. p x + q x)) /\
      (!p q. P p /\ P q ==> P (\x. p x * q x))
      ==> !p. polynomial_function p ==> P p`,
  ("@binding:iterate.ml:3067:4:POLYNOMIAL_FUNCTION_INDUCT:0", {miz|!P. (P (\x. x) /\
(forall c. P (\x. c)) /\
(forall p q. P p /\ P q ==> P (\x. p x + q x)) /\
(forall p q. P p /\ P q ==> P (\x. p x * q x))
==> (forall p. polynomial_function p ==> P p))
proof
  let P be (real->real)->bool;
  assume P (\x. x) /\
  (forall c. P (\x. c)) /\
  (forall p q. P p /\ P q ==> P (\x. p x + q x)) /\
  (forall p q. P p /\ P q ==> P (\x. p x * q x)) [hyp];
  P (\x. x) [part] by MESON_TAC, hyp;
  forall c. P (\x. c) [part2] by MESON_TAC, hyp;
  forall p q. P p /\ P q ==> P (\x. p x + q x) [part3] by MESON_TAC, hyp;
  forall p q. P p /\ P q ==> P (\x. p x * q x) [part4] by MESON_TAC, hyp;
  forall p m c. (forall x. p x = sum (0..m) (\i. c i * x pow i)) ==> P p [sufficient]
  proof
    forall m c p. (forall x. p x = sum (0..m) (\i. c i * x pow i)) ==> P p [sufficient2]
    proof
      forall m c p. p = (\x. sum (0..m) (\i. c i * x pow i)) ==> P p [sufficient3]
      proof
        forall m c. P (\x. sum (0..m) (\i. c i * x pow i)) [sufficient4]
        proof
          forall c. P (\x. sum (0..0) (\i. c i * x pow i)) [base] by ASM_REWRITE_TAC [SUM_SING_NUMSEG; real_pow], part2;
          now [step]
            let m be num;
            assume forall c. P (\x. sum (0..m) (\i. c i * x pow i)) [hyp2];
            thus forall c. P (\x. sum (0..SUC m) (\i. c i * x pow i))
            proof
              let c be num->real;
              P (\x. sum (0..m) (\i. c (i + 1) * x pow (i + 1))) [sufficient8] by (REWRITE_TAC [REAL_POW_ADD; REAL_POW_1; REAL_MUL_ASSOC; SUM_RMUL] THEN ASM_SIMP_TAC []), part, part2, part3, part4, hyp2;
              P (\x. sum (0 + 1..m + 1) (\i. c i * x pow i)) [sufficient7] by REWRITE_TAC [SUM_OFFSET], sufficient8;
              P (\x. c 0 * x pow 0) /\ P (\x. sum (0 + 1..m + 1) (\i. c i * x pow i)) [sufficient6] by ASM_REWRITE_TAC [real_pow], part, part2, part3, part4, hyp2, sufficient7;
              P (\x. c 0 * x pow 0 + sum (0 + 1..m + 1) (\i. c i * x pow i)) [sufficient5] by FIRST_ASSUM MATCH_MP_TAC, part, part2, part3, part4, hyp2, sufficient6;
            qed by SIMP_TAC [SUM_CLAUSES_LEFT; ADD1; LE_0], part, part2, part3, part4, hyp2, sufficient5;
          end;
        qed by INDUCT_TAC, base, step;
      qed by SIMP_TAC [LEFT_FORALL_IMP_THM; EXISTS_REFL], part, part2, part3, part4, sufficient4;
    qed by ONCE_REWRITE_TAC [GSYM FUN_EQ_THM], sufficient3;
  qed by ONCE_REWRITE_TAC
    [MESON [] `(!q m c. P q m c) <=> (!m c q. P q m c)`], sufficient2;
qed by REWRITE_TAC [polynomial_function; LEFT_IMP_EXISTS_THM], sufficient;
|miz}));;

let POLYNOMIAL_FUNCTION_o = Miz3_inline.prove
 (`!p q. polynomial_function p /\ polynomial_function q
         ==> polynomial_function (p o q)`,
  ("@binding:iterate.ml:3084:4:POLYNOMIAL_FUNCTION_o:0", {miz|forall p q.
    polynomial_function p /\ polynomial_function q
    ==> polynomial_function (p o q)
proof
  forall q p.
      polynomial_function p /\ polynomial_function q
      ==> polynomial_function (p o q) [sufficient]
  proof
    forall q.
        polynomial_function q
        ==> (forall p.
                 polynomial_function p ==> polynomial_function (p o q)) [sufficient2]
    proof
      let q be real->real;
      assume polynomial_function q [hyp];
      polynomial_function ((\x. x) o q) /\
      (forall c. polynomial_function ((\x. c) o q)) /\
      (forall p q'.
           polynomial_function (p o q) /\ polynomial_function (q' o q)
           ==> polynomial_function ((\x. p x + q' x) o q)) /\
      (forall p q'.
           polynomial_function (p o q) /\ polynomial_function (q' o q)
           ==> polynomial_function ((\x. p x * q' x) o q)) [sufficient3] by (SIMP_TAC [o_DEF; POLYNOMIAL_FUNCTION_ADD; POLYNOMIAL_FUNCTION_MUL] THEN ASM_REWRITE_TAC [ETA_AX; POLYNOMIAL_FUNCTION_CONST]), hyp;
    qed by MATCH_MP_TAC POLYNOMIAL_FUNCTION_INDUCT, sufficient3;
  qed by REWRITE_TAC [IMP_CONJ_ALT; RIGHT_FORALL_IMP_THM], sufficient2;
qed by ONCE_REWRITE_TAC [SWAP_FORALL_THM], sufficient;
|miz}));;

let POLYNOMIAL_FUNCTION_FINITE_ROOTS = Miz3_inline.prove
 (`!p a. polynomial_function p
         ==> (FINITE {x | p x = a} <=> ~(!x. p x = a))`,
  ("@binding:iterate.ml:3093:4:POLYNOMIAL_FUNCTION_FINITE_ROOTS:0", {miz|forall p a.
    polynomial_function p
    ==> (FINITE {x | p x = a} <=> ~(forall x. p x = a))
proof
  forall p a.
      polynomial_function p
      ==> (FINITE {x | p x - a = &0} <=> ~(forall x. p x - a = &0)) [sufficient]
  proof
    forall p.
        polynomial_function p
        ==> (FINITE {x | p x = &0} <=> ~(forall x. p x = &0)) [sufficient2]
    proof
      let p be real->real;
      (exists m c. forall x. p x = sum (0..m) (\i. c i * x pow i))
      ==> (FINITE {x | p x = &0} <=> ~(forall x. p x = &0)) [sufficient3]
      proof
        assume exists m c. forall x. p x = sum (0..m) (\i. c i * x pow i) [given];
        consider m c such that forall x. p x = sum (0..m) (\i. c i * x pow i) [given_fact] by MESON_TAC, given;
        FINITE {x | p x = &0} ==> ~(forall x. p x = &0) [forward] by (ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM] THEN SIMP_TAC [UNIV_GSPEC; GSYM INFINITE; real_INFINITE]), given_fact;
        ~(forall x. p x = &0) ==> FINITE {x | p x = &0} [backward]
        proof
          ~(exists i. i IN 0..m /\ ~(c i = &0))
          ==> (forall x. sum (0..m) (\i. c i * x pow i) = &0) [sufficient5] by (SIMP_TAC [NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`] THEN REWRITE_TAC [REAL_MUL_LZERO; SUM_0]), given_fact;
          ~FINITE {x | p x = &0} ==> ~ ~(forall x. p x = &0) [sufficient4] by ASM_REWRITE_TAC [REAL_POLYFUN_FINITE_ROOTS], given_fact, sufficient5;
        qed by ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM], sufficient4;
      qed by EQ_TAC, forward, backward;
    qed by REWRITE_TAC [polynomial_function], sufficient3;
  qed by SUBGOAL_THEN
    `!p. polynomial_function p ==> (FINITE {x | p x = &0} <=> ~(!x. p x = &0))`
    (fun th ->
       SIMP_TAC [th; POLYNOMIAL_FUNCTION_SUB; POLYNOMIAL_FUNCTION_CONST]), sufficient2;
qed by ONCE_REWRITE_TAC [GSYM REAL_SUB_0], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Make natural numbers the default again.                                   *)
(* ------------------------------------------------------------------------- *)

prioritize_num();;

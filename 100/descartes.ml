(* ========================================================================= *)
(* Rob Arthan's "Descartes's Rule of Signs by an Easy Induction".            *)
(* ========================================================================= *)

needs "Multivariate/realanalysis.ml";;

(* ------------------------------------------------------------------------- *)
(* A couple of handy lemmas.                                                 *)
(* ------------------------------------------------------------------------- *)

let OPPOSITE_SIGNS = Miz3_inline.prove
 (`!a b:real. a * b < &0 <=> &0 < a /\ b < &0 \/ a < &0 /\ &0 < b`,
  ("@binding:100/descartes.ml:11:4:OPPOSITE_SIGNS:0", {miz|forall a b. a * b < &0 <=> &0 < a /\ b < &0 \/ a < &0 /\ &0 < b by (REWRITE_TAC
  [REAL_ARITH `a * b < &0 <=> &0 < a * --b`; REAL_MUL_POS_LT] THEN REAL_ARITH_TAC);
|miz}));;

let VARIATION_SET_FINITE = Miz3_inline.prove
 (`FINITE s ==> FINITE {p,q | p IN s /\ q IN s /\ P p q}`,
  ("@binding:100/descartes.ml:16:4:VARIATION_SET_FINITE:0", {miz|parameter s be ?1827682->bool;
parameter P be ?1827682->?1827682->bool;
FINITE s ==> FINITE {p,q | p IN s /\ q IN s /\ P p q}
proof
  FINITE s ==> FINITE {p,q | p IN s /\ q IN {q | q IN s /\ P p q}} [sufficient] by SIMP_TAC [FINITE_PRODUCT_DEPENDENT; FINITE_RESTRICT];
qed by REWRITE_TAC
  [SET_RULE
     `{p,q | p IN s /\ q IN t /\ R p q} =
    {p,q | p IN s /\ q IN {q | q IN t /\ R p q}}`], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Variation in a sequence of coefficients.                                  *)
(* ------------------------------------------------------------------------- *)

let variation = new_definition
 `variation s (a:num->real) =
     CARD {(p,q) | p IN s /\ q IN s /\ p < q /\
                   a(p) * a(q) < &0 /\
                   !i. i IN s /\ p < i /\ i < q ==> a(i) = &0 }`;;

let VARIATION_EQ = Miz3_inline.prove
 (`!a b s. (!i. i IN s ==> a i = b i) ==> variation s a = variation s b`,
  ("@binding:100/descartes.ml:33:4:VARIATION_EQ:0", {miz|forall a b s.
    (forall i. i IN s ==> a i = b i) ==> variation s a = variation s b
proof
  let a b be num->real;
  let s be num->bool;
  assume forall i. i IN s ==> a i = b i [hyp];
  {p,q | p IN s /\
         q IN s /\
         p < q /\
         a p * a q < &0 /\
         (forall i. i IN s /\ p < i /\ i < q ==> a i = &0)} =
  {p,q | p IN s /\
         q IN s /\
         p < q /\
         b p * b q < &0 /\
         (forall i. i IN s /\ p < i /\ i < q ==> b i = &0)} [sufficient2] by (REWRITE_TAC [EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN ASM_MESON_TAC []), hyp;
  CARD
  {p,q | p IN s /\
         q IN s /\
         p < q /\
         a p * a q < &0 /\
         (forall i. i IN s /\ p < i /\ i < q ==> a i = &0)} =
  CARD
  {p,q | p IN s /\
         q IN s /\
         p < q /\
         b p * b q < &0 /\
         (forall i. i IN s /\ p < i /\ i < q ==> b i = &0)} [sufficient] by AP_TERM_TAC, sufficient2;
qed by REWRITE_TAC [variation], sufficient;
|miz}));;

let VARIATION_SUBSET = Miz3_inline.prove
 (`!a s t. t SUBSET s /\ (!i. i IN (s DIFF t) ==> a i = &0)
           ==> variation s a = variation t a`,
  ("@binding:100/descartes.ml:39:4:VARIATION_SUBSET:0", {miz|forall a s t.
    t SUBSET s /\ (forall i. i IN s DIFF t ==> a i = &0)
    ==> variation s a = variation t a
proof
  forall a s t.
      (forall x. x IN t ==> x IN s) /\
      (forall i. i IN s /\ ~(i IN t) ==> a i = &0)
      ==> variation s a = variation t a [sufficient]
  proof
    let a be num->real;
    let s t be num->bool;
    assume (forall x. x IN t ==> x IN s) /\
    (forall i. i IN s /\ ~(i IN t) ==> a i = &0) [hyp];
    {p,q | p IN s /\
           q IN s /\
           p < q /\
           a p * a q < &0 /\
           (forall i. i IN s /\ p < i /\ i < q ==> a i = &0)} =
    {p,q | p IN t /\
           q IN t /\
           p < q /\
           a p * a q < &0 /\
           (forall i. i IN t /\ p < i /\ i < q ==> a i = &0)} [sufficient3] by (REWRITE_TAC [EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN ASM_MESON_TAC [REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_LT_REFL]), hyp;
    CARD
    {p,q | p IN s /\
           q IN s /\
           p < q /\
           a p * a q < &0 /\
           (forall i. i IN s /\ p < i /\ i < q ==> a i = &0)} =
    CARD
    {p,q | p IN t /\
           q IN t /\
           p < q /\
           a p * a q < &0 /\
           (forall i. i IN t /\ p < i /\ i < q ==> a i = &0)} [sufficient2] by AP_TERM_TAC, sufficient3;
  qed by REWRITE_TAC [variation], sufficient2;
qed by REWRITE_TAC [IN_DIFF; SUBSET], sufficient;
|miz}));;

let VARIATION_SPLIT = Miz3_inline.prove
 (`!a s n.
        FINITE s /\ n IN s /\ ~(a n = &0)
        ==> variation s a = variation {i | i IN s /\ i <= n} a +
                            variation {i | i IN s /\ n <= i} a`,
  ("@binding:100/descartes.ml:47:4:VARIATION_SPLIT:0", {miz|!(a:num->real) (s:num->bool) (n:num).
    (FINITE:(num->bool)->bool) (s:num->bool) /\
    (n:num) IN (s:num->bool) /\
    ~((a:num->real) (n:num) = (real_of_num:num->real)0)
    ==> (variation:(num->bool)->(num->real)->num) (s:num->bool)
        (a:num->real) =
        (variation:(num->bool)->(num->real)->num)
        {(i:num) | (i:num) IN (s:num->bool) /\ (i:num) <= (n:num)}
        (a:num->real) +
        (variation:(num->bool)->(num->real)->num)
        {(i:num) | (i:num) IN (s:num->bool) /\ (n:num) <= (i:num)}
        (a:num->real) [1]
proof
  !(s:num->bool) (n:num) (a:num->real).
      ~((a:num->real) (n:num) = (real_of_num:num->real)0)
      ==> (n:num) IN (s:num->bool)
      ==> (FINITE:(num->bool)->bool) (s:num->bool)
      ==> (CARD:(num#num->bool)->num)
          {(p:num),(q:num) | (p:num) IN (s:num->bool) /\
                             (q:num) IN (s:num->bool) /\
                             (p:num) < (q:num) /\
                             (real_lt:real->real->bool)
                             ((real_mul:real->real->real)
                              ((a:num->real) (p:num))
                             ((a:num->real) (q:num)))
                             ((real_of_num:num->real)0) /\
                             (!(i:num).
                                  (i:num) IN (s:num->bool) /\
                                  (p:num) < (i:num) /\
                                  (i:num) < (q:num)
                                  ==> (a:num->real) (i:num) =
                                      (real_of_num:num->real)0)} =
          (CARD:(num#num->bool)->num)
          {(p:num),(q:num) | (p:num) IN
                             {(i:num) | (i:num) IN (s:num->bool) /\
                                        (i:num) <= (n:num)} /\
                             (q:num) IN
                             {(i:num) | (i:num) IN (s:num->bool) /\
                                        (i:num) <= (n:num)} /\
                             (p:num) < (q:num) /\
                             (real_lt:real->real->bool)
                             ((real_mul:real->real->real)
                              ((a:num->real) (p:num))
                             ((a:num->real) (q:num)))
                             ((real_of_num:num->real)0) /\
                             (!(i:num).
                                  (i:num) IN
                                  {(i:num) | (i:num) IN (s:num->bool) /\
                                             (i:num) <= (n:num)} /\
                                  (p:num) < (i:num) /\
                                  (i:num) < (q:num)
                                  ==> (a:num->real) (i:num) =
                                      (real_of_num:num->real)0)} +
          (CARD:(num#num->bool)->num)
          {(p:num),(q:num) | (p:num) IN
                             {(i:num) | (i:num) IN (s:num->bool) /\
                                        (n:num) <= (i:num)} /\
                             (q:num) IN
                             {(i:num) | (i:num) IN (s:num->bool) /\
                                        (n:num) <= (i:num)} /\
                             (p:num) < (q:num) /\
                             (real_lt:real->real->bool)
                             ((real_mul:real->real->real)
                              ((a:num->real) (p:num))
                             ((a:num->real) (q:num)))
                             ((real_of_num:num->real)0) /\
                             (!(i:num).
                                  (i:num) IN
                                  {(i:num) | (i:num) IN (s:num->bool) /\
                                             (n:num) <= (i:num)} /\
                                  (p:num) < (i:num) /\
                                  (i:num) < (q:num)
                                  ==> (a:num->real) (i:num) =
                                      (real_of_num:num->real)0)} [2]
  proof
    let s be num->bool;
    let n be num;
    let a be num->real;
    assume ~((a:num->real) (n:num) = (real_of_num:num->real)0) [3];
    assume (n:num) IN (s:num->bool) [4];
    assume (FINITE:(num->bool)->bool) (s:num->bool) [5];
    !(p1:num) (p2:num).
    ~((((p1:num) IN (s:num->bool) /\ (p1:num) <= (n:num)) /\
    ((p2:num) IN (s:num->bool) /\ (p2:num) <= (n:num)) /\
    (p1:num) < (p2:num) /\
    (real_lt:real->real->bool)
    ((real_mul:real->real->real) ((a:num->real) (p1:num))
    ((a:num->real) (p2:num)))
    ((real_of_num:num->real)0) /\
    (!(i:num).
      ((i:num) IN (s:num->bool) /\ (i:num) <= (n:num)) /\
      (p1:num) < (i:num) /\
      (i:num) < (p2:num)
      ==> (a:num->real) (i:num) = (real_of_num:num->real)0)) /\
    ((p1:num) IN (s:num->bool) /\ (n:num) <= (p1:num)) /\
    ((p2:num) IN (s:num->bool) /\ (n:num) <= (p2:num)) /\
    (p1:num) < (p2:num) /\
    (real_lt:real->real->bool)
    ((real_mul:real->real->real) ((a:num->real) (p1:num))
    ((a:num->real) (p2:num)))
    ((real_of_num:num->real)0) /\
    (!(i:num).
     ((i:num) IN (s:num->bool) /\ (n:num) <= (i:num)) /\
     (p1:num) < (i:num) /\
     (i:num) < (p2:num)
     ==> (a:num->real) (i:num) = (real_of_num:num->real)0)) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),5,4,3;
    !(p1:num) (p2:num).
    ~(((p1:num) IN {(i:num) | (i:num) IN (s:num->bool) /\ (i:num) <= (n:num)} /\
    (p2:num) IN {(i:num) | (i:num) IN (s:num->bool) /\ (i:num) <= (n:num)} /\
    (p1:num) < (p2:num) /\
    (real_lt:real->real->bool)
    ((real_mul:real->real->real) ((a:num->real) (p1:num))
    ((a:num->real) (p2:num)))
    ((real_of_num:num->real)0) /\
    (!(i:num).
      (i:num) IN
      {(i:num) | (i:num) IN (s:num->bool) /\ (i:num) <= (n:num)} /\
      (p1:num) < (i:num) /\
      (i:num) < (p2:num)
      ==> (a:num->real) (i:num) = (real_of_num:num->real)0)) /\
    (p1:num) IN {(i:num) | (i:num) IN (s:num->bool) /\ (n:num) <= (i:num)} /\
    (p2:num) IN {(i:num) | (i:num) IN (s:num->bool) /\ (n:num) <= (i:num)} /\
    (p1:num) < (p2:num) /\
    (real_lt:real->real->bool)
    ((real_mul:real->real->real) ((a:num->real) (p1:num))
    ((a:num->real) (p2:num)))
    ((real_of_num:num->real)0) /\
    (!(i:num).
     (i:num) IN
     {(i:num) | (i:num) IN (s:num->bool) /\ (n:num) <= (i:num)} /\
     (p1:num) < (i:num) /\
     (i:num) < (p2:num)
     ==> (a:num->real) (i:num) = (real_of_num:num->real)0)) [7]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),5,4,3,6;
    !(p1:num) (p2:num).
    ((p1:num),(p2:num) IN
    {(p:num),(q:num) | (p:num) IN
                  {(i:num) | (i:num) IN (s:num->bool) /\
                             (i:num) <= (n:num)} /\
                  (q:num) IN
                  {(i:num) | (i:num) IN (s:num->bool) /\
                             (i:num) <= (n:num)} /\
                  (p:num) < (q:num) /\
                  (real_lt:real->real->bool)
                  ((real_mul:real->real->real) ((a:num->real) (p:num))
                  ((a:num->real) (q:num)))
                  ((real_of_num:num->real)0) /\
                  (!(i:num).
                       (i:num) IN
                       {(i:num) | (i:num) IN (s:num->bool) /\
                                  (i:num) <= (n:num)} /\
                       (p:num) < (i:num) /\
                       (i:num) < (q:num)
                       ==> (a:num->real) (i:num) =
                           (real_of_num:num->real)0)} INTER
    {(p:num),(q:num) | (p:num) IN
                  {(i:num) | (i:num) IN (s:num->bool) /\
                             (n:num) <= (i:num)} /\
                  (q:num) IN
                  {(i:num) | (i:num) IN (s:num->bool) /\
                             (n:num) <= (i:num)} /\
                  (p:num) < (q:num) /\
                  (real_lt:real->real->bool)
                  ((real_mul:real->real->real) ((a:num->real) (p:num))
                  ((a:num->real) (q:num)))
                  ((real_of_num:num->real)0) /\
                  (!(i:num).
                       (i:num) IN
                       {(i:num) | (i:num) IN (s:num->bool) /\
                                  (n:num) <= (i:num)} /\
                       (p:num) < (i:num) /\
                       (i:num) < (q:num)
                       ==> (a:num->real) (i:num) =
                           (real_of_num:num->real)0)}) =
    ((p1:num),(p2:num) IN {}) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_INTER; NOT_IN_EMPTY; IN_ELIM_PAIR_THM; IN_NUMSEG]),5,4,3,7;
    !(p1:num) (p2:num).
    ((p1:num) IN {(i:num) | (i:num) IN (s:num->bool) /\ (i:num) <= (n:num)} /\
    (p2:num) IN {(i:num) | (i:num) IN (s:num->bool) /\ (i:num) <= (n:num)} /\
    (p1:num) < (p2:num) /\
    (real_lt:real->real->bool)
    ((real_mul:real->real->real) ((a:num->real) (p1:num))
    ((a:num->real) (p2:num)))
    ((real_of_num:num->real)0) /\
    (!(i:num).
    (i:num) IN
    {(i:num) | (i:num) IN (s:num->bool) /\ (i:num) <= (n:num)} /\
    (p1:num) < (i:num) /\
    (i:num) < (p2:num)
    ==> (a:num->real) (i:num) = (real_of_num:num->real)0) \/
    (p1:num) IN {(i:num) | (i:num) IN (s:num->bool) /\ (n:num) <= (i:num)} /\
    (p2:num) IN {(i:num) | (i:num) IN (s:num->bool) /\ (n:num) <= (i:num)} /\
    (p1:num) < (p2:num) /\
    (real_lt:real->real->bool)
    ((real_mul:real->real->real) ((a:num->real) (p1:num))
    ((a:num->real) (p2:num)))
    ((real_of_num:num->real)0) /\
    (!(i:num).
    (i:num) IN
    {(i:num) | (i:num) IN (s:num->bool) /\ (n:num) <= (i:num)} /\
    (p1:num) < (i:num) /\
    (i:num) < (p2:num)
    ==> (a:num->real) (i:num) = (real_of_num:num->real)0)) =
    ((p1:num) IN (s:num->bool) /\
    (p2:num) IN (s:num->bool) /\
    (p1:num) < (p2:num) /\
    (real_lt:real->real->bool)
    ((real_mul:real->real->real) ((a:num->real) (p1:num))
    ((a:num->real) (p2:num)))
    ((real_of_num:num->real)0) /\
    (!(i:num).
    (i:num) IN (s:num->bool) /\
    (p1:num) < (i:num) /\
    (i:num) < (p2:num)
    ==> (a:num->real) (i:num) = (real_of_num:num->real)0)) [9]
    proof
      let p1 p2 be num;
      (!(i:num).
           (i:num) IN
           {(i:num) | (i:num) IN (s:num->bool) /\ (i:num) <= (n:num)} /\
           (p1:num) < (i:num) /\
           (i:num) < (p2:num)
           ==> (a:num->real) (i:num) = (real_of_num:num->real)0)
      ==> (real_lt:real->real->bool)
          ((real_mul:real->real->real) ((a:num->real) (p1:num))
          ((a:num->real) (p2:num)))
          ((real_of_num:num->real)0)
      ==> (p1:num) < (p2:num)
      ==> (p2:num) IN
          {(i:num) | (i:num) IN (s:num->bool) /\ (i:num) <= (n:num)}
      ==> (p1:num) IN
          {(i:num) | (i:num) IN (s:num->bool) /\ (i:num) <= (n:num)}
      ==> (p1:num) IN (s:num->bool) /\
          (p2:num) IN (s:num->bool) /\
          (p1:num) < (p2:num) /\
          (real_lt:real->real->bool)
          ((real_mul:real->real->real) ((a:num->real) (p1:num))
          ((a:num->real) (p2:num)))
          ((real_of_num:num->real)0) /\
          (!(i:num).
               (i:num) IN (s:num->bool) /\
               (p1:num) < (i:num) /\
               (i:num) < (p2:num)
               ==> (a:num->real) (i:num) = (real_of_num:num->real)0) [10]
      proof
        assume !(i:num).
                   (i:num) IN
                   {(i:num) | (i:num) IN (s:num->bool) /\
                              (i:num) <= (n:num)} /\
                   (p1:num) < (i:num) /\
                   (i:num) < (p2:num)
                   ==> (a:num->real) (i:num) = (real_of_num:num->real)0 [11];
        assume (real_lt:real->real->bool)
               ((real_mul:real->real->real) ((a:num->real) (p1:num))
               ((a:num->real) (p2:num)))
               ((real_of_num:num->real)0) [12];
        assume (p1:num) < (p2:num) [13];
        assume (p2:num) IN
               {(i:num) | (i:num) IN (s:num->bool) /\
                          (i:num) <= (n:num)} [14];
        assume (p1:num) IN
               {(i:num) | (i:num) IN (s:num->bool) /\
                          (i:num) <= (n:num)} [15];
        (!(i:num).
             ((i:num) IN (s:num->bool) /\ (i:num) <= (n:num)) /\
             (p1:num) < (i:num) /\
             (i:num) < (p2:num)
             ==> (a:num->real) (i:num) = (real_of_num:num->real)0)
        ==> (real_lt:real->real->bool)
            ((real_mul:real->real->real) ((a:num->real) (p1:num))
            ((a:num->real) (p2:num)))
            ((real_of_num:num->real)0)
        ==> (p1:num) < (p2:num)
        ==> (p2:num) IN (s:num->bool) /\ (p2:num) <= (n:num)
        ==> (p1:num) IN (s:num->bool) /\ (p1:num) <= (n:num)
        ==> (p1:num) IN (s:num->bool) /\
            (p2:num) IN (s:num->bool) /\
            (p1:num) < (p2:num) /\
            (real_lt:real->real->bool)
            ((real_mul:real->real->real) ((a:num->real) (p1:num))
            ((a:num->real) (p2:num)))
            ((real_of_num:num->real)0) /\
            (!(i:num).
                 (i:num) IN (s:num->bool) /\
                 (p1:num) < (i:num) /\
                 (i:num) < (p2:num)
                 ==> (a:num->real) (i:num) = (real_of_num:num->real)0) [16]
        proof
          assume !(i:num).
                     ((i:num) IN (s:num->bool) /\ (i:num) <= (n:num)) /\
                     (p1:num) < (i:num) /\
                     (i:num) < (p2:num)
                     ==> (a:num->real) (i:num) =
                         (real_of_num:num->real)0 [17];
          assume (real_lt:real->real->bool)
                 ((real_mul:real->real->real) ((a:num->real) (p1:num))
                 ((a:num->real) (p2:num)))
                 ((real_of_num:num->real)0) [18];
          assume (p1:num) < (p2:num) [19];
          assume (p2:num) IN (s:num->bool) /\ (p2:num) <= (n:num) [20];
          assume (p1:num) IN (s:num->bool) /\ (p1:num) <= (n:num) [21];
          !(i:num).
              (i:num) < (p2:num)
              ==> (p1:num) < (i:num)
              ==> (i:num) IN (s:num->bool)
              ==> (a:num->real) (i:num) = (real_of_num:num->real)0 [22]
          proof
            let i be num;
            assume (i:num) < (p2:num) [23];
            assume (p1:num) < (i:num) [24];
            assume (i:num) IN (s:num->bool) [25];
            (i:num) <= (n:num) [26]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),5,4,3,21,20,19,18,17,25,24,23;
            ((i:num) IN (s:num->bool) /\ (i:num) <= (n:num)) /\
            (p1:num) < (i:num) /\
            (i:num) < (p2:num) [27]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  (fun th ->
     then_ (MP_TAC (SPEC (parse_term "n:num") th)) (ASM_REWRITE_TAC []))),5,4,3,21,20,19,18,17,25,24,23,26;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRY (FIRST_ASSUM MATCH_MP_TAC)),5,4,3,21,20,19,18,17,25,24,23,27;
          !(i:num).
              (i:num) IN (s:num->bool) /\
              (p1:num) < (i:num) /\
              (i:num) < (p2:num)
              ==> (a:num->real) (i:num) = (real_of_num:num->real)0 [28]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),5,4,3,21,20,19,18,17,22;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_ELIM_THM]),5,4,3,21,20,19,18,17,28;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IN_ELIM_THM])),5,4,3,15,14,13,12,11,16;
      (!(i:num).
           (i:num) IN
           {(i:num) | (i:num) IN (s:num->bool) /\ (n:num) <= (i:num)} /\
           (p1:num) < (i:num) /\
           (i:num) < (p2:num)
           ==> (a:num->real) (i:num) = (real_of_num:num->real)0)
      ==> (real_lt:real->real->bool)
          ((real_mul:real->real->real) ((a:num->real) (p1:num))
          ((a:num->real) (p2:num)))
          ((real_of_num:num->real)0)
      ==> (p1:num) < (p2:num)
      ==> (p2:num) IN
          {(i:num) | (i:num) IN (s:num->bool) /\ (n:num) <= (i:num)}
      ==> (p1:num) IN
          {(i:num) | (i:num) IN (s:num->bool) /\ (n:num) <= (i:num)}
      ==> (p1:num) IN (s:num->bool) /\
          (p2:num) IN (s:num->bool) /\
          (p1:num) < (p2:num) /\
          (real_lt:real->real->bool)
          ((real_mul:real->real->real) ((a:num->real) (p1:num))
          ((a:num->real) (p2:num)))
          ((real_of_num:num->real)0) /\
          (!(i:num).
               (i:num) IN (s:num->bool) /\
               (p1:num) < (i:num) /\
               (i:num) < (p2:num)
               ==> (a:num->real) (i:num) = (real_of_num:num->real)0) [29]
      proof
        assume !(i:num).
                   (i:num) IN
                   {(i:num) | (i:num) IN (s:num->bool) /\
                              (n:num) <= (i:num)} /\
                   (p1:num) < (i:num) /\
                   (i:num) < (p2:num)
                   ==> (a:num->real) (i:num) = (real_of_num:num->real)0 [30];
        assume (real_lt:real->real->bool)
               ((real_mul:real->real->real) ((a:num->real) (p1:num))
               ((a:num->real) (p2:num)))
               ((real_of_num:num->real)0) [31];
        assume (p1:num) < (p2:num) [32];
        assume (p2:num) IN
               {(i:num) | (i:num) IN (s:num->bool) /\
                          (n:num) <= (i:num)} [33];
        assume (p1:num) IN
               {(i:num) | (i:num) IN (s:num->bool) /\
                          (n:num) <= (i:num)} [34];
        (!(i:num).
             ((i:num) IN (s:num->bool) /\ (n:num) <= (i:num)) /\
             (p1:num) < (i:num) /\
             (i:num) < (p2:num)
             ==> (a:num->real) (i:num) = (real_of_num:num->real)0)
        ==> (real_lt:real->real->bool)
            ((real_mul:real->real->real) ((a:num->real) (p1:num))
            ((a:num->real) (p2:num)))
            ((real_of_num:num->real)0)
        ==> (p1:num) < (p2:num)
        ==> (p2:num) IN (s:num->bool) /\ (n:num) <= (p2:num)
        ==> (p1:num) IN (s:num->bool) /\ (n:num) <= (p1:num)
        ==> (p1:num) IN (s:num->bool) /\
            (p2:num) IN (s:num->bool) /\
            (p1:num) < (p2:num) /\
            (real_lt:real->real->bool)
            ((real_mul:real->real->real) ((a:num->real) (p1:num))
            ((a:num->real) (p2:num)))
            ((real_of_num:num->real)0) /\
            (!(i:num).
                 (i:num) IN (s:num->bool) /\
                 (p1:num) < (i:num) /\
                 (i:num) < (p2:num)
                 ==> (a:num->real) (i:num) = (real_of_num:num->real)0) [35]
        proof
          assume !(i:num).
                     ((i:num) IN (s:num->bool) /\ (n:num) <= (i:num)) /\
                     (p1:num) < (i:num) /\
                     (i:num) < (p2:num)
                     ==> (a:num->real) (i:num) =
                         (real_of_num:num->real)0 [36];
          assume (real_lt:real->real->bool)
                 ((real_mul:real->real->real) ((a:num->real) (p1:num))
                 ((a:num->real) (p2:num)))
                 ((real_of_num:num->real)0) [37];
          assume (p1:num) < (p2:num) [38];
          assume (p2:num) IN (s:num->bool) /\ (n:num) <= (p2:num) [39];
          assume (p1:num) IN (s:num->bool) /\ (n:num) <= (p1:num) [40];
          !(i:num).
              (i:num) < (p2:num)
              ==> (p1:num) < (i:num)
              ==> (i:num) IN (s:num->bool)
              ==> (a:num->real) (i:num) = (real_of_num:num->real)0 [41]
          proof
            let i be num;
            assume (i:num) < (p2:num) [42];
            assume (p1:num) < (i:num) [43];
            assume (i:num) IN (s:num->bool) [44];
            (n:num) <= (i:num) [45]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),5,4,3,40,39,38,37,36,44,43,42;
            ((i:num) IN (s:num->bool) /\ (n:num) <= (i:num)) /\
            (p1:num) < (i:num) /\
            (i:num) < (p2:num) [46]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  (fun th ->
     then_ (MP_TAC (SPEC (parse_term "n:num") th)) (ASM_REWRITE_TAC []))),5,4,3,40,39,38,37,36,44,43,42,45;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRY (FIRST_ASSUM MATCH_MP_TAC)),5,4,3,40,39,38,37,36,44,43,42,46;
          !(i:num).
              (i:num) IN (s:num->bool) /\
              (p1:num) < (i:num) /\
              (i:num) < (p2:num)
              ==> (a:num->real) (i:num) = (real_of_num:num->real)0 [47]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),5,4,3,40,39,38,37,36,41;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_ELIM_THM]),5,4,3,40,39,38,37,36,47;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IN_ELIM_THM])),5,4,3,34,33,32,31,30,35;
      (p1:num) IN
      {(i:num) | (i:num) IN (s:num->bool) /\ (i:num) <= (n:num)} /\
      (p2:num) IN
      {(i:num) | (i:num) IN (s:num->bool) /\ (i:num) <= (n:num)} /\
      (p1:num) < (p2:num) /\
      (real_lt:real->real->bool)
      ((real_mul:real->real->real) ((a:num->real) (p1:num))
      ((a:num->real) (p2:num)))
      ((real_of_num:num->real)0) /\
      (!(i:num).
           (i:num) IN
           {(i:num) | (i:num) IN (s:num->bool) /\ (i:num) <= (n:num)} /\
           (p1:num) < (i:num) /\
           (i:num) < (p2:num)
           ==> (a:num->real) (i:num) = (real_of_num:num->real)0) \/
      (p1:num) IN
      {(i:num) | (i:num) IN (s:num->bool) /\ (n:num) <= (i:num)} /\
      (p2:num) IN
      {(i:num) | (i:num) IN (s:num->bool) /\ (n:num) <= (i:num)} /\
      (p1:num) < (p2:num) /\
      (real_lt:real->real->bool)
      ((real_mul:real->real->real) ((a:num->real) (p1:num))
      ((a:num->real) (p2:num)))
      ((real_of_num:num->real)0) /\
      (!(i:num).
           (i:num) IN
           {(i:num) | (i:num) IN (s:num->bool) /\ (n:num) <= (i:num)} /\
           (p1:num) < (i:num) /\
           (i:num) < (p2:num)
           ==> (a:num->real) (i:num) = (real_of_num:num->real)0)
      ==> (p1:num) IN (s:num->bool) /\
          (p2:num) IN (s:num->bool) /\
          (p1:num) < (p2:num) /\
          (real_lt:real->real->bool)
          ((real_mul:real->real->real) ((a:num->real) (p1:num))
          ((a:num->real) (p2:num)))
          ((real_of_num:num->real)0) /\
          (!(i:num).
               (i:num) IN (s:num->bool) /\
               (p1:num) < (i:num) /\
               (i:num) < (p2:num)
               ==> (a:num->real) (i:num) = (real_of_num:num->real)0) [48]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (STRIP_TAC),5,4,3,10,29;
      (!(i:num).
           (i:num) IN (s:num->bool) /\
           (p1:num) < (i:num) /\
           (i:num) < (p2:num)
           ==> (a:num->real) (i:num) = (real_of_num:num->real)0)
      ==> (real_lt:real->real->bool)
          ((real_mul:real->real->real) ((a:num->real) (p1:num))
          ((a:num->real) (p2:num)))
          ((real_of_num:num->real)0)
      ==> (p1:num) < (p2:num)
      ==> (p2:num) IN (s:num->bool)
      ==> (p1:num) IN (s:num->bool)
      ==> (p1:num) IN
          {(i:num) | (i:num) IN (s:num->bool) /\ (i:num) <= (n:num)} /\
          (p2:num) IN
          {(i:num) | (i:num) IN (s:num->bool) /\ (i:num) <= (n:num)} /\
          (p1:num) < (p2:num) /\
          (real_lt:real->real->bool)
          ((real_mul:real->real->real) ((a:num->real) (p1:num))
          ((a:num->real) (p2:num)))
          ((real_of_num:num->real)0) /\
          (!(i:num).
               (i:num) IN
               {(i:num) | (i:num) IN (s:num->bool) /\
                          (i:num) <= (n:num)} /\
               (p1:num) < (i:num) /\
               (i:num) < (p2:num)
               ==> (a:num->real) (i:num) = (real_of_num:num->real)0) \/
          (p1:num) IN
          {(i:num) | (i:num) IN (s:num->bool) /\ (n:num) <= (i:num)} /\
          (p2:num) IN
          {(i:num) | (i:num) IN (s:num->bool) /\ (n:num) <= (i:num)} /\
          (p1:num) < (p2:num) /\
          (real_lt:real->real->bool)
          ((real_mul:real->real->real) ((a:num->real) (p1:num))
          ((a:num->real) (p2:num)))
          ((real_of_num:num->real)0) /\
          (!(i:num).
               (i:num) IN
               {(i:num) | (i:num) IN (s:num->bool) /\
                          (n:num) <= (i:num)} /\
               (p1:num) < (i:num) /\
               (i:num) < (p2:num)
               ==> (a:num->real) (i:num) = (real_of_num:num->real)0) [49]
      proof
        assume !(i:num).
                   (i:num) IN (s:num->bool) /\
                   (p1:num) < (i:num) /\
                   (i:num) < (p2:num)
                   ==> (a:num->real) (i:num) = (real_of_num:num->real)0 [50];
        assume (real_lt:real->real->bool)
               ((real_mul:real->real->real) ((a:num->real) (p1:num))
               ((a:num->real) (p2:num)))
               ((real_of_num:num->real)0) [51];
        assume (p1:num) < (p2:num) [52];
        assume (p2:num) IN (s:num->bool) [53];
        assume (p1:num) IN (s:num->bool) [54];
        ~((n:num) < (p2:num)) ==> (p1:num) <= (n:num) [55]
        proof
          assume ~((n:num) < (p2:num)) [56];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),5,4,3,54,53,52,51,50,56;
        ~((n:num) < (p2:num)) ==> (p2:num) <= (n:num) [57]
        proof
          assume ~((n:num) < (p2:num)) [58];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),5,4,3,54,53,52,51,50,58;
        !(i:num).
            (i:num) < (p2:num)
            ==> (p1:num) < (i:num)
            ==> (i:num) <= (n:num)
            ==> (i:num) IN (s:num->bool)
            ==> ~((n:num) < (p2:num))
            ==> (a:num->real) (i:num) = (real_of_num:num->real)0 [59]
        proof
          let i be num;
          assume (i:num) < (p2:num) [60];
          assume (p1:num) < (i:num) [61];
          assume (i:num) <= (n:num) [62];
          assume (i:num) IN (s:num->bool) [63];
          assume ~((n:num) < (p2:num)) [64];
          (i:num) IN (s:num->bool) /\
          (p1:num) < (i:num) /\
          (i:num) < (p2:num) [65]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIRST_ASSUM
  (fun th ->
     then_ (MP_TAC (SPEC (parse_term "n:num") th)) (ASM_REWRITE_TAC []))),5,4,3,54,53,52,51,50,64,63,62,61,60;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRY (FIRST_ASSUM MATCH_MP_TAC)),5,4,3,54,53,52,51,50,64,63,62,61,60,65;
        ~((p1:num) < (n:num)) ==> (n:num) <= (p1:num) [66]
        proof
          assume ~((p1:num) < (n:num)) [67];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),5,4,3,54,53,52,51,50,67;
        ~((p1:num) < (n:num)) ==> (n:num) <= (p2:num) [68]
        proof
          assume ~((p1:num) < (n:num)) [69];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),5,4,3,54,53,52,51,50,69;
        !(i:num).
            (i:num) < (p2:num)
            ==> (p1:num) < (i:num)
            ==> (n:num) <= (i:num)
            ==> (i:num) IN (s:num->bool)
            ==> ~((p1:num) < (n:num))
            ==> (a:num->real) (i:num) = (real_of_num:num->real)0 [70]
        proof
          let i be num;
          assume (i:num) < (p2:num) [71];
          assume (p1:num) < (i:num) [72];
          assume (n:num) <= (i:num) [73];
          assume (i:num) IN (s:num->bool) [74];
          assume ~((p1:num) < (n:num)) [75];
          (i:num) IN (s:num->bool) /\
          (p1:num) < (i:num) /\
          (i:num) < (p2:num) [76]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIRST_ASSUM
  (fun th ->
     then_ (MP_TAC (SPEC (parse_term "n:num") th)) (ASM_REWRITE_TAC []))),5,4,3,54,53,52,51,50,75,74,73,72,71;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRY (FIRST_ASSUM MATCH_MP_TAC)),5,4,3,54,53,52,51,50,75,74,73,72,71,76;
        (~((n:num) < (p2:num))
         ==> (p1:num) <= (n:num) /\
             (p2:num) <= (n:num) /\
             (!(i:num).
                  ((i:num) IN (s:num->bool) /\ (i:num) <= (n:num)) /\
                  (p1:num) < (i:num) /\
                  (i:num) < (p2:num)
                  ==> (a:num->real) (i:num) = (real_of_num:num->real)0)) /\
        (~((p1:num) < (n:num))
         ==> (n:num) <= (p1:num) /\
             (n:num) <= (p2:num) /\
             (!(i:num).
                  ((i:num) IN (s:num->bool) /\ (n:num) <= (i:num)) /\
                  (p1:num) < (i:num) /\
                  (i:num) < (p2:num)
                  ==> (a:num->real) (i:num) = (real_of_num:num->real)0)) [77]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 6 (REPEAT STRIP_TAC),5,4,3,54,53,52,51,50,55,57,59,66,68,70;
        (~((n:num) < (p2:num))
         ==> (p1:num) IN
             {(i:num) | (i:num) IN (s:num->bool) /\ (i:num) <= (n:num)} /\
             (p2:num) IN
             {(i:num) | (i:num) IN (s:num->bool) /\ (i:num) <= (n:num)} /\
             (!(i:num).
                  (i:num) IN
                  {(i:num) | (i:num) IN (s:num->bool) /\
                             (i:num) <= (n:num)} /\
                  (p1:num) < (i:num) /\
                  (i:num) < (p2:num)
                  ==> (a:num->real) (i:num) = (real_of_num:num->real)0)) /\
        (~((p1:num) < (n:num))
         ==> (p1:num) IN
             {(i:num) | (i:num) IN (s:num->bool) /\ (n:num) <= (i:num)} /\
             (p2:num) IN
             {(i:num) | (i:num) IN (s:num->bool) /\ (n:num) <= (i:num)} /\
             (!(i:num).
                  (i:num) IN
                  {(i:num) | (i:num) IN (s:num->bool) /\
                             (n:num) <= (i:num)} /\
                  (p1:num) < (i:num) /\
                  (i:num) < (p2:num)
                  ==> (a:num->real) (i:num) = (real_of_num:num->real)0)) [78]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_ELIM_THM]),5,4,3,54,53,52,51,50,77;
        ~((n:num) < (p2:num)) \/ ~((p1:num) < (n:num))
        ==> (p1:num) IN
            {(i:num) | (i:num) IN (s:num->bool) /\ (i:num) <= (n:num)} /\
            (p2:num) IN
            {(i:num) | (i:num) IN (s:num->bool) /\ (i:num) <= (n:num)} /\
            (!(i:num).
                 (i:num) IN
                 {(i:num) | (i:num) IN (s:num->bool) /\
                            (i:num) <= (n:num)} /\
                 (p1:num) < (i:num) /\
                 (i:num) < (p2:num)
                 ==> (a:num->real) (i:num) = (real_of_num:num->real)0) \/
            (p1:num) IN
            {(i:num) | (i:num) IN (s:num->bool) /\ (n:num) <= (i:num)} /\
            (p2:num) IN
            {(i:num) | (i:num) IN (s:num->bool) /\ (n:num) <= (i:num)} /\
            (!(i:num).
                 (i:num) IN
                 {(i:num) | (i:num) IN (s:num->bool) /\
                            (n:num) <= (i:num)} /\
                 (p1:num) < (i:num) /\
                 (i:num) < (p2:num)
                 ==> (a:num->real) (i:num) = (real_of_num:num->real)0) [79]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_OR),5,4,3,54,53,52,51,50,78;
        ~((p1:num) < (n:num) /\ (n:num) < (p2:num))
        ==> (p1:num) IN
            {(i:num) | (i:num) IN (s:num->bool) /\ (i:num) <= (n:num)} /\
            (p2:num) IN
            {(i:num) | (i:num) IN (s:num->bool) /\ (i:num) <= (n:num)} /\
            (!(i:num).
                 (i:num) IN
                 {(i:num) | (i:num) IN (s:num->bool) /\
                            (i:num) <= (n:num)} /\
                 (p1:num) < (i:num) /\
                 (i:num) < (p2:num)
                 ==> (a:num->real) (i:num) = (real_of_num:num->real)0) \/
            (p1:num) IN
            {(i:num) | (i:num) IN (s:num->bool) /\ (n:num) <= (i:num)} /\
            (p2:num) IN
            {(i:num) | (i:num) IN (s:num->bool) /\ (n:num) <= (i:num)} /\
            (!(i:num).
                 (i:num) IN
                 {(i:num) | (i:num) IN (s:num->bool) /\
                            (n:num) <= (i:num)} /\
                 (p1:num) < (i:num) /\
                 (i:num) < (p2:num)
                 ==> (a:num->real) (i:num) = (real_of_num:num->real)0) [80]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [TAUT (parse_term "~(a /\\ b) <=> ~b \\/ ~a")]),5,4,3,54,53,52,51,50,79;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  (fun th ->
     then_
       (then_ (MP_TAC (SPEC (parse_term "n:num") th)) (ASM_REWRITE_TAC []))
       (ASSUME_TAC th))),5,4,3,54,53,52,51,50,80;
      (p1:num) IN (s:num->bool) /\
      (p2:num) IN (s:num->bool) /\
      (p1:num) < (p2:num) /\
      (real_lt:real->real->bool)
      ((real_mul:real->real->real) ((a:num->real) (p1:num))
      ((a:num->real) (p2:num)))
      ((real_of_num:num->real)0) /\
      (!(i:num).
           (i:num) IN (s:num->bool) /\
           (p1:num) < (i:num) /\
           (i:num) < (p2:num)
           ==> (a:num->real) (i:num) = (real_of_num:num->real)0)
      ==> (p1:num) IN
          {(i:num) | (i:num) IN (s:num->bool) /\ (i:num) <= (n:num)} /\
          (p2:num) IN
          {(i:num) | (i:num) IN (s:num->bool) /\ (i:num) <= (n:num)} /\
          (p1:num) < (p2:num) /\
          (real_lt:real->real->bool)
          ((real_mul:real->real->real) ((a:num->real) (p1:num))
          ((a:num->real) (p2:num)))
          ((real_of_num:num->real)0) /\
          (!(i:num).
               (i:num) IN
               {(i:num) | (i:num) IN (s:num->bool) /\
                          (i:num) <= (n:num)} /\
               (p1:num) < (i:num) /\
               (i:num) < (p2:num)
               ==> (a:num->real) (i:num) = (real_of_num:num->real)0) \/
          (p1:num) IN
          {(i:num) | (i:num) IN (s:num->bool) /\ (n:num) <= (i:num)} /\
          (p2:num) IN
          {(i:num) | (i:num) IN (s:num->bool) /\ (n:num) <= (i:num)} /\
          (p1:num) < (p2:num) /\
          (real_lt:real->real->bool)
          ((real_mul:real->real->real) ((a:num->real) (p1:num))
          ((a:num->real) (p2:num)))
          ((real_of_num:num->real)0) /\
          (!(i:num).
               (i:num) IN
               {(i:num) | (i:num) IN (s:num->bool) /\
                          (n:num) <= (i:num)} /\
               (p1:num) < (i:num) /\
               (i:num) < (p2:num)
               ==> (a:num->real) (i:num) = (real_of_num:num->real)0) [81]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),5,4,3,49;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (EQ_TAC),5,4,3,48,81;
    !(p1:num) (p2:num).
    ((p1:num),(p2:num) IN
    {(p:num),(q:num) | (p:num) IN
                  {(i:num) | (i:num) IN (s:num->bool) /\
                             (i:num) <= (n:num)} /\
                  (q:num) IN
                  {(i:num) | (i:num) IN (s:num->bool) /\
                             (i:num) <= (n:num)} /\
                  (p:num) < (q:num) /\
                  (real_lt:real->real->bool)
                  ((real_mul:real->real->real) ((a:num->real) (p:num))
                  ((a:num->real) (q:num)))
                  ((real_of_num:num->real)0) /\
                  (!(i:num).
                       (i:num) IN
                       {(i:num) | (i:num) IN (s:num->bool) /\
                                  (i:num) <= (n:num)} /\
                       (p:num) < (i:num) /\
                       (i:num) < (q:num)
                       ==> (a:num->real) (i:num) =
                           (real_of_num:num->real)0)} UNION
    {(p:num),(q:num) | (p:num) IN
                  {(i:num) | (i:num) IN (s:num->bool) /\
                             (n:num) <= (i:num)} /\
                  (q:num) IN
                  {(i:num) | (i:num) IN (s:num->bool) /\
                             (n:num) <= (i:num)} /\
                  (p:num) < (q:num) /\
                  (real_lt:real->real->bool)
                  ((real_mul:real->real->real) ((a:num->real) (p:num))
                  ((a:num->real) (q:num)))
                  ((real_of_num:num->real)0) /\
                  (!(i:num).
                       (i:num) IN
                       {(i:num) | (i:num) IN (s:num->bool) /\
                                  (n:num) <= (i:num)} /\
                       (p:num) < (i:num) /\
                       (i:num) < (q:num)
                       ==> (a:num->real) (i:num) =
                           (real_of_num:num->real)0)}) =
    ((p1:num),(p2:num) IN
    {(p:num),(q:num) | (p:num) IN (s:num->bool) /\
                  (q:num) IN (s:num->bool) /\
                  (p:num) < (q:num) /\
                  (real_lt:real->real->bool)
                  ((real_mul:real->real->real) ((a:num->real) (p:num))
                  ((a:num->real) (q:num)))
                  ((real_of_num:num->real)0) /\
                  (!(i:num).
                       (i:num) IN (s:num->bool) /\
                       (p:num) < (i:num) /\
                       (i:num) < (q:num)
                       ==> (a:num->real) (i:num) =
                           (real_of_num:num->real)0)}) [82]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_UNION; IN_ELIM_PAIR_THM; IN_NUMSEG]),5,4,3,9;
    (!(p1:num) (p2:num).
    ((p1:num),(p2:num) IN
    {(p:num),(q:num) | (p:num) IN
                   {(i:num) | (i:num) IN (s:num->bool) /\
                              (i:num) <= (n:num)} /\
                   (q:num) IN
                   {(i:num) | (i:num) IN (s:num->bool) /\
                              (i:num) <= (n:num)} /\
                   (p:num) < (q:num) /\
                   (real_lt:real->real->bool)
                   ((real_mul:real->real->real) ((a:num->real) (p:num))
                   ((a:num->real) (q:num)))
                   ((real_of_num:num->real)0) /\
                   (!(i:num).
                        (i:num) IN
                        {(i:num) | (i:num) IN (s:num->bool) /\
                                   (i:num) <= (n:num)} /\
                        (p:num) < (i:num) /\
                        (i:num) < (q:num)
                        ==> (a:num->real) (i:num) =
                            (real_of_num:num->real)0)} INTER
    {(p:num),(q:num) | (p:num) IN
                   {(i:num) | (i:num) IN (s:num->bool) /\
                              (n:num) <= (i:num)} /\
                   (q:num) IN
                   {(i:num) | (i:num) IN (s:num->bool) /\
                              (n:num) <= (i:num)} /\
                   (p:num) < (q:num) /\
                   (real_lt:real->real->bool)
                   ((real_mul:real->real->real) ((a:num->real) (p:num))
                   ((a:num->real) (q:num)))
                   ((real_of_num:num->real)0) /\
                   (!(i:num).
                        (i:num) IN
                        {(i:num) | (i:num) IN (s:num->bool) /\
                                   (n:num) <= (i:num)} /\
                        (p:num) < (i:num) /\
                        (i:num) < (q:num)
                        ==> (a:num->real) (i:num) =
                            (real_of_num:num->real)0)}) =
    ((p1:num),(p2:num) IN {})) /\
    (!(p1:num) (p2:num).
    ((p1:num),(p2:num) IN
    {(p:num),(q:num) | (p:num) IN
                   {(i:num) | (i:num) IN (s:num->bool) /\
                              (i:num) <= (n:num)} /\
                   (q:num) IN
                   {(i:num) | (i:num) IN (s:num->bool) /\
                              (i:num) <= (n:num)} /\
                   (p:num) < (q:num) /\
                   (real_lt:real->real->bool)
                   ((real_mul:real->real->real) ((a:num->real) (p:num))
                   ((a:num->real) (q:num)))
                   ((real_of_num:num->real)0) /\
                   (!(i:num).
                        (i:num) IN
                        {(i:num) | (i:num) IN (s:num->bool) /\
                                   (i:num) <= (n:num)} /\
                        (p:num) < (i:num) /\
                        (i:num) < (q:num)
                        ==> (a:num->real) (i:num) =
                            (real_of_num:num->real)0)} UNION
    {(p:num),(q:num) | (p:num) IN
                   {(i:num) | (i:num) IN (s:num->bool) /\
                              (n:num) <= (i:num)} /\
                   (q:num) IN
                   {(i:num) | (i:num) IN (s:num->bool) /\
                              (n:num) <= (i:num)} /\
                   (p:num) < (q:num) /\
                   (real_lt:real->real->bool)
                   ((real_mul:real->real->real) ((a:num->real) (p:num))
                   ((a:num->real) (q:num)))
                   ((real_of_num:num->real)0) /\
                   (!(i:num).
                        (i:num) IN
                        {(i:num) | (i:num) IN (s:num->bool) /\
                                   (n:num) <= (i:num)} /\
                        (p:num) < (i:num) /\
                        (i:num) < (q:num)
                        ==> (a:num->real) (i:num) =
                            (real_of_num:num->real)0)}) =
    ((p1:num),(p2:num) IN
    {(p:num),(q:num) | (p:num) IN (s:num->bool) /\
                   (q:num) IN (s:num->bool) /\
                   (p:num) < (q:num) /\
                   (real_lt:real->real->bool)
                   ((real_mul:real->real->real) ((a:num->real) (p:num))
                   ((a:num->real) (q:num)))
                   ((real_of_num:num->real)0) /\
                   (!(i:num).
                        (i:num) IN (s:num->bool) /\
                        (p:num) < (i:num) /\
                        (i:num) < (q:num)
                        ==> (a:num->real) (i:num) =
                            (real_of_num:num->real)0)})) [83]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),5,4,3,8,82;
    {(p:num),(q:num) | (p:num) IN
             {(i:num) | (i:num) IN (s:num->bool) /\ (i:num) <= (n:num)} /\
             (q:num) IN
             {(i:num) | (i:num) IN (s:num->bool) /\ (i:num) <= (n:num)} /\
             (p:num) < (q:num) /\
             (real_lt:real->real->bool)
             ((real_mul:real->real->real) ((a:num->real) (p:num))
             ((a:num->real) (q:num)))
             ((real_of_num:num->real)0) /\
             (!(i:num).
                  (i:num) IN
                  {(i:num) | (i:num) IN (s:num->bool) /\
                             (i:num) <= (n:num)} /\
                  (p:num) < (i:num) /\
                  (i:num) < (q:num)
                  ==> (a:num->real) (i:num) = (real_of_num:num->real)0)} INTER
    {(p:num),(q:num) | (p:num) IN
             {(i:num) | (i:num) IN (s:num->bool) /\ (n:num) <= (i:num)} /\
             (q:num) IN
             {(i:num) | (i:num) IN (s:num->bool) /\ (n:num) <= (i:num)} /\
             (p:num) < (q:num) /\
             (real_lt:real->real->bool)
             ((real_mul:real->real->real) ((a:num->real) (p:num))
             ((a:num->real) (q:num)))
             ((real_of_num:num->real)0) /\
             (!(i:num).
                  (i:num) IN
                  {(i:num) | (i:num) IN (s:num->bool) /\
                             (n:num) <= (i:num)} /\
                  (p:num) < (i:num) /\
                  (i:num) < (q:num)
                  ==> (a:num->real) (i:num) = (real_of_num:num->real)0)} =
    {} /\
    {(p:num),(q:num) | (p:num) IN
             {(i:num) | (i:num) IN (s:num->bool) /\ (i:num) <= (n:num)} /\
             (q:num) IN
             {(i:num) | (i:num) IN (s:num->bool) /\ (i:num) <= (n:num)} /\
             (p:num) < (q:num) /\
             (real_lt:real->real->bool)
             ((real_mul:real->real->real) ((a:num->real) (p:num))
             ((a:num->real) (q:num)))
             ((real_of_num:num->real)0) /\
             (!(i:num).
                  (i:num) IN
                  {(i:num) | (i:num) IN (s:num->bool) /\
                             (i:num) <= (n:num)} /\
                  (p:num) < (i:num) /\
                  (i:num) < (q:num)
                  ==> (a:num->real) (i:num) = (real_of_num:num->real)0)} UNION
    {(p:num),(q:num) | (p:num) IN
             {(i:num) | (i:num) IN (s:num->bool) /\ (n:num) <= (i:num)} /\
             (q:num) IN
             {(i:num) | (i:num) IN (s:num->bool) /\ (n:num) <= (i:num)} /\
             (p:num) < (q:num) /\
             (real_lt:real->real->bool)
             ((real_mul:real->real->real) ((a:num->real) (p:num))
             ((a:num->real) (q:num)))
             ((real_of_num:num->real)0) /\
             (!(i:num).
                  (i:num) IN
                  {(i:num) | (i:num) IN (s:num->bool) /\
                             (n:num) <= (i:num)} /\
                  (p:num) < (i:num) /\
                  (i:num) < (q:num)
                  ==> (a:num->real) (i:num) = (real_of_num:num->real)0)} =
    {(p:num),(q:num) | (p:num) IN (s:num->bool) /\
             (q:num) IN (s:num->bool) /\
             (p:num) < (q:num) /\
             (real_lt:real->real->bool)
             ((real_mul:real->real->real) ((a:num->real) (p:num))
             ((a:num->real) (q:num)))
             ((real_of_num:num->real)0) /\
             (!(i:num).
                  (i:num) IN (s:num->bool) /\
                  (p:num) < (i:num) /\
                  (i:num) < (q:num)
                  ==> (a:num->real) (i:num) = (real_of_num:num->real)0)} [84]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EXTENSION; FORALL_PAIR_THM]),5,4,3,83;
    (FINITE:(num#num->bool)->bool)
    {(p:num),(q:num) | (p:num) IN (s:num->bool) /\
             (q:num) IN (s:num->bool) /\
             (p:num) < (q:num) /\
             (real_lt:real->real->bool)
             ((real_mul:real->real->real) ((a:num->real) (p:num))
             ((a:num->real) (q:num)))
             ((real_of_num:num->real)0) /\
             (!(i:num).
                  (i:num) IN (s:num->bool) /\
                  (p:num) < (i:num) /\
                  (i:num) < (q:num)
                  ==> (a:num->real) (i:num) = (real_of_num:num->real)0)} /\
    {(p:num),(q:num) | (p:num) IN
             {(i:num) | (i:num) IN (s:num->bool) /\ (i:num) <= (n:num)} /\
             (q:num) IN
             {(i:num) | (i:num) IN (s:num->bool) /\ (i:num) <= (n:num)} /\
             (p:num) < (q:num) /\
             (real_lt:real->real->bool)
             ((real_mul:real->real->real) ((a:num->real) (p:num))
             ((a:num->real) (q:num)))
             ((real_of_num:num->real)0) /\
             (!(i:num).
                  (i:num) IN
                  {(i:num) | (i:num) IN (s:num->bool) /\
                             (i:num) <= (n:num)} /\
                  (p:num) < (i:num) /\
                  (i:num) < (q:num)
                  ==> (a:num->real) (i:num) = (real_of_num:num->real)0)} INTER
    {(p:num),(q:num) | (p:num) IN
             {(i:num) | (i:num) IN (s:num->bool) /\ (n:num) <= (i:num)} /\
             (q:num) IN
             {(i:num) | (i:num) IN (s:num->bool) /\ (n:num) <= (i:num)} /\
             (p:num) < (q:num) /\
             (real_lt:real->real->bool)
             ((real_mul:real->real->real) ((a:num->real) (p:num))
             ((a:num->real) (q:num)))
             ((real_of_num:num->real)0) /\
             (!(i:num).
                  (i:num) IN
                  {(i:num) | (i:num) IN (s:num->bool) /\
                             (n:num) <= (i:num)} /\
                  (p:num) < (i:num) /\
                  (i:num) < (q:num)
                  ==> (a:num->real) (i:num) = (real_of_num:num->real)0)} =
    {} /\
    {(p:num),(q:num) | (p:num) IN
             {(i:num) | (i:num) IN (s:num->bool) /\ (i:num) <= (n:num)} /\
             (q:num) IN
             {(i:num) | (i:num) IN (s:num->bool) /\ (i:num) <= (n:num)} /\
             (p:num) < (q:num) /\
             (real_lt:real->real->bool)
             ((real_mul:real->real->real) ((a:num->real) (p:num))
             ((a:num->real) (q:num)))
             ((real_of_num:num->real)0) /\
             (!(i:num).
                  (i:num) IN
                  {(i:num) | (i:num) IN (s:num->bool) /\
                             (i:num) <= (n:num)} /\
                  (p:num) < (i:num) /\
                  (i:num) < (q:num)
                  ==> (a:num->real) (i:num) = (real_of_num:num->real)0)} UNION
    {(p:num),(q:num) | (p:num) IN
             {(i:num) | (i:num) IN (s:num->bool) /\ (n:num) <= (i:num)} /\
             (q:num) IN
             {(i:num) | (i:num) IN (s:num->bool) /\ (n:num) <= (i:num)} /\
             (p:num) < (q:num) /\
             (real_lt:real->real->bool)
             ((real_mul:real->real->real) ((a:num->real) (p:num))
             ((a:num->real) (q:num)))
             ((real_of_num:num->real)0) /\
             (!(i:num).
                  (i:num) IN
                  {(i:num) | (i:num) IN (s:num->bool) /\
                             (n:num) <= (i:num)} /\
                  (p:num) < (i:num) /\
                  (i:num) < (q:num)
                  ==> (a:num->real) (i:num) = (real_of_num:num->real)0)} =
    {(p:num),(q:num) | (p:num) IN (s:num->bool) /\
             (q:num) IN (s:num->bool) /\
             (p:num) < (q:num) /\
             (real_lt:real->real->bool)
             ((real_mul:real->real->real) ((a:num->real) (p:num))
             ((a:num->real) (q:num)))
             ((real_of_num:num->real)0) /\
             (!(i:num).
                  (i:num) IN (s:num->bool) /\
                  (p:num) < (i:num) /\
                  (i:num) < (q:num)
                  ==> (a:num->real) (i:num) = (real_of_num:num->real)0)} [85]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [VARIATION_SET_FINITE; FINITE_RESTRICT]),5,4,3,84;
    (CARD:(num#num->bool)->num)
    {(p:num),(q:num) | (p:num) IN
             {(i:num) | (i:num) IN (s:num->bool) /\ (i:num) <= (n:num)} /\
             (q:num) IN
             {(i:num) | (i:num) IN (s:num->bool) /\ (i:num) <= (n:num)} /\
             (p:num) < (q:num) /\
             (real_lt:real->real->bool)
             ((real_mul:real->real->real) ((a:num->real) (p:num))
             ((a:num->real) (q:num)))
             ((real_of_num:num->real)0) /\
             (!(i:num).
                  (i:num) IN
                  {(i:num) | (i:num) IN (s:num->bool) /\
                             (i:num) <= (n:num)} /\
                  (p:num) < (i:num) /\
                  (i:num) < (q:num)
                  ==> (a:num->real) (i:num) = (real_of_num:num->real)0)} +
    (CARD:(num#num->bool)->num)
    {(p:num),(q:num) | (p:num) IN
             {(i:num) | (i:num) IN (s:num->bool) /\ (n:num) <= (i:num)} /\
             (q:num) IN
             {(i:num) | (i:num) IN (s:num->bool) /\ (n:num) <= (i:num)} /\
             (p:num) < (q:num) /\
             (real_lt:real->real->bool)
             ((real_mul:real->real->real) ((a:num->real) (p:num))
             ((a:num->real) (q:num)))
             ((real_of_num:num->real)0) /\
             (!(i:num).
                  (i:num) IN
                  {(i:num) | (i:num) IN (s:num->bool) /\
                             (n:num) <= (i:num)} /\
                  (p:num) < (i:num) /\
                  (i:num) < (q:num)
                  ==> (a:num->real) (i:num) = (real_of_num:num->real)0)} =
    (CARD:(num#num->bool)->num)
    {(p:num),(q:num) | (p:num) IN (s:num->bool) /\
             (q:num) IN (s:num->bool) /\
             (p:num) < (q:num) /\
             (real_lt:real->real->bool)
             ((real_mul:real->real->real) ((a:num->real) (p:num))
             ((a:num->real) (q:num)))
             ((real_of_num:num->real)0) /\
             (!(i:num).
                  (i:num) IN (s:num->bool) /\
                  (p:num) < (i:num) /\
                  (i:num) < (q:num)
                  ==> (a:num->real) (i:num) = (real_of_num:num->real)0)} [86]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC CARD_UNION_EQ),5,4,3,85;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC SYM_CONV),5,4,3,86;
  !(a:num->real) (s:num->bool) (n:num).
      (FINITE:(num->bool)->bool) (s:num->bool) /\
      (n:num) IN (s:num->bool) /\
      ~((a:num->real) (n:num) = (real_of_num:num->real)0)
      ==> (CARD:(num#num->bool)->num)
          {(p:num),(q:num) | (p:num) IN (s:num->bool) /\
                             (q:num) IN (s:num->bool) /\
                             (p:num) < (q:num) /\
                             (real_lt:real->real->bool)
                             ((real_mul:real->real->real)
                              ((a:num->real) (p:num))
                             ((a:num->real) (q:num)))
                             ((real_of_num:num->real)0) /\
                             (!(i:num).
                                  (i:num) IN (s:num->bool) /\
                                  (p:num) < (i:num) /\
                                  (i:num) < (q:num)
                                  ==> (a:num->real) (i:num) =
                                      (real_of_num:num->real)0)} =
          (CARD:(num#num->bool)->num)
          {(p:num),(q:num) | (p:num) IN
                             {(i:num) | (i:num) IN (s:num->bool) /\
                                        (i:num) <= (n:num)} /\
                             (q:num) IN
                             {(i:num) | (i:num) IN (s:num->bool) /\
                                        (i:num) <= (n:num)} /\
                             (p:num) < (q:num) /\
                             (real_lt:real->real->bool)
                             ((real_mul:real->real->real)
                              ((a:num->real) (p:num))
                             ((a:num->real) (q:num)))
                             ((real_of_num:num->real)0) /\
                             (!(i:num).
                                  (i:num) IN
                                  {(i:num) | (i:num) IN (s:num->bool) /\
                                             (i:num) <= (n:num)} /\
                                  (p:num) < (i:num) /\
                                  (i:num) < (q:num)
                                  ==> (a:num->real) (i:num) =
                                      (real_of_num:num->real)0)} +
          (CARD:(num#num->bool)->num)
          {(p:num),(q:num) | (p:num) IN
                             {(i:num) | (i:num) IN (s:num->bool) /\
                                        (n:num) <= (i:num)} /\
                             (q:num) IN
                             {(i:num) | (i:num) IN (s:num->bool) /\
                                        (n:num) <= (i:num)} /\
                             (p:num) < (q:num) /\
                             (real_lt:real->real->bool)
                             ((real_mul:real->real->real)
                              ((a:num->real) (p:num))
                             ((a:num->real) (q:num)))
                             ((real_of_num:num->real)0) /\
                             (!(i:num).
                                  (i:num) IN
                                  {(i:num) | (i:num) IN (s:num->bool) /\
                                             (n:num) <= (i:num)} /\
                                  (p:num) < (i:num) /\
                                  (i:num) < (q:num)
                                  ==> (a:num->real) (i:num) =
                                      (real_of_num:num->real)0)} [87]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [variation]),87;
|miz}));;

let VARIATION_SPLIT_NUMSEG = Miz3_inline.prove
 (`!a m n p. n IN m..p /\ ~(a n = &0)
             ==> variation(m..p) a = variation(m..n) a + variation(n..p) a`,
  ("@binding:100/descartes.ml:70:4:VARIATION_SPLIT_NUMSEG:0", {miz|!(a:num->real) (m:num) (n:num) (p:num).
    (n:num) IN (m:num)..(p:num) /\
    ~((a:num->real) (n:num) = (real_of_num:num->real)0)
    ==> (variation:(num->bool)->(num->real)->num) ((m:num)..(p:num))
        (a:num->real) =
        (variation:(num->bool)->(num->real)->num) ((m:num)..(n:num))
        (a:num->real) +
        (variation:(num->bool)->(num->real)->num) ((n:num)..(p:num))
        (a:num->real) [1]
proof
  !(m:num) (n:num) (p:num) (a:num->real).
      (n:num) IN (m:num)..(p:num) /\
      ~((a:num->real) (n:num) = (real_of_num:num->real)0)
      ==> (variation:(num->bool)->(num->real)->num) ((m:num)..(p:num))
          (a:num->real) =
          (variation:(num->bool)->(num->real)->num) ((m:num)..(n:num))
          (a:num->real) +
          (variation:(num->bool)->(num->real)->num) ((n:num)..(p:num))
          (a:num->real) [2]
  proof
    let m n p be num;
    let a be num->real;
    (n:num) IN (m:num)..(p:num) /\
    ~((a:num->real) (n:num) = (real_of_num:num->real)0)
    ==> (variation:(num->bool)->(num->real)->num) ((m:num)..(p:num))
    (a:num->real) =
    (variation:(num->bool)->(num->real)->num) ((m:num)..(n:num))
    (a:num->real) +
    (variation:(num->bool)->(num->real)->num) ((n:num)..(p:num))
    (a:num->real) [3]
    proof
      assume (n:num) IN (m:num)..(p:num) /\
             ~((a:num->real) (n:num) = (real_of_num:num->real)0) [4];
      ((m:num) <= (n:num) /\ (n:num) <= (p:num)) /\
      ~((a:num->real) (n:num) = (real_of_num:num->real)0)
      ==> (!(x:num).
               (((m:num) <= (x:num) /\ (x:num) <= (p:num)) /\
                (x:num) <= (n:num)) =
               ((m:num) <= (x:num) /\ (x:num) <= (n:num))) [5]
      proof
        assume ((m:num) <= (n:num) /\ (n:num) <= (p:num)) /\
               ~((a:num->real) (n:num) = (real_of_num:num->real)0) [6];
      qed by MIZ3_HOL_CONTEXT [""] (ASM_ARITH_TAC),6;
      !(x:num).
          (((m:num) <= (x:num) /\ (x:num) <= (p:num)) /\
           (x:num) <= (n:num)) =
          ((m:num) <= (x:num) /\ (x:num) <= (n:num)) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IN_NUMSEG])),4,5;
      {(i:num) | (i:num) IN (m:num)..(p:num) /\ (i:num) <= (n:num)} =
      (m:num)..(n:num) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_NUMSEG]),4,7;
      (variation:(num->bool)->(num->real)->num)
      {(i:num) | (i:num) IN (m:num)..(p:num) /\ (i:num) <= (n:num)} =
      (variation:(num->bool)->(num->real)->num) ((m:num)..(n:num)) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),4,8;
      (variation:(num->bool)->(num->real)->num)
      {(i:num) | (i:num) IN (m:num)..(p:num) /\ (i:num) <= (n:num)}
      (a:num->real) =
      (variation:(num->bool)->(num->real)->num) ((m:num)..(n:num))
      (a:num->real) [10] by MIZ3_HOL_BRANCHES [""] 1 (AP_THM_TAC),4,9;
      ((m:num) <= (n:num) /\ (n:num) <= (p:num)) /\
      ~((a:num->real) (n:num) = (real_of_num:num->real)0)
      ==> (!(x:num).
               (((m:num) <= (x:num) /\ (x:num) <= (p:num)) /\
                (n:num) <= (x:num)) =
               ((n:num) <= (x:num) /\ (x:num) <= (p:num))) [11]
      proof
        assume ((m:num) <= (n:num) /\ (n:num) <= (p:num)) /\
               ~((a:num->real) (n:num) = (real_of_num:num->real)0) [12];
      qed by MIZ3_HOL_CONTEXT [""] (ASM_ARITH_TAC),12;
      !(x:num).
          (((m:num) <= (x:num) /\ (x:num) <= (p:num)) /\
           (n:num) <= (x:num)) =
          ((n:num) <= (x:num) /\ (x:num) <= (p:num)) [13]
        by MIZ3_HOL_BRANCHES [""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IN_NUMSEG])),4,11;
      {(i:num) | (i:num) IN (m:num)..(p:num) /\ (n:num) <= (i:num)} =
      (n:num)..(p:num) [14]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_NUMSEG]),4,13;
      (variation:(num->bool)->(num->real)->num)
      {(i:num) | (i:num) IN (m:num)..(p:num) /\ (n:num) <= (i:num)} =
      (variation:(num->bool)->(num->real)->num) ((n:num)..(p:num)) [15]
        by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),4,14;
      (variation:(num->bool)->(num->real)->num)
      {(i:num) | (i:num) IN (m:num)..(p:num) /\ (n:num) <= (i:num)}
      (a:num->real) =
      (variation:(num->bool)->(num->real)->num) ((n:num)..(p:num))
      (a:num->real) [16] by MIZ3_HOL_BRANCHES [""] 1 (AP_THM_TAC),4,15;
      (variation:(num->bool)->(num->real)->num)
      {(i:num) | (i:num) IN (m:num)..(p:num) /\ (i:num) <= (n:num)}
      (a:num->real) +
      (variation:(num->bool)->(num->real)->num)
      {(i:num) | (i:num) IN (m:num)..(p:num) /\ (n:num) <= (i:num)}
      (a:num->real) =
      (variation:(num->bool)->(num->real)->num) ((m:num)..(n:num))
      (a:num->real) +
      (variation:(num->bool)->(num->real)->num) ((n:num)..(p:num))
      (a:num->real) [17] by MIZ3_HOL_BRANCHES [""] 2 (BINOP_TAC),4,10,16;
      (variation:(num->bool)->(num->real)->num) ((m:num)..(p:num))
      (a:num->real) =
      (variation:(num->bool)->(num->real)->num)
      {(i:num) | (i:num) IN (m:num)..(p:num) /\ (i:num) <= (n:num)}
      (a:num->real) +
      (variation:(num->bool)->(num->real)->num)
      {(i:num) | (i:num) IN (m:num)..(p:num) /\ (n:num) <= (i:num)}
      (a:num->real)
      ==> (variation:(num->bool)->(num->real)->num) ((m:num)..(p:num))
          (a:num->real) =
          (variation:(num->bool)->(num->real)->num) ((m:num)..(n:num))
          (a:num->real) +
          (variation:(num->bool)->(num->real)->num) ((n:num)..(p:num))
          (a:num->real) [18]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN SUBST1_TAC),4,17;
      ((FINITE:(num->bool)->bool) ((m:num)..(p:num))
       ==> (variation:(num->bool)->(num->real)->num) ((m:num)..(p:num))
           (a:num->real) =
           (variation:(num->bool)->(num->real)->num)
           {(i:num) | (i:num) IN (m:num)..(p:num) /\ (i:num) <= (n:num)}
           (a:num->real) +
           (variation:(num->bool)->(num->real)->num)
           {(i:num) | (i:num) IN (m:num)..(p:num) /\ (n:num) <= (i:num)}
           (a:num->real))
      ==> (variation:(num->bool)->(num->real)->num) ((m:num)..(p:num))
          (a:num->real) =
          (variation:(num->bool)->(num->real)->num) ((m:num)..(n:num))
          (a:num->real) +
          (variation:(num->bool)->(num->real)->num) ((n:num)..(p:num))
          (a:num->real) [19]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FINITE_NUMSEG]),4,18;
    qed by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM
  ((o) MP_TAC
     (MATCH_MP
        (REWRITE_RULE
           [TAUT (parse_term "a /\\ b /\\ c ==> d <=> b /\\ c ==> a ==> d")]
           VARIATION_SPLIT)))),4,19;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let VARIATION_1 = Miz3_inline.prove
 (`!a n. variation {n} a = 0`,
  ("@binding:100/descartes.ml:81:4:VARIATION_1:0", {miz|forall a n. variation {n} a = 0
proof
  {p,q | false} = ({} :num#num->bool) [sufficient3] by REWRITE_TAC [EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; NOT_IN_EMPTY];
  (CARD :(num#num->bool)->num) {p,q | false} = 0 [sufficient2] by MATCH_MP_TAC (MESON [CARD_CLAUSES] `s = {} ==> CARD s = 0`), sufficient3;
  forall a n.
      (CARD :(num#num->bool)->num)
      {p,q | p = n /\
             q = n /\
             p < q /\
             a p * a q < &0 /\
             (forall i. i = n /\ p < i /\ i < q ==> a i = &0)} =
      0 [sufficient] by REWRITE_TAC
    [ARITH_RULE `p:num = n /\ q = n /\ p < q /\ X <=> F`], sufficient2;
qed by REWRITE_TAC [variation; IN_SING], sufficient;
|miz}));;

let VARIATION_2 = Miz3_inline.prove
 (`!a m n. variation {m,n} a = if a(m) * a(n) < &0 then 1 else 0`,
  ("@binding:100/descartes.ml:88:4:VARIATION_2:0", {miz|forall a m n. variation {m, n} a = (if a m * a n < &0 then 1 else 0)
proof
  let a be num->real;
  forall m. variation {m, m} a = (if a m * a m < &0 then 1 else 0) [branch] by REWRITE_TAC [INSERT_AC; VARIATION_1; GSYM REAL_NOT_LE; REAL_LE_SQUARE];
  forall m n.
      variation {m, n} a = (if a m * a n < &0 then 1 else 0) <=>
      variation {n, m} a = (if a n * a m < &0 then 1 else 0) [branch2] by REWRITE_TAC [INSERT_AC; REAL_MUL_SYM];
  forall m n.
      m < n ==> variation {m, n} a = (if a m * a n < &0 then 1 else 0) [branch3]
  proof
    let m n be num;
    assume m < n [hyp];
    CARD {p,q | (p = m /\ q = n) /\ a m * a n < &0} =
    (if a m * a n < &0 then 1 else 0) [sufficient6]
    proof
      cases;
      suppose a m * a n < &0 [case_hyp];
        CARD {p,q | p = m /\ q = n} = 1 [sufficient7] by (REWRITE_TAC [SET_RULE `{p,q | p = a /\ q = b} = {(a,b)}`] THEN SIMP_TAC [CARD_CLAUSES; FINITE_RULES; NOT_IN_EMPTY; ARITH]), hyp, case_hyp;
      qed by ASM_REWRITE_TAC [], hyp, case_hyp, sufficient7;
      suppose ~(a m * a n < &0) [case_hyp2];
        {p,q | false} = ({} :num#num->bool) [sufficient9] by SIMP_TAC [EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; NOT_IN_EMPTY];
        (CARD :(num#num->bool)->num) {p,q | false} = 0 [sufficient8] by MATCH_MP_TAC (MESON [CARD_CLAUSES] `s = {} ==> CARD s = 0`), sufficient9;
      qed by ASM_REWRITE_TAC [], hyp, case_hyp2, sufficient8;
    end;
    CARD
    {p,q | (p = m /\ q = n) /\
           a m * a n < &0 /\
           (forall i. (i = m \/ i = n) /\ m < i /\ i < n ==> a i = &0)} =
    (if a m * a n < &0 then 1 else 0) [sufficient5] by REWRITE_TAC
      [ARITH_RULE `(i:num = m \/ i = n) /\ m < i /\ i < n <=> F`], sufficient6;
    CARD
    {p,q | (p = m /\ q = n) /\
           a p * a q < &0 /\
           (forall i. (i = m \/ i = n) /\ p < i /\ i < q ==> a i = &0)} =
    (if a m * a n < &0 then 1 else 0) [sufficient4] by REWRITE_TAC
      [MESON []
         `(p = m /\ q = n) /\ X p q <=>
                             (p = m /\ q = n) /\ X m n`], sufficient5;
    CARD
    {p,q | ((p = m \/ p = n) /\ (q = m \/ q = n) /\ p < q) /\
           a p * a q < &0 /\
           (forall i. (i = m \/ i = n) /\ p < i /\ i < q ==> a i = &0)} =
    (if a m * a n < &0 then 1 else 0) [sufficient3] by ASM_SIMP_TAC
      [ARITH_RULE
         `m:num < n
          ==> ((p = m \/ p = n) /\ (q = m \/ q = n) /\ p < q <=>
               p = m /\ q = n)`], hyp, sufficient4;
    CARD
    {p,q | (p = m \/ p = n) /\
           (q = m \/ q = n) /\
           p < q /\
           a p * a q < &0 /\
           (forall i. (i = m \/ i = n) /\ p < i /\ i < q ==> a i = &0)} =
    (if a m * a n < &0 then 1 else 0) [sufficient2] by ONCE_REWRITE_TAC
      [TAUT
         `a /\ b /\ c /\ d /\ e <=> (a /\ b /\ c) /\ d /\ e`], sufficient3;
  qed by REWRITE_TAC [variation; IN_INSERT; NOT_IN_EMPTY], sufficient2;
  (forall m. variation {m, m} a = (if a m * a m < &0 then 1 else 0)) /\
  (forall m n.
       variation {m, n} a = (if a m * a n < &0 then 1 else 0) <=>
       variation {n, m} a = (if a n * a m < &0 then 1 else 0)) /\
  (forall m n.
       m < n ==> variation {m, n} a = (if a m * a n < &0 then 1 else 0)) [sufficient] by REPEAT CONJ_TAC, branch, branch2, branch3;
qed by MATCH_MP_TAC WLOG_LT, sufficient;
|miz}));;

let VARIATION_3 = Miz3_inline.prove
 (`!a m n p.
        m < n /\ n < p
        ==> variation {m,n,p} a = if a(n) = &0 then variation{m,p} a
                                  else variation {m,n} a + variation{n,p} a`,
  ("@binding:100/descartes.ml:109:4:VARIATION_3:0", {miz|forall a m n p.
    m < n /\ n < p
    ==> variation {m, n, p} a =
        (if a n = &0
         then variation {m, p} a
         else variation {m, n} a + variation {n, p} a)
proof
  let a be num->real;
  let m n p be num;
  assume m < n /\ n < p [hyp];
  cases;
  suppose a n = &0 [case_hyp];
    {m, p} SUBSET {m, n, p} /\
    (forall i. i IN {m, n, p} DIFF {m, p} ==> a i = &0) [sufficient] by ASM SET_TAC [], hyp, case_hyp;
    variation {m, n, p} a = variation {m, p} a [reduced] by MATCH_MP_TAC VARIATION_SUBSET, sufficient;
  qed by REWRITE_TAC, case_hyp, reduced;
  suppose ~(a n = &0) [case_hyp2];
    variation {i | (i = m \/ i = n \/ i = p) /\ i <= n} a =
    variation {m, n} a [first]
    proof
      {i | (i = m \/ i = n \/ i = p) /\ i <= n} = {m, n} [sufficient6] by (REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN ASM_ARITH_TAC), hyp, case_hyp2;
      variation {i | (i = m \/ i = n \/ i = p) /\ i <= n} = variation {m, n} [sufficient5] by AP_TERM_TAC, sufficient6;
    qed by AP_THM_TAC, hyp, case_hyp2, sufficient5;
    variation {i | (i = m \/ i = n \/ i = p) /\ n <= i} a =
    variation {n, p} a [second]
    proof
      {i | (i = m \/ i = n \/ i = p) /\ n <= i} = {n, p} [sufficient8] by (REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN ASM_ARITH_TAC), hyp, case_hyp2;
      variation {i | (i = m \/ i = n \/ i = p) /\ n <= i} = variation {n, p} [sufficient7] by AP_TERM_TAC, sufficient8;
    qed by AP_THM_TAC, hyp, case_hyp2, sufficient7;
    variation {i | (i = m \/ i = n \/ i = p) /\ i <= n} a +
    variation {i | (i = m \/ i = n \/ i = p) /\ n <= i} a =
    variation {m, n} a + variation {n, p} a [sufficient4] by BINOP_TAC, hyp, case_hyp2, first, second;
    variation {m, n, p} a =
    variation {i | (i = m \/ i = n \/ i = p) /\ i <= n} a +
    variation {i | (i = m \/ i = n \/ i = p) /\ n <= i} a
    ==> variation {i | (i = m \/ i = n \/ i = p) /\ i <= n} a +
        variation {i | (i = m \/ i = n \/ i = p) /\ n <= i} a =
        variation {m, n} a + variation {n, p} a [sufficient3] by DISCH_THEN SUBST1_TAC, hyp, case_hyp2, sufficient4;
    (FINITE {m, n, p} /\ n IN {m, n, p} /\ ~(a n = &0)
     ==> variation {m, n, p} a =
         variation {i | i IN {m, n, p} /\ i <= n} a +
         variation {i | i IN {m, n, p} /\ n <= i} a)
    ==> variation {m, n, p} a = variation {m, n} a + variation {n, p} a [sufficient2] by ASM_SIMP_TAC [FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY], hyp, case_hyp2, sufficient3;
    variation {m, n, p} a = variation {m, n} a + variation {n, p} a [reduced2] by MP_TAC
      (ISPECL
         [`a:num->real`; `{m:num,n,p}`; `n:num`]
         VARIATION_SPLIT), hyp, case_hyp2, sufficient2;
  qed by REWRITE_TAC, case_hyp2, reduced2;
end;
|miz}));;

let VARIATION_OFFSET = Miz3_inline.prove
 (`!p m n a. variation(m+p..n+p) a = variation(m..n) (\i. a(i + p))`,
  ("@binding:100/descartes.ml:122:4:VARIATION_OFFSET:0", {miz|forall p m n a.
    variation (m + p..n + p) a = variation (m..n) (\i. a (i + p))
proof
  let p m n be num;
  let a be num->real;
  now [branch]
    let q p' be num;
    assume m + p <= p' [hyp];
    assume p' <= n + p [hyp2];
    assume m + p <= q [hyp3];
    assume q <= n + p [hyp4];
    assume p' < q [hyp5];
    assume a p' * a q < &0 [hyp6];
    assume forall i. (m + p <= i /\ i <= n + p) /\ p' < i /\ i < q ==> a i = &0 [hyp7];
    thus m <= p' - p by TRY ASM_ARITH_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
  end;
  now [branch2]
    let q p' be num;
    assume m + p <= p' [hyp8];
    assume p' <= n + p [hyp9];
    assume m + p <= q [hyp10];
    assume q <= n + p [hyp11];
    assume p' < q [hyp12];
    assume a p' * a q < &0 [hyp13];
    assume forall i. (m + p <= i /\ i <= n + p) /\ p' < i /\ i < q ==> a i = &0 [hyp14];
    thus p' - p <= n by TRY ASM_ARITH_TAC, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14;
  end;
  now [branch3]
    let p' q be num;
    assume m + p <= p' [hyp15];
    assume p' <= n + p [hyp16];
    assume m + p <= q [hyp17];
    assume q <= n + p [hyp18];
    assume p' < q [hyp19];
    assume a p' * a q < &0 [hyp20];
    assume forall i. (m + p <= i /\ i <= n + p) /\ p' < i /\ i < q ==> a i = &0 [hyp21];
    thus m <= q - p by TRY ASM_ARITH_TAC, hyp15, hyp16, hyp17, hyp18, hyp19, hyp20, hyp21;
  end;
  now [branch4]
    let p' q be num;
    assume m + p <= p' [hyp22];
    assume p' <= n + p [hyp23];
    assume m + p <= q [hyp24];
    assume q <= n + p [hyp25];
    assume p' < q [hyp26];
    assume a p' * a q < &0 [hyp27];
    assume forall i. (m + p <= i /\ i <= n + p) /\ p' < i /\ i < q ==> a i = &0 [hyp28];
    thus q - p <= n by TRY ASM_ARITH_TAC, hyp22, hyp23, hyp24, hyp25, hyp26, hyp27, hyp28;
  end;
  now [branch5]
    let p' q be num;
    assume m + p <= p' [hyp29];
    assume p' <= n + p [hyp30];
    assume m + p <= q [hyp31];
    assume q <= n + p [hyp32];
    assume p' < q [hyp33];
    assume a p' * a q < &0 [hyp34];
    assume forall i. (m + p <= i /\ i <= n + p) /\ p' < i /\ i < q ==> a i = &0 [hyp35];
    thus p' - p < q - p by TRY ASM_ARITH_TAC, hyp29, hyp30, hyp31, hyp32, hyp33, hyp34, hyp35;
  end;
  now [branch6]
    let p' q be num;
    assume m + p <= p' [hyp36];
    assume p' <= n + p [hyp37];
    assume m + p <= q [hyp38];
    assume q <= n + p [hyp39];
    assume p' < q [hyp40];
    assume a p' * a q < &0 [hyp41];
    assume forall i. (m + p <= i /\ i <= n + p) /\ p' < i /\ i < q ==> a i = &0 [hyp42];
    thus a (p' - p + p) * a (q - p + p) < &0
    proof
      a (p' - p + p) = a p' [first] by (AP_TERM_TAC THEN ASM_ARITH_TAC), hyp36, hyp37, hyp38, hyp39, hyp40, hyp42;
      a (q - p + p) = a q [second] by (AP_TERM_TAC THEN ASM_ARITH_TAC), hyp36, hyp37, hyp38, hyp39, hyp40, hyp42;
      a (p' - p + p) * a (q - p + p) = a p' * a q [sufficient8] by BINOP_TAC, hyp36, hyp37, hyp38, hyp39, hyp40, hyp42, first, second;
    qed by FIRST_X_ASSUM
      ((o) MATCH_MP_TAC
         (MATCH_MP (REAL_ARITH `y < &0 ==> x = y ==> x < &0`))), hyp36, hyp37, hyp38, hyp39, hyp40, hyp41, hyp42, sufficient8;
  end;
  now [branch7]
    let q p' i be num;
    assume m + p <= p' [hyp43];
    assume p' <= n + p [hyp44];
    assume m + p <= q [hyp45];
    assume q <= n + p [hyp46];
    assume p' < q [hyp47];
    assume a p' * a q < &0 [hyp48];
    assume forall i. (m + p <= i /\ i <= n + p) /\ p' < i /\ i < q ==> a i = &0 [hyp49];
    assume m <= i [hyp50];
    assume i <= n [hyp51];
    assume p' - p < i [hyp52];
    assume i < q - p [hyp53];
    thus a (i + p) = &0
    proof
      (m + p <= i + p /\ i + p <= n + p) /\ p' < i + p /\ i + p < q [sufficient9] by ASM_ARITH_TAC, hyp43, hyp44, hyp45, hyp46, hyp47, hyp48, hyp50, hyp51, hyp52, hyp53;
    qed by FIRST_X_ASSUM MATCH_MP_TAC, hyp43, hyp44, hyp45, hyp46, hyp47, hyp48, hyp49, hyp50, hyp51, hyp52, hyp53, sufficient9;
  end;
  now [branch8]
    let q p' be num;
    assume m + p <= p' [hyp54];
    assume p' <= n + p [hyp55];
    assume m + p <= q [hyp56];
    assume q <= n + p [hyp57];
    assume p' < q [hyp58];
    assume a p' * a q < &0 [hyp59];
    assume forall i. (m + p <= i /\ i <= n + p) /\ p' < i /\ i < q ==> a i = &0 [hyp60];
    thus p' - p + p = p' by TRY ASM_ARITH_TAC, hyp54, hyp55, hyp56, hyp57, hyp58, hyp59, hyp60;
  end;
  now [branch9]
    let p' q be num;
    assume m + p <= p' [hyp61];
    assume p' <= n + p [hyp62];
    assume m + p <= q [hyp63];
    assume q <= n + p [hyp64];
    assume p' < q [hyp65];
    assume a p' * a q < &0 [hyp66];
    assume forall i. (m + p <= i /\ i <= n + p) /\ p' < i /\ i < q ==> a i = &0 [hyp67];
    thus q - p + p = q by TRY ASM_ARITH_TAC, hyp61, hyp62, hyp63, hyp64, hyp65, hyp66, hyp67;
  end;
  now [branch10]
    let q p' be num;
    assume m <= p' [hyp68];
    assume p' <= n [hyp69];
    assume m <= q [hyp70];
    assume q <= n [hyp71];
    assume p' < q [hyp72];
    assume a (p' + p) * a (q + p) < &0 [hyp73];
    assume forall i. (m <= i /\ i <= n) /\ p' < i /\ i < q ==> a (i + p) = &0 [hyp74];
    thus m + p <= p' + p by TRY ASM_ARITH_TAC, hyp68, hyp69, hyp70, hyp71, hyp72, hyp73, hyp74;
  end;
  now [branch11]
    let q p' be num;
    assume m <= p' [hyp75];
    assume p' <= n [hyp76];
    assume m <= q [hyp77];
    assume q <= n [hyp78];
    assume p' < q [hyp79];
    assume a (p' + p) * a (q + p) < &0 [hyp80];
    assume forall i. (m <= i /\ i <= n) /\ p' < i /\ i < q ==> a (i + p) = &0 [hyp81];
    thus p' + p <= n + p by TRY ASM_ARITH_TAC, hyp75, hyp76, hyp77, hyp78, hyp79, hyp80, hyp81;
  end;
  now [branch12]
    let p' q be num;
    assume m <= p' [hyp82];
    assume p' <= n [hyp83];
    assume m <= q [hyp84];
    assume q <= n [hyp85];
    assume p' < q [hyp86];
    assume a (p' + p) * a (q + p) < &0 [hyp87];
    assume forall i. (m <= i /\ i <= n) /\ p' < i /\ i < q ==> a (i + p) = &0 [hyp88];
    thus m + p <= q + p by TRY ASM_ARITH_TAC, hyp82, hyp83, hyp84, hyp85, hyp86, hyp87, hyp88;
  end;
  now [branch13]
    let p' q be num;
    assume m <= p' [hyp89];
    assume p' <= n [hyp90];
    assume m <= q [hyp91];
    assume q <= n [hyp92];
    assume p' < q [hyp93];
    assume a (p' + p) * a (q + p) < &0 [hyp94];
    assume forall i. (m <= i /\ i <= n) /\ p' < i /\ i < q ==> a (i + p) = &0 [hyp95];
    thus q + p <= n + p by TRY ASM_ARITH_TAC, hyp89, hyp90, hyp91, hyp92, hyp93, hyp94, hyp95;
  end;
  now [branch14]
    let p' q be num;
    assume m <= p' [hyp96];
    assume p' <= n [hyp97];
    assume m <= q [hyp98];
    assume q <= n [hyp99];
    assume p' < q [hyp100];
    assume a (p' + p) * a (q + p) < &0 [hyp101];
    assume forall i. (m <= i /\ i <= n) /\ p' < i /\ i < q ==> a (i + p) = &0 [hyp102];
    thus p' + p < q + p by TRY ASM_ARITH_TAC, hyp96, hyp97, hyp98, hyp99, hyp100, hyp101, hyp102;
  end;
  now [branch15]
    let q p' i be num;
    assume m <= p' [hyp103];
    assume p' <= n [hyp104];
    assume m <= q [hyp105];
    assume q <= n [hyp106];
    assume p' < q [hyp107];
    assume a (p' + p) * a (q + p) < &0 [hyp108];
    assume forall i. (m <= i /\ i <= n) /\ p' < i /\ i < q ==> a (i + p) = &0 [hyp109];
    assume m + p <= i [hyp110];
    assume i <= n + p [hyp111];
    assume p' + p < i [hyp112];
    assume i < q + p [hyp113];
    thus a i = &0
    proof
      (m <= i - p /\ i - p <= n) /\ p' < i - p /\ i - p < q
      ==> a (i - p + p) = &0 [fact] by SPEC `i - p:num`, hyp109;
      (m <= i - p /\ i - p <= n) /\ p' < i - p /\ i - p < q [first2] by ASM_ARITH_TAC, hyp103, hyp104, hyp105, hyp106, hyp107, hyp108, hyp110, hyp111, hyp112, hyp113;
      a (i - p + p) = &0 ==> a i = &0 [second2]
      proof
        a (i - p + p) = a i [sufficient13] by (AP_TERM_TAC THEN ASM_ARITH_TAC), hyp103, hyp104, hyp105, hyp106, hyp107, hyp108, hyp110, hyp111, hyp112, hyp113;
        (=) (a (i - p + p)) = (=) (a i) [sufficient12] by AP_TERM_TAC, sufficient13;
        a (i - p + p) = &0 <=> a i = &0 [sufficient11] by AP_THM_TAC, hyp103, hyp104, hyp105, hyp106, hyp107, hyp108, hyp110, hyp111, hyp112, hyp113, sufficient12;
      qed by MATCH_MP_TAC EQ_IMP, sufficient11;
      ((m <= i - p /\ i - p <= n) /\ p' < i - p /\ i - p < q
       ==> a (i - p + p) = &0)
      ==> a i = &0 [sufficient10] by ANTS_TAC, hyp103, hyp104, hyp105, hyp106, hyp107, hyp108, hyp110, hyp111, hyp112, hyp113, first2, second2;
    qed by MATCH_MP_TAC, sufficient10, fact;
  end;
  now [branch16]
    let q p' be num;
    assume m <= p' [hyp114];
    assume p' <= n [hyp115];
    assume m <= q [hyp116];
    assume q <= n [hyp117];
    assume p' < q [hyp118];
    assume a (p' + p) * a (q + p) < &0 [hyp119];
    assume forall i. (m <= i /\ i <= n) /\ p' < i /\ i < q ==> a (i + p) = &0 [hyp120];
    thus (p' + p) - p = p' by TRY ASM_ARITH_TAC, hyp114, hyp115, hyp116, hyp117, hyp118, hyp119, hyp120;
  end;
  now [branch17]
    let p' q be num;
    assume m <= p' [hyp121];
    assume p' <= n [hyp122];
    assume m <= q [hyp123];
    assume q <= n [hyp124];
    assume p' < q [hyp125];
    assume a (p' + p) * a (q + p) < &0 [hyp126];
    assume forall i. (m <= i /\ i <= n) /\ p' < i /\ i < q ==> a (i + p) = &0 [hyp127];
    thus (q + p) - p = q by TRY ASM_ARITH_TAC, hyp121, hyp122, hyp123, hyp124, hyp125, hyp126, hyp127;
  end;
  (forall p' q.
       (m + p <= p' /\ p' <= n + p) /\
       (m + p <= q /\ q <= n + p) /\
       p' < q /\
       a p' * a q < &0 /\
       (forall i.
            (m + p <= i /\ i <= n + p) /\ p' < i /\ i < q ==> a i = &0)
       ==> ((m <= p' - p /\ p' - p <= n) /\
            (m <= q - p /\ q - p <= n) /\
            p' - p < q - p /\
            a (p' - p + p) * a (q - p + p) < &0 /\
            (forall i.
                 (m <= i /\ i <= n) /\ p' - p < i /\ i < q - p
                 ==> a (i + p) = &0)) /\
           p' - p + p = p' /\
           q - p + p = q) /\
  (forall p' q.
       (m <= p' /\ p' <= n) /\
       (m <= q /\ q <= n) /\
       p' < q /\
       a (p' + p) * a (q + p) < &0 /\
       (forall i.
            (m <= i /\ i <= n) /\ p' < i /\ i < q ==> a (i + p) = &0)
       ==> ((m + p <= p' + p /\ p' + p <= n + p) /\
            (m + p <= q + p /\ q + p <= n + p) /\
            p' + p < q + p /\
            (forall i.
                 (m + p <= i /\ i <= n + p) /\ p' + p < i /\ i < q + p
                 ==> a i = &0)) /\
           (p' + p) - p = p' /\
           (q + p) - p = q) [sufficient7] by REPEAT STRIP_TAC, branch, branch2, branch3, branch4, branch5, branch6, branch7, branch8, branch9, branch10, branch11, branch12, branch13, branch14, branch15, branch16, branch17;
  (forall p' q.
       p' IN m + p..n + p /\
       q IN m + p..n + p /\
       p' < q /\
       a p' * a q < &0 /\
       (forall i. i IN m + p..n + p /\ p' < i /\ i < q ==> a i = &0)
       ==> (p' - p IN m..n /\
            q - p IN m..n /\
            p' - p < q - p /\
            a (p' - p + p) * a (q - p + p) < &0 /\
            (forall i.
                 i IN m..n /\ p' - p < i /\ i < q - p ==> a (i + p) = &0)) /\
           p' - p + p,q - p + p = p',q) /\
  (forall p' q.
       p' IN m..n /\
       q IN m..n /\
       p' < q /\
       a (p' + p) * a (q + p) < &0 /\
       (forall i. i IN m..n /\ p' < i /\ i < q ==> a (i + p) = &0)
       ==> (p' + p IN m + p..n + p /\
            q + p IN m + p..n + p /\
            p' + p < q + p /\
            (forall i.
                 i IN m + p..n + p /\ p' + p < i /\ i < q + p
                 ==> a i = &0)) /\
           (p' + p) - p,(q + p) - p = p',q) [sufficient6] by REWRITE_TAC [IN_NUMSEG; PAIR_EQ], sufficient7;
  (FINITE
   {p',q | p' IN m + p..n + p /\
           q IN m + p..n + p /\
           p' < q /\
           a p' * a q < &0 /\
           (forall i. i IN m + p..n + p /\ p' < i /\ i < q ==> a i = &0)} \/
   FINITE
   {p',q | p' IN m..n /\
           q IN m..n /\
           p' < q /\
           a (p' + p) * a (q + p) < &0 /\
           (forall i. i IN m..n /\ p' < i /\ i < q ==> a (i + p) = &0)}) /\
  (forall p' q.
       p' IN m + p..n + p /\
       q IN m + p..n + p /\
       p' < q /\
       a p' * a q < &0 /\
       (forall i. i IN m + p..n + p /\ p' < i /\ i < q ==> a i = &0)
       ==> (p' - p IN m..n /\
            q - p IN m..n /\
            p' - p < q - p /\
            a (p' - p + p) * a (q - p + p) < &0 /\
            (forall i.
                 i IN m..n /\ p' - p < i /\ i < q - p ==> a (i + p) = &0)) /\
           p' - p + p,q - p + p = p',q) /\
  (forall p' q.
       p' IN m..n /\
       q IN m..n /\
       p' < q /\
       a (p' + p) * a (q + p) < &0 /\
       (forall i. i IN m..n /\ p' < i /\ i < q ==> a (i + p) = &0)
       ==> (p' + p IN m + p..n + p /\
            q + p IN m + p..n + p /\
            p' + p < q + p /\
            a (p' + p) * a (q + p) < &0 /\
            (forall i.
                 i IN m + p..n + p /\ p' + p < i /\ i < q + p
                 ==> a i = &0)) /\
           (p' + p) - p,(q + p) - p = p',q) [sufficient5] by SIMP_TAC [VARIATION_SET_FINITE; FINITE_NUMSEG], sufficient6;
  (FINITE
   {p',q | p' IN m + p..n + p /\
           q IN m + p..n + p /\
           p' < q /\
           a p' * a q < &0 /\
           (forall i. i IN m + p..n + p /\ p' < i /\ i < q ==> a i = &0)} \/
   FINITE
   {p',q | p' IN m..n /\
           q IN m..n /\
           p' < q /\
           a (p' + p) * a (q + p) < &0 /\
           (forall i. i IN m..n /\ p' < i /\ i < q ==> a (i + p) = &0)}) /\
  (forall p' q.
       p' IN m + p..n + p /\
       q IN m + p..n + p /\
       p' < q /\
       a p' * a q < &0 /\
       (forall i. i IN m + p..n + p /\ p' < i /\ i < q ==> a i = &0)
       ==> p' - p,q - p IN
           {p',q | p' IN m..n /\
                   q IN m..n /\
                   p' < q /\
                   a (p' + p) * a (q + p) < &0 /\
                   (forall i.
                        i IN m..n /\ p' < i /\ i < q ==> a (i + p) = &0)} /\
           p' - p + p,q - p + p = p',q) /\
  (forall p' q.
       p' IN m..n /\
       q IN m..n /\
       p' < q /\
       a (p' + p) * a (q + p) < &0 /\
       (forall i. i IN m..n /\ p' < i /\ i < q ==> a (i + p) = &0)
       ==> p' + p,q + p IN
           {p',q | p' IN m + p..n + p /\
                   q IN m + p..n + p /\
                   p' < q /\
                   a p' * a q < &0 /\
                   (forall i.
                        i IN m + p..n + p /\ p' < i /\ i < q ==> a i = &0)} /\
           (p' + p) - p,(q + p) - p = p',q) [sufficient4] by REWRITE_TAC [IN_ELIM_PAIR_THM], sufficient5;
  (FINITE
   {p',q | p' IN m + p..n + p /\
           q IN m + p..n + p /\
           p' < q /\
           a p' * a q < &0 /\
           (forall i. i IN m + p..n + p /\ p' < i /\ i < q ==> a i = &0)} \/
   FINITE
   {p',q | p' IN m..n /\
           q IN m..n /\
           p' < q /\
           a (p' + p) * a (q + p) < &0 /\
           (forall i. i IN m..n /\ p' < i /\ i < q ==> a (i + p) = &0)}) /\
  (forall x.
       x IN
       {p',q | p' IN m + p..n + p /\
               q IN m + p..n + p /\
               p' < q /\
               a p' * a q < &0 /\
               (forall i.
                    i IN m + p..n + p /\ p' < i /\ i < q ==> a i = &0)}
       ==> (\(i,j). i - p,j - p) x IN
           {p',q | p' IN m..n /\
                   q IN m..n /\
                   p' < q /\
                   a (p' + p) * a (q + p) < &0 /\
                   (forall i.
                        i IN m..n /\ p' < i /\ i < q ==> a (i + p) = &0)} /\
           (\(i,j). i + p,j + p) ((\(i,j). i - p,j - p) x) = x) /\
  (forall y.
       y IN
       {p',q | p' IN m..n /\
               q IN m..n /\
               p' < q /\
               a (p' + p) * a (q + p) < &0 /\
               (forall i.
                    i IN m..n /\ p' < i /\ i < q ==> a (i + p) = &0)}
       ==> (\(i,j). i + p,j + p) y IN
           {p',q | p' IN m + p..n + p /\
                   q IN m + p..n + p /\
                   p' < q /\
                   a p' * a q < &0 /\
                   (forall i.
                        i IN m + p..n + p /\ p' < i /\ i < q ==> a i = &0)} /\
           (\(i,j). i - p,j - p) ((\(i,j). i + p,j + p) y) = y) [sufficient3] by REWRITE_TAC [FORALL_IN_GSPEC], sufficient4;
  exists f g.
      (FINITE
       {p',q | p' IN m + p..n + p /\
               q IN m + p..n + p /\
               p' < q /\
               a p' * a q < &0 /\
               (forall i.
                    i IN m + p..n + p /\ p' < i /\ i < q ==> a i = &0)} \/
       FINITE
       {p',q | p' IN m..n /\
               q IN m..n /\
               p' < q /\
               a (p' + p) * a (q + p) < &0 /\
               (forall i.
                    i IN m..n /\ p' < i /\ i < q ==> a (i + p) = &0)}) /\
      (forall x.
           x IN
           {p',q | p' IN m + p..n + p /\
                   q IN m + p..n + p /\
                   p' < q /\
                   a p' * a q < &0 /\
                   (forall i.
                        i IN m + p..n + p /\ p' < i /\ i < q ==> a i = &0)}
           ==> f x IN
               {p',q | p' IN m..n /\
                       q IN m..n /\
                       p' < q /\
                       a (p' + p) * a (q + p) < &0 /\
                       (forall i.
                            i IN m..n /\ p' < i /\ i < q
                            ==> a (i + p) = &0)} /\
               g (f x) = x) /\
      (forall y.
           y IN
           {p',q | p' IN m..n /\
                   q IN m..n /\
                   p' < q /\
                   a (p' + p) * a (q + p) < &0 /\
                   (forall i.
                        i IN m..n /\ p' < i /\ i < q ==> a (i + p) = &0)}
           ==> g y IN
               {p',q | p' IN m + p..n + p /\
                       q IN m + p..n + p /\
                       p' < q /\
                       a p' * a q < &0 /\
                       (forall i.
                            i IN m + p..n + p /\ p' < i /\ i < q
                            ==> a i = &0)} /\
               f (g y) = y) [sufficient2] by MAP_EVERY EXISTS_TAC
    [`\(i:num,j). i - p,j - p`;
    `\(i:num,j). i + p,j + p`], sufficient3;
  CARD
  {p',q | p' IN m + p..n + p /\
          q IN m + p..n + p /\
          p' < q /\
          a p' * a q < &0 /\
          (forall i. i IN m + p..n + p /\ p' < i /\ i < q ==> a i = &0)} =
  CARD
  {p',q | p' IN m..n /\
          q IN m..n /\
          p' < q /\
          a (p' + p) * a (q + p) < &0 /\
          (forall i. i IN m..n /\ p' < i /\ i < q ==> a (i + p) = &0)} [sufficient] by MATCH_MP_TAC BIJECTIONS_CARD_EQ, sufficient2;
qed by REWRITE_TAC [variation], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The crucial lemma (roughly Lemma 2 in the paper).                         *)
(* ------------------------------------------------------------------------- *)

let ARTHAN_LEMMA = Miz3_inline.prove
 (`!n a b.
        ~(a n = &0) /\ (b n = &0) /\ (!m. sum(0..m) a = b m)
        ==> ?d. ODD d /\ variation (0..n) a = variation (0..n) b + d`,
  ("@binding:100/descartes.ml:143:4:ARTHAN_LEMMA:0", {miz|!n a b.
        ~(a n = &0) /\ (b n = &0) /\ (!m. sum(0..m) a = b m)
        ==> ?d. ODD d /\ variation (0..n) a = variation (0..n) b + d by exec_tactic "MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN\n  DISCH_THEN(LABEL_TAC \"*\") THEN\n  REPEAT STRIP_TAC THEN ASM_CASES_TAC `n = 0` THENL\n   [FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN\n    ASM_REWRITE_TAC[SUM_SING_NUMSEG] THEN\n    ASM_MESON_TAC[];\n    ALL_TAC] THEN\n  FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP (ARITH_RULE\n   `~(n = 0) ==> n = 1 \\/ 2 <= n`))\n  THENL\n   [FIRST_X_ASSUM SUBST_ALL_TAC THEN EXISTS_TAC `1` THEN\n    CONV_TAC NUM_REDUCE_CONV THEN\n    CONV_TAC(ONCE_DEPTH_CONV NUMSEG_CONV) THEN\n    REWRITE_TAC[VARIATION_2; OPPOSITE_SIGNS] THEN\n    FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `0` th) THEN MP_TAC(SPEC `1` th)) THEN\n    SIMP_TAC[num_CONV `1`; SUM_CLAUSES_NUMSEG] THEN\n    CONV_TAC NUM_REDUCE_CONV THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN\n    ASM_ARITH_TAC;\n    ALL_TAC] THEN\n  SUBGOAL_THEN `?p. 1 < p /\\ p <= n /\\ ~(a p = &0)` MP_TAC THENL\n   [ASM_MESON_TAC[ARITH_RULE `2 <= n ==> 1 < n`; LE_REFL];\n    GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN\n    REWRITE_TAC[TAUT `a ==> ~(b /\\ c /\\ ~d) <=> a /\\ b /\\ c ==> d`] THEN\n    STRIP_TAC] THEN\n  REMOVE_THEN \"*\" (MP_TAC o SPEC `n - 1`) THEN\n  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN DISCH_THEN(MP_TAC o SPECL\n   [`(\\i. if i + 1 = 1 then a 0 + a 1 else a(i + 1)):num->real`;\n    `(\\i. b(i + 1)):num->real`]) THEN\n  ASM_SIMP_TAC[ARITH_RULE `2 <= n ==> ~(n = 1) /\\ n - 1 + 1 = n`] THEN\n  REWRITE_TAC[GSYM(SPEC `1` VARIATION_OFFSET)] THEN ANTS_TAC THENL\n   [X_GEN_TAC `m:num` THEN MATCH_MP_TAC EQ_TRANS THEN\n    EXISTS_TAC `sum(0..m+1) a` THEN CONJ_TAC THENL\n     [SIMP_TAC[SUM_CLAUSES_LEFT; LE_0; ARITH_RULE `0 + 1 <= n + 1`] THEN\n      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_ADD_ASSOC] THEN\n      AP_TERM_TAC THEN REWRITE_TAC[ARITH_RULE `2 = 1 + 1`; SUM_OFFSET] THEN\n      MATCH_MP_TAC SUM_EQ_NUMSEG THEN ARITH_TAC;\n      ASM_REWRITE_TAC[]];\n    ABBREV_TAC `a':num->real = \\m. if m = 1 then a 0 + a 1 else a m` THEN\n    ASM_SIMP_TAC[ARITH_RULE\n     `2 <= n ==> n - 1 + 1 = n /\\ n - 1 - 1 + 1 = n - 1`] THEN\n    CONV_TAC NUM_REDUCE_CONV] THEN\n  SUBGOAL_THEN\n   `variation (1..n) a' = variation {1,p} a' + variation (p..n) a /\\\n    variation (0..n) a = variation {0,1,p} a + variation (p..n) a`\n   (CONJUNCTS_THEN SUBST1_TAC)\n  THENL\n   [CONJ_TAC THEN MATCH_MP_TAC EQ_TRANS THENL\n     [EXISTS_TAC `variation(1..p) a' + variation(p..n) a'`;\n      EXISTS_TAC `variation(0..p) a + variation(p..n) a`] THEN\n    (CONJ_TAC THENL\n      [MATCH_MP_TAC VARIATION_SPLIT_NUMSEG THEN EXPAND_TAC \"a'\" THEN\n       REWRITE_TAC[IN_NUMSEG] THEN ASM_ARITH_TAC;\n       BINOP_TAC THENL\n        [MATCH_MP_TAC VARIATION_SUBSET; MATCH_MP_TAC VARIATION_EQ] THEN\n       EXPAND_TAC \"a'\" THEN REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN\n       REWRITE_TAC[IN_NUMSEG] THEN TRY(GEN_TAC THEN ASM_ARITH_TAC) THEN\n       (CONJ_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[IN_DIFF]]) THEN\n       REWRITE_TAC[IN_NUMSEG; IN_INSERT; NOT_IN_EMPTY] THEN\n       REPEAT STRIP_TAC THEN TRY COND_CASES_TAC THEN\n       TRY(FIRST_X_ASSUM MATCH_MP_TAC) THEN ASM_ARITH_TAC]);\n    ALL_TAC] THEN\n  DISCH_THEN(X_CHOOSE_THEN `d:num` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN\n  REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_ADD] THEN\n  DISCH_THEN(ASSUME_TAC o MATCH_MP (INT_ARITH\n   `a + b:int = c + d ==> c = (a + b) - d`)) THEN\n  REWRITE_TAC[INT_ARITH `a + b:int = c + d <=> d = (a + b) - c`] THEN\n  ASM_CASES_TAC `a 0 + a 1 = &0` THENL\n   [SUBGOAL_THEN `!i. 0 < i /\\ i < p ==> b i = &0` ASSUME_TAC THENL\n     [REPEAT STRIP_TAC THEN\n      FIRST_X_ASSUM(SUBST1_TAC o SYM o SPEC `i:num`) THEN\n      ASM_SIMP_TAC[SUM_CLAUSES_LEFT; LE_0;\n                   ARITH_RULE `0 < i ==> 0 + 1 <= i`] THEN\n      CONV_TAC NUM_REDUCE_CONV THEN\n      ASM_REWRITE_TAC[REAL_ADD_ASSOC; REAL_ADD_LID] THEN\n      MATCH_MP_TAC SUM_EQ_0_NUMSEG THEN REPEAT STRIP_TAC THEN\n      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;\n      ALL_TAC] THEN\n    SUBGOAL_THEN `(b:num->real) p = a p` ASSUME_TAC THENL\n     [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [GSYM th]) THEN\n      SIMP_TAC[SUM_CLAUSES_RIGHT; ASSUME `1 < p`;\n                 ARITH_RULE `1 < p ==> 0 < p /\\ 0 <= p`] THEN\n      ASM_REWRITE_TAC[REAL_EQ_ADD_RCANCEL_0] THEN\n      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;\n      ALL_TAC] THEN\n    SUBGOAL_THEN `variation(0..n) b = variation {0,p} b + variation(1..n) b`\n    SUBST1_TAC THENL\n     [MATCH_MP_TAC EQ_TRANS THEN\n      EXISTS_TAC `variation(0..p) b + variation(p..n) b` THEN CONJ_TAC THENL\n       [MATCH_MP_TAC VARIATION_SPLIT_NUMSEG THEN REWRITE_TAC[IN_NUMSEG] THEN\n        CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN\n        FIRST_ASSUM(SUBST1_TAC o SYM o SPEC `p:num`) THEN\n        SIMP_TAC[SUM_CLAUSES_RIGHT; ASSUME `1 < p`;\n                 ARITH_RULE `1 < p ==> 0 < p /\\ 0 <= p`] THEN\n        ASM_REWRITE_TAC[] THEN\n        FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH\n         `~(ap = &0) ==> s = &0 ==> ~(s + ap = &0)`)) THEN\n        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;\n        BINOP_TAC THENL [ALL_TAC; CONV_TAC SYM_CONV] THEN\n        MATCH_MP_TAC VARIATION_SUBSET THEN\n        REWRITE_TAC[SUBSET; IN_DIFF; IN_NUMSEG; IN_INSERT; NOT_IN_EMPTY] THEN\n        (CONJ_TAC THENL [ASM_ARITH_TAC; REPEAT STRIP_TAC]) THEN\n        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];\n      ALL_TAC];\n    SUBGOAL_THEN `variation(0..n) b = variation {0,1} b + variation(1..n) b`\n    SUBST1_TAC THENL\n     [MATCH_MP_TAC EQ_TRANS THEN\n      EXISTS_TAC `variation(0..1) b + variation(1..n) b` THEN CONJ_TAC THENL\n       [MATCH_MP_TAC VARIATION_SPLIT_NUMSEG THEN REWRITE_TAC[IN_NUMSEG] THEN\n        CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN\n        FIRST_ASSUM(SUBST1_TAC o SYM o SPEC `1`) THEN\n        SIMP_TAC[SUM_CLAUSES_NUMSEG; num_CONV `1`] THEN\n        CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];\n        AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC VARIATION_SUBSET THEN\n        REWRITE_TAC[SUBSET; IN_DIFF; IN_NUMSEG; IN_INSERT; NOT_IN_EMPTY] THEN\n        ARITH_TAC];\n      SUBGOAL_THEN `(b:num->real) 1 = a 0 + a 1` ASSUME_TAC THENL\n       [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [GSYM th]) THEN\n        SIMP_TAC[num_CONV `1`; SUM_CLAUSES_NUMSEG] THEN\n        CONV_TAC NUM_REDUCE_CONV;\n        ALL_TAC]]] THEN\n  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `0`)) THEN CONV_TAC NUM_REDUCE_CONV THEN\n  REWRITE_TAC[SUM_SING_NUMSEG] THEN DISCH_TAC THEN\n  ASM_REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN\n  ASM_SIMP_TAC[VARIATION_3; ARITH; OPPOSITE_SIGNS] THEN COND_CASES_TAC THEN\n  REWRITE_TAC[VARIATION_2; OPPOSITE_SIGNS; REAL_LT_REFL] THEN\n  EXPAND_TAC \"a'\" THEN CONV_TAC NUM_REDUCE_CONV THEN\n  ASM_SIMP_TAC[ARITH_RULE `1 < p ==> ~(p = 1)`; REAL_LT_REFL] THEN\n  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN\n  CONV_TAC NUM_REDUCE_CONV THEN\n  CONV_TAC(BINDER_CONV(RAND_CONV(RAND_CONV INT_POLY_CONV))) THEN\n  REWRITE_TAC[INT_ARITH `x:int = y + --z <=> x + z = y`] THEN\n  REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_EQ] THEN\n  ONCE_REWRITE_TAC[CONJ_SYM] THEN ASM_REWRITE_TAC[UNWIND_THM2] THEN\n  ASM_REWRITE_TAC[ODD_ADD; ARITH_ODD; ARITH_EVEN] THEN ASM_REAL_ARITH_TAC";
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Relate even-ness or oddity of variation to signs of end coefficients.     *)
(* ------------------------------------------------------------------------- *)

let VARIATION_OPPOSITE_ENDS = Miz3_inline.prove
 (`!a m n.
    m <= n /\ ~(a m = &0) /\ ~(a n = &0)
    ==> (ODD(variation(m..n) a) <=> a m * a n < &0)`,
  ("@binding:100/descartes.ml:286:4:VARIATION_OPPOSITE_ENDS:0", {miz|!(a:num->real) (m:num) (n:num).
    (m:num) <= (n:num) /\
    ~((a:num->real) (m:num) = (real_of_num:num->real)0) /\
    ~((a:num->real) (n:num) = (real_of_num:num->real)0)
    ==> (ODD:num->bool)
        ((variation:(num->bool)->(num->real)->num) ((m:num)..(n:num))
        (a:num->real)) =
        (real_lt:real->real->bool)
        ((real_mul:real->real->real) ((a:num->real) (m:num))
        ((a:num->real) (n:num)))
        ((real_of_num:num->real)0) [1]
proof
  !(m:num) (n:num) (a:num->real).
      (m:num) <= (n:num) /\
      ~((a:num->real) (m:num) = (real_of_num:num->real)0) /\
      ~((a:num->real) (n:num) = (real_of_num:num->real)0)
      ==> (ODD:num->bool)
          ((variation:(num->bool)->(num->real)->num) ((m:num)..(n:num))
          (a:num->real)) =
          (real_lt:real->real->bool)
          ((real_mul:real->real->real) ((a:num->real) (m:num))
          ((a:num->real) (n:num)))
          ((real_of_num:num->real)0) [2]
  proof
    let m n be num;
    let a be num->real;
    (!(n':num) (m'':num).
    (n':num) - (m'':num) < (n:num) - (m:num)
    ==> (m'':num) <= (n':num) /\
    ~((a:num->real) (m'':num) = (real_of_num:num->real)0) /\
    ~((a:num->real) (n':num) = (real_of_num:num->real)0)
    ==> (ODD:num->bool)
    ((variation:(num->bool)->(num->real)->num) ((m'':num)..(n':num))
    (a:num->real)) =
    (real_lt:real->real->bool)
    ((real_mul:real->real->real) ((a:num->real) (m'':num))
    ((a:num->real) (n':num)))
    ((real_of_num:num->real)0))
    ==> (m:num) <= (n:num) /\
    ~((a:num->real) (m:num) = (real_of_num:num->real)0) /\
    ~((a:num->real) (n:num) = (real_of_num:num->real)0)
    ==> (ODD:num->bool)
    ((variation:(num->bool)->(num->real)->num) ((m:num)..(n:num))
    (a:num->real)) =
    (real_lt:real->real->bool)
    ((real_mul:real->real->real) ((a:num->real) (m:num))
    ((a:num->real) (n:num)))
    ((real_of_num:num->real)0) [3]
    proof
      assume !(n':num) (m'':num).
                 (n':num) - (m'':num) < (n:num) - (m:num)
                 ==> (m'':num) <= (n':num) /\
                     ~((a:num->real) (m'':num) =
                       (real_of_num:num->real)0) /\
                     ~((a:num->real) (n':num) =
                       (real_of_num:num->real)0)
                 ==> (ODD:num->bool)
                     ((variation:(num->bool)->(num->real)->num)
                      ((m'':num)..(n':num))
                     (a:num->real)) =
                     (real_lt:real->real->bool)
                     ((real_mul:real->real->real)
                      ((a:num->real) (m'':num))
                     ((a:num->real) (n':num)))
                     ((real_of_num:num->real)0) [4];
      ~((a:num->real) (n:num) = (real_of_num:num->real)0)
      ==> ~((a:num->real) (m:num) = (real_of_num:num->real)0)
      ==> (m:num) <= (n:num)
      ==> (ODD:num->bool)
          ((variation:(num->bool)->(num->real)->num) ((m:num)..(n:num))
          (a:num->real)) =
          (real_lt:real->real->bool)
          ((real_mul:real->real->real) ((a:num->real) (m:num))
          ((a:num->real) (n:num)))
          ((real_of_num:num->real)0) [5]
      proof
        assume ~((a:num->real) (n:num) = (real_of_num:num->real)0) [6];
        assume ~((a:num->real) (m:num) = (real_of_num:num->real)0) [7];
        assume (m:num) <= (n:num) [8];
        (!(i:num).
             (m:num) < (i:num) /\ (i:num) < (n:num)
             ==> (a:num->real) (i:num) = (real_of_num:num->real)0)
        ==> (ODD:num->bool)
            ((variation:(num->bool)->(num->real)->num)
             ((m:num)..(n:num))
            (a:num->real)) =
            (real_lt:real->real->bool)
            ((real_mul:real->real->real) ((a:num->real) (m:num))
            ((a:num->real) (n:num)))
            ((real_of_num:num->real)0) [9]
        proof
          assume !(i:num).
                     (m:num) < (i:num) /\ (i:num) < (n:num)
                     ==> (a:num->real) (i:num) =
                         (real_of_num:num->real)0 [10];
          !(i:num).
              ~((i:num) = (m:num) \/ (i:num) = (n:num))
              ==> (i:num) <= (n:num)
              ==> (m:num) <= (i:num)
              ==> (a:num->real) (i:num) = (real_of_num:num->real)0 [11]
          proof
            let i be num;
            assume ~((i:num) = (m:num) \/ (i:num) = (n:num)) [12];
            assume (i:num) <= (n:num) [13];
            assume (m:num) <= (i:num) [14];
            (m:num) < (i:num) /\ (i:num) < (n:num) [15]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),4,8,7,6,14,13,12;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),4,8,7,6,10,14,13,12,15;
          !(i:num).
              ((m:num) <= (i:num) /\ (i:num) <= (n:num)) /\
              ~((i:num) = (m:num) \/ (i:num) = (n:num))
              ==> (a:num->real) (i:num) = (real_of_num:num->real)0 [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),4,8,7,6,10,11;
          ((m:num) <= (m:num) /\ (n:num) <= (n:num)) /\
          (!(i:num).
               ((m:num) <= (i:num) /\ (i:num) <= (n:num)) /\
               ~((i:num) IN {(m:num), (n:num)})
               ==> (a:num->real) (i:num) = (real_of_num:num->real)0) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [LE_REFL; IN_INSERT; NOT_IN_EMPTY]),4,8,7,6,10,16;
          {(m:num), (n:num)} SUBSET (m:num)..(n:num) /\
          (!(i:num).
               (i:num) IN ((m:num)..(n:num)) DIFF {(m:num), (n:num)}
               ==> (a:num->real) (i:num) = (real_of_num:num->real)0) [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [INSERT_SUBSET; IN_NUMSEG; IN_DIFF; EMPTY_SUBSET]),4,8,7,6,10,17;
          (variation:(num->bool)->(num->real)->num) ((m:num)..(n:num))
          (a:num->real) =
          (variation:(num->bool)->(num->real)->num) {(m:num), (n:num)}
          (a:num->real) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC VARIATION_SUBSET),4,8,7,6,10,18;
          (ODD:num->bool)
          ((variation:(num->bool)->(num->real)->num) ((m:num)..(n:num))
          (a:num->real)) =
          (ODD:num->bool)
          ((variation:(num->bool)->(num->real)->num) {(m:num), (n:num)}
          (a:num->real)) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),4,8,7,6,10,19;
          (real_lt:real->real->bool)
          ((real_mul:real->real->real) ((a:num->real) (m:num))
          ((a:num->real) (n:num)))
          ((real_of_num:num->real)0)
          ==> (ODD:num->bool) 1 = (T:bool) [21]
          proof
            assume (real_lt:real->real->bool)
                   ((real_mul:real->real->real) ((a:num->real) (m:num))
                   ((a:num->real) (n:num)))
                   ((real_of_num:num->real)0) [22];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ARITH]),4,8,7,6,10,22;
          ~(real_lt:real->real->bool)
           ((real_mul:real->real->real) ((a:num->real) (m:num))
           ((a:num->real) (n:num)))
           ((real_of_num:num->real)0)
          ==> (ODD:num->bool) 0 = (F:bool) [23]
          proof
            assume ~(real_lt:real->real->bool)
                    ((real_mul:real->real->real)
                     ((a:num->real) (m:num))
                    ((a:num->real) (n:num)))
                    ((real_of_num:num->real)0) [24];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ARITH]),4,8,7,6,10,24;
          (ODD:num->bool)
          (if (real_lt:real->real->bool)
              ((real_mul:real->real->real) ((a:num->real) (m:num))
              ((a:num->real) (n:num)))
              ((real_of_num:num->real)0)
           then 1
           else 0) =
          (real_lt:real->real->bool)
          ((real_mul:real->real->real) ((a:num->real) (m:num))
          ((a:num->real) (n:num)))
          ((real_of_num:num->real)0) [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC),4,8,7,6,10,21,23;
          (ODD:num->bool)
          ((variation:(num->bool)->(num->real)->num) {(m:num), (n:num)}
          (a:num->real)) =
          (real_lt:real->real->bool)
          ((real_mul:real->real->real) ((a:num->real) (m:num))
          ((a:num->real) (n:num)))
          ((real_of_num:num->real)0) [26]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [VARIATION_2]),4,8,7,6,10,25;
          (ODD:num->bool)
          ((variation:(num->bool)->(num->real)->num) ((m:num)..(n:num))
          (a:num->real)) =
          (ODD:num->bool)
          ((variation:(num->bool)->(num->real)->num) {(m:num), (n:num)}
          (a:num->real)) /\
          (ODD:num->bool)
          ((variation:(num->bool)->(num->real)->num) {(m:num), (n:num)}
          (a:num->real)) =
          (real_lt:real->real->bool)
          ((real_mul:real->real->real) ((a:num->real) (m:num))
          ((a:num->real) (n:num)))
          ((real_of_num:num->real)0) [27]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),4,8,7,6,10,20,26;
          ?(y:bool).
              (ODD:num->bool)
              ((variation:(num->bool)->(num->real)->num)
               ((m:num)..(n:num))
              (a:num->real)) =
              (y:bool) /\
              (y:bool) =
              (real_lt:real->real->bool)
              ((real_mul:real->real->real) ((a:num->real) (m:num))
              ((a:num->real) (n:num)))
              ((real_of_num:num->real)0) [28]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "ODD(variation {m,n} a)")),4,8,7,6,10,27;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_TRANS),4,8,7,6,10,28;
        ~(!(i:num).
              (m:num) < (i:num) /\ (i:num) < (n:num)
              ==> (a:num->real) (i:num) = (real_of_num:num->real)0)
        ==> (ODD:num->bool)
            ((variation:(num->bool)->(num->real)->num)
             ((m:num)..(n:num))
            (a:num->real)) =
            (real_lt:real->real->bool)
            ((real_mul:real->real->real) ((a:num->real) (m:num))
            ((a:num->real) (n:num)))
            ((real_of_num:num->real)0) [29]
        proof
          assume ~(!(i:num).
                       (m:num) < (i:num) /\ (i:num) < (n:num)
                       ==> (a:num->real) (i:num) =
                           (real_of_num:num->real)0) [30];
          !(p:num).
              ~((a:num->real) (p:num) = (real_of_num:num->real)0)
              ==> (p:num) < (n:num)
              ==> (m:num) < (p:num)
              ==> (ODD:num->bool)
                  ((variation:(num->bool)->(num->real)->num)
                   ((m:num)..(n:num))
                  (a:num->real)) =
                  (real_lt:real->real->bool)
                  ((real_mul:real->real->real) ((a:num->real) (m:num))
                  ((a:num->real) (n:num)))
                  ((real_of_num:num->real)0) [31]
          proof
            let p be num;
            assume ~((a:num->real) (p:num) = (real_of_num:num->real)0) [32];
            assume (p:num) < (n:num) [33];
            assume (m:num) < (p:num) [34];
            (ODD:num->bool)
            ((variation:(num->bool)->(num->real)->num)
             ((p:num)..(n:num))
            (a:num->real)) =
            (real_lt:real->real->bool)
            ((real_mul:real->real->real) ((a:num->real) (p:num))
            ((a:num->real) (n:num)))
            ((real_of_num:num->real)0)
            ==> (ODD:num->bool)
                ((variation:(num->bool)->(num->real)->num)
                 ((m:num)..(p:num))
                (a:num->real)) =
                (real_lt:real->real->bool)
                ((real_mul:real->real->real) ((a:num->real) (m:num))
                ((a:num->real) (p:num)))
                ((real_of_num:num->real)0)
            ==> (ODD:num->bool)
                ((variation:(num->bool)->(num->real)->num)
                 ((m:num)..(n:num))
                (a:num->real)) =
                (real_lt:real->real->bool)
                ((real_mul:real->real->real) ((a:num->real) (m:num))
                ((a:num->real) (n:num)))
                ((real_of_num:num->real)0) [35]
            proof
              assume (ODD:num->bool)
                     ((variation:(num->bool)->(num->real)->num)
                      ((p:num)..(n:num))
                     (a:num->real)) =
                     (real_lt:real->real->bool)
                     ((real_mul:real->real->real)
                      ((a:num->real) (p:num))
                     ((a:num->real) (n:num)))
                     ((real_of_num:num->real)0) [36];
              assume (ODD:num->bool)
                     ((variation:(num->bool)->(num->real)->num)
                      ((m:num)..(p:num))
                     (a:num->real)) =
                     (real_lt:real->real->bool)
                     ((real_mul:real->real->real)
                      ((a:num->real) (m:num))
                     ((a:num->real) (p:num)))
                     ((real_of_num:num->real)0) [37];
              (p:num) IN (m:num)..(n:num) /\
              ~((a:num->real) (p:num) = (real_of_num:num->real)0) [38]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [LT_IMP_LE; IN_NUMSEG]),8,7,6,34,33,32,37,36;
              (variation:(num->bool)->(num->real)->num)
              ((m:num)..(n:num))
              (a:num->real) =
              (variation:(num->bool)->(num->real)->num)
              ((m:num)..(p:num))
              (a:num->real) +
              (variation:(num->bool)->(num->real)->num)
              ((p:num)..(n:num))
              (a:num->real) [39]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC VARIATION_SPLIT_NUMSEG),8,7,6,34,33,32,37,36,38;
              (ODD:num->bool)
              ((variation:(num->bool)->(num->real)->num)
               ((m:num)..(n:num))
              (a:num->real)) =
              (ODD:num->bool)
              ((variation:(num->bool)->(num->real)->num)
               ((m:num)..(p:num))
               (a:num->real) +
               (variation:(num->bool)->(num->real)->num)
               ((p:num)..(n:num))
               (a:num->real)) [40]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),8,7,6,34,33,32,37,36,39;
              ~(((real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((a:num->real) (m:num)) /\
                 (real_lt:real->real->bool) ((a:num->real) (p:num))
                 ((real_of_num:num->real)0) \/
                 (real_lt:real->real->bool) ((a:num->real) (m:num))
                 ((real_of_num:num->real)0) /\
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((a:num->real) (p:num))) =
                ((real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((a:num->real) (p:num)) /\
                 (real_lt:real->real->bool) ((a:num->real) (n:num))
                 ((real_of_num:num->real)0) \/
                 (real_lt:real->real->bool) ((a:num->real) (p:num))
                 ((real_of_num:num->real)0) /\
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((a:num->real) (n:num)))) =
              ((real_lt:real->real->bool) ((real_of_num:num->real)0)
               ((a:num->real) (m:num)) /\
               (real_lt:real->real->bool) ((a:num->real) (n:num))
               ((real_of_num:num->real)0) \/
               (real_lt:real->real->bool) ((a:num->real) (m:num))
               ((real_of_num:num->real)0) /\
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               ((a:num->real) (n:num))) [41]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),8,7,6,34,33,32,37,36;
              (ODD:num->bool)
              ((variation:(num->bool)->(num->real)->num)
               ((m:num)..(p:num))
               (a:num->real) +
               (variation:(num->bool)->(num->real)->num)
               ((p:num)..(n:num))
               (a:num->real)) =
              (real_lt:real->real->bool)
              ((real_mul:real->real->real) ((a:num->real) (m:num))
              ((a:num->real) (n:num)))
              ((real_of_num:num->real)0) [42]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ODD_ADD; OPPOSITE_SIGNS]),8,7,6,34,33,32,37,36,41;
              (ODD:num->bool)
              ((variation:(num->bool)->(num->real)->num)
               ((m:num)..(n:num))
              (a:num->real)) =
              (ODD:num->bool)
              ((variation:(num->bool)->(num->real)->num)
               ((m:num)..(p:num))
               (a:num->real) +
               (variation:(num->bool)->(num->real)->num)
               ((p:num)..(n:num))
               (a:num->real)) /\
              (ODD:num->bool)
              ((variation:(num->bool)->(num->real)->num)
               ((m:num)..(p:num))
               (a:num->real) +
               (variation:(num->bool)->(num->real)->num)
               ((p:num)..(n:num))
               (a:num->real)) =
              (real_lt:real->real->bool)
              ((real_mul:real->real->real) ((a:num->real) (m:num))
              ((a:num->real) (n:num)))
              ((real_of_num:num->real)0) [43]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),8,7,6,34,33,32,37,36,40,42;
              ?(y:bool).
                  (ODD:num->bool)
                  ((variation:(num->bool)->(num->real)->num)
                   ((m:num)..(n:num))
                  (a:num->real)) =
                  (y:bool) /\
                  (y:bool) =
                  (real_lt:real->real->bool)
                  ((real_mul:real->real->real) ((a:num->real) (m:num))
                  ((a:num->real) (n:num)))
                  ((real_of_num:num->real)0) [44]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "ODD(variation(m..p) a + variation(p..n) a)")),8,7,6,34,33,32,37,36,43;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_TRANS),8,7,6,34,33,32,37,36,44;
            ((p:num) - (m:num) < (n:num) - (m:num)
             ==> (ODD:num->bool)
                 ((variation:(num->bool)->(num->real)->num)
                  ((m:num)..(p:num))
                 (a:num->real)) =
                 (real_lt:real->real->bool)
                 ((real_mul:real->real->real) ((a:num->real) (m:num))
                 ((a:num->real) (p:num)))
                 ((real_of_num:num->real)0))
            ==> ((n:num) - (p:num) < (n:num) - (m:num)
                 ==> (ODD:num->bool)
                     ((variation:(num->bool)->(num->real)->num)
                      ((p:num)..(n:num))
                     (a:num->real)) =
                     (real_lt:real->real->bool)
                     ((real_mul:real->real->real)
                      ((a:num->real) (p:num))
                     ((a:num->real) (n:num)))
                     ((real_of_num:num->real)0))
            ==> (ODD:num->bool)
                ((variation:(num->bool)->(num->real)->num)
                 ((m:num)..(n:num))
                (a:num->real)) =
                (real_lt:real->real->bool)
                ((real_mul:real->real->real) ((a:num->real) (m:num))
                ((a:num->real) (n:num)))
                ((real_of_num:num->real)0) [45]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT (thenl_ ANTS_TAC [ASM_ARITH_TAC; DISCH_TAC])),8,7,6,34,33,32,35;
            ((p:num) - (m:num) < (n:num) - (m:num)
             ==> (m:num) <= (p:num) /\
                 ~((a:num->real) (m:num) = (real_of_num:num->real)0) /\
                 ~((a:num->real) (p:num) = (real_of_num:num->real)0)
             ==> (ODD:num->bool)
                 ((variation:(num->bool)->(num->real)->num)
                  ((m:num)..(p:num))
                 (a:num->real)) =
                 (real_lt:real->real->bool)
                 ((real_mul:real->real->real) ((a:num->real) (m:num))
                 ((a:num->real) (p:num)))
                 ((real_of_num:num->real)0))
            ==> ((n:num) - (p:num) < (n:num) - (m:num)
                 ==> (p:num) <= (n:num) /\
                     ~((a:num->real) (p:num) =
                       (real_of_num:num->real)0) /\
                     ~((a:num->real) (n:num) =
                       (real_of_num:num->real)0)
                 ==> (ODD:num->bool)
                     ((variation:(num->bool)->(num->real)->num)
                      ((p:num)..(n:num))
                     (a:num->real)) =
                     (real_lt:real->real->bool)
                     ((real_mul:real->real->real)
                      ((a:num->real) (p:num))
                     ((a:num->real) (n:num)))
                     ((real_of_num:num->real)0))
            ==> (ODD:num->bool)
                ((variation:(num->bool)->(num->real)->num)
                 ((m:num)..(n:num))
                (a:num->real)) =
                (real_lt:real->real->bool)
                ((real_mul:real->real->real) ((a:num->real) (m:num))
                ((a:num->real) (n:num)))
                ((real_of_num:num->real)0) [46]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [LT_IMP_LE]),8,7,6,34,33,32,45;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  (fun th ->
     then_ (MP_TAC (SPECL [parse_term "n:num"; parse_term "p:num"] th))
       (MP_TAC (SPECL [parse_term "p:num"; parse_term "m:num"] th)))),4,8,7,6,34,33,32,46;
          (?(i:num).
               ((m:num) < (i:num) /\ (i:num) < (n:num)) /\
               ~((a:num->real) (i:num) = (real_of_num:num->real)0))
          ==> (ODD:num->bool)
              ((variation:(num->bool)->(num->real)->num)
               ((m:num)..(n:num))
              (a:num->real)) =
              (real_lt:real->real->bool)
              ((real_mul:real->real->real) ((a:num->real) (m:num))
              ((a:num->real) (n:num)))
              ((real_of_num:num->real)0) [47]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "p:num") STRIP_ASSUME_TAC)),4,8,7,6,31;
          (?(i:num).
               ~((m:num) < (i:num) /\ (i:num) < (n:num)
                 ==> (a:num->real) (i:num) = (real_of_num:num->real)0))
          ==> (ODD:num->bool)
              ((variation:(num->bool)->(num->real)->num)
               ((m:num)..(n:num))
              (a:num->real)) =
              (real_lt:real->real->bool)
              ((real_mul:real->real->real) ((a:num->real) (m:num))
              ((a:num->real) (n:num)))
              ((real_of_num:num->real)0) [48]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [NOT_IMP]),4,8,7,6,47;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [NOT_FORALL_THM]))),4,8,7,6,30,48;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "!i:num. m < i /\\ i < n ==> a i = &0")),4,8,7,6,9,29;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),4,5;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (WF_INDUCT_TAC (parse_term "n - m:num")),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Polynomial with odd variation has at least one positive root.             *)
(* This is the only "analytical" part of the proof.                          *)
(* ------------------------------------------------------------------------- *)

let REAL_POLYFUN_SGN_AT_INFINITY = Miz3_inline.prove
 (`!a n. ~(a n = &0)
         ==> ?B. &0 < B /\
                 !x. B <= abs x
                     ==> real_sgn(sum(0..n) (\i. a i * x pow i)) =
                         real_sgn(a n * x pow n)`,
  ("@binding:100/descartes.ml:319:4:REAL_POLYFUN_SGN_AT_INFINITY:0", {miz|!(a:num->real) (n:num).
    ~((a:num->real) (n:num) = (real_of_num:num->real)0)
    ==> (?(B:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (B:real) /\
             (!(x:real).
                  (real_le:real->real->bool) (B:real)
                  ((real_abs:real->real) (x:real))
                  ==> (real_sgn:real->real)
                      ((sum:(num->bool)->(num->real)->real)
                       (0..(n:num))
                      (\(i:num).
                           (real_mul:real->real->real)
                           ((a:num->real) (i:num))
                           ((real_pow:real->num->real) (x:real)
                           (i:num)))) =
                      (real_sgn:real->real)
                      ((real_mul:real->real->real)
                       ((a:num->real) (n:num))
                      ((real_pow:real->num->real) (x:real) (n:num))))) [1]
proof
  let a be num->real;
  let n be num;
  assume ~((a:num->real) (n:num) = (real_of_num:num->real)0) [2];
  (n:num) = 0
  ==> (?(B:real).
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (B:real) /\
           (!(x:real).
                (real_le:real->real->bool) (B:real)
                ((real_abs:real->real) (x:real))
                ==> (real_sgn:real->real)
                    ((sum:(num->bool)->(num->real)->real) (0..(n:num))
                    (\(i:num).
                         (real_mul:real->real->real)
                         ((a:num->real) (i:num))
                         ((real_pow:real->num->real) (x:real) (i:num)))) =
                    (real_sgn:real->real)
                    ((real_mul:real->real->real)
                     ((a:num->real) (n:num))
                    ((real_pow:real->num->real) (x:real) (n:num))))) [3]
  proof
    assume (n:num) = 0 [4];
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_of_num:num->real)1) /\
    (!(x:real).
    (real_le:real->real->bool) ((real_of_num:num->real)1)
    ((real_abs:real->real) (x:real))
    ==> (real_sgn:real->real)
    ((sum:(num->bool)->(num->real)->real) (0..(n:num))
    (\(i:num).
        (real_mul:real->real->real) ((a:num->real) (i:num))
        ((real_pow:real->num->real) (x:real) (i:num)))) =
    (real_sgn:real->real)
    ((real_mul:real->real->real) ((a:num->real) (n:num))
    ((real_pow:real->num->real) (x:real) (n:num)))) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [REAL_LT_01; SUM_SING_NUMSEG]),2,4;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "&1")),2,4,5;
  ~((n:num) = 0)
  ==> (?(B:real).
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (B:real) /\
           (!(x:real).
                (real_le:real->real->bool) (B:real)
                ((real_abs:real->real) (x:real))
                ==> (real_sgn:real->real)
                    ((sum:(num->bool)->(num->real)->real) (0..(n:num))
                    (\(i:num).
                         (real_mul:real->real->real)
                         ((a:num->real) (i:num))
                         ((real_pow:real->num->real) (x:real) (i:num)))) =
                    (real_sgn:real->real)
                    ((real_mul:real->real->real)
                     ((a:num->real) (n:num))
                    ((real_pow:real->num->real) (x:real) (n:num))))) [6]
  proof
    assume ~((n:num) = 0) [7];
    !(B:real).
    (real_div:real->real->real)
    ((sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
    (\(i:num). (real_abs:real->real) ((a:num->real) (i:num))))
    ((real_abs:real->real) ((a:num->real) (n:num))) =
    (B:real)
    ==> (?(B:real).
       (real_lt:real->real->bool) ((real_of_num:num->real)0) (B:real) /\
       (!(x:real).
            (real_le:real->real->bool) (B:real)
            ((real_abs:real->real) (x:real))
            ==> (real_sgn:real->real)
                ((sum:(num->bool)->(num->real)->real) (0..(n:num))
                (\(i:num).
                     (real_mul:real->real->real)
                     ((a:num->real) (i:num))
                     ((real_pow:real->num->real) (x:real) (i:num)))) =
                (real_sgn:real->real)
                ((real_mul:real->real->real) ((a:num->real) (n:num))
                ((real_pow:real->num->real) (x:real) (n:num))))) [8]
    proof
      let B be real;
      assume (real_div:real->real->real)
             ((sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
             (\(i:num). (real_abs:real->real) ((a:num->real) (i:num))))
             ((real_abs:real->real) ((a:num->real) (n:num))) =
             (B:real) [9];
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_div:real->real->real)
       ((sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
       (\(i:num). (real_abs:real->real) ((a:num->real) (i:num))))
      ((real_abs:real->real) ((a:num->real) (n:num)))) [10]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (SIMP_TAC [REAL_LE_DIV; REAL_ABS_POS; SUM_POS_LE_NUMSEG]),2,7,9;
      (real_le:real->real->bool) ((real_of_num:num->real)0) (B:real) [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXPAND_TAC "B"),2,7,9,10;
      (real_le:real->real->bool) ((real_of_num:num->real)0) (B:real)
      ==> (?(B:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (B:real) /\
               (!(x:real).
                    (real_le:real->real->bool) (B:real)
                    ((real_abs:real->real) (x:real))
                    ==> (real_sgn:real->real)
                        ((sum:(num->bool)->(num->real)->real)
                         (0..(n:num))
                        (\(i:num).
                             (real_mul:real->real->real)
                             ((a:num->real) (i:num))
                             ((real_pow:real->num->real) (x:real)
                             (i:num)))) =
                        (real_sgn:real->real)
                        ((real_mul:real->real->real)
                         ((a:num->real) (n:num))
                        ((real_pow:real->num->real) (x:real) (n:num))))) [12]
      proof
        assume (real_le:real->real->bool) ((real_of_num:num->real)0)
               (B:real) [13];
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_add:real->real->real) ((real_of_num:num->real)1)
        (B:real)) [14]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REAL_ARITH_TAC),2,7,9,13;
        !(x:real).
            (real_le:real->real->bool)
            ((real_add:real->real->real) ((real_of_num:num->real)1)
            (B:real))
            ((real_abs:real->real) (x:real))
            ==> (real_sgn:real->real)
                ((sum:(num->bool)->(num->real)->real) (0..(n:num))
                (\(i:num).
                     (real_mul:real->real->real)
                     ((a:num->real) (i:num))
                     ((real_pow:real->num->real) (x:real) (i:num)))) =
                (real_sgn:real->real)
                ((real_mul:real->real->real) ((a:num->real) (n:num))
                ((real_pow:real->num->real) (x:real) (n:num))) [15]
        proof
          let x be real;
          (real_le:real->real->bool)
          ((real_add:real->real->real) ((real_of_num:num->real)1)
          (B:real))
          ((real_abs:real->real) (x:real))
          ==> (real_sgn:real->real)
              ((sum:(num->bool)->(num->real)->real) (0..(n:num))
              (\(i:num).
                   (real_mul:real->real->real) ((a:num->real) (i:num))
                   ((real_pow:real->num->real) (x:real) (i:num)))) =
              (real_sgn:real->real)
              ((real_mul:real->real->real) ((a:num->real) (n:num))
              ((real_pow:real->num->real) (x:real) (n:num))) [16]
          proof
            assume (real_le:real->real->bool)
                   ((real_add:real->real->real)
                    ((real_of_num:num->real)1)
                   (B:real))
                   ((real_abs:real->real) (x:real)) [17];
            !(i:num).
                0 <= (i:num) /\ (i:num) <= (n:num) - 1
                ==> (real_le:real->real->bool)
                    ((real_abs:real->real)
                    ((real_mul:real->real->real)
                     ((a:num->real) (i:num))
                    ((real_pow:real->num->real) (x:real) (i:num))))
                    ((real_mul:real->real->real)
                     ((real_abs:real->real) ((a:num->real) (i:num)))
                    ((real_pow:real->num->real)
                     ((real_abs:real->real) (x:real))
                    ((n:num) - 1))) [18]
            proof
              let i be num;
              (i:num) <= (n:num) - 1
              ==> 0 <= (i:num)
              ==> (real_le:real->real->bool)
                  ((real_abs:real->real)
                  ((real_mul:real->real->real) ((a:num->real) (i:num))
                  ((real_pow:real->num->real) (x:real) (i:num))))
                  ((real_mul:real->real->real)
                   ((real_abs:real->real) ((a:num->real) (i:num)))
                  ((real_pow:real->num->real)
                   ((real_abs:real->real) (x:real))
                  ((n:num) - 1))) [19]
              proof
                assume (i:num) <= (n:num) - 1 [20];
                assume 0 <= (i:num) [21];
                (real_le:real->real->bool) ((real_of_num:num->real)1)
                ((real_abs:real->real) (x:real)) [22]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),2,7,9,13,17,21,20;
                (real_le:real->real->bool) ((real_of_num:num->real)1)
                ((real_abs:real->real) (x:real)) /\
                (i:num) <= (n:num) - 1 [23]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,7,9,13,17,21,20,22;
                (real_le:real->real->bool)
                ((real_pow:real->num->real)
                 ((real_abs:real->real) (x:real))
                (i:num))
                ((real_pow:real->num->real)
                 ((real_abs:real->real) (x:real))
                ((n:num) - 1)) [24]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_POW_MONO),2,7,9,13,17,21,20,23;
                (real_le:real->real->bool) ((real_of_num:num->real)0)
                ((real_abs:real->real) ((a:num->real) (i:num))) /\
                (real_le:real->real->bool)
                ((real_abs:real->real)
                ((real_pow:real->num->real) (x:real) (i:num)))
                ((real_pow:real->num->real)
                 ((real_abs:real->real) (x:real))
                ((n:num) - 1)) [25]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_POS; REAL_ABS_POW]),2,7,9,13,17,21,20,24;
                (real_le:real->real->bool)
                ((real_mul:real->real->real)
                 ((real_abs:real->real) ((a:num->real) (i:num)))
                ((real_abs:real->real)
                ((real_pow:real->num->real) (x:real) (i:num))))
                ((real_mul:real->real->real)
                 ((real_abs:real->real) ((a:num->real) (i:num)))
                ((real_pow:real->num->real)
                 ((real_abs:real->real) (x:real))
                ((n:num) - 1))) [26]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LMUL),2,7,9,13,17,21,20,25;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_MUL]),2,7,9,13,17,21,20,26;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),2,7,9,13,17,19;
            !(x':num).
                0 <= (x':num) /\ (x':num) <= (n:num) - 1
                ==> (real_le:real->real->bool)
                    ((real_abs:real->real)
                    ((real_mul:real->real->real)
                     ((a:num->real) (x':num))
                    ((real_pow:real->num->real) (x:real) (x':num))))
                    ((real_mul:real->real->real)
                     ((real_abs:real->real) ((a:num->real) (x':num)))
                    ((real_pow:real->num->real)
                     ((real_abs:real->real) (x:real))
                    ((n:num) - 1))) [27]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "i:num")),2,7,9,13,17,18;
            (FINITE:(num->bool)->bool) (0..(n:num) - 1) /\
            (!(x':num).
                 (x':num) IN 0..(n:num) - 1
                 ==> (real_le:real->real->bool)
                     ((real_abs:real->real)
                     ((\(i:num).
                           (real_mul:real->real->real)
                           ((a:num->real) (i:num))
                           ((real_pow:real->num->real) (x:real)
                           (i:num)))
                     (x':num)))
                     ((\(x':num).
                           (real_mul:real->real->real)
                           ((real_abs:real->real)
                           ((a:num->real) (x':num)))
                           ((real_pow:real->num->real)
                            ((real_abs:real->real) (x:real))
                           ((n:num) - 1)))
                     (x':num))) [28]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [FINITE_NUMSEG; IN_NUMSEG])),2,7,9,13,17,27;
            (real_le:real->real->bool)
            ((real_abs:real->real)
            ((sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
            (\(i:num).
                 (real_mul:real->real->real) ((a:num->real) (i:num))
                 ((real_pow:real->num->real) (x:real) (i:num)))))
            ((sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
            (\(x':num).
                 (real_mul:real->real->real)
                 ((real_abs:real->real) ((a:num->real) (x':num)))
                 ((real_pow:real->num->real)
                  ((real_abs:real->real) (x:real))
                 ((n:num) - 1)))) [29]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUM_ABS_LE),2,7,9,13,17,28;
            (real_le:real->real->bool)
            ((real_abs:real->real)
            ((sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
            (\(i:num).
                 (real_mul:real->real->real) ((a:num->real) (i:num))
                 ((real_pow:real->num->real) (x:real) (i:num)))))
            ((real_mul:real->real->real)
             ((sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
             (\(i:num). (real_abs:real->real) ((a:num->real) (i:num))))
            ((real_pow:real->num->real)
             ((real_abs:real->real) (x:real))
            ((n:num) - 1))) [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM SUM_RMUL]),2,7,9,13,17,29;
            (n:num) = (SUC:num->num) ((n:num) - 1) [31]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_ARITH_TAC),2,7,9,13,17;
            (real_pow:real->num->real) (x:real) (n:num) =
            (real_pow:real->num->real) (x:real)
            ((SUC:num->num) ((n:num) - 1)) [32]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),2,7,9,13,17,31;
            (real_pow:real->num->real) (x:real) (n:num) =
            (real_mul:real->real->real) (x:real)
            ((real_pow:real->num->real) (x:real) ((n:num) - 1)) [33]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC [GSYM (CONJUNCT2 real_pow)]),2,7,9,13,17,32;
            (real_lt:real->real->bool) (B:real)
            ((real_abs:real->real) (x:real)) [34]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),2,7,9,13,17;
            (real_lt:real->real->bool)
            ((sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
            (\(i:num). (real_abs:real->real) ((a:num->real) (i:num))))
            ((real_mul:real->real->real)
             ((real_abs:real->real) (x:real))
            ((real_abs:real->real) ((a:num->real) (n:num)))) [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM REAL_LT_LDIV_EQ; GSYM REAL_ABS_NZ]),2,7,9,13,17,34;
            (real_lt:real->real->bool)
            ((sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
            (\(i:num). (real_abs:real->real) ((a:num->real) (i:num))))
            ((real_mul:real->real->real)
             ((real_abs:real->real) ((a:num->real) (n:num)))
            ((real_abs:real->real) (x:real))) [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_MUL_SYM]),2,7,9,13,17,35;
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_abs:real->real) (x:real)) [37]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),2,7,9,13,17;
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_pow:real->num->real)
             ((real_abs:real->real) (x:real))
            ((n:num) - 1)) [38]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_POW_LT),2,7,9,13,17,37;
            (real_lt:real->real->bool)
            ((sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
            (\(i:num). (real_abs:real->real) ((a:num->real) (i:num))))
            ((real_mul:real->real->real)
             ((real_abs:real->real) ((a:num->real) (n:num)))
            ((real_abs:real->real) (x:real))) /\
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_pow:real->num->real)
             ((real_abs:real->real) (x:real))
            ((n:num) - 1)) [39]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),2,7,9,13,17,36,38;
            (real_lt:real->real->bool)
            ((real_mul:real->real->real)
             ((sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
             (\(i:num). (real_abs:real->real) ((a:num->real) (i:num))))
            ((real_pow:real->num->real)
             ((real_abs:real->real) (x:real))
            ((n:num) - 1)))
            ((real_mul:real->real->real)
             ((real_mul:real->real->real)
              ((real_abs:real->real) ((a:num->real) (n:num)))
             ((real_abs:real->real) (x:real)))
            ((real_pow:real->num->real)
             ((real_abs:real->real) (x:real))
            ((n:num) - 1))) [40]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_RMUL),2,7,9,13,17,39;
            (real_lt:real->real->bool)
            ((real_mul:real->real->real)
             ((sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
             (\(i:num). (real_abs:real->real) ((a:num->real) (i:num))))
            ((real_pow:real->num->real)
             ((real_abs:real->real) (x:real))
            ((n:num) - 1)))
            ((real_abs:real->real)
            ((real_mul:real->real->real) ((a:num->real) (n:num))
            ((real_mul:real->real->real) (x:real)
            ((real_pow:real->num->real) (x:real) ((n:num) - 1))))) [41]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_MUL; REAL_ABS_POW; REAL_MUL_ASSOC]),2,7,9,13,17,40;
            (real_lt:real->real->bool)
            ((real_mul:real->real->real)
             ((sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
             (\(i:num). (real_abs:real->real) ((a:num->real) (i:num))))
            ((real_pow:real->num->real)
             ((real_abs:real->real) (x:real))
            ((n:num) - 1)))
            ((real_abs:real->real)
            ((real_mul:real->real->real) ((a:num->real) (n:num))
            ((real_pow:real->num->real) (x:real) (n:num)))) [42]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(x:real) pow n = x * x pow (n - 1)") SUBST1_TAC),2,7,9,13,17,33,41;
            (real_le:real->real->bool)
            ((real_abs:real->real)
            ((sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
            (\(i:num).
                 (real_mul:real->real->real) ((a:num->real) (i:num))
                 ((real_pow:real->num->real) (x:real) (i:num)))))
            ((real_mul:real->real->real)
             ((sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
             (\(i:num). (real_abs:real->real) ((a:num->real) (i:num))))
            ((real_pow:real->num->real)
             ((real_abs:real->real) (x:real))
            ((n:num) - 1))) /\
            (real_lt:real->real->bool)
            ((real_mul:real->real->real)
             ((sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
             (\(i:num). (real_abs:real->real) ((a:num->real) (i:num))))
            ((real_pow:real->num->real)
             ((real_abs:real->real) (x:real))
            ((n:num) - 1)))
            ((real_abs:real->real)
            ((real_mul:real->real->real) ((a:num->real) (n:num))
            ((real_pow:real->num->real) (x:real) (n:num)))) [43]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),2,7,9,13,17,30,42;
            ?(y:real).
                (real_le:real->real->bool)
                ((real_abs:real->real)
                ((sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
                (\(i:num).
                     (real_mul:real->real->real)
                     ((a:num->real) (i:num))
                     ((real_pow:real->num->real) (x:real) (i:num)))))
                (y:real) /\
                (real_lt:real->real->bool) (y:real)
                ((real_abs:real->real)
                ((real_mul:real->real->real) ((a:num->real) (n:num))
                ((real_pow:real->num->real) (x:real) (n:num)))) [44]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "sum(0..n-1) (\\i. abs(a i)) * abs x pow (n - 1)")),2,7,9,13,17,43;
            (real_lt:real->real->bool)
            ((real_abs:real->real)
            ((sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
            (\(i:num).
                 (real_mul:real->real->real) ((a:num->real) (i:num))
                 ((real_pow:real->num->real) (x:real) (i:num)))))
            ((real_abs:real->real)
            ((real_mul:real->real->real) ((a:num->real) (n:num))
            ((real_pow:real->num->real) (x:real) (n:num)))) [45]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LET_TRANS),2,7,9,13,17,44;
            (real_sgn:real->real)
            ((real_add:real->real->real)
             ((sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
             (\(i:num).
                  (real_mul:real->real->real) ((a:num->real) (i:num))
                  ((real_pow:real->num->real) (x:real) (i:num))))
            ((real_mul:real->real->real) ((a:num->real) (n:num))
            ((real_pow:real->num->real) (x:real) (n:num)))) =
            (real_sgn:real->real)
            ((real_mul:real->real->real) ((a:num->real) (n:num))
            ((real_pow:real->num->real) (x:real) (n:num))) [46]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term \"abs(x) < abs(y) ==> real_sgn(x + y) = real_sgn y\"),\n      (then_ (REWRITE_TAC [real_sgn]) REAL_ARITH_TAC)) in\nMATCH_MP_TAC lemma"),2,7,9,13,17,45;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [SUM_CLAUSES_RIGHT; LE_0; LE_1]),2,7,9,13,17,46;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),2,7,9,13,16;
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_add:real->real->real) ((real_of_num:num->real)1)
        (B:real)) /\
        (!(x:real).
             (real_le:real->real->bool)
             ((real_add:real->real->real) ((real_of_num:num->real)1)
             (B:real))
             ((real_abs:real->real) (x:real))
             ==> (real_sgn:real->real)
                 ((sum:(num->bool)->(num->real)->real) (0..(n:num))
                 (\(i:num).
                      (real_mul:real->real->real)
                      ((a:num->real) (i:num))
                      ((real_pow:real->num->real) (x:real) (i:num)))) =
                 (real_sgn:real->real)
                 ((real_mul:real->real->real) ((a:num->real) (n:num))
                 ((real_pow:real->num->real) (x:real) (n:num)))) [47]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),2,7,9,13,14,15;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&1 + B")),2,7,9,13,47;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "&0 <= B") ASSUME_TAC),2,7,9,11,12;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ABBREV_TAC (parse_term "B = sum (0..n-1) (\\i. abs(a i)) / abs(a n)")),2,7,8;
qed
  by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n = 0")),2,3,6;
|miz}));;

let REAL_POLYFUN_HAS_POSITIVE_ROOT = Miz3_inline.prove
 (`!a n. a 0 < &0 /\ &0 < a n
         ==> ?x. &0 < x /\ sum(0..n) (\i. a i * x pow i) = &0`,
  ("@binding:100/descartes.ml:355:4:REAL_POLYFUN_HAS_POSITIVE_ROOT:0", {miz|forall a n.
    a 0 < &0 /\ &0 < a n
    ==> (exists x. &0 < x /\ sum (0..n) (\i. a i * x pow i) = &0)
proof
  let a be num->real;
  let n be num;
  assume a 0 < &0 /\ &0 < a n [hyp];
  exists x. &0 < x /\ &0 <= sum (0..n) (\i. a i * x pow i) [first]
  proof
    now [sufficient4]
      let x be real;
      thus &0 < x /\
      (forall x'.
           x <= abs x'
           ==> real_sgn (sum (0..n) (\i. a i * x' pow i)) =
               real_sgn (a n * x' pow n))
      ==> &0 < x /\ &0 <= sum (0..n) (\i. a i * x pow i)
      proof
        now [sufficient5]
          assume &0 < x [hyp2];
          thus (x <= abs x
           ==> real_sgn (sum (0..n) (\i. a i * x pow i)) =
               real_sgn (a n * x pow n))
          ==> &0 < x /\ &0 <= sum (0..n) (\i. a i * x pow i)
          proof
            x <= abs x [first2] by ASM_REAL_ARITH_TAC;
            real_sgn (sum (0..n) (\i. a i * x pow i)) = real_sgn (a n * x pow n)
            ==> &0 < x /\ &0 <= sum (0..n) (\i. a i * x pow i) [second]
            proof
              real_sgn (a n * x pow n) = &1 [first3] by ASM_SIMP_TAC [REAL_SGN_EQ; REAL_LT_MUL; REAL_POW_LT; real_gt], hyp, hyp2;
              real_sgn (sum (0..n) (\i. a i * x pow i)) = &1
              ==> &0 < x /\ &0 <= sum (0..n) (\i. a i * x pow i) [second2] by (ASM_SIMP_TAC [REAL_SGN_EQ; REAL_LT_MUL; REAL_POW_LT; real_gt] THEN REWRITE_TAC [REAL_LT_IMP_LE]), hyp, hyp2;
            qed by SUBGOAL_THEN `real_sgn(a n * x pow n) = &1` SUBST1_TAC, hyp, hyp2, first3, second2;
          qed by ANTS_TAC, hyp, hyp2, first2, second;
        end;
      qed by DISCH_THEN
        (CONJUNCTS_THEN2 ASSUME_TAC ((o) MP_TAC (SPEC `x:real`))), hyp, sufficient5;
    end;
    forall B.
        &0 < B /\
        (forall x.
             B <= abs x
             ==> real_sgn (sum (0..n) (\i. a i * x pow i)) =
                 real_sgn (a n * x pow n))
        ==> &0 < B /\ &0 <= sum (0..n) (\i. a i * B pow i) [sufficient3] by X_GEN_TAC `x:real`, hyp, sufficient4;
    (exists B.
         &0 < B /\
         (forall x.
              B <= abs x
              ==> real_sgn (sum (0..n) (\i. a i * x pow i)) =
                  real_sgn (a n * x pow n)))
    ==> (exists x. &0 < x /\ &0 <= sum (0..n) (\i. a i * x pow i)) [sufficient2] by MATCH_MP_TAC MONO_EXISTS, sufficient3;
    (~(a n = &0)
     ==> (exists B.
              &0 < B /\
              (forall x.
                   B <= abs x
                   ==> real_sgn (sum (0..n) (\i. a i * x pow i)) =
                       real_sgn (a n * x pow n))))
    ==> (exists x. &0 < x /\ &0 <= sum (0..n) (\i. a i * x pow i)) [sufficient] by ASM_SIMP_TAC [REAL_LT_IMP_NZ], hyp, sufficient2;
  qed by MP_TAC
    (ISPECL [`a:num->real`; `n:num`]
       REAL_POLYFUN_SGN_AT_INFINITY), hyp, sufficient;
  now [second3]
    let x be real;
    assume &0 < x [hyp3];
    assume &0 <= sum (0..n) (\i. a i * x pow i) [hyp4];
    thus exists x. &0 < x /\ sum (0..n) (\i. a i * x pow i) = &0
    proof
      ((\x. sum (0..n) (\i. a i * x pow i)) real_continuous_on
      real_interval [&0,x]) [first4]
      proof
        (forall i.
            0 <= i /\ i <= n
            ==> (\x. a i * x pow i) real_continuous_on real_interval [&0,x]) [sufficient11]
        proof
          let i be num;
          assume 0 <= i /\ i <= n [hyp5];
          ((\x. x) real_continuous_on real_interval [&0,x]) [sufficient13] by REWRITE_TAC [REAL_CONTINUOUS_ON_ID];
          ((\x. x pow i) real_continuous_on real_interval [&0,x]) [sufficient12] by MATCH_MP_TAC REAL_CONTINUOUS_ON_POW, sufficient13;
        qed by MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL, sufficient12;
        FINITE (0..n) /\
        (forall i.
             i IN 0..n
             ==> (\i x. a i * x pow i) i real_continuous_on
                 real_interval [&0,x]) [sufficient10] by REWRITE_TAC [FINITE_NUMSEG; IN_NUMSEG], sufficient11;
      qed by MATCH_MP_TAC REAL_CONTINUOUS_ON_SUM, sufficient10;
      (exists x'.
           (&0 <= x' /\ x' <= x) /\ sum (0..n) (\i. a i * x' pow i) = &0)
      ==> (exists x. &0 < x /\ sum (0..n) (\i. a i * x pow i) = &0) [second4]
      proof
        now [sufficient15]
          let y be real;
          thus (&0 <= y /\ y <= x) /\ sum (0..n) (\i. a i * y pow i) = &0
          ==> &0 < y /\ sum (0..n) (\i. a i * y pow i) = &0
          proof
            (&0 <= y /\ y <= x) /\ sum (0..n) (\i. a i * y pow i) = &0
            ==> ~(&0 = y) [sufficient16]
            proof
              cases;
              suppose y = &0 [case_hyp];
                ~((&0 <= &0 /\ &0 <= x) /\
                  sum (0..n) (\i. if i = 0 then a 0 else &0) = &0) [sufficient17] by (REWRITE_TAC [SUM_DELTA; IN_NUMSEG; LE_0] THEN ASM_REAL_ARITH_TAC), hyp, hyp3, hyp4, case_hyp;
              qed by ASM_SIMP_TAC [REAL_POW_ZERO; COND_RAND; REAL_MUL_RZERO; REAL_MUL_RID], hyp, hyp3, hyp4, case_hyp, sufficient17;
              suppose ~(y = &0) [case_hyp2];
              qed by ASM_SIMP_TAC [REAL_POW_ZERO; COND_RAND; REAL_MUL_RZERO; REAL_MUL_RID], case_hyp2;
            end;
          qed by SIMP_TAC [REAL_LT_LE], hyp, hyp3, hyp4, sufficient16;
        end;
        forall x'.
            (&0 <= x' /\ x' <= x) /\ sum (0..n) (\i. a i * x' pow i) = &0
            ==> &0 < x' /\ sum (0..n) (\i. a i * x' pow i) = &0 [sufficient14] by X_GEN_TAC `y:real`, hyp, hyp3, hyp4, sufficient15;
      qed by MATCH_MP_TAC MONO_EXISTS, sufficient14;
      ((\x. sum (0..n) (\i. a i * x pow i)) real_continuous_on
       real_interval [&0,x]
       ==> (exists x'.
                (&0 <= x' /\ x' <= x) /\ sum (0..n) (\i. a i * x' pow i) = &0))
      ==> (exists x. &0 < x /\ sum (0..n) (\i. a i * x pow i) = &0) [sufficient9] by ANTS_TAC, hyp, hyp3, hyp4, first4, second4;
      ((\x. sum (0..n) (\i. a i * x pow i)) real_continuous_on
       real_interval [&0,x] /\
       a 0 <= &0
       ==> (exists x'.
                (&0 <= x' /\ x' <= x) /\ sum (0..n) (\i. a i * x' pow i) = &0))
      ==> (exists x. &0 < x /\ sum (0..n) (\i. a i * x pow i) = &0) [sufficient8] by ASM_SIMP_TAC [REAL_LT_IMP_LE], hyp, hyp3, hyp4, sufficient9;
      ((\x. sum (0..n) (\i. a i * x pow i)) real_continuous_on
       real_interval [&0,x] /\
       sum (0..n) (\i. if i = 0 then a 0 * &1 else a i * &0) <= &0
       ==> (exists x'.
                (&0 <= x' /\ x' <= x) /\ sum (0..n) (\i. a i * x' pow i) = &0))
      ==> (exists x. &0 < x /\ sum (0..n) (\i. a i * x pow i) = &0) [sufficient7] by REWRITE_TAC [REAL_MUL_RID; REAL_MUL_RZERO; SUM_DELTA; IN_NUMSEG; LE_0], sufficient8;
      (&0 <= x /\
       (\x. sum (0..n) (\i. a i * x pow i)) real_continuous_on
       real_interval [&0,x] /\
       (\x. sum (0..n) (\i. a i * x pow i)) (&0) <= &0 /\
       &0 <= (\x. sum (0..n) (\i. a i * x pow i)) x
       ==> (exists x'.
                x' IN real_interval [&0,x] /\
                (\x. sum (0..n) (\i. a i * x pow i)) x' = &0))
      ==> (exists x. &0 < x /\ sum (0..n) (\i. a i * x pow i) = &0) [sufficient6] by ASM_SIMP_TAC [REAL_LT_IMP_LE; IN_REAL_INTERVAL; REAL_POW_ZERO; COND_RAND], hyp, hyp3, hyp4, sufficient7;
    qed by MP_TAC
      (ISPECL
         [`\x. sum(0..n) (\i. a i * x pow i)`;
         `&0`;
         `x:real`;
         `&0`] REAL_IVT_INCREASING), hyp, hyp3, hyp4, sufficient6;
  end;
qed by SUBGOAL_THEN
  `?x. &0 < x /\ &0 <= sum(0..n) (\i. a i * x pow i)`
  STRIP_ASSUME_TAC, hyp, first, second3;
|miz}));;

let ODD_VARIATION_POSITIVE_ROOT = Miz3_inline.prove
 (`!a n. ODD(variation(0..n) a)
         ==> ?x. &0 < x /\ sum(0..n) (\i. a i * x pow i) = &0`,
  ("@binding:100/descartes.ml:385:4:ODD_VARIATION_POSITIVE_ROOT:0", {miz|forall a n.
    ODD (variation (0..n) a)
    ==> (exists x. &0 < x /\ sum (0..n) (\i. a i * x pow i) = &0)
proof
  let a be num->real;
  let n be num;
  assume ODD (variation (0..n) a) [hyp];
  exists M. forall i. i IN 0..n /\ ~(a i = &0) ==> i <= M [first]
  proof
    take n;
  qed by SIMP_TAC [IN_NUMSEG];
  (exists M. forall i. i IN 0..n /\ ~(a i = &0) ==> i <= M)
  ==> (exists x. &0 < x /\ sum (0..n) (\i. a i * x pow i) = &0) [second]
  proof
    exists i. i IN 0..n /\ ~(a i = &0) [first2]
    proof
      (forall i. i IN 0..n ==> a i = &0) ==> false [sufficient]
      proof
        assume forall i. i IN 0..n ==> a i = &0 [hyp2];
        {0} SUBSET 0..n /\ (forall i. i IN (0..n) DIFF {0} ==> a i = &0) [sufficient3] by (ASM_SIMP_TAC [IN_DIFF] THEN REWRITE_TAC [IN_NUMSEG; SING_SUBSET; LE_0]), hyp, hyp2;
        variation (0..n) a = variation {0} a [sufficient2] by MATCH_MP_TAC VARIATION_SUBSET, sufficient3;
      qed by SUBGOAL_THEN `variation (0..n) a = variation {0} a`
        (fun th -> then_ (SUBST_ALL_TAC th) (ASM_MESON_TAC [VARIATION_1; ODD])), hyp, hyp2, sufficient2;
    qed by MATCH_MP_TAC
      (MESON [] `((!i. P i ==> Q i) ==> F) ==> ?i. P i /\ ~Q i`), sufficient;
    (exists i. i IN 0..n /\ ~(a i = &0))
    ==> (exists M. forall i. i IN 0..n /\ ~(a i = &0) ==> i <= M)
    ==> (exists x. &0 < x /\ sum (0..n) (\i. a i * x pow i) = &0) [second2]
    proof
      now [sufficient8]
        let p be num;
        assume 0 <= p [hyp3];
        assume p <= n [hyp4];
        assume ~(a p = &0) [hyp5];
        assume forall m. m < p /\ 0 <= m /\ m <= n ==> a m = &0 [hyp6];
        thus (exists m.
             ((0 <= m /\ m <= n) /\ ~(a m = &0)) /\
             (forall i. (0 <= i /\ i <= n) /\ ~(a i = &0) ==> i <= m))
        ==> (exists x. &0 < x /\ sum (0..n) (\i. a i * x pow i) = &0)
        proof
          now [sufficient10]
            let q be num;
            assume 0 <= q [hyp7];
            assume q <= n [hyp8];
            assume ~(a q = &0) [hyp9];
            assume forall i. (0 <= i /\ i <= n) /\ ~(i <= q) ==> a i = &0 [hyp10];
            thus exists x. &0 < x /\ sum (0..n) (\i. a i * x pow i) = &0
            proof
              p <= q [fact] by ASM_MESON_TAC [NOT_LT], hyp, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10;
              a p * a q < &0 [fact2]
              proof
                (q < p \/ 0 <= p /\ q <= n) /\
                (forall i. (0 <= i /\ i <= n) /\ (~(p <= i) \/ ~(i <= q)) ==> a i = &0) [sufficient34]
                proof
                  thus q < p \/ 0 <= p /\ q <= n by ASM_ARITH_TAC, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, fact;
                  thus forall i. (0 <= i /\ i <= n) /\ (~(p <= i) \/ ~(i <= q)) ==> a i = &0
                  proof
                    now [first6]
                      let i be num;
                      assume 0 <= i [hyp18];
                      assume i <= n [hyp19];
                      assume ~(p <= i) [hyp20];
                      thus a i = &0 by FIRST_X_ASSUM (fun th -> then_ (MATCH_MP_TAC th) ASM_ARITH_TAC), hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, fact, hyp18, hyp19, hyp20;
                    end;
                    now [second6]
                      let i be num;
                      assume 0 <= i [hyp21];
                      assume i <= n [hyp22];
                      assume ~(i <= q) [hyp23];
                      thus a i = &0 by FIRST_X_ASSUM (fun th -> then_ (MATCH_MP_TAC th) ASM_ARITH_TAC), hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, fact, hyp21, hyp22, hyp23;
                    end;
                  qed by REPEAT STRIP_TAC, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, fact, first6, second6;
                end;
                p..q SUBSET 0..n /\ (forall i. i IN (0..n) DIFF (p..q) ==> a i = &0) [sufficient33] by REWRITE_TAC [SUBSET_NUMSEG; IN_NUMSEG; IN_DIFF; DE_MORGAN_THM], sufficient34;
                variation (0..n) a = variation (p..q) a [sufficient32] by MATCH_MP_TAC VARIATION_SUBSET, sufficient33;
                ODD (variation (p..q) a) [sufficient31] by FIRST_X_ASSUM
                  ((o) MATCH_MP_TAC
                     (MATCH_MP (MESON [] `ODD p ==> p = q ==> ODD q`))), hyp, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, fact, sufficient32;
              qed by ASM_SIMP_TAC [GSYM VARIATION_OPPOSITE_ENDS], hyp, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, fact, sufficient31;
              a p / a q < &0 /\ &0 < a q / a q [first3]
              proof
                &0 < a p /\ &0 < --a q \/ &0 < --a p /\ &0 < a q
                ==> (&0 < a p /\ &0 < inv (--a q) \/ &0 < --a p /\ &0 < inv (a q)) /\
                    (&0 < a q /\ &0 < inv (a q) \/ &0 < --a q /\ &0 < inv (--a q)) [sufficient15] by (REWRITE_TAC [REAL_LT_INV_EQ] THEN REAL_ARITH_TAC), hyp, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, fact;
                &0 < a p /\ a q < &0 \/ a p < &0 /\ &0 < a q
                ==> (&0 < a p /\ inv (a q) < &0 \/ a p < &0 /\ &0 < inv (a q)) /\
                    (&0 < a q /\ &0 < inv (a q) \/ a q < &0 /\ inv (a q) < &0) [sufficient14] by REWRITE_TAC
                  [REAL_ARITH `x < &0 <=> &0 < --x`; GSYM REAL_INV_NEG], sufficient15;
                (&0 < a p /\ inv (a q) < &0 \/ a p < &0 /\ &0 < inv (a q)) /\
                (&0 < a q /\ &0 < inv (a q) \/ a q < &0 /\ inv (a q) < &0) [sufficient13] by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [OPPOSITE_SIGNS])), hyp, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, fact, fact2, sufficient14;
              qed by REWRITE_TAC [real_div; OPPOSITE_SIGNS; REAL_MUL_POS_LT], sufficient13;
              (exists x.
                   &0 < x /\ sum (0..q - p) (\i. a (p + i) / a q * x pow i) = &0)
              ==> (exists x. &0 < x /\ sum (0..n) (\i. a i * x pow i) = &0) [second3]
              proof
                forall x.
                    &0 < x /\ sum (0..q - p) (\i. a (p + i) / a q * x pow i) = &0
                    ==> &0 < x /\ sum (0..n) (\i. a i * x pow i) = &0 [sufficient16]
                proof
                  let x be real;
                  exists a'.
                      sum (0..n) (\i. a i * x pow i) =
                      a' * sum (0..q - p) (\i. a (p + i) / a q * x pow i) [sufficient19]
                  proof
                    take a q * x pow p;
                    now [first4]
                      assume a q = &0 [hyp11];
                      thus sum (0..n) (\i. a i * x pow i) =
                      sum (0..q - p) (\x'. a q / a q * a (p + x') * x pow p * x pow x') by ASM_MESON_TAC [REAL_MUL_LZERO; REAL_LT_REFL], hyp, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, fact, fact2, hyp11;
                    end;
                    sum (0..n) (\i. a i * x pow i) =
                    sum (0..q - p) (\x'. a q / a q * a (p + x') * x pow p * x pow x') [second4]
                    proof
                      (q - p + p < 0 + p \/ 0 <= 0 + p /\ q - p + p <= n) /\
                      (forall x'.
                           (0 <= x' /\ x' <= n) /\ (~(0 + p <= x') \/ ~(x' <= q - p + p))
                           ==> a x' * x pow x' = &0) [sufficient26]
                      proof
                        thus q - p + p < 0 + p \/ 0 <= 0 + p /\ q - p + p <= n by ASM_ARITH_TAC, hyp, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, fact, fact2, hyp9;
                        thus forall x'.
                            (0 <= x' /\ x' <= n) /\ (~(0 + p <= x') \/ ~(x' <= q - p + p))
                            ==> a x' * x pow x' = &0
                        proof
                          now [first5]
                            let x' be num;
                            assume 0 <= x' [hyp12];
                            assume x' <= n [hyp13];
                            assume ~(0 + p <= x') [hyp14];
                            thus a x' * x pow x' = &0
                            proof
                              a x' = &0 [sufficient28] by FIRST_X_ASSUM (fun th -> then_ (MATCH_MP_TAC th) ASM_ARITH_TAC), hyp, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, fact, fact2, hyp9, hyp12, hyp13, hyp14;
                              a x' = &0 \/ x pow x' = &0 [sufficient27] by DISJ1_TAC, hyp, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, fact, fact2, hyp9, hyp12, hyp13, hyp14, sufficient28;
                            qed by REWRITE_TAC [REAL_ENTIRE], sufficient27;
                          end;
                          now [second5]
                            let x' be num;
                            assume 0 <= x' [hyp15];
                            assume x' <= n [hyp16];
                            assume ~(x' <= q - p + p) [hyp17];
                            thus a x' * x pow x' = &0
                            proof
                              a x' = &0 [sufficient30] by FIRST_X_ASSUM (fun th -> then_ (MATCH_MP_TAC th) ASM_ARITH_TAC), hyp, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, fact, fact2, hyp9, hyp15, hyp16, hyp17;
                              a x' = &0 \/ x pow x' = &0 [sufficient29] by DISJ1_TAC, hyp, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, fact, fact2, hyp9, hyp15, hyp16, hyp17, sufficient30;
                            qed by REWRITE_TAC [REAL_ENTIRE], sufficient29;
                          end;
                        qed by REPEAT STRIP_TAC, hyp, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, fact, fact2, hyp9, first5, second5;
                      end;
                      0 + p..q - p + p SUBSET 0..n /\
                      (forall x'.
                           x' IN 0..n /\ ~(x' IN 0 + p..q - p + p)
                           ==> (\i. a i * x pow i) x' = &0) [sufficient25] by REWRITE_TAC [SUBSET_NUMSEG; IN_NUMSEG; IN_DIFF; DE_MORGAN_THM], sufficient26;
                      ((((=) :real->real->bool)
                        (((sum :(num->bool)->(num->real)->real)
                          ((((..) :num->num->num->bool) ((NUMERAL :num->num) (_0 :num)))
                           (n :num)))
                         (\(i :num).
                          (((real_mul :real->real->real) ((a :num->real) (i :num)))
                           (((real_pow :real->num->real) (x :real)) (i :num))))))
                       (((sum :(num->bool)->(num->real)->real)
                         ((((..) :num->num->num->bool)
                           ((((+) :num->num->num) ((NUMERAL :num->num) (_0 :num))) (p :num)))
                          ((((+) :num->num->num) ((((-) :num->num->num) (q :num)) (p :num)))
                           (p :num))))
                        (\(_3707581 :num).
                         (((real_mul :real->real->real) ((a :num->real) (_3707581 :num)))
                          (((real_pow :real->num->real) (x :real)) (_3707581 :num)))))) [sufficient24] by MATCH_MP_TAC SUM_SUPERSET, sufficient25;
                      (forall f m n. sum (m + p..n + p) f = sum (m..n) (\i. f (i + p)))
                      ==> sum (0..n) (\i. a i * x pow i) =
                          sum (0..q - p) (\x'. a (x' + p) * x pow (x' + p)) [sufficient23] by DISCH_THEN (fun th -> REWRITE_TAC [GSYM th]), hyp, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, fact, fact2, hyp9, sufficient24;
                      sum (0..n) (\i. a i * x pow i) =
                      sum (0..q - p) (\x'. a (x' + p) * x pow (x' + p)) [sufficient22] by MP_TAC (SPEC `p:num` SUM_OFFSET), hyp, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, fact, fact2, hyp9, sufficient23;
                      sum (0..n) (\i. a i * x pow i) =
                      sum (0..q - p) (\x'. a (p + x') * x pow (p + x')) [sufficient21] by ONCE_REWRITE_TAC [ADD_SYM], sufficient22;
                    qed by ASM_SIMP_TAC [GSYM REAL_POW_ADD; REAL_DIV_REFL; REAL_MUL_LID], hyp, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, fact, fact2, hyp9, sufficient21;
                    sum (0..n) (\i. a i * x pow i) =
                    sum (0..q - p) (\x'. a q / a q * a (p + x') * x pow p * x pow x') [sufficient20] by ASM_CASES_TAC `(a:num->real) q = &0`, hyp, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, fact, fact2, first4, second4;
                  qed by REWRITE_TAC
                    [GSYM SUM_LMUL;
                    REAL_ARITH
                      `(aq * xp) * api / aq * xi:real = (aq / aq) * api * (xp * xi)`], sufficient20;
                  sum (0..q - p) (\i. a (p + i) / a q * x pow i) = &0
                  ==> sum (0..n) (\i. a i * x pow i) = &0 [sufficient18] by MATCH_MP_TAC (REAL_RING `!a. y = a * x ==> x = &0 ==> y = &0`), sufficient19;
                  (&0 < x ==> &0 < x) /\
                  (sum (0..q - p) (\i. a (p + i) / a q * x pow i) = &0
                   ==> sum (0..n) (\i. a i * x pow i) = &0) [sufficient17] by REWRITE_TAC [], sufficient18;
                qed by MATCH_MP_TAC MONO_AND, sufficient17;
              qed by MATCH_MP_TAC MONO_EXISTS, sufficient16;
              (a p / a q < &0 /\ &0 < a q / a q
               ==> (exists x.
                        &0 < x /\ sum (0..q - p) (\i. a (p + i) / a q * x pow i) = &0))
              ==> (exists x. &0 < x /\ sum (0..n) (\i. a i * x pow i) = &0) [sufficient12] by ANTS_TAC, hyp, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, fact, fact2, first3, second3;
              ((\i. a (p + i) / a q) 0 < &0 /\ &0 < (\i. a (p + i) / a q) (q - p)
               ==> (exists x.
                        &0 < x /\
                        sum (0..q - p) (\i. (\i. a (p + i) / a q) i * x pow i) = &0))
              ==> (exists x. &0 < x /\ sum (0..n) (\i. a i * x pow i) = &0) [sufficient11] by ASM_SIMP_TAC
                [ADD_CLAUSES; ARITH_RULE `p:num <= q ==> p + q - p = q`], hyp, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, fact, fact2, sufficient12;
            qed by MP_TAC
              (ISPECL
                 [`\i. (a:num->real)(p + i) / a q`; `q - p:num`]
                 REAL_POLYFUN_HAS_POSITIVE_ROOT), hyp, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, fact, fact2, sufficient11;
          end;
          (exists m.
               ((0 <= m /\ m <= n) /\ ~(a m = &0)) /\
               (forall i. (0 <= i /\ i <= n) /\ ~(i <= m) ==> a i = &0))
          ==> (exists x. &0 < x /\ sum (0..n) (\i. a i * x pow i) = &0) [sufficient9] by DISCH_THEN (X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC), hyp, hyp3, hyp4, hyp5, hyp6, sufficient10;
        qed by ONCE_REWRITE_TAC [TAUT `p /\ ~q ==> r <=> p /\ ~r ==> q`], sufficient9;
      end;
      (exists i.
           ((0 <= i /\ i <= n) /\ ~(a i = &0)) /\
           (forall m. m < i /\ 0 <= m /\ m <= n ==> a m = &0))
      ==> (exists m.
               ((0 <= m /\ m <= n) /\ ~(a m = &0)) /\
               (forall i. (0 <= i /\ i <= n) /\ ~(a i = &0) ==> i <= m))
      ==> (exists x. &0 < x /\ sum (0..n) (\i. a i * x pow i) = &0) [sufficient7] by DISCH_THEN (X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC), hyp, sufficient8;
      (exists i.
           (i IN 0..n /\ ~(a i = &0)) /\
           (forall m. m < i ==> ~(m IN 0..n /\ ~(a m = &0))))
      ==> (exists m.
               (m IN 0..n /\ ~(a m = &0)) /\
               (forall i. i IN 0..n /\ ~(a i = &0) ==> i <= m))
      ==> (exists x. &0 < x /\ sum (0..n) (\i. a i * x pow i) = &0) [sufficient6] by REWRITE_TAC
        [TAUT `p ==> ~(q /\ r) <=> p /\ q ==> ~r`; IN_NUMSEG], sufficient7;
      (exists i.
           (i IN 0..n /\ ~(a i = &0)) /\
           (forall m. m < i ==> ~(m IN 0..n /\ ~(a m = &0))))
      ==> (exists i. i IN 0..n /\ ~(a i = &0)) /\
          (exists M. forall i. i IN 0..n /\ ~(a i = &0) ==> i <= M)
      ==> (exists x. &0 < x /\ sum (0..n) (\i. a i * x pow i) = &0) [sufficient5] by REWRITE_TAC [num_MAX], sufficient6;
      (exists i. i IN 0..n /\ ~(a i = &0))
      ==> (exists i. i IN 0..n /\ ~(a i = &0)) /\
          (exists M. forall i. i IN 0..n /\ ~(a i = &0) ==> i <= M)
      ==> (exists x. &0 < x /\ sum (0..n) (\i. a i * x pow i) = &0) [sufficient4] by GEN_REWRITE_TAC LAND_CONV [num_WOP], hyp, sufficient5;
    qed by ONCE_REWRITE_TAC [TAUT `a ==> b ==> c <=> a ==> a /\ b ==> c`], sufficient4;
  qed by SUBGOAL_THEN `?i. i IN 0..n /\ ~(a i = &0)` MP_TAC, hyp, first2, second2;
qed by SUBGOAL_THEN `?M. !i. i IN 0..n /\ ~(a i = &0) ==> i <= M`
  MP_TAC, hyp, first, second;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Define root multiplicities.                                               *)
(* ------------------------------------------------------------------------- *)

let multiplicity = new_definition
 `multiplicity f r =
        @k. ?a n. ~(sum(0..n) (\i. a i * r pow i) = &0) /\
                  !x. f(x) = (x - r) pow k * sum(0..n) (\i. a i * x pow i)`;;

let MULTIPLICITY_UNIQUE = Miz3_inline.prove
 (`!f a r b m k.
        (!x. f(x) = (x - r) pow k * sum(0..m) (\j. b j * x pow j)) /\
        ~(sum(0..m) (\j. b j * r pow j) = &0)
        ==> k = multiplicity f r`,
  ("@binding:100/descartes.ml:450:4:MULTIPLICITY_UNIQUE:0", {miz|!(f:real->real) (a:?1830470) (r:real) (b:num->real) (m:num) (k:num).
    (!(x:real).
         (f:real->real) (x:real) =
         (real_mul:real->real->real)
         ((real_pow:real->num->real)
          ((real_sub:real->real->real) (x:real) (r:real))
         (k:num))
         ((sum:(num->bool)->(num->real)->real) (0..(m:num))
         (\(j:num).
              (real_mul:real->real->real) ((b:num->real) (j:num))
              ((real_pow:real->num->real) (x:real) (j:num))))) /\
    ~((sum:(num->bool)->(num->real)->real) (0..(m:num))
      (\(j:num).
           (real_mul:real->real->real) ((b:num->real) (j:num))
           ((real_pow:real->num->real) (r:real) (j:num))) =
      (real_of_num:num->real)0)
    ==> (k:num) =
        (multiplicity:(real->real)->real->num) (f:real->real) (r:real) [1]
proof
  !(m:num) (k:num) (b:num->real) (f:real->real) (r:real).
      ~((sum:(num->bool)->(num->real)->real) (0..(m:num))
        (\(j:num).
             (real_mul:real->real->real) ((b:num->real) (j:num))
             ((real_pow:real->num->real) (r:real) (j:num))) =
        (real_of_num:num->real)0)
      ==> (!(x:real).
               (f:real->real) (x:real) =
               (real_mul:real->real->real)
               ((real_pow:real->num->real)
                ((real_sub:real->real->real) (x:real) (r:real))
               (k:num))
               ((sum:(num->bool)->(num->real)->real) (0..(m:num))
               (\(j:num).
                    (real_mul:real->real->real) ((b:num->real) (j:num))
                    ((real_pow:real->num->real) (x:real) (j:num)))))
      ==> (k:num) =
          (multiplicity:(real->real)->real->num) (f:real->real)
          (r:real) [2]
  proof
    let m k be num;
    let b be num->real;
    let f be real->real;
    let r be real;
    assume ~((sum:(num->bool)->(num->real)->real) (0..(m:num))
             (\(j:num).
                  (real_mul:real->real->real) ((b:num->real) (j:num))
                  ((real_pow:real->num->real) (r:real) (j:num))) =
             (real_of_num:num->real)0) [3];
    assume !(x:real).
               (f:real->real) (x:real) =
               (real_mul:real->real->real)
               ((real_pow:real->num->real)
                ((real_sub:real->real->real) (x:real) (r:real))
               (k:num))
               ((sum:(num->bool)->(num->real)->real) (0..(m:num))
               (\(j:num).
                    (real_mul:real->real->real) ((b:num->real) (j:num))
                    ((real_pow:real->num->real) (x:real) (j:num)))) [4];
    !(j:num).
    (\(k:num).
    ?(a:num->real) (n:num).
       ~((sum:(num->bool)->(num->real)->real) (0..(n:num))
         (\(i:num).
              (real_mul:real->real->real) ((a:num->real) (i:num))
              ((real_pow:real->num->real) (r:real) (i:num))) =
         (real_of_num:num->real)0) /\
       (!(x:real).
            (f:real->real) (x:real) =
            (real_mul:real->real->real)
            ((real_pow:real->num->real)
             ((real_sub:real->real->real) (x:real) (r:real))
            (k:num))
            ((sum:(num->bool)->(num->real)->real) (0..(n:num))
            (\(i:num).
                 (real_mul:real->real->real) ((a:num->real) (i:num))
                 ((real_pow:real->num->real) (x:real) (i:num))))))
    (j:num) =
    (j:num) =
    (k:num) [5]
    proof
      let j be num;
      !(n:num) (a:num->real).
          ~((sum:(num->bool)->(num->real)->real) (0..(n:num))
            (\(i:num).
                 (real_mul:real->real->real) ((a:num->real) (i:num))
                 ((real_pow:real->num->real) (r:real) (i:num))) =
            (real_of_num:num->real)0) /\
          (!(x:real).
               (real_mul:real->real->real)
               ((real_pow:real->num->real)
                ((real_sub:real->real->real) (x:real) (r:real))
               (k:num))
               ((sum:(num->bool)->(num->real)->real) (0..(m:num))
               (\(j:num).
                    (real_mul:real->real->real) ((b:num->real) (j:num))
                    ((real_pow:real->num->real) (x:real) (j:num)))) =
               (real_mul:real->real->real)
               ((real_pow:real->num->real)
                ((real_sub:real->real->real) (x:real) (r:real))
               (j:num))
               ((sum:(num->bool)->(num->real)->real) (0..(n:num))
               (\(i:num).
                    (real_mul:real->real->real) ((a:num->real) (i:num))
                    ((real_pow:real->num->real) (x:real) (i:num)))))
          ==> (j:num) = (k:num) [6]
      proof
        let n be num;
        let a be num->real;
        ~((sum:(num->bool)->(num->real)->real) (0..(n:num))
          (\(i:num).
               (real_mul:real->real->real) ((a:num->real) (i:num))
               ((real_pow:real->num->real) (r:real) (i:num))) =
          (real_of_num:num->real)0)
        ==> (!(x:real).
                 (real_mul:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_sub:real->real->real) (x:real) (r:real))
                 (k:num))
                 ((sum:(num->bool)->(num->real)->real) (0..(m:num))
                 (\(j:num).
                      (real_mul:real->real->real)
                      ((b:num->real) (j:num))
                      ((real_pow:real->num->real) (x:real) (j:num)))) =
                 (real_mul:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_sub:real->real->real) (x:real) (r:real))
                 (j:num))
                 ((sum:(num->bool)->(num->real)->real) (0..(n:num))
                 (\(i:num).
                      (real_mul:real->real->real)
                      ((a:num->real) (i:num))
                      ((real_pow:real->num->real) (x:real) (i:num)))))
        ==> (j:num) = (k:num) [7]
        proof
          assume ~((sum:(num->bool)->(num->real)->real) (0..(n:num))
                   (\(i:num).
                        (real_mul:real->real->real)
                        ((a:num->real) (i:num))
                        ((real_pow:real->num->real) (r:real) (i:num))) =
                   (real_of_num:num->real)0) [8];
          !(j:num).
              (j:num) <= (m:num)
              ==> 0 <= (j:num)
              ==> (\(x:real).
                       (real_mul:real->real->real)
                       ((b:num->real) (j:num))
                       ((real_pow:real->num->real) (x:real) (j:num))) real_continuous_on
                  (:real) [9]
          proof
            let j be num;
            assume (j:num) <= (m:num) [10];
            assume 0 <= (j:num) [11];
            (\(x:real). (x:real)) real_continuous_on (:real) [12]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [REAL_CONTINUOUS_ON_ID]),4,3,8,11,10;
            (\(x:real). (real_pow:real->num->real) (x:real) (j:num)) real_continuous_on
            (:real) [13]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_CONTINUOUS_ON_POW),4,3,8,11,10,12;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL),4,3,8,11,10,13;
          !(j:num).
              0 <= (j:num) /\ (j:num) <= (m:num)
              ==> (\(x:real).
                       (real_mul:real->real->real)
                       ((b:num->real) (j:num))
                       ((real_pow:real->num->real) (x:real) (j:num))) real_continuous_on
                  (:real) [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),4,3,8,9;
          (FINITE:(num->bool)->bool) (0..(m:num)) /\
          (!(j:num).
               (j:num) IN 0..(m:num)
               ==> (\(j:num) (x:real).
                        (real_mul:real->real->real)
                        ((b:num->real) (j:num))
                        ((real_pow:real->num->real) (x:real) (j:num)))
                   (j:num) real_continuous_on
                   (:real)) [15]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FINITE_NUMSEG; IN_NUMSEG])),4,3,8,14;
          (\(x:real).
               (sum:(num->bool)->(num->real)->real) (0..(m:num))
               (\(j:num).
                    (real_mul:real->real->real) ((b:num->real) (j:num))
                    ((real_pow:real->num->real) (x:real) (j:num)))) real_continuous_on
          (:real) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_CONTINUOUS_ON_SUM),4,3,8,15;
          !(i:num).
              (i:num) <= (n:num)
              ==> 0 <= (i:num)
              ==> (\(x:real).
                       (real_mul:real->real->real)
                       ((a:num->real) (i:num))
                       ((real_pow:real->num->real) (x:real) (i:num))) real_continuous_on
                  (:real) [17]
          proof
            let i be num;
            assume (i:num) <= (n:num) [18];
            assume 0 <= (i:num) [19];
            (\(x:real). (x:real)) real_continuous_on (:real) [20]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [REAL_CONTINUOUS_ON_ID]),4,3,8,19,18;
            (\(x:real). (real_pow:real->num->real) (x:real) (i:num)) real_continuous_on
            (:real) [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_CONTINUOUS_ON_POW),4,3,8,19,18,20;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL),4,3,8,19,18,21;
          !(i:num).
              0 <= (i:num) /\ (i:num) <= (n:num)
              ==> (\(x:real).
                       (real_mul:real->real->real)
                       ((a:num->real) (i:num))
                       ((real_pow:real->num->real) (x:real) (i:num))) real_continuous_on
                  (:real) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),4,3,8,17;
          (FINITE:(num->bool)->bool) (0..(n:num)) /\
          (!(i:num).
               (i:num) IN 0..(n:num)
               ==> (\(i:num) (x:real).
                        (real_mul:real->real->real)
                        ((a:num->real) (i:num))
                        ((real_pow:real->num->real) (x:real) (i:num)))
                   (i:num) real_continuous_on
                   (:real)) [23]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FINITE_NUMSEG; IN_NUMSEG])),4,3,8,22;
          (\(x:real).
               (sum:(num->bool)->(num->real)->real) (0..(n:num))
               (\(i:num).
                    (real_mul:real->real->real) ((a:num->real) (i:num))
                    ((real_pow:real->num->real) (x:real) (i:num)))) real_continuous_on
          (:real) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_CONTINUOUS_ON_SUM),4,3,8,23;
          (\(x:real).
               (sum:(num->bool)->(num->real)->real) (0..(m:num))
               (\(j:num).
                    (real_mul:real->real->real) ((b:num->real) (j:num))
                    ((real_pow:real->num->real) (x:real) (j:num)))) real_continuous_on
          (:real) /\
          (\(x:real).
               (sum:(num->bool)->(num->real)->real) (0..(n:num))
               (\(i:num).
                    (real_mul:real->real->real) ((a:num->real) (i:num))
                    ((real_pow:real->num->real) (x:real) (i:num)))) real_continuous_on
          (:real) [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,3,8,16,24;
          (\(x:real).
               (sum:(num->bool)->(num->real)->real) (0..(m:num))
               (\(j:num).
                    (real_mul:real->real->real) ((b:num->real) (j:num))
                    ((real_pow:real->num->real) (x:real) (j:num)))) real_continuous_on
          (:real) /\
          (\(x:real).
               (sum:(num->bool)->(num->real)->real) (0..(n:num))
               (\(i:num).
                    (real_mul:real->real->real) ((a:num->real) (i:num))
                    ((real_pow:real->num->real) (x:real) (i:num)))) real_continuous_on
          (:real) /\
          ~((sum:(num->bool)->(num->real)->real) (0..(m:num))
            (\(j:num).
                 (real_mul:real->real->real) ((b:num->real) (j:num))
                 ((real_pow:real->num->real) (r:real) (j:num))) =
            (real_of_num:num->real)0) /\
          ~((sum:(num->bool)->(num->real)->real) (0..(n:num))
            (\(i:num).
                 (real_mul:real->real->real) ((a:num->real) (i:num))
                 ((real_pow:real->num->real) (r:real) (i:num))) =
            (real_of_num:num->real)0) [26]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,8,25;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"!i j f g. f real_continuous_on (:real) /\\\\ g real_continuous_on (:real) /\\\\\\n               ~(f r = &0) /\\\\ ~(g r = &0)\\n               ==> (!x. (x - r) pow i * f(x) = (x - r) pow j * g(x))\\n                   ==> j = i\"),\n      (thenl_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (then_\n                           (thenl_\n                              (then_\n                                 (then_ (MATCH_MP_TAC WLOG_LT)\n                                    (REWRITE_TAC [])) CONJ_TAC)\n                              [MESON_TAC []; ALL_TAC])\n                           (MAP_EVERY X_GEN_TAC\n                              [parse_term \"i:num\"; parse_term \"j:num\"]))\n                        (REPEAT STRIP_TAC))\n                     (MATCH_MP_TAC (TAUT (parse_term \"F ==> p\"))))\n                  (MP_TAC\n                     (ISPECL\n                        [parse_term \"atreal r\";\n                        parse_term \"f:real->real\";\n                        parse_term \"(f:real->real) r\";\n                        parse_term \"&0\"] REALLIM_UNIQUE)))\n               (ASM_REWRITE_TAC [TRIVIAL_LIMIT_ATREAL])) CONJ_TAC)\n         [then_ (REWRITE_TAC [GSYM REAL_CONTINUOUS_ATREAL])\n            (ASM_MESON_TAC\n               [REAL_CONTINUOUS_ON_EQ_REAL_CONTINUOUS_AT;\n               REAL_OPEN_UNIV;\n               IN_UNIV]);\n         thenl_\n           (then_\n              (then_\n                 (then_ (MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY)\n                    (EXISTS_TAC\n                       (parse_term \"\\\\x:real. (x - r) pow (j - i) * g x\")))\n                 (REWRITE_TAC [])) CONJ_TAC)\n           [then_\n              (then_\n                 (then_\n                    (then_\n                       (then_\n                          (then_\n                             (then_\n                                (then_ (REWRITE_TAC [EVENTUALLY_ATREAL])\n                                   (EXISTS_TAC (parse_term \"&1\")))\n                                (REWRITE_TAC\n                                   [REAL_LT_01;\n                                   REAL_ARITH\n                                     (parse_term\n                                        \"&0 < abs(x - r) <=> ~(x = r)\")]))\n                             (X_GEN_TAC (parse_term \"x:real\"))) STRIP_TAC)\n                       (MATCH_MP_TAC\n                          (REAL_RING\n                             (parse_term\n                                \"!a. a * x = a * y /\\\\ ~(a = &0) ==> x = y\"))))\n                    (EXISTS_TAC (parse_term \"(x - r:real) pow i\")))\n                 (ASM_REWRITE_TAC\n                    [REAL_MUL_ASSOC; GSYM REAL_POW_ADD; REAL_POW_EQ_0]))\n              (ASM_SIMP_TAC\n                 [REAL_SUB_0;\n                 ARITH_RULE (parse_term \"i:num < j ==> i + j - i = j\")]);\n           thenl_\n             (then_\n                (then_\n                   (SUBST1_TAC\n                      (REAL_ARITH (parse_term \"&0 = &0 * (g:real->real) r\")))\n                   (MATCH_MP_TAC REALLIM_MUL)) CONJ_TAC)\n             [then_\n                (then_\n                   (then_ (REWRITE_TAC []) (MATCH_MP_TAC REALLIM_NULL_POW))\n                   (REWRITE_TAC [GSYM REALLIM_NULL; REALLIM_ATREAL_ID]))\n                ASM_ARITH_TAC;\n             then_ (REWRITE_TAC [GSYM REAL_CONTINUOUS_ATREAL])\n               (ASM_MESON_TAC\n                  [REAL_CONTINUOUS_ON_EQ_REAL_CONTINUOUS_AT;\n                  REAL_OPEN_UNIV;\n                  IN_UNIV])]]])) in\nMATCH_MP_TAC lemma"),4,3,8,26;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),4,3,7;
      !(a:num->real) (n:num).
          ~((sum:(num->bool)->(num->real)->real) (0..(n:num))
            (\(i:num).
                 (real_mul:real->real->real) ((a:num->real) (i:num))
                 ((real_pow:real->num->real) (r:real) (i:num))) =
            (real_of_num:num->real)0) /\
          (!(x:real).
               (real_mul:real->real->real)
               ((real_pow:real->num->real)
                ((real_sub:real->real->real) (x:real) (r:real))
               (k:num))
               ((sum:(num->bool)->(num->real)->real) (0..(m:num))
               (\(j:num).
                    (real_mul:real->real->real) ((b:num->real) (j:num))
                    ((real_pow:real->num->real) (x:real) (j:num)))) =
               (real_mul:real->real->real)
               ((real_pow:real->num->real)
                ((real_sub:real->real->real) (x:real) (r:real))
               (j:num))
               ((sum:(num->bool)->(num->real)->real) (0..(n:num))
               (\(i:num).
                    (real_mul:real->real->real) ((a:num->real) (i:num))
                    ((real_pow:real->num->real) (x:real) (i:num)))))
          ==> (j:num) = (k:num) [27]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT GEN_TAC),4,3,6;
      (\(k:num).
           ?(a:num->real) (n:num).
               ~((sum:(num->bool)->(num->real)->real) (0..(n:num))
                 (\(i:num).
                      (real_mul:real->real->real)
                      ((a:num->real) (i:num))
                      ((real_pow:real->num->real) (r:real) (i:num))) =
                 (real_of_num:num->real)0) /\
               (!(x:real).
                    (f:real->real) (x:real) =
                    (real_mul:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_sub:real->real->real) (x:real) (r:real))
                    (k:num))
                    ((sum:(num->bool)->(num->real)->real) (0..(n:num))
                    (\(i:num).
                         (real_mul:real->real->real)
                         ((a:num->real) (i:num))
                         ((real_pow:real->num->real) (x:real) (i:num))))))
      (j:num)
      ==> (j:num) = (k:num) [28]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [LEFT_IMP_EXISTS_THM])),4,3,27;
      ~((sum:(num->bool)->(num->real)->real) (0..(m:num))
        (\(i:num).
             (real_mul:real->real->real) ((b:num->real) (i:num))
             ((real_pow:real->num->real) (r:real) (i:num))) =
        (real_of_num:num->real)0) /\
      (!(x:real).
           (real_mul:real->real->real)
           ((real_pow:real->num->real)
            ((real_sub:real->real->real) (x:real) (r:real))
           (k:num))
           ((sum:(num->bool)->(num->real)->real) (0..(m:num))
           (\(j:num).
                (real_mul:real->real->real) ((b:num->real) (j:num))
                ((real_pow:real->num->real) (x:real) (j:num)))) =
           (real_mul:real->real->real)
           ((real_pow:real->num->real)
            ((real_sub:real->real->real) (x:real) (r:real))
           (k:num))
           ((sum:(num->bool)->(num->real)->real) (0..(m:num))
           (\(i:num).
                (real_mul:real->real->real) ((b:num->real) (i:num))
                ((real_pow:real->num->real) (x:real) (i:num))))) [29]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,3;
      ?(a:num->real) (n:num).
          ~((sum:(num->bool)->(num->real)->real) (0..(n:num))
            (\(i:num).
                 (real_mul:real->real->real) ((a:num->real) (i:num))
                 ((real_pow:real->num->real) (r:real) (i:num))) =
            (real_of_num:num->real)0) /\
          (!(x:real).
               (real_mul:real->real->real)
               ((real_pow:real->num->real)
                ((real_sub:real->real->real) (x:real) (r:real))
               (k:num))
               ((sum:(num->bool)->(num->real)->real) (0..(m:num))
               (\(j:num).
                    (real_mul:real->real->real) ((b:num->real) (j:num))
                    ((real_pow:real->num->real) (x:real) (j:num)))) =
               (real_mul:real->real->real)
               ((real_pow:real->num->real)
                ((real_sub:real->real->real) (x:real) (r:real))
               (k:num))
               ((sum:(num->bool)->(num->real)->real) (0..(n:num))
               (\(i:num).
                    (real_mul:real->real->real) ((a:num->real) (i:num))
                    ((real_pow:real->num->real) (x:real) (i:num))))) [30]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "b:num->real"; parse_term "m:num"]),4,3,29;
      (j:num) = (k:num)
      ==> (?(a:num->real) (n:num).
               ~((sum:(num->bool)->(num->real)->real) (0..(n:num))
                 (\(i:num).
                      (real_mul:real->real->real)
                      ((a:num->real) (i:num))
                      ((real_pow:real->num->real) (r:real) (i:num))) =
                 (real_of_num:num->real)0) /\
               (!(x:real).
                    (real_mul:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_sub:real->real->real) (x:real) (r:real))
                    (k:num))
                    ((sum:(num->bool)->(num->real)->real) (0..(m:num))
                    (\(j:num).
                         (real_mul:real->real->real)
                         ((b:num->real) (j:num))
                         ((real_pow:real->num->real) (x:real) (j:num)))) =
                    (real_mul:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_sub:real->real->real) (x:real) (r:real))
                    (k:num))
                    ((sum:(num->bool)->(num->real)->real) (0..(n:num))
                    (\(i:num).
                         (real_mul:real->real->real)
                         ((a:num->real) (i:num))
                         ((real_pow:real->num->real) (x:real) (i:num)))))) [31]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN SUBST1_TAC),4,3,30;
      (j:num) = (k:num)
      ==> (\(k:num).
               ?(a:num->real) (n:num).
                   ~((sum:(num->bool)->(num->real)->real) (0..(n:num))
                     (\(i:num).
                          (real_mul:real->real->real)
                          ((a:num->real) (i:num))
                          ((real_pow:real->num->real) (r:real) (i:num))) =
                     (real_of_num:num->real)0) /\
                   (!(x:real).
                        (f:real->real) (x:real) =
                        (real_mul:real->real->real)
                        ((real_pow:real->num->real)
                         ((real_sub:real->real->real) (x:real)
                         (r:real))
                        (k:num))
                        ((sum:(num->bool)->(num->real)->real)
                         (0..(n:num))
                        (\(i:num).
                             (real_mul:real->real->real)
                             ((a:num->real) (i:num))
                             ((real_pow:real->num->real) (x:real)
                             (i:num))))))
          (j:num) [32]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [LEFT_IMP_EXISTS_THM])),4,3,31;
    qed
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 2 (EQ_TAC)),4,3,28,32;
    !(y:num).
    (\(k:num).
    ?(a:num->real) (n:num).
       ~((sum:(num->bool)->(num->real)->real) (0..(n:num))
         (\(i:num).
              (real_mul:real->real->real) ((a:num->real) (i:num))
              ((real_pow:real->num->real) (r:real) (i:num))) =
         (real_of_num:num->real)0) /\
       (!(x:real).
            (f:real->real) (x:real) =
            (real_mul:real->real->real)
            ((real_pow:real->num->real)
             ((real_sub:real->real->real) (x:real) (r:real))
            (k:num))
            ((sum:(num->bool)->(num->real)->real) (0..(n:num))
            (\(i:num).
                 (real_mul:real->real->real) ((a:num->real) (i:num))
                 ((real_pow:real->num->real) (x:real) (i:num))))))
    (y:num) =
    (y:num) =
    (k:num) [33]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "j:num"))),4,3,5;
    (@(k:num).
    ?(a:num->real) (n:num).
    ~((sum:(num->bool)->(num->real)->real) (0..(n:num))
     (\(i:num).
          (real_mul:real->real->real) ((a:num->real) (i:num))
          ((real_pow:real->num->real) (r:real) (i:num))) =
     (real_of_num:num->real)0) /\
    (!(x:real).
        (f:real->real) (x:real) =
        (real_mul:real->real->real)
        ((real_pow:real->num->real)
         ((real_sub:real->real->real) (x:real) (r:real))
        (k:num))
        ((sum:(num->bool)->(num->real)->real) (0..(n:num))
        (\(i:num).
             (real_mul:real->real->real) ((a:num->real) (i:num))
             ((real_pow:real->num->real) (x:real) (i:num)))))) =
    (k:num) [34]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SELECT_UNIQUE),4,3,33;
    (k:num) =
    (@(k:num).
    ?(a:num->real) (n:num).
    ~((sum:(num->bool)->(num->real)->real) (0..(n:num))
     (\(i:num).
          (real_mul:real->real->real) ((a:num->real) (i:num))
          ((real_pow:real->num->real) (r:real) (i:num))) =
     (real_of_num:num->real)0) /\
    (!(x:real).
        (f:real->real) (x:real) =
        (real_mul:real->real->real)
        ((real_pow:real->num->real)
         ((real_sub:real->real->real) (x:real) (r:real))
        (k:num))
        ((sum:(num->bool)->(num->real)->real) (0..(n:num))
        (\(i:num).
             (real_mul:real->real->real) ((a:num->real) (i:num))
             ((real_pow:real->num->real) (x:real) (i:num)))))) [35]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC SYM_CONV),4,3,34;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [multiplicity]),4,3,35;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MULTIPLICITY_WORKS = Miz3_inline.prove
 (`!r n a.
    (?i. i IN 0..n /\ ~(a i = &0))
    ==> ?b m.
        ~(sum(0..m) (\i. b i * r pow i) = &0) /\
        !x. sum(0..n) (\i. a i * x pow i) =
            (x - r) pow multiplicity (\x. sum(0..n) (\i. a i * x pow i)) r *
            sum(0..m) (\i. b i * x pow i)`,
  ("@binding:100/descartes.ml:502:4:MULTIPLICITY_WORKS:0", {miz|!r n a. ((exists i. i IN 0..n /\ ~(a i = &0))
==> (exists b m.
         ~(sum (0..m) (\i. b i * r pow i) = &0) /\
         (forall x.
              sum (0..n) (\i. a i * x pow i) =
              (x - r) pow
              multiplicity (\x. sum (0..n) (\i. a i * x pow i)) r *
              sum (0..m) (\i. b i * x pow i))))
proof
  forall r n a.
      (exists i. i IN 0..n /\ ~(a i = &0))
      ==> (exists k a' n'.
               ~(sum (0..n') (\i. a' i * r pow i) = &0) /\
               (forall x.
                    sum (0..n) (\i. a i * x pow i) =
                    (x - r) pow k * sum (0..n') (\i. a' i * x pow i))) [sufficient2]
  proof
    let r be real;
    forall n.
        (forall m.
             m < n
             ==> (forall a.
                      (exists i. i IN 0..m /\ ~(a i = &0))
                      ==> (exists k a' n'.
                               ~(sum (0..n') (\i. a' i * r pow i) = &0) /\
                               (forall x.
                                    sum (0..m) (\i. a i * x pow i) =
                                    (x - r) pow k *
                                    sum (0..n') (\i. a' i * x pow i)))))
        ==> (forall a.
                 (exists i. i IN 0..n /\ ~(a i = &0))
                 ==> (exists k a' n'.
                          ~(sum (0..n') (\i. a' i * r pow i) = &0) /\
                          (forall x.
                               sum (0..n) (\i. a i * x pow i) =
                               (x - r) pow k *
                               sum (0..n') (\i. a' i * x pow i)))) [sufficient3]
    proof
      let n be num;
      assume forall m.
          m < n
          ==> (forall a.
                   (exists i. i IN 0..m /\ ~(a i = &0))
                   ==> (exists k a' n'.
                            ~(sum (0..n') (\i. a' i * r pow i) = &0) /\
                            (forall x.
                                 sum (0..m) (\i. a i * x pow i) =
                                 (x - r) pow k *
                                 sum (0..n') (\i. a' i * x pow i)))) [hyp];
      let a be num->real;
      cases;
      suppose a n = &0 [case_hyp];
        cases;
        suppose n = 0 [case_hyp2];
        qed by (ASM_REWRITE_TAC [NUMSEG_SING; IN_SING; UNWIND_THM2] THEN ASM_MESON_TAC []), hyp, case_hyp, case_hyp2;
        suppose ~(n = 0) [case_hyp3];
          assume exists i. i IN 0..n /\ ~(a i = &0) [hyp2];
          n - 1 < n
          ==> (forall a.
                   (exists i. i IN 0..n - 1 /\ ~(a i = &0))
                   ==> (exists k a' n'.
                            ~(sum (0..n') (\i. a' i * r pow i) = &0) /\
                            (forall x.
                                 sum (0..n - 1) (\i. a i * x pow i) =
                                 (x - r) pow k * sum (0..n') (\i. a' i * x pow i)))) [fact] by SPEC `n - 1`, hyp;
          n - 1 < n [first] by ASM_ARITH_TAC, case_hyp3;
          (forall a.
               (exists i. i IN 0..n - 1 /\ ~(a i = &0))
               ==> (exists k a' n'.
                        ~(sum (0..n') (\i. a' i * r pow i) = &0) /\
                        (forall x.
                             sum (0..n - 1) (\i. a i * x pow i) =
                             (x - r) pow k * sum (0..n') (\i. a' i * x pow i))))
          ==> (exists k a' n'.
                   ~(sum (0..n') (\i. a' i * r pow i) = &0) /\
                   (forall x.
                        sum (0..n) (\i. a i * x pow i) =
                        (x - r) pow k * sum (0..n') (\i. a' i * x pow i))) [second]
          proof
            now [sufficient9]
              let i be num;
              thus i IN 0..n /\ ~(a i = &0) ==> (exists i. i IN 0..n - 1 /\ ~(a i = &0))
              proof
                (0 <= i /\ i <= n) /\ ~(a i = &0)
                ==> (exists i. (0 <= i /\ i <= n - 1) /\ ~(a i = &0)) [sufficient10]
                proof
                  assume (0 <= i /\ i <= n) /\ ~(a i = &0) [hyp3];
                  i <= n - 1 [sufficient12]
                  proof
                    cases;
                    suppose i = n [case_hyp4];
                    qed by ASM_MESON_TAC [], case_hyp, case_hyp3, hyp3, case_hyp4;
                    suppose ~(i = n) [case_hyp5];
                    qed by ASM_ARITH_TAC, case_hyp, case_hyp3, hyp3, case_hyp5;
                  end;
                  (0 <= i /\ i <= n - 1) /\ ~(a i = &0) [sufficient11] by ASM_REWRITE_TAC [], case_hyp, case_hyp3, hyp3, sufficient12;
                qed by EXISTS_TAC `i:num`, case_hyp, case_hyp3, hyp3, sufficient11;
              qed by REWRITE_TAC [IN_NUMSEG], sufficient10;
            end;
            exists i. i IN 0..n - 1 /\ ~(a i = &0) [sufficient8] by FIRST_X_ASSUM (X_CHOOSE_THEN `i:num` MP_TAC), case_hyp, case_hyp3, hyp2, sufficient9;
            ((exists i. i IN 0..n - 1 /\ ~(a i = &0))
             ==> (exists k a' n'.
                      ~(sum (0..n') (\i. a' i * r pow i) = &0) /\
                      (forall x.
                           sum (0..n - 1) (\i. a i * x pow i) =
                           (x - r) pow k * sum (0..n') (\i. a' i * x pow i))))
            ==> (exists k a' n'.
                     ~(sum (0..n') (\i. a' i * r pow i) = &0) /\
                     (forall x.
                          sum (0..n - 1) (\i. a i * x pow i) =
                          (x - r) pow k * sum (0..n') (\i. a' i * x pow i))) [sufficient7] by DISCH_THEN MATCH_MP_TAC, case_hyp, case_hyp3, hyp2, sufficient8;
            ((exists i. i IN 0..n - 1 /\ ~(a i = &0))
             ==> (exists k a' n'.
                      ~(sum (0..n') (\i. a' i * r pow i) = &0) /\
                      (forall x.
                           sum (0..n - 1) (\i. a i * x pow i) =
                           (x - r) pow k * sum (0..n') (\i. a' i * x pow i))))
            ==> (exists k a' n'.
                     ~(sum (0..n') (\i. a' i * r pow i) = &0) /\
                     (forall x.
                          sum (0..n - 1) (\i. a i * x pow i) + &0 * x pow n =
                          (x - r) pow k * sum (0..n') (\i. a' i * x pow i))) [sufficient6] by REWRITE_TAC [REAL_MUL_LZERO; REAL_ADD_RID], sufficient7;
            ((exists i. i IN 0..n - 1 /\ ~(a i = &0))
             ==> (exists k a' n'.
                      ~(sum (0..n') (\i. a' i * r pow i) = &0) /\
                      (forall x.
                           sum (0..n - 1) (\i. a i * x pow i) =
                           (x - r) pow k * sum (0..n') (\i. a' i * x pow i))))
            ==> (exists k a' n'.
                     ~(sum (0..n') (\i. a' i * r pow i) = &0) /\
                     (forall x.
                          sum (0..n) (\i. a i * x pow i) =
                          (x - r) pow k * sum (0..n') (\i. a' i * x pow i))) [sufficient5] by ASM_SIMP_TAC [SUM_CLAUSES_RIGHT; LE_0; LE_1], case_hyp, case_hyp3, hyp2, sufficient6;
          qed by DISCH_THEN ((o) MP_TAC (SPEC `a:num->real`)), case_hyp, case_hyp3, hyp2, sufficient5;
          (n - 1 < n
           ==> (forall a.
                    (exists i. i IN 0..n - 1 /\ ~(a i = &0))
                    ==> (exists k a' n'.
                             ~(sum (0..n') (\i. a' i * r pow i) = &0) /\
                             (forall x.
                                  sum (0..n - 1) (\i. a i * x pow i) =
                                  (x - r) pow k *
                                  sum (0..n') (\i. a' i * x pow i)))))
          ==> (exists k a' n'.
                   ~(sum (0..n') (\i. a' i * r pow i) = &0) /\
                   (forall x.
                        sum (0..n) (\i. a i * x pow i) =
                        (x - r) pow k * sum (0..n') (\i. a' i * x pow i))) [sufficient4] by ANTS_TAC, case_hyp, case_hyp3, hyp2, first, second;
        qed by MATCH_MP_TAC, sufficient4, fact;
      end;
      suppose ~(a n = &0) [case_hyp6];
        exists k a' n'.
            ~(sum (0..n') (\i. a' i * r pow i) = &0) /\
            (forall x.
                 sum (0..n) (\i. a i * x pow i) =
                 (x - r) pow k * sum (0..n') (\i. a' i * x pow i)) [sufficient13]
        proof
          cases;
          suppose sum (0..n) (\i. a i * r pow i) = &0 [case_hyp7];
            cases;
            suppose n = 0 [case_hyp8];
              a 0 * r pow 0 = &0
              ==> (exists k a' n'.
                       ~(sum (0..n') (\i. a' i * r pow i) = &0) /\
                       (forall x.
                            a 0 * x pow 0 =
                            (x - r) pow k * sum (0..n') (\i. a' i * x pow i))) [sufficient15] by (REWRITE_TAC [real_pow; REAL_MUL_RID] THEN ASM_MESON_TAC []), hyp, case_hyp6, case_hyp8;
              sum (0..n) (\i. a i * r pow i) = &0
              ==> (exists k a' n'.
                       ~(sum (0..n') (\i. a' i * r pow i) = &0) /\
                       (forall x.
                            sum (0..n) (\i. a i * x pow i) =
                            (x - r) pow k * sum (0..n') (\i. a' i * x pow i))) [sufficient14] by ASM_REWRITE_TAC [NUMSEG_SING; IN_SING; UNWIND_THM2; SUM_SING], hyp, case_hyp6, case_hyp8, sufficient15;
            qed by MATCH_MP_TAC, sufficient14, case_hyp7;
            suppose ~(n = 0) [case_hyp9];
              now [sufficient18]
                let b be num->real;
                assume forall j. sum (j + 1..n) (\i. a i * r pow (i - j - 1)) = b j [hyp4];
                thus (forall x.
                     sum (0..n) (\i. a i * x pow i) =
                     (x - r) * sum (0..n - 1) (\j. b j * x pow j))
                ==> (exists k a' n'.
                         ~(sum (0..n') (\i. a' i * r pow i) = &0) /\
                         (forall x.
                              (x - r) * sum (0..n - 1) (\j. b j * x pow j) =
                              (x - r) pow k * sum (0..n') (\i. a' i * x pow i)))
                proof
                  now [sufficient20]
                    assume (\j. sum (j + 1..n) (\i. a i * r pow (i - j - 1))) = b [hyp5];
                    thus exists k a' n'.
                        ~(sum (0..n') (\i. a' i * r pow i) = &0) /\
                        (forall x.
                             (x - r) * sum (0..n - 1) (\j. b j * x pow j) =
                             (x - r) pow k * sum (0..n') (\i. a' i * x pow i))
                    proof
                      n - 1 < n
                      ==> (forall a.
                               (exists i. i IN 0..n - 1 /\ ~(a i = &0))
                               ==> (exists k a' n'.
                                        ~(sum (0..n') (\i. a' i * r pow i) = &0) /\
                                        (forall x.
                                             sum (0..n - 1) (\i. a i * x pow i) =
                                             (x - r) pow k * sum (0..n') (\i. a' i * x pow i)))) [fact2] by SPEC `n - 1`, hyp;
                      n - 1 < n [first2] by ASM_ARITH_TAC, case_hyp9;
                      (forall a.
                           (exists i. i IN 0..n - 1 /\ ~(a i = &0))
                           ==> (exists k a' n'.
                                    ~(sum (0..n') (\i. a' i * r pow i) = &0) /\
                                    (forall x.
                                         sum (0..n - 1) (\i. a i * x pow i) =
                                         (x - r) pow k * sum (0..n') (\i. a' i * x pow i))))
                      ==> (exists k a' n'.
                               ~(sum (0..n') (\i. a' i * r pow i) = &0) /\
                               (forall x.
                                    (x - r) * sum (0..n - 1) (\j. b j * x pow j) =
                                    (x - r) pow k * sum (0..n') (\i. a' i * x pow i))) [second2]
                      proof
                        exists i. i IN 0..n - 1 /\ ~(b i = &0) [first3]
                        proof
                          take n - 1;
                          ~(sum (n - 1 + 1..n) (\i. a i * r pow (i - (n - 1) - 1)) = &0) [sufficient24] by ASM_SIMP_TAC
                            [SUB_ADD;
                            LE_1;
                            SUM_SING_NUMSEG;
                            real_pow;
                            REAL_MUL_RID;
                            ARITH_RULE `n - (n - 1) - 1 = 0`], case_hyp6, case_hyp9;
                          ~(b (n - 1) = &0) [sufficient23] by EXPAND_TAC "b", case_hyp6, case_hyp7, case_hyp9, hyp5, sufficient24;
                        qed by REWRITE_TAC [IN_NUMSEG; LE_REFL; LE_0], sufficient23;
                        (exists k a' n'.
                             ~(sum (0..n') (\i. a' i * r pow i) = &0) /\
                             (forall x.
                                  sum (0..n - 1) (\i. b i * x pow i) =
                                  (x - r) pow k * sum (0..n') (\i. a' i * x pow i)))
                        ==> (exists k a' n'.
                                 ~(sum (0..n') (\i. a' i * r pow i) = &0) /\
                                 (forall x.
                                      (x - r) * sum (0..n - 1) (\j. b j * x pow j) =
                                      (x - r) pow k * sum (0..n') (\i. a' i * x pow i))) [second3]
                        proof
                          now [sufficient25]
                            let k be num;
                            thus (exists a' n'.
                                 ~(sum (0..n') (\i. a' i * r pow i) = &0) /\
                                 (forall x.
                                      sum (0..n - 1) (\i. b i * x pow i) =
                                      (x - r) pow k * sum (0..n') (\i. a' i * x pow i)))
                            ==> (exists a' n'.
                                     ~(sum (0..n') (\i. a' i * r pow i) = &0) /\
                                     (forall x.
                                          (x - r) * sum (0..n - 1) (\j. b j * x pow j) =
                                          (x - r) pow SUC k * sum (0..n') (\i. a' i * x pow i)))
                            proof
                              now [sufficient26]
                                let n' be num;
                                let a' be num->real;
                                thus ~(sum (0..n') (\i. a' i * r pow i) = &0) /\
                                (forall x.
                                     sum (0..n - 1) (\i. b i * x pow i) =
                                     (x - r) pow k * sum (0..n') (\i. a' i * x pow i))
                                ==> ~(sum (0..n') (\i. a' i * r pow i) = &0) /\
                                    (forall x.
                                         (x - r) * sum (0..n - 1) (\j. b j * x pow j) =
                                         (x - r) pow SUC k * sum (0..n') (\i. a' i * x pow i))
                                proof
                                  assume ~(sum (0..n') (\i. a' i * r pow i) = &0) /\
                                  (forall x.
                                       sum (0..n - 1) (\i. b i * x pow i) =
                                       (x - r) pow k * sum (0..n') (\i. a' i * x pow i)) [hyp6];
                                qed by ASM_REWRITE_TAC [real_pow; GSYM REAL_MUL_ASSOC], case_hyp6, case_hyp7, case_hyp9, hyp5, hyp6;
                              end;
                            qed by REPEAT (then_ (MATCH_MP_TAC MONO_EXISTS) GEN_TAC), case_hyp6, case_hyp7, case_hyp9, hyp5, sufficient26;
                          end;
                        qed by DISCH_THEN
                          (X_CHOOSE_THEN `k:num`
                             (fun th -> then_ (EXISTS_TAC `SUC k`) (MP_TAC th))), case_hyp6, case_hyp7, case_hyp9, hyp5, sufficient25;
                        ((exists i. i IN 0..n - 1 /\ ~(b i = &0))
                         ==> (exists k a' n'.
                                  ~(sum (0..n') (\i. a' i * r pow i) = &0) /\
                                  (forall x.
                                       sum (0..n - 1) (\i. b i * x pow i) =
                                       (x - r) pow k * sum (0..n') (\i. a' i * x pow i))))
                        ==> (exists k a' n'.
                                 ~(sum (0..n') (\i. a' i * r pow i) = &0) /\
                                 (forall x.
                                      (x - r) * sum (0..n - 1) (\j. b j * x pow j) =
                                      (x - r) pow k * sum (0..n') (\i. a' i * x pow i))) [sufficient22] by ANTS_TAC, case_hyp6, case_hyp7, case_hyp9, hyp5, first3, second3;
                      qed by DISCH_THEN ((o) MP_TAC (SPEC `b:num->real`)), case_hyp6, case_hyp7, case_hyp9, hyp5, sufficient22;
                      (n - 1 < n
                       ==> (forall a.
                                (exists i. i IN 0..n - 1 /\ ~(a i = &0))
                                ==> (exists k a' n'.
                                         ~(sum (0..n') (\i. a' i * r pow i) = &0) /\
                                         (forall x.
                                              sum (0..n - 1) (\i. a i * x pow i) =
                                              (x - r) pow k *
                                              sum (0..n') (\i. a' i * x pow i)))))
                      ==> (exists k a' n'.
                               ~(sum (0..n') (\i. a' i * r pow i) = &0) /\
                               (forall x.
                                    (x - r) * sum (0..n - 1) (\j. b j * x pow j) =
                                    (x - r) pow k * sum (0..n') (\i. a' i * x pow i))) [sufficient21] by ANTS_TAC, case_hyp6, case_hyp7, case_hyp9, hyp5, first2, second2;
                    qed by MATCH_MP_TAC, sufficient21, fact2;
                  end;
                  exists k a' n'.
                      ~(sum (0..n') (\i. a' i * r pow i) = &0) /\
                      (forall x.
                           (x - r) * sum (0..n - 1) (\j. b j * x pow j) =
                           (x - r) pow k * sum (0..n') (\i. a' i * x pow i)) [sufficient19] by FIRST_X_ASSUM ((o) ASSUME_TAC (GEN_REWRITE_RULE I [GSYM FUN_EQ_THM])), hyp, case_hyp6, case_hyp7, case_hyp9, hyp4, sufficient20;
                qed by DISCH_THEN (K ALL_TAC), hyp, case_hyp6, case_hyp7, case_hyp9, hyp4, sufficient19;
              end;
              (forall x.
                   sum (0..n) (\i. a i * x pow i) =
                   (x - r) *
                   sum (0..n - 1)
                   (\j. sum (j + 1..n) (\i. a i * r pow (i - j - 1)) * x pow j))
              ==> (exists k a' n'.
                       ~(sum (0..n') (\i. a' i * r pow i) = &0) /\
                       (forall x.
                            (x - r) *
                            sum (0..n - 1)
                            (\j.
                                 sum (j + 1..n) (\i. a i * r pow (i - j - 1)) *
                                 x pow j) =
                            (x - r) pow k * sum (0..n') (\i. a' i * x pow i))) [sufficient17] by ABBREV_TAC `b j = sum (j + 1..n) (\i. a i * r pow (i - j - 1))`, hyp, case_hyp6, case_hyp7, case_hyp9, sufficient18;
              (forall x.
                   1 <= n
                   ==> sum (0..n) (\i. a i * x pow i) -
                       sum (0..n) (\i. a i * r pow i) =
                       (x - r) *
                       sum (0..n - 1)
                       (\j. sum (j + 1..n) (\i. a i * r pow (i - j - 1)) * x pow j))
              ==> (exists k a' n'.
                       ~(sum (0..n') (\i. a' i * r pow i) = &0) /\
                       (forall x.
                            sum (0..n) (\i. a i * x pow i) =
                            (x - r) pow k * sum (0..n') (\i. a' i * x pow i))) [sufficient16] by ASM_SIMP_TAC [LE_1; REAL_SUB_RZERO], hyp, case_hyp6, case_hyp7, case_hyp9, sufficient17;
            qed by MP_TAC
              (GEN `x:real`
                 (ISPECL
                    [`a:num->real`;
                    `x:real`;
                    `r:real`;
                    `n:num`] REAL_SUB_POLYFUN)), hyp, case_hyp6, case_hyp7, case_hyp9, sufficient16;
          end;
          suppose ~(sum (0..n) (\i. a i * r pow i) = &0) [case_hyp10];
          qed by (MAP_EVERY EXISTS_TAC
            [`0`; `a:num->real`; `n:num`] THEN ASM_REWRITE_TAC [real_pow; REAL_MUL_LID]), hyp, case_hyp6, case_hyp10;
        end;
      qed by DISCH_THEN (K ALL_TAC), hyp, case_hyp6, sufficient13;
    end;
  qed by MATCH_MP_TAC num_WF, sufficient3;
  forall r n a.
      (exists i. i IN 0..n /\ ~(a i = &0))
      ==> (exists b m.
               ~(sum (0..m) (\i. b i * r pow i) = &0) /\
               (forall x.
                    sum (0..n) (\i. a i * x pow i) =
                    (x - r) pow
                    (@k.
                         exists a' n'.
                             ~(sum (0..n') (\i. a' i * r pow i) = &0) /\
                             (forall x.
                                  sum (0..n) (\i. a i * x pow i) =
                                  (x - r) pow k *
                                  sum (0..n') (\i. a' i * x pow i))) *
                    sum (0..m) (\i. b i * x pow i))) [sufficient] by CONV_TAC (ONCE_DEPTH_CONV SELECT_CONV), sufficient2;
qed by REWRITE_TAC [multiplicity], sufficient;
|miz}));;

let MULTIPLICITY_OTHER_ROOT = Miz3_inline.prove
 (`!a n r s.
    ~(r = s) /\ (?i. i IN 0..n /\ ~(a i = &0))
     ==> multiplicity (\x. (x - r) pow m * sum(0..n) (\i. a i * x pow i)) s =
         multiplicity (\x.  sum(0..n) (\i. a i * x pow i)) s`,
  ("@binding:100/descartes.ml:555:4:MULTIPLICITY_OTHER_ROOT:0", {miz|parameter m be num;
!a n r s. (~(r = s) /\ (exists i. i IN 0..n /\ ~(a i = &0))
==> multiplicity (\x. (x - r) pow m * sum (0..n) (\i. a i * x pow i)) s =
    multiplicity (\x. sum (0..n) (\i. a i * x pow i)) s)
proof
  let a be num->real;
  let n be num;
  let r s be real;
  assume ~(r = s) /\ (exists i. i IN 0..n /\ ~(a i = &0)) [hyp];
  now [sufficient7]
    let p be num;
    let c be num->real;
    thus ~(sum (0..p) (\i. c i * s pow i) = &0) /\
    (forall x.
         sum (0..n) (\i. a i * x pow i) =
         (x - s) pow multiplicity (\x. sum (0..n) (\i. a i * x pow i)) s *
         sum (0..p) (\i. c i * x pow i))
    ==> (exists b m'.
             (forall x.
                  (x - r) pow m * sum (0..n) (\i. a i * x pow i) =
                  (x - s) pow
                  multiplicity (\x. sum (0..n) (\i. a i * x pow i)) s *
                  sum (0..m') (\j. b j * x pow j)) /\
             ~(sum (0..m') (\j. b j * s pow j) = &0))
    proof
      now [sufficient8]
        assume ~(sum (0..p) (\i. c i * s pow i) = &0) [hyp2];
        assume forall x.
            (x - s) pow multiplicity (\x. sum (0..n) (\i. a i * x pow i)) s *
            sum (0..p) (\i. c i * x pow i) =
            sum (0..n) (\i. a i * x pow i) [hyp3];
        thus exists b m'.
            (forall x.
                 (x - r) pow m * sum (0..n) (\i. a i * x pow i) =
                 (x - s) pow
                 multiplicity (\x. sum (0..n) (\i. a i * x pow i)) s *
                 sum (0..m') (\j. b j * x pow j)) /\
            ~(sum (0..m') (\j. b j * s pow j) = &0)
        proof
          exists b q.
              forall x.
                  sum (0..q) (\j. b j * x pow j) =
                  (x - r) pow m * sum (0..p) (\i. c i * x pow i) [first]
          proof
            forall p c.
                exists b q.
                    forall x.
                        sum (0..q) (\j. b j * x pow j) =
                        (x - r) pow 0 * sum (0..p) (\i. c i * x pow i) [base]
            proof
              let p be num;
              let c be num->real;
            qed by (MAP_EVERY EXISTS_TAC [`c:num->real`; `p:num`] THEN ASM_REWRITE_TAC [real_pow; REAL_MUL_LID]);
            now [step]
              let m be num;
              assume forall p c.
                  exists b q.
                      forall x.
                          sum (0..q) (\j. b j * x pow j) =
                          (x - r) pow m * sum (0..p) (\i. c i * x pow i) [hyp4];
              thus forall p c.
                  exists b q.
                      forall x.
                          sum (0..q) (\j. b j * x pow j) =
                          (x - r) pow SUC m * sum (0..p) (\i. c i * x pow i)
              proof
                let p be num;
                let c be num->real;
                exists b q.
                    forall x.
                        sum (0..q) (\j. b j * x pow j) =
                        (x - r) pow m * sum (0..p) (\i. c i * x pow i) [fact] by SPECL [`p:num`; `c:num->real`], hyp4;
                now [sufficient13]
                  let n be num;
                  let a be num->real;
                  thus (forall x.
                       sum (0..n) (\j. a j * x pow j) =
                       (x - r) pow m * sum (0..p) (\i. c i * x pow i))
                  ==> (exists b q.
                           forall x.
                               sum (0..q) (\j. b j * x pow j) =
                               (x - r) pow SUC m * sum (0..p) (\i. c i * x pow i))
                  proof
                    now [sufficient14]
                      assume forall x.
                          (x - r) pow m * sum (0..p) (\i. c i * x pow i) =
                          sum (0..n) (\j. a j * x pow j) [hyp5];
                      thus exists b q.
                          forall x.
                              sum (0..q) (\j. b j * x pow j) =
                              (x - r) pow SUC m * sum (0..p) (\i. c i * x pow i)
                      proof
                        exists b q.
                            forall x.
                                sum (0..q) (\j. b j * x pow j) =
                                (x - r) * sum (0..n) (\j. a j * x pow j) [sufficient15]
                        proof
                          take \i.
                              (if 0 < i then a (i - 1) else &0) -
                              (if i <= n then r * a i else &0);
                          take n + 1;
                          forall x.
                              sum (0..n + 1) (\j. (if 0 < j then a (j - 1) else &0) * x pow j) -
                              sum (0..n + 1) (\j. (if j <= n then r * a j else &0) * x pow j) =
                              x * sum (0..n) (\j. a j * x pow j) -
                              r * sum (0..n) (\j. a j * x pow j) [sufficient16]
                          proof
                            let x be real;
                            sum (0..n + 1) (\j. (if 0 < j then a (j - 1) else &0) * x pow j) =
                            x * sum (0..n) (\j. a j * x pow j) [first2]
                            proof
                              forall i.
                                  0 <= i /\ i <= n
                                  ==> (\i. a i * x pow i * x) i = (\x'. x * a x' * x pow x') i [sufficient23] by REWRITE_TAC [REAL_MUL_AC];
                              sum (0..n) (\i. a i * x pow i * x) =
                              sum (0..n) (\x'. x * a x' * x pow x') [sufficient22] by MATCH_MP_TAC SUM_EQ_NUMSEG, sufficient23;
                              sum (0..n) (\i. a ((i + 1) - 1) * x pow (i + 1)) =
                              x * sum (0..n) (\j. a j * x pow j) [sufficient21] by REWRITE_TAC [GSYM SUM_LMUL; ADD_SUB; REAL_POW_ADD; REAL_POW_1], sufficient22;
                              &0 * x pow 0 +
                              sum (0..n)
                              (\i. (if 0 < i + 1 then a ((i + 1) - 1) else &0) * x pow (i + 1)) =
                              x * sum (0..n) (\j. a j * x pow j) [sufficient20] by REWRITE_TAC
                                [REAL_MUL_LZERO; REAL_ADD_LID; ARITH_RULE `0 < i + 1`], sufficient21;
                              (if 0 < 0 then a (0 - 1) else &0) * x pow 0 +
                              sum (0 + 1..n + 1) (\j. (if 0 < j then a (j - 1) else &0) * x pow j) =
                              x * sum (0..n) (\j. a j * x pow j) [sufficient19] by REWRITE_TAC [SUM_OFFSET; LT_REFL], sufficient20;
                              0 <= n + 1
                              ==> (if 0 < 0 then a (0 - 1) else &0) * x pow 0 +
                                  sum (0 + 1..n + 1)
                                  (\j. (if 0 < j then a (j - 1) else &0) * x pow j) =
                                  x * sum (0..n) (\j. a j * x pow j) [sufficient18] by DISCH_THEN (K ALL_TAC), hyp5, sufficient19;
                              0 <= n + 1
                              ==> sum (0..n + 1) (\j. (if 0 < j then a (j - 1) else &0) * x pow j) =
                                  x * sum (0..n) (\j. a j * x pow j) [sufficient17] by SIMP_TAC [SUM_CLAUSES_LEFT], hyp5, sufficient18;
                            qed by MP_TAC (ARITH_RULE `0 <= n + 1`), hyp5, sufficient17;
                            sum (0..n + 1) (\j. (if j <= n then r * a j else &0) * x pow j) =
                            r * sum (0..n) (\j. a j * x pow j) [second]
                            proof
                              forall i.
                                  0 <= i /\ i <= n
                                  ==> (\j. (r * a j) * x pow j) i = (\x'. r * a x' * x pow x') i [sufficient27] by REWRITE_TAC [REAL_MUL_AC];
                              sum (0..n) (\j. (r * a j) * x pow j) =
                              sum (0..n) (\x'. r * a x' * x pow x') [sufficient26] by MATCH_MP_TAC SUM_EQ_NUMSEG, sufficient27;
                              sum (0..n) (\j. (if j <= n then r * a j else &0) * x pow j) +
                              &0 * x pow (n + 1) =
                              r * sum (0..n) (\j. a j * x pow j) [sufficient25] by SIMP_TAC [REAL_MUL_LZERO; REAL_ADD_RID; GSYM SUM_LMUL], hyp5, sufficient26;
                              sum (0..(n + 1) - 1) (\j. (if j <= n then r * a j else &0) * x pow j) +
                              (if n + 1 <= n then r * a (n + 1) else &0) * x pow (n + 1) =
                              r * sum (0..n) (\j. a j * x pow j) [sufficient24] by REWRITE_TAC [ADD_SUB; ARITH_RULE `~(n + 1 <= n)`], sufficient25;
                            qed by SIMP_TAC [SUM_CLAUSES_RIGHT; LE_0; ARITH_RULE `0 < n + 1`], hyp5, sufficient24;
                          qed by BINOP_TAC, hyp5, first2, second;
                        qed by REWRITE_TAC [REAL_SUB_RDISTRIB; SUM_SUB_NUMSEG], sufficient16;
                      qed by ASM_REWRITE_TAC [real_pow; GSYM REAL_MUL_ASSOC], hyp5, sufficient15;
                    end;
                  qed by DISCH_THEN ((o) ASSUME_TAC GSYM), sufficient14;
                end;
                forall b q.
                    (forall x.
                         sum (0..q) (\j. b j * x pow j) =
                         (x - r) pow m * sum (0..p) (\i. c i * x pow i))
                    ==> (exists b q.
                             forall x.
                                 sum (0..q) (\j. b j * x pow j) =
                                 (x - r) pow SUC m * sum (0..p) (\i. c i * x pow i)) [sufficient12] by MAP_EVERY X_GEN_TAC [`a:num->real`; `n:num`], sufficient13;
                (exists b q.
                     forall x.
                         sum (0..q) (\j. b j * x pow j) =
                         (x - r) pow m * sum (0..p) (\i. c i * x pow i))
                ==> (exists b q.
                         forall x.
                             sum (0..q) (\j. b j * x pow j) =
                             (x - r) pow SUC m * sum (0..p) (\i. c i * x pow i)) [sufficient11] by REWRITE_TAC [LEFT_IMP_EXISTS_THM], sufficient12;
              qed by MATCH_MP_TAC, sufficient11, fact;
            end;
            forall m p c.
                exists b q.
                    forall x.
                        sum (0..q) (\j. b j * x pow j) =
                        (x - r) pow m * sum (0..p) (\i. c i * x pow i) [sufficient10] by INDUCT_TAC, base, step;
            forall m p c.
                exists b q.
                    forall x.
                        sum (0..q) (\j. b j * x pow j) =
                        (x - r) pow m * sum (0..p) (\i. c i * x pow i) [sufficient9] by POP_ASSUM_LIST (K ALL_TAC), hyp, hyp2, hyp3, sufficient10;
          qed by MAP_EVERY (fun t -> SPEC_TAC (t, t))
            [`c:num->real`; `p:num`; `m:num`], hyp, hyp2, hyp3, sufficient9;
          (exists b q.
               forall x.
                   sum (0..q) (\j. b j * x pow j) =
                   (x - r) pow m * sum (0..p) (\i. c i * x pow i))
          ==> (exists b m'.
                   (forall x.
                        (x - r) pow m * sum (0..n) (\i. a i * x pow i) =
                        (x - s) pow
                        multiplicity (\x. sum (0..n) (\i. a i * x pow i)) s *
                        sum (0..m') (\j. b j * x pow j)) /\
                   ~(sum (0..m') (\j. b j * s pow j) = &0)) [second2]
          proof
            now [sufficient28]
              let q be num;
              let b be num->real;
              thus (forall x.
                   sum (0..q) (\j. b j * x pow j) =
                   (x - r) pow m * sum (0..p) (\i. c i * x pow i))
              ==> (forall x.
                       (x - r) pow m * sum (0..n) (\i. a i * x pow i) =
                       (x - s) pow
                       multiplicity (\x. sum (0..n) (\i. a i * x pow i)) s *
                       sum (0..q) (\j. b j * x pow j)) /\
                  ~(sum (0..q) (\j. b j * s pow j) = &0)
              proof
                assume forall x.
                    sum (0..q) (\j. b j * x pow j) =
                    (x - r) pow m * sum (0..p) (\i. c i * x pow i) [hyp6];
              qed by ASM_REWRITE_TAC [REAL_RING `r * x = s * r * y <=> r = &0 \/ s * y = x`; REAL_ENTIRE; REAL_POW_EQ_0; REAL_SUB_0], hyp, hyp2, hyp3, hyp6;
            end;
          qed by REPEAT (then_ (MATCH_MP_TAC MONO_EXISTS) GEN_TAC), hyp, hyp2, hyp3, sufficient28;
        qed by SUBGOAL_THEN
          `?b q. !x. sum(0..q) (\j. b j * x pow j) =
                      (x - r) pow m * sum (0..p) (\i. c i * x pow i)`
          MP_TAC, hyp, hyp2, hyp3, first, second2;
      end;
    qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ((o) ASSUME_TAC GSYM)), hyp, sufficient8;
  end;
  forall b m'.
      ~(sum (0..m') (\i. b i * s pow i) = &0) /\
      (forall x.
           sum (0..n) (\i. a i * x pow i) =
           (x - s) pow
           multiplicity (\x. sum (0..n) (\i. a i * x pow i)) s *
           sum (0..m') (\i. b i * x pow i))
      ==> (exists b m'.
               (forall x.
                    (x - r) pow m * sum (0..n) (\i. a i * x pow i) =
                    (x - s) pow
                    multiplicity (\x. sum (0..n) (\i. a i * x pow i)) s *
                    sum (0..m') (\j. b j * x pow j)) /\
               ~(sum (0..m') (\j. b j * s pow j) = &0)) [sufficient6] by MAP_EVERY X_GEN_TAC [`c:num->real`; `p:num`], hyp, sufficient7;
  (exists b m.
       ~(sum (0..m) (\i. b i * s pow i) = &0) /\
       (forall x.
            sum (0..n) (\i. a i * x pow i) =
            (x - s) pow
            multiplicity (\x. sum (0..n) (\i. a i * x pow i)) s *
            sum (0..m) (\i. b i * x pow i)))
  ==> (exists b m'.
           (forall x.
                (x - r) pow m * sum (0..n) (\i. a i * x pow i) =
                (x - s) pow
                multiplicity (\x. sum (0..n) (\i. a i * x pow i)) s *
                sum (0..m') (\j. b j * x pow j)) /\
           ~(sum (0..m') (\j. b j * s pow j) = &0)) [sufficient5] by REWRITE_TAC [LEFT_IMP_EXISTS_THM], sufficient6;
  ((exists i. i IN 0..n /\ ~(a i = &0))
   ==> (exists b m.
            ~(sum (0..m) (\i. b i * s pow i) = &0) /\
            (forall x.
                 sum (0..n) (\i. a i * x pow i) =
                 (x - s) pow
                 multiplicity (\x. sum (0..n) (\i. a i * x pow i)) s *
                 sum (0..m) (\i. b i * x pow i))))
  ==> (exists b m'.
           (forall x.
                (x - r) pow m * sum (0..n) (\i. a i * x pow i) =
                (x - s) pow
                multiplicity (\x. sum (0..n) (\i. a i * x pow i)) s *
                sum (0..m') (\j. b j * x pow j)) /\
           ~(sum (0..m') (\j. b j * s pow j) = &0)) [sufficient4] by ASM_REWRITE_TAC [], hyp, sufficient5;
  exists b m'.
      (forall x.
           (x - r) pow m * sum (0..n) (\i. a i * x pow i) =
           (x - s) pow
           multiplicity (\x. sum (0..n) (\i. a i * x pow i)) s *
           sum (0..m') (\j. b j * x pow j)) /\
      ~(sum (0..m') (\j. b j * s pow j) = &0) [sufficient3] by MP_TAC
    (ISPECL [`s:real`; `n:num`; `a:num->real`]
       MULTIPLICITY_WORKS), hyp, sufficient4;
  exists b m'.
      (forall x.
           (\x. (x - r) pow m * sum (0..n) (\i. a i * x pow i)) x =
           (x - s) pow
           multiplicity (\x. sum (0..n) (\i. a i * x pow i)) s *
           sum (0..m') (\j. b j * x pow j)) /\
      ~(sum (0..m') (\j. b j * s pow j) = &0) [sufficient2] by REWRITE_TAC [], sufficient3;
  multiplicity (\x. sum (0..n) (\i. a i * x pow i)) s =
  multiplicity (\x. (x - r) pow m * sum (0..n) (\i. a i * x pow i)) s [sufficient] by MATCH_MP_TAC MULTIPLICITY_UNIQUE, sufficient2;
qed by CONV_TAC SYM_CONV, hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The main lemmas to be applied iteratively.                                *)
(* ------------------------------------------------------------------------- *)

let VARIATION_POSITIVE_ROOT_FACTOR = Miz3_inline.prove
 (`!a n r.
    ~(a n = &0) /\ &0 < r /\ sum(0..n) (\i. a i * r pow i) = &0
    ==> ?b. ~(b(n - 1) = &0) /\
            (!x. sum(0..n) (\i. a i * x pow i) =
                 (x - r) * sum(0..n-1) (\i. b i * x pow i)) /\
            ?d. ODD d /\ variation(0..n) a = variation(0..n-1) b + d`,
  ("@binding:100/descartes.ml:605:4:VARIATION_POSITIVE_ROOT_FACTOR:0", {miz|!(a:num->real) (n:num) (r:real).
    ~((a:num->real) (n:num) = (real_of_num:num->real)0) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (r:real) /\
    (sum:(num->bool)->(num->real)->real) (0..(n:num))
    (\(i:num).
         (real_mul:real->real->real) ((a:num->real) (i:num))
         ((real_pow:real->num->real) (r:real) (i:num))) =
    (real_of_num:num->real)0
    ==> (?(b:num->real).
             ~((b:num->real) ((n:num) - 1) = (real_of_num:num->real)0) /\
             (!(x:real).
                  (sum:(num->bool)->(num->real)->real) (0..(n:num))
                  (\(i:num).
                       (real_mul:real->real->real)
                       ((a:num->real) (i:num))
                       ((real_pow:real->num->real) (x:real) (i:num))) =
                  (real_mul:real->real->real)
                  ((real_sub:real->real->real) (x:real) (r:real))
                  ((sum:(num->bool)->(num->real)->real)
                   (0..(n:num) - 1)
                  (\(i:num).
                       (real_mul:real->real->real)
                       ((b:num->real) (i:num))
                       ((real_pow:real->num->real) (x:real) (i:num))))) /\
             (?(d:num).
                  (ODD:num->bool) (d:num) /\
                  (variation:(num->bool)->(num->real)->num)
                  (0..(n:num))
                  (a:num->real) =
                  (variation:(num->bool)->(num->real)->num)
                  (0..(n:num) - 1)
                  (b:num->real) +
                  (d:num))) [1]
proof
  !(r:real) (a:num->real) (n:num).
      ~((a:num->real) (n:num) = (real_of_num:num->real)0) /\
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (r:real) /\
      (sum:(num->bool)->(num->real)->real) (0..(n:num))
      (\(i:num).
           (real_mul:real->real->real) ((a:num->real) (i:num))
           ((real_pow:real->num->real) (r:real) (i:num))) =
      (real_of_num:num->real)0
      ==> (?(b:num->real).
               ~((b:num->real) ((n:num) - 1) =
                 (real_of_num:num->real)0) /\
               (!(x:real).
                    (sum:(num->bool)->(num->real)->real) (0..(n:num))
                    (\(i:num).
                         (real_mul:real->real->real)
                         ((a:num->real) (i:num))
                         ((real_pow:real->num->real) (x:real) (i:num))) =
                    (real_mul:real->real->real)
                    ((real_sub:real->real->real) (x:real) (r:real))
                    ((sum:(num->bool)->(num->real)->real)
                     (0..(n:num) - 1)
                    (\(i:num).
                         (real_mul:real->real->real)
                         ((b:num->real) (i:num))
                         ((real_pow:real->num->real) (x:real) (i:num))))) /\
               (?(d:num).
                    (ODD:num->bool) (d:num) /\
                    (variation:(num->bool)->(num->real)->num)
                    (0..(n:num))
                    (a:num->real) =
                    (variation:(num->bool)->(num->real)->num)
                    (0..(n:num) - 1)
                    (b:num->real) +
                    (d:num))) [2]
  proof
    let r be real;
    let a be num->real;
    let n be num;
    (n:num) = 0
    ==> ~((a:num->real) (n:num) = (real_of_num:num->real)0) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (r:real) /\
    (sum:(num->bool)->(num->real)->real) (0..(n:num))
    (\(i:num).
    (real_mul:real->real->real) ((a:num->real) (i:num))
    ((real_pow:real->num->real) (r:real) (i:num))) =
    (real_of_num:num->real)0
    ==> (?(b:num->real).
    ~((b:num->real) ((n:num) - 1) = (real_of_num:num->real)0) /\
    (!(x:real).
        (sum:(num->bool)->(num->real)->real) (0..(n:num))
        (\(i:num).
             (real_mul:real->real->real) ((a:num->real) (i:num))
             ((real_pow:real->num->real) (x:real) (i:num))) =
        (real_mul:real->real->real)
        ((real_sub:real->real->real) (x:real) (r:real))
        ((sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
        (\(i:num).
             (real_mul:real->real->real) ((b:num->real) (i:num))
             ((real_pow:real->num->real) (x:real) (i:num))))) /\
    (?(d:num).
        (ODD:num->bool) (d:num) /\
        (variation:(num->bool)->(num->real)->num) (0..(n:num))
        (a:num->real) =
        (variation:(num->bool)->(num->real)->num) (0..(n:num) - 1)
        (b:num->real) +
        (d:num))) [3]
    proof
      assume (n:num) = 0 [4];
      ~((a:num->real) 0 = (real_of_num:num->real)0) /\
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (r:real) /\
      (a:num->real) 0 = (real_of_num:num->real)0
      ==> (?(b:num->real).
               ~((b:num->real) (0 - 1) = (real_of_num:num->real)0) /\
               (!(x:real).
                    (real_of_num:num->real)0 =
                    (real_mul:real->real->real)
                    ((real_sub:real->real->real) (x:real) (r:real))
                    ((sum:(num->bool)->(num->real)->real) (0..0 - 1)
                    (\(i:num).
                         (real_mul:real->real->real)
                         ((b:num->real) (i:num))
                         ((real_pow:real->num->real) (x:real) (i:num))))) /\
               (?(d:num).
                    (ODD:num->bool) (d:num) /\
                    (variation:(num->bool)->(num->real)->num) (0..0)
                    (a:num->real) =
                    (variation:(num->bool)->(num->real)->num)
                    (0..0 - 1)
                    (b:num->real) +
                    (d:num))) [5]
        by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),4;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [SUM_CLAUSES_NUMSEG; real_pow; REAL_MUL_RID]),4,5;
    ~((n:num) = 0)
    ==> ~((a:num->real) (n:num) = (real_of_num:num->real)0) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (r:real) /\
    (sum:(num->bool)->(num->real)->real) (0..(n:num))
    (\(i:num).
    (real_mul:real->real->real) ((a:num->real) (i:num))
    ((real_pow:real->num->real) (r:real) (i:num))) =
    (real_of_num:num->real)0
    ==> (?(b:num->real).
    ~((b:num->real) ((n:num) - 1) = (real_of_num:num->real)0) /\
    (!(x:real).
        (sum:(num->bool)->(num->real)->real) (0..(n:num))
        (\(i:num).
             (real_mul:real->real->real) ((a:num->real) (i:num))
             ((real_pow:real->num->real) (x:real) (i:num))) =
        (real_mul:real->real->real)
        ((real_sub:real->real->real) (x:real) (r:real))
        ((sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
        (\(i:num).
             (real_mul:real->real->real) ((b:num->real) (i:num))
             ((real_pow:real->num->real) (x:real) (i:num))))) /\
    (?(d:num).
        (ODD:num->bool) (d:num) /\
        (variation:(num->bool)->(num->real)->num) (0..(n:num))
        (a:num->real) =
        (variation:(num->bool)->(num->real)->num) (0..(n:num) - 1)
        (b:num->real) +
        (d:num))) [6]
    proof
      assume ~((n:num) = 0) [7];
      (sum:(num->bool)->(num->real)->real) (0..(n:num))
      (\(i:num).
           (real_mul:real->real->real) ((a:num->real) (i:num))
           ((real_pow:real->num->real) (r:real) (i:num))) =
      (real_of_num:num->real)0
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (r:real)
      ==> ~((a:num->real) (n:num) = (real_of_num:num->real)0)
      ==> (?(b:num->real).
               ~((b:num->real) ((n:num) - 1) =
                 (real_of_num:num->real)0) /\
               (!(x:real).
                    (sum:(num->bool)->(num->real)->real) (0..(n:num))
                    (\(i:num).
                         (real_mul:real->real->real)
                         ((a:num->real) (i:num))
                         ((real_pow:real->num->real) (x:real) (i:num))) =
                    (real_mul:real->real->real)
                    ((real_sub:real->real->real) (x:real) (r:real))
                    ((sum:(num->bool)->(num->real)->real)
                     (0..(n:num) - 1)
                    (\(i:num).
                         (real_mul:real->real->real)
                         ((b:num->real) (i:num))
                         ((real_pow:real->num->real) (x:real) (i:num))))) /\
               (?(d:num).
                    (ODD:num->bool) (d:num) /\
                    (variation:(num->bool)->(num->real)->num)
                    (0..(n:num))
                    (a:num->real) =
                    (variation:(num->bool)->(num->real)->num)
                    (0..(n:num) - 1)
                    (b:num->real) +
                    (d:num))) [8]
      proof
        assume (sum:(num->bool)->(num->real)->real) (0..(n:num))
               (\(i:num).
                    (real_mul:real->real->real) ((a:num->real) (i:num))
                    ((real_pow:real->num->real) (r:real) (i:num))) =
               (real_of_num:num->real)0 [9];
        assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (r:real) [10];
        assume ~((a:num->real) (n:num) = (real_of_num:num->real)0) [11];
        !(b:num->real).
            (\(j:num).
                 (sum:(num->bool)->(num->real)->real)
                 ((j:num) + 1..(n:num))
                 (\(i:num).
                      (real_mul:real->real->real)
                      ((a:num->real) (i:num))
                      ((real_pow:real->num->real) (r:real)
                      ((i:num) - (j:num) - 1)))) =
            (b:num->real)
            ==> (?(b:num->real).
                     ~((b:num->real) ((n:num) - 1) =
                       (real_of_num:num->real)0) /\
                     (!(x:real).
                          (sum:(num->bool)->(num->real)->real)
                          (0..(n:num))
                          (\(i:num).
                               (real_mul:real->real->real)
                               ((a:num->real) (i:num))
                               ((real_pow:real->num->real) (x:real)
                               (i:num))) =
                          (real_mul:real->real->real)
                          ((real_sub:real->real->real) (x:real)
                          (r:real))
                          ((sum:(num->bool)->(num->real)->real)
                           (0..(n:num) - 1)
                          (\(i:num).
                               (real_mul:real->real->real)
                               ((b:num->real) (i:num))
                               ((real_pow:real->num->real) (x:real)
                               (i:num))))) /\
                     (?(d:num).
                          (ODD:num->bool) (d:num) /\
                          (variation:(num->bool)->(num->real)->num)
                          (0..(n:num))
                          (a:num->real) =
                          (variation:(num->bool)->(num->real)->num)
                          (0..(n:num) - 1)
                          (b:num->real) +
                          (d:num))) [12]
        proof
          let b be num->real;
          assume (\(j:num).
                      (sum:(num->bool)->(num->real)->real)
                      ((j:num) + 1..(n:num))
                      (\(i:num).
                           (real_mul:real->real->real)
                           ((a:num->real) (i:num))
                           ((real_pow:real->num->real) (r:real)
                           ((i:num) - (j:num) - 1)))) =
                 (b:num->real) [13];
          ~((real_mul:real->real->real) ((a:num->real) (n:num))
            ((real_pow:real->num->real) (r:real) 0) =
            (real_of_num:num->real)0) [14]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [real_pow; REAL_MUL_RID]),7,11,10,9,13;
          ~((sum:(num->bool)->(num->real)->real) ((n:num)..(n:num))
            (\(i:num).
                 (real_mul:real->real->real) ((a:num->real) (i:num))
                 ((real_pow:real->num->real) (r:real)
                 ((i:num) - ((n:num) - 1) - 1))) =
            (real_of_num:num->real)0) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [SUM_SING_NUMSEG; ARITH_RULE (parse_term "n - (n - 1) - 1 = 0")]),7,11,10,9,13,14;
          ~((sum:(num->bool)->(num->real)->real)
            ((n:num) - 1 + 1..(n:num))
            (\(i:num).
                 (real_mul:real->real->real) ((a:num->real) (i:num))
                 ((real_pow:real->num->real) (r:real)
                 ((i:num) - ((n:num) - 1) - 1))) =
            (real_of_num:num->real)0) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [SUB_ADD; LE_1]),7,11,10,9,13,15;
          ~((b:num->real) ((n:num) - 1) = (real_of_num:num->real)0) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXPAND_TAC "b"),7,11,10,9,13,16;
          !(x:real).
              (real_mul:real->real->real)
              ((real_sub:real->real->real) (x:real) (r:real))
              ((sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
              (\(j:num).
                   (real_mul:real->real->real)
                   ((sum:(num->bool)->(num->real)->real)
                    ((j:num) + 1..(n:num))
                   (\(i:num).
                        (real_mul:real->real->real)
                        ((a:num->real) (i:num))
                        ((real_pow:real->num->real) (r:real)
                        ((i:num) - (j:num) - 1))))
                   ((real_pow:real->num->real) (x:real) (j:num)))) =
              (real_mul:real->real->real)
              ((real_sub:real->real->real) (x:real) (r:real))
              ((sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
              (\(i:num).
                   (real_mul:real->real->real)
                   ((sum:(num->bool)->(num->real)->real)
                    ((i:num) + 1..(n:num))
                   (\(i':num).
                        (real_mul:real->real->real)
                        ((a:num->real) (i':num))
                        ((real_pow:real->num->real) (r:real)
                        ((i':num) - (i:num) - 1))))
                   ((real_pow:real->num->real) (x:real) (i:num)))) [18]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC []),7,11,10,9,13;
          !(x:real).
              (real_mul:real->real->real)
              ((real_sub:real->real->real) (x:real) (r:real))
              ((sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
              (\(j:num).
                   (real_mul:real->real->real)
                   ((sum:(num->bool)->(num->real)->real)
                    ((j:num) + 1..(n:num))
                   (\(i:num).
                        (real_mul:real->real->real)
                        ((a:num->real) (i:num))
                        ((real_pow:real->num->real) (r:real)
                        ((i:num) - (j:num) - 1))))
                   ((real_pow:real->num->real) (x:real) (j:num)))) =
              (real_mul:real->real->real)
              ((real_sub:real->real->real) (x:real) (r:real))
              ((sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
              (\(i:num).
                   (real_mul:real->real->real) ((b:num->real) (i:num))
                   ((real_pow:real->num->real) (x:real) (i:num)))) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXPAND_TAC "b"),7,11,10,9,13,18;
          (!(x:real).
               (sum:(num->bool)->(num->real)->real) (0..(n:num))
               (\(i:num).
                    (real_mul:real->real->real) ((a:num->real) (i:num))
                    ((real_pow:real->num->real) (x:real) (i:num))) =
               (real_mul:real->real->real)
               ((real_sub:real->real->real) (x:real) (r:real))
               ((sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
               (\(j:num).
                    (real_mul:real->real->real)
                    ((sum:(num->bool)->(num->real)->real)
                     ((j:num) + 1..(n:num))
                    (\(i:num).
                         (real_mul:real->real->real)
                         ((a:num->real) (i:num))
                         ((real_pow:real->num->real) (r:real)
                         ((i:num) - (j:num) - 1))))
                    ((real_pow:real->num->real) (x:real) (j:num)))))
          ==> (!(x:real).
                   (real_mul:real->real->real)
                   ((real_sub:real->real->real) (x:real) (r:real))
                   ((sum:(num->bool)->(num->real)->real)
                    (0..(n:num) - 1)
                   (\(j:num).
                        (real_mul:real->real->real)
                        ((sum:(num->bool)->(num->real)->real)
                         ((j:num) + 1..(n:num))
                        (\(i:num).
                             (real_mul:real->real->real)
                             ((a:num->real) (i:num))
                             ((real_pow:real->num->real) (r:real)
                             ((i:num) - (j:num) - 1))))
                        ((real_pow:real->num->real) (x:real) (j:num)))) =
                   (real_mul:real->real->real)
                   ((real_sub:real->real->real) (x:real) (r:real))
                   ((sum:(num->bool)->(num->real)->real)
                    (0..(n:num) - 1)
                   (\(i:num).
                        (real_mul:real->real->real)
                        ((b:num->real) (i:num))
                        ((real_pow:real->num->real) (x:real) (i:num))))) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),7,11,10,9,13,19;
          (!(x:real).
               1 <= (n:num)
               ==> (real_sub:real->real->real)
                   ((sum:(num->bool)->(num->real)->real) (0..(n:num))
                   (\(i:num).
                        (real_mul:real->real->real)
                        ((a:num->real) (i:num))
                        ((real_pow:real->num->real) (x:real) (i:num))))
                   ((sum:(num->bool)->(num->real)->real) (0..(n:num))
                   (\(i:num).
                        (real_mul:real->real->real)
                        ((a:num->real) (i:num))
                        ((real_pow:real->num->real) (r:real) (i:num)))) =
                   (real_mul:real->real->real)
                   ((real_sub:real->real->real) (x:real) (r:real))
                   ((sum:(num->bool)->(num->real)->real)
                    (0..(n:num) - 1)
                   (\(j:num).
                        (real_mul:real->real->real)
                        ((sum:(num->bool)->(num->real)->real)
                         ((j:num) + 1..(n:num))
                        (\(i:num).
                             (real_mul:real->real->real)
                             ((a:num->real) (i:num))
                             ((real_pow:real->num->real) (r:real)
                             ((i:num) - (j:num) - 1))))
                        ((real_pow:real->num->real) (x:real) (j:num)))))
          ==> (!(x:real).
                   (sum:(num->bool)->(num->real)->real) (0..(n:num))
                   (\(i:num).
                        (real_mul:real->real->real)
                        ((a:num->real) (i:num))
                        ((real_pow:real->num->real) (x:real) (i:num))) =
                   (real_mul:real->real->real)
                   ((real_sub:real->real->real) (x:real) (r:real))
                   ((sum:(num->bool)->(num->real)->real)
                    (0..(n:num) - 1)
                   (\(i:num).
                        (real_mul:real->real->real)
                        ((b:num->real) (i:num))
                        ((real_pow:real->num->real) (x:real) (i:num))))) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [LE_1; REAL_SUB_RZERO]),7,11,10,9,13,20;
          !(x:real).
              (sum:(num->bool)->(num->real)->real) (0..(n:num))
              (\(i:num).
                   (real_mul:real->real->real) ((a:num->real) (i:num))
                   ((real_pow:real->num->real) (x:real) (i:num))) =
              (real_mul:real->real->real)
              ((real_sub:real->real->real) (x:real) (r:real))
              ((sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
              (\(i:num).
                   (real_mul:real->real->real) ((b:num->real) (i:num))
                   ((real_pow:real->num->real) (x:real) (i:num)))) [22] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC
  (GEN (parse_term "x:real")
     (SPECL
        [parse_term "a:num->real";
        parse_term "x:real";
        parse_term "r:real";
        parse_term "n:num"] REAL_SUB_POLYFUN))),7,11,10,9,13,21;
          !(i:num).
              (n:num) + 1 <= (i:num) /\ (i:num) <= (n:num)
              ==> (\(i:num).
                       (real_mul:real->real->real)
                       ((a:num->real) (i:num))
                       ((real_pow:real->num->real) (r:real)
                       ((i:num) - (n:num) - 1)))
                  (i:num) =
                  (real_of_num:num->real)0 [23]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ARITH_TAC)),7,11,10,9,13;
          (sum:(num->bool)->(num->real)->real) ((n:num) + 1..(n:num))
          (\(i:num).
               (real_mul:real->real->real) ((a:num->real) (i:num))
               ((real_pow:real->num->real) (r:real)
               ((i:num) - (n:num) - 1))) =
          (real_of_num:num->real)0 [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUM_EQ_0_NUMSEG),7,11,10,9,13,23;
          (b:num->real) (n:num) = (real_of_num:num->real)0 [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXPAND_TAC "b"),7,11,10,9,13,24;
          (b:num->real) (n:num) = (real_of_num:num->real)0
          ==> (?(d:num).
                   (ODD:num->bool) (d:num) /\
                   (variation:(num->bool)->(num->real)->num)
                   (0..(n:num))
                   (a:num->real) =
                   (variation:(num->bool)->(num->real)->num)
                   (0..(n:num) - 1)
                   (b:num->real) +
                   (d:num)) [26]
          proof
            assume (b:num->real) (n:num) = (real_of_num:num->real)0 [27];
            !(j:num).
                (sum:(num->bool)->(num->real)->real) (0..(j:num))
                (\(i:num).
                     if (i:num) <= (n:num)
                     then (real_mul:real->real->real)
                          ((a:num->real) (i:num))
                          ((real_pow:real->num->real) (r:real) (i:num))
                     else (real_of_num:num->real)0) =
                (if (j:num) <= (n:num)
                 then (real_mul:real->real->real)
                      ((real_neg:real->real) ((b:num->real) (j:num)))
                      ((real_pow:real->num->real) (r:real)
                      ((j:num) + 1))
                 else (real_of_num:num->real)0) [28]
            proof
              let j be num;
              (j:num) <= (n:num)
              ==> (sum:(num->bool)->(num->real)->real) (0..(j:num))
                  (\(i:num).
                       if (i:num) <= (n:num)
                       then (real_mul:real->real->real)
                            ((a:num->real) (i:num))
                            ((real_pow:real->num->real) (r:real)
                            (i:num))
                       else (real_of_num:num->real)0) =
                  (if (j:num) <= (n:num)
                   then (real_mul:real->real->real)
                        ((real_neg:real->real)
                        ((sum:(num->bool)->(num->real)->real)
                         ((j:num) + 1..(n:num))
                        (\(i:num).
                             (real_mul:real->real->real)
                             ((a:num->real) (i:num))
                             ((real_pow:real->num->real) (r:real)
                             ((i:num) - (j:num) - 1)))))
                        ((real_pow:real->num->real) (r:real)
                        ((j:num) + 1))
                   else (real_of_num:num->real)0) [29]
              proof
                assume (j:num) <= (n:num) [30];
                !(i:num). (i:num) <= (j:num) ==> (i:num) <= (n:num) [31]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),7,11,10,9,13,27,30;
                (real_add:real->real->real)
                ((sum:(num->bool)->(num->real)->real) (0..(j:num))
                (\(i:num).
                     (real_mul:real->real->real)
                     ((a:num->real) (i:num))
                     ((real_pow:real->num->real) (r:real) (i:num))))
                ((sum:(num->bool)->(num->real)->real)
                 ((j:num) + 1..(n:num))
                (\(x:num).
                     (real_mul:real->real->real)
                     ((a:num->real) (x:num))
                     ((real_pow:real->num->real) (r:real) (x:num)))) =
                (real_of_num:num->real)0 [32]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [SUM_COMBINE_R; LE_0]),7,11,10,9,13,27,30;
                (real_add:real->real->real)
                ((sum:(num->bool)->(num->real)->real) (0..(j:num))
                (\(i:num).
                     (real_mul:real->real->real)
                     ((a:num->real) (i:num))
                     ((real_pow:real->num->real) (r:real) (i:num))))
                ((sum:(num->bool)->(num->real)->real)
                 ((j:num) + 1..(n:num))
                (\(x:num).
                     (real_mul:real->real->real)
                     ((a:num->real) (x:num))
                     ((real_pow:real->num->real) (r:real)
                     ((x:num) - (j:num) - 1 + (j:num) + 1)))) =
                (real_of_num:num->real)0 [33]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [ARITH_RULE (parse_term "j + 1 <= k ==> k - j - 1 + j + 1 = k")]),7,11,10,9,13,27,30,32;
                (real_add:real->real->real)
                ((sum:(num->bool)->(num->real)->real) (0..(j:num))
                (\(i:num).
                     (real_mul:real->real->real)
                     ((a:num->real) (i:num))
                     ((real_pow:real->num->real) (r:real) (i:num))))
                ((real_mul:real->real->real)
                 ((sum:(num->bool)->(num->real)->real)
                  ((j:num) + 1..(n:num))
                 (\(i:num).
                      (real_mul:real->real->real)
                      ((a:num->real) (i:num))
                      ((real_pow:real->num->real) (r:real)
                      ((i:num) - (j:num) - 1))))
                ((real_pow:real->num->real) (r:real) ((j:num) + 1))) =
                (real_of_num:num->real)0 [34]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM SUM_RMUL; GSYM REAL_POW_ADD; GSYM REAL_MUL_ASSOC]),7,11,10,9,13,27,30,33;
                (sum:(num->bool)->(num->real)->real) (0..(j:num))
                (\(i:num).
                     (real_mul:real->real->real)
                     ((a:num->real) (i:num))
                     ((real_pow:real->num->real) (r:real) (i:num))) =
                (real_mul:real->real->real)
                ((real_neg:real->real)
                ((sum:(num->bool)->(num->real)->real)
                 ((j:num) + 1..(n:num))
                (\(i:num).
                     (real_mul:real->real->real)
                     ((a:num->real) (i:num))
                     ((real_pow:real->num->real) (r:real)
                     ((i:num) - (j:num) - 1)))))
                ((real_pow:real->num->real) (r:real) ((j:num) + 1)) [35]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "a:real = --b * c <=> a + b * c = &0")]),7,11,10,9,13,27,30,34;
                (!(i:num). (i:num) <= (j:num) ==> (i:num) <= (n:num))
                ==> (sum:(num->bool)->(num->real)->real) (0..(j:num))
                    (\(i:num).
                         (real_mul:real->real->real)
                         ((a:num->real) (i:num))
                         ((real_pow:real->num->real) (r:real) (i:num))) =
                    (real_mul:real->real->real)
                    ((real_neg:real->real)
                    ((sum:(num->bool)->(num->real)->real)
                     ((j:num) + 1..(n:num))
                    (\(i:num).
                         (real_mul:real->real->real)
                         ((a:num->real) (i:num))
                         ((real_pow:real->num->real) (r:real)
                         ((i:num) - (j:num) - 1)))))
                    ((real_pow:real->num->real) (r:real) ((j:num) + 1)) [36]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),7,11,10,9,13,27,30,35;
                (!(i:num). (i:num) <= (j:num) ==> (i:num) <= (n:num))
                ==> (sum:(num->bool)->(num->real)->real) (0..(j:num))
                    (\(i:num).
                         if (i:num) <= (n:num)
                         then (real_mul:real->real->real)
                              ((a:num->real) (i:num))
                              ((real_pow:real->num->real) (r:real)
                              (i:num))
                         else (real_of_num:num->real)0) =
                    (real_mul:real->real->real)
                    ((real_neg:real->real)
                    ((sum:(num->bool)->(num->real)->real)
                     ((j:num) + 1..(n:num))
                    (\(i:num).
                         (real_mul:real->real->real)
                         ((a:num->real) (i:num))
                         ((real_pow:real->num->real) (r:real)
                         ((i:num) - (j:num) - 1)))))
                    ((real_pow:real->num->real) (r:real) ((j:num) + 1)) [37]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC []),7,11,10,9,13,27,30,36;
                (sum:(num->bool)->(num->real)->real) (0..(j:num))
                (\(i:num).
                     if (i:num) <= (n:num)
                     then (real_mul:real->real->real)
                          ((a:num->real) (i:num))
                          ((real_pow:real->num->real) (r:real) (i:num))
                     else (real_of_num:num->real)0) =
                (real_mul:real->real->real)
                ((real_neg:real->real)
                ((sum:(num->bool)->(num->real)->real)
                 ((j:num) + 1..(n:num))
                (\(i:num).
                     (real_mul:real->real->real)
                     ((a:num->real) (i:num))
                     ((real_pow:real->num->real) (r:real)
                     ((i:num) - (j:num) - 1)))))
                ((real_pow:real->num->real) (r:real) ((j:num) + 1)) [38]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!i:num. i <= j ==> i <= n") MP_TAC),7,11,10,9,13,27,30,31,37;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,11,10,9,13,27,30,38;
              ~((j:num) <= (n:num))
              ==> (sum:(num->bool)->(num->real)->real) (0..(j:num))
                  (\(i:num).
                       if (i:num) <= (n:num)
                       then (real_mul:real->real->real)
                            ((a:num->real) (i:num))
                            ((real_pow:real->num->real) (r:real)
                            (i:num))
                       else (real_of_num:num->real)0) =
                  (if (j:num) <= (n:num)
                   then (real_mul:real->real->real)
                        ((real_neg:real->real)
                        ((sum:(num->bool)->(num->real)->real)
                         ((j:num) + 1..(n:num))
                        (\(i:num).
                             (real_mul:real->real->real)
                             ((a:num->real) (i:num))
                             ((real_pow:real->num->real) (r:real)
                             ((i:num) - (j:num) - 1)))))
                        ((real_pow:real->num->real) (r:real)
                        ((j:num) + 1))
                   else (real_of_num:num->real)0) [39]
              proof
                assume ~((j:num) <= (n:num)) [40];
                (sum:(num->bool)->(num->real)->real)
                {(i:num) | 0 <= (i:num) /\ (i:num) <= (n:num)}
                (\(i:num).
                     (real_mul:real->real->real)
                     ((a:num->real) (i:num))
                     ((real_pow:real->num->real) (r:real) (i:num))) =
                (real_of_num:num->real)0 [41]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [GSYM numseg]),7,11,10,9,13,27,40;
                (sum:(num->bool)->(num->real)->real)
                {(i:num) | (0 <= (i:num) /\ (i:num) <= (j:num)) /\
                           (i:num) <= (n:num)}
                (\(i:num).
                     (real_mul:real->real->real)
                     ((a:num->real) (i:num))
                     ((real_pow:real->num->real) (r:real) (i:num))) =
                (real_of_num:num->real)0 [42]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [ARITH_RULE
     (parse_term
        "~(j <= n) ==> ((0 <= i /\\ i <= j) /\\ i <= n <=> 0 <= i /\\ i <= n)")]),7,11,10,9,13,27,40,41;
                (sum:(num->bool)->(num->real)->real) (0..(j:num))
                (\(i:num).
                     if (i:num) <= (n:num)
                     then (real_mul:real->real->real)
                          ((a:num->real) (i:num))
                          ((real_pow:real->num->real) (r:real) (i:num))
                     else (real_of_num:num->real)0) =
                (real_of_num:num->real)0 [43]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM SUM_RESTRICT_SET; IN_NUMSEG]),7,11,10,9,13,27,40,42;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,11,10,9,13,27,40,43;
              (sum:(num->bool)->(num->real)->real) (0..(j:num))
              (\(i:num).
                   if (i:num) <= (n:num)
                   then (real_mul:real->real->real)
                        ((a:num->real) (i:num))
                        ((real_pow:real->num->real) (r:real) (i:num))
                   else (real_of_num:num->real)0) =
              (if (j:num) <= (n:num)
               then (real_mul:real->real->real)
                    ((real_neg:real->real)
                    ((sum:(num->bool)->(num->real)->real)
                     ((j:num) + 1..(n:num))
                    (\(i:num).
                         (real_mul:real->real->real)
                         ((a:num->real) (i:num))
                         ((real_pow:real->num->real) (r:real)
                         ((i:num) - (j:num) - 1)))))
                    ((real_pow:real->num->real) (r:real) ((j:num) + 1))
               else (real_of_num:num->real)0) [44]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "j:num <= n")),7,11,10,9,13,27,29,39;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "b"),7,11,10,9,13,27,44;
            !(m:num).
                (sum:(num->bool)->(num->real)->real) (0..(m:num))
                (\(i:num).
                     if (i:num) <= (n:num)
                     then (real_mul:real->real->real)
                          ((a:num->real) (i:num))
                          ((real_pow:real->num->real) (r:real) (i:num))
                     else (real_of_num:num->real)0) =
                (if (m:num) <= (n:num)
                 then (real_mul:real->real->real)
                      ((real_neg:real->real) ((b:num->real) (m:num)))
                      ((real_pow:real->num->real) (r:real)
                      ((m:num) + 1))
                 else (real_of_num:num->real)0) [45]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "j:num")),7,11,10,9,13,27,28;
            !(d:num).
                (ODD:num->bool) (d:num) /\
                (variation:(num->bool)->(num->real)->num) (0..(n:num))
                (\(i:num).
                     if (i:num) <= (n:num)
                     then (real_mul:real->real->real)
                          ((a:num->real) (i:num))
                          ((real_pow:real->num->real) (r:real) (i:num))
                     else (real_of_num:num->real)0) =
                (variation:(num->bool)->(num->real)->num) (0..(n:num))
                (\(i:num).
                     if (i:num) <= (n:num)
                     then (real_mul:real->real->real)
                          ((real_neg:real->real)
                          ((b:num->real) (i:num)))
                          ((real_pow:real->num->real) (r:real)
                          ((i:num) + 1))
                     else (real_of_num:num->real)0) +
                (d:num)
                ==> (ODD:num->bool) (d:num) /\
                    (variation:(num->bool)->(num->real)->num)
                    (0..(n:num))
                    (a:num->real) =
                    (variation:(num->bool)->(num->real)->num)
                    (0..(n:num) - 1)
                    (b:num->real) +
                    (d:num) [46]
            proof
              let d be num;
              !(i:num).
                  (i:num) IN 0..(n:num)
                  ==> (\(i:num).
                           if (i:num) <= (n:num)
                           then (real_mul:real->real->real)
                                ((a:num->real) (i:num))
                                ((real_pow:real->num->real) (r:real)
                                (i:num))
                           else (real_of_num:num->real)0)
                      (i:num) =
                      (\(i:num).
                           (real_mul:real->real->real)
                           ((a:num->real) (i:num))
                           ((real_pow:real->num->real) (r:real)
                           (i:num)))
                      (i:num) [47]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (SIMP_TAC [IN_NUMSEG])),7,11,10,9,13,27;
              (variation:(num->bool)->(num->real)->num) (0..(n:num))
              (\(i:num).
                   if (i:num) <= (n:num)
                   then (real_mul:real->real->real)
                        ((a:num->real) (i:num))
                        ((real_pow:real->num->real) (r:real) (i:num))
                   else (real_of_num:num->real)0) =
              (variation:(num->bool)->(num->real)->num) (0..(n:num))
              (\(i:num).
                   (real_mul:real->real->real) ((a:num->real) (i:num))
                   ((real_pow:real->num->real) (r:real) (i:num))) [48]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC VARIATION_EQ),7,11,10,9,13,27,47;
              (CARD:(num#num->bool)->num)
              {(p:num),(q:num) | (p:num) IN 0..(n:num) /\
                                 (q:num) IN 0..(n:num) /\
                                 (p:num) < (q:num) /\
                                 (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 ((real_neg:real->real)
                                 ((real_mul:real->real->real)
                                  ((a:num->real) (p:num))
                                 ((a:num->real) (q:num)))) /\
                                 (!(i:num).
                                      (i:num) IN 0..(n:num) /\
                                      (p:num) < (i:num) /\
                                      (i:num) < (q:num)
                                      ==> (a:num->real) (i:num) =
                                          (real_of_num:num->real)0 \/
                                          (r:real) =
                                          (real_of_num:num->real)0 /\
                                          ~((i:num) = 0))} =
              (CARD:(num#num->bool)->num)
              {(p:num),(q:num) | (p:num) IN 0..(n:num) /\
                                 (q:num) IN 0..(n:num) /\
                                 (p:num) < (q:num) /\
                                 (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 ((real_neg:real->real)
                                 ((real_mul:real->real->real)
                                  ((a:num->real) (p:num))
                                 ((a:num->real) (q:num)))) /\
                                 (!(i:num).
                                      (i:num) IN 0..(n:num) /\
                                      (p:num) < (i:num) /\
                                      (i:num) < (q:num)
                                      ==> (a:num->real) (i:num) =
                                          (real_of_num:num->real)0)} [49]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [REAL_LT_IMP_NZ]),7,11,10,9,13,27;
              (CARD:(num#num->bool)->num)
              {(p:num),(q:num) | (p:num) IN 0..(n:num) /\
                                 (q:num) IN 0..(n:num) /\
                                 (p:num) < (q:num) /\
                                 (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 ((real_neg:real->real)
                                 ((real_mul:real->real->real)
                                  ((a:num->real) (p:num))
                                 ((a:num->real) (q:num)))) /\
                                 (!(i:num).
                                      (i:num) IN 0..(n:num) /\
                                      (p:num) < (i:num) /\
                                      (i:num) < (q:num)
                                      ==> (real_mul:real->real->real)
                                          ((a:num->real) (i:num))
                                          ((real_pow:real->num->real)
                                           (r:real)
                                          (i:num)) =
                                          (real_of_num:num->real)0)} =
              (CARD:(num#num->bool)->num)
              {(p:num),(q:num) | (p:num) IN 0..(n:num) /\
                                 (q:num) IN 0..(n:num) /\
                                 (p:num) < (q:num) /\
                                 (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 ((real_mul:real->real->real)
                                  ((a:num->real) (p:num))
                                 ((real_neg:real->real)
                                 ((a:num->real) (q:num)))) /\
                                 (!(i:num).
                                      (i:num) IN 0..(n:num) /\
                                      (p:num) < (i:num) /\
                                      (i:num) < (q:num)
                                      ==> (a:num->real) (i:num) =
                                          (real_of_num:num->real)0)} [50]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_MUL_RNEG; REAL_ENTIRE; REAL_NEG_EQ_0; REAL_POW_EQ_0]),7,11,10,9,13,27,49;
              (CARD:(num#num->bool)->num)
              {(p:num),(q:num) | (p:num) IN 0..(n:num) /\
                                 (q:num) IN 0..(n:num) /\
                                 (p:num) < (q:num) /\
                                 (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 ((real_mul:real->real->real)
                                  ((real_pow:real->num->real) (r:real)
                                  ((p:num) + (q:num)))
                                 ((real_neg:real->real)
                                 ((real_mul:real->real->real)
                                  ((a:num->real) (p:num))
                                 ((a:num->real) (q:num))))) /\
                                 (!(i:num).
                                      (i:num) IN 0..(n:num) /\
                                      (p:num) < (i:num) /\
                                      (i:num) < (q:num)
                                      ==> (real_mul:real->real->real)
                                          ((a:num->real) (i:num))
                                          ((real_pow:real->num->real)
                                           (r:real)
                                          (i:num)) =
                                          (real_of_num:num->real)0)} =
              (CARD:(num#num->bool)->num)
              {(p:num),(q:num) | (p:num) IN 0..(n:num) /\
                                 (q:num) IN 0..(n:num) /\
                                 (p:num) < (q:num) /\
                                 (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 ((real_mul:real->real->real)
                                  ((a:num->real) (p:num))
                                 ((real_neg:real->real)
                                 ((a:num->real) (q:num)))) /\
                                 (!(i:num).
                                      (i:num) IN 0..(n:num) /\
                                      (p:num) < (i:num) /\
                                      (i:num) < (q:num)
                                      ==> (a:num->real) (i:num) =
                                          (real_of_num:num->real)0)} [51]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LT_MUL_EQ; REAL_POW_LT]),7,11,10,9,13,27,50;
              (CARD:(num#num->bool)->num)
              {(p:num),(q:num) | (p:num) IN 0..(n:num) /\
                                 (q:num) IN 0..(n:num) /\
                                 (p:num) < (q:num) /\
                                 (real_lt:real->real->bool)
                                 ((real_mul:real->real->real)
                                  ((real_pow:real->num->real) (r:real)
                                  ((p:num) + (q:num)))
                                 ((real_mul:real->real->real)
                                  ((a:num->real) (p:num))
                                 ((a:num->real) (q:num))))
                                 ((real_of_num:num->real)0) /\
                                 (!(i:num).
                                      (i:num) IN 0..(n:num) /\
                                      (p:num) < (i:num) /\
                                      (i:num) < (q:num)
                                      ==> (real_mul:real->real->real)
                                          ((a:num->real) (i:num))
                                          ((real_pow:real->num->real)
                                           (r:real)
                                          (i:num)) =
                                          (real_of_num:num->real)0)} =
              (CARD:(num#num->bool)->num)
              {(p:num),(q:num) | (p:num) IN 0..(n:num) /\
                                 (q:num) IN 0..(n:num) /\
                                 (p:num) < (q:num) /\
                                 (real_lt:real->real->bool)
                                 ((real_mul:real->real->real)
                                  ((a:num->real) (p:num))
                                 ((a:num->real) (q:num)))
                                 ((real_of_num:num->real)0) /\
                                 (!(i:num).
                                      (i:num) IN 0..(n:num) /\
                                      (p:num) < (i:num) /\
                                      (i:num) < (q:num)
                                      ==> (a:num->real) (i:num) =
                                          (real_of_num:num->real)0)} [52]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ARITH (parse_term "x * y < &0 <=> &0 < x * --y")]),7,11,10,9,13,27,51;
              (CARD:(num#num->bool)->num)
              {(p:num),(q:num) | (p:num) IN 0..(n:num) /\
                                 (q:num) IN 0..(n:num) /\
                                 (p:num) < (q:num) /\
                                 (real_lt:real->real->bool)
                                 ((real_mul:real->real->real)
                                  ((real_mul:real->real->real)
                                   ((real_pow:real->num->real) (r:real)
                                   (p:num))
                                  ((real_pow:real->num->real) (r:real)
                                  (q:num)))
                                 ((real_mul:real->real->real)
                                  ((a:num->real) (p:num))
                                 ((a:num->real) (q:num))))
                                 ((real_of_num:num->real)0) /\
                                 (!(i:num).
                                      (i:num) IN 0..(n:num) /\
                                      (p:num) < (i:num) /\
                                      (i:num) < (q:num)
                                      ==> (real_mul:real->real->real)
                                          ((a:num->real) (i:num))
                                          ((real_pow:real->num->real)
                                           (r:real)
                                          (i:num)) =
                                          (real_of_num:num->real)0)} =
              (CARD:(num#num->bool)->num)
              {(p:num),(q:num) | (p:num) IN 0..(n:num) /\
                                 (q:num) IN 0..(n:num) /\
                                 (p:num) < (q:num) /\
                                 (real_lt:real->real->bool)
                                 ((real_mul:real->real->real)
                                  ((a:num->real) (p:num))
                                 ((a:num->real) (q:num)))
                                 ((real_of_num:num->real)0) /\
                                 (!(i:num).
                                      (i:num) IN 0..(n:num) /\
                                      (p:num) < (i:num) /\
                                      (i:num) < (q:num)
                                      ==> (a:num->real) (i:num) =
                                          (real_of_num:num->real)0)} [53] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SIMP_TAC
  [NOT_IMP;
  GSYM CONJ_ASSOC;
  GSYM REAL_POW_ADD;
  REAL_ARITH (parse_term "--x * --y:real = x * y")]),7,11,10,9,13,27,52;
              (CARD:(num#num->bool)->num)
              {(p:num),(q:num) | (p:num) IN 0..(n:num) /\
                                 (q:num) IN 0..(n:num) /\
                                 (p:num) < (q:num) /\
                                 (real_lt:real->real->bool)
                                 ((real_mul:real->real->real)
                                  ((real_mul:real->real->real)
                                   ((a:num->real) (p:num))
                                  ((real_pow:real->num->real) (r:real)
                                  (p:num)))
                                 ((real_mul:real->real->real)
                                  ((a:num->real) (q:num))
                                 ((real_pow:real->num->real) (r:real)
                                 (q:num))))
                                 ((real_of_num:num->real)0) /\
                                 (!(i:num).
                                      (i:num) IN 0..(n:num) /\
                                      (p:num) < (i:num) /\
                                      (i:num) < (q:num)
                                      ==> (real_mul:real->real->real)
                                          ((a:num->real) (i:num))
                                          ((real_pow:real->num->real)
                                           (r:real)
                                          (i:num)) =
                                          (real_of_num:num->real)0)} =
              (CARD:(num#num->bool)->num)
              {(p:num),(q:num) | (p:num) IN 0..(n:num) /\
                                 (q:num) IN 0..(n:num) /\
                                 (p:num) < (q:num) /\
                                 (real_lt:real->real->bool)
                                 ((real_mul:real->real->real)
                                  ((a:num->real) (p:num))
                                 ((a:num->real) (q:num)))
                                 ((real_of_num:num->real)0) /\
                                 (!(i:num).
                                      (i:num) IN 0..(n:num) /\
                                      (p:num) < (i:num) /\
                                      (i:num) < (q:num)
                                      ==> (a:num->real) (i:num) =
                                          (real_of_num:num->real)0)} [54]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [REAL_ARITH (parse_term "(a * x) * (b * x'):real = (x * x') * a * b")]),7,11,10,9,13,27,53;
              (variation:(num->bool)->(num->real)->num) (0..(n:num))
              (\(i:num).
                   (real_mul:real->real->real) ((a:num->real) (i:num))
                   ((real_pow:real->num->real) (r:real) (i:num))) =
              (variation:(num->bool)->(num->real)->num) (0..(n:num))
              (a:num->real) [55]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [variation]),7,11,10,9,13,27,54;
              (variation:(num->bool)->(num->real)->num) (0..(n:num))
              (\(i:num).
                   if (i:num) <= (n:num)
                   then (real_mul:real->real->real)
                        ((a:num->real) (i:num))
                        ((real_pow:real->num->real) (r:real) (i:num))
                   else (real_of_num:num->real)0) =
              (variation:(num->bool)->(num->real)->num) (0..(n:num))
              (\(i:num).
                   (real_mul:real->real->real) ((a:num->real) (i:num))
                   ((real_pow:real->num->real) (r:real) (i:num))) /\
              (variation:(num->bool)->(num->real)->num) (0..(n:num))
              (\(i:num).
                   (real_mul:real->real->real) ((a:num->real) (i:num))
                   ((real_pow:real->num->real) (r:real) (i:num))) =
              (variation:(num->bool)->(num->real)->num) (0..(n:num))
              (a:num->real) [56]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),7,11,10,9,13,27,48,55;
              ?(y:num).
                  (variation:(num->bool)->(num->real)->num)
                  (0..(n:num))
                  (\(i:num).
                       if (i:num) <= (n:num)
                       then (real_mul:real->real->real)
                            ((a:num->real) (i:num))
                            ((real_pow:real->num->real) (r:real)
                            (i:num))
                       else (real_of_num:num->real)0) =
                  (y:num) /\
                  (y:num) =
                  (variation:(num->bool)->(num->real)->num)
                  (0..(n:num))
                  (a:num->real) [57]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "variation(0..n) (\\i. a i * r pow i)")),7,11,10,9,13,27,56;
              (variation:(num->bool)->(num->real)->num) (0..(n:num))
              (\(i:num).
                   if (i:num) <= (n:num)
                   then (real_mul:real->real->real)
                        ((a:num->real) (i:num))
                        ((real_pow:real->num->real) (r:real) (i:num))
                   else (real_of_num:num->real)0) =
              (variation:(num->bool)->(num->real)->num) (0..(n:num))
              (a:num->real) [58]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_TRANS),7,11,10,9,13,27,57;
              !(i:num).
                  (i:num) IN 0..(n:num)
                  ==> (\(i:num).
                           if (i:num) <= (n:num)
                           then (real_mul:real->real->real)
                                ((real_neg:real->real)
                                ((b:num->real) (i:num)))
                                ((real_pow:real->num->real) (r:real)
                                ((i:num) + 1))
                           else (real_of_num:num->real)0)
                      (i:num) =
                      (\(i:num).
                           (real_mul:real->real->real)
                           ((real_neg:real->real)
                           ((b:num->real) (i:num)))
                           ((real_pow:real->num->real) (r:real)
                           ((i:num) + 1)))
                      (i:num) [59]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (SIMP_TAC [IN_NUMSEG])),7,11,10,9,13,27;
              (variation:(num->bool)->(num->real)->num) (0..(n:num))
              (\(i:num).
                   if (i:num) <= (n:num)
                   then (real_mul:real->real->real)
                        ((real_neg:real->real) ((b:num->real) (i:num)))
                        ((real_pow:real->num->real) (r:real)
                        ((i:num) + 1))
                   else (real_of_num:num->real)0) =
              (variation:(num->bool)->(num->real)->num) (0..(n:num))
              (\(i:num).
                   (real_mul:real->real->real)
                   ((real_neg:real->real) ((b:num->real) (i:num)))
                   ((real_pow:real->num->real) (r:real) ((i:num) + 1))) [60]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC VARIATION_EQ),7,11,10,9,13,27,59;
              (n:num) - 1 < 0 \/ 0 <= 0 /\ (n:num) - 1 <= (n:num) [61]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ARITH_TAC),7,11,10,9,13,27;
              !(i:num).
                  (0 <= (i:num) /\ (i:num) <= (n:num)) /\
                  ~(0 <= (i:num) /\ (i:num) <= (n:num) - 1)
                  ==> (real_mul:real->real->real)
                      ((real_neg:real->real) ((b:num->real) (i:num)))
                      ((real_pow:real->num->real) (r:real)
                      ((i:num) + 1)) =
                      (real_of_num:num->real)0 [62]
              proof
                let i be num;
                ~(0 <= (i:num) /\ (i:num) <= (n:num) - 1)
                ==> (i:num) <= (n:num)
                ==> 0 <= (i:num)
                ==> (real_mul:real->real->real)
                    ((real_neg:real->real) ((b:num->real) (i:num)))
                    ((real_pow:real->num->real) (r:real) ((i:num) + 1)) =
                    (real_of_num:num->real)0 [63]
                proof
                  assume ~(0 <= (i:num) /\ (i:num) <= (n:num) - 1) [64];
                  assume (i:num) <= (n:num) [65];
                  assume 0 <= (i:num) [66];
                  (i:num) = (n:num) [67]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),7,11,10,9,13,27,66,65,64;
                  ~(0 <= (n:num) /\ (n:num) <= (n:num) - 1)
                  ==> (n:num) <= (n:num)
                  ==> 0 <= (n:num)
                  ==> (real_mul:real->real->real)
                      ((real_neg:real->real) ((b:num->real) (n:num)))
                      ((real_pow:real->num->real) (r:real)
                      ((n:num) + 1)) =
                      (real_of_num:num->real)0 [68]
                  proof
                    assume ~(0 <= (n:num) /\ (n:num) <= (n:num) - 1) [69];
                    assume (n:num) <= (n:num) [70];
                    assume 0 <= (n:num) [71];
                    (real_mul:real->real->real)
                    ((real_neg:real->real) ((real_of_num:num->real)0))
                    ((real_pow:real->num->real) (r:real) ((n:num) + 1)) =
                    (real_of_num:num->real)0 [72]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),7,11,10,9,13,27,71,70,69;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,11,10,9,13,27,71,70,69,72;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "i:num = n") SUBST_ALL_TAC),7,11,10,9,13,27,66,65,64,67,68;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),7,11,10,9,13,27,63;
              ((n:num) - 1 < 0 \/ 0 <= 0 /\ (n:num) - 1 <= (n:num)) /\
              (!(i:num).
                   (0 <= (i:num) /\ (i:num) <= (n:num)) /\
                   ~(0 <= (i:num) /\ (i:num) <= (n:num) - 1)
                   ==> (real_mul:real->real->real)
                       ((real_neg:real->real) ((b:num->real) (i:num)))
                       ((real_pow:real->num->real) (r:real)
                       ((i:num) + 1)) =
                       (real_of_num:num->real)0) [73]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),7,11,10,9,13,27,61,62;
              0..(n:num) - 1 SUBSET 0..(n:num) /\
              (!(i:num).
                   (i:num) IN (0..(n:num)) DIFF (0..(n:num) - 1)
                   ==> (\(i:num).
                            (real_mul:real->real->real)
                            ((real_neg:real->real)
                            ((b:num->real) (i:num)))
                            ((real_pow:real->num->real) (r:real)
                            ((i:num) + 1)))
                       (i:num) =
                       (real_of_num:num->real)0) [74]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET_NUMSEG; IN_DIFF; IN_NUMSEG])),7,11,10,9,13,27,73;
              (variation:(num->bool)->(num->real)->num) (0..(n:num))
              (\(i:num).
                   (real_mul:real->real->real)
                   ((real_neg:real->real) ((b:num->real) (i:num)))
                   ((real_pow:real->num->real) (r:real) ((i:num) + 1))) =
              (variation:(num->bool)->(num->real)->num)
              (0..(n:num) - 1)
              (\(i:num).
                   (real_mul:real->real->real)
                   ((real_neg:real->real) ((b:num->real) (i:num)))
                   ((real_pow:real->num->real) (r:real) ((i:num) + 1))) [75]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC VARIATION_SUBSET),7,11,10,9,13,27,74;
              (CARD:(num#num->bool)->num)
              {(p:num),(q:num) | (p:num) IN 0..(n:num) - 1 /\
                                 (q:num) IN 0..(n:num) - 1 /\
                                 (p:num) < (q:num) /\
                                 (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 ((real_neg:real->real)
                                 ((real_mul:real->real->real)
                                  ((b:num->real) (p:num))
                                 ((b:num->real) (q:num)))) /\
                                 (!(i:num).
                                      (i:num) IN 0..(n:num) - 1 /\
                                      (p:num) < (i:num) /\
                                      (i:num) < (q:num)
                                      ==> (b:num->real) (i:num) =
                                          (real_of_num:num->real)0 \/
                                          (r:real) =
                                          (real_of_num:num->real)0 /\
                                          ~((i:num) + 1 = 0))} =
              (CARD:(num#num->bool)->num)
              {(p:num),(q:num) | (p:num) IN 0..(n:num) - 1 /\
                                 (q:num) IN 0..(n:num) - 1 /\
                                 (p:num) < (q:num) /\
                                 (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 ((real_neg:real->real)
                                 ((real_mul:real->real->real)
                                  ((b:num->real) (p:num))
                                 ((b:num->real) (q:num)))) /\
                                 (!(i:num).
                                      (i:num) IN 0..(n:num) - 1 /\
                                      (p:num) < (i:num) /\
                                      (i:num) < (q:num)
                                      ==> (b:num->real) (i:num) =
                                          (real_of_num:num->real)0)} [76]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [REAL_LT_IMP_NZ]),7,11,10,9,13,27;
              (CARD:(num#num->bool)->num)
              {(p:num),(q:num) | (p:num) IN 0..(n:num) - 1 /\
                                 (q:num) IN 0..(n:num) - 1 /\
                                 (p:num) < (q:num) /\
                                 (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 ((real_neg:real->real)
                                 ((real_mul:real->real->real)
                                  ((b:num->real) (p:num))
                                 ((b:num->real) (q:num)))) /\
                                 (!(i:num).
                                      (i:num) IN 0..(n:num) - 1 /\
                                      (p:num) < (i:num) /\
                                      (i:num) < (q:num)
                                      ==> (real_mul:real->real->real)
                                          ((real_neg:real->real)
                                          ((b:num->real) (i:num)))
                                          ((real_pow:real->num->real)
                                           (r:real)
                                          ((i:num) + 1)) =
                                          (real_of_num:num->real)0)} =
              (CARD:(num#num->bool)->num)
              {(p:num),(q:num) | (p:num) IN 0..(n:num) - 1 /\
                                 (q:num) IN 0..(n:num) - 1 /\
                                 (p:num) < (q:num) /\
                                 (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 ((real_mul:real->real->real)
                                  ((b:num->real) (p:num))
                                 ((real_neg:real->real)
                                 ((b:num->real) (q:num)))) /\
                                 (!(i:num).
                                      (i:num) IN 0..(n:num) - 1 /\
                                      (p:num) < (i:num) /\
                                      (i:num) < (q:num)
                                      ==> (b:num->real) (i:num) =
                                          (real_of_num:num->real)0)} [77]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_MUL_RNEG; REAL_ENTIRE; REAL_NEG_EQ_0; REAL_POW_EQ_0]),7,11,10,9,13,27,76;
              (CARD:(num#num->bool)->num)
              {(p:num),(q:num) | (p:num) IN 0..(n:num) - 1 /\
                                 (q:num) IN 0..(n:num) - 1 /\
                                 (p:num) < (q:num) /\
                                 (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 ((real_mul:real->real->real)
                                  ((real_pow:real->num->real) (r:real)
                                  (((p:num) + 1) + (q:num) + 1))
                                 ((real_neg:real->real)
                                 ((real_mul:real->real->real)
                                  ((b:num->real) (p:num))
                                 ((b:num->real) (q:num))))) /\
                                 (!(i:num).
                                      (i:num) IN 0..(n:num) - 1 /\
                                      (p:num) < (i:num) /\
                                      (i:num) < (q:num)
                                      ==> (real_mul:real->real->real)
                                          ((real_neg:real->real)
                                          ((b:num->real) (i:num)))
                                          ((real_pow:real->num->real)
                                           (r:real)
                                          ((i:num) + 1)) =
                                          (real_of_num:num->real)0)} =
              (CARD:(num#num->bool)->num)
              {(p:num),(q:num) | (p:num) IN 0..(n:num) - 1 /\
                                 (q:num) IN 0..(n:num) - 1 /\
                                 (p:num) < (q:num) /\
                                 (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 ((real_mul:real->real->real)
                                  ((b:num->real) (p:num))
                                 ((real_neg:real->real)
                                 ((b:num->real) (q:num)))) /\
                                 (!(i:num).
                                      (i:num) IN 0..(n:num) - 1 /\
                                      (p:num) < (i:num) /\
                                      (i:num) < (q:num)
                                      ==> (b:num->real) (i:num) =
                                          (real_of_num:num->real)0)} [78]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LT_MUL_EQ; REAL_POW_LT]),7,11,10,9,13,27,77;
              (CARD:(num#num->bool)->num)
              {(p:num),(q:num) | (p:num) IN 0..(n:num) - 1 /\
                                 (q:num) IN 0..(n:num) - 1 /\
                                 (p:num) < (q:num) /\
                                 (real_lt:real->real->bool)
                                 ((real_mul:real->real->real)
                                  ((real_pow:real->num->real) (r:real)
                                  (((p:num) + 1) + (q:num) + 1))
                                 ((real_mul:real->real->real)
                                  ((b:num->real) (p:num))
                                 ((b:num->real) (q:num))))
                                 ((real_of_num:num->real)0) /\
                                 (!(i:num).
                                      (i:num) IN 0..(n:num) - 1 /\
                                      (p:num) < (i:num) /\
                                      (i:num) < (q:num)
                                      ==> (real_mul:real->real->real)
                                          ((real_neg:real->real)
                                          ((b:num->real) (i:num)))
                                          ((real_pow:real->num->real)
                                           (r:real)
                                          ((i:num) + 1)) =
                                          (real_of_num:num->real)0)} =
              (CARD:(num#num->bool)->num)
              {(p:num),(q:num) | (p:num) IN 0..(n:num) - 1 /\
                                 (q:num) IN 0..(n:num) - 1 /\
                                 (p:num) < (q:num) /\
                                 (real_lt:real->real->bool)
                                 ((real_mul:real->real->real)
                                  ((b:num->real) (p:num))
                                 ((b:num->real) (q:num)))
                                 ((real_of_num:num->real)0) /\
                                 (!(i:num).
                                      (i:num) IN 0..(n:num) - 1 /\
                                      (p:num) < (i:num) /\
                                      (i:num) < (q:num)
                                      ==> (b:num->real) (i:num) =
                                          (real_of_num:num->real)0)} [79]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ARITH (parse_term "x * y < &0 <=> &0 < x * --y")]),7,11,10,9,13,27,78;
              (CARD:(num#num->bool)->num)
              {(p:num),(q:num) | (p:num) IN 0..(n:num) - 1 /\
                                 (q:num) IN 0..(n:num) - 1 /\
                                 (p:num) < (q:num) /\
                                 (real_lt:real->real->bool)
                                 ((real_mul:real->real->real)
                                  ((real_mul:real->real->real)
                                   ((real_pow:real->num->real) (r:real)
                                   ((p:num) + 1))
                                  ((real_pow:real->num->real) (r:real)
                                  ((q:num) + 1)))
                                 ((real_mul:real->real->real)
                                  ((real_neg:real->real)
                                  ((b:num->real) (p:num)))
                                 ((real_neg:real->real)
                                 ((b:num->real) (q:num)))))
                                 ((real_of_num:num->real)0) /\
                                 (!(i:num).
                                      (i:num) IN 0..(n:num) - 1 /\
                                      (p:num) < (i:num) /\
                                      (i:num) < (q:num)
                                      ==> (real_mul:real->real->real)
                                          ((real_neg:real->real)
                                          ((b:num->real) (i:num)))
                                          ((real_pow:real->num->real)
                                           (r:real)
                                          ((i:num) + 1)) =
                                          (real_of_num:num->real)0)} =
              (CARD:(num#num->bool)->num)
              {(p:num),(q:num) | (p:num) IN 0..(n:num) - 1 /\
                                 (q:num) IN 0..(n:num) - 1 /\
                                 (p:num) < (q:num) /\
                                 (real_lt:real->real->bool)
                                 ((real_mul:real->real->real)
                                  ((b:num->real) (p:num))
                                 ((b:num->real) (q:num)))
                                 ((real_of_num:num->real)0) /\
                                 (!(i:num).
                                      (i:num) IN 0..(n:num) - 1 /\
                                      (p:num) < (i:num) /\
                                      (i:num) < (q:num)
                                      ==> (b:num->real) (i:num) =
                                          (real_of_num:num->real)0)} [80] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SIMP_TAC
  [NOT_IMP;
  GSYM CONJ_ASSOC;
  GSYM REAL_POW_ADD;
  REAL_ARITH (parse_term "--x * --y:real = x * y")]),7,11,10,9,13,27,79;
              (CARD:(num#num->bool)->num)
              {(p:num),(q:num) | (p:num) IN 0..(n:num) - 1 /\
                                 (q:num) IN 0..(n:num) - 1 /\
                                 (p:num) < (q:num) /\
                                 (real_lt:real->real->bool)
                                 ((real_mul:real->real->real)
                                  ((real_mul:real->real->real)
                                   ((real_neg:real->real)
                                   ((b:num->real) (p:num)))
                                  ((real_pow:real->num->real) (r:real)
                                  ((p:num) + 1)))
                                 ((real_mul:real->real->real)
                                  ((real_neg:real->real)
                                  ((b:num->real) (q:num)))
                                 ((real_pow:real->num->real) (r:real)
                                 ((q:num) + 1))))
                                 ((real_of_num:num->real)0) /\
                                 (!(i:num).
                                      (i:num) IN 0..(n:num) - 1 /\
                                      (p:num) < (i:num) /\
                                      (i:num) < (q:num)
                                      ==> (real_mul:real->real->real)
                                          ((real_neg:real->real)
                                          ((b:num->real) (i:num)))
                                          ((real_pow:real->num->real)
                                           (r:real)
                                          ((i:num) + 1)) =
                                          (real_of_num:num->real)0)} =
              (CARD:(num#num->bool)->num)
              {(p:num),(q:num) | (p:num) IN 0..(n:num) - 1 /\
                                 (q:num) IN 0..(n:num) - 1 /\
                                 (p:num) < (q:num) /\
                                 (real_lt:real->real->bool)
                                 ((real_mul:real->real->real)
                                  ((b:num->real) (p:num))
                                 ((b:num->real) (q:num)))
                                 ((real_of_num:num->real)0) /\
                                 (!(i:num).
                                      (i:num) IN 0..(n:num) - 1 /\
                                      (p:num) < (i:num) /\
                                      (i:num) < (q:num)
                                      ==> (b:num->real) (i:num) =
                                          (real_of_num:num->real)0)} [81]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [REAL_ARITH (parse_term "(a * x) * (b * x'):real = (x * x') * a * b")]),7,11,10,9,13,27,80;
              (variation:(num->bool)->(num->real)->num)
              (0..(n:num) - 1)
              (\(i:num).
                   (real_mul:real->real->real)
                   ((real_neg:real->real) ((b:num->real) (i:num)))
                   ((real_pow:real->num->real) (r:real) ((i:num) + 1))) =
              (variation:(num->bool)->(num->real)->num)
              (0..(n:num) - 1)
              (b:num->real) [82]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [variation]),7,11,10,9,13,27,81;
              (variation:(num->bool)->(num->real)->num) (0..(n:num))
              (\(i:num).
                   (real_mul:real->real->real)
                   ((real_neg:real->real) ((b:num->real) (i:num)))
                   ((real_pow:real->num->real) (r:real) ((i:num) + 1))) =
              (variation:(num->bool)->(num->real)->num)
              (0..(n:num) - 1)
              (\(i:num).
                   (real_mul:real->real->real)
                   ((real_neg:real->real) ((b:num->real) (i:num)))
                   ((real_pow:real->num->real) (r:real) ((i:num) + 1))) /\
              (variation:(num->bool)->(num->real)->num)
              (0..(n:num) - 1)
              (\(i:num).
                   (real_mul:real->real->real)
                   ((real_neg:real->real) ((b:num->real) (i:num)))
                   ((real_pow:real->num->real) (r:real) ((i:num) + 1))) =
              (variation:(num->bool)->(num->real)->num)
              (0..(n:num) - 1)
              (b:num->real) [83]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),7,11,10,9,13,27,75,82;
              ?(y:num).
                  (variation:(num->bool)->(num->real)->num)
                  (0..(n:num))
                  (\(i:num).
                       (real_mul:real->real->real)
                       ((real_neg:real->real) ((b:num->real) (i:num)))
                       ((real_pow:real->num->real) (r:real)
                       ((i:num) + 1))) =
                  (y:num) /\
                  (y:num) =
                  (variation:(num->bool)->(num->real)->num)
                  (0..(n:num) - 1)
                  (b:num->real) [84]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "variation(0..n-1) (\\i. --b i * r pow (i + 1))")),7,11,10,9,13,27,83;
              (variation:(num->bool)->(num->real)->num) (0..(n:num))
              (\(i:num).
                   (real_mul:real->real->real)
                   ((real_neg:real->real) ((b:num->real) (i:num)))
                   ((real_pow:real->num->real) (r:real) ((i:num) + 1))) =
              (variation:(num->bool)->(num->real)->num)
              (0..(n:num) - 1)
              (b:num->real) [85]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_TRANS),7,11,10,9,13,27,84;
              (variation:(num->bool)->(num->real)->num) (0..(n:num))
              (\(i:num).
                   if (i:num) <= (n:num)
                   then (real_mul:real->real->real)
                        ((real_neg:real->real) ((b:num->real) (i:num)))
                        ((real_pow:real->num->real) (r:real)
                        ((i:num) + 1))
                   else (real_of_num:num->real)0) =
              (variation:(num->bool)->(num->real)->num) (0..(n:num))
              (\(i:num).
                   (real_mul:real->real->real)
                   ((real_neg:real->real) ((b:num->real) (i:num)))
                   ((real_pow:real->num->real) (r:real) ((i:num) + 1))) /\
              (variation:(num->bool)->(num->real)->num) (0..(n:num))
              (\(i:num).
                   (real_mul:real->real->real)
                   ((real_neg:real->real) ((b:num->real) (i:num)))
                   ((real_pow:real->num->real) (r:real) ((i:num) + 1))) =
              (variation:(num->bool)->(num->real)->num)
              (0..(n:num) - 1)
              (b:num->real) [86]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),7,11,10,9,13,27,60,85;
              ?(y:num).
                  (variation:(num->bool)->(num->real)->num)
                  (0..(n:num))
                  (\(i:num).
                       if (i:num) <= (n:num)
                       then (real_mul:real->real->real)
                            ((real_neg:real->real)
                            ((b:num->real) (i:num)))
                            ((real_pow:real->num->real) (r:real)
                            ((i:num) + 1))
                       else (real_of_num:num->real)0) =
                  (y:num) /\
                  (y:num) =
                  (variation:(num->bool)->(num->real)->num)
                  (0..(n:num) - 1)
                  (b:num->real) [87]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "variation(0..n) (\\i. --b i * r pow (i + 1))")),7,11,10,9,13,27,86;
              (variation:(num->bool)->(num->real)->num) (0..(n:num))
              (\(i:num).
                   if (i:num) <= (n:num)
                   then (real_mul:real->real->real)
                        ((real_neg:real->real) ((b:num->real) (i:num)))
                        ((real_pow:real->num->real) (r:real)
                        ((i:num) + 1))
                   else (real_of_num:num->real)0) =
              (variation:(num->bool)->(num->real)->num)
              (0..(n:num) - 1)
              (b:num->real) [88]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_TRANS),7,11,10,9,13,27,87;
              (variation:(num->bool)->(num->real)->num) (0..(n:num))
              (\(i:num).
                   if (i:num) <= (n:num)
                   then (real_mul:real->real->real)
                        ((a:num->real) (i:num))
                        ((real_pow:real->num->real) (r:real) (i:num))
                   else (real_of_num:num->real)0) =
              (variation:(num->bool)->(num->real)->num) (0..(n:num))
              (a:num->real) /\
              (variation:(num->bool)->(num->real)->num) (0..(n:num))
              (\(i:num).
                   if (i:num) <= (n:num)
                   then (real_mul:real->real->real)
                        ((real_neg:real->real) ((b:num->real) (i:num)))
                        ((real_pow:real->num->real) (r:real)
                        ((i:num) + 1))
                   else (real_of_num:num->real)0) =
              (variation:(num->bool)->(num->real)->num)
              (0..(n:num) - 1)
              (b:num->real) [89]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),7,11,10,9,13,27,58,88;
              (variation:(num->bool)->(num->real)->num) (0..(n:num))
              (\(i:num).
                   if (i:num) <= (n:num)
                   then (real_mul:real->real->real)
                        ((a:num->real) (i:num))
                        ((real_pow:real->num->real) (r:real) (i:num))
                   else (real_of_num:num->real)0) =
              (variation:(num->bool)->(num->real)->num) (0..(n:num))
              (\(i:num).
                   if (i:num) <= (n:num)
                   then (real_mul:real->real->real)
                        ((real_neg:real->real) ((b:num->real) (i:num)))
                        ((real_pow:real->num->real) (r:real)
                        ((i:num) + 1))
                   else (real_of_num:num->real)0) +
              (d:num)
              ==> (variation:(num->bool)->(num->real)->num)
                  (0..(n:num))
                  (a:num->real) =
                  (variation:(num->bool)->(num->real)->num)
                  (0..(n:num) - 1)
                  (b:num->real) +
                  (d:num) [90]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE
     (parse_term "x':num = x /\\ y' = y ==> x' = y' + d ==> x = y + d"))),7,11,10,9,13,27,89;
              ((ODD:num->bool) (d:num) ==> (ODD:num->bool) (d:num)) /\
              ((variation:(num->bool)->(num->real)->num) (0..(n:num))
               (\(i:num).
                    if (i:num) <= (n:num)
                    then (real_mul:real->real->real)
                         ((a:num->real) (i:num))
                         ((real_pow:real->num->real) (r:real) (i:num))
                    else (real_of_num:num->real)0) =
               (variation:(num->bool)->(num->real)->num) (0..(n:num))
               (\(i:num).
                    if (i:num) <= (n:num)
                    then (real_mul:real->real->real)
                         ((real_neg:real->real)
                         ((b:num->real) (i:num)))
                         ((real_pow:real->num->real) (r:real)
                         ((i:num) + 1))
                    else (real_of_num:num->real)0) +
               (d:num)
               ==> (variation:(num->bool)->(num->real)->num)
                   (0..(n:num))
                   (a:num->real) =
                   (variation:(num->bool)->(num->real)->num)
                   (0..(n:num) - 1)
                   (b:num->real) +
                   (d:num)) [91]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),7,11,10,9,13,27,90;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_AND),7,11,10,9,13,27,91;
            (?(d:num).
                 (ODD:num->bool) (d:num) /\
                 (variation:(num->bool)->(num->real)->num) (0..(n:num))
                 (\(i:num).
                      if (i:num) <= (n:num)
                      then (real_mul:real->real->real)
                           ((a:num->real) (i:num))
                           ((real_pow:real->num->real) (r:real)
                           (i:num))
                      else (real_of_num:num->real)0) =
                 (variation:(num->bool)->(num->real)->num) (0..(n:num))
                 (\(i:num).
                      if (i:num) <= (n:num)
                      then (real_mul:real->real->real)
                           ((real_neg:real->real)
                           ((b:num->real) (i:num)))
                           ((real_pow:real->num->real) (r:real)
                           ((i:num) + 1))
                      else (real_of_num:num->real)0) +
                 (d:num))
            ==> (?(d:num).
                     (ODD:num->bool) (d:num) /\
                     (variation:(num->bool)->(num->real)->num)
                     (0..(n:num))
                     (a:num->real) =
                     (variation:(num->bool)->(num->real)->num)
                     (0..(n:num) - 1)
                     (b:num->real) +
                     (d:num)) [92]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),7,11,10,9,13,27,46;
            ((!(m:num).
                  (sum:(num->bool)->(num->real)->real) (0..(m:num))
                  (\(i:num).
                       if (i:num) <= (n:num)
                       then (real_mul:real->real->real)
                            ((a:num->real) (i:num))
                            ((real_pow:real->num->real) (r:real)
                            (i:num))
                       else (real_of_num:num->real)0) =
                  (if (m:num) <= (n:num)
                   then (real_mul:real->real->real)
                        ((real_neg:real->real) ((b:num->real) (m:num)))
                        ((real_pow:real->num->real) (r:real)
                        ((m:num) + 1))
                   else (real_of_num:num->real)0))
             ==> (?(d:num).
                      (ODD:num->bool) (d:num) /\
                      (variation:(num->bool)->(num->real)->num)
                      (0..(n:num))
                      (\(i:num).
                           if (i:num) <= (n:num)
                           then (real_mul:real->real->real)
                                ((a:num->real) (i:num))
                                ((real_pow:real->num->real) (r:real)
                                (i:num))
                           else (real_of_num:num->real)0) =
                      (variation:(num->bool)->(num->real)->num)
                      (0..(n:num))
                      (\(i:num).
                           if (i:num) <= (n:num)
                           then (real_mul:real->real->real)
                                ((real_neg:real->real)
                                ((b:num->real) (i:num)))
                                ((real_pow:real->num->real) (r:real)
                                ((i:num) + 1))
                           else (real_of_num:num->real)0) +
                      (d:num)))
            ==> (?(d:num).
                     (ODD:num->bool) (d:num) /\
                     (variation:(num->bool)->(num->real)->num)
                     (0..(n:num))
                     (a:num->real) =
                     (variation:(num->bool)->(num->real)->num)
                     (0..(n:num) - 1)
                     (b:num->real) +
                     (d:num)) [93]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),7,11,10,9,13,27,45,92;
            (~((\(i:num).
                    if (i:num) <= (n:num)
                    then (real_mul:real->real->real)
                         ((a:num->real) (i:num))
                         ((real_pow:real->num->real) (r:real) (i:num))
                    else (real_of_num:num->real)0)
               (n:num) =
               (real_of_num:num->real)0) /\
             (\(i:num).
                  if (i:num) <= (n:num)
                  then (real_mul:real->real->real)
                       ((real_neg:real->real) ((b:num->real) (i:num)))
                       ((real_pow:real->num->real) (r:real)
                       ((i:num) + 1))
                  else (real_of_num:num->real)0)
             (n:num) =
             (real_of_num:num->real)0 /\
             (!(m:num).
                  (sum:(num->bool)->(num->real)->real) (0..(m:num))
                  (\(i:num).
                       if (i:num) <= (n:num)
                       then (real_mul:real->real->real)
                            ((a:num->real) (i:num))
                            ((real_pow:real->num->real) (r:real)
                            (i:num))
                       else (real_of_num:num->real)0) =
                  (\(i:num).
                       if (i:num) <= (n:num)
                       then (real_mul:real->real->real)
                            ((real_neg:real->real)
                            ((b:num->real) (i:num)))
                            ((real_pow:real->num->real) (r:real)
                            ((i:num) + 1))
                       else (real_of_num:num->real)0)
                  (m:num))
             ==> (?(d:num).
                      (ODD:num->bool) (d:num) /\
                      (variation:(num->bool)->(num->real)->num)
                      (0..(n:num))
                      (\(i:num).
                           if (i:num) <= (n:num)
                           then (real_mul:real->real->real)
                                ((a:num->real) (i:num))
                                ((real_pow:real->num->real) (r:real)
                                (i:num))
                           else (real_of_num:num->real)0) =
                      (variation:(num->bool)->(num->real)->num)
                      (0..(n:num))
                      (\(i:num).
                           if (i:num) <= (n:num)
                           then (real_mul:real->real->real)
                                ((real_neg:real->real)
                                ((b:num->real) (i:num)))
                                ((real_pow:real->num->real) (r:real)
                                ((i:num) + 1))
                           else (real_of_num:num->real)0) +
                      (d:num)))
            ==> (?(d:num).
                     (ODD:num->bool) (d:num) /\
                     (variation:(num->bool)->(num->real)->num)
                     (0..(n:num))
                     (a:num->real) =
                     (variation:(num->bool)->(num->real)->num)
                     (0..(n:num) - 1)
                     (b:num->real) +
                     (d:num)) [94]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [REAL_ENTIRE; REAL_POW_EQ_0; REAL_LT_IMP_NZ; REAL_NEG_0; LE_REFL])),7,11,10,9,13,27,93;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "n:num";
     parse_term "\\i. if i <= n then a i * (r:real) pow i else &0";
     parse_term "\\i. if i <= n then --b i * (r:real) pow (i + 1) else &0"]
     ARTHAN_LEMMA)),7,11,10,9,13,27,94;
          ?(d:num).
              (ODD:num->bool) (d:num) /\
              (variation:(num->bool)->(num->real)->num) (0..(n:num))
              (a:num->real) =
              (variation:(num->bool)->(num->real)->num)
              (0..(n:num) - 1)
              (b:num->real) +
              (d:num) [95]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(b:num->real) n = &0") ASSUME_TAC),7,11,10,9,13,25,26;
          ~((b:num->real) ((n:num) - 1) = (real_of_num:num->real)0) /\
          (!(x:real).
               (sum:(num->bool)->(num->real)->real) (0..(n:num))
               (\(i:num).
                    (real_mul:real->real->real) ((a:num->real) (i:num))
                    ((real_pow:real->num->real) (x:real) (i:num))) =
               (real_mul:real->real->real)
               ((real_sub:real->real->real) (x:real) (r:real))
               ((sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
               (\(i:num).
                    (real_mul:real->real->real) ((b:num->real) (i:num))
                    ((real_pow:real->num->real) (x:real) (i:num))))) /\
          (?(d:num).
               (ODD:num->bool) (d:num) /\
               (variation:(num->bool)->(num->real)->num) (0..(n:num))
               (a:num->real) =
               (variation:(num->bool)->(num->real)->num)
               (0..(n:num) - 1)
               (b:num->real) +
               (d:num)) [96]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),7,11,10,9,13,17,22,95;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "b:num->real")),7,11,10,9,13,96;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term "b = \\j. sum (j + 1..n) (\\i. a i * r pow (i - j - 1))")),7,11,10,9,12;
    qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),7,8;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let VARIATION_POSITIVE_ROOT_MULTIPLE_FACTOR = Miz3_inline.prove
 (`!r n a.
    ~(a n = &0) /\ &0 < r /\ sum(0..n) (\i. a i * r pow i) = &0
    ==> ?b k m. 0 < k /\ m < n /\ ~(b m = &0) /\
                (!x. sum(0..n) (\i. a i * x pow i) =
                     (x - r) pow k * sum(0..m) (\i. b i * x pow i)) /\
                ~(sum(0..m) (\j. b j * r pow j) = &0) /\
                ?d. EVEN d /\ variation(0..n) a = variation(0..m) b + k + d`,
  ("@binding:100/descartes.ml:680:4:VARIATION_POSITIVE_ROOT_MULTIPLE_FACTOR:0", {miz|!(r:real) (n:num) (a:num->real).
    ~((a:num->real) (n:num) = (real_of_num:num->real)0) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (r:real) /\
    (sum:(num->bool)->(num->real)->real) (0..(n:num))
    (\(i:num).
         (real_mul:real->real->real) ((a:num->real) (i:num))
         ((real_pow:real->num->real) (r:real) (i:num))) =
    (real_of_num:num->real)0
    ==> (?(b:num->real) (k:num) (m:num).
             0 < (k:num) /\
             (m:num) < (n:num) /\
             ~((b:num->real) (m:num) = (real_of_num:num->real)0) /\
             (!(x:real).
                  (sum:(num->bool)->(num->real)->real) (0..(n:num))
                  (\(i:num).
                       (real_mul:real->real->real)
                       ((a:num->real) (i:num))
                       ((real_pow:real->num->real) (x:real) (i:num))) =
                  (real_mul:real->real->real)
                  ((real_pow:real->num->real)
                   ((real_sub:real->real->real) (x:real) (r:real))
                  (k:num))
                  ((sum:(num->bool)->(num->real)->real) (0..(m:num))
                  (\(i:num).
                       (real_mul:real->real->real)
                       ((b:num->real) (i:num))
                       ((real_pow:real->num->real) (x:real) (i:num))))) /\
             ~((sum:(num->bool)->(num->real)->real) (0..(m:num))
               (\(j:num).
                    (real_mul:real->real->real) ((b:num->real) (j:num))
                    ((real_pow:real->num->real) (r:real) (j:num))) =
               (real_of_num:num->real)0) /\
             (?(d:num).
                  (EVEN:num->bool) (d:num) /\
                  (variation:(num->bool)->(num->real)->num)
                  (0..(n:num))
                  (a:num->real) =
                  (variation:(num->bool)->(num->real)->num)
                  (0..(m:num))
                  (b:num->real) +
                  (k:num) +
                  (d:num))) [1]
proof
  let r be real;
  !(n:num).
      (!(m:num).
           (m:num) < (n:num)
           ==> (!(a:num->real).
                    ~((a:num->real) (m:num) = (real_of_num:num->real)0) /\
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    (r:real) /\
                    (sum:(num->bool)->(num->real)->real) (0..(m:num))
                    (\(i:num).
                         (real_mul:real->real->real)
                         ((a:num->real) (i:num))
                         ((real_pow:real->num->real) (r:real) (i:num))) =
                    (real_of_num:num->real)0
                    ==> (?(b:num->real) (k:num) (m':num).
                             0 < (k:num) /\
                             (m':num) < (m:num) /\
                             ~((b:num->real) (m':num) =
                               (real_of_num:num->real)0) /\
                             (!(x:real).
                                  (sum:(num->bool)->(num->real)->real)
                                  (0..(m:num))
                                  (\(i:num).
                                       (real_mul:real->real->real)
                                       ((a:num->real) (i:num))
                                       ((real_pow:real->num->real)
                                        (x:real)
                                       (i:num))) =
                                  (real_mul:real->real->real)
                                  ((real_pow:real->num->real)
                                   ((real_sub:real->real->real)
                                    (x:real)
                                   (r:real))
                                  (k:num))
                                  ((sum:(num->bool)->(num->real)->real)
                                   (0..(m':num))
                                  (\(i:num).
                                       (real_mul:real->real->real)
                                       ((b:num->real) (i:num))
                                       ((real_pow:real->num->real)
                                        (x:real)
                                       (i:num))))) /\
                             ~((sum:(num->bool)->(num->real)->real)
                               (0..(m':num))
                               (\(j:num).
                                    (real_mul:real->real->real)
                                    ((b:num->real) (j:num))
                                    ((real_pow:real->num->real)
                                     (r:real)
                                    (j:num))) =
                               (real_of_num:num->real)0) /\
                             (?(d:num).
                                  (EVEN:num->bool) (d:num) /\
                                  (variation:(num->bool)->(num->real)->num)
                                  (0..(m:num))
                                  (a:num->real) =
                                  (variation:(num->bool)->(num->real)->num)
                                  (0..(m':num))
                                  (b:num->real) +
                                  (k:num) +
                                  (d:num)))))
      ==> (!(a:num->real).
               ~((a:num->real) (n:num) = (real_of_num:num->real)0) /\
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (r:real) /\
               (sum:(num->bool)->(num->real)->real) (0..(n:num))
               (\(i:num).
                    (real_mul:real->real->real) ((a:num->real) (i:num))
                    ((real_pow:real->num->real) (r:real) (i:num))) =
               (real_of_num:num->real)0
               ==> (?(b:num->real) (k:num) (m:num).
                        0 < (k:num) /\
                        (m:num) < (n:num) /\
                        ~((b:num->real) (m:num) =
                          (real_of_num:num->real)0) /\
                        (!(x:real).
                             (sum:(num->bool)->(num->real)->real)
                             (0..(n:num))
                             (\(i:num).
                                  (real_mul:real->real->real)
                                  ((a:num->real) (i:num))
                                  ((real_pow:real->num->real) (x:real)
                                  (i:num))) =
                             (real_mul:real->real->real)
                             ((real_pow:real->num->real)
                              ((real_sub:real->real->real) (x:real)
                              (r:real))
                             (k:num))
                             ((sum:(num->bool)->(num->real)->real)
                              (0..(m:num))
                             (\(i:num).
                                  (real_mul:real->real->real)
                                  ((b:num->real) (i:num))
                                  ((real_pow:real->num->real) (x:real)
                                  (i:num))))) /\
                        ~((sum:(num->bool)->(num->real)->real)
                          (0..(m:num))
                          (\(j:num).
                               (real_mul:real->real->real)
                               ((b:num->real) (j:num))
                               ((real_pow:real->num->real) (r:real)
                               (j:num))) =
                          (real_of_num:num->real)0) /\
                        (?(d:num).
                             (EVEN:num->bool) (d:num) /\
                             (variation:(num->bool)->(num->real)->num)
                             (0..(n:num))
                             (a:num->real) =
                             (variation:(num->bool)->(num->real)->num)
                             (0..(m:num))
                             (b:num->real) +
                             (k:num) +
                             (d:num)))) [2]
  proof
    let n be num;
    (!(m:num).
    (m:num) < (n:num)
    ==> (!(a:num->real).
        ~((a:num->real) (m:num) = (real_of_num:num->real)0) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (r:real) /\
        (sum:(num->bool)->(num->real)->real) (0..(m:num))
        (\(i:num).
             (real_mul:real->real->real) ((a:num->real) (i:num))
             ((real_pow:real->num->real) (r:real) (i:num))) =
        (real_of_num:num->real)0
        ==> (?(b:num->real) (k:num) (m':num).
                 0 < (k:num) /\
                 (m':num) < (m:num) /\
                 ~((b:num->real) (m':num) = (real_of_num:num->real)0) /\
                 (!(x:real).
                      (sum:(num->bool)->(num->real)->real) (0..(m:num))
                      (\(i:num).
                           (real_mul:real->real->real)
                           ((a:num->real) (i:num))
                           ((real_pow:real->num->real) (x:real)
                           (i:num))) =
                      (real_mul:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_sub:real->real->real) (x:real) (r:real))
                      (k:num))
                      ((sum:(num->bool)->(num->real)->real)
                       (0..(m':num))
                      (\(i:num).
                           (real_mul:real->real->real)
                           ((b:num->real) (i:num))
                           ((real_pow:real->num->real) (x:real)
                           (i:num))))) /\
                 ~((sum:(num->bool)->(num->real)->real) (0..(m':num))
                   (\(j:num).
                        (real_mul:real->real->real)
                        ((b:num->real) (j:num))
                        ((real_pow:real->num->real) (r:real) (j:num))) =
                   (real_of_num:num->real)0) /\
                 (?(d:num).
                      (EVEN:num->bool) (d:num) /\
                      (variation:(num->bool)->(num->real)->num)
                      (0..(m:num))
                      (a:num->real) =
                      (variation:(num->bool)->(num->real)->num)
                      (0..(m':num))
                      (b:num->real) +
                      (k:num) +
                      (d:num)))))
    ==> (!(a:num->real).
    ~((a:num->real) (n:num) = (real_of_num:num->real)0) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (r:real) /\
    (sum:(num->bool)->(num->real)->real) (0..(n:num))
    (\(i:num).
        (real_mul:real->real->real) ((a:num->real) (i:num))
        ((real_pow:real->num->real) (r:real) (i:num))) =
    (real_of_num:num->real)0
    ==> (?(b:num->real) (k:num) (m:num).
            0 < (k:num) /\
            (m:num) < (n:num) /\
            ~((b:num->real) (m:num) = (real_of_num:num->real)0) /\
            (!(x:real).
                 (sum:(num->bool)->(num->real)->real) (0..(n:num))
                 (\(i:num).
                      (real_mul:real->real->real)
                      ((a:num->real) (i:num))
                      ((real_pow:real->num->real) (x:real) (i:num))) =
                 (real_mul:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_sub:real->real->real) (x:real) (r:real))
                 (k:num))
                 ((sum:(num->bool)->(num->real)->real) (0..(m:num))
                 (\(i:num).
                      (real_mul:real->real->real)
                      ((b:num->real) (i:num))
                      ((real_pow:real->num->real) (x:real) (i:num))))) /\
            ~((sum:(num->bool)->(num->real)->real) (0..(m:num))
              (\(j:num).
                   (real_mul:real->real->real) ((b:num->real) (j:num))
                   ((real_pow:real->num->real) (r:real) (j:num))) =
              (real_of_num:num->real)0) /\
            (?(d:num).
                 (EVEN:num->bool) (d:num) /\
                 (variation:(num->bool)->(num->real)->num) (0..(n:num))
                 (a:num->real) =
                 (variation:(num->bool)->(num->real)->num) (0..(m:num))
                 (b:num->real) +
                 (k:num) +
                 (d:num)))) [3]
    proof
      assume !(m:num).
                 (m:num) < (n:num)
                 ==> (!(a:num->real).
                          ~((a:num->real) (m:num) =
                            (real_of_num:num->real)0) /\
                          (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          (r:real) /\
                          (sum:(num->bool)->(num->real)->real)
                          (0..(m:num))
                          (\(i:num).
                               (real_mul:real->real->real)
                               ((a:num->real) (i:num))
                               ((real_pow:real->num->real) (r:real)
                               (i:num))) =
                          (real_of_num:num->real)0
                          ==> (?(b:num->real) (k:num) (m':num).
                                   0 < (k:num) /\
                                   (m':num) < (m:num) /\
                                   ~((b:num->real) (m':num) =
                                     (real_of_num:num->real)0) /\
                                   (!(x:real).
                                        (sum:(num->bool)->(num->real)->real)
                                        (0..(m:num))
                                        (\(i:num).
                                             (real_mul:real->real->real)
                                             ((a:num->real) (i:num))
                                             ((real_pow:real->num->real)
                                              (x:real)
                                             (i:num))) =
                                        (real_mul:real->real->real)
                                        ((real_pow:real->num->real)
                                         ((real_sub:real->real->real)
                                          (x:real)
                                         (r:real))
                                        (k:num))
                                        ((sum:(num->bool)->(num->real)->real)
                                         (0..(m':num))
                                        (\(i:num).
                                             (real_mul:real->real->real)
                                             ((b:num->real) (i:num))
                                             ((real_pow:real->num->real)
                                              (x:real)
                                             (i:num))))) /\
                                   ~((sum:(num->bool)->(num->real)->real)
                                     (0..(m':num))
                                     (\(j:num).
                                          (real_mul:real->real->real)
                                          ((b:num->real) (j:num))
                                          ((real_pow:real->num->real)
                                           (r:real)
                                          (j:num))) =
                                     (real_of_num:num->real)0) /\
                                   (?(d:num).
                                        (EVEN:num->bool) (d:num) /\
                                        (variation:(num->bool)->(num->real)->num)
                                        (0..(m:num))
                                        (a:num->real) =
                                        (variation:(num->bool)->(num->real)->num)
                                        (0..(m':num))
                                        (b:num->real) +
                                        (k:num) +
                                        (d:num)))) [4];
      !(a:num->real).
          ~((a:num->real) (n:num) = (real_of_num:num->real)0) /\
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (r:real) /\
          (sum:(num->bool)->(num->real)->real) (0..(n:num))
          (\(i:num).
               (real_mul:real->real->real) ((a:num->real) (i:num))
               ((real_pow:real->num->real) (r:real) (i:num))) =
          (real_of_num:num->real)0
          ==> (?(b:num->real) (k:num) (m:num).
                   0 < (k:num) /\
                   (m:num) < (n:num) /\
                   ~((b:num->real) (m:num) = (real_of_num:num->real)0) /\
                   (!(x:real).
                        (sum:(num->bool)->(num->real)->real)
                        (0..(n:num))
                        (\(i:num).
                             (real_mul:real->real->real)
                             ((a:num->real) (i:num))
                             ((real_pow:real->num->real) (x:real)
                             (i:num))) =
                        (real_mul:real->real->real)
                        ((real_pow:real->num->real)
                         ((real_sub:real->real->real) (x:real)
                         (r:real))
                        (k:num))
                        ((sum:(num->bool)->(num->real)->real)
                         (0..(m:num))
                        (\(i:num).
                             (real_mul:real->real->real)
                             ((b:num->real) (i:num))
                             ((real_pow:real->num->real) (x:real)
                             (i:num))))) /\
                   ~((sum:(num->bool)->(num->real)->real) (0..(m:num))
                     (\(j:num).
                          (real_mul:real->real->real)
                          ((b:num->real) (j:num))
                          ((real_pow:real->num->real) (r:real) (j:num))) =
                     (real_of_num:num->real)0) /\
                   (?(d:num).
                        (EVEN:num->bool) (d:num) /\
                        (variation:(num->bool)->(num->real)->num)
                        (0..(n:num))
                        (a:num->real) =
                        (variation:(num->bool)->(num->real)->num)
                        (0..(m:num))
                        (b:num->real) +
                        (k:num) +
                        (d:num))) [5]
      proof
        let a be num->real;
        (n:num) = 0
        ==> ~((a:num->real) (n:num) = (real_of_num:num->real)0) /\
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (r:real) /\
            (sum:(num->bool)->(num->real)->real) (0..(n:num))
            (\(i:num).
                 (real_mul:real->real->real) ((a:num->real) (i:num))
                 ((real_pow:real->num->real) (r:real) (i:num))) =
            (real_of_num:num->real)0
        ==> (?(b:num->real) (k:num) (m:num).
                 0 < (k:num) /\
                 (m:num) < (n:num) /\
                 ~((b:num->real) (m:num) = (real_of_num:num->real)0) /\
                 (!(x:real).
                      (sum:(num->bool)->(num->real)->real) (0..(n:num))
                      (\(i:num).
                           (real_mul:real->real->real)
                           ((a:num->real) (i:num))
                           ((real_pow:real->num->real) (x:real)
                           (i:num))) =
                      (real_mul:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_sub:real->real->real) (x:real) (r:real))
                      (k:num))
                      ((sum:(num->bool)->(num->real)->real)
                       (0..(m:num))
                      (\(i:num).
                           (real_mul:real->real->real)
                           ((b:num->real) (i:num))
                           ((real_pow:real->num->real) (x:real)
                           (i:num))))) /\
                 ~((sum:(num->bool)->(num->real)->real) (0..(m:num))
                   (\(j:num).
                        (real_mul:real->real->real)
                        ((b:num->real) (j:num))
                        ((real_pow:real->num->real) (r:real) (j:num))) =
                   (real_of_num:num->real)0) /\
                 (?(d:num).
                      (EVEN:num->bool) (d:num) /\
                      (variation:(num->bool)->(num->real)->num)
                      (0..(n:num))
                      (a:num->real) =
                      (variation:(num->bool)->(num->real)->num)
                      (0..(m:num))
                      (b:num->real) +
                      (k:num) +
                      (d:num))) [6]
        proof
          assume (n:num) = 0 [7];
          ~((a:num->real) 0 = (real_of_num:num->real)0) /\
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (r:real) /\
          (a:num->real) 0 = (real_of_num:num->real)0
          ==> (?(b:num->real) (k:num) (m:num).
                   0 < (k:num) /\
                   (m:num) < 0 /\
                   ~((b:num->real) (m:num) = (real_of_num:num->real)0) /\
                   (!(x:real).
                        (real_of_num:num->real)0 =
                        (real_mul:real->real->real)
                        ((real_pow:real->num->real)
                         ((real_sub:real->real->real) (x:real)
                         (r:real))
                        (k:num))
                        ((sum:(num->bool)->(num->real)->real)
                         (0..(m:num))
                        (\(i:num).
                             (real_mul:real->real->real)
                             ((b:num->real) (i:num))
                             ((real_pow:real->num->real) (x:real)
                             (i:num))))) /\
                   ~((sum:(num->bool)->(num->real)->real) (0..(m:num))
                     (\(j:num).
                          (real_mul:real->real->real)
                          ((b:num->real) (j:num))
                          ((real_pow:real->num->real) (r:real) (j:num))) =
                     (real_of_num:num->real)0) /\
                   (?(d:num).
                        (EVEN:num->bool) (d:num) /\
                        (variation:(num->bool)->(num->real)->num)
                        (0..0)
                        (a:num->real) =
                        (variation:(num->bool)->(num->real)->num)
                        (0..(m:num))
                        (b:num->real) +
                        (k:num) +
                        (d:num))) [8]
            by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),4,7;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [SUM_CLAUSES_NUMSEG; real_pow; REAL_MUL_RID]),4,7,8;
        ~((n:num) = 0)
        ==> ~((a:num->real) (n:num) = (real_of_num:num->real)0) /\
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (r:real) /\
            (sum:(num->bool)->(num->real)->real) (0..(n:num))
            (\(i:num).
                 (real_mul:real->real->real) ((a:num->real) (i:num))
                 ((real_pow:real->num->real) (r:real) (i:num))) =
            (real_of_num:num->real)0
        ==> (?(b:num->real) (k:num) (m:num).
                 0 < (k:num) /\
                 (m:num) < (n:num) /\
                 ~((b:num->real) (m:num) = (real_of_num:num->real)0) /\
                 (!(x:real).
                      (sum:(num->bool)->(num->real)->real) (0..(n:num))
                      (\(i:num).
                           (real_mul:real->real->real)
                           ((a:num->real) (i:num))
                           ((real_pow:real->num->real) (x:real)
                           (i:num))) =
                      (real_mul:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_sub:real->real->real) (x:real) (r:real))
                      (k:num))
                      ((sum:(num->bool)->(num->real)->real)
                       (0..(m:num))
                      (\(i:num).
                           (real_mul:real->real->real)
                           ((b:num->real) (i:num))
                           ((real_pow:real->num->real) (x:real)
                           (i:num))))) /\
                 ~((sum:(num->bool)->(num->real)->real) (0..(m:num))
                   (\(j:num).
                        (real_mul:real->real->real)
                        ((b:num->real) (j:num))
                        ((real_pow:real->num->real) (r:real) (j:num))) =
                   (real_of_num:num->real)0) /\
                 (?(d:num).
                      (EVEN:num->bool) (d:num) /\
                      (variation:(num->bool)->(num->real)->num)
                      (0..(n:num))
                      (a:num->real) =
                      (variation:(num->bool)->(num->real)->num)
                      (0..(m:num))
                      (b:num->real) +
                      (k:num) +
                      (d:num))) [9]
        proof
          assume ~((n:num) = 0) [10];
          (sum:(num->bool)->(num->real)->real) (0..(n:num))
          (\(i:num).
               (real_mul:real->real->real) ((a:num->real) (i:num))
               ((real_pow:real->num->real) (r:real) (i:num))) =
          (real_of_num:num->real)0
          ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
              (r:real)
          ==> ~((a:num->real) (n:num) = (real_of_num:num->real)0)
          ==> (?(b:num->real) (k:num) (m:num).
                   0 < (k:num) /\
                   (m:num) < (n:num) /\
                   ~((b:num->real) (m:num) = (real_of_num:num->real)0) /\
                   (!(x:real).
                        (sum:(num->bool)->(num->real)->real)
                        (0..(n:num))
                        (\(i:num).
                             (real_mul:real->real->real)
                             ((a:num->real) (i:num))
                             ((real_pow:real->num->real) (x:real)
                             (i:num))) =
                        (real_mul:real->real->real)
                        ((real_pow:real->num->real)
                         ((real_sub:real->real->real) (x:real)
                         (r:real))
                        (k:num))
                        ((sum:(num->bool)->(num->real)->real)
                         (0..(m:num))
                        (\(i:num).
                             (real_mul:real->real->real)
                             ((b:num->real) (i:num))
                             ((real_pow:real->num->real) (x:real)
                             (i:num))))) /\
                   ~((sum:(num->bool)->(num->real)->real) (0..(m:num))
                     (\(j:num).
                          (real_mul:real->real->real)
                          ((b:num->real) (j:num))
                          ((real_pow:real->num->real) (r:real) (j:num))) =
                     (real_of_num:num->real)0) /\
                   (?(d:num).
                        (EVEN:num->bool) (d:num) /\
                        (variation:(num->bool)->(num->real)->num)
                        (0..(n:num))
                        (a:num->real) =
                        (variation:(num->bool)->(num->real)->num)
                        (0..(m:num))
                        (b:num->real) +
                        (k:num) +
                        (d:num))) [11]
          proof
            assume (sum:(num->bool)->(num->real)->real) (0..(n:num))
                   (\(i:num).
                        (real_mul:real->real->real)
                        ((a:num->real) (i:num))
                        ((real_pow:real->num->real) (r:real) (i:num))) =
                   (real_of_num:num->real)0 [12];
            assume (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (r:real) [13];
            assume ~((a:num->real) (n:num) = (real_of_num:num->real)0) [14];
            !(c:num->real).
                ~((c:num->real) ((n:num) - 1) =
                  (real_of_num:num->real)0) /\
                (!(x:real).
                     (sum:(num->bool)->(num->real)->real) (0..(n:num))
                     (\(i:num).
                          (real_mul:real->real->real)
                          ((a:num->real) (i:num))
                          ((real_pow:real->num->real) (x:real) (i:num))) =
                     (real_mul:real->real->real)
                     ((real_sub:real->real->real) (x:real) (r:real))
                     ((sum:(num->bool)->(num->real)->real)
                      (0..(n:num) - 1)
                     (\(i:num).
                          (real_mul:real->real->real)
                          ((c:num->real) (i:num))
                          ((real_pow:real->num->real) (x:real) (i:num))))) /\
                (?(d:num).
                     (ODD:num->bool) (d:num) /\
                     (variation:(num->bool)->(num->real)->num)
                     (0..(n:num))
                     (a:num->real) =
                     (variation:(num->bool)->(num->real)->num)
                     (0..(n:num) - 1)
                     (c:num->real) +
                     (d:num))
                ==> (?(b:num->real) (k:num) (m:num).
                         0 < (k:num) /\
                         (m:num) < (n:num) /\
                         ~((b:num->real) (m:num) =
                           (real_of_num:num->real)0) /\
                         (!(x:real).
                              (sum:(num->bool)->(num->real)->real)
                              (0..(n:num))
                              (\(i:num).
                                   (real_mul:real->real->real)
                                   ((a:num->real) (i:num))
                                   ((real_pow:real->num->real) (x:real)
                                   (i:num))) =
                              (real_mul:real->real->real)
                              ((real_pow:real->num->real)
                               ((real_sub:real->real->real) (x:real)
                               (r:real))
                              (k:num))
                              ((sum:(num->bool)->(num->real)->real)
                               (0..(m:num))
                              (\(i:num).
                                   (real_mul:real->real->real)
                                   ((b:num->real) (i:num))
                                   ((real_pow:real->num->real) (x:real)
                                   (i:num))))) /\
                         ~((sum:(num->bool)->(num->real)->real)
                           (0..(m:num))
                           (\(j:num).
                                (real_mul:real->real->real)
                                ((b:num->real) (j:num))
                                ((real_pow:real->num->real) (r:real)
                                (j:num))) =
                           (real_of_num:num->real)0) /\
                         (?(d:num).
                              (EVEN:num->bool) (d:num) /\
                              (variation:(num->bool)->(num->real)->num)
                              (0..(n:num))
                              (a:num->real) =
                              (variation:(num->bool)->(num->real)->num)
                              (0..(m:num))
                              (b:num->real) +
                              (k:num) +
                              (d:num))) [15]
            proof
              let c be num->real;
              (!(x:real).
                   (sum:(num->bool)->(num->real)->real) (0..(n:num))
                   (\(i:num).
                        (real_mul:real->real->real)
                        ((a:num->real) (i:num))
                        ((real_pow:real->num->real) (x:real) (i:num))) =
                   (real_mul:real->real->real)
                   ((real_sub:real->real->real) (x:real) (r:real))
                   ((sum:(num->bool)->(num->real)->real)
                    (0..(n:num) - 1)
                   (\(i:num).
                        (real_mul:real->real->real)
                        ((c:num->real) (i:num))
                        ((real_pow:real->num->real) (x:real) (i:num)))))
              ==> ~((c:num->real) ((n:num) - 1) =
                    (real_of_num:num->real)0)
              ==> (?(d:num).
                       (ODD:num->bool) (d:num) /\
                       (variation:(num->bool)->(num->real)->num)
                       (0..(n:num))
                       (a:num->real) =
                       (variation:(num->bool)->(num->real)->num)
                       (0..(n:num) - 1)
                       (c:num->real) +
                       (d:num))
              ==> (?(b:num->real) (k:num) (m:num).
                       0 < (k:num) /\
                       (m:num) < (n:num) /\
                       ~((b:num->real) (m:num) =
                         (real_of_num:num->real)0) /\
                       (!(x:real).
                            (sum:(num->bool)->(num->real)->real)
                            (0..(n:num))
                            (\(i:num).
                                 (real_mul:real->real->real)
                                 ((a:num->real) (i:num))
                                 ((real_pow:real->num->real) (x:real)
                                 (i:num))) =
                            (real_mul:real->real->real)
                            ((real_pow:real->num->real)
                             ((real_sub:real->real->real) (x:real)
                             (r:real))
                            (k:num))
                            ((sum:(num->bool)->(num->real)->real)
                             (0..(m:num))
                            (\(i:num).
                                 (real_mul:real->real->real)
                                 ((b:num->real) (i:num))
                                 ((real_pow:real->num->real) (x:real)
                                 (i:num))))) /\
                       ~((sum:(num->bool)->(num->real)->real)
                         (0..(m:num))
                         (\(j:num).
                              (real_mul:real->real->real)
                              ((b:num->real) (j:num))
                              ((real_pow:real->num->real) (r:real)
                              (j:num))) =
                         (real_of_num:num->real)0) /\
                       (?(d:num).
                            (EVEN:num->bool) (d:num) /\
                            (variation:(num->bool)->(num->real)->num)
                            (0..(n:num))
                            (a:num->real) =
                            (variation:(num->bool)->(num->real)->num)
                            (0..(m:num))
                            (b:num->real) +
                            (k:num) +
                            (d:num))) [16]
              proof
                assume !(x:real).
                           (sum:(num->bool)->(num->real)->real)
                           (0..(n:num))
                           (\(i:num).
                                (real_mul:real->real->real)
                                ((a:num->real) (i:num))
                                ((real_pow:real->num->real) (x:real)
                                (i:num))) =
                           (real_mul:real->real->real)
                           ((real_sub:real->real->real) (x:real)
                           (r:real))
                           ((sum:(num->bool)->(num->real)->real)
                            (0..(n:num) - 1)
                           (\(i:num).
                                (real_mul:real->real->real)
                                ((c:num->real) (i:num))
                                ((real_pow:real->num->real) (x:real)
                                (i:num)))) [17];
                assume ~((c:num->real) ((n:num) - 1) =
                         (real_of_num:num->real)0) [18];
                !(d:num).
                    (variation:(num->bool)->(num->real)->num)
                    (0..(n:num))
                    (a:num->real) =
                    (variation:(num->bool)->(num->real)->num)
                    (0..(n:num) - 1)
                    (c:num->real) +
                    (d:num)
                    ==> (ODD:num->bool) (d:num)
                    ==> (?(b:num->real) (k:num) (m:num).
                             0 < (k:num) /\
                             (m:num) < (n:num) /\
                             ~((b:num->real) (m:num) =
                               (real_of_num:num->real)0) /\
                             (!(x:real).
                                  (sum:(num->bool)->(num->real)->real)
                                  (0..(n:num))
                                  (\(i:num).
                                       (real_mul:real->real->real)
                                       ((a:num->real) (i:num))
                                       ((real_pow:real->num->real)
                                        (x:real)
                                       (i:num))) =
                                  (real_mul:real->real->real)
                                  ((real_pow:real->num->real)
                                   ((real_sub:real->real->real)
                                    (x:real)
                                   (r:real))
                                  (k:num))
                                  ((sum:(num->bool)->(num->real)->real)
                                   (0..(m:num))
                                  (\(i:num).
                                       (real_mul:real->real->real)
                                       ((b:num->real) (i:num))
                                       ((real_pow:real->num->real)
                                        (x:real)
                                       (i:num))))) /\
                             ~((sum:(num->bool)->(num->real)->real)
                               (0..(m:num))
                               (\(j:num).
                                    (real_mul:real->real->real)
                                    ((b:num->real) (j:num))
                                    ((real_pow:real->num->real)
                                     (r:real)
                                    (j:num))) =
                               (real_of_num:num->real)0) /\
                             (?(d:num).
                                  (EVEN:num->bool) (d:num) /\
                                  (variation:(num->bool)->(num->real)->num)
                                  (0..(n:num))
                                  (a:num->real) =
                                  (variation:(num->bool)->(num->real)->num)
                                  (0..(m:num))
                                  (b:num->real) +
                                  (k:num) +
                                  (d:num))) [19]
                proof
                  let d be num;
                  assume (variation:(num->bool)->(num->real)->num)
                         (0..(n:num))
                         (a:num->real) =
                         (variation:(num->bool)->(num->real)->num)
                         (0..(n:num) - 1)
                         (c:num->real) +
                         (d:num) [20];
                  assume (ODD:num->bool) (d:num) [21];
                  (sum:(num->bool)->(num->real)->real) (0..(n:num) - 1)
                  (\(i:num).
                       (real_mul:real->real->real)
                       ((c:num->real) (i:num))
                       ((real_pow:real->num->real) (r:real) (i:num))) =
                  (real_of_num:num->real)0
                  ==> (?(b:num->real) (k:num) (m:num).
                           0 < (k:num) /\
                           (m:num) < (n:num) /\
                           ~((b:num->real) (m:num) =
                             (real_of_num:num->real)0) /\
                           (!(x:real).
                                (sum:(num->bool)->(num->real)->real)
                                (0..(n:num))
                                (\(i:num).
                                     (real_mul:real->real->real)
                                     ((a:num->real) (i:num))
                                     ((real_pow:real->num->real)
                                      (x:real)
                                     (i:num))) =
                                (real_mul:real->real->real)
                                ((real_pow:real->num->real)
                                 ((real_sub:real->real->real) (x:real)
                                 (r:real))
                                (k:num))
                                ((sum:(num->bool)->(num->real)->real)
                                 (0..(m:num))
                                (\(i:num).
                                     (real_mul:real->real->real)
                                     ((b:num->real) (i:num))
                                     ((real_pow:real->num->real)
                                      (x:real)
                                     (i:num))))) /\
                           ~((sum:(num->bool)->(num->real)->real)
                             (0..(m:num))
                             (\(j:num).
                                  (real_mul:real->real->real)
                                  ((b:num->real) (j:num))
                                  ((real_pow:real->num->real) (r:real)
                                  (j:num))) =
                             (real_of_num:num->real)0) /\
                           (?(d:num).
                                (EVEN:num->bool) (d:num) /\
                                (variation:(num->bool)->(num->real)->num)
                                (0..(n:num))
                                (a:num->real) =
                                (variation:(num->bool)->(num->real)->num)
                                (0..(m:num))
                                (b:num->real) +
                                (k:num) +
                                (d:num))) [22]
                  proof
                    assume (sum:(num->bool)->(num->real)->real)
                           (0..(n:num) - 1)
                           (\(i:num).
                                (real_mul:real->real->real)
                                ((c:num->real) (i:num))
                                ((real_pow:real->num->real) (r:real)
                                (i:num))) =
                           (real_of_num:num->real)0 [23];
                    (n:num) - 1 < (n:num) [24]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),10,14,13,12,18,17,21,20,23;
                    !(b:num->real).
                        (?(k:num) (m':num).
                             0 < (k:num) /\
                             (m':num) < (n:num) - 1 /\
                             ~((b:num->real) (m':num) =
                               (real_of_num:num->real)0) /\
                             (!(x:real).
                                  (sum:(num->bool)->(num->real)->real)
                                  (0..(n:num) - 1)
                                  (\(i:num).
                                       (real_mul:real->real->real)
                                       ((c:num->real) (i:num))
                                       ((real_pow:real->num->real)
                                        (x:real)
                                       (i:num))) =
                                  (real_mul:real->real->real)
                                  ((real_pow:real->num->real)
                                   ((real_sub:real->real->real)
                                    (x:real)
                                   (r:real))
                                  (k:num))
                                  ((sum:(num->bool)->(num->real)->real)
                                   (0..(m':num))
                                  (\(i:num).
                                       (real_mul:real->real->real)
                                       ((b:num->real) (i:num))
                                       ((real_pow:real->num->real)
                                        (x:real)
                                       (i:num))))) /\
                             ~((sum:(num->bool)->(num->real)->real)
                               (0..(m':num))
                               (\(j:num).
                                    (real_mul:real->real->real)
                                    ((b:num->real) (j:num))
                                    ((real_pow:real->num->real)
                                     (r:real)
                                    (j:num))) =
                               (real_of_num:num->real)0) /\
                             (?(d:num).
                                  (EVEN:num->bool) (d:num) /\
                                  (variation:(num->bool)->(num->real)->num)
                                  (0..(n:num) - 1)
                                  (c:num->real) =
                                  (variation:(num->bool)->(num->real)->num)
                                  (0..(m':num))
                                  (b:num->real) +
                                  (k:num) +
                                  (d:num)))
                        ==> (?(k:num) (m:num).
                                 0 < (k:num) /\
                                 (m:num) < (n:num) /\
                                 ~((b:num->real) (m:num) =
                                   (real_of_num:num->real)0) /\
                                 (!(x:real).
                                      (real_mul:real->real->real)
                                      ((real_sub:real->real->real)
                                       (x:real)
                                      (r:real))
                                      ((sum:(num->bool)->(num->real)->real)
                                       (0..(n:num) - 1)
                                      (\(i:num).
                                           (real_mul:real->real->real)
                                           ((c:num->real) (i:num))
                                           ((real_pow:real->num->real)
                                            (x:real)
                                           (i:num)))) =
                                      (real_mul:real->real->real)
                                      ((real_pow:real->num->real)
                                       ((real_sub:real->real->real)
                                        (x:real)
                                       (r:real))
                                      (k:num))
                                      ((sum:(num->bool)->(num->real)->real)
                                       (0..(m:num))
                                      (\(i:num).
                                           (real_mul:real->real->real)
                                           ((b:num->real) (i:num))
                                           ((real_pow:real->num->real)
                                            (x:real)
                                           (i:num))))) /\
                                 ~((sum:(num->bool)->(num->real)->real)
                                   (0..(m:num))
                                   (\(j:num).
                                        (real_mul:real->real->real)
                                        ((b:num->real) (j:num))
                                        ((real_pow:real->num->real)
                                         (r:real)
                                        (j:num))) =
                                   (real_of_num:num->real)0) /\
                                 (?(d':num).
                                      (EVEN:num->bool) (d':num) /\
                                      (variation:(num->bool)->(num->real)->num)
                                      (0..(n:num) - 1)
                                      (c:num->real) +
                                      (d:num) =
                                      (variation:(num->bool)->(num->real)->num)
                                      (0..(m:num))
                                      (b:num->real) +
                                      (k:num) +
                                      (d':num))) [25]
                    proof
                      let b be num->real;
                      !(m:num).
                          (?(k:num).
                               0 < (k:num) /\
                               (m:num) < (n:num) - 1 /\
                               ~((b:num->real) (m:num) =
                                 (real_of_num:num->real)0) /\
                               (!(x:real).
                                    (sum:(num->bool)->(num->real)->real)
                                    (0..(n:num) - 1)
                                    (\(i:num).
                                         (real_mul:real->real->real)
                                         ((c:num->real) (i:num))
                                         ((real_pow:real->num->real)
                                          (x:real)
                                         (i:num))) =
                                    (real_mul:real->real->real)
                                    ((real_pow:real->num->real)
                                     ((real_sub:real->real->real)
                                      (x:real)
                                     (r:real))
                                    (k:num))
                                    ((sum:(num->bool)->(num->real)->real)
                                     (0..(m:num))
                                    (\(i:num).
                                         (real_mul:real->real->real)
                                         ((b:num->real) (i:num))
                                         ((real_pow:real->num->real)
                                          (x:real)
                                         (i:num))))) /\
                               ~((sum:(num->bool)->(num->real)->real)
                                 (0..(m:num))
                                 (\(j:num).
                                      (real_mul:real->real->real)
                                      ((b:num->real) (j:num))
                                      ((real_pow:real->num->real)
                                       (r:real)
                                      (j:num))) =
                                 (real_of_num:num->real)0) /\
                               (?(d:num).
                                    (EVEN:num->bool) (d:num) /\
                                    (variation:(num->bool)->(num->real)->num)
                                    (0..(n:num) - 1)
                                    (c:num->real) =
                                    (variation:(num->bool)->(num->real)->num)
                                    (0..(m:num))
                                    (b:num->real) +
                                    (k:num) +
                                    (d:num)))
                          ==> (?(k:num).
                                   0 < (k:num) /\
                                   (m:num) < (n:num) /\
                                   ~((b:num->real) (m:num) =
                                     (real_of_num:num->real)0) /\
                                   (!(x:real).
                                        (real_mul:real->real->real)
                                        ((real_sub:real->real->real)
                                         (x:real)
                                        (r:real))
                                        ((sum:(num->bool)->(num->real)->real)
                                         (0..(n:num) - 1)
                                        (\(i:num).
                                             (real_mul:real->real->real)
                                             ((c:num->real) (i:num))
                                             ((real_pow:real->num->real)
                                              (x:real)
                                             (i:num)))) =
                                        (real_mul:real->real->real)
                                        ((real_pow:real->num->real)
                                         ((real_sub:real->real->real)
                                          (x:real)
                                         (r:real))
                                        (k:num))
                                        ((sum:(num->bool)->(num->real)->real)
                                         (0..(m:num))
                                        (\(i:num).
                                             (real_mul:real->real->real)
                                             ((b:num->real) (i:num))
                                             ((real_pow:real->num->real)
                                              (x:real)
                                             (i:num))))) /\
                                   ~((sum:(num->bool)->(num->real)->real)
                                     (0..(m:num))
                                     (\(j:num).
                                          (real_mul:real->real->real)
                                          ((b:num->real) (j:num))
                                          ((real_pow:real->num->real)
                                           (r:real)
                                          (j:num))) =
                                     (real_of_num:num->real)0) /\
                                   (?(d':num).
                                        (EVEN:num->bool) (d':num) /\
                                        (variation:(num->bool)->(num->real)->num)
                                        (0..(n:num) - 1)
                                        (c:num->real) +
                                        (d:num) =
                                        (variation:(num->bool)->(num->real)->num)
                                        (0..(m:num))
                                        (b:num->real) +
                                        (k:num) +
                                        (d':num))) [26]
                      proof
                        let m be num;
                        !(k:num).
                            0 < (k:num) /\
                            (m:num) < (n:num) - 1 /\
                            ~((b:num->real) (m:num) =
                              (real_of_num:num->real)0) /\
                            (!(x:real).
                                 (sum:(num->bool)->(num->real)->real)
                                 (0..(n:num) - 1)
                                 (\(i:num).
                                      (real_mul:real->real->real)
                                      ((c:num->real) (i:num))
                                      ((real_pow:real->num->real)
                                       (x:real)
                                      (i:num))) =
                                 (real_mul:real->real->real)
                                 ((real_pow:real->num->real)
                                  ((real_sub:real->real->real) (x:real)
                                  (r:real))
                                 (k:num))
                                 ((sum:(num->bool)->(num->real)->real)
                                  (0..(m:num))
                                 (\(i:num).
                                      (real_mul:real->real->real)
                                      ((b:num->real) (i:num))
                                      ((real_pow:real->num->real)
                                       (x:real)
                                      (i:num))))) /\
                            ~((sum:(num->bool)->(num->real)->real)
                              (0..(m:num))
                              (\(j:num).
                                   (real_mul:real->real->real)
                                   ((b:num->real) (j:num))
                                   ((real_pow:real->num->real) (r:real)
                                   (j:num))) =
                              (real_of_num:num->real)0) /\
                            (?(d:num).
                                 (EVEN:num->bool) (d:num) /\
                                 (variation:(num->bool)->(num->real)->num)
                                 (0..(n:num) - 1)
                                 (c:num->real) =
                                 (variation:(num->bool)->(num->real)->num)
                                 (0..(m:num))
                                 (b:num->real) +
                                 (k:num) +
                                 (d:num))
                            ==> (?(k:num).
                                     0 < (k:num) /\
                                     (m:num) < (n:num) /\
                                     ~((b:num->real) (m:num) =
                                       (real_of_num:num->real)0) /\
                                     (!(x:real).
                                          (real_mul:real->real->real)
                                          ((real_sub:real->real->real)
                                           (x:real)
                                          (r:real))
                                          ((sum:(num->bool)->(num->real)->real)
                                           (0..(n:num) - 1)
                                          (\(i:num).
                                               (real_mul:real->real->real)
                                               ((c:num->real) (i:num))
                                               ((real_pow:real->num->real)
                                                (x:real)
                                               (i:num)))) =
                                          (real_mul:real->real->real)
                                          ((real_pow:real->num->real)
                                           ((real_sub:real->real->real)
                                            (x:real)
                                           (r:real))
                                          (k:num))
                                          ((sum:(num->bool)->(num->real)->real)
                                           (0..(m:num))
                                          (\(i:num).
                                               (real_mul:real->real->real)
                                               ((b:num->real) (i:num))
                                               ((real_pow:real->num->real)
                                                (x:real)
                                               (i:num))))) /\
                                     ~((sum:(num->bool)->(num->real)->real)
                                       (0..(m:num))
                                       (\(j:num).
                                            (real_mul:real->real->real)
                                            ((b:num->real) (j:num))
                                            ((real_pow:real->num->real)
                                             (r:real)
                                            (j:num))) =
                                       (real_of_num:num->real)0) /\
                                     (?(d':num).
                                          (EVEN:num->bool) (d':num) /\
                                          (variation:(num->bool)->(num->real)->num)
                                          (0..(n:num) - 1)
                                          (c:num->real) +
                                          (d:num) =
                                          (variation:(num->bool)->(num->real)->num)
                                          (0..(m:num))
                                          (b:num->real) +
                                          (k:num) +
                                          (d':num))) [27]
                        proof
                          let k be num;
                          ~((sum:(num->bool)->(num->real)->real)
                            (0..(m:num))
                            (\(j:num).
                                 (real_mul:real->real->real)
                                 ((b:num->real) (j:num))
                                 ((real_pow:real->num->real) (r:real)
                                 (j:num))) =
                            (real_of_num:num->real)0)
                          ==> (!(x:real).
                                   (sum:(num->bool)->(num->real)->real)
                                   (0..(n:num) - 1)
                                   (\(i:num).
                                        (real_mul:real->real->real)
                                        ((c:num->real) (i:num))
                                        ((real_pow:real->num->real)
                                         (x:real)
                                        (i:num))) =
                                   (real_mul:real->real->real)
                                   ((real_pow:real->num->real)
                                    ((real_sub:real->real->real)
                                     (x:real)
                                    (r:real))
                                   (k:num))
                                   ((sum:(num->bool)->(num->real)->real)
                                    (0..(m:num))
                                   (\(i:num).
                                        (real_mul:real->real->real)
                                        ((b:num->real) (i:num))
                                        ((real_pow:real->num->real)
                                         (x:real)
                                        (i:num)))))
                          ==> ~((b:num->real) (m:num) =
                                (real_of_num:num->real)0)
                          ==> (m:num) < (n:num) - 1
                          ==> 0 < (k:num)
                          ==> (?(d:num).
                                   (EVEN:num->bool) (d:num) /\
                                   (variation:(num->bool)->(num->real)->num)
                                   (0..(n:num) - 1)
                                   (c:num->real) =
                                   (variation:(num->bool)->(num->real)->num)
                                   (0..(m:num))
                                   (b:num->real) +
                                   (k:num) +
                                   (d:num))
                          ==> (?(k:num).
                                   0 < (k:num) /\
                                   (m:num) < (n:num) /\
                                   ~((b:num->real) (m:num) =
                                     (real_of_num:num->real)0) /\
                                   (!(x:real).
                                        (real_mul:real->real->real)
                                        ((real_sub:real->real->real)
                                         (x:real)
                                        (r:real))
                                        ((sum:(num->bool)->(num->real)->real)
                                         (0..(n:num) - 1)
                                        (\(i:num).
                                             (real_mul:real->real->real)
                                             ((c:num->real) (i:num))
                                             ((real_pow:real->num->real)
                                              (x:real)
                                             (i:num)))) =
                                        (real_mul:real->real->real)
                                        ((real_pow:real->num->real)
                                         ((real_sub:real->real->real)
                                          (x:real)
                                         (r:real))
                                        (k:num))
                                        ((sum:(num->bool)->(num->real)->real)
                                         (0..(m:num))
                                        (\(i:num).
                                             (real_mul:real->real->real)
                                             ((b:num->real) (i:num))
                                             ((real_pow:real->num->real)
                                              (x:real)
                                             (i:num))))) /\
                                   ~((sum:(num->bool)->(num->real)->real)
                                     (0..(m:num))
                                     (\(j:num).
                                          (real_mul:real->real->real)
                                          ((b:num->real) (j:num))
                                          ((real_pow:real->num->real)
                                           (r:real)
                                          (j:num))) =
                                     (real_of_num:num->real)0) /\
                                   (?(d':num).
                                        (EVEN:num->bool) (d':num) /\
                                        (variation:(num->bool)->(num->real)->num)
                                        (0..(n:num) - 1)
                                        (c:num->real) +
                                        (d:num) =
                                        (variation:(num->bool)->(num->real)->num)
                                        (0..(m:num))
                                        (b:num->real) +
                                        (k:num) +
                                        (d':num))) [28]
                          proof
                            assume ~((sum:(num->bool)->(num->real)->real)
                                     (0..(m:num))
                                     (\(j:num).
                                          (real_mul:real->real->real)
                                          ((b:num->real) (j:num))
                                          ((real_pow:real->num->real)
                                           (r:real)
                                          (j:num))) =
                                     (real_of_num:num->real)0) [29];
                            assume !(x:real).
                                       (sum:(num->bool)->(num->real)->real)
                                       (0..(n:num) - 1)
                                       (\(i:num).
                                            (real_mul:real->real->real)
                                            ((c:num->real) (i:num))
                                            ((real_pow:real->num->real)
                                             (x:real)
                                            (i:num))) =
                                       (real_mul:real->real->real)
                                       ((real_pow:real->num->real)
                                        ((real_sub:real->real->real)
                                         (x:real)
                                        (r:real))
                                       (k:num))
                                       ((sum:(num->bool)->(num->real)->real)
                                        (0..(m:num))
                                       (\(i:num).
                                            (real_mul:real->real->real)
                                            ((b:num->real) (i:num))
                                            ((real_pow:real->num->real)
                                             (x:real)
                                            (i:num)))) [30];
                            assume ~((b:num->real) (m:num) =
                                     (real_of_num:num->real)0) [31];
                            assume (m:num) < (n:num) - 1 [32];
                            assume 0 < (k:num) [33];
                            !(e:num).
                                (variation:(num->bool)->(num->real)->num)
                                (0..(n:num) - 1)
                                (c:num->real) =
                                (variation:(num->bool)->(num->real)->num)
                                (0..(m:num))
                                (b:num->real) +
                                (k:num) +
                                (e:num)
                                ==> (EVEN:num->bool) (e:num)
                                ==> (?(k:num).
                                         0 < (k:num) /\
                                         (m:num) < (n:num) /\
                                         ~((b:num->real) (m:num) =
                                           (real_of_num:num->real)0) /\
                                         (!(x:real).
                                              (real_mul:real->real->real)
                                              ((real_sub:real->real->real)
                                               (x:real)
                                              (r:real))
                                              ((sum:(num->bool)->(num->real)->real)
                                               (0..(n:num) - 1)
                                              (\(i:num).
                                                   (real_mul:real->real->real)
                                                   ((c:num->real)
                                                   (i:num))
                                                   ((real_pow:real->num->real)
                                                    (x:real)
                                                   (i:num)))) =
                                              (real_mul:real->real->real)
                                              ((real_pow:real->num->real)
                                               ((real_sub:real->real->real)
                                                (x:real)
                                               (r:real))
                                              (k:num))
                                              ((sum:(num->bool)->(num->real)->real)
                                               (0..(m:num))
                                              (\(i:num).
                                                   (real_mul:real->real->real)
                                                   ((b:num->real)
                                                   (i:num))
                                                   ((real_pow:real->num->real)
                                                    (x:real)
                                                   (i:num))))) /\
                                         ~((sum:(num->bool)->(num->real)->real)
                                           (0..(m:num))
                                           (\(j:num).
                                                (real_mul:real->real->real)
                                                ((b:num->real) (j:num))
                                                ((real_pow:real->num->real)
                                                 (r:real)
                                                (j:num))) =
                                           (real_of_num:num->real)0) /\
                                         (?(d':num).
                                              (EVEN:num->bool) (d':num) /\
                                              (variation:(num->bool)->(num->real)->num)
                                              (0..(n:num) - 1)
                                              (c:num->real) +
                                              (d:num) =
                                              (variation:(num->bool)->(num->real)->num)
                                              (0..(m:num))
                                              (b:num->real) +
                                              (k:num) +
                                              (d':num))) [34]
                            proof
                              let e be num;
                              assume (variation:(num->bool)->(num->real)->num)
                                     (0..(n:num) - 1)
                                     (c:num->real) =
                                     (variation:(num->bool)->(num->real)->num)
                                     (0..(m:num))
                                     (b:num->real) +
                                     (k:num) +
                                     (e:num) [35];
                              assume (EVEN:num->bool) (e:num) [36];
                              !(p:num).
                                  (EVEN:num->bool)
                                  ((SUC:num->num) (2 * (p:num)) - 1 +
                                   (e:num)) /\
                                  (((variation:(num->bool)->(num->real)->num)
                                    (0..(m:num))
                                    (b:num->real) +
                                    (k:num)) +
                                   (e:num)) +
                                  (SUC:num->num) (2 * (p:num)) =
                                  (((variation:(num->bool)->(num->real)->num)
                                    (0..(m:num))
                                    (b:num->real) +
                                    (k:num)) +
                                   1) +
                                  (SUC:num->num) (2 * (p:num)) - 1 +
                                  (e:num) [37]
                              proof
                                let p be num;
                                (((variation:(num->bool)->(num->real)->num)
                                  (0..(m:num))
                                  (b:num->real) +
                                  (k:num)) +
                                 (e:num)) +
                                (SUC:num->num) (2 * (p:num)) =
                                (((variation:(num->bool)->(num->real)->num)
                                  (0..(m:num))
                                  (b:num->real) +
                                  (k:num)) +
                                 1) +
                                2 * (p:num) +
                                (e:num) [38]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),10,14,13,12,18,17,20,23,33,32,31,30,29,36,35;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SUC_SUB1; EVEN_ADD; EVEN_MULT; ARITH]),10,14,13,12,18,17,20,23,33,32,31,30,29,36,35,38;
                              (?(m:num).
                                   (d:num) =
                                   (SUC:num->num) (2 * (m:num)))
                              ==> (EVEN:num->bool)
                                  ((d:num) - 1 + (e:num)) /\
                                  (((variation:(num->bool)->(num->real)->num)
                                    (0..(m:num))
                                    (b:num->real) +
                                    (k:num)) +
                                   (e:num)) +
                                  (d:num) =
                                  (((variation:(num->bool)->(num->real)->num)
                                    (0..(m:num))
                                    (b:num->real) +
                                    (k:num)) +
                                   1) +
                                  (d:num) - 1 +
                                  (e:num) [39]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "p:num") SUBST1_TAC)),10,14,13,12,18,17,20,23,33,32,31,30,29,36,35,37;
                              (ODD:num->bool) (d:num)
                              ==> (EVEN:num->bool)
                                  ((d:num) - 1 + (e:num)) /\
                                  (((variation:(num->bool)->(num->real)->num)
                                    (0..(m:num))
                                    (b:num->real) +
                                    (k:num)) +
                                   (e:num)) +
                                  (d:num) =
                                  (((variation:(num->bool)->(num->real)->num)
                                    (0..(m:num))
                                    (b:num->real) +
                                    (k:num)) +
                                   1) +
                                  (d:num) - 1 +
                                  (e:num) [40]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [ODD_EXISTS]),10,14,13,12,18,17,20,23,33,32,31,30,29,36,35,39;
                              (EVEN:num->bool) ((d:num) - 1 + (e:num)) /\
                              (((variation:(num->bool)->(num->real)->num)
                                (0..(m:num))
                                (b:num->real) +
                                (k:num)) +
                               (e:num)) +
                              (d:num) =
                              (((variation:(num->bool)->(num->real)->num)
                                (0..(m:num))
                                (b:num->real) +
                                (k:num)) +
                               1) +
                              (d:num) - 1 +
                              (e:num) [41]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "ODD d")),10,14,13,12,18,17,21,20,23,33,32,31,30,29,36,35,40;
                              ?(d':num).
                                  (EVEN:num->bool) (d':num) /\
                                  (((variation:(num->bool)->(num->real)->num)
                                    (0..(m:num))
                                    (b:num->real) +
                                    (k:num)) +
                                   (e:num)) +
                                  (d:num) =
                                  (((variation:(num->bool)->(num->real)->num)
                                    (0..(m:num))
                                    (b:num->real) +
                                    (k:num)) +
                                   1) +
                                  (d':num) [42]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "d - 1 + e")),10,14,13,12,18,17,21,20,23,33,32,31,30,29,36,35,41;
                              ?(d':num).
                                  (EVEN:num->bool) (d':num) /\
                                  ((variation:(num->bool)->(num->real)->num)
                                   (0..(m:num))
                                   (b:num->real) +
                                   (k:num) +
                                   (e:num)) +
                                  (d:num) =
                                  (variation:(num->bool)->(num->real)->num)
                                  (0..(m:num))
                                  (b:num->real) +
                                  (SUC:num->num) (k:num) +
                                  (d':num) [43]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD1; ADD_ASSOC]),10,14,13,12,18,17,21,20,23,33,32,31,30,29,36,35,42;
                              0 < (SUC:num->num) (k:num) /\
                              (m:num) < (n:num) /\
                              (?(d':num).
                                   (EVEN:num->bool) (d':num) /\
                                   ((variation:(num->bool)->(num->real)->num)
                                    (0..(m:num))
                                    (b:num->real) +
                                    (k:num) +
                                    (e:num)) +
                                   (d:num) =
                                   (variation:(num->bool)->(num->real)->num)
                                   (0..(m:num))
                                   (b:num->real) +
                                   (SUC:num->num) (k:num) +
                                   (d':num)) [44]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (thenl_ CONJ_TAC [ASM_ARITH_TAC; ALL_TAC])),10,14,13,12,18,17,21,20,23,33,32,31,30,29,36,35,43;
                              0 < (SUC:num->num) (k:num) /\
                              (m:num) < (n:num) /\
                              ~((b:num->real) (m:num) =
                                (real_of_num:num->real)0) /\
                              (!(x:real).
                                   (real_mul:real->real->real)
                                   ((real_sub:real->real->real)
                                    (x:real)
                                   (r:real))
                                   ((sum:(num->bool)->(num->real)->real)
                                    (0..(n:num) - 1)
                                   (\(i:num).
                                        (real_mul:real->real->real)
                                        ((c:num->real) (i:num))
                                        ((real_pow:real->num->real)
                                         (x:real)
                                        (i:num)))) =
                                   (real_mul:real->real->real)
                                   ((real_pow:real->num->real)
                                    ((real_sub:real->real->real)
                                     (x:real)
                                    (r:real))
                                   ((SUC:num->num) (k:num)))
                                   ((sum:(num->bool)->(num->real)->real)
                                    (0..(m:num))
                                   (\(i:num).
                                        (real_mul:real->real->real)
                                        ((b:num->real) (i:num))
                                        ((real_pow:real->num->real)
                                         (x:real)
                                        (i:num))))) /\
                              ~((sum:(num->bool)->(num->real)->real)
                                (0..(m:num))
                                (\(j:num).
                                     (real_mul:real->real->real)
                                     ((b:num->real) (j:num))
                                     ((real_pow:real->num->real)
                                      (r:real)
                                     (j:num))) =
                                (real_of_num:num->real)0) /\
                              (?(d':num).
                                   (EVEN:num->bool) (d':num) /\
                                   (variation:(num->bool)->(num->real)->num)
                                   (0..(n:num) - 1)
                                   (c:num->real) +
                                   (d:num) =
                                   (variation:(num->bool)->(num->real)->num)
                                   (0..(m:num))
                                   (b:num->real) +
                                   (SUC:num->num) (k:num) +
                                   (d':num)) [45]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [real_pow; REAL_MUL_ASSOC]),10,14,13,12,18,17,21,20,23,33,32,31,30,29,36,35,44;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "SUC k")),10,14,13,12,18,17,21,20,23,33,32,31,30,29,36,35,45;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "e:num") STRIP_ASSUME_TAC)),10,14,13,12,18,17,21,20,23,33,32,31,30,29,34;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),10,14,13,12,18,17,21,20,23,28;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "k:num") MP_TAC)),10,14,13,12,18,17,21,20,23,27;
                      !(m':num).
                          (?(k:num).
                               0 < (k:num) /\
                               (m':num) < (n:num) - 1 /\
                               ~((b:num->real) (m':num) =
                                 (real_of_num:num->real)0) /\
                               (!(x:real).
                                    (sum:(num->bool)->(num->real)->real)
                                    (0..(n:num) - 1)
                                    (\(i:num).
                                         (real_mul:real->real->real)
                                         ((c:num->real) (i:num))
                                         ((real_pow:real->num->real)
                                          (x:real)
                                         (i:num))) =
                                    (real_mul:real->real->real)
                                    ((real_pow:real->num->real)
                                     ((real_sub:real->real->real)
                                      (x:real)
                                     (r:real))
                                    (k:num))
                                    ((sum:(num->bool)->(num->real)->real)
                                     (0..(m':num))
                                    (\(i:num).
                                         (real_mul:real->real->real)
                                         ((b:num->real) (i:num))
                                         ((real_pow:real->num->real)
                                          (x:real)
                                         (i:num))))) /\
                               ~((sum:(num->bool)->(num->real)->real)
                                 (0..(m':num))
                                 (\(j:num).
                                      (real_mul:real->real->real)
                                      ((b:num->real) (j:num))
                                      ((real_pow:real->num->real)
                                       (r:real)
                                      (j:num))) =
                                 (real_of_num:num->real)0) /\
                               (?(d:num).
                                    (EVEN:num->bool) (d:num) /\
                                    (variation:(num->bool)->(num->real)->num)
                                    (0..(n:num) - 1)
                                    (c:num->real) =
                                    (variation:(num->bool)->(num->real)->num)
                                    (0..(m':num))
                                    (b:num->real) +
                                    (k:num) +
                                    (d:num)))
                          ==> (?(k:num).
                                   0 < (k:num) /\
                                   (m':num) < (n:num) /\
                                   ~((b:num->real) (m':num) =
                                     (real_of_num:num->real)0) /\
                                   (!(x:real).
                                        (real_mul:real->real->real)
                                        ((real_sub:real->real->real)
                                         (x:real)
                                        (r:real))
                                        ((sum:(num->bool)->(num->real)->real)
                                         (0..(n:num) - 1)
                                        (\(i:num).
                                             (real_mul:real->real->real)
                                             ((c:num->real) (i:num))
                                             ((real_pow:real->num->real)
                                              (x:real)
                                             (i:num)))) =
                                        (real_mul:real->real->real)
                                        ((real_pow:real->num->real)
                                         ((real_sub:real->real->real)
                                          (x:real)
                                         (r:real))
                                        (k:num))
                                        ((sum:(num->bool)->(num->real)->real)
                                         (0..(m':num))
                                        (\(i:num).
                                             (real_mul:real->real->real)
                                             ((b:num->real) (i:num))
                                             ((real_pow:real->num->real)
                                              (x:real)
                                             (i:num))))) /\
                                   ~((sum:(num->bool)->(num->real)->real)
                                     (0..(m':num))
                                     (\(j:num).
                                          (real_mul:real->real->real)
                                          ((b:num->real) (j:num))
                                          ((real_pow:real->num->real)
                                           (r:real)
                                          (j:num))) =
                                     (real_of_num:num->real)0) /\
                                   (?(d':num).
                                        (EVEN:num->bool) (d':num) /\
                                        (variation:(num->bool)->(num->real)->num)
                                        (0..(n:num) - 1)
                                        (c:num->real) +
                                        (d:num) =
                                        (variation:(num->bool)->(num->real)->num)
                                        (0..(m':num))
                                        (b:num->real) +
                                        (k:num) +
                                        (d':num))) [46]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "m:num")),10,14,13,12,18,17,21,20,23,26;
                      (?(m':num) (k:num).
                           0 < (k:num) /\
                           (m':num) < (n:num) - 1 /\
                           ~((b:num->real) (m':num) =
                             (real_of_num:num->real)0) /\
                           (!(x:real).
                                (sum:(num->bool)->(num->real)->real)
                                (0..(n:num) - 1)
                                (\(i:num).
                                     (real_mul:real->real->real)
                                     ((c:num->real) (i:num))
                                     ((real_pow:real->num->real)
                                      (x:real)
                                     (i:num))) =
                                (real_mul:real->real->real)
                                ((real_pow:real->num->real)
                                 ((real_sub:real->real->real) (x:real)
                                 (r:real))
                                (k:num))
                                ((sum:(num->bool)->(num->real)->real)
                                 (0..(m':num))
                                (\(i:num).
                                     (real_mul:real->real->real)
                                     ((b:num->real) (i:num))
                                     ((real_pow:real->num->real)
                                      (x:real)
                                     (i:num))))) /\
                           ~((sum:(num->bool)->(num->real)->real)
                             (0..(m':num))
                             (\(j:num).
                                  (real_mul:real->real->real)
                                  ((b:num->real) (j:num))
                                  ((real_pow:real->num->real) (r:real)
                                  (j:num))) =
                             (real_of_num:num->real)0) /\
                           (?(d:num).
                                (EVEN:num->bool) (d:num) /\
                                (variation:(num->bool)->(num->real)->num)
                                (0..(n:num) - 1)
                                (c:num->real) =
                                (variation:(num->bool)->(num->real)->num)
                                (0..(m':num))
                                (b:num->real) +
                                (k:num) +
                                (d:num)))
                      ==> (?(m:num) (k:num).
                               0 < (k:num) /\
                               (m:num) < (n:num) /\
                               ~((b:num->real) (m:num) =
                                 (real_of_num:num->real)0) /\
                               (!(x:real).
                                    (real_mul:real->real->real)
                                    ((real_sub:real->real->real)
                                     (x:real)
                                    (r:real))
                                    ((sum:(num->bool)->(num->real)->real)
                                     (0..(n:num) - 1)
                                    (\(i:num).
                                         (real_mul:real->real->real)
                                         ((c:num->real) (i:num))
                                         ((real_pow:real->num->real)
                                          (x:real)
                                         (i:num)))) =
                                    (real_mul:real->real->real)
                                    ((real_pow:real->num->real)
                                     ((real_sub:real->real->real)
                                      (x:real)
                                     (r:real))
                                    (k:num))
                                    ((sum:(num->bool)->(num->real)->real)
                                     (0..(m:num))
                                    (\(i:num).
                                         (real_mul:real->real->real)
                                         ((b:num->real) (i:num))
                                         ((real_pow:real->num->real)
                                          (x:real)
                                         (i:num))))) /\
                               ~((sum:(num->bool)->(num->real)->real)
                                 (0..(m:num))
                                 (\(j:num).
                                      (real_mul:real->real->real)
                                      ((b:num->real) (j:num))
                                      ((real_pow:real->num->real)
                                       (r:real)
                                      (j:num))) =
                                 (real_of_num:num->real)0) /\
                               (?(d':num).
                                    (EVEN:num->bool) (d':num) /\
                                    (variation:(num->bool)->(num->real)->num)
                                    (0..(n:num) - 1)
                                    (c:num->real) +
                                    (d:num) =
                                    (variation:(num->bool)->(num->real)->num)
                                    (0..(m:num))
                                    (b:num->real) +
                                    (k:num) +
                                    (d':num))) [47]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),10,14,13,12,18,17,21,20,23,46;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SWAP_EXISTS_THM]),10,14,13,12,18,17,21,20,23,47;
                    (?(b:num->real) (k:num) (m':num).
                         0 < (k:num) /\
                         (m':num) < (n:num) - 1 /\
                         ~((b:num->real) (m':num) =
                           (real_of_num:num->real)0) /\
                         (!(x:real).
                              (sum:(num->bool)->(num->real)->real)
                              (0..(n:num) - 1)
                              (\(i:num).
                                   (real_mul:real->real->real)
                                   ((c:num->real) (i:num))
                                   ((real_pow:real->num->real) (x:real)
                                   (i:num))) =
                              (real_mul:real->real->real)
                              ((real_pow:real->num->real)
                               ((real_sub:real->real->real) (x:real)
                               (r:real))
                              (k:num))
                              ((sum:(num->bool)->(num->real)->real)
                               (0..(m':num))
                              (\(i:num).
                                   (real_mul:real->real->real)
                                   ((b:num->real) (i:num))
                                   ((real_pow:real->num->real) (x:real)
                                   (i:num))))) /\
                         ~((sum:(num->bool)->(num->real)->real)
                           (0..(m':num))
                           (\(j:num).
                                (real_mul:real->real->real)
                                ((b:num->real) (j:num))
                                ((real_pow:real->num->real) (r:real)
                                (j:num))) =
                           (real_of_num:num->real)0) /\
                         (?(d:num).
                              (EVEN:num->bool) (d:num) /\
                              (variation:(num->bool)->(num->real)->num)
                              (0..(n:num) - 1)
                              (c:num->real) =
                              (variation:(num->bool)->(num->real)->num)
                              (0..(m':num))
                              (b:num->real) +
                              (k:num) +
                              (d:num)))
                    ==> (?(b:num->real) (k:num) (m:num).
                             0 < (k:num) /\
                             (m:num) < (n:num) /\
                             ~((b:num->real) (m:num) =
                               (real_of_num:num->real)0) /\
                             (!(x:real).
                                  (real_mul:real->real->real)
                                  ((real_sub:real->real->real) (x:real)
                                  (r:real))
                                  ((sum:(num->bool)->(num->real)->real)
                                   (0..(n:num) - 1)
                                  (\(i:num).
                                       (real_mul:real->real->real)
                                       ((c:num->real) (i:num))
                                       ((real_pow:real->num->real)
                                        (x:real)
                                       (i:num)))) =
                                  (real_mul:real->real->real)
                                  ((real_pow:real->num->real)
                                   ((real_sub:real->real->real)
                                    (x:real)
                                   (r:real))
                                  (k:num))
                                  ((sum:(num->bool)->(num->real)->real)
                                   (0..(m:num))
                                  (\(i:num).
                                       (real_mul:real->real->real)
                                       ((b:num->real) (i:num))
                                       ((real_pow:real->num->real)
                                        (x:real)
                                       (i:num))))) /\
                             ~((sum:(num->bool)->(num->real)->real)
                               (0..(m:num))
                               (\(j:num).
                                    (real_mul:real->real->real)
                                    ((b:num->real) (j:num))
                                    ((real_pow:real->num->real)
                                     (r:real)
                                    (j:num))) =
                               (real_of_num:num->real)0) /\
                             (?(d':num).
                                  (EVEN:num->bool) (d':num) /\
                                  (variation:(num->bool)->(num->real)->num)
                                  (0..(n:num) - 1)
                                  (c:num->real) +
                                  (d:num) =
                                  (variation:(num->bool)->(num->real)->num)
                                  (0..(m:num))
                                  (b:num->real) +
                                  (k:num) +
                                  (d':num))) [48]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),10,14,13,12,18,17,21,20,23,25;
                    (~((c:num->real) ((n:num) - 1) =
                       (real_of_num:num->real)0) /\
                     (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     (r:real) /\
                     (sum:(num->bool)->(num->real)->real)
                     (0..(n:num) - 1)
                     (\(i:num).
                          (real_mul:real->real->real)
                          ((c:num->real) (i:num))
                          ((real_pow:real->num->real) (r:real) (i:num))) =
                     (real_of_num:num->real)0
                     ==> (?(b:num->real) (k:num) (m':num).
                              0 < (k:num) /\
                              (m':num) < (n:num) - 1 /\
                              ~((b:num->real) (m':num) =
                                (real_of_num:num->real)0) /\
                              (!(x:real).
                                   (sum:(num->bool)->(num->real)->real)
                                   (0..(n:num) - 1)
                                   (\(i:num).
                                        (real_mul:real->real->real)
                                        ((c:num->real) (i:num))
                                        ((real_pow:real->num->real)
                                         (x:real)
                                        (i:num))) =
                                   (real_mul:real->real->real)
                                   ((real_pow:real->num->real)
                                    ((real_sub:real->real->real)
                                     (x:real)
                                    (r:real))
                                   (k:num))
                                   ((sum:(num->bool)->(num->real)->real)
                                    (0..(m':num))
                                   (\(i:num).
                                        (real_mul:real->real->real)
                                        ((b:num->real) (i:num))
                                        ((real_pow:real->num->real)
                                         (x:real)
                                        (i:num))))) /\
                              ~((sum:(num->bool)->(num->real)->real)
                                (0..(m':num))
                                (\(j:num).
                                     (real_mul:real->real->real)
                                     ((b:num->real) (j:num))
                                     ((real_pow:real->num->real)
                                      (r:real)
                                     (j:num))) =
                                (real_of_num:num->real)0) /\
                              (?(d:num).
                                   (EVEN:num->bool) (d:num) /\
                                   (variation:(num->bool)->(num->real)->num)
                                   (0..(n:num) - 1)
                                   (c:num->real) =
                                   (variation:(num->bool)->(num->real)->num)
                                   (0..(m':num))
                                   (b:num->real) +
                                   (k:num) +
                                   (d:num))))
                    ==> (?(b:num->real) (k:num) (m:num).
                             0 < (k:num) /\
                             (m:num) < (n:num) /\
                             ~((b:num->real) (m:num) =
                               (real_of_num:num->real)0) /\
                             (!(x:real).
                                  (sum:(num->bool)->(num->real)->real)
                                  (0..(n:num))
                                  (\(i:num).
                                       (real_mul:real->real->real)
                                       ((a:num->real) (i:num))
                                       ((real_pow:real->num->real)
                                        (x:real)
                                       (i:num))) =
                                  (real_mul:real->real->real)
                                  ((real_pow:real->num->real)
                                   ((real_sub:real->real->real)
                                    (x:real)
                                   (r:real))
                                  (k:num))
                                  ((sum:(num->bool)->(num->real)->real)
                                   (0..(m:num))
                                  (\(i:num).
                                       (real_mul:real->real->real)
                                       ((b:num->real) (i:num))
                                       ((real_pow:real->num->real)
                                        (x:real)
                                       (i:num))))) /\
                             ~((sum:(num->bool)->(num->real)->real)
                               (0..(m:num))
                               (\(j:num).
                                    (real_mul:real->real->real)
                                    ((b:num->real) (j:num))
                                    ((real_pow:real->num->real)
                                     (r:real)
                                    (j:num))) =
                               (real_of_num:num->real)0) /\
                             (?(d:num).
                                  (EVEN:num->bool) (d:num) /\
                                  (variation:(num->bool)->(num->real)->num)
                                  (0..(n:num))
                                  (a:num->real) =
                                  (variation:(num->bool)->(num->real)->num)
                                  (0..(m:num))
                                  (b:num->real) +
                                  (k:num) +
                                  (d:num))) [49]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),10,14,13,12,18,17,21,20,23,48;
                    (!(a:num->real).
                         ~((a:num->real) ((n:num) - 1) =
                           (real_of_num:num->real)0) /\
                         (real_lt:real->real->bool)
                         ((real_of_num:num->real)0)
                         (r:real) /\
                         (sum:(num->bool)->(num->real)->real)
                         (0..(n:num) - 1)
                         (\(i:num).
                              (real_mul:real->real->real)
                              ((a:num->real) (i:num))
                              ((real_pow:real->num->real) (r:real)
                              (i:num))) =
                         (real_of_num:num->real)0
                         ==> (?(b:num->real) (k:num) (m':num).
                                  0 < (k:num) /\
                                  (m':num) < (n:num) - 1 /\
                                  ~((b:num->real) (m':num) =
                                    (real_of_num:num->real)0) /\
                                  (!(x:real).
                                       (sum:(num->bool)->(num->real)->real)
                                       (0..(n:num) - 1)
                                       (\(i:num).
                                            (real_mul:real->real->real)
                                            ((a:num->real) (i:num))
                                            ((real_pow:real->num->real)
                                             (x:real)
                                            (i:num))) =
                                       (real_mul:real->real->real)
                                       ((real_pow:real->num->real)
                                        ((real_sub:real->real->real)
                                         (x:real)
                                        (r:real))
                                       (k:num))
                                       ((sum:(num->bool)->(num->real)->real)
                                        (0..(m':num))
                                       (\(i:num).
                                            (real_mul:real->real->real)
                                            ((b:num->real) (i:num))
                                            ((real_pow:real->num->real)
                                             (x:real)
                                            (i:num))))) /\
                                  ~((sum:(num->bool)->(num->real)->real)
                                    (0..(m':num))
                                    (\(j:num).
                                         (real_mul:real->real->real)
                                         ((b:num->real) (j:num))
                                         ((real_pow:real->num->real)
                                          (r:real)
                                         (j:num))) =
                                    (real_of_num:num->real)0) /\
                                  (?(d:num).
                                       (EVEN:num->bool) (d:num) /\
                                       (variation:(num->bool)->(num->real)->num)
                                       (0..(n:num) - 1)
                                       (a:num->real) =
                                       (variation:(num->bool)->(num->real)->num)
                                       (0..(m':num))
                                       (b:num->real) +
                                       (k:num) +
                                       (d:num))))
                    ==> (?(b:num->real) (k:num) (m:num).
                             0 < (k:num) /\
                             (m:num) < (n:num) /\
                             ~((b:num->real) (m:num) =
                               (real_of_num:num->real)0) /\
                             (!(x:real).
                                  (sum:(num->bool)->(num->real)->real)
                                  (0..(n:num))
                                  (\(i:num).
                                       (real_mul:real->real->real)
                                       ((a:num->real) (i:num))
                                       ((real_pow:real->num->real)
                                        (x:real)
                                       (i:num))) =
                                  (real_mul:real->real->real)
                                  ((real_pow:real->num->real)
                                   ((real_sub:real->real->real)
                                    (x:real)
                                   (r:real))
                                  (k:num))
                                  ((sum:(num->bool)->(num->real)->real)
                                   (0..(m:num))
                                  (\(i:num).
                                       (real_mul:real->real->real)
                                       ((b:num->real) (i:num))
                                       ((real_pow:real->num->real)
                                        (x:real)
                                       (i:num))))) /\
                             ~((sum:(num->bool)->(num->real)->real)
                               (0..(m:num))
                               (\(j:num).
                                    (real_mul:real->real->real)
                                    ((b:num->real) (j:num))
                                    ((real_pow:real->num->real)
                                     (r:real)
                                    (j:num))) =
                               (real_of_num:num->real)0) /\
                             (?(d:num).
                                  (EVEN:num->bool) (d:num) /\
                                  (variation:(num->bool)->(num->real)->num)
                                  (0..(n:num))
                                  (a:num->real) =
                                  (variation:(num->bool)->(num->real)->num)
                                  (0..(m:num))
                                  (b:num->real) +
                                  (k:num) +
                                  (d:num))) [50]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "c:num->real")))),10,14,13,12,18,17,21,20,23,49;
                    ((n:num) - 1 < (n:num)
                     ==> (!(a:num->real).
                              ~((a:num->real) ((n:num) - 1) =
                                (real_of_num:num->real)0) /\
                              (real_lt:real->real->bool)
                              ((real_of_num:num->real)0)
                              (r:real) /\
                              (sum:(num->bool)->(num->real)->real)
                              (0..(n:num) - 1)
                              (\(i:num).
                                   (real_mul:real->real->real)
                                   ((a:num->real) (i:num))
                                   ((real_pow:real->num->real) (r:real)
                                   (i:num))) =
                              (real_of_num:num->real)0
                              ==> (?(b:num->real) (k:num) (m':num).
                                       0 < (k:num) /\
                                       (m':num) < (n:num) - 1 /\
                                       ~((b:num->real) (m':num) =
                                         (real_of_num:num->real)0) /\
                                       (!(x:real).
                                            (sum:(num->bool)->(num->real)->real)
                                            (0..(n:num) - 1)
                                            (\(i:num).
                                                 (real_mul:real->real->real)
                                                 ((a:num->real)
                                                 (i:num))
                                                 ((real_pow:real->num->real)
                                                  (x:real)
                                                 (i:num))) =
                                            (real_mul:real->real->real)
                                            ((real_pow:real->num->real)
                                             ((real_sub:real->real->real)
                                              (x:real)
                                             (r:real))
                                            (k:num))
                                            ((sum:(num->bool)->(num->real)->real)
                                             (0..(m':num))
                                            (\(i:num).
                                                 (real_mul:real->real->real)
                                                 ((b:num->real)
                                                 (i:num))
                                                 ((real_pow:real->num->real)
                                                  (x:real)
                                                 (i:num))))) /\
                                       ~((sum:(num->bool)->(num->real)->real)
                                         (0..(m':num))
                                         (\(j:num).
                                              (real_mul:real->real->real)
                                              ((b:num->real) (j:num))
                                              ((real_pow:real->num->real)
                                               (r:real)
                                              (j:num))) =
                                         (real_of_num:num->real)0) /\
                                       (?(d:num).
                                            (EVEN:num->bool) (d:num) /\
                                            (variation:(num->bool)->(num->real)->num)
                                            (0..(n:num) - 1)
                                            (a:num->real) =
                                            (variation:(num->bool)->(num->real)->num)
                                            (0..(m':num))
                                            (b:num->real) +
                                            (k:num) +
                                            (d:num)))))
                    ==> (?(b:num->real) (k:num) (m:num).
                             0 < (k:num) /\
                             (m:num) < (n:num) /\
                             ~((b:num->real) (m:num) =
                               (real_of_num:num->real)0) /\
                             (!(x:real).
                                  (sum:(num->bool)->(num->real)->real)
                                  (0..(n:num))
                                  (\(i:num).
                                       (real_mul:real->real->real)
                                       ((a:num->real) (i:num))
                                       ((real_pow:real->num->real)
                                        (x:real)
                                       (i:num))) =
                                  (real_mul:real->real->real)
                                  ((real_pow:real->num->real)
                                   ((real_sub:real->real->real)
                                    (x:real)
                                   (r:real))
                                  (k:num))
                                  ((sum:(num->bool)->(num->real)->real)
                                   (0..(m:num))
                                  (\(i:num).
                                       (real_mul:real->real->real)
                                       ((b:num->real) (i:num))
                                       ((real_pow:real->num->real)
                                        (x:real)
                                       (i:num))))) /\
                             ~((sum:(num->bool)->(num->real)->real)
                               (0..(m:num))
                               (\(j:num).
                                    (real_mul:real->real->real)
                                    ((b:num->real) (j:num))
                                    ((real_pow:real->num->real)
                                     (r:real)
                                    (j:num))) =
                               (real_of_num:num->real)0) /\
                             (?(d:num).
                                  (EVEN:num->bool) (d:num) /\
                                  (variation:(num->bool)->(num->real)->num)
                                  (0..(n:num))
                                  (a:num->real) =
                                  (variation:(num->bool)->(num->real)->num)
                                  (0..(m:num))
                                  (b:num->real) +
                                  (k:num) +
                                  (d:num))) [51]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),10,14,13,12,18,17,21,20,23,24,50;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "n - 1")))),4,10,14,13,12,18,17,21,20,23,51;
                  ~((sum:(num->bool)->(num->real)->real)
                    (0..(n:num) - 1)
                    (\(i:num).
                         (real_mul:real->real->real)
                         ((c:num->real) (i:num))
                         ((real_pow:real->num->real) (r:real) (i:num))) =
                    (real_of_num:num->real)0)
                  ==> (?(b:num->real) (k:num) (m:num).
                           0 < (k:num) /\
                           (m:num) < (n:num) /\
                           ~((b:num->real) (m:num) =
                             (real_of_num:num->real)0) /\
                           (!(x:real).
                                (sum:(num->bool)->(num->real)->real)
                                (0..(n:num))
                                (\(i:num).
                                     (real_mul:real->real->real)
                                     ((a:num->real) (i:num))
                                     ((real_pow:real->num->real)
                                      (x:real)
                                     (i:num))) =
                                (real_mul:real->real->real)
                                ((real_pow:real->num->real)
                                 ((real_sub:real->real->real) (x:real)
                                 (r:real))
                                (k:num))
                                ((sum:(num->bool)->(num->real)->real)
                                 (0..(m:num))
                                (\(i:num).
                                     (real_mul:real->real->real)
                                     ((b:num->real) (i:num))
                                     ((real_pow:real->num->real)
                                      (x:real)
                                     (i:num))))) /\
                           ~((sum:(num->bool)->(num->real)->real)
                             (0..(m:num))
                             (\(j:num).
                                  (real_mul:real->real->real)
                                  ((b:num->real) (j:num))
                                  ((real_pow:real->num->real) (r:real)
                                  (j:num))) =
                             (real_of_num:num->real)0) /\
                           (?(d:num).
                                (EVEN:num->bool) (d:num) /\
                                (variation:(num->bool)->(num->real)->num)
                                (0..(n:num))
                                (a:num->real) =
                                (variation:(num->bool)->(num->real)->num)
                                (0..(m:num))
                                (b:num->real) +
                                (k:num) +
                                (d:num))) [52]
                  proof
                    assume ~((sum:(num->bool)->(num->real)->real)
                             (0..(n:num) - 1)
                             (\(i:num).
                                  (real_mul:real->real->real)
                                  ((c:num->real) (i:num))
                                  ((real_pow:real->num->real) (r:real)
                                  (i:num))) =
                             (real_of_num:num->real)0) [53];
                    !(p:num).
                        (EVEN:num->bool)
                        ((SUC:num->num) (2 * (p:num)) - 1) /\
                        (variation:(num->bool)->(num->real)->num)
                        (0..(n:num) - 1)
                        (c:num->real) +
                        (SUC:num->num) (2 * (p:num)) =
                        (variation:(num->bool)->(num->real)->num)
                        (0..(n:num) - 1)
                        (c:num->real) +
                        1 +
                        (SUC:num->num) (2 * (p:num)) - 1 [54]
                    proof
                      let p be num;
                      (variation:(num->bool)->(num->real)->num)
                      (0..(n:num) - 1)
                      (c:num->real) +
                      (SUC:num->num) (2 * (p:num)) =
                      (variation:(num->bool)->(num->real)->num)
                      (0..(n:num) - 1)
                      (c:num->real) +
                      1 +
                      2 * (p:num) [55]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),4,10,14,13,12,18,17,20,53;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SUC_SUB1; EVEN_ADD; EVEN_MULT; ARITH]),4,10,14,13,12,18,17,20,53,55;
                    (?(m:num). (d:num) = (SUC:num->num) (2 * (m:num)))
                    ==> (EVEN:num->bool) ((d:num) - 1) /\
                        (variation:(num->bool)->(num->real)->num)
                        (0..(n:num) - 1)
                        (c:num->real) +
                        (d:num) =
                        (variation:(num->bool)->(num->real)->num)
                        (0..(n:num) - 1)
                        (c:num->real) +
                        1 +
                        (d:num) - 1 [56]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "p:num") SUBST1_TAC)),4,10,14,13,12,18,17,20,53,54;
                    (ODD:num->bool) (d:num)
                    ==> (EVEN:num->bool) ((d:num) - 1) /\
                        (variation:(num->bool)->(num->real)->num)
                        (0..(n:num) - 1)
                        (c:num->real) +
                        (d:num) =
                        (variation:(num->bool)->(num->real)->num)
                        (0..(n:num) - 1)
                        (c:num->real) +
                        1 +
                        (d:num) - 1 [57]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [ODD_EXISTS]),4,10,14,13,12,18,17,20,53,56;
                    (EVEN:num->bool) ((d:num) - 1) /\
                    (variation:(num->bool)->(num->real)->num)
                    (0..(n:num) - 1)
                    (c:num->real) +
                    (d:num) =
                    (variation:(num->bool)->(num->real)->num)
                    (0..(n:num) - 1)
                    (c:num->real) +
                    1 +
                    (d:num) - 1 [58]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "ODD d")),4,10,14,13,12,18,17,21,20,53,57;
                    ?(d':num).
                        (EVEN:num->bool) (d':num) /\
                        (variation:(num->bool)->(num->real)->num)
                        (0..(n:num) - 1)
                        (c:num->real) +
                        (d:num) =
                        (variation:(num->bool)->(num->real)->num)
                        (0..(n:num) - 1)
                        (c:num->real) +
                        1 +
                        (d':num) [59]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "d - 1")),4,10,14,13,12,18,17,21,20,53,58;
                    0 < 1 /\
                    (n:num) - 1 < (n:num) /\
                    (?(d':num).
                         (EVEN:num->bool) (d':num) /\
                         (variation:(num->bool)->(num->real)->num)
                         (0..(n:num) - 1)
                         (c:num->real) +
                         (d:num) =
                         (variation:(num->bool)->(num->real)->num)
                         (0..(n:num) - 1)
                         (c:num->real) +
                         1 +
                         (d':num)) [60]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (thenl_ CONJ_TAC [ASM_ARITH_TAC; ALL_TAC])),4,10,14,13,12,18,17,21,20,53,59;
                    0 < 1 /\
                    (n:num) - 1 < (n:num) /\
                    ~((c:num->real) ((n:num) - 1) =
                      (real_of_num:num->real)0) /\
                    (!(x:real).
                         (sum:(num->bool)->(num->real)->real)
                         (0..(n:num))
                         (\(i:num).
                              (real_mul:real->real->real)
                              ((a:num->real) (i:num))
                              ((real_pow:real->num->real) (x:real)
                              (i:num))) =
                         (real_mul:real->real->real)
                         ((real_pow:real->num->real)
                          ((real_sub:real->real->real) (x:real)
                          (r:real))
                         1)
                         ((sum:(num->bool)->(num->real)->real)
                          (0..(n:num) - 1)
                         (\(i:num).
                              (real_mul:real->real->real)
                              ((c:num->real) (i:num))
                              ((real_pow:real->num->real) (x:real)
                              (i:num))))) /\
                    ~((sum:(num->bool)->(num->real)->real)
                      (0..(n:num) - 1)
                      (\(j:num).
                           (real_mul:real->real->real)
                           ((c:num->real) (j:num))
                           ((real_pow:real->num->real) (r:real)
                           (j:num))) =
                      (real_of_num:num->real)0) /\
                    (?(d:num).
                         (EVEN:num->bool) (d:num) /\
                         (variation:(num->bool)->(num->real)->num)
                         (0..(n:num))
                         (a:num->real) =
                         (variation:(num->bool)->(num->real)->num)
                         (0..(n:num) - 1)
                         (c:num->real) +
                         1 +
                         (d:num)) [61]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_POW_1]),4,10,14,13,12,18,17,21,20,53,60;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "c:num->real"; parse_term "1"; parse_term "n - 1"]),4,10,14,13,12,18,17,21,20,53,61;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "sum(0..n-1) (\\i. c i * r pow i) = &0")),4,10,14,13,12,18,17,21,20,22,52;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:num") STRIP_ASSUME_TAC)),4,10,14,13,12,18,17,19;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),4,10,14,13,12,16;
            (?(b:num->real).
                 ~((b:num->real) ((n:num) - 1) =
                   (real_of_num:num->real)0) /\
                 (!(x:real).
                      (sum:(num->bool)->(num->real)->real) (0..(n:num))
                      (\(i:num).
                           (real_mul:real->real->real)
                           ((a:num->real) (i:num))
                           ((real_pow:real->num->real) (x:real)
                           (i:num))) =
                      (real_mul:real->real->real)
                      ((real_sub:real->real->real) (x:real) (r:real))
                      ((sum:(num->bool)->(num->real)->real)
                       (0..(n:num) - 1)
                      (\(i:num).
                           (real_mul:real->real->real)
                           ((b:num->real) (i:num))
                           ((real_pow:real->num->real) (x:real)
                           (i:num))))) /\
                 (?(d:num).
                      (ODD:num->bool) (d:num) /\
                      (variation:(num->bool)->(num->real)->num)
                      (0..(n:num))
                      (a:num->real) =
                      (variation:(num->bool)->(num->real)->num)
                      (0..(n:num) - 1)
                      (b:num->real) +
                      (d:num)))
            ==> (?(b:num->real) (k:num) (m:num).
                     0 < (k:num) /\
                     (m:num) < (n:num) /\
                     ~((b:num->real) (m:num) =
                       (real_of_num:num->real)0) /\
                     (!(x:real).
                          (sum:(num->bool)->(num->real)->real)
                          (0..(n:num))
                          (\(i:num).
                               (real_mul:real->real->real)
                               ((a:num->real) (i:num))
                               ((real_pow:real->num->real) (x:real)
                               (i:num))) =
                          (real_mul:real->real->real)
                          ((real_pow:real->num->real)
                           ((real_sub:real->real->real) (x:real)
                           (r:real))
                          (k:num))
                          ((sum:(num->bool)->(num->real)->real)
                           (0..(m:num))
                          (\(i:num).
                               (real_mul:real->real->real)
                               ((b:num->real) (i:num))
                               ((real_pow:real->num->real) (x:real)
                               (i:num))))) /\
                     ~((sum:(num->bool)->(num->real)->real)
                       (0..(m:num))
                       (\(j:num).
                            (real_mul:real->real->real)
                            ((b:num->real) (j:num))
                            ((real_pow:real->num->real) (r:real)
                            (j:num))) =
                       (real_of_num:num->real)0) /\
                     (?(d:num).
                          (EVEN:num->bool) (d:num) /\
                          (variation:(num->bool)->(num->real)->num)
                          (0..(n:num))
                          (a:num->real) =
                          (variation:(num->bool)->(num->real)->num)
                          (0..(m:num))
                          (b:num->real) +
                          (k:num) +
                          (d:num))) [62]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "c:num->real") MP_TAC)),4,10,14,13,12,15;
            (~((a:num->real) (n:num) = (real_of_num:num->real)0) /\
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (r:real) /\
             (sum:(num->bool)->(num->real)->real) (0..(n:num))
             (\(i:num).
                  (real_mul:real->real->real) ((a:num->real) (i:num))
                  ((real_pow:real->num->real) (r:real) (i:num))) =
             (real_of_num:num->real)0
             ==> (?(b:num->real).
                      ~((b:num->real) ((n:num) - 1) =
                        (real_of_num:num->real)0) /\
                      (!(x:real).
                           (sum:(num->bool)->(num->real)->real)
                           (0..(n:num))
                           (\(i:num).
                                (real_mul:real->real->real)
                                ((a:num->real) (i:num))
                                ((real_pow:real->num->real) (x:real)
                                (i:num))) =
                           (real_mul:real->real->real)
                           ((real_sub:real->real->real) (x:real)
                           (r:real))
                           ((sum:(num->bool)->(num->real)->real)
                            (0..(n:num) - 1)
                           (\(i:num).
                                (real_mul:real->real->real)
                                ((b:num->real) (i:num))
                                ((real_pow:real->num->real) (x:real)
                                (i:num))))) /\
                      (?(d:num).
                           (ODD:num->bool) (d:num) /\
                           (variation:(num->bool)->(num->real)->num)
                           (0..(n:num))
                           (a:num->real) =
                           (variation:(num->bool)->(num->real)->num)
                           (0..(n:num) - 1)
                           (b:num->real) +
                           (d:num))))
            ==> (?(b:num->real) (k:num) (m:num).
                     0 < (k:num) /\
                     (m:num) < (n:num) /\
                     ~((b:num->real) (m:num) =
                       (real_of_num:num->real)0) /\
                     (!(x:real).
                          (sum:(num->bool)->(num->real)->real)
                          (0..(n:num))
                          (\(i:num).
                               (real_mul:real->real->real)
                               ((a:num->real) (i:num))
                               ((real_pow:real->num->real) (x:real)
                               (i:num))) =
                          (real_mul:real->real->real)
                          ((real_pow:real->num->real)
                           ((real_sub:real->real->real) (x:real)
                           (r:real))
                          (k:num))
                          ((sum:(num->bool)->(num->real)->real)
                           (0..(m:num))
                          (\(i:num).
                               (real_mul:real->real->real)
                               ((b:num->real) (i:num))
                               ((real_pow:real->num->real) (x:real)
                               (i:num))))) /\
                     ~((sum:(num->bool)->(num->real)->real)
                       (0..(m:num))
                       (\(j:num).
                            (real_mul:real->real->real)
                            ((b:num->real) (j:num))
                            ((real_pow:real->num->real) (r:real)
                            (j:num))) =
                       (real_of_num:num->real)0) /\
                     (?(d:num).
                          (EVEN:num->bool) (d:num) /\
                          (variation:(num->bool)->(num->real)->num)
                          (0..(n:num))
                          (a:num->real) =
                          (variation:(num->bool)->(num->real)->num)
                          (0..(m:num))
                          (b:num->real) +
                          (k:num) +
                          (d:num))) [63]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,10,14,13,12,62;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "a:num->real"; parse_term "n:num"; parse_term "r:real"]
     VARIATION_POSITIVE_ROOT_FACTOR)),4,10,14,13,12,63;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),4,10,11;
      qed
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n = 0")),4,6,9;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "a:num->real")),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC num_WF),2;
|miz}));;

let VARIATION_POSITIVE_ROOT_MULTIPLICITY_FACTOR = Miz3_inline.prove
 (`!r n a.
    ~(a n = &0) /\ &0 < r /\ sum(0..n) (\i. a i * r pow i) = &0
    ==> ?b m. m < n /\ ~(b m = &0) /\
              (!x. sum(0..n) (\i. a i * x pow i) =
                   (x - r) pow
                   (multiplicity (\x. sum(0..n) (\i. a i * x pow i)) r) *
                   sum(0..m) (\i. b i * x pow i)) /\
              ~(sum(0..m) (\j. b j * r pow j) = &0) /\
              ?d. EVEN d /\
                  variation(0..n) a = variation(0..m) b +
                     multiplicity (\x. sum(0..n) (\i. a i * x pow i)) r + d`,
  ("@binding:100/descartes.ml:719:4:VARIATION_POSITIVE_ROOT_MULTIPLICITY_FACTOR:0", {miz|!r n a. (~(a n = &0) /\ &0 < r /\ sum (0..n) (\i. a i * r pow i) = &0
==> (exists b m.
         m < n /\
         ~(b m = &0) /\
         (forall x.
              sum (0..n) (\i. a i * x pow i) =
              (x - r) pow
              multiplicity (\x. sum (0..n) (\i. a i * x pow i)) r *
              sum (0..m) (\i. b i * x pow i)) /\
         ~(sum (0..m) (\j. b j * r pow j) = &0) /\
         (exists d.
              EVEN d /\
              variation (0..n) a =
              variation (0..m) b +
              multiplicity (\x. sum (0..n) (\i. a i * x pow i)) r +
              d)))
proof
  let r be real;
  let n be num;
  let a be num->real;
  forall b.
      (exists k m.
           0 < k /\
           m < n /\
           ~(b m = &0) /\
           (forall x.
                sum (0..n) (\i. a i * x pow i) =
                (x - r) pow k * sum (0..m) (\i. b i * x pow i)) /\
           ~(sum (0..m) (\j. b j * r pow j) = &0) /\
           (exists d.
                EVEN d /\ variation (0..n) a = variation (0..m) b + k + d))
      ==> (exists m.
               m < n /\
               ~(b m = &0) /\
               (forall x.
                    sum (0..n) (\i. a i * x pow i) =
                    (x - r) pow
                    multiplicity (\x. sum (0..n) (\i. a i * x pow i)) r *
                    sum (0..m) (\i. b i * x pow i)) /\
               ~(sum (0..m) (\j. b j * r pow j) = &0) /\
               (exists d.
                    EVEN d /\
                    variation (0..n) a =
                    variation (0..m) b +
                    multiplicity (\x. sum (0..n) (\i. a i * x pow i)) r +
                    d)) [sufficient2]
  proof
    let b be num->real;
    now [sufficient3]
      let k be num;
      thus (exists m.
           0 < k /\
           m < n /\
           ~(b m = &0) /\
           (forall x.
                sum (0..n) (\i. a i * x pow i) =
                (x - r) pow k * sum (0..m) (\i. b i * x pow i)) /\
           ~(sum (0..m) (\j. b j * r pow j) = &0) /\
           (exists d.
                EVEN d /\ variation (0..n) a = variation (0..m) b + k + d))
      ==> (exists m.
               m < n /\
               ~(b m = &0) /\
               (forall x.
                    sum (0..n) (\i. a i * x pow i) =
                    (x - r) pow
                    multiplicity (\x. sum (0..n) (\i. a i * x pow i)) r *
                    sum (0..m) (\i. b i * x pow i)) /\
               ~(sum (0..m) (\j. b j * r pow j) = &0) /\
               (exists d.
                    EVEN d /\
                    variation (0..n) a =
                    variation (0..m) b +
                    multiplicity (\x. sum (0..n) (\i. a i * x pow i)) r +
                    d))
      proof
        forall m.
            0 < k /\
            m < n /\
            ~(b m = &0) /\
            (forall x.
                 sum (0..n) (\i. a i * x pow i) =
                 (x - r) pow k * sum (0..m) (\i. b i * x pow i)) /\
            ~(sum (0..m) (\j. b j * r pow j) = &0) /\
            (exists d.
                 EVEN d /\ variation (0..n) a = variation (0..m) b + k + d)
            ==> m < n /\
                ~(b m = &0) /\
                (forall x.
                     sum (0..n) (\i. a i * x pow i) =
                     (x - r) pow
                     multiplicity (\x. sum (0..n) (\i. a i * x pow i)) r *
                     sum (0..m) (\i. b i * x pow i)) /\
                ~(sum (0..m) (\j. b j * r pow j) = &0) /\
                (exists d.
                     EVEN d /\
                     variation (0..n) a =
                     variation (0..m) b +
                     multiplicity (\x. sum (0..n) (\i. a i * x pow i)) r +
                     d) [sufficient4]
        proof
          let m be num;
          assume 0 < k /\
          m < n /\
          ~(b m = &0) /\
          (forall x.
               sum (0..n) (\i. a i * x pow i) =
               (x - r) pow k * sum (0..m) (\i. b i * x pow i)) /\
          ~(sum (0..m) (\j. b j * r pow j) = &0) /\
          (exists d. EVEN d /\ variation (0..n) a = variation (0..m) b + k + d) [hyp];
          exists b m.
              (forall x.
                   (\x. sum (0..n) (\i. a i * x pow i)) x =
                   (x - r) pow k * sum (0..m) (\j. b j * x pow j)) /\
              ~(sum (0..m) (\j. b j * r pow j) = &0) [sufficient7] by (MAP_EVERY EXISTS_TAC [`b:num->real`; `m:num`] THEN ASM_REWRITE_TAC []), hyp;
          k = multiplicity (\x. sum (0..n) (\i. a i * x pow i)) r [sufficient6] by MATCH_MP_TAC MULTIPLICITY_UNIQUE, sufficient7;
          multiplicity (\x. sum (0..n) (\i. a i * x pow i)) r = k [sufficient5] by CONV_TAC SYM_CONV, hyp, sufficient6;
        qed by SUBGOAL_THEN
          `multiplicity (\x. sum(0..n) (\i. a i * x pow i)) r = k`
          (fun th -> ASM_REWRITE_TAC [th]), hyp, sufficient5;
      qed by MATCH_MP_TAC MONO_EXISTS, sufficient4;
    end;
  qed by DISCH_THEN (X_CHOOSE_THEN `k:num` MP_TAC), sufficient3;
  (exists b k m.
       0 < k /\
       m < n /\
       ~(b m = &0) /\
       (forall x.
            sum (0..n) (\i. a i * x pow i) =
            (x - r) pow k * sum (0..m) (\i. b i * x pow i)) /\
       ~(sum (0..m) (\j. b j * r pow j) = &0) /\
       (exists d.
            EVEN d /\ variation (0..n) a = variation (0..m) b + k + d))
  ==> (exists b m.
           m < n /\
           ~(b m = &0) /\
           (forall x.
                sum (0..n) (\i. a i * x pow i) =
                (x - r) pow
                multiplicity (\x. sum (0..n) (\i. a i * x pow i)) r *
                sum (0..m) (\i. b i * x pow i)) /\
           ~(sum (0..m) (\j. b j * r pow j) = &0) /\
           (exists d.
                EVEN d /\
                variation (0..n) a =
                variation (0..m) b +
                multiplicity (\x. sum (0..n) (\i. a i * x pow i)) r +
                d)) [sufficient] by MATCH_MP_TAC MONO_EXISTS, sufficient2;
qed by DISCH_THEN ((o) MP_TAC (MATCH_MP VARIATION_POSITIVE_ROOT_MULTIPLE_FACTOR)), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence the main theorem.                                                   *)
(* ------------------------------------------------------------------------- *)

let DESCARTES_RULE_OF_SIGNS = Miz3_inline.prove
 (`!f a n. f = (\x. sum(0..n) (\i. a i * x pow i)) /\
           (?i. i IN 0..n /\ ~(a i = &0))
           ==> ?d. EVEN d /\
                   variation(0..n) a =
                   nsum {r | &0 < r /\ f(r) = &0} (\r. multiplicity f r) + d`,
  ("@binding:100/descartes.ml:746:4:DESCARTES_RULE_OF_SIGNS:0", {miz|!(f:real->real) (a:num->real) (n:num).
    (f:real->real) =
    (\(x:real).
         (sum:(num->bool)->(num->real)->real) (0..(n:num))
         (\(i:num).
              (real_mul:real->real->real) ((a:num->real) (i:num))
              ((real_pow:real->num->real) (x:real) (i:num)))) /\
    (?(i:num).
         (i:num) IN 0..(n:num) /\
         ~((a:num->real) (i:num) = (real_of_num:num->real)0))
    ==> (?(d:num).
             (EVEN:num->bool) (d:num) /\
             (variation:(num->bool)->(num->real)->num) (0..(n:num))
             (a:num->real) =
             (nsum:(real->bool)->(real->num)->num)
             {(r:real) | (real_lt:real->real->bool)
                         ((real_of_num:num->real)0)
                         (r:real) /\
                         (f:real->real) (r:real) =
                         (real_of_num:num->real)0}
             (\(r:real).
                  (multiplicity:(real->real)->real->num) (f:real->real)
                  (r:real)) +
             (d:num)) [1]
proof
  !(n:num) (a:num->real) (f:real->real).
      (f:real->real) =
      (\(x:real).
           (sum:(num->bool)->(num->real)->real) (0..(n:num))
           (\(i:num).
                (real_mul:real->real->real) ((a:num->real) (i:num))
                ((real_pow:real->num->real) (x:real) (i:num)))) /\
      (?(i:num).
           (i:num) IN 0..(n:num) /\
           ~((a:num->real) (i:num) = (real_of_num:num->real)0))
      ==> (?(d:num).
               (EVEN:num->bool) (d:num) /\
               (variation:(num->bool)->(num->real)->num) (0..(n:num))
               (a:num->real) =
               (nsum:(real->bool)->(real->num)->num)
               {(r:real) | (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           (r:real) /\
                           (f:real->real) (r:real) =
                           (real_of_num:num->real)0}
               (\(r:real).
                    (multiplicity:(real->real)->real->num)
                    (f:real->real)
                    (r:real)) +
               (d:num)) [2]
  proof
    let n be num;
    let a be num->real;
    let f be real->real;
    !(n:num).
    (!(m:num).
    (m:num) < (n:num)
    ==> (!(a:num->real).
            (?(i:num).
                 (i:num) IN 0..(m:num) /\
                 ~((a:num->real) (i:num) = (real_of_num:num->real)0))
            ==> (?(d:num).
                     (EVEN:num->bool) (d:num) /\
                     (variation:(num->bool)->(num->real)->num)
                     (0..(m:num))
                     (a:num->real) =
                     (nsum:(real->bool)->(real->num)->num)
                     {(r:real) | (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 (r:real) /\
                                 (sum:(num->bool)->(num->real)->real)
                                 (0..(m:num))
                                 (\(i:num).
                                      (real_mul:real->real->real)
                                      ((a:num->real) (i:num))
                                      ((real_pow:real->num->real)
                                       (r:real)
                                      (i:num))) =
                                 (real_of_num:num->real)0}
                     (\(r:real).
                          (multiplicity:(real->real)->real->num)
                          (\(x:real).
                               (sum:(num->bool)->(num->real)->real)
                               (0..(m:num))
                               (\(i:num).
                                    (real_mul:real->real->real)
                                    ((a:num->real) (i:num))
                                    ((real_pow:real->num->real)
                                     (x:real)
                                    (i:num))))
                          (r:real)) +
                     (d:num))))
    ==> (!(a:num->real).
       (?(i:num).
            (i:num) IN 0..(n:num) /\
            ~((a:num->real) (i:num) = (real_of_num:num->real)0))
       ==> (?(d:num).
                (EVEN:num->bool) (d:num) /\
                (variation:(num->bool)->(num->real)->num) (0..(n:num))
                (a:num->real) =
                (nsum:(real->bool)->(real->num)->num)
                {(r:real) | (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            (r:real) /\
                            (sum:(num->bool)->(num->real)->real)
                            (0..(n:num))
                            (\(i:num).
                                 (real_mul:real->real->real)
                                 ((a:num->real) (i:num))
                                 ((real_pow:real->num->real) (r:real)
                                 (i:num))) =
                            (real_of_num:num->real)0}
                (\(r:real).
                     (multiplicity:(real->real)->real->num)
                     (\(x:real).
                          (sum:(num->bool)->(num->real)->real)
                          (0..(n:num))
                          (\(i:num).
                               (real_mul:real->real->real)
                               ((a:num->real) (i:num))
                               ((real_pow:real->num->real) (x:real)
                               (i:num))))
                     (r:real)) +
                (d:num))) [3]
    proof
      let n be num;
      (!(m:num).
           (m:num) < (n:num)
           ==> (!(a:num->real).
                    (?(i:num).
                         (i:num) IN 0..(m:num) /\
                         ~((a:num->real) (i:num) =
                           (real_of_num:num->real)0))
                    ==> (?(d:num).
                             (EVEN:num->bool) (d:num) /\
                             (variation:(num->bool)->(num->real)->num)
                             (0..(m:num))
                             (a:num->real) =
                             (nsum:(real->bool)->(real->num)->num)
                             {(r:real) | (real_lt:real->real->bool)
                                         ((real_of_num:num->real)0)
                                         (r:real) /\
                                         (sum:(num->bool)->(num->real)->real)
                                         (0..(m:num))
                                         (\(i:num).
                                              (real_mul:real->real->real)
                                              ((a:num->real) (i:num))
                                              ((real_pow:real->num->real)
                                               (r:real)
                                              (i:num))) =
                                         (real_of_num:num->real)0}
                             (\(r:real).
                                  (multiplicity:(real->real)->real->num)
                                  (\(x:real).
                                       (sum:(num->bool)->(num->real)->real)
                                       (0..(m:num))
                                       (\(i:num).
                                            (real_mul:real->real->real)
                                            ((a:num->real) (i:num))
                                            ((real_pow:real->num->real)
                                             (x:real)
                                            (i:num))))
                                  (r:real)) +
                             (d:num))))
      ==> (!(a:num->real).
               (?(i:num).
                    (i:num) IN 0..(n:num) /\
                    ~((a:num->real) (i:num) = (real_of_num:num->real)0))
               ==> (?(d:num).
                        (EVEN:num->bool) (d:num) /\
                        (variation:(num->bool)->(num->real)->num)
                        (0..(n:num))
                        (a:num->real) =
                        (nsum:(real->bool)->(real->num)->num)
                        {(r:real) | (real_lt:real->real->bool)
                                    ((real_of_num:num->real)0)
                                    (r:real) /\
                                    (sum:(num->bool)->(num->real)->real)
                                    (0..(n:num))
                                    (\(i:num).
                                         (real_mul:real->real->real)
                                         ((a:num->real) (i:num))
                                         ((real_pow:real->num->real)
                                          (r:real)
                                         (i:num))) =
                                    (real_of_num:num->real)0}
                        (\(r:real).
                             (multiplicity:(real->real)->real->num)
                             (\(x:real).
                                  (sum:(num->bool)->(num->real)->real)
                                  (0..(n:num))
                                  (\(i:num).
                                       (real_mul:real->real->real)
                                       ((a:num->real) (i:num))
                                       ((real_pow:real->num->real)
                                        (x:real)
                                       (i:num))))
                             (r:real)) +
                        (d:num))) [4]
      proof
        assume !(m:num).
                   (m:num) < (n:num)
                   ==> (!(a:num->real).
                            (?(i:num).
                                 (i:num) IN 0..(m:num) /\
                                 ~((a:num->real) (i:num) =
                                   (real_of_num:num->real)0))
                            ==> (?(d:num).
                                     (EVEN:num->bool) (d:num) /\
                                     (variation:(num->bool)->(num->real)->num)
                                     (0..(m:num))
                                     (a:num->real) =
                                     (nsum:(real->bool)->(real->num)->num)
                                     {(r:real) | (real_lt:real->real->bool)
                                                 ((real_of_num:num->real)0)
                                                 (r:real) /\
                                                 (sum:(num->bool)->(num->real)->real)
                                                 (0..(m:num))
                                                 (\(i:num).
                                                      (real_mul:real->real->real)
                                                      ((a:num->real)
                                                      (i:num))
                                                      ((real_pow:real->num->real)
                                                       (r:real)
                                                      (i:num))) =
                                                 (real_of_num:num->real)0}
                                     (\(r:real).
                                          (multiplicity:(real->real)->real->num)
                                          (\(x:real).
                                               (sum:(num->bool)->(num->real)->real)
                                               (0..(m:num))
                                               (\(i:num).
                                                    (real_mul:real->real->real)
                                                    ((a:num->real)
                                                    (i:num))
                                                    ((real_pow:real->num->real)
                                                     (x:real)
                                                    (i:num))))
                                          (r:real)) +
                                     (d:num))) [5];
        !(a:num->real).
            (?(i:num).
                 (i:num) IN 0..(n:num) /\
                 ~((a:num->real) (i:num) = (real_of_num:num->real)0))
            ==> (?(d:num).
                     (EVEN:num->bool) (d:num) /\
                     (variation:(num->bool)->(num->real)->num)
                     (0..(n:num))
                     (a:num->real) =
                     (nsum:(real->bool)->(real->num)->num)
                     {(r:real) | (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 (r:real) /\
                                 (sum:(num->bool)->(num->real)->real)
                                 (0..(n:num))
                                 (\(i:num).
                                      (real_mul:real->real->real)
                                      ((a:num->real) (i:num))
                                      ((real_pow:real->num->real)
                                       (r:real)
                                      (i:num))) =
                                 (real_of_num:num->real)0}
                     (\(r:real).
                          (multiplicity:(real->real)->real->num)
                          (\(x:real).
                               (sum:(num->bool)->(num->real)->real)
                               (0..(n:num))
                               (\(i:num).
                                    (real_mul:real->real->real)
                                    ((a:num->real) (i:num))
                                    ((real_pow:real->num->real)
                                     (x:real)
                                    (i:num))))
                          (r:real)) +
                     (d:num)) [6]
        proof
          let a be num->real;
          (a:num->real) (n:num) = (real_of_num:num->real)0
          ==> (?(i:num).
                   (i:num) IN 0..(n:num) /\
                   ~((a:num->real) (i:num) = (real_of_num:num->real)0))
          ==> (?(d:num).
                   (EVEN:num->bool) (d:num) /\
                   (variation:(num->bool)->(num->real)->num)
                   (0..(n:num))
                   (a:num->real) =
                   (nsum:(real->bool)->(real->num)->num)
                   {(r:real) | (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               (r:real) /\
                               (sum:(num->bool)->(num->real)->real)
                               (0..(n:num))
                               (\(i:num).
                                    (real_mul:real->real->real)
                                    ((a:num->real) (i:num))
                                    ((real_pow:real->num->real)
                                     (r:real)
                                    (i:num))) =
                               (real_of_num:num->real)0}
                   (\(r:real).
                        (multiplicity:(real->real)->real->num)
                        (\(x:real).
                             (sum:(num->bool)->(num->real)->real)
                             (0..(n:num))
                             (\(i:num).
                                  (real_mul:real->real->real)
                                  ((a:num->real) (i:num))
                                  ((real_pow:real->num->real) (x:real)
                                  (i:num))))
                        (r:real)) +
                   (d:num)) [7]
          proof
            assume (a:num->real) (n:num) = (real_of_num:num->real)0 [8];
            (n:num) = 0
            ==> (?(i:num).
                     (i:num) IN 0..(n:num) /\
                     ~((a:num->real) (i:num) =
                       (real_of_num:num->real)0))
            ==> (?(d:num).
                     (EVEN:num->bool) (d:num) /\
                     (variation:(num->bool)->(num->real)->num)
                     (0..(n:num))
                     (a:num->real) =
                     (nsum:(real->bool)->(real->num)->num)
                     {(r:real) | (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 (r:real) /\
                                 (sum:(num->bool)->(num->real)->real)
                                 (0..(n:num))
                                 (\(i:num).
                                      (real_mul:real->real->real)
                                      ((a:num->real) (i:num))
                                      ((real_pow:real->num->real)
                                       (r:real)
                                      (i:num))) =
                                 (real_of_num:num->real)0}
                     (\(r:real).
                          (multiplicity:(real->real)->real->num)
                          (\(x:real).
                               (sum:(num->bool)->(num->real)->real)
                               (0..(n:num))
                               (\(i:num).
                                    (real_mul:real->real->real)
                                    ((a:num->real) (i:num))
                                    ((real_pow:real->num->real)
                                     (x:real)
                                    (i:num))))
                          (r:real)) +
                     (d:num)) [9]
            proof
              assume (n:num) = 0 [10];
              ~((a:num->real) 0 = (real_of_num:num->real)0)
              ==> (?(d:num).
                       (EVEN:num->bool) (d:num) /\
                       (variation:(num->bool)->(num->real)->num) {0}
                       (a:num->real) =
                       (nsum:(real->bool)->(real->num)->num)
                       {(r:real) | (real_lt:real->real->bool)
                                   ((real_of_num:num->real)0)
                                   (r:real) /\
                                   (sum:(num->bool)->(num->real)->real)
                                   {0}
                                   (\(i:num).
                                        (real_mul:real->real->real)
                                        ((a:num->real) (i:num))
                                        ((real_pow:real->num->real)
                                         (r:real)
                                        (i:num))) =
                                   (real_of_num:num->real)0}
                       (\(r:real).
                            (multiplicity:(real->real)->real->num)
                            (\(x:real).
                                 (sum:(num->bool)->(num->real)->real)
                                 {0}
                                 (\(i:num).
                                      (real_mul:real->real->real)
                                      ((a:num->real) (i:num))
                                      ((real_pow:real->num->real)
                                       (x:real)
                                      (i:num))))
                            (r:real)) +
                       (d:num)) [11]
                by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),5,8,10;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [NUMSEG_SING; IN_SING; UNWIND_THM2]),5,8,10,11;
            ~((n:num) = 0)
            ==> (?(i:num).
                     (i:num) IN 0..(n:num) /\
                     ~((a:num->real) (i:num) =
                       (real_of_num:num->real)0))
            ==> (?(d:num).
                     (EVEN:num->bool) (d:num) /\
                     (variation:(num->bool)->(num->real)->num)
                     (0..(n:num))
                     (a:num->real) =
                     (nsum:(real->bool)->(real->num)->num)
                     {(r:real) | (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 (r:real) /\
                                 (sum:(num->bool)->(num->real)->real)
                                 (0..(n:num))
                                 (\(i:num).
                                      (real_mul:real->real->real)
                                      ((a:num->real) (i:num))
                                      ((real_pow:real->num->real)
                                       (r:real)
                                      (i:num))) =
                                 (real_of_num:num->real)0}
                     (\(r:real).
                          (multiplicity:(real->real)->real->num)
                          (\(x:real).
                               (sum:(num->bool)->(num->real)->real)
                               (0..(n:num))
                               (\(i:num).
                                    (real_mul:real->real->real)
                                    ((a:num->real) (i:num))
                                    ((real_pow:real->num->real)
                                     (x:real)
                                    (i:num))))
                          (r:real)) +
                     (d:num)) [12]
            proof
              assume ~((n:num) = 0) [13];
              (?(i:num).
                   (i:num) IN 0..(n:num) /\
                   ~((a:num->real) (i:num) = (real_of_num:num->real)0))
              ==> (?(d:num).
                       (EVEN:num->bool) (d:num) /\
                       (variation:(num->bool)->(num->real)->num)
                       (0..(n:num))
                       (a:num->real) =
                       (nsum:(real->bool)->(real->num)->num)
                       {(r:real) | (real_lt:real->real->bool)
                                   ((real_of_num:num->real)0)
                                   (r:real) /\
                                   (sum:(num->bool)->(num->real)->real)
                                   (0..(n:num))
                                   (\(i:num).
                                        (real_mul:real->real->real)
                                        ((a:num->real) (i:num))
                                        ((real_pow:real->num->real)
                                         (r:real)
                                        (i:num))) =
                                   (real_of_num:num->real)0}
                       (\(r:real).
                            (multiplicity:(real->real)->real->num)
                            (\(x:real).
                                 (sum:(num->bool)->(num->real)->real)
                                 (0..(n:num))
                                 (\(i:num).
                                      (real_mul:real->real->real)
                                      ((a:num->real) (i:num))
                                      ((real_pow:real->num->real)
                                       (x:real)
                                      (i:num))))
                            (r:real)) +
                       (d:num)) [14]
              proof
                assume ?(i:num).
                           (i:num) IN 0..(n:num) /\
                           ~((a:num->real) (i:num) =
                             (real_of_num:num->real)0) [15];
                (n:num) - 1 < (n:num) [16]
                  by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_ARITH_TAC),8,13,15;
                ?(i:num).
                    (i:num) IN 0..(n:num) - 1 /\
                    ~((a:num->real) (i:num) = (real_of_num:num->real)0) [17]
                  by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC
  [IN_NUMSEG; ARITH_RULE (parse_term "i <= n ==> i <= n - 1 \\/ i = n")]),8,13,15;
                !(d:num).
                    (EVEN:num->bool) (d:num) /\
                    (variation:(num->bool)->(num->real)->num)
                    (0..(n:num) - 1)
                    (a:num->real) =
                    (nsum:(real->bool)->(real->num)->num)
                    {(r:real) | (real_lt:real->real->bool)
                                ((real_of_num:num->real)0)
                                (r:real) /\
                                (sum:(num->bool)->(num->real)->real)
                                (0..(n:num) - 1)
                                (\(i:num).
                                     (real_mul:real->real->real)
                                     ((a:num->real) (i:num))
                                     ((real_pow:real->num->real)
                                      (r:real)
                                     (i:num))) =
                                (real_of_num:num->real)0}
                    (\(r:real).
                         (multiplicity:(real->real)->real->num)
                         (\(x:real).
                              (sum:(num->bool)->(num->real)->real)
                              (0..(n:num) - 1)
                              (\(i:num).
                                   (real_mul:real->real->real)
                                   ((a:num->real) (i:num))
                                   ((real_pow:real->num->real) (x:real)
                                   (i:num))))
                         (r:real)) +
                    (d:num)
                    ==> (EVEN:num->bool) (d:num) /\
                        (variation:(num->bool)->(num->real)->num)
                        (0..(n:num))
                        (a:num->real) =
                        (nsum:(real->bool)->(real->num)->num)
                        {(r:real) | (real_lt:real->real->bool)
                                    ((real_of_num:num->real)0)
                                    (r:real) /\
                                    (sum:(num->bool)->(num->real)->real)
                                    (0..(n:num))
                                    (\(i:num).
                                         (real_mul:real->real->real)
                                         ((a:num->real) (i:num))
                                         ((real_pow:real->num->real)
                                          (r:real)
                                         (i:num))) =
                                    (real_of_num:num->real)0}
                        (\(r:real).
                             (multiplicity:(real->real)->real->num)
                             (\(x:real).
                                  (sum:(num->bool)->(num->real)->real)
                                  (0..(n:num))
                                  (\(i:num).
                                       (real_mul:real->real->real)
                                       ((a:num->real) (i:num))
                                       ((real_pow:real->num->real)
                                        (x:real)
                                       (i:num))))
                             (r:real)) +
                        (d:num) [18]
                proof
                  let d be num;
                  (n:num) - 1 < 0 \/ 0 <= 0 /\ (n:num) - 1 <= (n:num) [19]
                    by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_ARITH_TAC),8,13,15;
                  !(i:num).
                      (0 <= (i:num) /\ (i:num) <= (n:num)) /\
                      ~(0 <= (i:num) /\ (i:num) <= (n:num) - 1)
                      ==> (a:num->real) (i:num) =
                          (real_of_num:num->real)0 [20]
                  proof
                    let i be num;
                    ~(0 <= (i:num) /\ (i:num) <= (n:num) - 1)
                    ==> (i:num) <= (n:num)
                    ==> 0 <= (i:num)
                    ==> (a:num->real) (i:num) =
                        (real_of_num:num->real)0 [21]
                    proof
                      assume ~(0 <= (i:num) /\ (i:num) <= (n:num) - 1) [22];
                      assume (i:num) <= (n:num) [23];
                      assume 0 <= (i:num) [24];
                      (i:num) = (n:num) [25]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),8,13,15,24,23,22;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "i:num = n") (fun th -> ASM_REWRITE_TAC [th])),8,13,15,24,23,22,25;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),8,13,15,21;
                  ((n:num) - 1 < 0 \/ 0 <= 0 /\ (n:num) - 1 <= (n:num)) /\
                  (!(i:num).
                       (0 <= (i:num) /\ (i:num) <= (n:num)) /\
                       ~(0 <= (i:num) /\ (i:num) <= (n:num) - 1)
                       ==> (a:num->real) (i:num) =
                           (real_of_num:num->real)0) [26]
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),8,13,15,19,20;
                  0..(n:num) - 1 SUBSET 0..(n:num) /\
                  (!(i:num).
                       (i:num) IN (0..(n:num)) DIFF (0..(n:num) - 1)
                       ==> (a:num->real) (i:num) =
                           (real_of_num:num->real)0) [27]
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SUBSET_NUMSEG; IN_DIFF; IN_NUMSEG]),8,13,15,26;
                  (variation:(num->bool)->(num->real)->num)
                  (0..(n:num))
                  (a:num->real) =
                  (variation:(num->bool)->(num->real)->num)
                  (0..(n:num) - 1)
                  (a:num->real) [28]
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC VARIATION_SUBSET),8,13,15,27;
                  (EVEN:num->bool) (d:num) /\
                  (variation:(num->bool)->(num->real)->num)
                  (0..(n:num) - 1)
                  (a:num->real) =
                  (nsum:(real->bool)->(real->num)->num)
                  {(r:real) | (real_lt:real->real->bool)
                              ((real_of_num:num->real)0)
                              (r:real) /\
                              (sum:(num->bool)->(num->real)->real)
                              (0..(n:num) - 1)
                              (\(i:num).
                                   (real_mul:real->real->real)
                                   ((a:num->real) (i:num))
                                   ((real_pow:real->num->real) (r:real)
                                   (i:num))) =
                              (real_of_num:num->real)0}
                  (\(r:real).
                       (multiplicity:(real->real)->real->num)
                       (\(x:real).
                            (sum:(num->bool)->(num->real)->real)
                            (0..(n:num) - 1)
                            (\(i:num).
                                 (real_mul:real->real->real)
                                 ((a:num->real) (i:num))
                                 ((real_pow:real->num->real) (x:real)
                                 (i:num))))
                       (r:real)) +
                  (d:num)
                  ==> (variation:(num->bool)->(num->real)->num)
                      (0..(n:num))
                      (a:num->real) =
                      (nsum:(real->bool)->(real->num)->num)
                      {(r:real) | (real_lt:real->real->bool)
                                  ((real_of_num:num->real)0)
                                  (r:real) /\
                                  (sum:(num->bool)->(num->real)->real)
                                  (0..(n:num) - 1)
                                  (\(i:num).
                                       (real_mul:real->real->real)
                                       ((a:num->real) (i:num))
                                       ((real_pow:real->num->real)
                                        (r:real)
                                       (i:num))) =
                                  (real_of_num:num->real)0}
                      (\(x:real).
                           (multiplicity:(real->real)->real->num)
                           (\(x:real).
                                (sum:(num->bool)->(num->real)->real)
                                (0..(n:num) - 1)
                                (\(i:num).
                                     (real_mul:real->real->real)
                                     ((a:num->real) (i:num))
                                     ((real_pow:real->num->real)
                                      (x:real)
                                     (i:num))))
                           (x:real)) +
                      (d:num) [29]
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) ((o) SUBST1_TAC SYM) CONJUNCT2)),8,13,15,28;
                  (EVEN:num->bool) (d:num) /\
                  (variation:(num->bool)->(num->real)->num)
                  (0..(n:num) - 1)
                  (a:num->real) =
                  (nsum:(real->bool)->(real->num)->num)
                  {(r:real) | (real_lt:real->real->bool)
                              ((real_of_num:num->real)0)
                              (r:real) /\
                              (sum:(num->bool)->(num->real)->real)
                              (0..(n:num) - 1)
                              (\(i:num).
                                   (real_mul:real->real->real)
                                   ((a:num->real) (i:num))
                                   ((real_pow:real->num->real) (r:real)
                                   (i:num))) =
                              (real_of_num:num->real)0}
                  (\(r:real).
                       (multiplicity:(real->real)->real->num)
                       (\(x:real).
                            (sum:(num->bool)->(num->real)->real)
                            (0..(n:num) - 1)
                            (\(i:num).
                                 (real_mul:real->real->real)
                                 ((a:num->real) (i:num))
                                 ((real_pow:real->num->real) (x:real)
                                 (i:num))))
                       (r:real)) +
                  (d:num)
                  ==> (variation:(num->bool)->(num->real)->num)
                      (0..(n:num))
                      (a:num->real) =
                      (nsum:(real->bool)->(real->num)->num)
                      {(r:real) | (real_lt:real->real->bool)
                                  ((real_of_num:num->real)0)
                                  (r:real) /\
                                  (real_add:real->real->real)
                                  ((sum:(num->bool)->(num->real)->real)
                                   (0..(n:num) - 1)
                                  (\(i:num).
                                       (real_mul:real->real->real)
                                       ((a:num->real) (i:num))
                                       ((real_pow:real->num->real)
                                        (r:real)
                                       (i:num))))
                                  ((real_mul:real->real->real)
                                   ((real_of_num:num->real)0)
                                  ((real_pow:real->num->real) (r:real)
                                  (n:num))) =
                                  (real_of_num:num->real)0}
                      (\(x:real).
                           (multiplicity:(real->real)->real->num)
                           (\(x:real).
                                (real_add:real->real->real)
                                ((sum:(num->bool)->(num->real)->real)
                                 (0..(n:num) - 1)
                                (\(i:num).
                                     (real_mul:real->real->real)
                                     ((a:num->real) (i:num))
                                     ((real_pow:real->num->real)
                                      (x:real)
                                     (i:num))))
                                ((real_mul:real->real->real)
                                 ((real_of_num:num->real)0)
                                ((real_pow:real->num->real) (x:real)
                                (n:num))))
                           (x:real)) +
                      (d:num) [30]
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_LZERO; REAL_ADD_RID]),8,13,15,29;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [LE_0; LE_1; SUM_CLAUSES_RIGHT]),8,13,15,30;
                (?(d:num).
                     (EVEN:num->bool) (d:num) /\
                     (variation:(num->bool)->(num->real)->num)
                     (0..(n:num) - 1)
                     (a:num->real) =
                     (nsum:(real->bool)->(real->num)->num)
                     {(r:real) | (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 (r:real) /\
                                 (sum:(num->bool)->(num->real)->real)
                                 (0..(n:num) - 1)
                                 (\(i:num).
                                      (real_mul:real->real->real)
                                      ((a:num->real) (i:num))
                                      ((real_pow:real->num->real)
                                       (r:real)
                                      (i:num))) =
                                 (real_of_num:num->real)0}
                     (\(r:real).
                          (multiplicity:(real->real)->real->num)
                          (\(x:real).
                               (sum:(num->bool)->(num->real)->real)
                               (0..(n:num) - 1)
                               (\(i:num).
                                    (real_mul:real->real->real)
                                    ((a:num->real) (i:num))
                                    ((real_pow:real->num->real)
                                     (x:real)
                                    (i:num))))
                          (r:real)) +
                     (d:num))
                ==> (?(d:num).
                         (EVEN:num->bool) (d:num) /\
                         (variation:(num->bool)->(num->real)->num)
                         (0..(n:num))
                         (a:num->real) =
                         (nsum:(real->bool)->(real->num)->num)
                         {(r:real) | (real_lt:real->real->bool)
                                     ((real_of_num:num->real)0)
                                     (r:real) /\
                                     (sum:(num->bool)->(num->real)->real)
                                     (0..(n:num))
                                     (\(i:num).
                                          (real_mul:real->real->real)
                                          ((a:num->real) (i:num))
                                          ((real_pow:real->num->real)
                                           (r:real)
                                          (i:num))) =
                                     (real_of_num:num->real)0}
                         (\(r:real).
                              (multiplicity:(real->real)->real->num)
                              (\(x:real).
                                   (sum:(num->bool)->(num->real)->real)
                                   (0..(n:num))
                                   (\(i:num).
                                        (real_mul:real->real->real)
                                        ((a:num->real) (i:num))
                                        ((real_pow:real->num->real)
                                         (x:real)
                                        (i:num))))
                              (r:real)) +
                         (d:num)) [31]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),8,13,15,18;
                ((?(i:num).
                      (i:num) IN 0..(n:num) - 1 /\
                      ~((a:num->real) (i:num) =
                        (real_of_num:num->real)0))
                 ==> (?(d:num).
                          (EVEN:num->bool) (d:num) /\
                          (variation:(num->bool)->(num->real)->num)
                          (0..(n:num) - 1)
                          (a:num->real) =
                          (nsum:(real->bool)->(real->num)->num)
                          {(r:real) | (real_lt:real->real->bool)
                                      ((real_of_num:num->real)0)
                                      (r:real) /\
                                      (sum:(num->bool)->(num->real)->real)
                                      (0..(n:num) - 1)
                                      (\(i:num).
                                           (real_mul:real->real->real)
                                           ((a:num->real) (i:num))
                                           ((real_pow:real->num->real)
                                            (r:real)
                                           (i:num))) =
                                      (real_of_num:num->real)0}
                          (\(r:real).
                               (multiplicity:(real->real)->real->num)
                               (\(x:real).
                                    (sum:(num->bool)->(num->real)->real)
                                    (0..(n:num) - 1)
                                    (\(i:num).
                                         (real_mul:real->real->real)
                                         ((a:num->real) (i:num))
                                         ((real_pow:real->num->real)
                                          (x:real)
                                         (i:num))))
                               (r:real)) +
                          (d:num)))
                ==> (?(d:num).
                         (EVEN:num->bool) (d:num) /\
                         (variation:(num->bool)->(num->real)->num)
                         (0..(n:num))
                         (a:num->real) =
                         (nsum:(real->bool)->(real->num)->num)
                         {(r:real) | (real_lt:real->real->bool)
                                     ((real_of_num:num->real)0)
                                     (r:real) /\
                                     (sum:(num->bool)->(num->real)->real)
                                     (0..(n:num))
                                     (\(i:num).
                                          (real_mul:real->real->real)
                                          ((a:num->real) (i:num))
                                          ((real_pow:real->num->real)
                                           (r:real)
                                          (i:num))) =
                                     (real_of_num:num->real)0}
                         (\(r:real).
                              (multiplicity:(real->real)->real->num)
                              (\(x:real).
                                   (sum:(num->bool)->(num->real)->real)
                                   (0..(n:num))
                                   (\(i:num).
                                        (real_mul:real->real->real)
                                        ((a:num->real) (i:num))
                                        ((real_pow:real->num->real)
                                         (x:real)
                                        (i:num))))
                              (r:real)) +
                         (d:num)) [32]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ANTS_TAC),8,13,15,17,31;
                (!(a:num->real).
                     (?(i:num).
                          (i:num) IN 0..(n:num) - 1 /\
                          ~((a:num->real) (i:num) =
                            (real_of_num:num->real)0))
                     ==> (?(d:num).
                              (EVEN:num->bool) (d:num) /\
                              (variation:(num->bool)->(num->real)->num)
                              (0..(n:num) - 1)
                              (a:num->real) =
                              (nsum:(real->bool)->(real->num)->num)
                              {(r:real) | (real_lt:real->real->bool)
                                          ((real_of_num:num->real)0)
                                          (r:real) /\
                                          (sum:(num->bool)->(num->real)->real)
                                          (0..(n:num) - 1)
                                          (\(i:num).
                                               (real_mul:real->real->real)
                                               ((a:num->real) (i:num))
                                               ((real_pow:real->num->real)
                                                (r:real)
                                               (i:num))) =
                                          (real_of_num:num->real)0}
                              (\(r:real).
                                   (multiplicity:(real->real)->real->num)
                                   (\(x:real).
                                        (sum:(num->bool)->(num->real)->real)
                                        (0..(n:num) - 1)
                                        (\(i:num).
                                             (real_mul:real->real->real)
                                             ((a:num->real) (i:num))
                                             ((real_pow:real->num->real)
                                              (x:real)
                                             (i:num))))
                                   (r:real)) +
                              (d:num)))
                ==> (?(d:num).
                         (EVEN:num->bool) (d:num) /\
                         (variation:(num->bool)->(num->real)->num)
                         (0..(n:num))
                         (a:num->real) =
                         (nsum:(real->bool)->(real->num)->num)
                         {(r:real) | (real_lt:real->real->bool)
                                     ((real_of_num:num->real)0)
                                     (r:real) /\
                                     (sum:(num->bool)->(num->real)->real)
                                     (0..(n:num))
                                     (\(i:num).
                                          (real_mul:real->real->real)
                                          ((a:num->real) (i:num))
                                          ((real_pow:real->num->real)
                                           (r:real)
                                          (i:num))) =
                                     (real_of_num:num->real)0}
                         (\(r:real).
                              (multiplicity:(real->real)->real->num)
                              (\(x:real).
                                   (sum:(num->bool)->(num->real)->real)
                                   (0..(n:num))
                                   (\(i:num).
                                        (real_mul:real->real->real)
                                        ((a:num->real) (i:num))
                                        ((real_pow:real->num->real)
                                         (x:real)
                                        (i:num))))
                              (r:real)) +
                         (d:num)) [33]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "a:num->real")))),8,13,15,32;
                ((n:num) - 1 < (n:num)
                 ==> (!(a:num->real).
                          (?(i:num).
                               (i:num) IN 0..(n:num) - 1 /\
                               ~((a:num->real) (i:num) =
                                 (real_of_num:num->real)0))
                          ==> (?(d:num).
                                   (EVEN:num->bool) (d:num) /\
                                   (variation:(num->bool)->(num->real)->num)
                                   (0..(n:num) - 1)
                                   (a:num->real) =
                                   (nsum:(real->bool)->(real->num)->num)
                                   {(r:real) | (real_lt:real->real->bool)
                                               ((real_of_num:num->real)0)
                                               (r:real) /\
                                               (sum:(num->bool)->(num->real)->real)
                                               (0..(n:num) - 1)
                                               (\(i:num).
                                                    (real_mul:real->real->real)
                                                    ((a:num->real)
                                                    (i:num))
                                                    ((real_pow:real->num->real)
                                                     (r:real)
                                                    (i:num))) =
                                               (real_of_num:num->real)0}
                                   (\(r:real).
                                        (multiplicity:(real->real)->real->num)
                                        (\(x:real).
                                             (sum:(num->bool)->(num->real)->real)
                                             (0..(n:num) - 1)
                                             (\(i:num).
                                                  (real_mul:real->real->real)
                                                  ((a:num->real)
                                                  (i:num))
                                                  ((real_pow:real->num->real)
                                                   (x:real)
                                                  (i:num))))
                                        (r:real)) +
                                   (d:num))))
                ==> (?(d:num).
                         (EVEN:num->bool) (d:num) /\
                         (variation:(num->bool)->(num->real)->num)
                         (0..(n:num))
                         (a:num->real) =
                         (nsum:(real->bool)->(real->num)->num)
                         {(r:real) | (real_lt:real->real->bool)
                                     ((real_of_num:num->real)0)
                                     (r:real) /\
                                     (sum:(num->bool)->(num->real)->real)
                                     (0..(n:num))
                                     (\(i:num).
                                          (real_mul:real->real->real)
                                          ((a:num->real) (i:num))
                                          ((real_pow:real->num->real)
                                           (r:real)
                                          (i:num))) =
                                     (real_of_num:num->real)0}
                         (\(r:real).
                              (multiplicity:(real->real)->real->num)
                              (\(x:real).
                                   (sum:(num->bool)->(num->real)->real)
                                   (0..(n:num))
                                   (\(i:num).
                                        (real_mul:real->real->real)
                                        ((a:num->real) (i:num))
                                        ((real_pow:real->num->real)
                                         (x:real)
                                        (i:num))))
                              (r:real)) +
                         (d:num)) [34]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ANTS_TAC),8,13,15,16,33;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "n - 1")))),5,8,13,15,34;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),5,8,13,14;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "n = 0")),5,8,9,12;
          ~((a:num->real) (n:num) = (real_of_num:num->real)0)
          ==> (?(i:num).
                   (i:num) IN 0..(n:num) /\
                   ~((a:num->real) (i:num) = (real_of_num:num->real)0))
          ==> (?(d:num).
                   (EVEN:num->bool) (d:num) /\
                   (variation:(num->bool)->(num->real)->num)
                   (0..(n:num))
                   (a:num->real) =
                   (nsum:(real->bool)->(real->num)->num)
                   {(r:real) | (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               (r:real) /\
                               (sum:(num->bool)->(num->real)->real)
                               (0..(n:num))
                               (\(i:num).
                                    (real_mul:real->real->real)
                                    ((a:num->real) (i:num))
                                    ((real_pow:real->num->real)
                                     (r:real)
                                    (i:num))) =
                               (real_of_num:num->real)0}
                   (\(r:real).
                        (multiplicity:(real->real)->real->num)
                        (\(x:real).
                             (sum:(num->bool)->(num->real)->real)
                             (0..(n:num))
                             (\(i:num).
                                  (real_mul:real->real->real)
                                  ((a:num->real) (i:num))
                                  ((real_pow:real->num->real) (x:real)
                                  (i:num))))
                        (r:real)) +
                   (d:num)) [35]
          proof
            assume ~((a:num->real) (n:num) = (real_of_num:num->real)0) [36];
            {(r:real) | (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        (r:real) /\
                        (sum:(num->bool)->(num->real)->real)
                        (0..(n:num))
                        (\(i:num).
                             (real_mul:real->real->real)
                             ((a:num->real) (i:num))
                             ((real_pow:real->num->real) (r:real)
                             (i:num))) =
                        (real_of_num:num->real)0} =
            {}
            ==> (?(d:num).
                     (EVEN:num->bool) (d:num) /\
                     (variation:(num->bool)->(num->real)->num)
                     (0..(n:num))
                     (a:num->real) =
                     (nsum:(real->bool)->(real->num)->num)
                     {(r:real) | (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 (r:real) /\
                                 (sum:(num->bool)->(num->real)->real)
                                 (0..(n:num))
                                 (\(i:num).
                                      (real_mul:real->real->real)
                                      ((a:num->real) (i:num))
                                      ((real_pow:real->num->real)
                                       (r:real)
                                      (i:num))) =
                                 (real_of_num:num->real)0}
                     (\(r:real).
                          (multiplicity:(real->real)->real->num)
                          (\(x:real).
                               (sum:(num->bool)->(num->real)->real)
                               (0..(n:num))
                               (\(i:num).
                                    (real_mul:real->real->real)
                                    ((a:num->real) (i:num))
                                    ((real_pow:real->num->real)
                                     (x:real)
                                    (i:num))))
                          (r:real)) +
                     (d:num)) [37]
            proof
              assume {(r:real) | (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 (r:real) /\
                                 (sum:(num->bool)->(num->real)->real)
                                 (0..(n:num))
                                 (\(i:num).
                                      (real_mul:real->real->real)
                                      ((a:num->real) (i:num))
                                      ((real_pow:real->num->real)
                                       (r:real)
                                      (i:num))) =
                                 (real_of_num:num->real)0} =
                     {} [38];
              (?(x:real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (x:real) /\
                   (sum:(num->bool)->(num->real)->real) (0..(n:num))
                   (\(i:num).
                        (real_mul:real->real->real)
                        ((a:num->real) (i:num))
                        ((real_pow:real->num->real) (x:real) (i:num))) =
                   (real_of_num:num->real)0)
              ==> (F:bool) [39]
                by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM SET_TAC []),5,36,38;
              ~(ODD:num->bool)
               ((variation:(num->bool)->(num->real)->num) (0..(n:num))
               (a:num->real)) [40]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP ODD_VARIATION_POSITIVE_ROOT))),5,36,38,39;
              (EVEN:num->bool)
              ((variation:(num->bool)->(num->real)->num) (0..(n:num))
              (a:num->real)) [41]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM NOT_ODD]),5,36,38,40;
              ?(d:num).
                  (variation:(num->bool)->(num->real)->num)
                  (0..(n:num))
                  (a:num->real) =
                  (d:num) /\
                  (EVEN:num->bool) (d:num) [42]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [UNWIND_THM1]),5,36,38,41;
              ?(d:num).
                  (EVEN:num->bool) (d:num) /\
                  (variation:(num->bool)->(num->real)->num)
                  (0..(n:num))
                  (a:num->real) =
                  (d:num) [43]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [CONJ_SYM]),5,36,38,42;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [NSUM_CLAUSES; ADD_CLAUSES]),5,36,38,43;
            ~({(r:real) | (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          (r:real) /\
                          (sum:(num->bool)->(num->real)->real)
                          (0..(n:num))
                          (\(i:num).
                               (real_mul:real->real->real)
                               ((a:num->real) (i:num))
                               ((real_pow:real->num->real) (r:real)
                               (i:num))) =
                          (real_of_num:num->real)0} =
              {})
            ==> (?(d:num).
                     (EVEN:num->bool) (d:num) /\
                     (variation:(num->bool)->(num->real)->num)
                     (0..(n:num))
                     (a:num->real) =
                     (nsum:(real->bool)->(real->num)->num)
                     {(r:real) | (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 (r:real) /\
                                 (sum:(num->bool)->(num->real)->real)
                                 (0..(n:num))
                                 (\(i:num).
                                      (real_mul:real->real->real)
                                      ((a:num->real) (i:num))
                                      ((real_pow:real->num->real)
                                       (r:real)
                                      (i:num))) =
                                 (real_of_num:num->real)0}
                     (\(r:real).
                          (multiplicity:(real->real)->real->num)
                          (\(x:real).
                               (sum:(num->bool)->(num->real)->real)
                               (0..(n:num))
                               (\(i:num).
                                    (real_mul:real->real->real)
                                    ((a:num->real) (i:num))
                                    ((real_pow:real->num->real)
                                     (x:real)
                                    (i:num))))
                          (r:real)) +
                     (d:num)) [44]
            proof
              assume ~({(r:real) | (real_lt:real->real->bool)
                                   ((real_of_num:num->real)0)
                                   (r:real) /\
                                   (sum:(num->bool)->(num->real)->real)
                                   (0..(n:num))
                                   (\(i:num).
                                        (real_mul:real->real->real)
                                        ((a:num->real) (i:num))
                                        ((real_pow:real->num->real)
                                         (r:real)
                                        (i:num))) =
                                   (real_of_num:num->real)0} =
                       {}) [45];
              !(r:real).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  (r:real) /\
                  (sum:(num->bool)->(num->real)->real) (0..(n:num))
                  (\(i:num).
                       (real_mul:real->real->real)
                       ((a:num->real) (i:num))
                       ((real_pow:real->num->real) (r:real) (i:num))) =
                  (real_of_num:num->real)0
                  ==> (?(d:num).
                           (EVEN:num->bool) (d:num) /\
                           (variation:(num->bool)->(num->real)->num)
                           (0..(n:num))
                           (a:num->real) =
                           (nsum:(real->bool)->(real->num)->num)
                           {(r:real) | (real_lt:real->real->bool)
                                       ((real_of_num:num->real)0)
                                       (r:real) /\
                                       (sum:(num->bool)->(num->real)->real)
                                       (0..(n:num))
                                       (\(i:num).
                                            (real_mul:real->real->real)
                                            ((a:num->real) (i:num))
                                            ((real_pow:real->num->real)
                                             (r:real)
                                            (i:num))) =
                                       (real_of_num:num->real)0}
                           (\(r:real).
                                (multiplicity:(real->real)->real->num)
                                (\(x:real).
                                     (sum:(num->bool)->(num->real)->real)
                                     (0..(n:num))
                                     (\(i:num).
                                          (real_mul:real->real->real)
                                          ((a:num->real) (i:num))
                                          ((real_pow:real->num->real)
                                           (x:real)
                                          (i:num))))
                                (r:real)) +
                           (d:num)) [46]
              proof
                let r be real;
                (sum:(num->bool)->(num->real)->real) (0..(n:num))
                (\(i:num).
                     (real_mul:real->real->real)
                     ((a:num->real) (i:num))
                     ((real_pow:real->num->real) (r:real) (i:num))) =
                (real_of_num:num->real)0
                ==> (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    (r:real)
                ==> (?(d:num).
                         (EVEN:num->bool) (d:num) /\
                         (variation:(num->bool)->(num->real)->num)
                         (0..(n:num))
                         (a:num->real) =
                         (nsum:(real->bool)->(real->num)->num)
                         {(r:real) | (real_lt:real->real->bool)
                                     ((real_of_num:num->real)0)
                                     (r:real) /\
                                     (sum:(num->bool)->(num->real)->real)
                                     (0..(n:num))
                                     (\(i:num).
                                          (real_mul:real->real->real)
                                          ((a:num->real) (i:num))
                                          ((real_pow:real->num->real)
                                           (r:real)
                                          (i:num))) =
                                     (real_of_num:num->real)0}
                         (\(r:real).
                              (multiplicity:(real->real)->real->num)
                              (\(x:real).
                                   (sum:(num->bool)->(num->real)->real)
                                   (0..(n:num))
                                   (\(i:num).
                                        (real_mul:real->real->real)
                                        ((a:num->real) (i:num))
                                        ((real_pow:real->num->real)
                                         (x:real)
                                        (i:num))))
                              (r:real)) +
                         (d:num)) [47]
                proof
                  assume (sum:(num->bool)->(num->real)->real)
                         (0..(n:num))
                         (\(i:num).
                              (real_mul:real->real->real)
                              ((a:num->real) (i:num))
                              ((real_pow:real->num->real) (r:real)
                              (i:num))) =
                         (real_of_num:num->real)0 [48];
                  assume (real_lt:real->real->bool)
                         ((real_of_num:num->real)0)
                         (r:real) [49];
                  !(m:num) (b:num->real).
                      (m:num) < (n:num) /\
                      ~((b:num->real) (m:num) =
                        (real_of_num:num->real)0) /\
                      (!(x:real).
                           (sum:(num->bool)->(num->real)->real)
                           (0..(n:num))
                           (\(i:num).
                                (real_mul:real->real->real)
                                ((a:num->real) (i:num))
                                ((real_pow:real->num->real) (x:real)
                                (i:num))) =
                           (real_mul:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_sub:real->real->real) (x:real)
                            (r:real))
                           ((multiplicity:(real->real)->real->num)
                            (\(x:real).
                                 (sum:(num->bool)->(num->real)->real)
                                 (0..(n:num))
                                 (\(i:num).
                                      (real_mul:real->real->real)
                                      ((a:num->real) (i:num))
                                      ((real_pow:real->num->real)
                                       (x:real)
                                      (i:num))))
                           (r:real)))
                           ((sum:(num->bool)->(num->real)->real)
                            (0..(m:num))
                           (\(i:num).
                                (real_mul:real->real->real)
                                ((b:num->real) (i:num))
                                ((real_pow:real->num->real) (x:real)
                                (i:num))))) /\
                      ~((sum:(num->bool)->(num->real)->real)
                        (0..(m:num))
                        (\(j:num).
                             (real_mul:real->real->real)
                             ((b:num->real) (j:num))
                             ((real_pow:real->num->real) (r:real)
                             (j:num))) =
                        (real_of_num:num->real)0) /\
                      (?(d:num).
                           (EVEN:num->bool) (d:num) /\
                           (variation:(num->bool)->(num->real)->num)
                           (0..(n:num))
                           (a:num->real) =
                           (variation:(num->bool)->(num->real)->num)
                           (0..(m:num))
                           (b:num->real) +
                           (multiplicity:(real->real)->real->num)
                           (\(x:real).
                                (sum:(num->bool)->(num->real)->real)
                                (0..(n:num))
                                (\(i:num).
                                     (real_mul:real->real->real)
                                     ((a:num->real) (i:num))
                                     ((real_pow:real->num->real)
                                      (x:real)
                                     (i:num))))
                           (r:real) +
                           (d:num))
                      ==> (?(d:num).
                               (EVEN:num->bool) (d:num) /\
                               (variation:(num->bool)->(num->real)->num)
                               (0..(n:num))
                               (a:num->real) =
                               (nsum:(real->bool)->(real->num)->num)
                               {(r:real) | (real_lt:real->real->bool)
                                           ((real_of_num:num->real)0)
                                           (r:real) /\
                                           (sum:(num->bool)->(num->real)->real)
                                           (0..(n:num))
                                           (\(i:num).
                                                (real_mul:real->real->real)
                                                ((a:num->real) (i:num))
                                                ((real_pow:real->num->real)
                                                 (r:real)
                                                (i:num))) =
                                           (real_of_num:num->real)0}
                               (\(r:real).
                                    (multiplicity:(real->real)->real->num)
                                    (\(x:real).
                                         (sum:(num->bool)->(num->real)->real)
                                         (0..(n:num))
                                         (\(i:num).
                                              (real_mul:real->real->real)
                                              ((a:num->real) (i:num))
                                              ((real_pow:real->num->real)
                                               (x:real)
                                              (i:num))))
                                    (r:real)) +
                               (d:num)) [50]
                  proof
                    let m be num;
                    let b be num->real;
                    (?(d:num).
                         (EVEN:num->bool) (d:num) /\
                         (variation:(num->bool)->(num->real)->num)
                         (0..(n:num))
                         (a:num->real) =
                         (variation:(num->bool)->(num->real)->num)
                         (0..(m:num))
                         (b:num->real) +
                         (multiplicity:(real->real)->real->num)
                         (\(x:real).
                              (sum:(num->bool)->(num->real)->real)
                              (0..(n:num))
                              (\(i:num).
                                   (real_mul:real->real->real)
                                   ((a:num->real) (i:num))
                                   ((real_pow:real->num->real) (x:real)
                                   (i:num))))
                         (r:real) +
                         (d:num))
                    ==> ~((sum:(num->bool)->(num->real)->real)
                          (0..(m:num))
                          (\(j:num).
                               (real_mul:real->real->real)
                               ((b:num->real) (j:num))
                               ((real_pow:real->num->real) (r:real)
                               (j:num))) =
                          (real_of_num:num->real)0)
                    ==> (!(x:real).
                             (sum:(num->bool)->(num->real)->real)
                             (0..(n:num))
                             (\(i:num).
                                  (real_mul:real->real->real)
                                  ((a:num->real) (i:num))
                                  ((real_pow:real->num->real) (x:real)
                                  (i:num))) =
                             (real_mul:real->real->real)
                             ((real_pow:real->num->real)
                              ((real_sub:real->real->real) (x:real)
                              (r:real))
                             ((multiplicity:(real->real)->real->num)
                              (\(x:real).
                                   (sum:(num->bool)->(num->real)->real)
                                   (0..(n:num))
                                   (\(i:num).
                                        (real_mul:real->real->real)
                                        ((a:num->real) (i:num))
                                        ((real_pow:real->num->real)
                                         (x:real)
                                        (i:num))))
                             (r:real)))
                             ((sum:(num->bool)->(num->real)->real)
                              (0..(m:num))
                             (\(i:num).
                                  (real_mul:real->real->real)
                                  ((b:num->real) (i:num))
                                  ((real_pow:real->num->real) (x:real)
                                  (i:num)))))
                    ==> ~((b:num->real) (m:num) =
                          (real_of_num:num->real)0)
                    ==> (m:num) < (n:num)
                    ==> (?(d:num).
                             (EVEN:num->bool) (d:num) /\
                             (variation:(num->bool)->(num->real)->num)
                             (0..(n:num))
                             (a:num->real) =
                             (nsum:(real->bool)->(real->num)->num)
                             {(r:real) | (real_lt:real->real->bool)
                                         ((real_of_num:num->real)0)
                                         (r:real) /\
                                         (sum:(num->bool)->(num->real)->real)
                                         (0..(n:num))
                                         (\(i:num).
                                              (real_mul:real->real->real)
                                              ((a:num->real) (i:num))
                                              ((real_pow:real->num->real)
                                               (r:real)
                                              (i:num))) =
                                         (real_of_num:num->real)0}
                             (\(r:real).
                                  (multiplicity:(real->real)->real->num)
                                  (\(x:real).
                                       (sum:(num->bool)->(num->real)->real)
                                       (0..(n:num))
                                       (\(i:num).
                                            (real_mul:real->real->real)
                                            ((a:num->real) (i:num))
                                            ((real_pow:real->num->real)
                                             (x:real)
                                            (i:num))))
                                  (r:real)) +
                             (d:num)) [51]
                    proof
                      assume ?(d:num).
                                 (EVEN:num->bool) (d:num) /\
                                 (variation:(num->bool)->(num->real)->num)
                                 (0..(n:num))
                                 (a:num->real) =
                                 (variation:(num->bool)->(num->real)->num)
                                 (0..(m:num))
                                 (b:num->real) +
                                 (multiplicity:(real->real)->real->num)
                                 (\(x:real).
                                      (sum:(num->bool)->(num->real)->real)
                                      (0..(n:num))
                                      (\(i:num).
                                           (real_mul:real->real->real)
                                           ((a:num->real) (i:num))
                                           ((real_pow:real->num->real)
                                            (x:real)
                                           (i:num))))
                                 (r:real) +
                                 (d:num) [52];
                      assume ~((sum:(num->bool)->(num->real)->real)
                               (0..(m:num))
                               (\(j:num).
                                    (real_mul:real->real->real)
                                    ((b:num->real) (j:num))
                                    ((real_pow:real->num->real)
                                     (r:real)
                                    (j:num))) =
                               (real_of_num:num->real)0) [53];
                      assume !(x:real).
                                 (sum:(num->bool)->(num->real)->real)
                                 (0..(n:num))
                                 (\(i:num).
                                      (real_mul:real->real->real)
                                      ((a:num->real) (i:num))
                                      ((real_pow:real->num->real)
                                       (x:real)
                                      (i:num))) =
                                 (real_mul:real->real->real)
                                 ((real_pow:real->num->real)
                                  ((real_sub:real->real->real) (x:real)
                                  (r:real))
                                 ((multiplicity:(real->real)->real->num)
                                  (\(x:real).
                                       (sum:(num->bool)->(num->real)->real)
                                       (0..(n:num))
                                       (\(i:num).
                                            (real_mul:real->real->real)
                                            ((a:num->real) (i:num))
                                            ((real_pow:real->num->real)
                                             (x:real)
                                            (i:num))))
                                 (r:real)))
                                 ((sum:(num->bool)->(num->real)->real)
                                  (0..(m:num))
                                 (\(i:num).
                                      (real_mul:real->real->real)
                                      ((b:num->real) (i:num))
                                      ((real_pow:real->num->real)
                                       (x:real)
                                      (i:num)))) [54];
                      assume ~((b:num->real) (m:num) =
                               (real_of_num:num->real)0) [55];
                      assume (m:num) < (n:num) [56];
                      (m:num) IN 0..(m:num) /\
                      ~((b:num->real) (m:num) =
                        (real_of_num:num->real)0) [57]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [IN_NUMSEG; LE_REFL; LE_0]),36,49,48,56,55,54,53,52;
                      ?(i:num).
                          (i:num) IN 0..(m:num) /\
                          ~((b:num->real) (i:num) =
                            (real_of_num:num->real)0) [58]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "m:num")),36,49,48,56,55,54,53,52,57;
                      !(d1:num).
                          (EVEN:num->bool) (d1:num)
                          ==> (?(d:num).
                                   (EVEN:num->bool) (d:num) /\
                                   (variation:(num->bool)->(num->real)->num)
                                   (0..(n:num))
                                   (a:num->real) =
                                   ((nsum:(real->bool)->(real->num)->num)
                                    {(r:real) | (real_lt:real->real->bool)
                                                ((real_of_num:num->real)0)
                                                (r:real) /\
                                                (sum:(num->bool)->(num->real)->real)
                                                (0..(m:num))
                                                (\(i:num).
                                                     (real_mul:real->real->real)
                                                     ((b:num->real)
                                                     (i:num))
                                                     ((real_pow:real->num->real)
                                                      (r:real)
                                                     (i:num))) =
                                                (real_of_num:num->real)0}
                                    (\(r:real).
                                         (multiplicity:(real->real)->real->num)
                                         (\(x:real).
                                              (sum:(num->bool)->(num->real)->real)
                                              (0..(m:num))
                                              (\(i:num).
                                                   (real_mul:real->real->real)
                                                   ((b:num->real)
                                                   (i:num))
                                                   ((real_pow:real->num->real)
                                                    (x:real)
                                                   (i:num))))
                                         (r:real)) +
                                    (d1:num)) +
                                   (multiplicity:(real->real)->real->num)
                                   (\(x:real).
                                        (sum:(num->bool)->(num->real)->real)
                                        (0..(n:num))
                                        (\(i:num).
                                             (real_mul:real->real->real)
                                             ((a:num->real) (i:num))
                                             ((real_pow:real->num->real)
                                              (x:real)
                                             (i:num))))
                                   (r:real) +
                                   (d:num))
                          ==> (?(d:num).
                                   (EVEN:num->bool) (d:num) /\
                                   (variation:(num->bool)->(num->real)->num)
                                   (0..(n:num))
                                   (a:num->real) =
                                   (nsum:(real->bool)->(real->num)->num)
                                   {(r:real) | (real_lt:real->real->bool)
                                               ((real_of_num:num->real)0)
                                               (r:real) /\
                                               (sum:(num->bool)->(num->real)->real)
                                               (0..(n:num))
                                               (\(i:num).
                                                    (real_mul:real->real->real)
                                                    ((a:num->real)
                                                    (i:num))
                                                    ((real_pow:real->num->real)
                                                     (r:real)
                                                    (i:num))) =
                                               (real_of_num:num->real)0}
                                   (\(r:real).
                                        (multiplicity:(real->real)->real->num)
                                        (\(x:real).
                                             (sum:(num->bool)->(num->real)->real)
                                             (0..(n:num))
                                             (\(i:num).
                                                  (real_mul:real->real->real)
                                                  ((a:num->real)
                                                  (i:num))
                                                  ((real_pow:real->num->real)
                                                   (x:real)
                                                  (i:num))))
                                        (r:real)) +
                                   (d:num)) [59]
                      proof
                        let d1 be num;
                        assume (EVEN:num->bool) (d1:num) [60];
                        assume ?(d:num).
                                   (EVEN:num->bool) (d:num) /\
                                   (variation:(num->bool)->(num->real)->num)
                                   (0..(n:num))
                                   (a:num->real) =
                                   ((nsum:(real->bool)->(real->num)->num)
                                    {(r:real) | (real_lt:real->real->bool)
                                                ((real_of_num:num->real)0)
                                                (r:real) /\
                                                (sum:(num->bool)->(num->real)->real)
                                                (0..(m:num))
                                                (\(i:num).
                                                     (real_mul:real->real->real)
                                                     ((b:num->real)
                                                     (i:num))
                                                     ((real_pow:real->num->real)
                                                      (r:real)
                                                     (i:num))) =
                                                (real_of_num:num->real)0}
                                    (\(r:real).
                                         (multiplicity:(real->real)->real->num)
                                         (\(x:real).
                                              (sum:(num->bool)->(num->real)->real)
                                              (0..(m:num))
                                              (\(i:num).
                                                   (real_mul:real->real->real)
                                                   ((b:num->real)
                                                   (i:num))
                                                   ((real_pow:real->num->real)
                                                    (x:real)
                                                   (i:num))))
                                         (r:real)) +
                                    (d1:num)) +
                                   (multiplicity:(real->real)->real->num)
                                   (\(x:real).
                                        (sum:(num->bool)->(num->real)->real)
                                        (0..(n:num))
                                        (\(i:num).
                                             (real_mul:real->real->real)
                                             ((a:num->real) (i:num))
                                             ((real_pow:real->num->real)
                                              (x:real)
                                             (i:num))))
                                   (r:real) +
                                   (d:num) [61];
                        !(d2:num).
                            (EVEN:num->bool) (d2:num)
                            ==> (?(d:num).
                                     (EVEN:num->bool) (d:num) /\
                                     ((nsum:(real->bool)->(real->num)->num)
                                      {(r:real) | (real_lt:real->real->bool)
                                                  ((real_of_num:num->real)0)
                                                  (r:real) /\
                                                  (sum:(num->bool)->(num->real)->real)
                                                  (0..(m:num))
                                                  (\(i:num).
                                                       (real_mul:real->real->real)
                                                       ((b:num->real)
                                                       (i:num))
                                                       ((real_pow:real->num->real)
                                                        (r:real)
                                                       (i:num))) =
                                                  (real_of_num:num->real)0}
                                      (\(r:real).
                                           (multiplicity:(real->real)->real->num)
                                           (\(x:real).
                                                (sum:(num->bool)->(num->real)->real)
                                                (0..(m:num))
                                                (\(i:num).
                                                     (real_mul:real->real->real)
                                                     ((b:num->real)
                                                     (i:num))
                                                     ((real_pow:real->num->real)
                                                      (x:real)
                                                     (i:num))))
                                           (r:real)) +
                                      (d1:num)) +
                                     (multiplicity:(real->real)->real->num)
                                     (\(x:real).
                                          (sum:(num->bool)->(num->real)->real)
                                          (0..(n:num))
                                          (\(i:num).
                                               (real_mul:real->real->real)
                                               ((a:num->real) (i:num))
                                               ((real_pow:real->num->real)
                                                (x:real)
                                               (i:num))))
                                     (r:real) +
                                     (d2:num) =
                                     (nsum:(real->bool)->(real->num)->num)
                                     {(r:real) | (real_lt:real->real->bool)
                                                 ((real_of_num:num->real)0)
                                                 (r:real) /\
                                                 (sum:(num->bool)->(num->real)->real)
                                                 (0..(n:num))
                                                 (\(i:num).
                                                      (real_mul:real->real->real)
                                                      ((a:num->real)
                                                      (i:num))
                                                      ((real_pow:real->num->real)
                                                       (r:real)
                                                      (i:num))) =
                                                 (real_of_num:num->real)0}
                                     (\(r:real).
                                          (multiplicity:(real->real)->real->num)
                                          (\(x:real).
                                               (sum:(num->bool)->(num->real)->real)
                                               (0..(n:num))
                                               (\(i:num).
                                                    (real_mul:real->real->real)
                                                    ((a:num->real)
                                                    (i:num))
                                                    ((real_pow:real->num->real)
                                                     (x:real)
                                                    (i:num))))
                                          (r:real)) +
                                     (d:num)) [62]
                        proof
                          let d2 be num;
                          assume (EVEN:num->bool) (d2:num) [63];
                          (EVEN:num->bool) ((d1:num) + (d2:num)) [64]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [EVEN_ADD]),36,49,48,56,55,54,53,60,63;
                          (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          (r:real) /\
                          (sum:(num->bool)->(num->real)->real)
                          (0..(n:num))
                          (\(i:num).
                               (real_mul:real->real->real)
                               ((a:num->real) (i:num))
                               ((real_pow:real->num->real) (r:real)
                               (i:num))) =
                          (real_of_num:num->real)0 [65]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),36,49,48,56,55,54,53,60,63;
                          (r:real) IN
                          {(r:real) | (real_lt:real->real->bool)
                                      ((real_of_num:num->real)0)
                                      (r:real) /\
                                      (sum:(num->bool)->(num->real)->real)
                                      (0..(n:num))
                                      (\(i:num).
                                           (real_mul:real->real->real)
                                           ((a:num->real) (i:num))
                                           ((real_pow:real->num->real)
                                            (r:real)
                                           (i:num))) =
                                      (real_of_num:num->real)0} [66]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),36,49,48,56,55,54,53,60,63,65;
                          !(s:real).
                              (((real_lt:real->real->bool)
                                ((real_of_num:num->real)0)
                                (s:real) /\
                                ((s:real) = (r:real) /\
                                 ~((multiplicity:(real->real)->real->num)
                                   (\(x:real).
                                        (sum:(num->bool)->(num->real)->real)
                                        (0..(n:num))
                                        (\(i:num).
                                             (real_mul:real->real->real)
                                             ((a:num->real) (i:num))
                                             ((real_pow:real->num->real)
                                              (x:real)
                                             (i:num))))
                                   (r:real) =
                                   0) \/
                                 (sum:(num->bool)->(num->real)->real)
                                 (0..(m:num))
                                 (\(i:num).
                                      (real_mul:real->real->real)
                                      ((b:num->real) (i:num))
                                      ((real_pow:real->num->real)
                                       (s:real)
                                      (i:num))) =
                                 (real_of_num:num->real)0)) /\
                               ~((s:real) = (r:real))) =
                              ((real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               (s:real) /\
                               (sum:(num->bool)->(num->real)->real)
                               (0..(m:num))
                               (\(i:num).
                                    (real_mul:real->real->real)
                                    ((b:num->real) (i:num))
                                    ((real_pow:real->num->real)
                                     (s:real)
                                    (i:num))) =
                               (real_of_num:num->real)0) [67]
                          proof
                            let s be real;
                            (s:real) = (r:real)
                            ==> (((real_lt:real->real->bool)
                                  ((real_of_num:num->real)0)
                                  (s:real) /\
                                  ((s:real) = (r:real) /\
                                   ~((multiplicity:(real->real)->real->num)
                                     (\(x:real).
                                          (sum:(num->bool)->(num->real)->real)
                                          (0..(n:num))
                                          (\(i:num).
                                               (real_mul:real->real->real)
                                               ((a:num->real) (i:num))
                                               ((real_pow:real->num->real)
                                                (x:real)
                                               (i:num))))
                                     (r:real) =
                                     0) \/
                                   (sum:(num->bool)->(num->real)->real)
                                   (0..(m:num))
                                   (\(i:num).
                                        (real_mul:real->real->real)
                                        ((b:num->real) (i:num))
                                        ((real_pow:real->num->real)
                                         (s:real)
                                        (i:num))) =
                                   (real_of_num:num->real)0)) /\
                                 ~((s:real) = (r:real))) =
                                ((real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 (s:real) /\
                                 (sum:(num->bool)->(num->real)->real)
                                 (0..(m:num))
                                 (\(i:num).
                                      (real_mul:real->real->real)
                                      ((b:num->real) (i:num))
                                      ((real_pow:real->num->real)
                                       (s:real)
                                      (i:num))) =
                                 (real_of_num:num->real)0) [68]
                            proof
                              assume (s:real) = (r:real) [69];
                            qed
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),36,49,48,56,55,53,60,63,69;
                            ~((s:real) = (r:real))
                            ==> (((real_lt:real->real->bool)
                                  ((real_of_num:num->real)0)
                                  (s:real) /\
                                  ((s:real) = (r:real) /\
                                   ~((multiplicity:(real->real)->real->num)
                                     (\(x:real).
                                          (sum:(num->bool)->(num->real)->real)
                                          (0..(n:num))
                                          (\(i:num).
                                               (real_mul:real->real->real)
                                               ((a:num->real) (i:num))
                                               ((real_pow:real->num->real)
                                                (x:real)
                                               (i:num))))
                                     (r:real) =
                                     0) \/
                                   (sum:(num->bool)->(num->real)->real)
                                   (0..(m:num))
                                   (\(i:num).
                                        (real_mul:real->real->real)
                                        ((b:num->real) (i:num))
                                        ((real_pow:real->num->real)
                                         (s:real)
                                        (i:num))) =
                                   (real_of_num:num->real)0)) /\
                                 ~((s:real) = (r:real))) =
                                ((real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 (s:real) /\
                                 (sum:(num->bool)->(num->real)->real)
                                 (0..(m:num))
                                 (\(i:num).
                                      (real_mul:real->real->real)
                                      ((b:num->real) (i:num))
                                      ((real_pow:real->num->real)
                                       (s:real)
                                      (i:num))) =
                                 (real_of_num:num->real)0) [70]
                            proof
                              assume ~((s:real) = (r:real)) [71];
                            qed
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),36,49,48,56,55,53,60,63,71;
                            (((real_lt:real->real->bool)
                              ((real_of_num:num->real)0)
                              (s:real) /\
                              ((s:real) = (r:real) /\
                               ~((multiplicity:(real->real)->real->num)
                                 (\(x:real).
                                      (sum:(num->bool)->(num->real)->real)
                                      (0..(n:num))
                                      (\(i:num).
                                           (real_mul:real->real->real)
                                           ((a:num->real) (i:num))
                                           ((real_pow:real->num->real)
                                            (x:real)
                                           (i:num))))
                                 (r:real) =
                                 0) \/
                               (sum:(num->bool)->(num->real)->real)
                               (0..(m:num))
                               (\(i:num).
                                    (real_mul:real->real->real)
                                    ((b:num->real) (i:num))
                                    ((real_pow:real->num->real)
                                     (s:real)
                                    (i:num))) =
                               (real_of_num:num->real)0)) /\
                             ~((s:real) = (r:real))) =
                            ((real_lt:real->real->bool)
                             ((real_of_num:num->real)0)
                             (s:real) /\
                             (sum:(num->bool)->(num->real)->real)
                             (0..(m:num))
                             (\(i:num).
                                  (real_mul:real->real->real)
                                  ((b:num->real) (i:num))
                                  ((real_pow:real->num->real) (s:real)
                                  (i:num))) =
                             (real_of_num:num->real)0) [72]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "s:real = r")),36,49,48,56,55,53,60,63,68,70;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) (K ALL_TAC) SPEC_VAR)),36,49,48,56,55,54,53,60,63,72;
                          !(x:real).
                              (((real_lt:real->real->bool)
                                ((real_of_num:num->real)0)
                                (x:real) /\
                                ((x:real) = (r:real) /\
                                 ~((multiplicity:(real->real)->real->num)
                                   (\(x:real).
                                        (sum:(num->bool)->(num->real)->real)
                                        (0..(n:num))
                                        (\(i:num).
                                             (real_mul:real->real->real)
                                             ((a:num->real) (i:num))
                                             ((real_pow:real->num->real)
                                              (x:real)
                                             (i:num))))
                                   (r:real) =
                                   0) \/
                                 (sum:(num->bool)->(num->real)->real)
                                 (0..(m:num))
                                 (\(i:num).
                                      (real_mul:real->real->real)
                                      ((b:num->real) (i:num))
                                      ((real_pow:real->num->real)
                                       (x:real)
                                      (i:num))) =
                                 (real_of_num:num->real)0)) /\
                               ~((x:real) = (r:real))) =
                              ((real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               (x:real) /\
                               (sum:(num->bool)->(num->real)->real)
                               (0..(m:num))
                               (\(i:num).
                                    (real_mul:real->real->real)
                                    ((b:num->real) (i:num))
                                    ((real_pow:real->num->real)
                                     (x:real)
                                    (i:num))) =
                               (real_of_num:num->real)0) [73]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "s:real")),36,49,48,56,55,54,53,60,63,67;
                          {(r':real) | (real_lt:real->real->bool)
                                       ((real_of_num:num->real)0)
                                       (r':real) /\
                                       ((r':real) = (r:real) /\
                                        ~((multiplicity:(real->real)->real->num)
                                          (\(x:real).
                                               (sum:(num->bool)->(num->real)->real)
                                               (0..(n:num))
                                               (\(i:num).
                                                    (real_mul:real->real->real)
                                                    ((a:num->real)
                                                    (i:num))
                                                    ((real_pow:real->num->real)
                                                     (x:real)
                                                    (i:num))))
                                          (r:real) =
                                          0) \/
                                        (sum:(num->bool)->(num->real)->real)
                                        (0..(m:num))
                                        (\(i:num).
                                             (real_mul:real->real->real)
                                             ((b:num->real) (i:num))
                                             ((real_pow:real->num->real)
                                              (r':real)
                                             (i:num))) =
                                        (real_of_num:num->real)0)} DELETE
                          (r:real) =
                          {(r:real) | (real_lt:real->real->bool)
                                      ((real_of_num:num->real)0)
                                      (r:real) /\
                                      (sum:(num->bool)->(num->real)->real)
                                      (0..(m:num))
                                      (\(i:num).
                                           (real_mul:real->real->real)
                                           ((b:num->real) (i:num))
                                           ((real_pow:real->num->real)
                                            (r:real)
                                           (i:num))) =
                                      (real_of_num:num->real)0} [74]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_DELETE]),36,49,48,56,55,54,53,60,63,73;
                          {(r':real) | (real_lt:real->real->bool)
                                       ((real_of_num:num->real)0)
                                       (r':real) /\
                                       (real_mul:real->real->real)
                                       ((real_pow:real->num->real)
                                        ((real_sub:real->real->real)
                                         (r':real)
                                        (r:real))
                                       ((multiplicity:(real->real)->real->num)
                                        (\(x:real).
                                             (sum:(num->bool)->(num->real)->real)
                                             (0..(n:num))
                                             (\(i:num).
                                                  (real_mul:real->real->real)
                                                  ((a:num->real)
                                                  (i:num))
                                                  ((real_pow:real->num->real)
                                                   (x:real)
                                                  (i:num))))
                                       (r:real)))
                                       ((sum:(num->bool)->(num->real)->real)
                                        (0..(m:num))
                                       (\(i:num).
                                            (real_mul:real->real->real)
                                            ((b:num->real) (i:num))
                                            ((real_pow:real->num->real)
                                             (r':real)
                                            (i:num)))) =
                                       (real_of_num:num->real)0} DELETE
                          (r:real) =
                          {(r:real) | (real_lt:real->real->bool)
                                      ((real_of_num:num->real)0)
                                      (r:real) /\
                                      (sum:(num->bool)->(num->real)->real)
                                      (0..(m:num))
                                      (\(i:num).
                                           (real_mul:real->real->real)
                                           ((b:num->real) (i:num))
                                           ((real_pow:real->num->real)
                                            (r:real)
                                           (i:num))) =
                                      (real_of_num:num->real)0} [75]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ENTIRE; REAL_POW_EQ_0; REAL_SUB_0]),36,49,48,56,55,54,53,60,63,74;
                          {(r:real) | (real_lt:real->real->bool)
                                      ((real_of_num:num->real)0)
                                      (r:real) /\
                                      (sum:(num->bool)->(num->real)->real)
                                      (0..(n:num))
                                      (\(i:num).
                                           (real_mul:real->real->real)
                                           ((a:num->real) (i:num))
                                           ((real_pow:real->num->real)
                                            (r:real)
                                           (i:num))) =
                                      (real_of_num:num->real)0} DELETE
                          (r:real) =
                          {(r:real) | (real_lt:real->real->bool)
                                      ((real_of_num:num->real)0)
                                      (r:real) /\
                                      (sum:(num->bool)->(num->real)->real)
                                      (0..(m:num))
                                      (\(i:num).
                                           (real_mul:real->real->real)
                                           ((b:num->real) (i:num))
                                           ((real_pow:real->num->real)
                                            (r:real)
                                           (i:num))) =
                                      (real_of_num:num->real)0} [76]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_ASM_REWRITE_TAC []),36,49,48,56,55,54,53,60,63,75;
                          (r:real) IN
                          {(r:real) | (real_lt:real->real->bool)
                                      ((real_of_num:num->real)0)
                                      (r:real) /\
                                      (sum:(num->bool)->(num->real)->real)
                                      (0..(n:num))
                                      (\(i:num).
                                           (real_mul:real->real->real)
                                           ((a:num->real) (i:num))
                                           ((real_pow:real->num->real)
                                            (r:real)
                                           (i:num))) =
                                      (real_of_num:num->real)0} /\
                          {(r:real) | (real_lt:real->real->bool)
                                      ((real_of_num:num->real)0)
                                      (r:real) /\
                                      (sum:(num->bool)->(num->real)->real)
                                      (0..(n:num))
                                      (\(i:num).
                                           (real_mul:real->real->real)
                                           ((a:num->real) (i:num))
                                           ((real_pow:real->num->real)
                                            (r:real)
                                           (i:num))) =
                                      (real_of_num:num->real)0} DELETE
                          (r:real) =
                          {(r:real) | (real_lt:real->real->bool)
                                      ((real_of_num:num->real)0)
                                      (r:real) /\
                                      (sum:(num->bool)->(num->real)->real)
                                      (0..(m:num))
                                      (\(i:num).
                                           (real_mul:real->real->real)
                                           ((b:num->real) (i:num))
                                           ((real_pow:real->num->real)
                                            (r:real)
                                           (i:num))) =
                                      (real_of_num:num->real)0} [77]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),36,49,48,56,55,54,53,60,63,66,76;
                          {(r:real) | (real_lt:real->real->bool)
                                      ((real_of_num:num->real)0)
                                      (r:real) /\
                                      (sum:(num->bool)->(num->real)->real)
                                      (0..(n:num))
                                      (\(i:num).
                                           (real_mul:real->real->real)
                                           ((a:num->real) (i:num))
                                           ((real_pow:real->num->real)
                                            (r:real)
                                           (i:num))) =
                                      (real_of_num:num->real)0} =
                          (r:real) INSERT
                          {(r:real) | (real_lt:real->real->bool)
                                      ((real_of_num:num->real)0)
                                      (r:real) /\
                                      (sum:(num->bool)->(num->real)->real)
                                      (0..(m:num))
                                      (\(i:num).
                                           (real_mul:real->real->real)
                                           ((b:num->real) (i:num))
                                           ((real_pow:real->num->real)
                                            (r:real)
                                           (i:num))) =
                                      (real_of_num:num->real)0} [78]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE (parse_term "x IN s /\\ s DELETE x = t ==> s = x INSERT t"))),36,49,48,56,55,54,53,60,63,77;
                          (FINITE:(real->bool)->bool)
                          {(r:real) | (sum:(num->bool)->(num->real)->real)
                                      (0..(m:num))
                                      (\(i:num).
                                           (real_mul:real->real->real)
                                           ((b:num->real) (i:num))
                                           ((real_pow:real->num->real)
                                            (r:real)
                                           (i:num))) =
                                      (real_of_num:num->real)0} /\
                          {(r:real) | (real_lt:real->real->bool)
                                      ((real_of_num:num->real)0)
                                      (r:real) /\
                                      (sum:(num->bool)->(num->real)->real)
                                      (0..(m:num))
                                      (\(i:num).
                                           (real_mul:real->real->real)
                                           ((b:num->real) (i:num))
                                           ((real_pow:real->num->real)
                                            (r:real)
                                           (i:num))) =
                                      (real_of_num:num->real)0} SUBSET
                          {(r:real) | (sum:(num->bool)->(num->real)->real)
                                      (0..(m:num))
                                      (\(i:num).
                                           (real_mul:real->real->real)
                                           ((b:num->real) (i:num))
                                           ((real_pow:real->num->real)
                                            (r:real)
                                           (i:num))) =
                                      (real_of_num:num->real)0} [79]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [SUBSET; IN_ELIM_THM; REAL_POLYFUN_FINITE_ROOTS]),36,49,48,56,55,54,53,60,63,58;
                          ?(t:real->bool).
                              (FINITE:(real->bool)->bool)
                              (t:real->bool) /\
                              {(r:real) | (real_lt:real->real->bool)
                                          ((real_of_num:num->real)0)
                                          (r:real) /\
                                          (sum:(num->bool)->(num->real)->real)
                                          (0..(m:num))
                                          (\(i:num).
                                               (real_mul:real->real->real)
                                               ((b:num->real) (i:num))
                                               ((real_pow:real->num->real)
                                                (r:real)
                                               (i:num))) =
                                          (real_of_num:num->real)0} SUBSET
                              (t:real->bool) [80]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "{r | sum(0..m) (\\i. b i * r pow i) = &0}")),36,49,48,56,55,54,53,60,63,79;
                          (FINITE:(real->bool)->bool)
                          {(r:real) | (real_lt:real->real->bool)
                                      ((real_of_num:num->real)0)
                                      (r:real) /\
                                      (sum:(num->bool)->(num->real)->real)
                                      (0..(m:num))
                                      (\(i:num).
                                           (real_mul:real->real->real)
                                           ((b:num->real) (i:num))
                                           ((real_pow:real->num->real)
                                            (r:real)
                                           (i:num))) =
                                      (real_of_num:num->real)0} [81]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),36,49,48,56,55,54,53,60,63,80;
                          (FINITE:(real->bool)->bool)
                          {(r:real) | (real_lt:real->real->bool)
                                      ((real_of_num:num->real)0)
                                      (r:real) /\
                                      (sum:(num->bool)->(num->real)->real)
                                      (0..(m:num))
                                      (\(i:num).
                                           (real_mul:real->real->real)
                                           ((b:num->real) (i:num))
                                           ((real_pow:real->num->real)
                                            (r:real)
                                           (i:num))) =
                                      (real_of_num:num->real)0}
                          ==> (nsum:(real->bool)->(real->num)->num)
                              {(r:real) | (real_lt:real->real->bool)
                                          ((real_of_num:num->real)0)
                                          (r:real) /\
                                          (sum:(num->bool)->(num->real)->real)
                                          (0..(m:num))
                                          (\(i:num).
                                               (real_mul:real->real->real)
                                               ((b:num->real) (i:num))
                                               ((real_pow:real->num->real)
                                                (r:real)
                                               (i:num))) =
                                          (real_of_num:num->real)0}
                              (\(r:real).
                                   (multiplicity:(real->real)->real->num)
                                   (\(x:real).
                                        (sum:(num->bool)->(num->real)->real)
                                        (0..(m:num))
                                        (\(i:num).
                                             (real_mul:real->real->real)
                                             ((b:num->real) (i:num))
                                             ((real_pow:real->num->real)
                                              (x:real)
                                             (i:num))))
                                   (r:real)) +
                              (multiplicity:(real->real)->real->num)
                              (\(x:real).
                                   (sum:(num->bool)->(num->real)->real)
                                   (0..(n:num))
                                   (\(i:num).
                                        (real_mul:real->real->real)
                                        ((a:num->real) (i:num))
                                        ((real_pow:real->num->real)
                                         (x:real)
                                        (i:num))))
                              (r:real) =
                              (if (real_lt:real->real->bool)
                                  ((real_of_num:num->real)0)
                                  (r:real) /\
                                  (sum:(num->bool)->(num->real)->real)
                                  (0..(m:num))
                                  (\(i:num).
                                       (real_mul:real->real->real)
                                       ((b:num->real) (i:num))
                                       ((real_pow:real->num->real)
                                        (r:real)
                                       (i:num))) =
                                  (real_of_num:num->real)0
                               then (nsum:(real->bool)->(real->num)->num)
                                    {(r:real) | (real_lt:real->real->bool)
                                                ((real_of_num:num->real)0)
                                                (r:real) /\
                                                (sum:(num->bool)->(num->real)->real)
                                                (0..(m:num))
                                                (\(i:num).
                                                     (real_mul:real->real->real)
                                                     ((b:num->real)
                                                     (i:num))
                                                     ((real_pow:real->num->real)
                                                      (r:real)
                                                     (i:num))) =
                                                (real_of_num:num->real)0}
                                    (\(r:real).
                                         (multiplicity:(real->real)->real->num)
                                         (\(x:real).
                                              (sum:(num->bool)->(num->real)->real)
                                              (0..(n:num))
                                              (\(i:num).
                                                   (real_mul:real->real->real)
                                                   ((a:num->real)
                                                   (i:num))
                                                   ((real_pow:real->num->real)
                                                    (x:real)
                                                   (i:num))))
                                         (r:real))
                               else (multiplicity:(real->real)->real->num)
                                    (\(x:real).
                                         (sum:(num->bool)->(num->real)->real)
                                         (0..(n:num))
                                         (\(i:num).
                                              (real_mul:real->real->real)
                                              ((a:num->real) (i:num))
                                              ((real_pow:real->num->real)
                                               (x:real)
                                              (i:num))))
                                    (r:real) +
                                    (nsum:(real->bool)->(real->num)->num)
                                    {(r:real) | (real_lt:real->real->bool)
                                                ((real_of_num:num->real)0)
                                                (r:real) /\
                                                (sum:(num->bool)->(num->real)->real)
                                                (0..(m:num))
                                                (\(i:num).
                                                     (real_mul:real->real->real)
                                                     ((b:num->real)
                                                     (i:num))
                                                     ((real_pow:real->num->real)
                                                      (r:real)
                                                     (i:num))) =
                                                (real_of_num:num->real)0}
                                    (\(r:real).
                                         (multiplicity:(real->real)->real->num)
                                         (\(x:real).
                                              (sum:(num->bool)->(num->real)->real)
                                              (0..(n:num))
                                              (\(i:num).
                                                   (real_mul:real->real->real)
                                                   ((a:num->real)
                                                   (i:num))
                                                   ((real_pow:real->num->real)
                                                    (x:real)
                                                   (i:num))))
                                         (r:real))) [82]
                          proof
                            assume (FINITE:(real->bool)->bool)
                                   {(r:real) | (real_lt:real->real->bool)
                                               ((real_of_num:num->real)0)
                                               (r:real) /\
                                               (sum:(num->bool)->(num->real)->real)
                                               (0..(m:num))
                                               (\(i:num).
                                                    (real_mul:real->real->real)
                                                    ((b:num->real)
                                                    (i:num))
                                                    ((real_pow:real->num->real)
                                                     (r:real)
                                                    (i:num))) =
                                               (real_of_num:num->real)0} [83];
                            (\(x:real).
                                 (sum:(num->bool)->(num->real)->real)
                                 (0..(n:num))
                                 (\(i:num).
                                      (real_mul:real->real->real)
                                      ((a:num->real) (i:num))
                                      ((real_pow:real->num->real)
                                       (x:real)
                                      (i:num)))) =
                            (\(x:real).
                                 (real_mul:real->real->real)
                                 ((real_pow:real->num->real)
                                  ((real_sub:real->real->real) (x:real)
                                  (r:real))
                                 ((multiplicity:(real->real)->real->num)
                                  (\(x:real).
                                       (sum:(num->bool)->(num->real)->real)
                                       (0..(n:num))
                                       (\(i:num).
                                            (real_mul:real->real->real)
                                            ((a:num->real) (i:num))
                                            ((real_pow:real->num->real)
                                             (x:real)
                                            (i:num))))
                                 (r:real)))
                                 ((sum:(num->bool)->(num->real)->real)
                                  (0..(m:num))
                                 (\(i:num).
                                      (real_mul:real->real->real)
                                      ((b:num->real) (i:num))
                                      ((real_pow:real->num->real)
                                       (x:real)
                                      (i:num)))))
                            ==> (nsum:(real->bool)->(real->num)->num)
                                {(r:real) | (real_lt:real->real->bool)
                                            ((real_of_num:num->real)0)
                                            (r:real) /\
                                            (sum:(num->bool)->(num->real)->real)
                                            (0..(m:num))
                                            (\(i:num).
                                                 (real_mul:real->real->real)
                                                 ((b:num->real)
                                                 (i:num))
                                                 ((real_pow:real->num->real)
                                                  (r:real)
                                                 (i:num))) =
                                            (real_of_num:num->real)0}
                                (\(r:real).
                                     (multiplicity:(real->real)->real->num)
                                     (\(x:real).
                                          (sum:(num->bool)->(num->real)->real)
                                          (0..(m:num))
                                          (\(i:num).
                                               (real_mul:real->real->real)
                                               ((b:num->real) (i:num))
                                               ((real_pow:real->num->real)
                                                (x:real)
                                               (i:num))))
                                     (r:real)) +
                                (multiplicity:(real->real)->real->num)
                                (\(x:real).
                                     (sum:(num->bool)->(num->real)->real)
                                     (0..(n:num))
                                     (\(i:num).
                                          (real_mul:real->real->real)
                                          ((a:num->real) (i:num))
                                          ((real_pow:real->num->real)
                                           (x:real)
                                          (i:num))))
                                (r:real) =
                                (if (real_lt:real->real->bool)
                                    ((real_of_num:num->real)0)
                                    (r:real) /\
                                    (sum:(num->bool)->(num->real)->real)
                                    (0..(m:num))
                                    (\(i:num).
                                         (real_mul:real->real->real)
                                         ((b:num->real) (i:num))
                                         ((real_pow:real->num->real)
                                          (r:real)
                                         (i:num))) =
                                    (real_of_num:num->real)0
                                 then (nsum:(real->bool)->(real->num)->num)
                                      {(r:real) | (real_lt:real->real->bool)
                                                  ((real_of_num:num->real)0)
                                                  (r:real) /\
                                                  (sum:(num->bool)->(num->real)->real)
                                                  (0..(m:num))
                                                  (\(i:num).
                                                       (real_mul:real->real->real)
                                                       ((b:num->real)
                                                       (i:num))
                                                       ((real_pow:real->num->real)
                                                        (r:real)
                                                       (i:num))) =
                                                  (real_of_num:num->real)0}
                                      (\(r:real).
                                           (multiplicity:(real->real)->real->num)
                                           (\(x:real).
                                                (sum:(num->bool)->(num->real)->real)
                                                (0..(n:num))
                                                (\(i:num).
                                                     (real_mul:real->real->real)
                                                     ((a:num->real)
                                                     (i:num))
                                                     ((real_pow:real->num->real)
                                                      (x:real)
                                                     (i:num))))
                                           (r:real))
                                 else (multiplicity:(real->real)->real->num)
                                      (\(x:real).
                                           (sum:(num->bool)->(num->real)->real)
                                           (0..(n:num))
                                           (\(i:num).
                                                (real_mul:real->real->real)
                                                ((a:num->real) (i:num))
                                                ((real_pow:real->num->real)
                                                 (x:real)
                                                (i:num))))
                                      (r:real) +
                                      (nsum:(real->bool)->(real->num)->num)
                                      {(r:real) | (real_lt:real->real->bool)
                                                  ((real_of_num:num->real)0)
                                                  (r:real) /\
                                                  (sum:(num->bool)->(num->real)->real)
                                                  (0..(m:num))
                                                  (\(i:num).
                                                       (real_mul:real->real->real)
                                                       ((b:num->real)
                                                       (i:num))
                                                       ((real_pow:real->num->real)
                                                        (r:real)
                                                       (i:num))) =
                                                  (real_of_num:num->real)0}
                                      (\(r:real).
                                           (multiplicity:(real->real)->real->num)
                                           (\(x:real).
                                                (sum:(num->bool)->(num->real)->real)
                                                (0..(n:num))
                                                (\(i:num).
                                                     (real_mul:real->real->real)
                                                     ((a:num->real)
                                                     (i:num))
                                                     ((real_pow:real->num->real)
                                                      (x:real)
                                                     (i:num))))
                                           (r:real))) [84]
                            proof
                              assume (\(x:real).
                                          (sum:(num->bool)->(num->real)->real)
                                          (0..(n:num))
                                          (\(i:num).
                                               (real_mul:real->real->real)
                                               ((a:num->real) (i:num))
                                               ((real_pow:real->num->real)
                                                (x:real)
                                               (i:num)))) =
                                     (\(x:real).
                                          (real_mul:real->real->real)
                                          ((real_pow:real->num->real)
                                           ((real_sub:real->real->real)
                                            (x:real)
                                           (r:real))
                                          ((multiplicity:(real->real)->real->num)
                                           (\(x:real).
                                                (sum:(num->bool)->(num->real)->real)
                                                (0..(n:num))
                                                (\(i:num).
                                                     (real_mul:real->real->real)
                                                     ((a:num->real)
                                                     (i:num))
                                                     ((real_pow:real->num->real)
                                                      (x:real)
                                                     (i:num))))
                                          (r:real)))
                                          ((sum:(num->bool)->(num->real)->real)
                                           (0..(m:num))
                                          (\(i:num).
                                               (real_mul:real->real->real)
                                               ((b:num->real) (i:num))
                                               ((real_pow:real->num->real)
                                                (x:real)
                                               (i:num))))) [85];
                              !(s:real).
                                  (s:real) IN
                                  {(r:real) | (real_lt:real->real->bool)
                                              ((real_of_num:num->real)0)
                                              (r:real) /\
                                              (sum:(num->bool)->(num->real)->real)
                                              (0..(m:num))
                                              (\(i:num).
                                                   (real_mul:real->real->real)
                                                   ((b:num->real)
                                                   (i:num))
                                                   ((real_pow:real->num->real)
                                                    (r:real)
                                                   (i:num))) =
                                              (real_of_num:num->real)0}
                                  ==> (\(r:real).
                                           (multiplicity:(real->real)->real->num)
                                           (\(x:real).
                                                (sum:(num->bool)->(num->real)->real)
                                                (0..(m:num))
                                                (\(i:num).
                                                     (real_mul:real->real->real)
                                                     ((b:num->real)
                                                     (i:num))
                                                     ((real_pow:real->num->real)
                                                      (x:real)
                                                     (i:num))))
                                           (r:real))
                                      (s:real) =
                                      (\(r:real).
                                           (multiplicity:(real->real)->real->num)
                                           (\(x:real).
                                                (sum:(num->bool)->(num->real)->real)
                                                (0..(n:num))
                                                (\(i:num).
                                                     (real_mul:real->real->real)
                                                     ((a:num->real)
                                                     (i:num))
                                                     ((real_pow:real->num->real)
                                                      (x:real)
                                                     (i:num))))
                                           (r:real))
                                      (s:real) [86]
                              proof
                                let s be real;
                                (sum:(num->bool)->(num->real)->real)
                                (0..(m:num))
                                (\(i:num).
                                     (real_mul:real->real->real)
                                     ((b:num->real) (i:num))
                                     ((real_pow:real->num->real)
                                      (s:real)
                                     (i:num))) =
                                (real_of_num:num->real)0
                                ==> (real_lt:real->real->bool)
                                    ((real_of_num:num->real)0)
                                    (s:real)
                                ==> (multiplicity:(real->real)->real->num)
                                    (\(x:real).
                                         (sum:(num->bool)->(num->real)->real)
                                         (0..(m:num))
                                         (\(i:num).
                                              (real_mul:real->real->real)
                                              ((b:num->real) (i:num))
                                              ((real_pow:real->num->real)
                                               (x:real)
                                              (i:num))))
                                    (s:real) =
                                    (multiplicity:(real->real)->real->num)
                                    (\(x:real).
                                         (sum:(num->bool)->(num->real)->real)
                                         (0..(n:num))
                                         (\(i:num).
                                              (real_mul:real->real->real)
                                              ((a:num->real) (i:num))
                                              ((real_pow:real->num->real)
                                               (x:real)
                                              (i:num))))
                                    (s:real) [87]
                                proof
                                  assume (sum:(num->bool)->(num->real)->real)
                                         (0..(m:num))
                                         (\(i:num).
                                              (real_mul:real->real->real)
                                              ((b:num->real) (i:num))
                                              ((real_pow:real->num->real)
                                               (s:real)
                                              (i:num))) =
                                         (real_of_num:num->real)0 [88];
                                  assume (real_lt:real->real->bool)
                                         ((real_of_num:num->real)0)
                                         (s:real) [89];
                                  (r:real) = (s:real) ==> (F:bool) [90]
                                  proof
                                    assume (r:real) = (s:real) [91];
                                    ~((sum:(num->bool)->(num->real)->real)
                                      (0..(m:num))
                                      (\(j:num).
                                           (real_mul:real->real->real)
                                           ((b:num->real) (j:num))
                                           ((real_pow:real->num->real)
                                            (r:real)
                                           (j:num))) =
                                      (real_of_num:num->real)0)
                                    ==> (F:bool) [92]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),36,49,48,56,55,60,63,83,89,88,91;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(sum (0..m) (\\j. b j * r pow j) = &0)")),36,49,48,56,55,53,60,63,83,89,88,91,92;
                                  (!(i:num).
                                       (i:num) IN 0..(m:num)
                                       ==> (b:num->real) (i:num) =
                                           (real_of_num:num->real)0)
                                  ==> (F:bool) [93]
                                  proof
                                    assume !(i:num).
                                               (i:num) IN 0..(m:num)
                                               ==> (b:num->real)
                                                   (i:num) =
                                                   (real_of_num:num->real)0 [94];
                                    (sum:(num->bool)->(num->real)->real)
                                    (0..(m:num))
                                    (\(x:num).
                                         (real_mul:real->real->real)
                                         ((real_of_num:num->real)0)
                                         ((real_pow:real->num->real)
                                          (r:real)
                                         (x:num))) =
                                    (real_of_num:num->real)0 [95]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [REAL_MUL_LZERO; SUM_0]),36,49,48,56,55,60,63,83,89,88,94;
                                    ~((sum:(num->bool)->(num->real)->real)
                                      (0..(m:num))
                                      (\(j:num).
                                           (real_mul:real->real->real)
                                           ((b:num->real) (j:num))
                                           ((real_pow:real->num->real)
                                            (r:real)
                                           (j:num))) =
                                      (real_of_num:num->real)0)
                                    ==> (F:bool) [96]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),36,49,48,56,55,60,63,83,89,88,94,95;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(sum (0..m) (\\j. b j * r pow j) = &0)")),36,49,48,56,55,53,60,63,83,89,88,94,96;
                                  ~((r:real) = (s:real)) /\
                                  ~(!(i:num).
                                        (i:num) IN 0..(m:num)
                                        ==> (b:num->real) (i:num) =
                                            (real_of_num:num->real)0) [97]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),36,49,48,56,55,53,60,63,83,89,88,90,93;
                                  ~((r:real) = (s:real)) /\
                                  (?(i:num).
                                       (i:num) IN 0..(m:num) /\
                                       ~((b:num->real) (i:num) =
                                         (real_of_num:num->real)0)) [98]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [MESON [] (parse_term "(?i. P i /\\ Q i) <=> ~(!i. P i ==> ~Q i)")]),36,49,48,56,55,53,60,63,83,89,88,97;
                                  (multiplicity:(real->real)->real->num)
                                  (\(x:real).
                                       (real_mul:real->real->real)
                                       ((real_pow:real->num->real)
                                        ((real_sub:real->real->real)
                                         (x:real)
                                        (r:real))
                                       ((multiplicity:(real->real)->real->num)
                                        (\(x:real).
                                             (sum:(num->bool)->(num->real)->real)
                                             (0..(n:num))
                                             (\(i:num).
                                                  (real_mul:real->real->real)
                                                  ((a:num->real)
                                                  (i:num))
                                                  ((real_pow:real->num->real)
                                                   (x:real)
                                                  (i:num))))
                                       (r:real)))
                                       ((sum:(num->bool)->(num->real)->real)
                                        (0..(m:num))
                                       (\(i:num).
                                            (real_mul:real->real->real)
                                            ((b:num->real) (i:num))
                                            ((real_pow:real->num->real)
                                             (x:real)
                                            (i:num)))))
                                  (s:real) =
                                  (multiplicity:(real->real)->real->num)
                                  (\(x:real).
                                       (sum:(num->bool)->(num->real)->real)
                                       (0..(m:num))
                                       (\(i:num).
                                            (real_mul:real->real->real)
                                            ((b:num->real) (i:num))
                                            ((real_pow:real->num->real)
                                             (x:real)
                                            (i:num))))
                                  (s:real) [99]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MULTIPLICITY_OTHER_ROOT),36,49,48,56,55,53,60,63,83,89,88,98;
                                  (multiplicity:(real->real)->real->num)
                                  (\(x:real).
                                       (sum:(num->bool)->(num->real)->real)
                                       (0..(m:num))
                                       (\(i:num).
                                            (real_mul:real->real->real)
                                            ((b:num->real) (i:num))
                                            ((real_pow:real->num->real)
                                             (x:real)
                                            (i:num))))
                                  (s:real) =
                                  (multiplicity:(real->real)->real->num)
                                  (\(x:real).
                                       (real_mul:real->real->real)
                                       ((real_pow:real->num->real)
                                        ((real_sub:real->real->real)
                                         (x:real)
                                        (r:real))
                                       ((multiplicity:(real->real)->real->num)
                                        (\(x:real).
                                             (sum:(num->bool)->(num->real)->real)
                                             (0..(n:num))
                                             (\(i:num).
                                                  (real_mul:real->real->real)
                                                  ((a:num->real)
                                                  (i:num))
                                                  ((real_pow:real->num->real)
                                                   (x:real)
                                                  (i:num))))
                                       (r:real)))
                                       ((sum:(num->bool)->(num->real)->real)
                                        (0..(m:num))
                                       (\(i:num).
                                            (real_mul:real->real->real)
                                            ((b:num->real) (i:num))
                                            ((real_pow:real->num->real)
                                             (x:real)
                                            (i:num)))))
                                  (s:real) [100]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),36,49,48,56,55,53,60,63,83,89,88,99;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (fun t -> GEN_REWRITE_TAC ((o) RAND_CONV LAND_CONV) [t])),36,49,48,56,55,53,60,63,83,85,89,88,100;
                                (real_lt:real->real->bool)
                                ((real_of_num:num->real)0)
                                (s:real) /\
                                (sum:(num->bool)->(num->real)->real)
                                (0..(m:num))
                                (\(i:num).
                                     (real_mul:real->real->real)
                                     ((b:num->real) (i:num))
                                     ((real_pow:real->num->real)
                                      (s:real)
                                     (i:num))) =
                                (real_of_num:num->real)0
                                ==> (multiplicity:(real->real)->real->num)
                                    (\(x:real).
                                         (sum:(num->bool)->(num->real)->real)
                                         (0..(m:num))
                                         (\(i:num).
                                              (real_mul:real->real->real)
                                              ((b:num->real) (i:num))
                                              ((real_pow:real->num->real)
                                               (x:real)
                                              (i:num))))
                                    (s:real) =
                                    (multiplicity:(real->real)->real->num)
                                    (\(x:real).
                                         (sum:(num->bool)->(num->real)->real)
                                         (0..(n:num))
                                         (\(i:num).
                                              (real_mul:real->real->real)
                                              ((a:num->real) (i:num))
                                              ((real_pow:real->num->real)
                                               (x:real)
                                              (i:num))))
                                    (s:real) [101]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),36,49,48,56,55,53,60,63,83,85,87;
                              qed
                                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM])),36,49,48,56,55,53,60,63,83,85,101;
                              !(x:real).
                                  (x:real) IN
                                  {(r:real) | (real_lt:real->real->bool)
                                              ((real_of_num:num->real)0)
                                              (r:real) /\
                                              (sum:(num->bool)->(num->real)->real)
                                              (0..(m:num))
                                              (\(i:num).
                                                   (real_mul:real->real->real)
                                                   ((b:num->real)
                                                   (i:num))
                                                   ((real_pow:real->num->real)
                                                    (r:real)
                                                   (i:num))) =
                                              (real_of_num:num->real)0}
                                  ==> (\(r:real).
                                           (multiplicity:(real->real)->real->num)
                                           (\(x:real).
                                                (sum:(num->bool)->(num->real)->real)
                                                (0..(m:num))
                                                (\(i:num).
                                                     (real_mul:real->real->real)
                                                     ((b:num->real)
                                                     (i:num))
                                                     ((real_pow:real->num->real)
                                                      (x:real)
                                                     (i:num))))
                                           (r:real))
                                      (x:real) =
                                      (\(r:real).
                                           (multiplicity:(real->real)->real->num)
                                           (\(x:real).
                                                (sum:(num->bool)->(num->real)->real)
                                                (0..(n:num))
                                                (\(i:num).
                                                     (real_mul:real->real->real)
                                                     ((a:num->real)
                                                     (i:num))
                                                     ((real_pow:real->num->real)
                                                      (x:real)
                                                     (i:num))))
                                           (r:real))
                                      (x:real) [102]
                                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "s:real"))),36,49,48,56,55,53,60,63,83,85,86;
                              (nsum:(real->bool)->(real->num)->num)
                              {(r:real) | (real_lt:real->real->bool)
                                          ((real_of_num:num->real)0)
                                          (r:real) /\
                                          (sum:(num->bool)->(num->real)->real)
                                          (0..(m:num))
                                          (\(i:num).
                                               (real_mul:real->real->real)
                                               ((b:num->real) (i:num))
                                               ((real_pow:real->num->real)
                                                (r:real)
                                               (i:num))) =
                                          (real_of_num:num->real)0}
                              (\(r:real).
                                   (multiplicity:(real->real)->real->num)
                                   (\(x:real).
                                        (sum:(num->bool)->(num->real)->real)
                                        (0..(m:num))
                                        (\(i:num).
                                             (real_mul:real->real->real)
                                             ((b:num->real) (i:num))
                                             ((real_pow:real->num->real)
                                              (x:real)
                                             (i:num))))
                                   (r:real)) =
                              (nsum:(real->bool)->(real->num)->num)
                              {(r:real) | (real_lt:real->real->bool)
                                          ((real_of_num:num->real)0)
                                          (r:real) /\
                                          (sum:(num->bool)->(num->real)->real)
                                          (0..(m:num))
                                          (\(i:num).
                                               (real_mul:real->real->real)
                                               ((b:num->real) (i:num))
                                               ((real_pow:real->num->real)
                                                (r:real)
                                               (i:num))) =
                                          (real_of_num:num->real)0}
                              (\(r:real).
                                   (multiplicity:(real->real)->real->num)
                                   (\(x:real).
                                        (sum:(num->bool)->(num->real)->real)
                                        (0..(n:num))
                                        (\(i:num).
                                             (real_mul:real->real->real)
                                             ((a:num->real) (i:num))
                                             ((real_pow:real->num->real)
                                              (x:real)
                                             (i:num))))
                                   (r:real)) [103]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NSUM_EQ),36,49,48,56,55,53,60,63,83,85,102;
                              (nsum:(real->bool)->(real->num)->num)
                              {(r:real) | (real_lt:real->real->bool)
                                          ((real_of_num:num->real)0)
                                          (r:real) /\
                                          (sum:(num->bool)->(num->real)->real)
                                          (0..(m:num))
                                          (\(i:num).
                                               (real_mul:real->real->real)
                                               ((b:num->real) (i:num))
                                               ((real_pow:real->num->real)
                                                (r:real)
                                               (i:num))) =
                                          (real_of_num:num->real)0}
                              (\(r:real).
                                   (multiplicity:(real->real)->real->num)
                                   (\(x:real).
                                        (sum:(num->bool)->(num->real)->real)
                                        (0..(m:num))
                                        (\(i:num).
                                             (real_mul:real->real->real)
                                             ((b:num->real) (i:num))
                                             ((real_pow:real->num->real)
                                              (x:real)
                                             (i:num))))
                                   (r:real)) +
                              (multiplicity:(real->real)->real->num)
                              (\(x:real).
                                   (sum:(num->bool)->(num->real)->real)
                                   (0..(n:num))
                                   (\(i:num).
                                        (real_mul:real->real->real)
                                        ((a:num->real) (i:num))
                                        ((real_pow:real->num->real)
                                         (x:real)
                                        (i:num))))
                              (r:real) =
                              (multiplicity:(real->real)->real->num)
                              (\(x:real).
                                   (sum:(num->bool)->(num->real)->real)
                                   (0..(n:num))
                                   (\(i:num).
                                        (real_mul:real->real->real)
                                        ((a:num->real) (i:num))
                                        ((real_pow:real->num->real)
                                         (x:real)
                                        (i:num))))
                              (r:real) +
                              (nsum:(real->bool)->(real->num)->num)
                              {(r:real) | (real_lt:real->real->bool)
                                          ((real_of_num:num->real)0)
                                          (r:real) /\
                                          (sum:(num->bool)->(num->real)->real)
                                          (0..(m:num))
                                          (\(i:num).
                                               (real_mul:real->real->real)
                                               ((b:num->real) (i:num))
                                               ((real_pow:real->num->real)
                                                (r:real)
                                               (i:num))) =
                                          (real_of_num:num->real)0}
                              (\(r:real).
                                   (multiplicity:(real->real)->real->num)
                                   (\(x:real).
                                        (sum:(num->bool)->(num->real)->real)
                                        (0..(n:num))
                                        (\(i:num).
                                             (real_mul:real->real->real)
                                             ((a:num->real) (i:num))
                                             ((real_pow:real->num->real)
                                              (x:real)
                                             (i:num))))
                                   (r:real)) [104]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "s1:num = s2 ==> s1 + m = m + s2"))),36,49,48,56,55,53,60,63,83,85,103;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),36,49,48,56,55,53,60,63,83,85,104;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) ASSUME_TAC (GEN_REWRITE_RULE I [GSYM FUN_EQ_THM]))),36,49,48,56,55,54,53,60,63,83,84;
                          (FINITE:(real->bool)->bool)
                          {(r:real) | (real_lt:real->real->bool)
                                      ((real_of_num:num->real)0)
                                      (r:real) /\
                                      (sum:(num->bool)->(num->real)->real)
                                      (0..(m:num))
                                      (\(i:num).
                                           (real_mul:real->real->real)
                                           ((b:num->real) (i:num))
                                           ((real_pow:real->num->real)
                                            (r:real)
                                           (i:num))) =
                                      (real_of_num:num->real)0}
                          ==> (nsum:(real->bool)->(real->num)->num)
                              {(r:real) | (real_lt:real->real->bool)
                                          ((real_of_num:num->real)0)
                                          (r:real) /\
                                          (sum:(num->bool)->(num->real)->real)
                                          (0..(m:num))
                                          (\(i:num).
                                               (real_mul:real->real->real)
                                               ((b:num->real) (i:num))
                                               ((real_pow:real->num->real)
                                                (r:real)
                                               (i:num))) =
                                          (real_of_num:num->real)0}
                              (\(r:real).
                                   (multiplicity:(real->real)->real->num)
                                   (\(x:real).
                                        (sum:(num->bool)->(num->real)->real)
                                        (0..(m:num))
                                        (\(i:num).
                                             (real_mul:real->real->real)
                                             ((b:num->real) (i:num))
                                             ((real_pow:real->num->real)
                                              (x:real)
                                             (i:num))))
                                   (r:real)) +
                              (multiplicity:(real->real)->real->num)
                              (\(x:real).
                                   (sum:(num->bool)->(num->real)->real)
                                   (0..(n:num))
                                   (\(i:num).
                                        (real_mul:real->real->real)
                                        ((a:num->real) (i:num))
                                        ((real_pow:real->num->real)
                                         (x:real)
                                        (i:num))))
                              (r:real) =
                              (nsum:(real->bool)->(real->num)->num)
                              ((r:real) INSERT
                               {(r:real) | (real_lt:real->real->bool)
                                           ((real_of_num:num->real)0)
                                           (r:real) /\
                                           (sum:(num->bool)->(num->real)->real)
                                           (0..(m:num))
                                           (\(i:num).
                                                (real_mul:real->real->real)
                                                ((b:num->real) (i:num))
                                                ((real_pow:real->num->real)
                                                 (r:real)
                                                (i:num))) =
                                           (real_of_num:num->real)0})
                              (\(r:real).
                                   (multiplicity:(real->real)->real->num)
                                   (\(x:real).
                                        (sum:(num->bool)->(num->real)->real)
                                        (0..(n:num))
                                        (\(i:num).
                                             (real_mul:real->real->real)
                                             ((a:num->real) (i:num))
                                             ((real_pow:real->num->real)
                                              (x:real)
                                             (i:num))))
                                   (r:real)) [105]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [NSUM_CLAUSES; IN_ELIM_THM]),36,49,48,56,55,54,53,60,63,82;
                          (nsum:(real->bool)->(real->num)->num)
                          {(r:real) | (real_lt:real->real->bool)
                                      ((real_of_num:num->real)0)
                                      (r:real) /\
                                      (sum:(num->bool)->(num->real)->real)
                                      (0..(m:num))
                                      (\(i:num).
                                           (real_mul:real->real->real)
                                           ((b:num->real) (i:num))
                                           ((real_pow:real->num->real)
                                            (r:real)
                                           (i:num))) =
                                      (real_of_num:num->real)0}
                          (\(r:real).
                               (multiplicity:(real->real)->real->num)
                               (\(x:real).
                                    (sum:(num->bool)->(num->real)->real)
                                    (0..(m:num))
                                    (\(i:num).
                                         (real_mul:real->real->real)
                                         ((b:num->real) (i:num))
                                         ((real_pow:real->num->real)
                                          (x:real)
                                         (i:num))))
                               (r:real)) +
                          (multiplicity:(real->real)->real->num)
                          (\(x:real).
                               (sum:(num->bool)->(num->real)->real)
                               (0..(n:num))
                               (\(i:num).
                                    (real_mul:real->real->real)
                                    ((a:num->real) (i:num))
                                    ((real_pow:real->num->real)
                                     (x:real)
                                    (i:num))))
                          (r:real) =
                          (nsum:(real->bool)->(real->num)->num)
                          ((r:real) INSERT
                           {(r:real) | (real_lt:real->real->bool)
                                       ((real_of_num:num->real)0)
                                       (r:real) /\
                                       (sum:(num->bool)->(num->real)->real)
                                       (0..(m:num))
                                       (\(i:num).
                                            (real_mul:real->real->real)
                                            ((b:num->real) (i:num))
                                            ((real_pow:real->num->real)
                                             (r:real)
                                            (i:num))) =
                                       (real_of_num:num->real)0})
                          (\(r:real).
                               (multiplicity:(real->real)->real->num)
                               (\(x:real).
                                    (sum:(num->bool)->(num->real)->real)
                                    (0..(n:num))
                                    (\(i:num).
                                         (real_mul:real->real->real)
                                         ((a:num->real) (i:num))
                                         ((real_pow:real->num->real)
                                          (x:real)
                                         (i:num))))
                               (r:real)) [106] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "FINITE {r | &0 < r /\\ sum(0..m) (\\i. b i * r pow i) = &0}")
  MP_TAC),36,49,48,56,55,54,53,60,63,81,105;
                          (nsum:(real->bool)->(real->num)->num)
                          {(r:real) | (real_lt:real->real->bool)
                                      ((real_of_num:num->real)0)
                                      (r:real) /\
                                      (sum:(num->bool)->(num->real)->real)
                                      (0..(m:num))
                                      (\(i:num).
                                           (real_mul:real->real->real)
                                           ((b:num->real) (i:num))
                                           ((real_pow:real->num->real)
                                            (r:real)
                                           (i:num))) =
                                      (real_of_num:num->real)0}
                          (\(r:real).
                               (multiplicity:(real->real)->real->num)
                               (\(x:real).
                                    (sum:(num->bool)->(num->real)->real)
                                    (0..(m:num))
                                    (\(i:num).
                                         (real_mul:real->real->real)
                                         ((b:num->real) (i:num))
                                         ((real_pow:real->num->real)
                                          (x:real)
                                         (i:num))))
                               (r:real)) +
                          (multiplicity:(real->real)->real->num)
                          (\(x:real).
                               (sum:(num->bool)->(num->real)->real)
                               (0..(n:num))
                               (\(i:num).
                                    (real_mul:real->real->real)
                                    ((a:num->real) (i:num))
                                    ((real_pow:real->num->real)
                                     (x:real)
                                    (i:num))))
                          (r:real) =
                          (nsum:(real->bool)->(real->num)->num)
                          {(r:real) | (real_lt:real->real->bool)
                                      ((real_of_num:num->real)0)
                                      (r:real) /\
                                      (sum:(num->bool)->(num->real)->real)
                                      (0..(n:num))
                                      (\(i:num).
                                           (real_mul:real->real->real)
                                           ((a:num->real) (i:num))
                                           ((real_pow:real->num->real)
                                            (r:real)
                                           (i:num))) =
                                      (real_of_num:num->real)0}
                          (\(r:real).
                               (multiplicity:(real->real)->real->num)
                               (\(x:real).
                                    (sum:(num->bool)->(num->real)->real)
                                    (0..(n:num))
                                    (\(i:num).
                                         (real_mul:real->real->real)
                                         ((a:num->real) (i:num))
                                         ((real_pow:real->num->real)
                                          (x:real)
                                         (i:num))))
                               (r:real)) [107] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "{r | &0 < r /\\ sum(0..n) (\\i. a i * r pow i) = &0} =\n    r INSERT {r | &0 < r /\\ sum(0..m) (\\i. b i * r pow i) = &0}")
  SUBST1_TAC),36,49,48,56,55,54,53,60,63,78,106;
                          ((nsum:(real->bool)->(real->num)->num)
                           {(r:real) | (real_lt:real->real->bool)
                                       ((real_of_num:num->real)0)
                                       (r:real) /\
                                       (sum:(num->bool)->(num->real)->real)
                                       (0..(m:num))
                                       (\(i:num).
                                            (real_mul:real->real->real)
                                            ((b:num->real) (i:num))
                                            ((real_pow:real->num->real)
                                             (r:real)
                                            (i:num))) =
                                       (real_of_num:num->real)0}
                           (\(r:real).
                                (multiplicity:(real->real)->real->num)
                                (\(x:real).
                                     (sum:(num->bool)->(num->real)->real)
                                     (0..(m:num))
                                     (\(i:num).
                                          (real_mul:real->real->real)
                                          ((b:num->real) (i:num))
                                          ((real_pow:real->num->real)
                                           (x:real)
                                          (i:num))))
                                (r:real)) +
                           (d1:num)) +
                          (multiplicity:(real->real)->real->num)
                          (\(x:real).
                               (sum:(num->bool)->(num->real)->real)
                               (0..(n:num))
                               (\(i:num).
                                    (real_mul:real->real->real)
                                    ((a:num->real) (i:num))
                                    ((real_pow:real->num->real)
                                     (x:real)
                                    (i:num))))
                          (r:real) +
                          (d2:num) =
                          (nsum:(real->bool)->(real->num)->num)
                          {(r:real) | (real_lt:real->real->bool)
                                      ((real_of_num:num->real)0)
                                      (r:real) /\
                                      (sum:(num->bool)->(num->real)->real)
                                      (0..(n:num))
                                      (\(i:num).
                                           (real_mul:real->real->real)
                                           ((a:num->real) (i:num))
                                           ((real_pow:real->num->real)
                                            (r:real)
                                           (i:num))) =
                                      (real_of_num:num->real)0}
                          (\(r:real).
                               (multiplicity:(real->real)->real->num)
                               (\(x:real).
                                    (sum:(num->bool)->(num->real)->real)
                                    (0..(n:num))
                                    (\(i:num).
                                         (real_mul:real->real->real)
                                         ((a:num->real) (i:num))
                                         ((real_pow:real->num->real)
                                          (x:real)
                                         (i:num))))
                               (r:real)) +
                          (d1:num) +
                          (d2:num) [108]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE
     (parse_term "x + y = z ==> (x + d1) + (y + d2):num = z + d1 + d2"))),36,49,48,56,55,54,53,60,63,107;
                          (EVEN:num->bool) ((d1:num) + (d2:num)) /\
                          ((nsum:(real->bool)->(real->num)->num)
                           {(r:real) | (real_lt:real->real->bool)
                                       ((real_of_num:num->real)0)
                                       (r:real) /\
                                       (sum:(num->bool)->(num->real)->real)
                                       (0..(m:num))
                                       (\(i:num).
                                            (real_mul:real->real->real)
                                            ((b:num->real) (i:num))
                                            ((real_pow:real->num->real)
                                             (r:real)
                                            (i:num))) =
                                       (real_of_num:num->real)0}
                           (\(r:real).
                                (multiplicity:(real->real)->real->num)
                                (\(x:real).
                                     (sum:(num->bool)->(num->real)->real)
                                     (0..(m:num))
                                     (\(i:num).
                                          (real_mul:real->real->real)
                                          ((b:num->real) (i:num))
                                          ((real_pow:real->num->real)
                                           (x:real)
                                          (i:num))))
                                (r:real)) +
                           (d1:num)) +
                          (multiplicity:(real->real)->real->num)
                          (\(x:real).
                               (sum:(num->bool)->(num->real)->real)
                               (0..(n:num))
                               (\(i:num).
                                    (real_mul:real->real->real)
                                    ((a:num->real) (i:num))
                                    ((real_pow:real->num->real)
                                     (x:real)
                                    (i:num))))
                          (r:real) +
                          (d2:num) =
                          (nsum:(real->bool)->(real->num)->num)
                          {(r:real) | (real_lt:real->real->bool)
                                      ((real_of_num:num->real)0)
                                      (r:real) /\
                                      (sum:(num->bool)->(num->real)->real)
                                      (0..(n:num))
                                      (\(i:num).
                                           (real_mul:real->real->real)
                                           ((a:num->real) (i:num))
                                           ((real_pow:real->num->real)
                                            (r:real)
                                           (i:num))) =
                                      (real_of_num:num->real)0}
                          (\(r:real).
                               (multiplicity:(real->real)->real->num)
                               (\(x:real).
                                    (sum:(num->bool)->(num->real)->real)
                                    (0..(n:num))
                                    (\(i:num).
                                         (real_mul:real->real->real)
                                         ((a:num->real) (i:num))
                                         ((real_pow:real->num->real)
                                          (x:real)
                                         (i:num))))
                               (r:real)) +
                          (d1:num) +
                          (d2:num) [109]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),36,49,48,56,55,54,53,60,63,64,108;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "d1 + d2:num")),36,49,48,56,55,54,53,60,63,109;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  (X_CHOOSE_THEN (parse_term "d2:num")
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))),36,49,48,56,55,54,53,61,60,62;
                      (?(d:num).
                           (EVEN:num->bool) (d:num) /\
                           (variation:(num->bool)->(num->real)->num)
                           (0..(m:num))
                           (b:num->real) =
                           (nsum:(real->bool)->(real->num)->num)
                           {(r:real) | (real_lt:real->real->bool)
                                       ((real_of_num:num->real)0)
                                       (r:real) /\
                                       (sum:(num->bool)->(num->real)->real)
                                       (0..(m:num))
                                       (\(i:num).
                                            (real_mul:real->real->real)
                                            ((b:num->real) (i:num))
                                            ((real_pow:real->num->real)
                                             (r:real)
                                            (i:num))) =
                                       (real_of_num:num->real)0}
                           (\(r:real).
                                (multiplicity:(real->real)->real->num)
                                (\(x:real).
                                     (sum:(num->bool)->(num->real)->real)
                                     (0..(m:num))
                                     (\(i:num).
                                          (real_mul:real->real->real)
                                          ((b:num->real) (i:num))
                                          ((real_pow:real->num->real)
                                           (x:real)
                                          (i:num))))
                                (r:real)) +
                           (d:num))
                      ==> (?(d:num).
                               (EVEN:num->bool) (d:num) /\
                               (variation:(num->bool)->(num->real)->num)
                               (0..(n:num))
                               (a:num->real) =
                               (nsum:(real->bool)->(real->num)->num)
                               {(r:real) | (real_lt:real->real->bool)
                                           ((real_of_num:num->real)0)
                                           (r:real) /\
                                           (sum:(num->bool)->(num->real)->real)
                                           (0..(n:num))
                                           (\(i:num).
                                                (real_mul:real->real->real)
                                                ((a:num->real) (i:num))
                                                ((real_pow:real->num->real)
                                                 (r:real)
                                                (i:num))) =
                                           (real_of_num:num->real)0}
                               (\(r:real).
                                    (multiplicity:(real->real)->real->num)
                                    (\(x:real).
                                         (sum:(num->bool)->(num->real)->real)
                                         (0..(n:num))
                                         (\(i:num).
                                              (real_mul:real->real->real)
                                              ((a:num->real) (i:num))
                                              ((real_pow:real->num->real)
                                               (x:real)
                                              (i:num))))
                                    (r:real)) +
                               (d:num)) [110]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "d1:num")
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))),36,49,48,56,55,54,53,52,59;
                      ((?(i:num).
                            (i:num) IN 0..(m:num) /\
                            ~((b:num->real) (i:num) =
                              (real_of_num:num->real)0))
                       ==> (?(d:num).
                                (EVEN:num->bool) (d:num) /\
                                (variation:(num->bool)->(num->real)->num)
                                (0..(m:num))
                                (b:num->real) =
                                (nsum:(real->bool)->(real->num)->num)
                                {(r:real) | (real_lt:real->real->bool)
                                            ((real_of_num:num->real)0)
                                            (r:real) /\
                                            (sum:(num->bool)->(num->real)->real)
                                            (0..(m:num))
                                            (\(i:num).
                                                 (real_mul:real->real->real)
                                                 ((b:num->real)
                                                 (i:num))
                                                 ((real_pow:real->num->real)
                                                  (r:real)
                                                 (i:num))) =
                                            (real_of_num:num->real)0}
                                (\(r:real).
                                     (multiplicity:(real->real)->real->num)
                                     (\(x:real).
                                          (sum:(num->bool)->(num->real)->real)
                                          (0..(m:num))
                                          (\(i:num).
                                               (real_mul:real->real->real)
                                               ((b:num->real) (i:num))
                                               ((real_pow:real->num->real)
                                                (x:real)
                                               (i:num))))
                                     (r:real)) +
                                (d:num)))
                      ==> (?(d:num).
                               (EVEN:num->bool) (d:num) /\
                               (variation:(num->bool)->(num->real)->num)
                               (0..(n:num))
                               (a:num->real) =
                               (nsum:(real->bool)->(real->num)->num)
                               {(r:real) | (real_lt:real->real->bool)
                                           ((real_of_num:num->real)0)
                                           (r:real) /\
                                           (sum:(num->bool)->(num->real)->real)
                                           (0..(n:num))
                                           (\(i:num).
                                                (real_mul:real->real->real)
                                                ((a:num->real) (i:num))
                                                ((real_pow:real->num->real)
                                                 (r:real)
                                                (i:num))) =
                                           (real_of_num:num->real)0}
                               (\(r:real).
                                    (multiplicity:(real->real)->real->num)
                                    (\(x:real).
                                         (sum:(num->bool)->(num->real)->real)
                                         (0..(n:num))
                                         (\(i:num).
                                              (real_mul:real->real->real)
                                              ((a:num->real) (i:num))
                                              ((real_pow:real->num->real)
                                               (x:real)
                                              (i:num))))
                                    (r:real)) +
                               (d:num)) [111]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),36,49,48,56,55,54,53,52,58,110;
                      (!(a:num->real).
                           (?(i:num).
                                (i:num) IN 0..(m:num) /\
                                ~((a:num->real) (i:num) =
                                  (real_of_num:num->real)0))
                           ==> (?(d:num).
                                    (EVEN:num->bool) (d:num) /\
                                    (variation:(num->bool)->(num->real)->num)
                                    (0..(m:num))
                                    (a:num->real) =
                                    (nsum:(real->bool)->(real->num)->num)
                                    {(r:real) | (real_lt:real->real->bool)
                                                ((real_of_num:num->real)0)
                                                (r:real) /\
                                                (sum:(num->bool)->(num->real)->real)
                                                (0..(m:num))
                                                (\(i:num).
                                                     (real_mul:real->real->real)
                                                     ((a:num->real)
                                                     (i:num))
                                                     ((real_pow:real->num->real)
                                                      (r:real)
                                                     (i:num))) =
                                                (real_of_num:num->real)0}
                                    (\(r:real).
                                         (multiplicity:(real->real)->real->num)
                                         (\(x:real).
                                              (sum:(num->bool)->(num->real)->real)
                                              (0..(m:num))
                                              (\(i:num).
                                                   (real_mul:real->real->real)
                                                   ((a:num->real)
                                                   (i:num))
                                                   ((real_pow:real->num->real)
                                                    (x:real)
                                                   (i:num))))
                                         (r:real)) +
                                    (d:num)))
                      ==> (?(d:num).
                               (EVEN:num->bool) (d:num) /\
                               (variation:(num->bool)->(num->real)->num)
                               (0..(n:num))
                               (a:num->real) =
                               (nsum:(real->bool)->(real->num)->num)
                               {(r:real) | (real_lt:real->real->bool)
                                           ((real_of_num:num->real)0)
                                           (r:real) /\
                                           (sum:(num->bool)->(num->real)->real)
                                           (0..(n:num))
                                           (\(i:num).
                                                (real_mul:real->real->real)
                                                ((a:num->real) (i:num))
                                                ((real_pow:real->num->real)
                                                 (r:real)
                                                (i:num))) =
                                           (real_of_num:num->real)0}
                               (\(r:real).
                                    (multiplicity:(real->real)->real->num)
                                    (\(x:real).
                                         (sum:(num->bool)->(num->real)->real)
                                         (0..(n:num))
                                         (\(i:num).
                                              (real_mul:real->real->real)
                                              ((a:num->real) (i:num))
                                              ((real_pow:real->num->real)
                                               (x:real)
                                              (i:num))))
                                    (r:real)) +
                               (d:num)) [112]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "b:num->real")))),36,49,48,56,55,54,53,52,111;
                      ((m:num) < (n:num)
                       ==> (!(a:num->real).
                                (?(i:num).
                                     (i:num) IN 0..(m:num) /\
                                     ~((a:num->real) (i:num) =
                                       (real_of_num:num->real)0))
                                ==> (?(d:num).
                                         (EVEN:num->bool) (d:num) /\
                                         (variation:(num->bool)->(num->real)->num)
                                         (0..(m:num))
                                         (a:num->real) =
                                         (nsum:(real->bool)->(real->num)->num)
                                         {(r:real) | (real_lt:real->real->bool)
                                                     ((real_of_num:num->real)0)
                                                     (r:real) /\
                                                     (sum:(num->bool)->(num->real)->real)
                                                     (0..(m:num))
                                                     (\(i:num).
                                                          (real_mul:real->real->real)
                                                          ((a:num->real)
                                                          (i:num))
                                                          ((real_pow:real->num->real)
                                                           (r:real)
                                                          (i:num))) =
                                                     (real_of_num:num->real)0}
                                         (\(r:real).
                                              (multiplicity:(real->real)->real->num)
                                              (\(x:real).
                                                   (sum:(num->bool)->(num->real)->real)
                                                   (0..(m:num))
                                                   (\(i:num).
                                                        (real_mul:real->real->real)
                                                        ((a:num->real)
                                                        (i:num))
                                                        ((real_pow:real->num->real)
                                                         (x:real)
                                                        (i:num))))
                                              (r:real)) +
                                         (d:num))))
                      ==> (?(d:num).
                               (EVEN:num->bool) (d:num) /\
                               (variation:(num->bool)->(num->real)->num)
                               (0..(n:num))
                               (a:num->real) =
                               (nsum:(real->bool)->(real->num)->num)
                               {(r:real) | (real_lt:real->real->bool)
                                           ((real_of_num:num->real)0)
                                           (r:real) /\
                                           (sum:(num->bool)->(num->real)->real)
                                           (0..(n:num))
                                           (\(i:num).
                                                (real_mul:real->real->real)
                                                ((a:num->real) (i:num))
                                                ((real_pow:real->num->real)
                                                 (r:real)
                                                (i:num))) =
                                           (real_of_num:num->real)0}
                               (\(r:real).
                                    (multiplicity:(real->real)->real->num)
                                    (\(x:real).
                                         (sum:(num->bool)->(num->real)->real)
                                         (0..(n:num))
                                         (\(i:num).
                                              (real_mul:real->real->real)
                                              ((a:num->real) (i:num))
                                              ((real_pow:real->num->real)
                                               (x:real)
                                              (i:num))))
                                    (r:real)) +
                               (d:num)) [113]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),36,49,48,56,55,54,53,52,56,112;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "m:num")))),5,36,49,48,56,55,54,53,52,113;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)),5,36,49,48,51;
                  !(b:num->real) (m:num).
                      (m:num) < (n:num) /\
                      ~((b:num->real) (m:num) =
                        (real_of_num:num->real)0) /\
                      (!(x:real).
                           (sum:(num->bool)->(num->real)->real)
                           (0..(n:num))
                           (\(i:num).
                                (real_mul:real->real->real)
                                ((a:num->real) (i:num))
                                ((real_pow:real->num->real) (x:real)
                                (i:num))) =
                           (real_mul:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_sub:real->real->real) (x:real)
                            (r:real))
                           ((multiplicity:(real->real)->real->num)
                            (\(x:real).
                                 (sum:(num->bool)->(num->real)->real)
                                 (0..(n:num))
                                 (\(i:num).
                                      (real_mul:real->real->real)
                                      ((a:num->real) (i:num))
                                      ((real_pow:real->num->real)
                                       (x:real)
                                      (i:num))))
                           (r:real)))
                           ((sum:(num->bool)->(num->real)->real)
                            (0..(m:num))
                           (\(i:num).
                                (real_mul:real->real->real)
                                ((b:num->real) (i:num))
                                ((real_pow:real->num->real) (x:real)
                                (i:num))))) /\
                      ~((sum:(num->bool)->(num->real)->real)
                        (0..(m:num))
                        (\(j:num).
                             (real_mul:real->real->real)
                             ((b:num->real) (j:num))
                             ((real_pow:real->num->real) (r:real)
                             (j:num))) =
                        (real_of_num:num->real)0) /\
                      (?(d:num).
                           (EVEN:num->bool) (d:num) /\
                           (variation:(num->bool)->(num->real)->num)
                           (0..(n:num))
                           (a:num->real) =
                           (variation:(num->bool)->(num->real)->num)
                           (0..(m:num))
                           (b:num->real) +
                           (multiplicity:(real->real)->real->num)
                           (\(x:real).
                                (sum:(num->bool)->(num->real)->real)
                                (0..(n:num))
                                (\(i:num).
                                     (real_mul:real->real->real)
                                     ((a:num->real) (i:num))
                                     ((real_pow:real->num->real)
                                      (x:real)
                                     (i:num))))
                           (r:real) +
                           (d:num))
                      ==> (?(d:num).
                               (EVEN:num->bool) (d:num) /\
                               (variation:(num->bool)->(num->real)->num)
                               (0..(n:num))
                               (a:num->real) =
                               (nsum:(real->bool)->(real->num)->num)
                               {(r:real) | (real_lt:real->real->bool)
                                           ((real_of_num:num->real)0)
                                           (r:real) /\
                                           (sum:(num->bool)->(num->real)->real)
                                           (0..(n:num))
                                           (\(i:num).
                                                (real_mul:real->real->real)
                                                ((a:num->real) (i:num))
                                                ((real_pow:real->num->real)
                                                 (r:real)
                                                (i:num))) =
                                           (real_of_num:num->real)0}
                               (\(r:real).
                                    (multiplicity:(real->real)->real->num)
                                    (\(x:real).
                                         (sum:(num->bool)->(num->real)->real)
                                         (0..(n:num))
                                         (\(i:num).
                                              (real_mul:real->real->real)
                                              ((a:num->real) (i:num))
                                              ((real_pow:real->num->real)
                                               (x:real)
                                              (i:num))))
                                    (r:real)) +
                               (d:num)) [114]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "b:num->real"; parse_term "m:num"]),5,36,49,48,50;
                  (~((a:num->real) (n:num) = (real_of_num:num->real)0) /\
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (r:real) /\
                   (sum:(num->bool)->(num->real)->real) (0..(n:num))
                   (\(i:num).
                        (real_mul:real->real->real)
                        ((a:num->real) (i:num))
                        ((real_pow:real->num->real) (r:real) (i:num))) =
                   (real_of_num:num->real)0
                   ==> (?(b:num->real) (m:num).
                            (m:num) < (n:num) /\
                            ~((b:num->real) (m:num) =
                              (real_of_num:num->real)0) /\
                            (!(x:real).
                                 (sum:(num->bool)->(num->real)->real)
                                 (0..(n:num))
                                 (\(i:num).
                                      (real_mul:real->real->real)
                                      ((a:num->real) (i:num))
                                      ((real_pow:real->num->real)
                                       (x:real)
                                      (i:num))) =
                                 (real_mul:real->real->real)
                                 ((real_pow:real->num->real)
                                  ((real_sub:real->real->real) (x:real)
                                  (r:real))
                                 ((multiplicity:(real->real)->real->num)
                                  (\(x:real).
                                       (sum:(num->bool)->(num->real)->real)
                                       (0..(n:num))
                                       (\(i:num).
                                            (real_mul:real->real->real)
                                            ((a:num->real) (i:num))
                                            ((real_pow:real->num->real)
                                             (x:real)
                                            (i:num))))
                                 (r:real)))
                                 ((sum:(num->bool)->(num->real)->real)
                                  (0..(m:num))
                                 (\(i:num).
                                      (real_mul:real->real->real)
                                      ((b:num->real) (i:num))
                                      ((real_pow:real->num->real)
                                       (x:real)
                                      (i:num))))) /\
                            ~((sum:(num->bool)->(num->real)->real)
                              (0..(m:num))
                              (\(j:num).
                                   (real_mul:real->real->real)
                                   ((b:num->real) (j:num))
                                   ((real_pow:real->num->real) (r:real)
                                   (j:num))) =
                              (real_of_num:num->real)0) /\
                            (?(d:num).
                                 (EVEN:num->bool) (d:num) /\
                                 (variation:(num->bool)->(num->real)->num)
                                 (0..(n:num))
                                 (a:num->real) =
                                 (variation:(num->bool)->(num->real)->num)
                                 (0..(m:num))
                                 (b:num->real) +
                                 (multiplicity:(real->real)->real->num)
                                 (\(x:real).
                                      (sum:(num->bool)->(num->real)->real)
                                      (0..(n:num))
                                      (\(i:num).
                                           (real_mul:real->real->real)
                                           ((a:num->real) (i:num))
                                           ((real_pow:real->num->real)
                                            (x:real)
                                           (i:num))))
                                 (r:real) +
                                 (d:num))))
                  ==> (?(d:num).
                           (EVEN:num->bool) (d:num) /\
                           (variation:(num->bool)->(num->real)->num)
                           (0..(n:num))
                           (a:num->real) =
                           (nsum:(real->bool)->(real->num)->num)
                           {(r:real) | (real_lt:real->real->bool)
                                       ((real_of_num:num->real)0)
                                       (r:real) /\
                                       (sum:(num->bool)->(num->real)->real)
                                       (0..(n:num))
                                       (\(i:num).
                                            (real_mul:real->real->real)
                                            ((a:num->real) (i:num))
                                            ((real_pow:real->num->real)
                                             (r:real)
                                            (i:num))) =
                                       (real_of_num:num->real)0}
                           (\(r:real).
                                (multiplicity:(real->real)->real->num)
                                (\(x:real).
                                     (sum:(num->bool)->(num->real)->real)
                                     (0..(n:num))
                                     (\(i:num).
                                          (real_mul:real->real->real)
                                          ((a:num->real) (i:num))
                                          ((real_pow:real->num->real)
                                           (x:real)
                                          (i:num))))
                                (r:real)) +
                           (d:num)) [115]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LEFT_IMP_EXISTS_THM]),5,36,49,48,114;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "r:real"; parse_term "n:num"; parse_term "a:num->real"]
     VARIATION_POSITIVE_ROOT_MULTIPLICITY_FACTOR)),5,36,49,48,115;
              qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),5,36,47;
              !(x:real).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  (x:real) /\
                  (sum:(num->bool)->(num->real)->real) (0..(n:num))
                  (\(i:num).
                       (real_mul:real->real->real)
                       ((a:num->real) (i:num))
                       ((real_pow:real->num->real) (x:real) (i:num))) =
                  (real_of_num:num->real)0
                  ==> (?(d:num).
                           (EVEN:num->bool) (d:num) /\
                           (variation:(num->bool)->(num->real)->num)
                           (0..(n:num))
                           (a:num->real) =
                           (nsum:(real->bool)->(real->num)->num)
                           {(r:real) | (real_lt:real->real->bool)
                                       ((real_of_num:num->real)0)
                                       (r:real) /\
                                       (sum:(num->bool)->(num->real)->real)
                                       (0..(n:num))
                                       (\(i:num).
                                            (real_mul:real->real->real)
                                            ((a:num->real) (i:num))
                                            ((real_pow:real->num->real)
                                             (r:real)
                                            (i:num))) =
                                       (real_of_num:num->real)0}
                           (\(r:real).
                                (multiplicity:(real->real)->real->num)
                                (\(x:real).
                                     (sum:(num->bool)->(num->real)->real)
                                     (0..(n:num))
                                     (\(i:num).
                                          (real_mul:real->real->real)
                                          ((a:num->real) (i:num))
                                          ((real_pow:real->num->real)
                                           (x:real)
                                          (i:num))))
                                (r:real)) +
                           (d:num)) [116]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "r:real")),5,36,46;
              (?(x:real).
                   (x:real) IN
                   {(r:real) | (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               (r:real) /\
                               (sum:(num->bool)->(num->real)->real)
                               (0..(n:num))
                               (\(i:num).
                                    (real_mul:real->real->real)
                                    ((a:num->real) (i:num))
                                    ((real_pow:real->num->real)
                                     (r:real)
                                    (i:num))) =
                               (real_of_num:num->real)0})
              ==> (?(d:num).
                       (EVEN:num->bool) (d:num) /\
                       (variation:(num->bool)->(num->real)->num)
                       (0..(n:num))
                       (a:num->real) =
                       (nsum:(real->bool)->(real->num)->num)
                       {(r:real) | (real_lt:real->real->bool)
                                   ((real_of_num:num->real)0)
                                   (r:real) /\
                                   (sum:(num->bool)->(num->real)->real)
                                   (0..(n:num))
                                   (\(i:num).
                                        (real_mul:real->real->real)
                                        ((a:num->real) (i:num))
                                        ((real_pow:real->num->real)
                                         (r:real)
                                        (i:num))) =
                                   (real_of_num:num->real)0}
                       (\(r:real).
                            (multiplicity:(real->real)->real->num)
                            (\(x:real).
                                 (sum:(num->bool)->(num->real)->real)
                                 (0..(n:num))
                                 (\(i:num).
                                      (real_mul:real->real->real)
                                      ((a:num->real) (i:num))
                                      ((real_pow:real->num->real)
                                       (x:real)
                                      (i:num))))
                            (r:real)) +
                       (d:num)) [117]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; LEFT_IMP_EXISTS_THM]),5,36,116;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]))),5,36,45,117;
            ?(d:num).
                (EVEN:num->bool) (d:num) /\
                (variation:(num->bool)->(num->real)->num) (0..(n:num))
                (a:num->real) =
                (nsum:(real->bool)->(real->num)->num)
                {(r:real) | (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            (r:real) /\
                            (sum:(num->bool)->(num->real)->real)
                            (0..(n:num))
                            (\(i:num).
                                 (real_mul:real->real->real)
                                 ((a:num->real) (i:num))
                                 ((real_pow:real->num->real) (r:real)
                                 (i:num))) =
                            (real_of_num:num->real)0}
                (\(r:real).
                     (multiplicity:(real->real)->real->num)
                     (\(x:real).
                          (sum:(num->bool)->(num->real)->real)
                          (0..(n:num))
                          (\(i:num).
                               (real_mul:real->real->real)
                               ((a:num->real) (i:num))
                               ((real_pow:real->num->real) (x:real)
                               (i:num))))
                     (r:real)) +
                (d:num) [118]
              by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC
  (parse_term "{r | &0 < r /\\ sum(0..n) (\\i. a i * r pow i) = &0} = {}")),5,36,37,44;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (K ALL_TAC)),5,36,118;
        qed
          by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "(a:num->real) n = &0")),5,7,35;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "a:num->real")),5,6;
    qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),4;
    !(n:num) (a:num->real).
    (?(i:num).
    (i:num) IN 0..(n:num) /\
    ~((a:num->real) (i:num) = (real_of_num:num->real)0))
    ==> (?(d:num).
       (EVEN:num->bool) (d:num) /\
       (variation:(num->bool)->(num->real)->num) (0..(n:num))
       (a:num->real) =
       (nsum:(real->bool)->(real->num)->num)
       {(r:real) | (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (r:real) /\
                   (sum:(num->bool)->(num->real)->real) (0..(n:num))
                   (\(i:num).
                        (real_mul:real->real->real)
                        ((a:num->real) (i:num))
                        ((real_pow:real->num->real) (r:real) (i:num))) =
                   (real_of_num:num->real)0}
       (\(r:real).
            (multiplicity:(real->real)->real->num)
            (\(x:real).
                 (sum:(num->bool)->(num->real)->real) (0..(n:num))
                 (\(i:num).
                      (real_mul:real->real->real)
                      ((a:num->real) (i:num))
                      ((real_pow:real->num->real) (x:real) (i:num))))
            (r:real)) +
       (d:num)) [119] by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC num_WF),3;
    (?(i:num).
    (i:num) IN 0..(n:num) /\
    ~((a:num->real) (i:num) = (real_of_num:num->real)0))
    ==> (?(d:num).
    (EVEN:num->bool) (d:num) /\
    (variation:(num->bool)->(num->real)->num) (0..(n:num)) (a:num->real) =
    (nsum:(real->bool)->(real->num)->num)
    {(r:real) | (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (r:real) /\
               (sum:(num->bool)->(num->real)->real) (0..(n:num))
               (\(i:num).
                    (real_mul:real->real->real) ((a:num->real) (i:num))
                    ((real_pow:real->num->real) (r:real) (i:num))) =
               (real_of_num:num->real)0}
    (\(r:real).
        (multiplicity:(real->real)->real->num)
        (\(x:real).
             (sum:(num->bool)->(num->real)->real) (0..(n:num))
             (\(i:num).
                  (real_mul:real->real->real) ((a:num->real) (i:num))
                  ((real_pow:real->num->real) (x:real) (i:num))))
        (r:real)) +
    (d:num)) [120] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY (fun t -> SPEC_TAC (t, t))
  [parse_term "a:num->real"; parse_term "n:num"]),119;
    (f:real->real) =
    (\(x:real).
    (sum:(num->bool)->(num->real)->real) (0..(n:num))
    (\(i:num).
    (real_mul:real->real->real) ((a:num->real) (i:num))
    ((real_pow:real->num->real) (x:real) (i:num))))
    ==> (?(i:num).
    (i:num) IN 0..(n:num) /\
    ~((a:num->real) (i:num) = (real_of_num:num->real)0))
    ==> (?(d:num).
    (EVEN:num->bool) (d:num) /\
    (variation:(num->bool)->(num->real)->num) (0..(n:num)) (a:num->real) =
    (nsum:(real->bool)->(real->num)->num)
    {(r:real) | (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (r:real) /\
               (f:real->real) (r:real) = (real_of_num:num->real)0}
    (\(r:real).
        (multiplicity:(real->real)->real->num) (f:real->real) (r:real)) +
    (d:num)) [121]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (fun th -> REWRITE_TAC [th])),120;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ]),121;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

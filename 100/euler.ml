(* ========================================================================= *)
(* Euler's partition theorem and other elementary partition theorems.        *)
(* ========================================================================= *)

loadt "Library/binary.ml";;

(* ------------------------------------------------------------------------- *)
(* Some lemmas.                                                              *)
(* ------------------------------------------------------------------------- *)

let NSUM_BOUND_LEMMA = Miz3_inline.prove
 (`!f a b n. nsum(a..b) f = n ==> !i. a <= i /\ i <= b ==> f(i) <= n`,
  ("@binding:100/euler.ml:11:4:NSUM_BOUND_LEMMA:0", {miz|!(f:num->num) (a:num) (b:num) (n:num).
    (nsum:(num->bool)->(num->num)->num) ((a:num)..(b:num)) (f:num->num) =
    (n:num)
    ==> (!(i:num).
             (a:num) <= (i:num) /\ (i:num) <= (b:num)
             ==> (f:num->num) (i:num) <= (n:num)) [1]
proof
  !(a:num) (b:num) (n:num) (f:num->num).
      (nsum:(num->bool)->(num->num)->num) ((a:num)..(b:num))
      (f:num->num) =
      (n:num)
      ==> (!(i:num).
               (a:num) <= (i:num) /\ (i:num) <= (b:num)
               ==> (f:num->num) (i:num) <= (n:num)) [2]
  proof
    let a b n be num;
    let f be num->num;
    (nsum:(num->bool)->(num->num)->num) ((a:num)..(b:num)) (f:num->num) =
    (n:num)
    ==> (!(i:num).
             (a:num) <= (i:num) /\ (i:num) <= (b:num)
             ==> (f:num->num) (i:num) <= (n:num)) [3]
    proof
      assume (nsum:(num->bool)->(num->num)->num) ((a:num)..(b:num))
             (f:num->num) =
             (n:num) [4];
      (FINITE:(num->bool)->bool) ((a:num)..(b:num)) /\
      (nsum:(num->bool)->(num->num)->num) ((a:num)..(b:num))
      (f:num->num) <=
      (n:num) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [LE_REFL; FINITE_NUMSEG]),4;
      !(i:num).
          (i:num) IN (a:num)..(b:num)
          ==> (f:num->num) (i:num) <= (n:num) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC NSUM_POS_BOUND),4,5;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM IN_NUMSEG]),4,6;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let CARD_EQ_LEMMA = Miz3_inline.prove
 (`!f:A->B g s t.
        FINITE s /\ FINITE t /\
        (!x. x IN s ==> f(x) IN t) /\
        (!y. y IN t ==> g(y) IN s) /\
        (!x. x IN s ==> g(f x) = x) /\
        (!y. y IN t ==> f(g y) = y)
        ==> FINITE s /\ FINITE t /\ CARD s = CARD t`,
  ("@binding:100/euler.ml:16:4:CARD_EQ_LEMMA:0", {miz|!(f:A->B) (g:B->A) (s:A->bool) (t:B->bool).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (FINITE:(B->bool)->bool) (t:B->bool) /\
    (!(x:A). (x:A) IN (s:A->bool) ==> (f:A->B) (x:A) IN (t:B->bool)) /\
    (!(y:B). (y:B) IN (t:B->bool) ==> (g:B->A) (y:B) IN (s:A->bool)) /\
    (!(x:A).
         (x:A) IN (s:A->bool) ==> (g:B->A) ((f:A->B) (x:A)) = (x:A)) /\
    (!(y:B).
         (y:B) IN (t:B->bool) ==> (f:A->B) ((g:B->A) (y:B)) = (y:B))
    ==> (FINITE:(A->bool)->bool) (s:A->bool) /\
        (FINITE:(B->bool)->bool) (t:B->bool) /\
        (CARD:(A->bool)->num) (s:A->bool) =
        (CARD:(B->bool)->num) (t:B->bool) [1]
proof
  !(g:B->A) (f:A->B) (t:B->bool) (s:A->bool).
      (!(y:B).
           (y:B) IN (t:B->bool) ==> (f:A->B) ((g:B->A) (y:B)) = (y:B))
      ==> (!(x:A).
               (x:A) IN (s:A->bool)
               ==> (g:B->A) ((f:A->B) (x:A)) = (x:A))
      ==> (!(y:B).
               (y:B) IN (t:B->bool) ==> (g:B->A) (y:B) IN (s:A->bool))
      ==> (!(x:A).
               (x:A) IN (s:A->bool) ==> (f:A->B) (x:A) IN (t:B->bool))
      ==> (FINITE:(B->bool)->bool) (t:B->bool)
      ==> (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (FINITE:(A->bool)->bool) (s:A->bool) [2]
  proof
    let g be B->A;
    let f be A->B;
    let t be B->bool;
    let s be A->bool;
    assume !(y:B).
               (y:B) IN (t:B->bool)
               ==> (f:A->B) ((g:B->A) (y:B)) = (y:B) [3];
    assume !(x:A).
               (x:A) IN (s:A->bool)
               ==> (g:B->A) ((f:A->B) (x:A)) = (x:A) [4];
    assume !(y:B).
               (y:B) IN (t:B->bool) ==> (g:B->A) (y:B) IN (s:A->bool) [5];
    assume !(x:A).
               (x:A) IN (s:A->bool) ==> (f:A->B) (x:A) IN (t:B->bool) [6];
    assume (FINITE:(B->bool)->bool) (t:B->bool) [7];
    assume (FINITE:(A->bool)->bool) (s:A->bool) [8];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,6,5,4,3;
  !(g:B->A) (f:A->B) (s:A->bool) (t:B->bool).
      (!(y:B).
           (y:B) IN (t:B->bool) ==> (f:A->B) ((g:B->A) (y:B)) = (y:B))
      ==> (!(x:A).
               (x:A) IN (s:A->bool)
               ==> (g:B->A) ((f:A->B) (x:A)) = (x:A))
      ==> (!(y:B).
               (y:B) IN (t:B->bool) ==> (g:B->A) (y:B) IN (s:A->bool))
      ==> (!(x:A).
               (x:A) IN (s:A->bool) ==> (f:A->B) (x:A) IN (t:B->bool))
      ==> (FINITE:(B->bool)->bool) (t:B->bool)
      ==> (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (FINITE:(B->bool)->bool) (t:B->bool) [9]
  proof
    let g be B->A;
    let f be A->B;
    let s be A->bool;
    let t be B->bool;
    assume !(y:B).
               (y:B) IN (t:B->bool)
               ==> (f:A->B) ((g:B->A) (y:B)) = (y:B) [10];
    assume !(x:A).
               (x:A) IN (s:A->bool)
               ==> (g:B->A) ((f:A->B) (x:A)) = (x:A) [11];
    assume !(y:B).
               (y:B) IN (t:B->bool) ==> (g:B->A) (y:B) IN (s:A->bool) [12];
    assume !(x:A).
               (x:A) IN (s:A->bool) ==> (f:A->B) (x:A) IN (t:B->bool) [13];
    assume (FINITE:(B->bool)->bool) (t:B->bool) [14];
    assume (FINITE:(A->bool)->bool) (s:A->bool) [15];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),15,14,13,12,11,10;
  !(g:B->A) (f:A->B) (s:A->bool) (t:B->bool).
      (!(y:B).
           (y:B) IN (t:B->bool) ==> (f:A->B) ((g:B->A) (y:B)) = (y:B))
      ==> (!(x:A).
               (x:A) IN (s:A->bool)
               ==> (g:B->A) ((f:A->B) (x:A)) = (x:A))
      ==> (!(y:B).
               (y:B) IN (t:B->bool) ==> (g:B->A) (y:B) IN (s:A->bool))
      ==> (!(x:A).
               (x:A) IN (s:A->bool) ==> (f:A->B) (x:A) IN (t:B->bool))
      ==> (FINITE:(B->bool)->bool) (t:B->bool)
      ==> (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (CARD:(A->bool)->num) (s:A->bool) =
          (CARD:(B->bool)->num) (t:B->bool) [16]
  proof
    let g be B->A;
    let f be A->B;
    let s be A->bool;
    let t be B->bool;
    assume !(y:B).
               (y:B) IN (t:B->bool)
               ==> (f:A->B) ((g:B->A) (y:B)) = (y:B) [17];
    assume !(x:A).
               (x:A) IN (s:A->bool)
               ==> (g:B->A) ((f:A->B) (x:A)) = (x:A) [18];
    assume !(y:B).
               (y:B) IN (t:B->bool) ==> (g:B->A) (y:B) IN (s:A->bool) [19];
    assume !(x:A).
               (x:A) IN (s:A->bool) ==> (f:A->B) (x:A) IN (t:B->bool) [20];
    assume (FINITE:(B->bool)->bool) (t:B->bool) [21];
    assume (FINITE:(A->bool)->bool) (s:A->bool) [22];
    (FINITE:(B->bool)->bool) (t:B->bool) /\
    (!(x:B). (x:B) IN (t:B->bool) ==> (g:B->A) (x:B) IN (s:A->bool)) /\
    (!(y:A).
         (y:A) IN (s:A->bool)
         ==> (?!(x:B). (x:B) IN (t:B->bool) /\ (g:B->A) (x:B) = (y:A))) [23]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),22,21,20,19,18,17;
    ?(f:B->A).
        (FINITE:(B->bool)->bool) (t:B->bool) /\
        (!(x:B).
             (x:B) IN (t:B->bool) ==> (f:B->A) (x:B) IN (s:A->bool)) /\
        (!(y:A).
             (y:A) IN (s:A->bool)
             ==> (?!(x:B).
                      (x:B) IN (t:B->bool) /\ (f:B->A) (x:B) = (y:A))) [24]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "g:B->A")),22,21,20,19,18,17,23;
    (CARD:(A->bool)->num) (s:A->bool) =
    (CARD:(B->bool)->num) (t:B->bool) [25]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_IMAGE_INJ_EQ),22,21,20,19,18,17,24;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),22,21,20,19,18,17,25;
qed by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),2,9,16;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Breaking a number up into 2^something * odd_number.                       *)
(* ------------------------------------------------------------------------- *)

let index = define
 `index n = if n = 0 then 0 else if ODD n then 0 else SUC(index(n DIV 2))`;;

let oddpart = define
 `oddpart n = if n = 0 then 0 else if ODD n then n else oddpart(n DIV 2)`;;

let INDEX_ODDPART_WORK = Miz3_inline.prove
 (`!n. n = 2 EXP (index n) * oddpart n /\ (ODD(oddpart n) <=> ~(n = 0))`,
  ("@binding:100/euler.ml:38:4:INDEX_ODDPART_WORK:0", {miz|!(n:num).
    (n:num) =
    2 EXP (index:num->num) (n:num) * (oddpart:num->num) (n:num) /\
    (ODD:num->bool) ((oddpart:num->num) (n:num)) = ~((n:num) = 0) [1]
proof
  !(n:num).
      (!(m:num).
           (m:num) < (n:num)
           ==> (m:num) =
               2 EXP (index:num->num) (m:num) *
               (oddpart:num->num) (m:num) /\
               (ODD:num->bool) ((oddpart:num->num) (m:num)) =
               ~((m:num) = 0))
      ==> (n:num) =
          2 EXP (index:num->num) (n:num) * (oddpart:num->num) (n:num) /\
          (ODD:num->bool) ((oddpart:num->num) (n:num)) = ~((n:num) = 0) [2]
  proof
    let n be num;
    (!(m:num).
         (m:num) < (n:num)
         ==> (m:num) =
             2 EXP (index:num->num) (m:num) *
             (oddpart:num->num) (m:num) /\
             (ODD:num->bool) ((oddpart:num->num) (m:num)) =
             ~((m:num) = 0))
    ==> (n:num) =
        2 EXP (index:num->num) (n:num) * (oddpart:num->num) (n:num) /\
        (ODD:num->bool) ((oddpart:num->num) (n:num)) = ~((n:num) = 0) [3]
    proof
      assume !(m:num).
                 (m:num) < (n:num)
                 ==> (m:num) =
                     2 EXP (index:num->num) (m:num) *
                     (oddpart:num->num) (m:num) /\
                     (ODD:num->bool) ((oddpart:num->num) (m:num)) =
                     ~((m:num) = 0) [4];
      (n:num) = 0
      ==> (n:num) =
          2 EXP
          (if (n:num) = 0
           then 0
           else if (ODD:num->bool) (n:num)
                then 0
                else (SUC:num->num) ((index:num->num) ((n:num) DIV 2))) *
          (if (n:num) = 0
           then 0
           else if (ODD:num->bool) (n:num)
                then (n:num)
                else (oddpart:num->num) ((n:num) DIV 2)) /\
          (ODD:num->bool)
          (if (n:num) = 0
           then 0
           else if (ODD:num->bool) (n:num)
                then (n:num)
                else (oddpart:num->num) ((n:num) DIV 2)) =
          ~((n:num) = 0) [5]
      proof
        assume (n:num) = 0 [6];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [ARITH]),4,6;
      ~((n:num) = 0)
      ==> (n:num) =
          2 EXP
          (if (n:num) = 0
           then 0
           else if (ODD:num->bool) (n:num)
                then 0
                else (SUC:num->num) ((index:num->num) ((n:num) DIV 2))) *
          (if (n:num) = 0
           then 0
           else if (ODD:num->bool) (n:num)
                then (n:num)
                else (oddpart:num->num) ((n:num) DIV 2)) /\
          (ODD:num->bool)
          (if (n:num) = 0
           then 0
           else if (ODD:num->bool) (n:num)
                then (n:num)
                else (oddpart:num->num) ((n:num) DIV 2)) =
          ~((n:num) = 0) [7]
      proof
        assume ~((n:num) = 0) [8];
        (ODD:num->bool) (n:num)
        ==> (n:num) =
            2 EXP 0 *
            (if (T:bool)
             then (n:num)
             else (oddpart:num->num) ((n:num) DIV 2)) /\
            (ODD:num->bool)
            (if (T:bool)
             then (n:num)
             else (oddpart:num->num) ((n:num) DIV 2)) [9]
        proof
          assume (ODD:num->bool) (n:num) [10];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [ARITH; MULT_CLAUSES]),4,8,10;
        ~(ODD:num->bool) (n:num)
        ==> (n:num) =
            2 EXP (SUC:num->num) ((index:num->num) ((n:num) DIV 2)) *
            (if (F:bool)
             then (n:num)
             else (oddpart:num->num) ((n:num) DIV 2)) /\
            (ODD:num->bool)
            (if (F:bool)
             then (n:num)
             else (oddpart:num->num) ((n:num) DIV 2)) [11]
        proof
          assume ~(ODD:num->bool) (n:num) [12];
          !(m:num).
              (n:num) = 2 * (m:num)
              ==> (m:num) =
                  2 EXP (index:num->num) (m:num) *
                  (oddpart:num->num) (m:num) /\
                  (ODD:num->bool) ((oddpart:num->num) (m:num)) [13]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC
  [ARITH_RULE (parse_term "~(n = 0) /\\ n = 2 * m ==> m < n /\\ ~(m = 0)")]),4,8;
          (EVEN:num->bool) (n:num)
          ==> (n:num) =
              2 EXP (SUC:num->num) ((index:num->num) ((n:num) DIV 2)) *
              (oddpart:num->num) ((n:num) DIV 2) /\
              (ODD:num->bool) ((oddpart:num->num) ((n:num) DIV 2)) [14] by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC
  [EVEN_EXISTS;
  LEFT_IMP_EXISTS_THM;
  EXP;
  GSYM MULT_ASSOC;
  ARITH;
  ARITH_RULE (parse_term "(2 * x) DIV 2 = x");
  EQ_MULT_LCANCEL]),4,8,13;
          (n:num) =
          2 EXP (SUC:num->num) ((index:num->num) ((n:num) DIV 2)) *
          (oddpart:num->num) ((n:num) DIV 2) /\
          (ODD:num->bool) ((oddpart:num->num) ((n:num) DIV 2)) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [NOT_ODD]))),4,8,12,14;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [ARITH; MULT_CLAUSES]),4,8,12,15;
        (n:num) =
        2 EXP
        (if (ODD:num->bool) (n:num)
         then 0
         else (SUC:num->num) ((index:num->num) ((n:num) DIV 2))) *
        (if (ODD:num->bool) (n:num)
         then (n:num)
         else (oddpart:num->num) ((n:num) DIV 2)) /\
        (ODD:num->bool)
        (if (ODD:num->bool) (n:num)
         then (n:num)
         else (oddpart:num->num) ((n:num) DIV 2)) [16]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),4,8,9,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [ARITH]),4,8,16;
      (n:num) =
      2 EXP
      (if (n:num) = 0
       then 0
       else if (ODD:num->bool) (n:num)
            then 0
            else (SUC:num->num) ((index:num->num) ((n:num) DIV 2))) *
      (if (n:num) = 0
       then 0
       else if (ODD:num->bool) (n:num)
            then (n:num)
            else (oddpart:num->num) ((n:num) DIV 2)) /\
      (ODD:num->bool)
      (if (n:num) = 0
       then 0
       else if (ODD:num->bool) (n:num)
            then (n:num)
            else (oddpart:num->num) ((n:num) DIV 2)) =
      ~((n:num) = 0) [17]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n = 0")),4,5,7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [index; oddpart]),4,17;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC num_WF),2;
|miz}));;

let INDEX_ODDPART_DECOMPOSITION = Miz3_inline.prove
 (`!n. n = 2 EXP (index n) * oddpart n`,
  ("@binding:100/euler.ml:49:4:INDEX_ODDPART_DECOMPOSITION:0", {miz|!(n:num).
    (n:num) =
    2 EXP (index:num->num) (n:num) * (oddpart:num->num) (n:num) [1] by MESON_TAC [INDEX_ODDPART_WORK];
|miz}));;

let ODD_ODDPART = Miz3_inline.prove
 (`!n. ODD(oddpart n) <=> ~(n = 0)`,
  ("@binding:100/euler.ml:53:4:ODD_ODDPART:0", {miz|!(n:num). (ODD:num->bool) ((oddpart:num->num) (n:num)) = ~((n:num) = 0) [1] by MESON_TAC [INDEX_ODDPART_WORK];
|miz}));;

let ODDPART_LE = Miz3_inline.prove
 (`!n. oddpart n <= n`,
  ("@binding:100/euler.ml:57:4:ODDPART_LE:0", {miz|!(n:num). (oddpart:num->num) (n:num) <= (n:num) [1]
proof
  let n be num;
  ~(2 EXP (index:num->num) (n:num) = 0) \/
  (oddpart:num->num) (n:num) = 0 [2] by REWRITE_TAC [EXP_EQ_0; ARITH];
  1 * (oddpart:num->num) (n:num) <=
  2 EXP (index:num->num) (n:num) * (oddpart:num->num) (n:num) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LE_MULT_RCANCEL; ARITH_RULE (parse_term "1 <= n <=> ~(n = 0)")]),2;
  (oddpart:num->num) (n:num) <=
  2 EXP (index:num->num) (n:num) * (oddpart:num->num) (n:num) [4]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "1 * x <= y * x ==> x <= y * x"))),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC RAND_CONV [INDEX_ODDPART_DECOMPOSITION]),4;
|miz}));;

let INDEX_ODDPART_UNIQUE = Miz3_inline.prove
 (`!i m i' m'. ODD m /\ ODD m'
               ==> (2 EXP i * m = 2 EXP i' * m' <=> i = i' /\ m = m')`,
  ("@binding:100/euler.ml:64:4:INDEX_ODDPART_UNIQUE:0", {miz|!(i:num) (m:num) (i':num) (m':num).
    (ODD:num->bool) (m:num) /\ (ODD:num->bool) (m':num)
    ==> (2 EXP (i:num) * (m:num) = 2 EXP (i':num) * (m':num)) =
        ((i:num) = (i':num) /\ (m:num) = (m':num)) [1]
proof
  !(m''':num) (m'':num) (i:num) (i':num) (m:num) (m':num).
      (m':num) = 2 * (m''':num) + 1
      ==> (m:num) = 2 * (m'':num) + 1
      ==> (2 EXP (i:num) * (m:num) = 2 EXP (i':num) * (m':num)) =
          ((i:num) = (i':num) /\ (m:num) = (m':num)) [2]
  proof
    let m''' m'' i i' m m' be num;
    assume (m':num) = 2 * (m''':num) + 1 [3];
    assume (m:num) = 2 * (m'':num) + 1 [4];
    ((i:num) = (i':num) /\ (m'':num) = (m''':num)) =
    ((i:num) = (i':num) /\ 2 * (m'':num) + 1 = 2 * (m''':num) + 1) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),4,3;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [GSYM NUMPAIR; NUMPAIR_INJ]),4,3,5;
  !(i:num) (m:num) (i':num) (m':num).
      (?(m':num). (m:num) = 2 * (m':num) + 1) /\
      (?(m:num). (m':num) = 2 * (m:num) + 1)
      ==> (2 EXP (i:num) * (m:num) = 2 EXP (i':num) * (m':num)) =
          ((i:num) = (i':num) /\ (m:num) = (m':num)) [6]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ODD_EXISTS; ADD1]),6;
|miz}));;

let INDEX_ODDPART = Miz3_inline.prove
 (`!i m. ODD m ==> index(2 EXP i * m) = i /\ oddpart(2 EXP i * m) = m`,
  ("@binding:100/euler.ml:71:4:INDEX_ODDPART:0", {miz|!(i:num) (m:num).
    (ODD:num->bool) (m:num)
    ==> (index:num->num) (2 EXP (i:num) * (m:num)) = (i:num) /\
        (oddpart:num->num) (2 EXP (i:num) * (m:num)) = (m:num) [1]
proof
  let i m be num;
  (ODD:num->bool) (m:num)
  ==> (index:num->num) (2 EXP (i:num) * (m:num)) = (i:num) /\
      (oddpart:num->num) (2 EXP (i:num) * (m:num)) = (m:num) [2]
  proof
    assume (ODD:num->bool) (m:num) [3];
    (~((m:num) = 0)
     ==> (i:num) = (index:num->num) (2 EXP (i:num) * (m:num)) /\
         (m:num) = (oddpart:num->num) (2 EXP (i:num) * (m:num)))
    ==> (index:num->num) (2 EXP (i:num) * (m:num)) = (i:num) /\
        (oddpart:num->num) (2 EXP (i:num) * (m:num)) = (m:num) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [ODD]),3;
    ((ODD:num->bool) (m:num) /\ ~(2 EXP (i:num) * (m:num) = 0)
     ==> (i:num) = (index:num->num) (2 EXP (i:num) * (m:num)) /\
         (m:num) = (oddpart:num->num) (2 EXP (i:num) * (m:num)))
    ==> (index:num->num) (2 EXP (i:num) * (m:num)) = (i:num) /\
        (oddpart:num->num) (2 EXP (i:num) * (m:num)) = (m:num) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MULT_EQ_0; EXP_EQ_0; ARITH]),3,4;
    ((ODD:num->bool) (m:num) /\
     (ODD:num->bool) ((oddpart:num->num) (2 EXP (i:num) * (m:num)))
     ==> (2 EXP (i:num) * (m:num) =
          2 EXP (index:num->num) (2 EXP (i:num) * (m:num)) *
          (oddpart:num->num) (2 EXP (i:num) * (m:num))) =
         ((i:num) = (index:num->num) (2 EXP (i:num) * (m:num)) /\
          (m:num) = (oddpart:num->num) (2 EXP (i:num) * (m:num))))
    ==> (index:num->num) (2 EXP (i:num) * (m:num)) = (i:num) /\
        (oddpart:num->num) (2 EXP (i:num) * (m:num)) = (m:num) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM INDEX_ODDPART_DECOMPOSITION; ODD_ODDPART]),3,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (SPECL
     [parse_term "i:num";
     parse_term "m:num";
     parse_term "index(2 EXP i * m)";
     parse_term "oddpart(2 EXP i * m)"] INDEX_ODDPART_UNIQUE)),3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Partitions.                                                               *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("partitions",(12,"right"));;

let partitions = new_definition
 `p partitions n <=> (!i. ~(p i = 0) ==> 1 <= i /\ i <= n) /\
                     nsum(1..n) (\i. p(i) * i) = n`;;

let PARTITIONS_BOUND = Miz3_inline.prove
 (`!p n. p partitions n ==> !i. p(i) <= n`,
  ("@binding:100/euler.ml:89:4:PARTITIONS_BOUND:0", {miz|!(p:num->num) (n:num).
    (p:num->num) partitions (n:num)
    ==> (!(i:num). (p:num->num) (i:num) <= (n:num)) [1]
proof
  !(i:num) (n:num) (p:num->num).
      (n:num) < (p:num->num) (i:num)
      ==> (nsum:(num->bool)->(num->num)->num) (1..(n:num))
          (\(i:num). (p:num->num) (i:num) * (i:num)) =
          (n:num)
      ==> (!(i:num).
               ~((p:num->num) (i:num) = 0)
               ==> 1 <= (i:num) /\ (i:num) <= (n:num))
      ==> (F:bool) [2]
  proof
    let i n be num;
    let p be num->num;
    assume (n:num) < (p:num->num) (i:num) [3];
    assume (nsum:(num->bool)->(num->num)->num) (1..(n:num))
           (\(i:num). (p:num->num) (i:num) * (i:num)) =
           (n:num) [4];
    assume !(i:num).
               ~((p:num->num) (i:num) = 0)
               ==> 1 <= (i:num) /\ (i:num) <= (n:num) [5];
    1 <= (i:num) /\ (i:num) <= (n:num) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [ARITH_RULE (parse_term "m < n ==> ~(n = 0)")]),5,4,3;
    (i:num) <= (n:num) ==> 1 <= (i:num) ==> (F:bool) [7]
    proof
      assume (i:num) <= (n:num) [8];
      assume 1 <= (i:num) [9];
      (n:num) <=
      (nsum:(num->bool)->(num->num)->num) (1..(n:num))
      (\(j:num). if (j:num) = (i:num) then (n:num) else 0) [10]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [NSUM_DELTA; IN_NUMSEG; LE_REFL]),5,3,9,8;
      !(x:num).
          1 <= (x:num) /\ (x:num) <= (n:num)
          ==> (if (x:num) = (i:num) then (n:num) else 0) <=
              (p:num->num) (x:num) * (x:num) [11]
      proof
        let x be num;
        (x:num) = (i:num)
        ==> 1 <= (x:num) /\ (x:num) <= (n:num)
        ==> (n:num) <= (p:num->num) (x:num) * (x:num) [12]
        proof
          assume (x:num) = (i:num) [13];
          (n:num) < (p:num->num) (i:num) /\
          (p:num->num) (i:num) * 1 <= (p:num->num) (i:num) * (i:num) [14]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LE_MULT_LCANCEL]),5,3,9,8,13;
          (n:num) < (p:num->num) (i:num) * (i:num) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE (parse_term "n < p /\\ p * 1 <= p * k ==> n < p * k"))),5,3,9,8,13,14;
          (n:num) <= (p:num->num) (i:num) * (i:num) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LT_IMP_LE),5,3,9,8,13,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LE_0]),5,3,9,8,13,16;
        ~((x:num) = (i:num))
        ==> 1 <= (x:num) /\ (x:num) <= (n:num)
        ==> 0 <= (p:num->num) (x:num) * (x:num) [17]
        proof
          assume ~((x:num) = (i:num)) [18];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LE_0]),5,3,9,8,18;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (COND_CASES_TAC),5,3,9,8,12,17;
      (n:num) < (p:num->num) (i:num) /\
      (p:num->num) (i:num) * 1 <= (p:num->num) (i:num) * (i:num) [19]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [LE_MULT_LCANCEL]),5,3,9,8;
      (n:num) < (p:num->num) (i:num) * (i:num) [20]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE (parse_term "n < p /\\ p * 1 <= p * k ==> n < p * k"))),5,3,9,8,19;
      (1 <= (i:num) /\ (i:num) <= (n:num)) /\
      (if (i:num) = (i:num) then (n:num) else 0) <
      (p:num->num) (i:num) * (i:num) [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,3,9,8,20;
      ?(x:num).
          (1 <= (x:num) /\ (x:num) <= (n:num)) /\
          (if (x:num) = (i:num) then (n:num) else 0) <
          (p:num->num) (x:num) * (x:num) [22]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "i:num")),5,3,9,8,21;
      (!(x:num).
           1 <= (x:num) /\ (x:num) <= (n:num)
           ==> (if (x:num) = (i:num) then (n:num) else 0) <=
               (p:num->num) (x:num) * (x:num)) /\
      (?(x:num).
           (1 <= (x:num) /\ (x:num) <= (n:num)) /\
           (if (x:num) = (i:num) then (n:num) else 0) <
           (p:num->num) (x:num) * (x:num)) [23]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),5,3,9,8,11,22;
      (FINITE:(num->bool)->bool) (1..(n:num)) /\
      (!(x:num).
           (x:num) IN 1..(n:num)
           ==> (\(j:num). if (j:num) = (i:num) then (n:num) else 0)
               (x:num) <=
               (\(i:num). (p:num->num) (i:num) * (i:num)) (x:num)) /\
      (?(x:num).
           (x:num) IN 1..(n:num) /\
           (\(j:num). if (j:num) = (i:num) then (n:num) else 0) (x:num) <
           (\(i:num). (p:num->num) (i:num) * (i:num)) (x:num)) [24]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [FINITE_NUMSEG; IN_NUMSEG])),5,3,9,8,23;
      (nsum:(num->bool)->(num->num)->num) (1..(n:num))
      (\(j:num). if (j:num) = (i:num) then (n:num) else 0) <
      (nsum:(num->bool)->(num->num)->num) (1..(n:num))
      (\(i:num). (p:num->num) (i:num) * (i:num)) [25]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC NSUM_LT),5,3,9,8,24;
      (n:num) <=
      (nsum:(num->bool)->(num->num)->num) (1..(n:num))
      (\(j:num). if (j:num) = (i:num) then (n:num) else 0) /\
      (nsum:(num->bool)->(num->num)->num) (1..(n:num))
      (\(j:num). if (j:num) = (i:num) then (n:num) else 0) <
      (nsum:(num->bool)->(num->num)->num) (1..(n:num))
      (\(i:num). (p:num->num) (i:num) * (i:num)) [26]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),5,3,9,8,10,25;
      ?(n':num).
          (n:num) <= (n':num) /\
          (n':num) <
          (nsum:(num->bool)->(num->num)->num) (1..(n:num))
          (\(i:num). (p:num->num) (i:num) * (i:num)) [27]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "nsum(1..n) (\\j. if j = i then n else 0)")),5,3,9,8,26;
      (n:num) <
      (nsum:(num->bool)->(num->num)->num) (1..(n:num))
      (\(i:num). (p:num->num) (i:num) * (i:num)) [28]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC LET_TRANS),5,3,9,8,27;
      (F:bool) [29]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC
     (MATCH_MP (ARITH_RULE (parse_term "m = n ==> n < m ==> F"))))),5,4,3,9,8,28;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC),5,4,3,9,8,29;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "1 <= i /\\ i <= n") STRIP_ASSUME_TAC),5,4,3,6,7;
  !(p:num->num) (n:num).
      (!(i:num).
           ~((p:num->num) (i:num) = 0)
           ==> 1 <= (i:num) /\ (i:num) <= (n:num)) /\
      (nsum:(num->bool)->(num->num)->num) (1..(n:num))
      (\(i:num). (p:num->num) (i:num) * (i:num)) =
      (n:num)
      ==> (!(i:num). ~((n:num) < (p:num->num) (i:num))) [30]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
  !(p:num->num) (n:num).
      (p:num->num) partitions (n:num)
      ==> (!(i:num). ~((n:num) < (p:num->num) (i:num))) [31]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [partitions]),30;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM NOT_LT]),31;
|miz}));;

let FINITE_PARTITIONS_LEMMA = Miz3_inline.prove
 (`!m n. FINITE {p | (!i. p(i) <= n) /\ !i. m <= i ==> p(i) = 0}`,
  ("@binding:100/euler.ml:107:4:FINITE_PARTITIONS_LEMMA:0", {miz|!(m:num) (n:num).
    (FINITE:((num->num)->bool)->bool)
    {(p:num->num) | (!(i:num). (p:num->num) (i:num) <= (n:num)) /\
                    (!(i:num).
                         (m:num) <= (i:num)
                         ==> (p:num->num) (i:num) = 0)} [1]
proof
  !(n:num).
      (FINITE:((num->num)->bool)->bool)
      {(p:num->num) | (!(i:num). (p:num->num) (i:num) <= (n:num)) /\
                      (!(i:num).
                           0 <= (i:num) ==> (p:num->num) (i:num) = 0)} [2]
  proof
    let n be num;
    !(x:num->num).
        (!(i:num). (x:num->num) (i:num) = 0) =
        (x:num->num) =
        (\(n:num). 0) [3] by REWRITE_TAC [FUN_EQ_THM];
    {(p:num->num) | !(i:num). (p:num->num) (i:num) = 0} =
    {(\(n:num). 0)} [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_SING]),3;
    (FINITE:((num->num)->bool)->bool)
    {(p:num->num) | !(i:num). (p:num->num) (i:num) = 0} [5] by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term "{p | !i:num. p i = 0} = {(\\n. 0)}")
  (fun th -> SIMP_TAC [th; FINITE_RULES])),4;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [LE_0; TAUT (parse_term "a /\\ b <=> ~(b ==> ~a)")]),5;
  !(m:num).
      (!(n:num).
           (FINITE:((num->num)->bool)->bool)
           {(p:num->num) | (!(i:num). (p:num->num) (i:num) <= (n:num)) /\
                           (!(i:num).
                                (m:num) <= (i:num)
                                ==> (p:num->num) (i:num) = 0)})
      ==> (!(n:num).
               (FINITE:((num->num)->bool)->bool)
               {(p:num->num) | (!(i:num).
                                    (p:num->num) (i:num) <= (n:num)) /\
                               (!(i:num).
                                    (SUC:num->num) (m:num) <= (i:num)
                                    ==> (p:num->num) (i:num) = 0)}) [6]
  proof
    let m be num;
    assume !(n:num).
               (FINITE:((num->num)->bool)->bool)
               {(p:num->num) | (!(i:num).
                                    (p:num->num) (i:num) <= (n:num)) /\
                               (!(i:num).
                                    (m:num) <= (i:num)
                                    ==> (p:num->num) (i:num) = 0)} [7];
    !(n:num).
        (FINITE:((num->num)->bool)->bool)
        {(p:num->num) | (!(i:num). (p:num->num) (i:num) <= (n:num)) /\
                        (!(i:num).
                             (SUC:num->num) (m:num) <= (i:num)
                             ==> (p:num->num) (i:num) = 0)} [8]
    proof
      let n be num;
      !(p:num->num).
          ((!(i:num). (p:num->num) (i:num) <= (n:num)) /\
           (!(i:num).
                (SUC:num->num) (m:num) <= (i:num)
                ==> (p:num->num) (i:num) = 0)) =
          (?(p1:num) (p2:num->num).
               (p:num->num) =
               (\(j:num).
                    if (j:num) = (m:num)
                    then (p1:num)
                    else (p2:num->num) (j:num)) /\
               (?(a:num) (p:num->num).
                    ((a:num) IN 0..(n:num) /\
                     (!(i:num). (p:num->num) (i:num) <= (n:num)) /\
                     (!(i:num).
                          (m:num) <= (i:num)
                          ==> (p:num->num) (i:num) = 0)) /\
                    (p1:num),(p2:num->num) = (a:num),(p:num->num))) [9]
      proof
        let p be num->num;
        (!(i:num).
             (SUC:num->num) (m:num) <= (i:num)
             ==> (p:num->num) (i:num) = 0)
        ==> (!(i:num). (p:num->num) (i:num) <= (n:num))
        ==> (?(p1:num) (p2:num->num).
                 (p:num->num) =
                 (\(j:num).
                      if (j:num) = (m:num)
                      then (p1:num)
                      else (p2:num->num) (j:num)) /\
                 (?(a:num) (p:num->num).
                      ((a:num) IN 0..(n:num) /\
                       (!(i:num). (p:num->num) (i:num) <= (n:num)) /\
                       (!(i:num).
                            (m:num) <= (i:num)
                            ==> (p:num->num) (i:num) = 0)) /\
                      (p1:num),(p2:num->num) = (a:num),(p:num->num))) [10]
        proof
          assume !(i:num).
                     (SUC:num->num) (m:num) <= (i:num)
                     ==> (p:num->num) (i:num) = 0 [11];
          assume !(i:num). (p:num->num) (i:num) <= (n:num) [12];
          !(x:num).
              (p:num->num) (x:num) =
              (if (x:num) = (m:num)
               then (p:num->num) (m:num)
               else if (x:num) = (m:num)
                    then 0
                    else (p:num->num) (x:num)) [13]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC []),7,12,11;
          (p:num->num) (m:num) <= (n:num) /\
          (!(i:num).
               (if (i:num) = (m:num) then 0 else (p:num->num) (i:num)) <=
               (n:num)) /\
          (!(i:num).
               (m:num) <= (i:num)
               ==> (if (i:num) = (m:num)
                    then 0
                    else (p:num->num) (i:num)) =
                   0) [14]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC
  [LE; ARITH_RULE (parse_term "m <= i /\\ ~(i = m) ==> SUC m <= i")]),7,12,11;
          ?(p':num->num) (a:num).
              (p:num->num) (m:num),
              (\(i:num).
                   if (i:num) = (m:num)
                   then 0
                   else (p:num->num) (i:num)) =
              (a:num),(p':num->num) /\
              (a:num) IN 0..(n:num) /\
              (!(i:num). (p':num->num) (i:num) <= (n:num)) /\
              (!(i:num).
                   (m:num) <= (i:num) ==> (p':num->num) (i:num) = 0) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [PAIR_EQ; UNWIND_THM1; GSYM CONJ_ASSOC; IN_NUMSEG; LE_0]),7,12,11,14;
          ?(a:num) (p':num->num).
              (p:num->num) (m:num),
              (\(i:num).
                   if (i:num) = (m:num)
                   then 0
                   else (p:num->num) (i:num)) =
              (a:num),(p':num->num) /\
              (a:num) IN 0..(n:num) /\
              (!(i:num). (p':num->num) (i:num) <= (n:num)) /\
              (!(i:num).
                   (m:num) <= (i:num) ==> (p':num->num) (i:num) = 0) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [SWAP_EXISTS_THM]),7,12,11,15;
          ?(a:num) (p':num->num).
              ((a:num) IN 0..(n:num) /\
               (!(i:num). (p':num->num) (i:num) <= (n:num)) /\
               (!(i:num).
                    (m:num) <= (i:num) ==> (p':num->num) (i:num) = 0)) /\
              (p:num->num) (m:num),
              (\(i:num).
                   if (i:num) = (m:num)
                   then 0
                   else (p:num->num) (i:num)) =
              (a:num),(p':num->num) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [CONJ_SYM]),7,12,11,16;
          (!(x:num).
               (p:num->num) (x:num) =
               (if (x:num) = (m:num)
                then (p:num->num) (m:num)
                else if (x:num) = (m:num)
                     then 0
                     else (p:num->num) (x:num))) /\
          (?(a:num) (p':num->num).
               ((a:num) IN 0..(n:num) /\
                (!(i:num). (p':num->num) (i:num) <= (n:num)) /\
                (!(i:num).
                     (m:num) <= (i:num) ==> (p':num->num) (i:num) = 0)) /\
               (p:num->num) (m:num),
               (\(i:num).
                    if (i:num) = (m:num)
                    then 0
                    else (p:num->num) (i:num)) =
               (a:num),(p':num->num)) [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),7,12,11,13,17;
          (p:num->num) =
          (\(j:num).
               if (j:num) = (m:num)
               then (p:num->num) (m:num)
               else (\(i:num).
                         if (i:num) = (m:num)
                         then 0
                         else (p:num->num) (i:num))
                    (j:num)) /\
          (?(a:num) (p':num->num).
               ((a:num) IN 0..(n:num) /\
                (!(i:num). (p':num->num) (i:num) <= (n:num)) /\
                (!(i:num).
                     (m:num) <= (i:num) ==> (p':num->num) (i:num) = 0)) /\
               (p:num->num) (m:num),
               (\(i:num).
                    if (i:num) = (m:num)
                    then 0
                    else (p:num->num) (i:num)) =
               (a:num),(p':num->num)) [19]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM])),7,12,11,18;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "(p:num->num) m";
  parse_term "\\i:num. if i = m then 0 else p i"]),7,12,11,19;
        (!(i:num). (p:num->num) (i:num) <= (n:num)) /\
        (!(i:num).
             (SUC:num->num) (m:num) <= (i:num)
             ==> (p:num->num) (i:num) = 0)
        ==> (?(p1:num) (p2:num->num).
                 (p:num->num) =
                 (\(j:num).
                      if (j:num) = (m:num)
                      then (p1:num)
                      else (p2:num->num) (j:num)) /\
                 (?(a:num) (p:num->num).
                      ((a:num) IN 0..(n:num) /\
                       (!(i:num). (p:num->num) (i:num) <= (n:num)) /\
                       (!(i:num).
                            (m:num) <= (i:num)
                            ==> (p:num->num) (i:num) = 0)) /\
                      (p1:num),(p2:num->num) = (a:num),(p:num->num))) [20]
          by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),7,10;
        !(a:num) (q:num->num).
            (p:num->num) =
            (\(j:num).
                 if (j:num) = (m:num)
                 then (a:num)
                 else (q:num->num) (j:num)) /\
            (?(a':num) (p:num->num).
                 ((a':num) IN 0..(n:num) /\
                  (!(i:num). (p:num->num) (i:num) <= (n:num)) /\
                  (!(i:num).
                       (m:num) <= (i:num) ==> (p:num->num) (i:num) = 0)) /\
                 (a:num),(q:num->num) = (a':num),(p:num->num))
            ==> (!(i:num). (p:num->num) (i:num) <= (n:num)) /\
                (!(i:num).
                     (SUC:num->num) (m:num) <= (i:num)
                     ==> (p:num->num) (i:num) = 0) [21]
        proof
          let a be num;
          let q be num->num;
          (p:num->num) =
          (\(j:num).
               if (j:num) = (m:num)
               then (a:num)
               else (q:num->num) (j:num))
          ==> (?(a':num) (p:num->num).
                   ((a':num) IN 0..(n:num) /\
                    (!(i:num). (p:num->num) (i:num) <= (n:num)) /\
                    (!(i:num).
                         (m:num) <= (i:num)
                         ==> (p:num->num) (i:num) = 0)) /\
                   (a:num),(q:num->num) = (a':num),(p:num->num))
          ==> (!(i:num). (p:num->num) (i:num) <= (n:num)) /\
              (!(i:num).
                   (SUC:num->num) (m:num) <= (i:num)
                   ==> (p:num->num) (i:num) = 0) [22]
          proof
            assume (p:num->num) =
                   (\(j:num).
                        if (j:num) = (m:num)
                        then (a:num)
                        else (q:num->num) (j:num)) [23];
            !(p:num->num) (a':num).
                (a:num),(q:num->num) = (a':num),(p:num->num)
                ==> (!(i:num).
                         (m:num) <= (i:num)
                         ==> (p:num->num) (i:num) = 0)
                ==> (!(i:num). (p:num->num) (i:num) <= (n:num))
                ==> (a':num) <= (n:num)
                ==> 0 <= (a':num)
                ==> (!(i:num).
                         (if (i:num) = (m:num)
                          then (a:num)
                          else (q:num->num) (i:num)) <=
                         (n:num)) /\
                    (!(i:num).
                         (SUC:num->num) (m:num) <= (i:num)
                         ==> (if (i:num) = (m:num)
                              then (a:num)
                              else (q:num->num) (i:num)) =
                             0) [24]
            proof
              let p be num->num;
              let a' be num;
              assume (a:num),(q:num->num) = (a':num),(p:num->num) [25];
              assume !(i:num).
                         (m:num) <= (i:num)
                         ==> (p:num->num) (i:num) = 0 [26];
              assume !(i:num). (p:num->num) (i:num) <= (n:num) [27];
              assume (a':num) <= (n:num) [28];
              assume 0 <= (a':num) [29];
              (!(i:num).
                   (m:num) <= (i:num) ==> (q:num->num) (i:num) = 0)
              ==> (!(i:num). (q:num->num) (i:num) <= (n:num))
              ==> (a:num) <= (n:num)
              ==> 0 <= (a:num)
              ==> (!(i:num).
                       (if (i:num) = (m:num)
                        then (a:num)
                        else (q:num->num) (i:num)) <=
                       (n:num)) /\
                  (!(i:num).
                       (SUC:num->num) (m:num) <= (i:num)
                       ==> (if (i:num) = (m:num)
                            then (a:num)
                            else (q:num->num) (i:num)) =
                           0) [30]
              proof
                assume !(i:num).
                           (m:num) <= (i:num)
                           ==> (q:num->num) (i:num) = 0 [31];
                assume !(i:num). (q:num->num) (i:num) <= (n:num) [32];
                assume (a:num) <= (n:num) [33];
                assume 0 <= (a:num) [34];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [ARITH_RULE (parse_term "SUC m <= i ==> m <= i /\\ ~(i = m)")]),7,34,33,32,31;
              (a':num) = (a:num) /\ (p:num->num) = (q:num->num)
              ==> (!(i:num).
                       (if (i:num) = (m:num)
                        then (a:num)
                        else (q:num->num) (i:num)) <=
                       (n:num)) /\
                  (!(i:num).
                       (SUC:num->num) (m:num) <= (i:num)
                       ==> (if (i:num) = (m:num)
                            then (a:num)
                            else (q:num->num) (i:num)) =
                           0) [35]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN SUBST_ALL_TAC)),7,29,28,27,26,30;
              (a':num),(p:num->num) = (a:num),(q:num->num)
              ==> (!(i:num).
                       (if (i:num) = (m:num)
                        then (a:num)
                        else (q:num->num) (i:num)) <=
                       (n:num)) /\
                  (!(i:num).
                       (SUC:num->num) (m:num) <= (i:num)
                       ==> (if (i:num) = (m:num)
                            then (a:num)
                            else (q:num->num) (i:num)) =
                           0) [36]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [PAIR_EQ]),7,29,28,27,26,35;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC SYM)),7,29,28,27,26,25,36;
            (?(a':num) (p:num->num).
                 ((0 <= (a':num) /\ (a':num) <= (n:num)) /\
                  (!(i:num). (p:num->num) (i:num) <= (n:num)) /\
                  (!(i:num).
                       (m:num) <= (i:num) ==> (p:num->num) (i:num) = 0)) /\
                 (a:num),(q:num->num) = (a':num),(p:num->num))
            ==> (!(i:num).
                     (if (i:num) = (m:num)
                      then (a:num)
                      else (q:num->num) (i:num)) <=
                     (n:num)) /\
                (!(i:num).
                     (SUC:num->num) (m:num) <= (i:num)
                     ==> (if (i:num) = (m:num)
                          then (a:num)
                          else (q:num->num) (i:num)) =
                         0) [37]
              by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),7,24;
            (?(a':num) (p:num->num).
                 ((a':num) IN 0..(n:num) /\
                  (!(i:num). (p:num->num) (i:num) <= (n:num)) /\
                  (!(i:num).
                       (m:num) <= (i:num) ==> (p:num->num) (i:num) = 0)) /\
                 (a:num),(q:num->num) = (a':num),(p:num->num))
            ==> (!(i:num).
                     (\(j:num).
                          if (j:num) = (m:num)
                          then (a:num)
                          else (q:num->num) (j:num))
                     (i:num) <=
                     (n:num)) /\
                (!(i:num).
                     (SUC:num->num) (m:num) <= (i:num)
                     ==> (\(j:num).
                              if (j:num) = (m:num)
                              then (a:num)
                              else (q:num->num) (j:num))
                         (i:num) =
                         0) [38]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_NUMSEG])),7,37;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM SUBST_ALL_TAC),7,23,38;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),7,22;
        !(p1:num) (p2:num->num).
            (p:num->num) =
            (\(j:num).
                 if (j:num) = (m:num)
                 then (p1:num)
                 else (p2:num->num) (j:num)) /\
            (?(a:num) (p:num->num).
                 ((a:num) IN 0..(n:num) /\
                  (!(i:num). (p:num->num) (i:num) <= (n:num)) /\
                  (!(i:num).
                       (m:num) <= (i:num) ==> (p:num->num) (i:num) = 0)) /\
                 (p1:num),(p2:num->num) = (a:num),(p:num->num))
            ==> (!(i:num). (p:num->num) (i:num) <= (n:num)) /\
                (!(i:num).
                     (SUC:num->num) (m:num) <= (i:num)
                     ==> (p:num->num) (i:num) = 0) [39]
          by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY X_GEN_TAC [parse_term "a:num"; parse_term "q:num->num"]),7,21;
        (?(p1:num) (p2:num->num).
             (p:num->num) =
             (\(j:num).
                  if (j:num) = (m:num)
                  then (p1:num)
                  else (p2:num->num) (j:num)) /\
             (?(a:num) (p:num->num).
                  ((a:num) IN 0..(n:num) /\
                   (!(i:num). (p:num->num) (i:num) <= (n:num)) /\
                   (!(i:num).
                        (m:num) <= (i:num) ==> (p:num->num) (i:num) = 0)) /\
                  (p1:num),(p2:num->num) = (a:num),(p:num->num)))
        ==> (!(i:num). (p:num->num) (i:num) <= (n:num)) /\
            (!(i:num).
                 (SUC:num->num) (m:num) <= (i:num)
                 ==> (p:num->num) (i:num) = 0) [40]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),7,39;
      qed by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),7,20,40;
      !(x:num->num).
          ((!(i:num). (x:num->num) (i:num) <= (n:num)) /\
           (!(i:num).
                (SUC:num->num) (m:num) <= (i:num)
                ==> (x:num->num) (i:num) = 0)) =
          (?(p1:num) (p2:num->num).
               (x:num->num) =
               (\(j:num).
                    if (j:num) = (m:num)
                    then (p1:num)
                    else (p2:num->num) (j:num)) /\
               (?(a:num) (p:num->num).
                    ((a:num) IN 0..(n:num) /\
                     (!(i:num). (p:num->num) (i:num) <= (n:num)) /\
                     (!(i:num).
                          (m:num) <= (i:num)
                          ==> (p:num->num) (i:num) = 0)) /\
                    (p1:num),(p2:num->num) = (a:num),(p:num->num))) [41]
        by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "p:num->num")),7,9;
      {(p:num->num) | (!(i:num). (p:num->num) (i:num) <= (n:num)) /\
                      (!(i:num).
                           (SUC:num->num) (m:num) <= (i:num)
                           ==> (p:num->num) (i:num) = 0)} =
      (IMAGE:(num#(num->num)->num->num)->(num#(num->num)->bool)->(num->num)->bool)
      (\((a:num),(p:num->num)) (j:num).
           if (j:num) = (m:num) then (a:num) else (p:num->num) (j:num))
      {(a:num),(p:num->num) | (a:num) IN 0..(n:num) /\
                              (p:num->num) IN
                              {(p:num->num) | (!(i:num).
                                                   (p:num->num) (i:num) <=
                                                   (n:num)) /\
                                              (!(i:num).
                                                   (m:num) <= (i:num)
                                                   ==> (p:num->num)
                                                       (i:num) =
                                                       0)}} [42]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_IMAGE; EXISTS_PAIR_THM]),7,41;
      (FINITE:((num->num)->bool)->bool)
      {(p:num->num) | (!(i:num). (p:num->num) (i:num) <= (n:num)) /\
                      (!(i:num).
                           (SUC:num->num) (m:num) <= (i:num)
                           ==> (p:num->num) (i:num) = 0)} [43]
        by MIZ3_HOL_BRANCHES [""] 1 (SUBGOAL_THEN
  (parse_term
     "{p | (!i. p i <= n) /\\ (!i. SUC m <= i ==> p i = 0)} =\n    IMAGE (\\(a,p) j. if j = m then a else p(j))\n        {a,p | a IN 0..n /\\\n               p IN {p | (!i. p i <= n) /\\ (!i. m <= i ==> p i = 0)}}")
  (fun t -> ASM_SIMP_TAC [t; FINITE_IMAGE; FINITE_PRODUCT; FINITE_NUMSEG])),7,42;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),7,43;
  qed by MIZ3_HOL_BRANCHES [""] 1 (GEN_TAC),7,8;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,6;
|miz}));;

let FINITE_PARTITIONS = Miz3_inline.prove
 (`!n. FINITE {p | p partitions n}`,
  ("@binding:100/euler.ml:138:4:FINITE_PARTITIONS:0", {miz|!(n:num).
    (FINITE:((num->num)->bool)->bool)
    {(p:num->num) | (p:num->num) partitions (n:num)} [1]
proof
  let n be num;
  !(x:num->num).
      (!(i:num).
           ~((x:num->num) (i:num) = 0)
           ==> 1 <= (i:num) /\ (i:num) <= (n:num)) /\
      (nsum:(num->bool)->(num->num)->num) (1..(n:num))
      (\(i:num). (x:num->num) (i:num) * (i:num)) =
      (n:num)
      ==> (!(i:num). (n:num) < (i:num) ==> (x:num->num) (i:num) = 0) [2]
    by MESON_TAC [NOT_LE];
  !(x:num->num).
      (x:num->num) partitions (n:num)
      ==> (!(i:num).
               (SUC:num->num) (n:num) <= (i:num)
               ==> (x:num->num) (i:num) = 0) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [partitions; LE_SUC_LT]),2;
  ((((/\) :bool->bool->bool)
    ((FINITE :((num->num)->bool)->bool)
     ((GSPEC :((num->num)->bool)->(num->num)->bool)
      (\(v :num->num).
       (((?) :((num->num)->bool)->bool)
        (\(p :num->num).
         ((((SETSPEC :(num->num)->bool->(num->num)->bool)
            (v :num->num))
           ((((/\) :bool->bool->bool)
             (((!) :(num->bool)->bool)
              (\(i :num).
               ((((<=) :num->num->bool) ((p :num->num) (i :num)))
                (n :num)))))
            (((!) :(num->bool)->bool)
             (\(i :num).
              ((((==>) :bool->bool->bool)
                ((((<=) :num->num->bool) ((SUC :num->num) (n :num)))
                 (i :num)))
               ((((=) :num->num->bool) ((p :num->num) (i :num)))
                ((NUMERAL :num->num) (_0 :num)))))))) (p :num->num))))))))
   ((((SUBSET) :((num->num)->bool)->((num->num)->bool)->bool)
     ((GSPEC :((num->num)->bool)->(num->num)->bool)
      (\(v :num->num).
       (((?) :((num->num)->bool)->bool)
        (\(p :num->num).
         ((((SETSPEC :(num->num)->bool->(num->num)->bool)
            (v :num->num))
           ((((partitions) :(num->num)->num->bool) (p :num->num))
            (n :num))) (p :num->num)))))))
    ((GSPEC :((num->num)->bool)->(num->num)->bool)
     (\(v :num->num).
      (((?) :((num->num)->bool)->bool)
       (\(p :num->num).
        ((((SETSPEC :(num->num)->bool->(num->num)->bool) (v :num->num))
          ((((/\) :bool->bool->bool)
            (((!) :(num->bool)->bool)
             (\(i :num).
              ((((<=) :num->num->bool) ((p :num->num) (i :num)))
               (n :num)))))
           (((!) :(num->bool)->bool)
            (\(i :num).
             ((((==>) :bool->bool->bool)
               ((((<=) :num->num->bool) ((SUC :num->num) (n :num)))
                (i :num)))
              ((((=) :num->num->bool) ((p :num->num) (i :num)))
               ((NUMERAL :num->num) (_0 :num)))))))) (p :num->num)))))))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [FINITE_PARTITIONS_LEMMA; IN_ELIM_THM; SUBSET; PARTITIONS_BOUND]),3;
  ?(t:(num->num)->bool).
      (FINITE:((num->num)->bool)->bool) (t:(num->num)->bool) /\
      {(p:num->num) | (p:num->num) partitions (n:num)} SUBSET
      (t:(num->num)->bool) [5]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC
  (parse_term "{p | (!i. p(i) <= n) /\\ (!i. SUC n <= i ==> p(i) = 0)}")),4;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_SUBSET),5;
|miz}));;

let FINITE_SUBSET_PARTITIONS = Miz3_inline.prove
 (`!P n. FINITE {p | p partitions n /\ P p}`,
  ("@binding:100/euler.ml:145:4:FINITE_SUBSET_PARTITIONS:0", {miz|!(P:(num->num)->bool) (n:num).
    (FINITE:((num->num)->bool)->bool)
    {(p:num->num) | (p:num->num) partitions (n:num) /\
                    (P:(num->num)->bool) (p:num->num)} [1]
proof
  !(n:num) (P:(num->num)->bool).
      (FINITE:((num->num)->bool)->bool)
      {(p:num->num) | (p:num->num) partitions (n:num) /\
                      (P:(num->num)->bool) (p:num->num)} [2]
  proof
    let n be num;
    let P be (num->num)->bool;
    ((((/\) :bool->bool->bool)
    ((FINITE :((num->num)->bool)->bool)
     ((GSPEC :((num->num)->bool)->(num->num)->bool)
      (\(v :num->num).
       (((?) :((num->num)->bool)->bool)
        (\(p :num->num).
         ((((SETSPEC :(num->num)->bool->(num->num)->bool)
            (v :num->num))
           ((((partitions) :(num->num)->num->bool) (p :num->num))
            (n :num))) (p :num->num))))))))
    ((((SUBSET) :((num->num)->bool)->((num->num)->bool)->bool)
     ((GSPEC :((num->num)->bool)->(num->num)->bool)
      (\(v :num->num).
       (((?) :((num->num)->bool)->bool)
        (\(p :num->num).
         ((((SETSPEC :(num->num)->bool->(num->num)->bool)
            (v :num->num))
           ((((/\) :bool->bool->bool)
             ((((partitions) :(num->num)->num->bool) (p :num->num))
              (n :num))) ((P :(num->num)->bool) (p :num->num))))
          (p :num->num)))))))
    ((GSPEC :((num->num)->bool)->(num->num)->bool)
     (\(v :num->num).
      (((?) :((num->num)->bool)->bool)
       (\(p :num->num).
        ((((SETSPEC :(num->num)->bool->(num->num)->bool) (v :num->num))
          ((((partitions) :(num->num)->num->bool) (p :num->num))
           (n :num))) (p :num->num)))))))) [3]
      by SIMP_TAC [FINITE_PARTITIONS; IN_ELIM_THM; SUBSET];
    ?(t:(num->num)->bool).
        (FINITE:((num->num)->bool)->bool) (t:(num->num)->bool) /\
        {(p:num->num) | (p:num->num) partitions (n:num) /\
                        (P:(num->num)->bool) (p:num->num)} SUBSET
        (t:(num->num)->bool) [4]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "{p | p partitions n}")),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_SUBSET),4;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Mappings between "odd only" and "all distinct" partitions.                *)
(* ------------------------------------------------------------------------- *)

let odd_of_distinct = new_definition
 `odd_of_distinct p =
    \i. if ODD i then nsum {j | p(2 EXP j * i) = 1} (\j. 2 EXP j) else 0`;;

let distinct_of_odd = new_definition
 `distinct_of_odd p = \i. if (index i) IN bitset (p(oddpart i)) then 1 else 0`;;

(* ------------------------------------------------------------------------- *)
(* The critical properties.                                                  *)
(* ------------------------------------------------------------------------- *)

let ODD_ODD_OF_DISTINCT = Miz3_inline.prove
 (`!p i. ~(odd_of_distinct p i = 0) ==> ODD i`,
  ("@binding:100/euler.ml:166:4:ODD_ODD_OF_DISTINCT:0", {miz|!(p:num->num) (i:num).
    ~((odd_of_distinct:(num->num)->num->num) (p:num->num) (i:num) = 0)
    ==> (ODD:num->bool) (i:num) [1]
proof
  !(p:num->num) (i:num).
      ~((if (ODD:num->bool) (i:num)
         then (nsum:(num->bool)->(num->num)->num)
              {(j:num) | (p:num->num) (2 EXP (j:num) * (i:num)) = 1}
              (\(j:num). 2 EXP (j:num))
         else 0) =
        0)
      ==> (ODD:num->bool) (i:num) [2] by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [odd_of_distinct]),2;
|miz}));;

let DISTINCT_DISTINCT_OF_ODD = Miz3_inline.prove
 (`!p i. distinct_of_odd p i <= 1`,
  ("@binding:100/euler.ml:170:4:DISTINCT_DISTINCT_OF_ODD:0", {miz|!(p:num->num) (i:num).
    (distinct_of_odd:(num->num)->num->num) (p:num->num) (i:num) <= 1 [1]
proof
  !(p:num->num) (i:num).
      (if (index:num->num) (i:num) IN
          (bitset:num->num->bool)
          ((p:num->num) ((oddpart:num->num) (i:num)))
       then 1
       else 0) <=
      1 [2] by ARITH_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [distinct_of_odd]),2;
|miz}));;

let SUPPORT_ODD_OF_DISTINCT = Miz3_inline.prove
 (`!p. (!i. ~(p i = 0) ==> i <= n)
       ==> !i. ~(odd_of_distinct p i = 0) ==> 1 <= i /\ i <= n`,
  ("@binding:100/euler.ml:174:4:SUPPORT_ODD_OF_DISTINCT:0", {miz|parameter n be num;
!(p:num->num).
    (!(i:num). ~((p:num->num) (i:num) = 0) ==> (i:num) <= (n:num))
    ==> (!(i:num).
             ~((odd_of_distinct:(num->num)->num->num) (p:num->num)
               (i:num) =
               0)
             ==> 1 <= (i:num) /\ (i:num) <= (n:num)) [1]
proof
  !(p:num->num) (i:num).
      ~((odd_of_distinct:(num->num)->num->num) (p:num->num) (i:num) =
        0)
      ==> (!(i:num).
               ~((p:num->num) (i:num) = 0) ==> (i:num) <= (n:num))
      ==> 1 <= (i:num) [2]
  proof
    let p be num->num;
    let i be num;
    assume ~((odd_of_distinct:(num->num)->num->num) (p:num->num)
             (i:num) =
             0) [3];
    assume !(i:num). ~((p:num->num) (i:num) = 0) ==> (i:num) <= (n:num) [4];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC
  [ODD; ARITH_RULE (parse_term "1 <= i <=> ~(i = 0)"); ODD_ODD_OF_DISTINCT]),4,3;
  !(p:num->num) (i:num).
      ~((odd_of_distinct:(num->num)->num->num) (p:num->num) (i:num) =
        0)
      ==> (!(i:num).
               ~((p:num->num) (i:num) = 0) ==> (i:num) <= (n:num))
      ==> (i:num) <= (n:num) [5]
  proof
    let p be num->num;
    let i be num;
    assume ~((odd_of_distinct:(num->num)->num->num) (p:num->num)
             (i:num) =
             0) [6];
    assume !(i:num). ~((p:num->num) (i:num) = 0) ==> (i:num) <= (n:num) [7];
    (i:num) = 0
    ==> ~((if (ODD:num->bool) (i:num)
           then (nsum:(num->bool)->(num->num)->num)
                {(j:num) | (p:num->num) (2 EXP (j:num) * (i:num)) = 1}
                (\(j:num). 2 EXP (j:num))
           else 0) =
          0)
    ==> (i:num) <= (n:num) [8]
    proof
      assume (i:num) = 0 [9];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LE_0]),7,9;
    ~((i:num) = 0)
    ==> ~((if (ODD:num->bool) (i:num)
           then (nsum:(num->bool)->(num->num)->num)
                {(j:num) | (p:num->num) (2 EXP (j:num) * (i:num)) = 1}
                (\(j:num). 2 EXP (j:num))
           else 0) =
          0)
    ==> (i:num) <= (n:num) [10]
    proof
      assume ~((i:num) = 0) [11];
      !(j:num).
          (j:num) IN
          {(j:num) | (p:num->num) (2 EXP (j:num) * (i:num)) = 1}
          ==> 0 <= (j:num) /\ (j:num) <= (n:num) [12]
      proof
        let j be num;
        (p:num->num) (2 EXP (j:num) * (i:num)) = 1
        ==> (j:num) <= (n:num) [13]
        proof
          assume (p:num->num) (2 EXP (j:num) * (i:num)) = 1 [14];
          ~((i:num) = 0) ==> 1 <= (i:num) [15]
            by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),7,14;
          1 <= (i:num) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(i = 0)")),7,11,14,15;
          (j:num) < 2 EXP (j:num) /\
          2 EXP (j:num) * 1 <= 2 EXP (j:num) * (i:num) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LT_POW2_REFL; LE_MULT_LCANCEL; EXP_EQ_0; ARITH]),7,11,14,16;
          (j:num) <= 2 EXP (j:num) * (i:num) [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE (parse_term "j < ej /\\ ej * 1 <= ej * i ==> j <= ej * i"))),7,11,14,17;
          (j:num) <= 2 EXP (j:num) * (i:num) /\
          2 EXP (j:num) * (i:num) <= (n:num) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [ARITH_EQ]),7,11,14,18;
          ?(n':num). (j:num) <= (n':num) /\ (n':num) <= (n:num) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "2 EXP j * i")),7,11,14,19;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),7,11,14,20;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; LE_0]),7,11,13;
      !(x:num).
          (x:num) IN
          {(j:num) | (p:num->num) (2 EXP (j:num) * (i:num)) = 1}
          ==> 0 <= (x:num) /\ (x:num) <= (n:num) [21]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "j:num")),7,11,12;
      (FINITE:(num->bool)->bool) (0..(n:num)) /\
      {(j:num) | (p:num->num) (2 EXP (j:num) * (i:num)) = 1} SUBSET
      0..(n:num) [22]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FINITE_NUMSEG; IN_NUMSEG; SUBSET]),7,11,21;
      ?(t:num->bool).
          (FINITE:(num->bool)->bool) (t:num->bool) /\
          {(j:num) | (p:num->num) (2 EXP (j:num) * (i:num)) = 1} SUBSET
          (t:num->bool) [23]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "0..n")),7,11,22;
      (FINITE:(num->bool)->bool)
      {(j:num) | (p:num->num) (2 EXP (j:num) * (i:num)) = 1} [24]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),7,11,23;
      ((((==>) :bool->bool->bool)
        ((FINITE :(num->bool)->bool)
         ((GSPEC :(num->bool)->num->bool)
          (\(v :num).
           (((?) :(num->bool)->bool)
            (\(j :num).
             ((((SETSPEC :num->bool->num->bool) (v :num))
               ((((=) :num->num->bool)
                 ((p :num->num)
                  ((((*) :num->num->num)
                    ((((EXP) :num->num->num)
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                     (j :num))) (i :num))))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              (j :num))))))))
       ((((==>) :bool->bool->bool)
         (((~) :bool->bool)
          ((((=) :num->num->bool)
            ((((COND :bool->num->num->num) ((ODD :num->bool) (i :num)))
              (((nsum :(num->bool)->(num->num)->num)
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(j :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      ((((=) :num->num->bool)
                        ((p :num->num)
                         ((((*) :num->num->num)
                           ((((EXP) :num->num->num)
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num)))))
                            (j :num))) (i :num))))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))) (j :num)))))))
               (\(j :num).
                ((((EXP) :num->num->num)
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                 (j :num))))) ((NUMERAL :num->num) (_0 :num))))
           ((NUMERAL :num->num) (_0 :num)))))
        ((((<=) :num->num->bool) (i :num)) (n :num)))) [25]
      proof
        assume (FINITE:(num->bool)->bool)
               {(j:num) | (p:num->num) (2 EXP (j:num) * (i:num)) = 1} [26];
        !(j:num).
            (p:num->num) (2 EXP (j:num) * (i:num)) = 1
            ==> (ODD:num->bool) (i:num)
            ==> (i:num) <= (n:num) [27]
        proof
          let j be num;
          assume (p:num->num) (2 EXP (j:num) * (i:num)) = 1 [28];
          assume (ODD:num->bool) (i:num) [29];
          ~(2 EXP (j:num) = 0) \/ (i:num) = 0 [30]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [EXP_EQ_0; ARITH]),7,11,26,29,28;
          1 * (i:num) <= 2 EXP (j:num) * (i:num) [31]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [LE_MULT_RCANCEL; ARITH_RULE (parse_term "1 <= i <=> ~(i = 0)")]),7,11,26,29,28,30;
          (i:num) <= 2 EXP (j:num) * (i:num) /\
          2 EXP (j:num) * (i:num) <= (n:num) [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ARITH; ARITH_RULE (parse_term "i <= j * i <=> 1 * i <= j * i")]),7,11,26,29,28,31;
          ?(n':num). (i:num) <= (n':num) /\ (n':num) <= (n:num) [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "2 EXP j * i")),7,11,26,29,28,32;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),7,11,26,29,28,33;
        (ODD:num->bool) (i:num) /\
        (?(x:num). (p:num->num) (2 EXP (x:num) * (i:num)) = 1)
        ==> (i:num) <= (n:num) [34]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC (parse_term "j:num")))),7,11,26,27;
        (ODD:num->bool) (i:num) /\
        ~(!(x:num).
              ~((x:num) IN
                {(j:num) | (p:num->num) (2 EXP (j:num) * (i:num)) = 1}))
        ==> (i:num) <= (n:num) [35]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [NOT_FORALL_THM; IN_ELIM_THM]),7,11,26,34;
        (ODD:num->bool) (i:num) /\
        ~((nsum:(num->bool)->(num->num)->num)
          {(j:num) | (p:num->num) (2 EXP (j:num) * (i:num)) = 1}
          (\(j:num). 2 EXP (j:num)) =
          0)
        ==> (i:num) <= (n:num) [36]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [NSUM_EQ_0_IFF; EXP_EQ_0; ARITH]),7,11,26,35;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC
  [ARITH_RULE (parse_term "~((if p then x else 0) = 0) <=> p /\\ ~(x = 0)")]),7,11,26,36;
      ~((if (ODD:num->bool) (i:num)
         then (nsum:(num->bool)->(num->num)->num)
              {(j:num) | (p:num->num) (2 EXP (j:num) * (i:num)) = 1}
              (\(j:num). 2 EXP (j:num))
         else 0) =
        0)
      ==> (i:num) <= (n:num) [37]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "FINITE {j | p (2 EXP j * i) = 1}") ASSUME_TAC),7,11,24,25;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [LE_0]),7,11,37;
    ~((if (ODD:num->bool) (i:num)
       then (nsum:(num->bool)->(num->num)->num)
            {(j:num) | (p:num->num) (2 EXP (j:num) * (i:num)) = 1}
            (\(j:num). 2 EXP (j:num))
       else 0) =
      0)
    ==> (i:num) <= (n:num) [38]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "i = 0")),7,8,10;
    ~((odd_of_distinct:(num->num)->num->num) (p:num->num) (i:num) = 0)
    ==> (i:num) <= (n:num) [39]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [odd_of_distinct]),7,38;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (check ((o) is_neg concl)))),7,6,39;
qed by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,5;
|miz}));;

let SUPPORT_DISTINCT_OF_ODD = Miz3_inline.prove
 (`!p. (!i. p(i) * i <= n) /\
       (!i. ~(p i = 0) ==> ODD i)
       ==> !i. ~(distinct_of_odd p i = 0) ==> 1 <= i /\ i <= n`,
  ("@binding:100/euler.ml:200:4:SUPPORT_DISTINCT_OF_ODD:0", {miz|parameter n be num;
!(p:num->num).
    (!(i:num). (p:num->num) (i:num) * (i:num) <= (n:num)) /\
    (!(i:num). ~((p:num->num) (i:num) = 0) ==> (ODD:num->bool) (i:num))
    ==> (!(i:num).
             ~((distinct_of_odd:(num->num)->num->num) (p:num->num)
               (i:num) =
               0)
             ==> 1 <= (i:num) /\ (i:num) <= (n:num)) [1]
proof
  !(p:num->num).
      (!(i:num). (p:num->num) (i:num) * (i:num) <= (n:num)) /\
      (!(i:num).
           ~((p:num->num) (i:num) = 0) ==> (ODD:num->bool) (i:num))
      ==> (!(i:num).
               (index:num->num) (i:num) IN
               (bitset:num->num->bool)
               ((p:num->num) ((oddpart:num->num) (i:num)))
               ==> 1 <= (i:num) /\ (i:num) <= (n:num)) [2]
  proof
    let p be num->num;
    (!(i:num). ~((p:num->num) (i:num) = 0) ==> (ODD:num->bool) (i:num))
    ==> (!(i:num). (p:num->num) (i:num) * (i:num) <= (n:num))
    ==> (!(i:num).
             (index:num->num) (i:num) IN
             (bitset:num->num->bool)
             ((p:num->num) ((oddpart:num->num) (i:num)))
             ==> 1 <= (i:num) /\ (i:num) <= (n:num)) [3]
    proof
      assume !(i:num).
                 ~((p:num->num) (i:num) = 0)
                 ==> (ODD:num->bool) (i:num) [4];
      assume !(i:num). (p:num->num) (i:num) * (i:num) <= (n:num) [5];
      !(i:num).
          (index:num->num) (i:num) IN
          (bitset:num->num->bool)
          ((p:num->num) ((oddpart:num->num) (i:num)))
          ==> 1 <= (i:num) /\ (i:num) <= (n:num) [6]
      proof
        let i be num;
        (index:num->num) (i:num) IN
        (bitset:num->num->bool)
        ((p:num->num) ((oddpart:num->num) (i:num)))
        ==> 1 <= (i:num) [7]
        proof
          assume (index:num->num) (i:num) IN
                 (bitset:num->num->bool)
                 ((p:num->num) ((oddpart:num->num) (i:num))) [8];
          (index:num->num) 0 IN
          (bitset:num->num->bool) ((p:num->num) ((oddpart:num->num) 0))
          ==> (F:bool) [9]
          proof
            assume (index:num->num) 0 IN
                   (bitset:num->num->bool)
                   ((p:num->num) ((oddpart:num->num) 0)) [10];
            (~((p:num->num) 0 = 0) ==> (ODD:num->bool) 0)
            ==> ~(0 IN (bitset:num->num->bool) ((p:num->num) 0)) [11]
              by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [ARITH; BITSET_0; NOT_IN_EMPTY]),5;
            ~(0 IN (bitset:num->num->bool) ((p:num->num) 0)) [12] by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_THEN (parse_term "!i. ~(p i = 0) ==> ODD i")
  ((o) MP_TAC (SPEC (parse_term "0")))),5,4,11;
            (index:num->num) 0 IN
            (bitset:num->num->bool)
            ((p:num->num) ((oddpart:num->num) 0))
            ==> (F:bool) [13]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [index; oddpart; ARITH]),5,4,12;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "index 0 IN bitset (p (oddpart 0))")),5,4,10,13;
          ~((i:num) = 0) [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),5,4,8,9;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "1 <= i <=> ~(i = 0)")]),5,4,8,14;
        (index:num->num) (i:num) IN
        (bitset:num->num->bool)
        ((p:num->num) ((oddpart:num->num) (i:num)))
        ==> (i:num) <= (n:num) [15]
        proof
          assume (index:num->num) (i:num) IN
                 (bitset:num->num->bool)
                 ((p:num->num) ((oddpart:num->num) (i:num))) [16];
          2 EXP (index:num->num) (i:num) <=
          (p:num->num) ((oddpart:num->num) (i:num))
          ==> (i:num) <= (n:num) [17]
          proof
            assume 2 EXP (index:num->num) (i:num) <=
                   (p:num->num) ((oddpart:num->num) (i:num)) [18];
            2 EXP (index:num->num) (i:num) * (oddpart:num->num) (i:num) <=
            (p:num->num) ((oddpart:num->num) (i:num)) *
            (oddpart:num->num) (i:num) [19]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [LE_MULT_RCANCEL]),5,4,18;
            (i:num) <=
            (p:num->num) ((oddpart:num->num) (i:num)) *
            (oddpart:num->num) (i:num) [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [INDEX_ODDPART_DECOMPOSITION]),5,4,18,19;
            (i:num) <=
            (p:num->num) ((oddpart:num->num) (i:num)) *
            (oddpart:num->num) (i:num) /\
            (p:num->num) ((oddpart:num->num) (i:num)) *
            (oddpart:num->num) (i:num) <=
            (n:num) [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,18,20;
            ?(n':num). (i:num) <= (n':num) /\ (n':num) <= (n:num) [22]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "p(oddpart i) * oddpart i")),5,4,18,21;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),5,4,18,22;
          (i:num) <= (n:num) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) ASSUME_TAC (MATCH_MP BITSET_BOUND_LEMMA))),5,4,16,17;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),5,4,16,23;
      qed by MIZ3_HOL_BRANCHES [""; ""] 2 (REPEAT STRIP_TAC),5,4,7,15;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "i:num")),5,4,6;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  !(p:num->num).
      (!(i:num). (p:num->num) (i:num) * (i:num) <= (n:num)) /\
      (!(i:num).
           ~((p:num->num) (i:num) = 0) ==> (ODD:num->bool) (i:num))
      ==> (!(i:num).
               ~((if (index:num->num) (i:num) IN
                     (bitset:num->num->bool)
                     ((p:num->num) ((oddpart:num->num) (i:num)))
                  then 1
                  else 0) =
                 0)
               ==> 1 <= (i:num) /\ (i:num) <= (n:num)) [24]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ARITH_RULE (parse_term "(if a then 1 else 0) = 0 <=> ~a")]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [distinct_of_odd]),24;
|miz}));;

let ODD_OF_DISTINCT_OF_ODD = Miz3_inline.prove
 (`!p. (!i. ~(p(i) = 0) ==> ODD i)
       ==> odd_of_distinct (distinct_of_odd p) = p`,
  ("@binding:100/euler.ml:220:4:ODD_OF_DISTINCT_OF_ODD:0", {miz|!(p:num->num).
    (!(i:num). ~((p:num->num) (i:num) = 0) ==> (ODD:num->bool) (i:num))
    ==> (odd_of_distinct:(num->num)->num->num)
        ((distinct_of_odd:(num->num)->num->num) (p:num->num)) =
        (p:num->num) [1]
proof
  !(p:num->num).
      (!(i:num).
           ~((p:num->num) (i:num) = 0) ==> (ODD:num->bool) (i:num))
      ==> (\(i:num).
               if (ODD:num->bool) (i:num)
               then (nsum:(num->bool)->(num->num)->num)
                    {(j:num) | (if (index:num->num)
                                   (2 EXP (j:num) * (i:num)) IN
                                   (bitset:num->num->bool)
                                   ((p:num->num)
                                   ((oddpart:num->num)
                                   (2 EXP (j:num) * (i:num))))
                                then 1
                                else 0) =
                               1}
                    (\(j:num). 2 EXP (j:num))
               else 0) =
          (p:num->num) [2]
  proof
    let p be num->num;
    assume !(i:num).
               ~((p:num->num) (i:num) = 0) ==> (ODD:num->bool) (i:num) [3];
    !(i:num).
        (if (ODD:num->bool) (i:num)
         then (nsum:(num->bool)->(num->num)->num)
              {(j:num) | (if (index:num->num) (2 EXP (j:num) * (i:num)) IN
                             (bitset:num->num->bool)
                             ((p:num->num)
                             ((oddpart:num->num)
                             (2 EXP (j:num) * (i:num))))
                          then 1
                          else 0) =
                         1}
              (\(j:num). 2 EXP (j:num))
         else 0) =
        (p:num->num) (i:num) [4]
    proof
      let i be num;
      (ODD:num->bool) (i:num)
      ==> (nsum:(num->bool)->(num->num)->num)
          {(j:num) | (if (index:num->num) (2 EXP (j:num) * (i:num)) IN
                         (bitset:num->num->bool)
                         ((p:num->num)
                         ((oddpart:num->num) (2 EXP (j:num) * (i:num))))
                      then 1
                      else 0) =
                     1}
          (\(j:num). 2 EXP (j:num)) =
          (p:num->num) (i:num) [5]
      proof
        assume (ODD:num->bool) (i:num) [6];
        !(x:num).
            ((if (x:num) IN
                 (bitset:num->num->bool) ((p:num->num) (i:num))
              then 1
              else 0) =
             1) =
            ((x:num) IN (bitset:num->num->bool) ((p:num->num) (i:num))) [7]
        proof
          let x be num;
          (x:num) IN (bitset:num->num->bool) ((p:num->num) (i:num))
          ==> (1 = 1) = (T:bool) [8]
          proof
            assume (x:num) IN
                   (bitset:num->num->bool) ((p:num->num) (i:num)) [9];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [ARITH_EQ]),3,6,9;
          ~((x:num) IN (bitset:num->num->bool) ((p:num->num) (i:num)))
          ==> (0 = 1) = (F:bool) [10]
          proof
            assume ~((x:num) IN
                     (bitset:num->num->bool) ((p:num->num) (i:num))) [11];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [ARITH_EQ]),3,6,11;
        qed by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),3,6,8,10;
        {(j:num) | (if (j:num) IN
                       (bitset:num->num->bool) ((p:num->num) (i:num))
                    then 1
                    else 0) =
                   1} =
        (bitset:num->num->bool) ((p:num->num) (i:num)) [12]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM]),3,6,7;
        (nsum:(num->bool)->(num->num)->num)
        {(j:num) | (if (j:num) IN
                       (bitset:num->num->bool) ((p:num->num) (i:num))
                    then 1
                    else 0) =
                   1} =
        (nsum:(num->bool)->(num->num)->num)
        ((bitset:num->num->bool) ((p:num->num) (i:num))) [13]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_TERM_TAC),3,6,12;
        (nsum:(num->bool)->(num->num)->num)
        {(j:num) | (if (j:num) IN
                       (bitset:num->num->bool) ((p:num->num) (i:num))
                    then 1
                    else 0) =
                   1}
        (\(j:num). 2 EXP (j:num)) =
        (nsum:(num->bool)->(num->num)->num)
        ((bitset:num->num->bool) ((p:num->num) (i:num)))
        (\(i:num). 2 EXP (i:num)) [14]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_THM_TAC),3,6,13;
        (nsum:(num->bool)->(num->num)->num)
        {(j:num) | (if (j:num) IN
                       (bitset:num->num->bool) ((p:num->num) (i:num))
                    then 1
                    else 0) =
                   1}
        (\(j:num). 2 EXP (j:num)) =
        (binarysum:(num->bool)->num)
        ((bitset:num->num->bool) ((p:num->num) (i:num))) [15]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [binarysum]),3,6,14;
        (nsum:(num->bool)->(num->num)->num)
        {(j:num) | (if (j:num) IN
                       (bitset:num->num->bool) ((p:num->num) (i:num))
                    then 1
                    else 0) =
                   1}
        (\(j:num). 2 EXP (j:num)) =
        (p:num->num) (i:num) [16]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM BINARYSUM_BITSET]),3,6,15;
        (nsum:(num->bool)->(num->num)->num)
        {(j:num) | (if (index:num->num) (2 EXP (j:num) * (i:num)) IN
                       (bitset:num->num->bool)
                       ((p:num->num)
                       ((oddpart:num->num) (2 EXP (j:num) * (i:num))))
                    then 1
                    else 0) =
                   1}
        (\(j:num). 2 EXP (j:num)) =
        (p:num->num) (i:num) [17]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [INDEX_ODDPART]),3,6,16;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),3,6,17;
      ~(ODD:num->bool) (i:num) ==> 0 = (p:num->num) (i:num) [18]
      proof
        assume ~(ODD:num->bool) (i:num) [19];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),3,19;
    qed by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),3,5,18;
    !(x:num).
        (if (ODD:num->bool) (x:num)
         then (nsum:(num->bool)->(num->num)->num)
              {(j:num) | (if (index:num->num) (2 EXP (j:num) * (x:num)) IN
                             (bitset:num->num->bool)
                             ((p:num->num)
                             ((oddpart:num->num)
                             (2 EXP (j:num) * (x:num))))
                          then 1
                          else 0) =
                         1}
              (\(j:num). 2 EXP (j:num))
         else 0) =
        (p:num->num) (x:num) [20]
      by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "i:num")),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FUN_EQ_THM]),3,20;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_ELIM_THM; odd_of_distinct; distinct_of_odd]),2;
|miz}));;

let DISTINCT_OF_ODD_OF_DISTINCT = Miz3_inline.prove
 (`!p. (!i. ~(p i = 0) ==> 1 <= i /\ i <= n) /\ (!i. p(i) <= 1)
       ==> distinct_of_odd (odd_of_distinct p) = p`,
  ("@binding:100/euler.ml:232:4:DISTINCT_OF_ODD_OF_DISTINCT:0", {miz|parameter n be num;
!(p:num->num).
    (!(i:num).
         ~((p:num->num) (i:num) = 0)
         ==> 1 <= (i:num) /\ (i:num) <= (n:num)) /\
    (!(i:num). (p:num->num) (i:num) <= 1)
    ==> (distinct_of_odd:(num->num)->num->num)
        ((odd_of_distinct:(num->num)->num->num) (p:num->num)) =
        (p:num->num) [1]
proof
  !(p:num->num).
      (!(i:num). (p:num->num) (i:num) <= 1)
      ==> (!(i:num).
               ~((p:num->num) (i:num) = 0)
               ==> 1 <= (i:num) /\ (i:num) <= (n:num))
      ==> (\(i:num).
               if (index:num->num) (i:num) IN
                  (bitset:num->num->bool)
                  (if ~((i:num) = 0)
                   then (nsum:(num->bool)->(num->num)->num)
                        {(j:num) | (p:num->num)
                                   (2 EXP (j:num) *
                                    (oddpart:num->num) (i:num)) =
                                   1}
                        (\(j:num). 2 EXP (j:num))
                   else 0)
               then 1
               else 0) =
          (p:num->num) [2]
  proof
    let p be num->num;
    assume !(i:num). (p:num->num) (i:num) <= 1 [3];
    assume !(i:num).
               ~((p:num->num) (i:num) = 0)
               ==> 1 <= (i:num) /\ (i:num) <= (n:num) [4];
    !(i:num).
        (if (index:num->num) (i:num) IN
            (bitset:num->num->bool)
            (if ~((i:num) = 0)
             then (nsum:(num->bool)->(num->num)->num)
                  {(j:num) | (p:num->num)
                             (2 EXP (j:num) *
                              (oddpart:num->num) (i:num)) =
                             1}
                  (\(j:num). 2 EXP (j:num))
             else 0)
         then 1
         else 0) =
        (p:num->num) (i:num) [5]
    proof
      let i be num;
      (i:num) = 0
      ==> (if (index:num->num) (i:num) IN
              (bitset:num->num->bool)
              (if ~((i:num) = 0)
               then (nsum:(num->bool)->(num->num)->num)
                    {(j:num) | (p:num->num)
                               (2 EXP (j:num) *
                                (oddpart:num->num) (i:num)) =
                               1}
                    (\(j:num). 2 EXP (j:num))
               else 0)
           then 1
           else 0) =
          (p:num->num) (i:num) [6]
      proof
        assume (i:num) = 0 [7];
        0 = (p:num->num) 0 [8]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [ARITH_RULE (parse_term "~(1 <= 0)")]),4,3,7;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [BITSET_0; NOT_IN_EMPTY]),4,3,7,8;
      ~((i:num) = 0)
      ==> (if (index:num->num) (i:num) IN
              (bitset:num->num->bool)
              (if ~((i:num) = 0)
               then (nsum:(num->bool)->(num->num)->num)
                    {(j:num) | (p:num->num)
                               (2 EXP (j:num) *
                                (oddpart:num->num) (i:num)) =
                               1}
                    (\(j:num). 2 EXP (j:num))
               else 0)
           then 1
           else 0) =
          (p:num->num) (i:num) [9]
      proof
        assume ~((i:num) = 0) [10];
        !(j:num).
            (p:num->num) (2 EXP (j:num) * (oddpart:num->num) (i:num)) =
            1
            ==> 0 <= (j:num) /\ (j:num) <= (n:num) [11]
        proof
          let j be num;
          (p:num->num) (2 EXP (j:num) * (oddpart:num->num) (i:num)) = 1
          ==> 0 <= (j:num) /\ (j:num) <= (n:num) [12]
          proof
            assume (p:num->num)
                   (2 EXP (j:num) * (oddpart:num->num) (i:num)) =
                   1 [13];
            1 <= (oddpart:num->num) (i:num) \/ 2 EXP (j:num) = 0 [14]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC
  [ODD_ODDPART; ODD; ARITH_RULE (parse_term "1 <= n <=> ~(n = 0)")]),4,3,10,13;
            (j:num) < 2 EXP (j:num) /\
            1 * 2 EXP (j:num) <=
            (oddpart:num->num) (i:num) * 2 EXP (j:num) [15]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [LT_POW2_REFL; LE_MULT_RCANCEL]),4,3,10,13,14;
            (j:num) <= 2 EXP (j:num) * (oddpart:num->num) (i:num) [16]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE (parse_term "j < ej /\\ 1 * ej <= i * ej ==> j <= ej * i"))),4,3,10,13,15;
            (j:num) <= 2 EXP (j:num) * (oddpart:num->num) (i:num) /\
            1 <= 2 EXP (j:num) * (oddpart:num->num) (i:num) /\
            2 EXP (j:num) * (oddpart:num->num) (i:num) <= (n:num) [17]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [ARITH]),4,3,10,13,16;
            ?(x:num).
                (j:num) <= (x:num) /\
                1 <= (x:num) /\
                (x:num) <= (n:num) [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "2 EXP j * oddpart i")),4,3,10,13,17;
            (j:num) <= (n:num) [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE (parse_term "!x. y <= x /\\ 1 <= x /\\ x <= n ==> y <= n"))),4,3,10,13,18;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [LE_0]),4,3,10,13,19;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),4,3,10,12;
        !(x:num).
            (p:num->num) (2 EXP (x:num) * (oddpart:num->num) (i:num)) =
            1
            ==> 0 <= (x:num) /\ (x:num) <= (n:num) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "j:num")),4,3,10,11;
        (FINITE:(num->bool)->bool) (0..(n:num)) /\
        {(j:num) | (p:num->num)
                   (2 EXP (j:num) * (oddpart:num->num) (i:num)) =
                   1} SUBSET
        0..(n:num) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FINITE_NUMSEG; IN_NUMSEG; SUBSET; IN_ELIM_THM]),4,3,10,20;
        ?(t:num->bool).
            (FINITE:(num->bool)->bool) (t:num->bool) /\
            {(j:num) | (p:num->num)
                       (2 EXP (j:num) * (oddpart:num->num) (i:num)) =
                       1} SUBSET
            (t:num->bool) [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "0..n")),4,3,10,21;
        (FINITE:(num->bool)->bool)
        {(j:num) | (p:num->num)
                   (2 EXP (j:num) * (oddpart:num->num) (i:num)) =
                   1} [23]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),4,3,10,22;
        ((((==>) :bool->bool->bool)
          ((FINITE :(num->bool)->bool)
           ((GSPEC :(num->bool)->num->bool)
            (\(v :num).
             (((?) :(num->bool)->bool)
              (\(j :num).
               ((((SETSPEC :num->bool->num->bool) (v :num))
                 ((((=) :num->num->bool)
                   ((p :num->num)
                    ((((*) :num->num->num)
                      ((((EXP) :num->num->num)
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num))))) (j :num)))
                     ((oddpart :num->num) (i :num)))))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                (j :num))))))))
         ((((=) :num->num->bool)
           ((((COND :bool->num->num->num)
              ((((IN) :num->(num->bool)->bool)
                ((index :num->num) (i :num)))
               ((bitset :num->num->bool)
                (((nsum :(num->bool)->(num->num)->num)
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(num->bool)->bool)
                     (\(j :num).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        ((((=) :num->num->bool)
                          ((p :num->num)
                           ((((*) :num->num->num)
                             ((((EXP) :num->num->num)
                               ((NUMERAL :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))
                              (j :num)))
                            ((oddpart :num->num) (i :num)))))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num))))) (j :num)))))))
                 (\(j :num).
                  ((((EXP) :num->num->num)
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                   (j :num)))))))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
            ((NUMERAL :num->num) (_0 :num)))) ((p :num->num) (i :num)))) [24]
        proof
          assume (FINITE:(num->bool)->bool)
                 {(j:num) | (p:num->num)
                            (2 EXP (j:num) *
                             (oddpart:num->num) (i:num)) =
                            1} [25];
          (p:num->num) (i:num) = 1 ==> 1 = (p:num->num) (i:num) [26]
          proof
            assume (p:num->num) (i:num) = 1 [27];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ARITH_EQ]),4,3,10,25,27;
          ~((p:num->num) (i:num) = 1) ==> 0 = (p:num->num) (i:num) [28]
          proof
            assume ~((p:num->num) (i:num) = 1) [29];
            0 = (p:num->num) (i:num) [30]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [ARITH_RULE (parse_term "i <= 1 ==> i = 0 \\/ i = 1")]),4,3,10,25,29;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ARITH_EQ]),4,3,10,25,29,30;
          (if (p:num->num) (i:num) = 1 then 1 else 0) =
          (p:num->num) (i:num) [31]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (COND_CASES_TAC),4,3,10,25,26,28;
          (if (p:num->num)
              (2 EXP (index:num->num) (i:num) *
               (oddpart:num->num) (i:num)) =
              1
           then 1
           else 0) =
          (p:num->num) (i:num) [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM INDEX_ODDPART_DECOMPOSITION]),4,3,10,25,31;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [BITSET_BINARYSUM; GSYM binarysum; IN_ELIM_THM]),4,3,10,25,32;
        (if (index:num->num) (i:num) IN
            (bitset:num->num->bool)
            ((nsum:(num->bool)->(num->num)->num)
             {(j:num) | (p:num->num)
                        (2 EXP (j:num) * (oddpart:num->num) (i:num)) =
                        1}
            (\(j:num). 2 EXP (j:num)))
         then 1
         else 0) =
        (p:num->num) (i:num) [33] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "FINITE {j | p (2 EXP j * oddpart i) = 1}")
  ASSUME_TAC),4,3,10,23,24;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [BITSET_0; NOT_IN_EMPTY]),4,3,10,33;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "i = 0")),4,3,6,9;
    !(x:num).
        (if (index:num->num) (x:num) IN
            (bitset:num->num->bool)
            (if ~((x:num) = 0)
             then (nsum:(num->bool)->(num->num)->num)
                  {(j:num) | (p:num->num)
                             (2 EXP (j:num) *
                              (oddpart:num->num) (x:num)) =
                             1}
                  (\(j:num). 2 EXP (j:num))
             else 0)
         then 1
         else 0) =
        (p:num->num) (x:num) [34]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "i:num")),4,3,5;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),4,3,34;
  !(p:num->num).
      (!(i:num).
           ~((p:num->num) (i:num) = 0)
           ==> 1 <= (i:num) /\ (i:num) <= (n:num)) /\
      (!(i:num). (p:num->num) (i:num) <= 1)
      ==> (\(i:num).
               if (index:num->num) (i:num) IN
                  (bitset:num->num->bool)
                  (if ~((i:num) = 0)
                   then (nsum:(num->bool)->(num->num)->num)
                        {(j:num) | (p:num->num)
                                   (2 EXP (j:num) *
                                    (oddpart:num->num) (i:num)) =
                                   1}
                        (\(j:num). 2 EXP (j:num))
                   else 0)
               then 1
               else 0) =
          (p:num->num) [35]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
  !(p:num->num).
      (!(i:num).
           ~((p:num->num) (i:num) = 0)
           ==> 1 <= (i:num) /\ (i:num) <= (n:num)) /\
      (!(i:num). (p:num->num) (i:num) <= 1)
      ==> (\(i:num).
               if (index:num->num) (i:num) IN
                  (bitset:num->num->bool)
                  (if (ODD:num->bool) ((oddpart:num->num) (i:num))
                   then (nsum:(num->bool)->(num->num)->num)
                        {(j:num) | (p:num->num)
                                   (2 EXP (j:num) *
                                    (oddpart:num->num) (i:num)) =
                                   1}
                        (\(j:num). 2 EXP (j:num))
                   else 0)
               then 1
               else 0) =
          (p:num->num) [36]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [partitions; ODD_ODDPART]),35;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [distinct_of_odd; odd_of_distinct; IN_ELIM_THM]),36;
|miz}));;

let NSUM_DISTINCT_OF_ODD = Miz3_inline.prove
 (`!p. (!i. ~(p i = 0) ==> 1 <= i /\ i <= n) /\
       (!i. p(i) * i <= n) /\
       (!i. ~(p(i) = 0) ==> ODD i)
       ==> nsum(1..n) (\i. distinct_of_odd p i * i) =
           nsum(1..n) (\i. p i * i)`,
  ("@binding:100/euler.ml:254:4:NSUM_DISTINCT_OF_ODD:0", {miz|parameter n be num;
!(p:num->num).
    (!(i:num).
         ~((p:num->num) (i:num) = 0)
         ==> 1 <= (i:num) /\ (i:num) <= (n:num)) /\
    (!(i:num). (p:num->num) (i:num) * (i:num) <= (n:num)) /\
    (!(i:num). ~((p:num->num) (i:num) = 0) ==> (ODD:num->bool) (i:num))
    ==> (nsum:(num->bool)->(num->num)->num) (1..(n:num))
        (\(i:num).
             (distinct_of_odd:(num->num)->num->num) (p:num->num)
             (i:num) *
             (i:num)) =
        (nsum:(num->bool)->(num->num)->num) (1..(n:num))
        (\(i:num). (p:num->num) (i:num) * (i:num)) [1]
proof
  !(p:num->num).
      (!(i:num).
           ~((p:num->num) (i:num) = 0) ==> (ODD:num->bool) (i:num))
      ==> (!(i:num). (p:num->num) (i:num) * (i:num) <= (n:num))
      ==> (!(i:num).
               ~((p:num->num) (i:num) = 0)
               ==> 1 <= (i:num) /\ (i:num) <= (n:num))
      ==> (nsum:(num->bool)->(num->num)->num) (1..(n:num))
          (\(i:num).
               (distinct_of_odd:(num->num)->num->num) (p:num->num)
               (i:num) *
               (i:num)) =
          (nsum:(num->bool)->(num->num)->num) (1..(n:num))
          (\(i:num). (p:num->num) (i:num) * (i:num)) [2]
  proof
    let p be num->num;
    assume !(i:num).
               ~((p:num->num) (i:num) = 0) ==> (ODD:num->bool) (i:num) [3];
    assume !(i:num). (p:num->num) (i:num) * (i:num) <= (n:num) [4];
    assume !(i:num).
               ~((p:num->num) (i:num) = 0)
               ==> 1 <= (i:num) /\ (i:num) <= (n:num) [5];
    !(p1:num) (p2:num).
        (((1 <= (p1:num) /\ (p1:num) <= (n:num)) /\
          (p2:num) IN (bitset:num->num->bool) ((p:num->num) (p1:num))) /\
         ~((p1:num) = 0)) =
        ((1 <= (p1:num) /\ (p1:num) <= (n:num)) /\
         (p2:num) IN (bitset:num->num->bool) ((p:num->num) (p1:num))) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC [ARITH_RULE (parse_term "~(1 <= 0)")]),5,4,3;
    !(p1:num) (p2:num).
        (((p1:num) IN 1..(n:num) /\
          (p2:num) IN (bitset:num->num->bool) ((p:num->num) (p1:num))) /\
         ~(2 EXP (p2:num) * (p1:num) = 0)) =
        ((p1:num) IN 1..(n:num) /\
         (p2:num) IN (bitset:num->num->bool) ((p:num->num) (p1:num))) [7]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_NUMSEG; EXP_EQ_0; MULT_EQ_0; ARITH]),5,4,3,6;
    ((((=) :(num#num->bool)->(num#num->bool)->bool)
      ((GSPEC :(num#num->bool)->num#num->bool)
       (\(v :num#num).
        (((?) :(num#num->bool)->bool)
         (\(x :num#num).
          ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
            ((((/\) :bool->bool->bool)
              ((((IN) :num#num->(num#num->bool)->bool) (x :num#num))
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
                             ((BIT1 :num->num) (_0 :num)))) (n :num))))
                        ((((IN) :num->(num->bool)->bool) (j :num))
                         ((bitset :num->num->bool)
                          ((p :num->num) (i :num))))))
                      ((((,) :num->num->num#num) (i :num)) (j :num)))))))))))
             (((~) :bool->bool)
              ((((=) :num->num->bool)
                (((GABS :((num#num->num)->bool)->num#num->num)
                  (\(f :num#num->num).
                   (((!) :(num->bool)->bool)
                    (\(i :num).
                     (((!) :(num->bool)->bool)
                      (\(j :num).
                       (((GEQ :num->num->bool)
                         ((f :num#num->num)
                          ((((,) :num->num->num#num) (i :num))
                           (j :num))))
                        ((((*) :num->num->num)
                          ((((EXP) :num->num->num)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))) (j :num)))
                         (i :num))))))))) (x :num#num)))
               ((NUMERAL :num->num) (_0 :num)))))) (x :num#num)))))))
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
                 (n :num))))
              ((((IN) :num->(num->bool)->bool) (j :num))
               ((bitset :num->num->bool) ((p :num->num) (i :num))))))
            ((((,) :num->num->num#num) (i :num)) (j :num)))))))))) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_ELIM_THM]),5,4,3,7;
    !(x:num).
        ((1 <= (x:num) /\ (x:num) <= (n:num)) /\
         ~(~((index:num->num) (x:num) IN
             (bitset:num->num->bool)
             ((p:num->num) ((oddpart:num->num) (x:num)))) \/
           (x:num) = 0)) =
        ((1 <= (x:num) /\ (x:num) <= (n:num)) /\
         (index:num->num) (x:num) IN
         (bitset:num->num->bool)
         ((p:num->num) ((oddpart:num->num) (x:num)))) [9]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC [ARITH_RULE (parse_term "~(1 <= 0)")]),5,4,3;
    !(x:num).
        ((x:num) IN 1..(n:num) /\
         ~((if (index:num->num) (x:num) IN
               (bitset:num->num->bool)
               ((p:num->num) ((oddpart:num->num) (x:num)))
            then 1
            else 0) =
           0 \/
           (x:num) = 0)) =
        ((x:num) IN 1..(n:num) /\
         (index:num->num) (x:num) IN
         (bitset:num->num->bool)
         ((p:num->num) ((oddpart:num->num) (x:num)))) [10]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC
  [IN_NUMSEG; ARITH_RULE (parse_term "(if p then 1 else 0) = 0 <=> ~p")]),5,4,3,9;
    {(x:num) | (x:num) IN 1..(n:num) /\
               ~((if (index:num->num) (x:num) IN
                     (bitset:num->num->bool)
                     ((p:num->num) ((oddpart:num->num) (x:num)))
                  then 1
                  else 0) *
                 (x:num) =
                 0)} =
    {(i:num) | (i:num) IN 1..(n:num) /\
               (index:num->num) (i:num) IN
               (bitset:num->num->bool)
               ((p:num->num) ((oddpart:num->num) (i:num)))} [11]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM; MULT_EQ_0]),5,4,3,10;
    !(i:num) (j:num).
        (j:num) IN (bitset:num->num->bool) ((p:num->num) (i:num))
        ==> (ODD:num->bool) (i:num) [12]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [BITSET_0; NOT_IN_EMPTY]),5,4,3;
    (!(i:num) (j:num).
         (j:num) IN (bitset:num->num->bool) ((p:num->num) (i:num))
         ==> (ODD:num->bool) (i:num))
    ==> (!(y:num).
             (1 <= (y:num) /\ (y:num) <= (n:num)) /\
             (index:num->num) (y:num) IN
             (bitset:num->num->bool)
             ((p:num->num) ((oddpart:num->num) (y:num)))
             ==> (?(p1:num) (p2:num).
                      ((1 <= (p1:num) /\ (p1:num) <= (n:num)) /\
                       (p2:num) IN
                       (bitset:num->num->bool) ((p:num->num) (p1:num))) /\
                      2 EXP (p2:num) * (p1:num) = (y:num)) /\
                 (!(p1:num) (p2:num) (p1':num) (p2':num).
                      (((1 <= (p1:num) /\ (p1:num) <= (n:num)) /\
                        (p2:num) IN
                        (bitset:num->num->bool) ((p:num->num) (p1:num))) /\
                       2 EXP (p2:num) * (p1:num) = (y:num)) /\
                      ((1 <= (p1':num) /\ (p1':num) <= (n:num)) /\
                       (p2':num) IN
                       (bitset:num->num->bool) ((p:num->num) (p1':num))) /\
                      2 EXP (p2':num) * (p1':num) = (y:num)
                      ==> (p1:num),(p2:num) = (p1':num),(p2':num))) /\
        (!(p1:num) (p2:num).
             (1 <= (p1:num) /\ (p1:num) <= (n:num)) /\
             (p2:num) IN
             (bitset:num->num->bool) ((p:num->num) (p1:num))
             ==> (1 <= 2 EXP (p2:num) * (p1:num) /\
                  2 EXP (p2:num) * (p1:num) <= (n:num)) /\
                 (index:num->num) (2 EXP (p2:num) * (p1:num)) IN
                 (bitset:num->num->bool)
                 ((p:num->num)
                 ((oddpart:num->num) (2 EXP (p2:num) * (p1:num))))) [13]
    proof
      assume !(i:num) (j:num).
                 (j:num) IN
                 (bitset:num->num->bool) ((p:num->num) (i:num))
                 ==> (ODD:num->bool) (i:num) [14];
      !(m:num).
          (1 <= (m:num) /\ (m:num) <= (n:num)) /\
          (index:num->num) (m:num) IN
          (bitset:num->num->bool)
          ((p:num->num) ((oddpart:num->num) (m:num)))
          ==> (?(p1:num) (p2:num).
                   ((1 <= (p1:num) /\ (p1:num) <= (n:num)) /\
                    (p2:num) IN
                    (bitset:num->num->bool) ((p:num->num) (p1:num))) /\
                   2 EXP (p2:num) * (p1:num) = (m:num)) /\
              (!(p1:num) (p2:num) (p1':num) (p2':num).
                   (((1 <= (p1:num) /\ (p1:num) <= (n:num)) /\
                     (p2:num) IN
                     (bitset:num->num->bool) ((p:num->num) (p1:num))) /\
                    2 EXP (p2:num) * (p1:num) = (m:num)) /\
                   ((1 <= (p1':num) /\ (p1':num) <= (n:num)) /\
                    (p2':num) IN
                    (bitset:num->num->bool) ((p:num->num) (p1':num))) /\
                   2 EXP (p2':num) * (p1':num) = (m:num)
                   ==> (p1:num),(p2:num) = (p1':num),(p2':num)) [15]
      proof
        let m be num;
        (index:num->num) (m:num) IN
        (bitset:num->num->bool)
        ((p:num->num) ((oddpart:num->num) (m:num)))
        ==> (m:num) <= (n:num)
        ==> 1 <= (m:num)
        ==> (?(p1:num) (p2:num).
                 ((1 <= (p1:num) /\ (p1:num) <= (n:num)) /\
                  (p2:num) IN
                  (bitset:num->num->bool) ((p:num->num) (p1:num))) /\
                 2 EXP (p2:num) * (p1:num) = (m:num)) /\
            (!(p1:num) (p2:num) (p1':num) (p2':num).
                 (((1 <= (p1:num) /\ (p1:num) <= (n:num)) /\
                   (p2:num) IN
                   (bitset:num->num->bool) ((p:num->num) (p1:num))) /\
                  2 EXP (p2:num) * (p1:num) = (m:num)) /\
                 ((1 <= (p1':num) /\ (p1':num) <= (n:num)) /\
                  (p2':num) IN
                  (bitset:num->num->bool) ((p:num->num) (p1':num))) /\
                 2 EXP (p2':num) * (p1':num) = (m:num)
                 ==> (p1:num),(p2:num) = (p1':num),(p2':num)) [16]
        proof
          assume (index:num->num) (m:num) IN
                 (bitset:num->num->bool)
                 ((p:num->num) ((oddpart:num->num) (m:num))) [17];
          assume (m:num) <= (n:num) [18];
          assume 1 <= (m:num) [19];
          1 <= (oddpart:num->num) (m:num) /\
          (oddpart:num->num) (m:num) <= (n:num) [20] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [ODDPART_LE;
  LE_TRANS;
  ARITH_RULE (parse_term "1 <= x <=> ~(x = 0)");
  ODD_ODDPART;
  ODD]),5,4,3,14,19,18,17;
          ((1 <= (oddpart:num->num) (m:num) /\
            (oddpart:num->num) (m:num) <= (n:num)) /\
           (index:num->num) (m:num) IN
           (bitset:num->num->bool)
           ((p:num->num) ((oddpart:num->num) (m:num)))) /\
          2 EXP (index:num->num) (m:num) * (oddpart:num->num) (m:num) =
          (m:num) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM INDEX_ODDPART_DECOMPOSITION]),5,4,3,14,19,18,17,20;
          ?(p1:num) (p2:num).
              ((1 <= (p1:num) /\ (p1:num) <= (n:num)) /\
               (p2:num) IN
               (bitset:num->num->bool) ((p:num->num) (p1:num))) /\
              2 EXP (p2:num) * (p1:num) = (m:num) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "oddpart m"; parse_term "index m"]),5,4,3,14,19,18,17,21;
          !(p1:num) (p2:num) (p1':num) (p2':num).
              (((1 <= (p1:num) /\ (p1:num) <= (n:num)) /\
                (p2:num) IN
                (bitset:num->num->bool) ((p:num->num) (p1:num))) /\
               2 EXP (p2:num) * (p1:num) = (m:num)) /\
              ((1 <= (p1':num) /\ (p1':num) <= (n:num)) /\
               (p2':num) IN
               (bitset:num->num->bool) ((p:num->num) (p1':num))) /\
              2 EXP (p2':num) * (p1':num) = (m:num)
              ==> (p1:num),(p2:num) = (p1':num),(p2':num) [23]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [INDEX_ODDPART_UNIQUE]),5,4,3,14,19,18,17;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,14,19,18,17,22,23;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),5,4,3,14,16;
      !(y:num).
          (1 <= (y:num) /\ (y:num) <= (n:num)) /\
          (index:num->num) (y:num) IN
          (bitset:num->num->bool)
          ((p:num->num) ((oddpart:num->num) (y:num)))
          ==> (?(p1:num) (p2:num).
                   ((1 <= (p1:num) /\ (p1:num) <= (n:num)) /\
                    (p2:num) IN
                    (bitset:num->num->bool) ((p:num->num) (p1:num))) /\
                   2 EXP (p2:num) * (p1:num) = (y:num)) /\
              (!(p1:num) (p2:num) (p1':num) (p2':num).
                   (((1 <= (p1:num) /\ (p1:num) <= (n:num)) /\
                     (p2:num) IN
                     (bitset:num->num->bool) ((p:num->num) (p1:num))) /\
                    2 EXP (p2:num) * (p1:num) = (y:num)) /\
                   ((1 <= (p1':num) /\ (p1':num) <= (n:num)) /\
                    (p2':num) IN
                    (bitset:num->num->bool) ((p:num->num) (p1':num))) /\
                   2 EXP (p2':num) * (p1':num) = (y:num)
                   ==> (p1:num),(p2:num) = (p1':num),(p2':num)) [24]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "m:num")),5,4,3,14,15;
      !(i:num) (m:num).
          (1 <= (m:num) /\ (m:num) <= (n:num)) /\
          (i:num) IN (bitset:num->num->bool) ((p:num->num) (m:num))
          ==> (1 <= 2 EXP (i:num) * (m:num) /\
               2 EXP (i:num) * (m:num) <= (n:num)) /\
              (index:num->num) (2 EXP (i:num) * (m:num)) IN
              (bitset:num->num->bool)
              ((p:num->num)
              ((oddpart:num->num) (2 EXP (i:num) * (m:num)))) [25]
      proof
        let i m be num;
        (i:num) IN (bitset:num->num->bool) ((p:num->num) (m:num))
        ==> (m:num) <= (n:num)
        ==> 1 <= (m:num)
        ==> (1 <= 2 EXP (i:num) * (m:num) /\
             2 EXP (i:num) * (m:num) <= (n:num)) /\
            (index:num->num) (2 EXP (i:num) * (m:num)) IN
            (bitset:num->num->bool)
            ((p:num->num)
            ((oddpart:num->num) (2 EXP (i:num) * (m:num)))) [26]
        proof
          assume (i:num) IN
                 (bitset:num->num->bool) ((p:num->num) (m:num)) [27];
          assume (m:num) <= (n:num) [28];
          assume 1 <= (m:num) [29];
          ~((m:num) = 0) [30]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ARITH_RULE (parse_term "1 <= x <=> ~(x = 0)")]),5,4,3,14,29,28,27;
          ~(2 EXP (i:num) * (m:num) = 0) [31]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MULT_EQ_0; EXP_EQ_0; ARITH]),5,4,3,14,29,28,27,30;
          1 <= 2 EXP (i:num) * (m:num) [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "1 <= x <=> ~(x = 0)")]),5,4,3,14,29,28,27,31;
          2 EXP (i:num) * (m:num) <= (n:num) [33]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [BITSET_BOUND_LEMMA; LE_MULT_RCANCEL; LE_TRANS]),5,4,3,14,29,28,27;
          1 <= 2 EXP (i:num) * (m:num) /\
          2 EXP (i:num) * (m:num) <= (n:num) [34]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,14,29,28,27,32,33;
          (index:num->num) (2 EXP (i:num) * (m:num)) IN
          (bitset:num->num->bool)
          ((p:num->num) ((oddpart:num->num) (2 EXP (i:num) * (m:num)))) [35]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [INDEX_ODDPART]),5,4,3,14,29,28,27;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,14,29,28,27,34,35;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),5,4,3,14,26;
      !(p1:num) (p2:num).
          (1 <= (p1:num) /\ (p1:num) <= (n:num)) /\
          (p2:num) IN (bitset:num->num->bool) ((p:num->num) (p1:num))
          ==> (1 <= 2 EXP (p2:num) * (p1:num) /\
               2 EXP (p2:num) * (p1:num) <= (n:num)) /\
              (index:num->num) (2 EXP (p2:num) * (p1:num)) IN
              (bitset:num->num->bool)
              ((p:num->num)
              ((oddpart:num->num) (2 EXP (p2:num) * (p1:num)))) [36]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "m:num"; parse_term "i:num"]),5,4,3,14,25;
      (!(y:num).
           (1 <= (y:num) /\ (y:num) <= (n:num)) /\
           (index:num->num) (y:num) IN
           (bitset:num->num->bool)
           ((p:num->num) ((oddpart:num->num) (y:num)))
           ==> (?(p1:num) (p2:num).
                    ((1 <= (p1:num) /\ (p1:num) <= (n:num)) /\
                     (p2:num) IN
                     (bitset:num->num->bool) ((p:num->num) (p1:num))) /\
                    2 EXP (p2:num) * (p1:num) = (y:num)) /\
               (!(p1:num) (p2:num) (p1':num) (p2':num).
                    (((1 <= (p1:num) /\ (p1:num) <= (n:num)) /\
                      (p2:num) IN
                      (bitset:num->num->bool) ((p:num->num) (p1:num))) /\
                     2 EXP (p2:num) * (p1:num) = (y:num)) /\
                    ((1 <= (p1':num) /\ (p1':num) <= (n:num)) /\
                     (p2':num) IN
                     (bitset:num->num->bool) ((p:num->num) (p1':num))) /\
                    2 EXP (p2':num) * (p1':num) = (y:num)
                    ==> (p1:num),(p2:num) = (p1':num),(p2':num))) /\
      (!(p1:num) (p2:num).
           (1 <= (p1:num) /\ (p1:num) <= (n:num)) /\
           (p2:num) IN (bitset:num->num->bool) ((p:num->num) (p1:num))
           ==> (1 <= 2 EXP (p2:num) * (p1:num) /\
                2 EXP (p2:num) * (p1:num) <= (n:num)) /\
               (index:num->num) (2 EXP (p2:num) * (p1:num)) IN
               (bitset:num->num->bool)
               ((p:num->num)
               ((oddpart:num->num) (2 EXP (p2:num) * (p1:num))))) [37]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,14,24,36;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ALL_TAC),5,4,3,14,37;
    (!(y:num).
         (1 <= (y:num) /\ (y:num) <= (n:num)) /\
         (index:num->num) (y:num) IN
         (bitset:num->num->bool)
         ((p:num->num) ((oddpart:num->num) (y:num)))
         ==> (?(p1:num) (p2:num).
                  ((1 <= (p1:num) /\ (p1:num) <= (n:num)) /\
                   (p2:num) IN
                   (bitset:num->num->bool) ((p:num->num) (p1:num))) /\
                  2 EXP (p2:num) * (p1:num) = (y:num)) /\
             (!(p1:num) (p2:num) (p1':num) (p2':num).
                  (((1 <= (p1:num) /\ (p1:num) <= (n:num)) /\
                    (p2:num) IN
                    (bitset:num->num->bool) ((p:num->num) (p1:num))) /\
                   2 EXP (p2:num) * (p1:num) = (y:num)) /\
                  ((1 <= (p1':num) /\ (p1':num) <= (n:num)) /\
                   (p2':num) IN
                   (bitset:num->num->bool) ((p:num->num) (p1':num))) /\
                  2 EXP (p2':num) * (p1':num) = (y:num)
                  ==> (p1:num),(p2:num) = (p1':num),(p2':num))) /\
    (!(p1:num) (p2:num).
         (1 <= (p1:num) /\ (p1:num) <= (n:num)) /\
         (p2:num) IN (bitset:num->num->bool) ((p:num->num) (p1:num))
         ==> (1 <= 2 EXP (p2:num) * (p1:num) /\
              2 EXP (p2:num) * (p1:num) <= (n:num)) /\
             (index:num->num) (2 EXP (p2:num) * (p1:num)) IN
             (bitset:num->num->bool)
             ((p:num->num)
             ((oddpart:num->num) (2 EXP (p2:num) * (p1:num))))) [38]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!i j. j IN bitset(p i) ==> ODD i") ASSUME_TAC),5,4,3,12,13;
    (!(y:num).
         (y:num) IN
         {(i:num) | (i:num) IN 1..(n:num) /\
                    (index:num->num) (i:num) IN
                    (bitset:num->num->bool)
                    ((p:num->num) ((oddpart:num->num) (i:num)))}
         ==> (?(p1:num) (p2:num).
                  ((p1:num) IN 1..(n:num) /\
                   (p2:num) IN
                   (bitset:num->num->bool) ((p:num->num) (p1:num))) /\
                  2 EXP (p2:num) * (p1:num) = (y:num)) /\
             (!(p1:num) (p2:num) (p1':num) (p2':num).
                  (((p1:num) IN 1..(n:num) /\
                    (p2:num) IN
                    (bitset:num->num->bool) ((p:num->num) (p1:num))) /\
                   2 EXP (p2:num) * (p1:num) = (y:num)) /\
                  ((p1':num) IN 1..(n:num) /\
                   (p2':num) IN
                   (bitset:num->num->bool) ((p:num->num) (p1':num))) /\
                  2 EXP (p2':num) * (p1':num) = (y:num)
                  ==> (p1:num),(p2:num) = (p1':num),(p2':num))) /\
    (!(p1:num) (p2:num).
         (p1:num) IN 1..(n:num) /\
         (p2:num) IN (bitset:num->num->bool) ((p:num->num) (p1:num))
         ==> 2 EXP (p2:num) * (p1:num) IN 1..(n:num) /\
             (index:num->num) (2 EXP (p2:num) * (p1:num)) IN
             (bitset:num->num->bool)
             ((p:num->num)
             ((oddpart:num->num) (2 EXP (p2:num) * (p1:num))))) [39]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; IN_NUMSEG]),5,4,3,38;
    ((((/\) :bool->bool->bool)
    (((!) :(num->bool)->bool)
     (\(y :num).
      ((((==>) :bool->bool->bool)
        ((((IN) :num->(num->bool)->bool) (y :num))
         ((GSPEC :(num->bool)->num->bool)
          (\(v :num).
           (((?) :(num->bool)->bool)
            (\(i :num).
             ((((SETSPEC :num->bool->num->bool) (v :num))
               ((((/\) :bool->bool->bool)
                 ((((IN) :num->(num->bool)->bool) (i :num))
                  ((((..) :num->num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   (n :num))))
                ((((IN) :num->(num->bool)->bool)
                  ((index :num->num) (i :num)))
                 ((bitset :num->num->bool)
                  ((p :num->num) ((oddpart :num->num) (i :num)))))))
              (i :num))))))))
       ((((/\) :bool->bool->bool)
         (((?) :(num#num->bool)->bool)
          (\(x :num#num).
           ((((/\) :bool->bool->bool)
             ((((IN) :num#num->(num#num->bool)->bool) (x :num#num))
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
                            ((BIT1 :num->num) (_0 :num)))) (n :num))))
                       ((((IN) :num->(num->bool)->bool) (j :num))
                        ((bitset :num->num->bool)
                         ((p :num->num) (i :num))))))
                     ((((,) :num->num->num#num) (i :num)) (j :num)))))))))))
            ((((=) :num->num->bool)
              (((GABS :((num#num->num)->bool)->num#num->num)
                (\(f :num#num->num).
                 (((!) :(num->bool)->bool)
                  (\(i :num).
                   (((!) :(num->bool)->bool)
                    (\(b :num).
                     (((GEQ :num->num->bool)
                       ((f :num#num->num)
                        ((((,) :num->num->num#num) (i :num)) (b :num))))
                      ((((*) :num->num->num)
                        ((((EXP) :num->num->num)
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))) (b :num)))
                       (i :num))))))))) (x :num#num))) (y :num))))))
        (((!) :(num#num->bool)->bool)
         (\(x :num#num).
          (((!) :(num#num->bool)->bool)
           (\(x' :num#num).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((IN) :num#num->(num#num->bool)->bool)
                    (x :num#num))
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
                               (n :num))))
                            ((((IN) :num->(num->bool)->bool) (j :num))
                             ((bitset :num->num->bool)
                              ((p :num->num) (i :num))))))
                          ((((,) :num->num->num#num) (i :num))
                           (j :num)))))))))))
                 ((((=) :num->num->bool)
                   (((GABS :((num#num->num)->bool)->num#num->num)
                     (\(f :num#num->num).
                      (((!) :(num->bool)->bool)
                       (\(i :num).
                        (((!) :(num->bool)->bool)
                         (\(b :num).
                          (((GEQ :num->num->bool)
                            ((f :num#num->num)
                             ((((,) :num->num->num#num) (i :num))
                              (b :num))))
                           ((((*) :num->num->num)
                             ((((EXP) :num->num->num)
                               ((NUMERAL :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))
                              (b :num))) (i :num))))))))) (x :num#num)))
                  (y :num))))
               ((((/\) :bool->bool->bool)
                 ((((IN) :num#num->(num#num->bool)->bool)
                   (x' :num#num))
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
                              (n :num))))
                           ((((IN) :num->(num->bool)->bool) (j :num))
                            ((bitset :num->num->bool)
                             ((p :num->num) (i :num))))))
                         ((((,) :num->num->num#num) (i :num)) (j :num)))))))))))
                ((((=) :num->num->bool)
                  (((GABS :((num#num->num)->bool)->num#num->num)
                    (\(f :num#num->num).
                     (((!) :(num->bool)->bool)
                      (\(i :num).
                       (((!) :(num->bool)->bool)
                        (\(b :num).
                         (((GEQ :num->num->bool)
                           ((f :num#num->num)
                            ((((,) :num->num->num#num) (i :num))
                             (b :num))))
                          ((((*) :num->num->num)
                            ((((EXP) :num->num->num)
                              ((NUMERAL :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num)))))
                             (b :num))) (i :num))))))))) (x' :num#num)))
                 (y :num)))))
             ((((=) :num#num->num#num->bool) (x :num#num))
              (x' :num#num))))))))))))
    (((!) :(num->bool)->bool)
    (\(p1 :num).
     (((!) :(num->bool)->bool)
      (\(p2 :num).
       ((((==>) :bool->bool->bool)
         ((((/\) :bool->bool->bool)
           ((((IN) :num->(num->bool)->bool) (p1 :num))
            ((((..) :num->num->num->bool)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
             (n :num))))
          ((((IN) :num->(num->bool)->bool) (p2 :num))
           ((bitset :num->num->bool) ((p :num->num) (p1 :num))))))
        ((((/\) :bool->bool->bool)
          ((((IN) :num->(num->bool)->bool)
            ((((*) :num->num->num)
              ((((EXP) :num->num->num)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
               (p2 :num))) (p1 :num)))
           ((((..) :num->num->num->bool)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
            (n :num))))
         ((((IN) :num->(num->bool)->bool)
           ((index :num->num)
            ((((*) :num->num->num)
              ((((EXP) :num->num->num)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
               (p2 :num))) (p1 :num))))
          ((bitset :num->num->bool)
           ((p :num->num)
            ((oddpart :num->num)
             ((((*) :num->num->num)
               ((((EXP) :num->num->num)
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                (p2 :num))) (p1 :num))))))))))))) [40]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FORALL_PAIR_THM; EXISTS_PAIR_THM; IN_ELIM_PAIR_THM]),5,4,3,39;
    (!(y:num).
         (y:num) IN
         {(i:num) | (i:num) IN 1..(n:num) /\
                    (index:num->num) (i:num) IN
                    (bitset:num->num->bool)
                    ((p:num->num) ((oddpart:num->num) (i:num)))}
         ==> (?!(x:num#num).
                  (x:num#num) IN
                  {(i:num),(j:num) | (i:num) IN 1..(n:num) /\
                                     (j:num) IN
                                     (bitset:num->num->bool)
                                     ((p:num->num) (i:num))} /\
                  (\((i:num),(b:num)). 2 EXP (b:num) * (i:num))
                  (x:num#num) =
                  (y:num))) /\
    (!(p1:num) (p2:num).
         (p1:num) IN 1..(n:num) /\
         (p2:num) IN (bitset:num->num->bool) ((p:num->num) (p1:num))
         ==> 2 EXP (p2:num) * (p1:num) IN 1..(n:num) /\
             (index:num->num) (2 EXP (p2:num) * (p1:num)) IN
             (bitset:num->num->bool)
             ((p:num->num)
             ((oddpart:num->num) (2 EXP (p2:num) * (p1:num))))) [41]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EXISTS_UNIQUE_THM]),5,4,3,40;
    (!(y:num).
         (y:num) IN
         {(i:num) | (i:num) IN 1..(n:num) /\
                    (index:num->num) (i:num) IN
                    (bitset:num->num->bool)
                    ((p:num->num) ((oddpart:num->num) (i:num)))}
         ==> (?!(x:num#num).
                  (x:num#num) IN
                  {(i:num),(j:num) | (i:num) IN 1..(n:num) /\
                                     (j:num) IN
                                     (bitset:num->num->bool)
                                     ((p:num->num) (i:num))} /\
                  (\((i:num),(b:num)). 2 EXP (b:num) * (i:num))
                  (x:num#num) =
                  (y:num))) /\
    (!(p1:num) (p2:num).
         (p1:num) IN 1..(n:num) /\
         (p2:num) IN (bitset:num->num->bool) ((p:num->num) (p1:num))
         ==> 2 EXP (p2:num) * (p1:num) IN 1..(n:num) /\
             (index:num->num) (2 EXP (p2:num) * (p1:num)) IN
             (bitset:num->num->bool)
             ((p:num->num)
             ((oddpart:num->num) (2 EXP (p2:num) * (p1:num)))) /\
             ((index:num->num) (2 EXP (p2:num) * (p1:num)) IN
              (bitset:num->num->bool)
              ((p:num->num)
              ((oddpart:num->num) (2 EXP (p2:num) * (p1:num))))
              ==> (if (index:num->num) (2 EXP (p2:num) * (p1:num)) IN
                      (bitset:num->num->bool)
                      ((p:num->num)
                      ((oddpart:num->num) (2 EXP (p2:num) * (p1:num))))
                   then 2 EXP (p2:num) * (p1:num)
                   else 0) =
                  2 EXP (p2:num) * (p1:num))) [42]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC []),5,4,3,41;
    (!(y:num).
         (y:num) IN
         {(i:num) | (i:num) IN 1..(n:num) /\
                    (index:num->num) (i:num) IN
                    (bitset:num->num->bool)
                    ((p:num->num) ((oddpart:num->num) (i:num)))}
         ==> (?!(x:num#num).
                  (x:num#num) IN
                  {(i:num),(j:num) | (i:num) IN 1..(n:num) /\
                                     (j:num) IN
                                     (bitset:num->num->bool)
                                     ((p:num->num) (i:num))} /\
                  (\((i:num),(b:num)). 2 EXP (b:num) * (i:num))
                  (x:num#num) =
                  (y:num))) /\
    (!(p1:num) (p2:num).
         (p1:num) IN 1..(n:num) /\
         (p2:num) IN (bitset:num->num->bool) ((p:num->num) (p1:num))
         ==> (2 EXP (p2:num) * (p1:num) IN 1..(n:num) /\
              (index:num->num) (2 EXP (p2:num) * (p1:num)) IN
              (bitset:num->num->bool)
              ((p:num->num)
              ((oddpart:num->num) (2 EXP (p2:num) * (p1:num))))) /\
             (if (index:num->num) (2 EXP (p2:num) * (p1:num)) IN
                 (bitset:num->num->bool)
                 ((p:num->num)
                 ((oddpart:num->num) (2 EXP (p2:num) * (p1:num))))
              then 2 EXP (p2:num) * (p1:num)
              else 0) =
             2 EXP (p2:num) * (p1:num)) [43]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC
  [TAUT (parse_term "(a /\\ b) /\\ c <=> a /\\ b /\\ (b ==> c)")]),5,4,3,42;
    ((((/\) :bool->bool->bool)
      (((!) :(num->bool)->bool)
       (\(y :num).
        ((((==>) :bool->bool->bool)
          ((((IN) :num->(num->bool)->bool) (y :num))
           ((GSPEC :(num->bool)->num->bool)
            (\(v :num).
             (((?) :(num->bool)->bool)
              (\(i :num).
               ((((SETSPEC :num->bool->num->bool) (v :num))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (i :num))
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (n :num))))
                  ((((IN) :num->(num->bool)->bool)
                    ((index :num->num) (i :num)))
                   ((bitset :num->num->bool)
                    ((p :num->num) ((oddpart :num->num) (i :num)))))))
                (i :num))))))))
         (((?!) :(num#num->bool)->bool)
          (\(x :num#num).
           ((((/\) :bool->bool->bool)
             ((((IN) :num#num->(num#num->bool)->bool) (x :num#num))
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
                            ((BIT1 :num->num) (_0 :num)))) (n :num))))
                       ((((IN) :num->(num->bool)->bool) (j :num))
                        ((bitset :num->num->bool)
                         ((p :num->num) (i :num))))))
                     ((((,) :num->num->num#num) (i :num)) (j :num)))))))))))
            ((((=) :num->num->bool)
              (((GABS :((num#num->num)->bool)->num#num->num)
                (\(f :num#num->num).
                 (((!) :(num->bool)->bool)
                  (\(i :num).
                   (((!) :(num->bool)->bool)
                    (\(b :num).
                     (((GEQ :num->num->bool)
                       ((f :num#num->num)
                        ((((,) :num->num->num#num) (i :num)) (b :num))))
                      ((((*) :num->num->num)
                        ((((EXP) :num->num->num)
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))) (b :num)))
                       (i :num))))))))) (x :num#num))) (y :num)))))))))
     (((!) :(num->bool)->bool)
      (\(p1 :num).
       (((!) :(num->bool)->bool)
        (\(p2 :num).
         ((((==>) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             ((((IN) :num->(num->bool)->bool) (p1 :num))
              ((((..) :num->num->num->bool)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
               (n :num))))
            ((((IN) :num->(num->bool)->bool) (p2 :num))
             ((bitset :num->num->bool) ((p :num->num) (p1 :num))))))
          ((((/\) :bool->bool->bool)
            ((((IN) :num->(num->bool)->bool)
              ((((*) :num->num->num)
                ((((EXP) :num->num->num)
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                 (p2 :num))) (p1 :num)))
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(i :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (i :num))
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (n :num))))
                    ((((IN) :num->(num->bool)->bool)
                      ((index :num->num) (i :num)))
                     ((bitset :num->num->bool)
                      ((p :num->num) ((oddpart :num->num) (i :num)))))))
                  (i :num))))))))
           ((((=) :num->num->bool)
             ((((COND :bool->num->num->num)
                ((((IN) :num->(num->bool)->bool)
                  ((index :num->num)
                   ((((*) :num->num->num)
                     ((((EXP) :num->num->num)
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                      (p2 :num))) (p1 :num))))
                 ((bitset :num->num->bool)
                  ((p :num->num)
                   ((oddpart :num->num)
                    ((((*) :num->num->num)
                      ((((EXP) :num->num->num)
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num))))) (p2 :num)))
                     (p1 :num)))))))
               ((((*) :num->num->num)
                 ((((EXP) :num->num->num)
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                  (p2 :num))) (p1 :num)))
              ((NUMERAL :num->num) (_0 :num))))
            ((((*) :num->num->num)
              ((((EXP) :num->num->num)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
               (p2 :num))) (p1 :num)))))))))) [44]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV TOP_DEPTH_CONV) [IN_ELIM_THM]),5,4,3,43;
    ((((/\) :bool->bool->bool)
      (((!) :(num->bool)->bool)
       (\(y :num).
        ((((==>) :bool->bool->bool)
          ((((IN) :num->(num->bool)->bool) (y :num))
           ((GSPEC :(num->bool)->num->bool)
            (\(v :num).
             (((?) :(num->bool)->bool)
              (\(i :num).
               ((((SETSPEC :num->bool->num->bool) (v :num))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (i :num))
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (n :num))))
                  ((((IN) :num->(num->bool)->bool)
                    ((index :num->num) (i :num)))
                   ((bitset :num->num->bool)
                    ((p :num->num) ((oddpart :num->num) (i :num)))))))
                (i :num))))))))
         (((?!) :(num#num->bool)->bool)
          (\(x :num#num).
           ((((/\) :bool->bool->bool)
             ((((IN) :num#num->(num#num->bool)->bool) (x :num#num))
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
                            ((BIT1 :num->num) (_0 :num)))) (n :num))))
                       ((((IN) :num->(num->bool)->bool) (j :num))
                        ((bitset :num->num->bool)
                         ((p :num->num) (i :num))))))
                     ((((,) :num->num->num#num) (i :num)) (j :num)))))))))))
            ((((=) :num->num->bool)
              (((GABS :((num#num->num)->bool)->num#num->num)
                (\(f :num#num->num).
                 (((!) :(num->bool)->bool)
                  (\(i :num).
                   (((!) :(num->bool)->bool)
                    (\(b :num).
                     (((GEQ :num->num->bool)
                       ((f :num#num->num)
                        ((((,) :num->num->num#num) (i :num)) (b :num))))
                      ((((*) :num->num->num)
                        ((((EXP) :num->num->num)
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))) (b :num)))
                       (i :num))))))))) (x :num#num))) (y :num)))))))))
     (((!) :(num->bool)->bool)
      (\(p1 :num).
       (((!) :(num->bool)->bool)
        (\(p2 :num).
         ((((==>) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             ((((IN) :num->(num->bool)->bool) (p1 :num))
              ((((..) :num->num->num->bool)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
               (n :num))))
            ((((IN) :num->(num->bool)->bool) (p2 :num))
             ((bitset :num->num->bool) ((p :num->num) (p1 :num))))))
          ((((/\) :bool->bool->bool)
            ((((IN) :num->(num->bool)->bool)
              ((((*) :num->num->num)
                ((((EXP) :num->num->num)
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                 (p2 :num))) (p1 :num)))
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(i :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (i :num))
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (n :num))))
                    ((((IN) :num->(num->bool)->bool)
                      ((index :num->num) (i :num)))
                     ((bitset :num->num->bool)
                      ((p :num->num) ((oddpart :num->num) (i :num)))))))
                  (i :num))))))))
           ((((=) :num->num->bool)
             ((((*) :num->num->num)
               ((((COND :bool->num->num->num)
                  ((((IN) :num->(num->bool)->bool)
                    ((index :num->num)
                     ((((*) :num->num->num)
                       ((((EXP) :num->num->num)
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num) (_0 :num))))) (p2 :num)))
                      (p1 :num))))
                   ((bitset :num->num->bool)
                    ((p :num->num)
                     ((oddpart :num->num)
                      ((((*) :num->num->num)
                        ((((EXP) :num->num->num)
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))) (p2 :num)))
                       (p1 :num)))))))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                ((NUMERAL :num->num) (_0 :num))))
              ((((*) :num->num->num)
                ((((EXP) :num->num->num)
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                 (p2 :num))) (p1 :num))))
            ((((*) :num->num->num)
              ((((EXP) :num->num->num)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
               (p2 :num))) (p1 :num)))))))))) [45]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC
  [ARITH_RULE
     (parse_term "(if p then 1 else 0) * x * y = (if p then x * y else 0)")]),5,4,3,44;
    ((((/\) :bool->bool->bool)
      (((!) :(num->bool)->bool)
       (\(y :num).
        ((((==>) :bool->bool->bool)
          ((((IN) :num->(num->bool)->bool) (y :num))
           ((GSPEC :(num->bool)->num->bool)
            (\(v :num).
             (((?) :(num->bool)->bool)
              (\(i :num).
               ((((SETSPEC :num->bool->num->bool) (v :num))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (i :num))
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (n :num))))
                  ((((IN) :num->(num->bool)->bool)
                    ((index :num->num) (i :num)))
                   ((bitset :num->num->bool)
                    ((p :num->num) ((oddpart :num->num) (i :num)))))))
                (i :num))))))))
         (((?!) :(num#num->bool)->bool)
          (\(x :num#num).
           ((((/\) :bool->bool->bool)
             ((((IN) :num#num->(num#num->bool)->bool) (x :num#num))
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
                            ((BIT1 :num->num) (_0 :num)))) (n :num))))
                       ((((IN) :num->(num->bool)->bool) (j :num))
                        ((bitset :num->num->bool)
                         ((p :num->num) (i :num))))))
                     ((((,) :num->num->num#num) (i :num)) (j :num)))))))))))
            ((((=) :num->num->bool)
              (((GABS :((num#num->num)->bool)->num#num->num)
                (\(f :num#num->num).
                 (((!) :(num->bool)->bool)
                  (\(i :num).
                   (((!) :(num->bool)->bool)
                    (\(b :num).
                     (((GEQ :num->num->bool)
                       ((f :num#num->num)
                        ((((,) :num->num->num#num) (i :num)) (b :num))))
                      ((((*) :num->num->num)
                        ((((EXP) :num->num->num)
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))) (b :num)))
                       (i :num))))))))) (x :num#num))) (y :num)))))))))
     (((!) :(num#num->bool)->bool)
      (\(x :num#num).
       ((((==>) :bool->bool->bool)
         ((((IN) :num#num->(num#num->bool)->bool) (x :num#num))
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
                        ((BIT1 :num->num) (_0 :num)))) (n :num))))
                   ((((IN) :num->(num->bool)->bool) (j :num))
                    ((bitset :num->num->bool) ((p :num->num) (i :num))))))
                 ((((,) :num->num->num#num) (i :num)) (j :num)))))))))))
        ((((/\) :bool->bool->bool)
          ((((IN) :num->(num->bool)->bool)
            (((GABS :((num#num->num)->bool)->num#num->num)
              (\(f :num#num->num).
               (((!) :(num->bool)->bool)
                (\(i :num).
                 (((!) :(num->bool)->bool)
                  (\(b :num).
                   (((GEQ :num->num->bool)
                     ((f :num#num->num)
                      ((((,) :num->num->num#num) (i :num)) (b :num))))
                    ((((*) :num->num->num)
                      ((((EXP) :num->num->num)
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num))))) (b :num)))
                     (i :num))))))))) (x :num#num)))
           ((GSPEC :(num->bool)->num->bool)
            (\(v :num).
             (((?) :(num->bool)->bool)
              (\(i :num).
               ((((SETSPEC :num->bool->num->bool) (v :num))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (i :num))
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (n :num))))
                  ((((IN) :num->(num->bool)->bool)
                    ((index :num->num) (i :num)))
                   ((bitset :num->num->bool)
                    ((p :num->num) ((oddpart :num->num) (i :num)))))))
                (i :num))))))))
         ((((=) :num->num->bool)
           ((\(i :num).
             ((((*) :num->num->num)
               ((((COND :bool->num->num->num)
                  ((((IN) :num->(num->bool)->bool)
                    ((index :num->num) (i :num)))
                   ((bitset :num->num->bool)
                    ((p :num->num) ((oddpart :num->num) (i :num))))))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                ((NUMERAL :num->num) (_0 :num)))) (i :num)))
            (((GABS :((num#num->num)->bool)->num#num->num)
              (\(f :num#num->num).
               (((!) :(num->bool)->bool)
                (\(i :num).
                 (((!) :(num->bool)->bool)
                  (\(b :num).
                   (((GEQ :num->num->bool)
                     ((f :num#num->num)
                      ((((,) :num->num->num#num) (i :num)) (b :num))))
                    ((((*) :num->num->num)
                      ((((EXP) :num->num->num)
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num))))) (b :num)))
                     (i :num))))))))) (x :num#num))))
          (((GABS :((num#num->num)->bool)->num#num->num)
            (\(f :num#num->num).
             (((!) :(num->bool)->bool)
              (\(i :num).
               (((!) :(num->bool)->bool)
                (\(j :num).
                 (((GEQ :num->num->bool)
                   ((f :num#num->num)
                    ((((,) :num->num->num#num) (i :num)) (j :num))))
                  ((((*) :num->num->num)
                    ((((EXP) :num->num->num)
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                     (j :num))) (i :num))))))))) (x :num#num)))))))) [46]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [FORALL_PAIR_THM; IN_ELIM_PAIR_THM])),5,4,3,45;
    (((?) :((num#num->num)->bool)->bool)
     (\(h :num#num->num).
      ((((/\) :bool->bool->bool)
        (((!) :(num->bool)->bool)
         (\(y :num).
          ((((==>) :bool->bool->bool)
            ((((IN) :num->(num->bool)->bool) (y :num))
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(i :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (i :num))
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (n :num))))
                    ((((IN) :num->(num->bool)->bool)
                      ((index :num->num) (i :num)))
                     ((bitset :num->num->bool)
                      ((p :num->num) ((oddpart :num->num) (i :num)))))))
                  (i :num))))))))
           (((?!) :(num#num->bool)->bool)
            (\(x :num#num).
             ((((/\) :bool->bool->bool)
               ((((IN) :num#num->(num#num->bool)->bool) (x :num#num))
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
                              ((BIT1 :num->num) (_0 :num)))) (n :num))))
                         ((((IN) :num->(num->bool)->bool) (j :num))
                          ((bitset :num->num->bool)
                           ((p :num->num) (i :num))))))
                       ((((,) :num->num->num#num) (i :num)) (j :num)))))))))))
              ((((=) :num->num->bool) ((h :num#num->num) (x :num#num)))
               (y :num)))))))))
       (((!) :(num#num->bool)->bool)
        (\(x :num#num).
         ((((==>) :bool->bool->bool)
           ((((IN) :num#num->(num#num->bool)->bool) (x :num#num))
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
                          ((BIT1 :num->num) (_0 :num)))) (n :num))))
                     ((((IN) :num->(num->bool)->bool) (j :num))
                      ((bitset :num->num->bool)
                       ((p :num->num) (i :num))))))
                   ((((,) :num->num->num#num) (i :num)) (j :num)))))))))))
          ((((/\) :bool->bool->bool)
            ((((IN) :num->(num->bool)->bool)
              ((h :num#num->num) (x :num#num)))
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(i :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (i :num))
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (n :num))))
                    ((((IN) :num->(num->bool)->bool)
                      ((index :num->num) (i :num)))
                     ((bitset :num->num->bool)
                      ((p :num->num) ((oddpart :num->num) (i :num)))))))
                  (i :num))))))))
           ((((=) :num->num->bool)
             ((\(i :num).
               ((((*) :num->num->num)
                 ((((COND :bool->num->num->num)
                    ((((IN) :num->(num->bool)->bool)
                      ((index :num->num) (i :num)))
                     ((bitset :num->num->bool)
                      ((p :num->num) ((oddpart :num->num) (i :num))))))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                  ((NUMERAL :num->num) (_0 :num)))) (i :num)))
              ((h :num#num->num) (x :num#num))))
            (((GABS :((num#num->num)->bool)->num#num->num)
              (\(f :num#num->num).
               (((!) :(num->bool)->bool)
                (\(i :num).
                 (((!) :(num->bool)->bool)
                  (\(j :num).
                   (((GEQ :num->num->bool)
                     ((f :num#num->num)
                      ((((,) :num->num->num#num) (i :num)) (j :num))))
                    ((((*) :num->num->num)
                      ((((EXP) :num->num->num)
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num))))) (j :num)))
                     (i :num))))))))) (x :num#num)))))))))) [47]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "\\(i,b). 2 EXP b * i"))),5,4,3,46;
    (nsum:(num#num->bool)->(num#num->num)->num)
    {(i:num),(j:num) | (i:num) IN 1..(n:num) /\
                       (j:num) IN
                       (bitset:num->num->bool) ((p:num->num) (i:num))}
    (\((i:num),(j:num)). 2 EXP (j:num) * (i:num)) =
    (nsum:(num->bool)->(num->num)->num)
    {(i:num) | (i:num) IN 1..(n:num) /\
               (index:num->num) (i:num) IN
               (bitset:num->num->bool)
               ((p:num->num) ((oddpart:num->num) (i:num)))}
    (\(i:num).
         (if (index:num->num) (i:num) IN
             (bitset:num->num->bool)
             ((p:num->num) ((oddpart:num->num) (i:num)))
          then 1
          else 0) *
         (i:num)) [48]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC NSUM_EQ_GENERAL),5,4,3,47;
    (nsum:(num#num->bool)->(num#num->num)->num)
    {(i:num),(j:num) | (i:num) IN 1..(n:num) /\
                       (j:num) IN
                       (bitset:num->num->bool) ((p:num->num) (i:num))}
    (\((i:num),(j:num)). 2 EXP (j:num) * (i:num)) =
    (nsum:(num->bool)->(num->num)->num)
    {(x:num) | (x:num) IN 1..(n:num) /\
               ~((if (index:num->num) (x:num) IN
                     (bitset:num->num->bool)
                     ((p:num->num) ((oddpart:num->num) (x:num)))
                  then 1
                  else 0) *
                 (x:num) =
                 0)}
    (\(i:num).
         (if (index:num->num) (i:num) IN
             (bitset:num->num->bool)
             ((p:num->num) ((oddpart:num->num) (i:num)))
          then 1
          else 0) *
         (i:num)) [49] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "{x | x IN 1 .. n /\\\n         ~((if index x IN bitset (p (oddpart x)) then 1 else 0) * x = 0)} =\n    {i | i IN 1..n /\\ (index i) IN bitset (p(oddpart i))}")
  SUBST1_TAC),5,4,3,11,48;
    (nsum:(num#num->bool)->(num#num->num)->num)
    {(x:num#num) | (x:num#num) IN
                   {(i:num),(j:num) | (i:num) IN 1..(n:num) /\
                                      (j:num) IN
                                      (bitset:num->num->bool)
                                      ((p:num->num) (i:num))} /\
                   ~((\((i:num),(j:num)). 2 EXP (j:num) * (i:num))
                     (x:num#num) =
                     0)}
    (\((i:num),(j:num)). 2 EXP (j:num) * (i:num)) =
    (nsum:(num->bool)->(num->num)->num)
    {(x:num) | (x:num) IN 1..(n:num) /\
               ~((if (index:num->num) (x:num) IN
                     (bitset:num->num->bool)
                     ((p:num->num) ((oddpart:num->num) (x:num)))
                  then 1
                  else 0) *
                 (x:num) =
                 0)}
    (\(i:num).
         (if (index:num->num) (i:num) IN
             (bitset:num->num->bool)
             ((p:num->num) ((oddpart:num->num) (i:num)))
          then 1
          else 0) *
         (i:num)) [50] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "{x | x IN {i,j | i IN 1..n /\\ j IN bitset(p i)} /\\\n         ~((\\(i,j). 2 EXP j * i) x = 0)} =\n    {i,j | i IN 1..n /\\ j IN bitset(p i)}")
  SUBST1_TAC),5,4,3,8,49;
    (nsum:(num#num->bool)->(num#num->num)->num)
    ((support:(num->num->num)->(num#num->num)->(num#num->bool)->num#num->bool)
     ((+):num->num->num)
     (\((i:num),(j:num)). 2 EXP (j:num) * (i:num))
    {(i:num),(j:num) | (i:num) IN 1..(n:num) /\
                       (j:num) IN
                       (bitset:num->num->bool) ((p:num->num) (i:num))})
    (\((i:num),(j:num)). 2 EXP (j:num) * (i:num)) =
    (nsum:(num->bool)->(num->num)->num)
    ((support:(num->num->num)->(num->num)->(num->bool)->num->bool)
     ((+):num->num->num)
     (\(i:num).
          (if (index:num->num) (i:num) IN
              (bitset:num->num->bool)
              ((p:num->num) ((oddpart:num->num) (i:num)))
           then 1
           else 0) *
          (i:num))
    (1..(n:num)))
    (\(i:num).
         (if (index:num->num) (i:num) IN
             (bitset:num->num->bool)
             ((p:num->num) ((oddpart:num->num) (i:num)))
          then 1
          else 0) *
         (i:num)) [51]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [support; NEUTRAL_ADD]),5,4,3,50;
    (nsum:(num#num->bool)->(num#num->num)->num)
    {(i:num),(j:num) | (i:num) IN 1..(n:num) /\
                       (j:num) IN
                       (bitset:num->num->bool) ((p:num->num) (i:num))}
    (\((i:num),(j:num)). 2 EXP (j:num) * (i:num)) =
    (nsum:(num->bool)->(num->num)->num) (1..(n:num))
    (\(i:num).
         (if (index:num->num) (i:num) IN
             (bitset:num->num->bool)
             ((p:num->num) ((oddpart:num->num) (i:num)))
          then 1
          else 0) *
         (i:num)) [52]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM NSUM_SUPPORT]),5,4,3,51;
    (nsum:(num->bool)->(num->num)->num) (1..(n:num))
    (\(i:num).
         (if (index:num->num) (i:num) IN
             (bitset:num->num->bool)
             ((p:num->num) ((oddpart:num->num) (i:num)))
          then 1
          else 0) *
         (i:num)) =
    (nsum:(num#num->bool)->(num#num->num)->num)
    {(i:num),(j:num) | (i:num) IN 1..(n:num) /\
                       (j:num) IN
                       (bitset:num->num->bool) ((p:num->num) (i:num))}
    (\((i:num),(j:num)). 2 EXP (j:num) * (i:num)) [53]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC SYM_CONV),5,4,3,52;
    (nsum:(num->bool)->(num->num)->num) (1..(n:num))
    (\(i:num).
         (if (index:num->num) (i:num) IN
             (bitset:num->num->bool)
             ((p:num->num) ((oddpart:num->num) (i:num)))
          then 1
          else 0) *
         (i:num)) =
    (nsum:(num->bool)->(num->num)->num) (1..(n:num))
    (\(i:num).
         (nsum:(num->bool)->(num->num)->num)
         ((bitset:num->num->bool) ((p:num->num) (i:num)))
         (\(x:num). 2 EXP (x:num) * (i:num))) [54]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [NSUM_NSUM_PRODUCT; FINITE_BITSET; FINITE_NUMSEG]),5,4,3,53;
    (nsum:(num->bool)->(num->num)->num) (1..(n:num))
    (\(i:num).
         (if (index:num->num) (i:num) IN
             (bitset:num->num->bool)
             ((p:num->num) ((oddpart:num->num) (i:num)))
          then 1
          else 0) *
         (i:num)) =
    (nsum:(num->bool)->(num->num)->num) (1..(n:num))
    (\(i:num).
         (nsum:(num->bool)->(num->num)->num)
         ((bitset:num->num->bool) ((p:num->num) (i:num)))
         (\(i:num). 2 EXP (i:num)) *
         (i:num)) [55]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM NSUM_RMUL]),5,4,3,54;
    (nsum:(num->bool)->(num->num)->num) (1..(n:num))
    (\(i:num).
         (if (index:num->num) (i:num) IN
             (bitset:num->num->bool)
             ((p:num->num) ((oddpart:num->num) (i:num)))
          then 1
          else 0) *
         (i:num)) =
    (nsum:(num->bool)->(num->num)->num) (1..(n:num))
    (\(i:num).
         (binarysum:(num->bool)->num)
         ((bitset:num->num->bool) ((p:num->num) (i:num))) *
         (i:num)) [56]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [binarysum]),5,4,3,55;
    (nsum:(num->bool)->(num->num)->num) (1..(n:num))
    (\(i:num).
         (if (index:num->num) (i:num) IN
             (bitset:num->num->bool)
             ((p:num->num) ((oddpart:num->num) (i:num)))
          then 1
          else 0) *
         (i:num)) =
    (nsum:(num->bool)->(num->num)->num) (1..(n:num))
    (\(i:num). (p:num->num) (i:num) * (i:num)) [57] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC ((o) ((o) RAND_CONV BINDER_CONV) LAND_CONV)
  [GSYM BINARYSUM_BITSET]),5,4,3,56;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [distinct_of_odd]),5,4,3,57;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let DISTINCT_OF_ODD = Miz3_inline.prove
 (`!p. p IN {p | p partitions n /\ !i. ~(p(i) = 0) ==> ODD i}
       ==> (distinct_of_odd p) IN {p | p partitions n /\ !i. p(i) <= 1}`,
  ("@binding:100/euler.ml:314:4:DISTINCT_OF_ODD:0", {miz|parameter n be num;
!(p:num->num).
    (p:num->num) IN
    {(p:num->num) | (p:num->num) partitions (n:num) /\
                    (!(i:num).
                         ~((p:num->num) (i:num) = 0)
                         ==> (ODD:num->bool) (i:num))}
    ==> (distinct_of_odd:(num->num)->num->num) (p:num->num) IN
        {(p:num->num) | (p:num->num) partitions (n:num) /\
                        (!(i:num). (p:num->num) (i:num) <= 1)} [1]
proof
  let p be num->num;
  (!(i:num). ~((p:num->num) (i:num) = 0) ==> (ODD:num->bool) (i:num))
  ==> (nsum:(num->bool)->(num->num)->num) (1..(n:num))
      (\(i:num). (p:num->num) (i:num) * (i:num)) =
      (n:num)
  ==> (!(i:num).
           ~((p:num->num) (i:num) = 0)
           ==> 1 <= (i:num) /\ (i:num) <= (n:num))
  ==> ((!(i:num).
            ~((distinct_of_odd:(num->num)->num->num) (p:num->num)
              (i:num) =
              0)
            ==> 1 <= (i:num) /\ (i:num) <= (n:num)) /\
       (nsum:(num->bool)->(num->num)->num) (1..(n:num))
       (\(i:num).
            (distinct_of_odd:(num->num)->num->num) (p:num->num) (i:num) *
            (i:num)) =
       (n:num)) /\
      (!(i:num).
           (distinct_of_odd:(num->num)->num->num) (p:num->num) (i:num) <=
           1) [2]
  proof
    assume !(i:num).
               ~((p:num->num) (i:num) = 0) ==> (ODD:num->bool) (i:num) [3];
    assume (nsum:(num->bool)->(num->num)->num) (1..(n:num))
           (\(i:num). (p:num->num) (i:num) * (i:num)) =
           (n:num) [4];
    assume !(i:num).
               ~((p:num->num) (i:num) = 0)
               ==> 1 <= (i:num) /\ (i:num) <= (n:num) [5];
    !(i:num). (p:num->num) (i:num) * (i:num) <= (n:num) [6]
    proof
      let i be num;
      (p:num->num) (i:num) = 0
      ==> (p:num->num) (i:num) * (i:num) <= (n:num) [7]
      proof
        assume (p:num->num) (i:num) = 0 [8];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [MULT_CLAUSES; LE_0]),5,4,3,8;
      ~((p:num->num) (i:num) = 0)
      ==> (p:num->num) (i:num) * (i:num) <= (n:num) [9]
      proof
        assume ~((p:num->num) (i:num) = 0) [10];
        (p:num->num) (i:num) * (i:num) <= (n:num) [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [NSUM_BOUND_LEMMA]),5,4,3,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES; LE_0]),5,4,3,10,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(p:num->num) i = 0")),5,4,3,7,9;
    (!(i:num). (p:num->num) (i:num) * (i:num) <= (n:num)) /\
    (!(i:num). ~((p:num->num) (i:num) = 0) ==> (ODD:num->bool) (i:num)) [12]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,6;
    !(i:num).
        ~((distinct_of_odd:(num->num)->num->num) (p:num->num) (i:num) =
          0)
        ==> 1 <= (i:num) /\ (i:num) <= (n:num) [13]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC SUPPORT_DISTINCT_OF_ODD),5,4,3,12;
    (!(i:num).
         ~((p:num->num) (i:num) = 0)
         ==> 1 <= (i:num) /\ (i:num) <= (n:num)) /\
    (!(i:num). (p:num->num) (i:num) * (i:num) <= (n:num)) /\
    (!(i:num). ~((p:num->num) (i:num) = 0) ==> (ODD:num->bool) (i:num)) [14]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,6;
    (nsum:(num->bool)->(num->num)->num) (1..(n:num))
    (\(i:num).
         (distinct_of_odd:(num->num)->num->num) (p:num->num) (i:num) *
         (i:num)) =
    (nsum:(num->bool)->(num->num)->num) (1..(n:num))
    (\(i:num). (p:num->num) (i:num) * (i:num)) [15]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC NSUM_DISTINCT_OF_ODD),5,4,3,14;
    (nsum:(num->bool)->(num->num)->num) (1..(n:num))
    (\(i:num).
         (distinct_of_odd:(num->num)->num->num) (p:num->num) (i:num) *
         (i:num)) =
    (n:num) [16]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th])),5,4,3,15;
    (!(i:num).
         ~((distinct_of_odd:(num->num)->num->num) (p:num->num) (i:num) =
           0)
         ==> 1 <= (i:num) /\ (i:num) <= (n:num)) /\
    (nsum:(num->bool)->(num->num)->num) (1..(n:num))
    (\(i:num).
         (distinct_of_odd:(num->num)->num->num) (p:num->num) (i:num) *
         (i:num)) =
    (n:num) [17]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),5,4,3,13,16;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [DISTINCT_DISTINCT_OF_ODD]),5,4,3,17;
  ((!(i:num).
        ~((p:num->num) (i:num) = 0)
        ==> 1 <= (i:num) /\ (i:num) <= (n:num)) /\
   (nsum:(num->bool)->(num->num)->num) (1..(n:num))
   (\(i:num). (p:num->num) (i:num) * (i:num)) =
   (n:num)) /\
  (!(i:num). ~((p:num->num) (i:num) = 0) ==> (ODD:num->bool) (i:num))
  ==> ((!(i:num).
            ~((distinct_of_odd:(num->num)->num->num) (p:num->num)
              (i:num) =
              0)
            ==> 1 <= (i:num) /\ (i:num) <= (n:num)) /\
       (nsum:(num->bool)->(num->num)->num) (1..(n:num))
       (\(i:num).
            (distinct_of_odd:(num->num)->num->num) (p:num->num) (i:num) *
            (i:num)) =
       (n:num)) /\
      (!(i:num).
           (distinct_of_odd:(num->num)->num->num) (p:num->num) (i:num) <=
           1) [18] by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_ELIM_THM; partitions]),18;
|miz}));;

let ODD_OF_DISTINCT = Miz3_inline.prove
 (`!p. p IN {p | p partitions n /\ !i. p(i) <= 1}
       ==> (odd_of_distinct p) IN
           {p | p partitions n /\ !i. ~(p(i) = 0) ==> ODD i}`,
  ("@binding:100/euler.ml:327:4:ODD_OF_DISTINCT:0", {miz|parameter n be num;
!(p:num->num).
    (p:num->num) IN
    {(p:num->num) | (p:num->num) partitions (n:num) /\
                    (!(i:num). (p:num->num) (i:num) <= 1)}
    ==> (odd_of_distinct:(num->num)->num->num) (p:num->num) IN
        {(p:num->num) | (p:num->num) partitions (n:num) /\
                        (!(i:num).
                             ~((p:num->num) (i:num) = 0)
                             ==> (ODD:num->bool) (i:num))} [1]
proof
  let p be num->num;
  (!(i:num). (p:num->num) (i:num) <= 1)
  ==> (nsum:(num->bool)->(num->num)->num) (1..(n:num))
      (\(i:num). (p:num->num) (i:num) * (i:num)) =
      (n:num)
  ==> (!(i:num).
           ~((p:num->num) (i:num) = 0)
           ==> 1 <= (i:num) /\ (i:num) <= (n:num))
  ==> ((!(i:num).
            ~((odd_of_distinct:(num->num)->num->num) (p:num->num)
              (i:num) =
              0)
            ==> 1 <= (i:num) /\ (i:num) <= (n:num)) /\
       (nsum:(num->bool)->(num->num)->num) (1..(n:num))
       (\(i:num).
            (odd_of_distinct:(num->num)->num->num) (p:num->num) (i:num) *
            (i:num)) =
       (n:num)) /\
      (!(i:num).
           ~((odd_of_distinct:(num->num)->num->num) (p:num->num)
             (i:num) =
             0)
           ==> (ODD:num->bool) (i:num)) [2]
  proof
    assume !(i:num). (p:num->num) (i:num) <= 1 [3];
    assume (nsum:(num->bool)->(num->num)->num) (1..(n:num))
           (\(i:num). (p:num->num) (i:num) * (i:num)) =
           (n:num) [4];
    assume !(i:num).
               ~((p:num->num) (i:num) = 0)
               ==> 1 <= (i:num) /\ (i:num) <= (n:num) [5];
    !(i:num).
        ~((odd_of_distinct:(num->num)->num->num) (p:num->num) (i:num) =
          0)
        ==> 1 <= (i:num) /\ (i:num) <= (n:num) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [SUPPORT_ODD_OF_DISTINCT]),5,4,3;
    !(i:num).
        (odd_of_distinct:(num->num)->num->num) (p:num->num) (i:num) *
        (i:num) <=
        (n:num) [7]
    proof
      let i be num;
      (ODD:num->bool) (i:num)
      ==> (nsum:(num->bool)->(num->num)->num)
          {(j:num) | (p:num->num) (2 EXP (j:num) * (i:num)) = 1}
          (\(j:num). 2 EXP (j:num)) *
          (i:num) <=
          (n:num) [8]
      proof
        assume (ODD:num->bool) (i:num) [9];
        !(x:num).
            (p:num->num) (x:num) = 1
            ==> 1 <= (x:num) /\ (x:num) <= (n:num) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [ARITH_RULE (parse_term "~(1 = 0)")]),5,4,3,9;
        (FINITE:(num->bool)->bool) (1..(n:num)) /\
        {(i:num) | (p:num->num) (i:num) = 1} SUBSET 1..(n:num) [11]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [FINITE_NUMSEG; SUBSET; IN_NUMSEG; IN_ELIM_THM]),5,4,3,9,10;
        ?(t:num->bool).
            (FINITE:(num->bool)->bool) (t:num->bool) /\
            {(i:num) | (p:num->num) (i:num) = 1} SUBSET (t:num->bool) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "1..n")),5,4,3,9,11;
        (FINITE:(num->bool)->bool) {(i:num) | (p:num->num) (i:num) = 1} [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),5,4,3,9,12;
        (FINITE:(num->bool)->bool) {(i:num) | (p:num->num) (i:num) = 1}
        ==> (nsum:(num->bool)->(num->num)->num)
            {(j:num) | (p:num->num) (2 EXP (j:num) * (i:num)) = 1}
            (\(x:num). 2 EXP (x:num) * (i:num)) <=
            (n:num) [14]
        proof
          assume (FINITE:(num->bool)->bool)
                 {(i:num) | (p:num->num) (i:num) = 1} [15];
          (IMAGE:(num->num)->(num->bool)->num->bool)
          (\(j:num). 2 EXP (j:num) * (i:num))
          {(j:num) | (p:num->num) (2 EXP (j:num) * (i:num)) = 1} SUBSET
          {(i:num) | (p:num->num) (i:num) = 1} [16]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (SET_TAC []),5,4,3,9,15;
          ((((/\) :bool->bool->bool)
            ((FINITE :(num->bool)->bool)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(i :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((=) :num->num->bool) ((p :num->num) (i :num)))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                  (i :num))))))))
           ((((SUBSET) :(num->bool)->(num->bool)->bool)
             (((IMAGE :(num->num)->(num->bool)->num->bool)
               (\(j :num).
                ((((*) :num->num->num)
                  ((((EXP) :num->num->num)
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                   (j :num))) (i :num))))
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(j :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((((=) :num->num->bool)
                      ((p :num->num)
                       ((((*) :num->num->num)
                         ((((EXP) :num->num->num)
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num))))) (j :num)))
                        (i :num))))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                   (j :num))))))))
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(i :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((((=) :num->num->bool) ((p :num->num) (i :num)))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                 (i :num)))))))) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,9,15,16;
          (nsum:(num->bool)->(num->num)->num)
          ((IMAGE:(num->num)->(num->bool)->num->bool)
           (\(j:num). 2 EXP (j:num) * (i:num))
          {(j:num) | (p:num->num) (2 EXP (j:num) * (i:num)) = 1})
          (\(j:num). (j:num)) <=
          (nsum:(num->bool)->(num->num)->num)
          {(i:num) | (p:num->num) (i:num) = 1}
          (\(j:num). (j:num)) [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NSUM_SUBSET_SIMPLE),5,4,3,9,15,17;
          !(x:num).
              (x:num) IN {(i:num) | (p:num->num) (i:num) = 1}
              ==> (\(j:num). (j:num)) (x:num) =
                  (\(j:num). (p:num->num) (j:num) * (j:num)) (x:num) [19]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (SIMP_TAC [IN_ELIM_THM; MULT_CLAUSES])),5,4,3,9,15;
          ((((=) :num->num->bool)
            (((nsum :(num->bool)->(num->num)->num)
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(i :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((((=) :num->num->bool) ((p :num->num) (i :num)))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                   (i :num))))))) (\(j :num). (j :num))))
           (((nsum :(num->bool)->(num->num)->num)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(i :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((=) :num->num->bool) ((p :num->num) (i :num)))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                  (i :num)))))))
            (\(j :num).
             ((((*) :num->num->num) ((p :num->num) (j :num))) (j :num))))) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NSUM_EQ),5,4,3,9,15,19;
          ((((<=) :num->num->bool)
            (((nsum :(num->bool)->(num->num)->num)
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(i :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((((=) :num->num->bool) ((p :num->num) (i :num)))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                   (i :num))))))) (\(j :num). (j :num))))
           (((nsum :(num->bool)->(num->num)->num)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(i :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((=) :num->num->bool) ((p :num->num) (i :num)))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                  (i :num)))))))
            (\(j :num).
             ((((*) :num->num->num) ((p :num->num) (j :num))) (j :num))))) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP_LE),5,4,3,9,15,20;
          (FINITE:(num->bool)->bool) (1..(n:num)) /\
          {(i:num) | (p:num->num) (i:num) = 1} SUBSET 1..(n:num) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [FINITE_NUMSEG; SUBSET; IN_NUMSEG; IN_ELIM_THM]),5,3,9,15,10;
          (nsum:(num->bool)->(num->num)->num)
          {(i:num) | (p:num->num) (i:num) = 1}
          (\(j:num). (p:num->num) (j:num) * (j:num)) <=
          (nsum:(num->bool)->(num->num)->num) (1..(n:num))
          (\(i:num). (p:num->num) (i:num) * (i:num)) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC NSUM_SUBSET_SIMPLE),5,3,9,15,22;
          (nsum:(num->bool)->(num->num)->num)
          {(i:num) | (p:num->num) (i:num) = 1}
          (\(j:num). (p:num->num) (j:num) * (j:num)) <=
          (n:num) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th])),5,4,3,9,15,23;
          ((((/\) :bool->bool->bool)
            ((((<=) :num->num->bool)
              (((nsum :(num->bool)->(num->num)->num)
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(i :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      ((((=) :num->num->bool) ((p :num->num) (i :num)))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))) (i :num)))))))
               (\(j :num). (j :num))))
             (((nsum :(num->bool)->(num->num)->num)
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(i :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     ((((=) :num->num->bool) ((p :num->num) (i :num)))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))) (i :num)))))))
              (\(j :num).
               ((((*) :num->num->num) ((p :num->num) (j :num)))
                (j :num))))))
           ((((<=) :num->num->bool)
             (((nsum :(num->bool)->(num->num)->num)
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(i :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     ((((=) :num->num->bool) ((p :num->num) (i :num)))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))) (i :num)))))))
              (\(j :num).
               ((((*) :num->num->num) ((p :num->num) (j :num)))
                (j :num))))) (n :num))) [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,9,15,21,24;
          ?(n':num).
              (nsum:(num->bool)->(num->num)->num)
              {(i:num) | (p:num->num) (i:num) = 1}
              (\(j:num). (j:num)) <=
              (n':num) /\
              (n':num) <= (n:num) [26]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "nsum {i | p(i) = 1} (\\j. p(j) * j)")),5,4,3,9,15,25;
          (nsum:(num->bool)->(num->num)->num)
          {(i:num) | (p:num->num) (i:num) = 1}
          (\(j:num). (j:num)) <=
          (n:num) [27]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),5,4,3,9,15,26;
          ((((/\) :bool->bool->bool)
            ((((<=) :num->num->bool)
              (((nsum :(num->bool)->(num->num)->num)
                (((IMAGE :(num->num)->(num->bool)->num->bool)
                  (\(j :num).
                   ((((*) :num->num->num)
                     ((((EXP) :num->num->num)
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                      (j :num))) (i :num))))
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(j :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       ((((=) :num->num->bool)
                         ((p :num->num)
                          ((((*) :num->num->num)
                            ((((EXP) :num->num->num)
                              ((NUMERAL :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num)))))
                             (j :num))) (i :num))))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))) (j :num))))))))
               (\(j :num). (j :num))))
             (((nsum :(num->bool)->(num->num)->num)
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(i :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     ((((=) :num->num->bool) ((p :num->num) (i :num)))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))) (i :num)))))))
              (\(j :num). (j :num)))))
           ((((<=) :num->num->bool)
             (((nsum :(num->bool)->(num->num)->num)
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(i :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     ((((=) :num->num->bool) ((p :num->num) (i :num)))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))) (i :num)))))))
              (\(j :num). (j :num)))) (n :num))) [28]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,9,15,18,27;
          ?(n':num).
              (nsum:(num->bool)->(num->num)->num)
              ((IMAGE:(num->num)->(num->bool)->num->bool)
               (\(j:num). 2 EXP (j:num) * (i:num))
              {(j:num) | (p:num->num) (2 EXP (j:num) * (i:num)) = 1})
              (\(j:num). (j:num)) <=
              (n':num) /\
              (n':num) <= (n:num) [29]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "nsum {i | p(i) = 1} (\\j. j)")),5,4,3,9,15,28;
          (nsum:(num->bool)->(num->num)->num)
          ((IMAGE:(num->num)->(num->bool)->num->bool)
           (\(j:num). 2 EXP (j:num) * (i:num))
          {(j:num) | (p:num->num) (2 EXP (j:num) * (i:num)) = 1})
          (\(j:num). (j:num)) <=
          (n:num) [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),5,4,3,9,15,29;
          (nsum:(num->bool)->(num->num)->num)
          {(j:num) | (p:num->num) (2 EXP (j:num) * (i:num)) = 1}
          ((\(j:num). (j:num)) o (\(j:num). 2 EXP (j:num) * (i:num))) <=
          (n:num) [31]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM NSUM_IMAGE; INDEX_ODDPART_UNIQUE]),5,4,3,9,15,30;
          (nsum:(num->bool)->(num->num)->num)
          {(j:num) | (p:num->num) (2 EXP (j:num) * (i:num)) = 1}
          (\(x:num). 2 EXP (x:num) * (i:num)) <=
          (n:num) [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [GSYM (REWRITE_CONV [o_DEF] (parse_term "(\\j. j) o (\\j. 2 EXP j * i)"))]),5,4,3,9,15,31;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC),5,4,3,9,15,32;
        (nsum:(num->bool)->(num->num)->num)
        {(j:num) | (p:num->num) (2 EXP (j:num) * (i:num)) = 1}
        (\(x:num). 2 EXP (x:num) * (i:num)) <=
        (n:num) [33]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "FINITE {i:num | p(i) = 1}") ASSUME_TAC),5,4,3,9,13,14;
        (nsum:(num->bool)->(num->num)->num)
        {(j:num) | (p:num->num) (2 EXP (j:num) * (i:num)) = 1}
        (\(j:num). 2 EXP (j:num)) *
        (i:num) <=
        (n:num) [34]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM NSUM_RMUL]),5,4,3,9,33;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LE_0; MULT_CLAUSES]),5,4,3,9,34;
      ~(ODD:num->bool) (i:num) ==> 0 * (i:num) <= (n:num) [35]
      proof
        assume ~(ODD:num->bool) (i:num) [36];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [LE_0; MULT_CLAUSES]),5,4,3,36;
      (if (ODD:num->bool) (i:num)
       then (nsum:(num->bool)->(num->num)->num)
            {(j:num) | (p:num->num) (2 EXP (j:num) * (i:num)) = 1}
            (\(j:num). 2 EXP (j:num))
       else 0) *
      (i:num) <=
      (n:num) [37]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),5,4,3,8,35;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [odd_of_distinct]),5,4,3,37;
    (!(i:num).
         ~((odd_of_distinct:(num->num)->num->num) (p:num->num) (i:num) =
           0)
         ==> 1 <= (i:num) /\ (i:num) <= (n:num)) /\
    (!(i:num).
         (odd_of_distinct:(num->num)->num->num) (p:num->num) (i:num) *
         (i:num) <=
         (n:num)) [38]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),5,4,3,6,7;
    (!(i:num).
         ~((odd_of_distinct:(num->num)->num->num) (p:num->num) (i:num) =
           0)
         ==> 1 <= (i:num) /\ (i:num) <= (n:num)) /\
    (!(i:num).
         (odd_of_distinct:(num->num)->num->num) (p:num->num) (i:num) *
         (i:num) <=
         (n:num)) /\
    (!(i:num).
         ~((odd_of_distinct:(num->num)->num->num) (p:num->num) (i:num) =
           0)
         ==> (ODD:num->bool) (i:num)) [39]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ODD_ODD_OF_DISTINCT]),5,4,3,38;
    (nsum:(num->bool)->(num->num)->num) (1..(n:num))
    (\(i:num).
         (distinct_of_odd:(num->num)->num->num)
         ((odd_of_distinct:(num->num)->num->num) (p:num->num))
         (i:num) *
         (i:num)) =
    (nsum:(num->bool)->(num->num)->num) (1..(n:num))
    (\(i:num).
         (odd_of_distinct:(num->num)->num->num) (p:num->num) (i:num) *
         (i:num)) [40]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC NSUM_DISTINCT_OF_ODD),5,4,3,39;
    (nsum:(num->bool)->(num->num)->num) (1..(n:num))
    (\(i:num).
         (odd_of_distinct:(num->num)->num->num) (p:num->num) (i:num) *
         (i:num)) =
    (nsum:(num->bool)->(num->num)->num) (1..(n:num))
    (\(i:num).
         (distinct_of_odd:(num->num)->num->num)
         ((odd_of_distinct:(num->num)->num->num) (p:num->num))
         (i:num) *
         (i:num)) [41]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC SYM_CONV),5,4,3,40;
    !(i:num).
        (distinct_of_odd:(num->num)->num->num)
        ((odd_of_distinct:(num->num)->num->num) (p:num->num))
        (i:num) *
        (i:num) =
        (p:num->num) (i:num) * (i:num) [42]
    proof
      let i be num;
      ((*):num->num->num)
      ((distinct_of_odd:(num->num)->num->num)
       ((odd_of_distinct:(num->num)->num->num) (p:num->num))
      (i:num)) =
      ((*):num->num->num) ((p:num->num) (i:num)) [43]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [DISTINCT_OF_ODD_OF_DISTINCT]),5,3;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_THM_TAC),5,3,43;
    (\(i:num).
         (distinct_of_odd:(num->num)->num->num)
         ((odd_of_distinct:(num->num)->num->num) (p:num->num))
         (i:num) *
         (i:num)) =
    (\(i:num). (p:num->num) (i:num) * (i:num)) [44]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ABS_TAC),5,3,42;
    (nsum:(num->bool)->(num->num)->num) (1..(n:num))
    (\(i:num).
         (distinct_of_odd:(num->num)->num->num)
         ((odd_of_distinct:(num->num)->num->num) (p:num->num))
         (i:num) *
         (i:num)) =
    (nsum:(num->bool)->(num->num)->num) (1..(n:num))
    (\(i:num). (p:num->num) (i:num) * (i:num)) [45]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_TERM_TAC),5,3,44;
    (nsum:(num->bool)->(num->num)->num) (1..(n:num))
    (\(i:num).
         (distinct_of_odd:(num->num)->num->num)
         ((odd_of_distinct:(num->num)->num->num) (p:num->num))
         (i:num) *
         (i:num)) =
    (n:num) [46]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th])),5,4,3,45;
    (nsum:(num->bool)->(num->num)->num) (1..(n:num))
    (\(i:num).
         (odd_of_distinct:(num->num)->num->num) (p:num->num) (i:num) *
         (i:num)) =
    (nsum:(num->bool)->(num->num)->num) (1..(n:num))
    (\(i:num).
         (distinct_of_odd:(num->num)->num->num)
         ((odd_of_distinct:(num->num)->num->num) (p:num->num))
         (i:num) *
         (i:num)) /\
    (nsum:(num->bool)->(num->num)->num) (1..(n:num))
    (\(i:num).
         (distinct_of_odd:(num->num)->num->num)
         ((odd_of_distinct:(num->num)->num->num) (p:num->num))
         (i:num) *
         (i:num)) =
    (n:num) [47]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),5,4,3,41,46;
    ?(y:num).
        (nsum:(num->bool)->(num->num)->num) (1..(n:num))
        (\(i:num).
             (odd_of_distinct:(num->num)->num->num) (p:num->num)
             (i:num) *
             (i:num)) =
        (y:num) /\
        (y:num) = (n:num) [48]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term "nsum(1..n) (\\i. distinct_of_odd(odd_of_distinct p) i * i)")),5,4,3,47;
    (nsum:(num->bool)->(num->num)->num) (1..(n:num))
    (\(i:num).
         (odd_of_distinct:(num->num)->num->num) (p:num->num) (i:num) *
         (i:num)) =
    (n:num) [49]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC EQ_TRANS),5,4,3,48;
    (!(i:num).
         ~((odd_of_distinct:(num->num)->num->num) (p:num->num) (i:num) =
           0)
         ==> 1 <= (i:num) /\ (i:num) <= (n:num)) /\
    (nsum:(num->bool)->(num->num)->num) (1..(n:num))
    (\(i:num).
         (odd_of_distinct:(num->num)->num->num) (p:num->num) (i:num) *
         (i:num)) =
    (n:num) [50]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),5,4,3,6,49;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ODD_ODD_OF_DISTINCT]),5,4,3,50;
  ((!(i:num).
        ~((p:num->num) (i:num) = 0)
        ==> 1 <= (i:num) /\ (i:num) <= (n:num)) /\
   (nsum:(num->bool)->(num->num)->num) (1..(n:num))
   (\(i:num). (p:num->num) (i:num) * (i:num)) =
   (n:num)) /\
  (!(i:num). (p:num->num) (i:num) <= 1)
  ==> ((!(i:num).
            ~((odd_of_distinct:(num->num)->num->num) (p:num->num)
              (i:num) =
              0)
            ==> 1 <= (i:num) /\ (i:num) <= (n:num)) /\
       (nsum:(num->bool)->(num->num)->num) (1..(n:num))
       (\(i:num).
            (odd_of_distinct:(num->num)->num->num) (p:num->num) (i:num) *
            (i:num)) =
       (n:num)) /\
      (!(i:num).
           ~((odd_of_distinct:(num->num)->num->num) (p:num->num)
             (i:num) =
             0)
           ==> (ODD:num->bool) (i:num)) [51]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [partitions; IN_ELIM_THM]),51;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Euler's partition theorem:                                                *)
(*                                                                           *)
(* The number of partitions into distinct numbers is equal to the number of  *)
(* partitions into odd numbers (and there are only finitely many of each).   *)
(* ------------------------------------------------------------------------- *)

let EULER_PARTITION_THEOREM = Miz3_inline.prove
 (`FINITE {p | p partitions n /\ !i. p(i) <= 1} /\
   FINITE {p | p partitions n /\ !i. ~(p(i) = 0) ==> ODD i} /\
   CARD {p | p partitions n /\ !i. p(i) <= 1} =
   CARD {p | p partitions n /\ !i. ~(p(i) = 0) ==> ODD i}`,
  ("@binding:100/euler.ml:375:4:EULER_PARTITION_THEOREM:0", {miz|parameter n be num;
((((/\) :bool->bool->bool)
  ((FINITE :((num->num)->bool)->bool)
   ((GSPEC :((num->num)->bool)->(num->num)->bool)
    (\(v :num->num).
     (((?) :((num->num)->bool)->bool)
      (\(p :num->num).
       ((((SETSPEC :(num->num)->bool->(num->num)->bool) (v :num->num))
         ((((/\) :bool->bool->bool)
           ((((partitions) :(num->num)->num->bool) (p :num->num))
            (n :num)))
          (((!) :(num->bool)->bool)
           (\(i :num).
            ((((<=) :num->num->bool) ((p :num->num) (i :num)))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
        (p :num->num))))))))
 ((((/\) :bool->bool->bool)
   ((FINITE :((num->num)->bool)->bool)
    ((GSPEC :((num->num)->bool)->(num->num)->bool)
     (\(v :num->num).
      (((?) :((num->num)->bool)->bool)
       (\(p :num->num).
        ((((SETSPEC :(num->num)->bool->(num->num)->bool) (v :num->num))
          ((((/\) :bool->bool->bool)
            ((((partitions) :(num->num)->num->bool) (p :num->num))
             (n :num)))
           (((!) :(num->bool)->bool)
            (\(i :num).
             ((((==>) :bool->bool->bool)
               (((~) :bool->bool)
                ((((=) :num->num->bool) ((p :num->num) (i :num)))
                 ((NUMERAL :num->num) (_0 :num)))))
              ((ODD :num->bool) (i :num))))))) (p :num->num))))))))
  ((((=) :num->num->bool)
    ((CARD :((num->num)->bool)->num)
     ((GSPEC :((num->num)->bool)->(num->num)->bool)
      (\(v :num->num).
       (((?) :((num->num)->bool)->bool)
        (\(p :num->num).
         ((((SETSPEC :(num->num)->bool->(num->num)->bool)
            (v :num->num))
           ((((/\) :bool->bool->bool)
             ((((partitions) :(num->num)->num->bool) (p :num->num))
              (n :num)))
            (((!) :(num->bool)->bool)
             (\(i :num).
              ((((<=) :num->num->bool) ((p :num->num) (i :num)))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
          (p :num->num))))))))
   ((CARD :((num->num)->bool)->num)
    ((GSPEC :((num->num)->bool)->(num->num)->bool)
     (\(v :num->num).
      (((?) :((num->num)->bool)->bool)
       (\(p :num->num).
        ((((SETSPEC :(num->num)->bool->(num->num)->bool) (v :num->num))
          ((((/\) :bool->bool->bool)
            ((((partitions) :(num->num)->num->bool) (p :num->num))
             (n :num)))
           (((!) :(num->bool)->bool)
            (\(i :num).
             ((((==>) :bool->bool->bool)
               (((~) :bool->bool)
                ((((=) :num->num->bool) ((p :num->num) (i :num)))
                 ((NUMERAL :num->num) (_0 :num)))))
              ((ODD :num->bool) (i :num))))))) (p :num->num)))))))))) [1]
proof
  !(p:num->num).
      (p:num->num) IN
      {(p:num->num) | (p:num->num) partitions (n:num) /\
                      (!(i:num). (p:num->num) (i:num) <= 1)}
      ==> (distinct_of_odd:(num->num)->num->num)
          ((odd_of_distinct:(num->num)->num->num) (p:num->num)) =
          (p:num->num) [2]
  proof
    let p be num->num;
    (!(i:num). (p:num->num) (i:num) <= 1)
    ==> (nsum:(num->bool)->(num->num)->num) (1..(n:num))
        (\(i:num). (p:num->num) (i:num) * (i:num)) =
        (n:num)
    ==> (!(i:num).
             ~((p:num->num) (i:num) = 0)
             ==> 1 <= (i:num) /\ (i:num) <= (n:num))
    ==> (distinct_of_odd:(num->num)->num->num)
        ((odd_of_distinct:(num->num)->num->num) (p:num->num)) =
        (p:num->num) [3]
    proof
      assume !(i:num). (p:num->num) (i:num) <= 1 [4];
      assume (nsum:(num->bool)->(num->num)->num) (1..(n:num))
             (\(i:num). (p:num->num) (i:num) * (i:num)) =
             (n:num) [5];
      assume !(i:num).
                 ~((p:num->num) (i:num) = 0)
                 ==> 1 <= (i:num) /\ (i:num) <= (n:num) [6];
      (!(i:num).
           ~((p:num->num) (i:num) = 0)
           ==> 1 <= (i:num) /\ (i:num) <= (n:num)) /\
      (!(i:num). (p:num->num) (i:num) <= 1) [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),6,5,4;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC DISTINCT_OF_ODD_OF_DISTINCT),6,5,4,7;
    ((!(i:num).
          ~((p:num->num) (i:num) = 0)
          ==> 1 <= (i:num) /\ (i:num) <= (n:num)) /\
     (nsum:(num->bool)->(num->num)->num) (1..(n:num))
     (\(i:num). (p:num->num) (i:num) * (i:num)) =
     (n:num)) /\
    (!(i:num). (p:num->num) (i:num) <= 1)
    ==> (distinct_of_odd:(num->num)->num->num)
        ((odd_of_distinct:(num->num)->num->num) (p:num->num)) =
        (p:num->num) [8] by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_ELIM_THM; partitions]),8;
  !(x:num->num).
      (x:num->num) IN
      {(p:num->num) | (p:num->num) partitions (n:num) /\
                      (!(i:num). (p:num->num) (i:num) <= 1)}
      ==> (distinct_of_odd:(num->num)->num->num)
          ((odd_of_distinct:(num->num)->num->num) (x:num->num)) =
          (x:num->num) [9]
    by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "p:num->num")),2;
  !(p:num->num).
      (p:num->num) IN
      {(p:num->num) | (p:num->num) partitions (n:num) /\
                      (!(i:num).
                           ~((p:num->num) (i:num) = 0)
                           ==> (ODD:num->bool) (i:num))}
      ==> (odd_of_distinct:(num->num)->num->num)
          ((distinct_of_odd:(num->num)->num->num) (p:num->num)) =
          (p:num->num) [10]
  proof
    let p be num->num;
    (!(i:num). ~((p:num->num) (i:num) = 0) ==> (ODD:num->bool) (i:num))
    ==> (nsum:(num->bool)->(num->num)->num) (1..(n:num))
        (\(i:num). (p:num->num) (i:num) * (i:num)) =
        (n:num)
    ==> (!(i:num).
             ~((p:num->num) (i:num) = 0)
             ==> 1 <= (i:num) /\ (i:num) <= (n:num))
    ==> (odd_of_distinct:(num->num)->num->num)
        ((distinct_of_odd:(num->num)->num->num) (p:num->num)) =
        (p:num->num) [11]
    proof
      assume !(i:num).
                 ~((p:num->num) (i:num) = 0)
                 ==> (ODD:num->bool) (i:num) [12];
      assume (nsum:(num->bool)->(num->num)->num) (1..(n:num))
             (\(i:num). (p:num->num) (i:num) * (i:num)) =
             (n:num) [13];
      assume !(i:num).
                 ~((p:num->num) (i:num) = 0)
                 ==> 1 <= (i:num) /\ (i:num) <= (n:num) [14];
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC ODD_OF_DISTINCT_OF_ODD),14,13,12,12;
    ((!(i:num).
          ~((p:num->num) (i:num) = 0)
          ==> 1 <= (i:num) /\ (i:num) <= (n:num)) /\
     (nsum:(num->bool)->(num->num)->num) (1..(n:num))
     (\(i:num). (p:num->num) (i:num) * (i:num)) =
     (n:num)) /\
    (!(i:num). ~((p:num->num) (i:num) = 0) ==> (ODD:num->bool) (i:num))
    ==> (odd_of_distinct:(num->num)->num->num)
        ((distinct_of_odd:(num->num)->num->num) (p:num->num)) =
        (p:num->num) [15] by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),11;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_ELIM_THM; partitions]),15;
  !(y:num->num).
      (y:num->num) IN
      {(p:num->num) | (p:num->num) partitions (n:num) /\
                      (!(i:num).
                           ~((p:num->num) (i:num) = 0)
                           ==> (ODD:num->bool) (i:num))}
      ==> (odd_of_distinct:(num->num)->num->num)
          ((distinct_of_odd:(num->num)->num->num) (y:num->num)) =
          (y:num->num) [16]
    by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "p:num->num")),10;
  (!(x:num->num).
       (x:num->num) IN
       {(p:num->num) | (p:num->num) partitions (n:num) /\
                       (!(i:num). (p:num->num) (i:num) <= 1)}
       ==> (distinct_of_odd:(num->num)->num->num)
           ((odd_of_distinct:(num->num)->num->num) (x:num->num)) =
           (x:num->num)) /\
  (!(y:num->num).
       (y:num->num) IN
       {(p:num->num) | (p:num->num) partitions (n:num) /\
                       (!(i:num).
                            ~((p:num->num) (i:num) = 0)
                            ==> (ODD:num->bool) (i:num))}
       ==> (odd_of_distinct:(num->num)->num->num)
           ((distinct_of_odd:(num->num)->num->num) (y:num->num)) =
           (y:num->num)) [17] by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),9,16;
  ((((/\) :bool->bool->bool)
    (((!) :((num->num)->bool)->bool)
     (\(x :num->num).
      ((((==>) :bool->bool->bool)
        ((((IN) :(num->num)->((num->num)->bool)->bool) (x :num->num))
         ((GSPEC :((num->num)->bool)->(num->num)->bool)
          (\(v :num->num).
           (((?) :((num->num)->bool)->bool)
            (\(p :num->num).
             ((((SETSPEC :(num->num)->bool->(num->num)->bool)
                (v :num->num))
               ((((/\) :bool->bool->bool)
                 ((((partitions) :(num->num)->num->bool) (p :num->num))
                  (n :num)))
                (((!) :(num->bool)->bool)
                 (\(i :num).
                  ((((<=) :num->num->bool) ((p :num->num) (i :num)))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
              (p :num->num))))))))
       ((((IN) :(num->num)->((num->num)->bool)->bool)
         ((odd_of_distinct :(num->num)->num->num) (x :num->num)))
        ((GSPEC :((num->num)->bool)->(num->num)->bool)
         (\(v :num->num).
          (((?) :((num->num)->bool)->bool)
           (\(p :num->num).
            ((((SETSPEC :(num->num)->bool->(num->num)->bool)
               (v :num->num))
              ((((/\) :bool->bool->bool)
                ((((partitions) :(num->num)->num->bool) (p :num->num))
                 (n :num)))
               (((!) :(num->bool)->bool)
                (\(i :num).
                 ((((==>) :bool->bool->bool)
                   (((~) :bool->bool)
                    ((((=) :num->num->bool) ((p :num->num) (i :num)))
                     ((NUMERAL :num->num) (_0 :num)))))
                  ((ODD :num->bool) (i :num))))))) (p :num->num)))))))))))
   ((((/\) :bool->bool->bool)
     (((!) :((num->num)->bool)->bool)
      (\(y :num->num).
       ((((==>) :bool->bool->bool)
         ((((IN) :(num->num)->((num->num)->bool)->bool) (y :num->num))
          ((GSPEC :((num->num)->bool)->(num->num)->bool)
           (\(v :num->num).
            (((?) :((num->num)->bool)->bool)
             (\(p :num->num).
              ((((SETSPEC :(num->num)->bool->(num->num)->bool)
                 (v :num->num))
                ((((/\) :bool->bool->bool)
                  ((((partitions) :(num->num)->num->bool)
                    (p :num->num)) (n :num)))
                 (((!) :(num->bool)->bool)
                  (\(i :num).
                   ((((==>) :bool->bool->bool)
                     (((~) :bool->bool)
                      ((((=) :num->num->bool) ((p :num->num) (i :num)))
                       ((NUMERAL :num->num) (_0 :num)))))
                    ((ODD :num->bool) (i :num))))))) (p :num->num))))))))
        ((((IN) :(num->num)->((num->num)->bool)->bool)
          ((distinct_of_odd :(num->num)->num->num) (y :num->num)))
         ((GSPEC :((num->num)->bool)->(num->num)->bool)
          (\(v :num->num).
           (((?) :((num->num)->bool)->bool)
            (\(p :num->num).
             ((((SETSPEC :(num->num)->bool->(num->num)->bool)
                (v :num->num))
               ((((/\) :bool->bool->bool)
                 ((((partitions) :(num->num)->num->bool) (p :num->num))
                  (n :num)))
                (((!) :(num->bool)->bool)
                 (\(i :num).
                  ((((<=) :num->num->bool) ((p :num->num) (i :num)))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
              (p :num->num)))))))))))
    ((((/\) :bool->bool->bool)
      (((!) :((num->num)->bool)->bool)
       (\(x :num->num).
        ((((==>) :bool->bool->bool)
          ((((IN) :(num->num)->((num->num)->bool)->bool) (x :num->num))
           ((GSPEC :((num->num)->bool)->(num->num)->bool)
            (\(v :num->num).
             (((?) :((num->num)->bool)->bool)
              (\(p :num->num).
               ((((SETSPEC :(num->num)->bool->(num->num)->bool)
                  (v :num->num))
                 ((((/\) :bool->bool->bool)
                   ((((partitions) :(num->num)->num->bool)
                     (p :num->num)) (n :num)))
                  (((!) :(num->bool)->bool)
                   (\(i :num).
                    ((((<=) :num->num->bool) ((p :num->num) (i :num)))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
                (p :num->num))))))))
         ((((=) :(num->num)->(num->num)->bool)
           ((distinct_of_odd :(num->num)->num->num)
            ((odd_of_distinct :(num->num)->num->num) (x :num->num))))
          (x :num->num))))))
     (((!) :((num->num)->bool)->bool)
      (\(y :num->num).
       ((((==>) :bool->bool->bool)
         ((((IN) :(num->num)->((num->num)->bool)->bool) (y :num->num))
          ((GSPEC :((num->num)->bool)->(num->num)->bool)
           (\(v :num->num).
            (((?) :((num->num)->bool)->bool)
             (\(p :num->num).
              ((((SETSPEC :(num->num)->bool->(num->num)->bool)
                 (v :num->num))
                ((((/\) :bool->bool->bool)
                  ((((partitions) :(num->num)->num->bool)
                    (p :num->num)) (n :num)))
                 (((!) :(num->bool)->bool)
                  (\(i :num).
                   ((((==>) :bool->bool->bool)
                     (((~) :bool->bool)
                      ((((=) :num->num->bool) ((p :num->num) (i :num)))
                       ((NUMERAL :num->num) (_0 :num)))))
                    ((ODD :num->bool) (i :num))))))) (p :num->num))))))))
        ((((=) :(num->num)->(num->num)->bool)
          ((odd_of_distinct :(num->num)->num->num)
           ((distinct_of_odd :(num->num)->num->num) (y :num->num))))
         (y :num->num)))))))) [18]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ODD_OF_DISTINCT; DISTINCT_OF_ODD]),17;
  (((?) :(((num->num)->num->num)->bool)->bool)
   (\(f :(num->num)->num->num).
    (((?) :(((num->num)->num->num)->bool)->bool)
     (\(g :(num->num)->num->num).
      ((((/\) :bool->bool->bool)
        (((!) :((num->num)->bool)->bool)
         (\(x :num->num).
          ((((==>) :bool->bool->bool)
            ((((IN) :(num->num)->((num->num)->bool)->bool)
              (x :num->num))
             ((GSPEC :((num->num)->bool)->(num->num)->bool)
              (\(v :num->num).
               (((?) :((num->num)->bool)->bool)
                (\(p :num->num).
                 ((((SETSPEC :(num->num)->bool->(num->num)->bool)
                    (v :num->num))
                   ((((/\) :bool->bool->bool)
                     ((((partitions) :(num->num)->num->bool)
                       (p :num->num)) (n :num)))
                    (((!) :(num->bool)->bool)
                     (\(i :num).
                      ((((<=) :num->num->bool)
                        ((p :num->num) (i :num)))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))))
                  (p :num->num))))))))
           ((((IN) :(num->num)->((num->num)->bool)->bool)
             ((f :(num->num)->num->num) (x :num->num)))
            ((GSPEC :((num->num)->bool)->(num->num)->bool)
             (\(v :num->num).
              (((?) :((num->num)->bool)->bool)
               (\(p :num->num).
                ((((SETSPEC :(num->num)->bool->(num->num)->bool)
                   (v :num->num))
                  ((((/\) :bool->bool->bool)
                    ((((partitions) :(num->num)->num->bool)
                      (p :num->num)) (n :num)))
                   (((!) :(num->bool)->bool)
                    (\(i :num).
                     ((((==>) :bool->bool->bool)
                       (((~) :bool->bool)
                        ((((=) :num->num->bool)
                          ((p :num->num) (i :num)))
                         ((NUMERAL :num->num) (_0 :num)))))
                      ((ODD :num->bool) (i :num))))))) (p :num->num)))))))))))
       ((((/\) :bool->bool->bool)
         (((!) :((num->num)->bool)->bool)
          (\(y :num->num).
           ((((==>) :bool->bool->bool)
             ((((IN) :(num->num)->((num->num)->bool)->bool)
               (y :num->num))
              ((GSPEC :((num->num)->bool)->(num->num)->bool)
               (\(v :num->num).
                (((?) :((num->num)->bool)->bool)
                 (\(p :num->num).
                  ((((SETSPEC :(num->num)->bool->(num->num)->bool)
                     (v :num->num))
                    ((((/\) :bool->bool->bool)
                      ((((partitions) :(num->num)->num->bool)
                        (p :num->num)) (n :num)))
                     (((!) :(num->bool)->bool)
                      (\(i :num).
                       ((((==>) :bool->bool->bool)
                         (((~) :bool->bool)
                          ((((=) :num->num->bool)
                            ((p :num->num) (i :num)))
                           ((NUMERAL :num->num) (_0 :num)))))
                        ((ODD :num->bool) (i :num))))))) (p :num->num))))))))
            ((((IN) :(num->num)->((num->num)->bool)->bool)
              ((g :(num->num)->num->num) (y :num->num)))
             ((GSPEC :((num->num)->bool)->(num->num)->bool)
              (\(v :num->num).
               (((?) :((num->num)->bool)->bool)
                (\(p :num->num).
                 ((((SETSPEC :(num->num)->bool->(num->num)->bool)
                    (v :num->num))
                   ((((/\) :bool->bool->bool)
                     ((((partitions) :(num->num)->num->bool)
                       (p :num->num)) (n :num)))
                    (((!) :(num->bool)->bool)
                     (\(i :num).
                      ((((<=) :num->num->bool)
                        ((p :num->num) (i :num)))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))))
                  (p :num->num)))))))))))
        ((((/\) :bool->bool->bool)
          (((!) :((num->num)->bool)->bool)
           (\(x :num->num).
            ((((==>) :bool->bool->bool)
              ((((IN) :(num->num)->((num->num)->bool)->bool)
                (x :num->num))
               ((GSPEC :((num->num)->bool)->(num->num)->bool)
                (\(v :num->num).
                 (((?) :((num->num)->bool)->bool)
                  (\(p :num->num).
                   ((((SETSPEC :(num->num)->bool->(num->num)->bool)
                      (v :num->num))
                     ((((/\) :bool->bool->bool)
                       ((((partitions) :(num->num)->num->bool)
                         (p :num->num)) (n :num)))
                      (((!) :(num->bool)->bool)
                       (\(i :num).
                        ((((<=) :num->num->bool)
                          ((p :num->num) (i :num)))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num))))))))
                    (p :num->num))))))))
             ((((=) :(num->num)->(num->num)->bool)
               ((g :(num->num)->num->num)
                ((f :(num->num)->num->num) (x :num->num))))
              (x :num->num))))))
         (((!) :((num->num)->bool)->bool)
          (\(y :num->num).
           ((((==>) :bool->bool->bool)
             ((((IN) :(num->num)->((num->num)->bool)->bool)
               (y :num->num))
              ((GSPEC :((num->num)->bool)->(num->num)->bool)
               (\(v :num->num).
                (((?) :((num->num)->bool)->bool)
                 (\(p :num->num).
                  ((((SETSPEC :(num->num)->bool->(num->num)->bool)
                     (v :num->num))
                    ((((/\) :bool->bool->bool)
                      ((((partitions) :(num->num)->num->bool)
                        (p :num->num)) (n :num)))
                     (((!) :(num->bool)->bool)
                      (\(i :num).
                       ((((==>) :bool->bool->bool)
                         (((~) :bool->bool)
                          ((((=) :num->num->bool)
                            ((p :num->num) (i :num)))
                           ((NUMERAL :num->num) (_0 :num)))))
                        ((ODD :num->bool) (i :num))))))) (p :num->num))))))))
            ((((=) :(num->num)->(num->num)->bool)
              ((f :(num->num)->num->num)
               ((g :(num->num)->num->num) (y :num->num))))
             (y :num->num)))))))))))) [19] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "odd_of_distinct"; parse_term "distinct_of_odd"]),18;
  (((?) :(((num->num)->num->num)->bool)->bool)
   (\(f :(num->num)->num->num).
    (((?) :(((num->num)->num->num)->bool)->bool)
     (\(g :(num->num)->num->num).
      ((((/\) :bool->bool->bool)
        ((FINITE :((num->num)->bool)->bool)
         ((GSPEC :((num->num)->bool)->(num->num)->bool)
          (\(v :num->num).
           (((?) :((num->num)->bool)->bool)
            (\(p :num->num).
             ((((SETSPEC :(num->num)->bool->(num->num)->bool)
                (v :num->num))
               ((((/\) :bool->bool->bool)
                 ((((partitions) :(num->num)->num->bool) (p :num->num))
                  (n :num)))
                (((!) :(num->bool)->bool)
                 (\(i :num).
                  ((((<=) :num->num->bool) ((p :num->num) (i :num)))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
              (p :num->num))))))))
       ((((/\) :bool->bool->bool)
         ((FINITE :((num->num)->bool)->bool)
          ((GSPEC :((num->num)->bool)->(num->num)->bool)
           (\(v :num->num).
            (((?) :((num->num)->bool)->bool)
             (\(p :num->num).
              ((((SETSPEC :(num->num)->bool->(num->num)->bool)
                 (v :num->num))
                ((((/\) :bool->bool->bool)
                  ((((partitions) :(num->num)->num->bool)
                    (p :num->num)) (n :num)))
                 (((!) :(num->bool)->bool)
                  (\(i :num).
                   ((((==>) :bool->bool->bool)
                     (((~) :bool->bool)
                      ((((=) :num->num->bool) ((p :num->num) (i :num)))
                       ((NUMERAL :num->num) (_0 :num)))))
                    ((ODD :num->bool) (i :num))))))) (p :num->num))))))))
        ((((/\) :bool->bool->bool)
          (((!) :((num->num)->bool)->bool)
           (\(x :num->num).
            ((((==>) :bool->bool->bool)
              ((((IN) :(num->num)->((num->num)->bool)->bool)
                (x :num->num))
               ((GSPEC :((num->num)->bool)->(num->num)->bool)
                (\(v :num->num).
                 (((?) :((num->num)->bool)->bool)
                  (\(p :num->num).
                   ((((SETSPEC :(num->num)->bool->(num->num)->bool)
                      (v :num->num))
                     ((((/\) :bool->bool->bool)
                       ((((partitions) :(num->num)->num->bool)
                         (p :num->num)) (n :num)))
                      (((!) :(num->bool)->bool)
                       (\(i :num).
                        ((((<=) :num->num->bool)
                          ((p :num->num) (i :num)))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num))))))))
                    (p :num->num))))))))
             ((((IN) :(num->num)->((num->num)->bool)->bool)
               ((f :(num->num)->num->num) (x :num->num)))
              ((GSPEC :((num->num)->bool)->(num->num)->bool)
               (\(v :num->num).
                (((?) :((num->num)->bool)->bool)
                 (\(p :num->num).
                  ((((SETSPEC :(num->num)->bool->(num->num)->bool)
                     (v :num->num))
                    ((((/\) :bool->bool->bool)
                      ((((partitions) :(num->num)->num->bool)
                        (p :num->num)) (n :num)))
                     (((!) :(num->bool)->bool)
                      (\(i :num).
                       ((((==>) :bool->bool->bool)
                         (((~) :bool->bool)
                          ((((=) :num->num->bool)
                            ((p :num->num) (i :num)))
                           ((NUMERAL :num->num) (_0 :num)))))
                        ((ODD :num->bool) (i :num))))))) (p :num->num)))))))))))
         ((((/\) :bool->bool->bool)
           (((!) :((num->num)->bool)->bool)
            (\(y :num->num).
             ((((==>) :bool->bool->bool)
               ((((IN) :(num->num)->((num->num)->bool)->bool)
                 (y :num->num))
                ((GSPEC :((num->num)->bool)->(num->num)->bool)
                 (\(v :num->num).
                  (((?) :((num->num)->bool)->bool)
                   (\(p :num->num).
                    ((((SETSPEC :(num->num)->bool->(num->num)->bool)
                       (v :num->num))
                      ((((/\) :bool->bool->bool)
                        ((((partitions) :(num->num)->num->bool)
                          (p :num->num)) (n :num)))
                       (((!) :(num->bool)->bool)
                        (\(i :num).
                         ((((==>) :bool->bool->bool)
                           (((~) :bool->bool)
                            ((((=) :num->num->bool)
                              ((p :num->num) (i :num)))
                             ((NUMERAL :num->num) (_0 :num)))))
                          ((ODD :num->bool) (i :num)))))))
                     (p :num->num))))))))
              ((((IN) :(num->num)->((num->num)->bool)->bool)
                ((g :(num->num)->num->num) (y :num->num)))
               ((GSPEC :((num->num)->bool)->(num->num)->bool)
                (\(v :num->num).
                 (((?) :((num->num)->bool)->bool)
                  (\(p :num->num).
                   ((((SETSPEC :(num->num)->bool->(num->num)->bool)
                      (v :num->num))
                     ((((/\) :bool->bool->bool)
                       ((((partitions) :(num->num)->num->bool)
                         (p :num->num)) (n :num)))
                      (((!) :(num->bool)->bool)
                       (\(i :num).
                        ((((<=) :num->num->bool)
                          ((p :num->num) (i :num)))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num))))))))
                    (p :num->num)))))))))))
          ((((/\) :bool->bool->bool)
            (((!) :((num->num)->bool)->bool)
             (\(x :num->num).
              ((((==>) :bool->bool->bool)
                ((((IN) :(num->num)->((num->num)->bool)->bool)
                  (x :num->num))
                 ((GSPEC :((num->num)->bool)->(num->num)->bool)
                  (\(v :num->num).
                   (((?) :((num->num)->bool)->bool)
                    (\(p :num->num).
                     ((((SETSPEC :(num->num)->bool->(num->num)->bool)
                        (v :num->num))
                       ((((/\) :bool->bool->bool)
                         ((((partitions) :(num->num)->num->bool)
                           (p :num->num)) (n :num)))
                        (((!) :(num->bool)->bool)
                         (\(i :num).
                          ((((<=) :num->num->bool)
                            ((p :num->num) (i :num)))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num))))))))
                      (p :num->num))))))))
               ((((=) :(num->num)->(num->num)->bool)
                 ((g :(num->num)->num->num)
                  ((f :(num->num)->num->num) (x :num->num))))
                (x :num->num))))))
           (((!) :((num->num)->bool)->bool)
            (\(y :num->num).
             ((((==>) :bool->bool->bool)
               ((((IN) :(num->num)->((num->num)->bool)->bool)
                 (y :num->num))
                ((GSPEC :((num->num)->bool)->(num->num)->bool)
                 (\(v :num->num).
                  (((?) :((num->num)->bool)->bool)
                   (\(p :num->num).
                    ((((SETSPEC :(num->num)->bool->(num->num)->bool)
                       (v :num->num))
                      ((((/\) :bool->bool->bool)
                        ((((partitions) :(num->num)->num->bool)
                          (p :num->num)) (n :num)))
                       (((!) :(num->bool)->bool)
                        (\(i :num).
                         ((((==>) :bool->bool->bool)
                           (((~) :bool->bool)
                            ((((=) :num->num->bool)
                              ((p :num->num) (i :num)))
                             ((NUMERAL :num->num) (_0 :num)))))
                          ((ODD :num->bool) (i :num)))))))
                     (p :num->num))))))))
              ((((=) :(num->num)->(num->num)->bool)
                ((f :(num->num)->num->num)
                 ((g :(num->num)->num->num) (y :num->num))))
               (y :num->num)))))))))))))) [20]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FINITE_SUBSET_PARTITIONS]),19;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC CARD_EQ_LEMMA),20;
|miz}));;

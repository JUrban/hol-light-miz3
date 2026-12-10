(* ========================================================================= *)
(* Perfect number theorems.                                                  *)
(* ========================================================================= *)

needs "Library/prime.ml";;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The sum-of-divisors function.                                             *)
(* ------------------------------------------------------------------------- *)

let sigma = new_definition
 `sigma(n) = if n = 0 then 0 else nsum {d | d divides n} (\i. i)`;;

(* ------------------------------------------------------------------------- *)
(* Definition of perfection.                                                 *)
(* ------------------------------------------------------------------------- *)

let perfect = new_definition
 `perfect n <=> ~(n = 0) /\ sigma(n) = 2 * n`;;

(* ------------------------------------------------------------------------- *)
(* Various number-theoretic lemmas.                                          *)
(* ------------------------------------------------------------------------- *)

let ODD_POW2_MINUS1 = Miz3_inline.prove
 (`!k. ~(k = 0) ==> ODD(2 EXP k - 1)`,
  ("@binding:100/perfect.ml:27:4:ODD_POW2_MINUS1:0", {miz|!(k:num). ~((k:num) = 0) ==> (ODD:num->bool) (2 EXP (k:num) - 1) [1]
proof
  let k be num;
  assume ~((k:num) = 0) [2];
  ~(2 EXP (k:num) = 0) [3]
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [EXP_EQ_0; ARITH]),2;
  2 EXP (k:num) = 2 EXP (k:num) - 1 + 1 [4]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "k = k - 1 + 1 <=> ~(k = 0)")]),2,3;
  (EVEN:num->bool) (2 EXP (k:num)) =
  (EVEN:num->bool) (2 EXP (k:num) - 1 + 1) [5]
    by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),2,4;
  (EVEN:num->bool) (2 EXP (k:num)) =
  (EVEN:num->bool) (2 EXP (k:num) - 1 + 1)
  ==> (ODD:num->bool) (2 EXP (k:num) - 1) [6]
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [GSYM NOT_EVEN; EVEN_ADD; EVEN_EXP; ARITH]),2;
qed
  by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "EVEN(2 EXP k) <=> EVEN((2 EXP k - 1) + 1)") MP_TAC),2,5,6;
|miz}));;

let EVEN_ODD_DECOMP = Miz3_inline.prove
 (`!n. ~(n = 0) ==> ?r s. ODD s /\ n = 2 EXP r * s`,
  ("@binding:100/perfect.ml:35:4:EVEN_ODD_DECOMP:0", {miz|!(n:num).
    ~((n:num) = 0)
    ==> (?(r:num) (s:num).
             (ODD:num->bool) (s:num) /\
             (n:num) = 2 EXP (r:num) * (s:num)) [1]
proof
  !(n:num).
      (!(m:num).
           (m:num) < (n:num)
           ==> ~((m:num) = 0)
           ==> (?(r:num) (s:num).
                    (ODD:num->bool) (s:num) /\
                    (m:num) = 2 EXP (r:num) * (s:num)))
      ==> ~((n:num) = 0)
      ==> (?(r:num) (s:num).
               (ODD:num->bool) (s:num) /\
               (n:num) = 2 EXP (r:num) * (s:num)) [2]
  proof
    let n be num;
    !(m:num).
        (!(m':num).
             (m':num) < 2 * (m:num)
             ==> ~((m':num) = 0)
             ==> (?(r:num) (s:num).
                      (?(m:num).
                           (s:num) = (SUC:num->num) (2 * (m:num))) /\
                      (m':num) = 2 EXP (r:num) * (s:num)))
        ==> ~(2 * (m:num) = 0)
        ==> (?(r:num) (s:num).
                 (?(m:num). (s:num) = (SUC:num->num) (2 * (m:num))) /\
                 2 * (m:num) = 2 EXP (r:num) * (s:num)) [3]
    proof
      let m be num;
      (m:num) = 0
      ==> (~((m:num) = 0)
           ==> ~((m:num) = 0)
           ==> (?(r:num) (s:num).
                    (?(m:num). (s:num) = (SUC:num->num) (2 * (m:num))) /\
                    (m:num) = 2 EXP (r:num) * (s:num)))
      ==> ~((m:num) = 0)
      ==> (?(r:num) (s:num).
               (?(m:num). (s:num) = (SUC:num->num) (2 * (m:num))) /\
               2 * (m:num) = 2 EXP (r:num) * (s:num)) [4]
      proof
        assume (m:num) = 0 [5];
      qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),5;
      ~((m:num) = 0)
      ==> (~((m:num) = 0)
           ==> ~((m:num) = 0)
           ==> (?(r:num) (s:num).
                    (?(m:num). (s:num) = (SUC:num->num) (2 * (m:num))) /\
                    (m:num) = 2 EXP (r:num) * (s:num)))
      ==> ~((m:num) = 0)
      ==> (?(r:num) (s:num).
               (?(m:num). (s:num) = (SUC:num->num) (2 * (m:num))) /\
               2 * (m:num) = 2 EXP (r:num) * (s:num)) [6]
      proof
        assume ~((m:num) = 0) [7];
        !(s:num).
            (?(r:num).
                 (?(m:num). (s:num) = (SUC:num->num) (2 * (m:num))) /\
                 (m:num) = 2 EXP (r:num) * (s:num))
            ==> (?(r:num).
                     (?(m:num). (s:num) = (SUC:num->num) (2 * (m:num))) /\
                     2 * (m:num) = 2 EXP (r:num) * (s:num)) [8]
        proof
          let s be num;
          !(r:num).
              (?(m:num). (s:num) = (SUC:num->num) (2 * (m:num))) /\
              (m:num) = 2 EXP (r:num) * (s:num)
              ==> (?(r:num).
                       (?(m:num).
                            (s:num) = (SUC:num->num) (2 * (m:num))) /\
                       2 * (m:num) = 2 EXP (r:num) * (s:num)) [9]
          proof
            let r be num;
            assume (?(m:num). (s:num) = (SUC:num->num) (2 * (m:num))) /\
                   (m:num) = 2 EXP (r:num) * (s:num) [10];
            (?(m:num). (s:num) = (SUC:num->num) (2 * (m:num))) /\
            2 * (m:num) = 2 EXP (SUC:num->num) (r:num) * (s:num) [11]
              by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [EXP; GSYM MULT_ASSOC]),7,10;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "SUC r")),7,10,11;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "r:num"))),7,9;
        (?(s:num) (r:num).
             (?(m:num). (s:num) = (SUC:num->num) (2 * (m:num))) /\
             (m:num) = 2 EXP (r:num) * (s:num))
        ==> (?(s:num) (r:num).
                 (?(m:num). (s:num) = (SUC:num->num) (2 * (m:num))) /\
                 2 * (m:num) = 2 EXP (r:num) * (s:num)) [12]
          by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_EXISTS),7,8;
        (?(r:num) (s:num).
             (?(m:num). (s:num) = (SUC:num->num) (2 * (m:num))) /\
             (m:num) = 2 EXP (r:num) * (s:num))
        ==> (?(r:num) (s:num).
                 (?(m:num). (s:num) = (SUC:num->num) (2 * (m:num))) /\
                 2 * (m:num) = 2 EXP (r:num) * (s:num)) [13]
          by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [SWAP_EXISTS_THM]),7,12;
      qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),7,13;
      (~((m:num) = 0)
       ==> ~((m:num) = 0)
       ==> (?(r:num) (s:num).
                (?(m:num). (s:num) = (SUC:num->num) (2 * (m:num))) /\
                (m:num) = 2 EXP (r:num) * (s:num)))
      ==> ~((m:num) = 0)
      ==> (?(r:num) (s:num).
               (?(m:num). (s:num) = (SUC:num->num) (2 * (m:num))) /\
               2 * (m:num) = 2 EXP (r:num) * (s:num)) [14]
        by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "m = 0")),4,6;
      ((m:num) < 2 * (m:num)
       ==> ~((m:num) = 0)
       ==> (?(r:num) (s:num).
                (?(m:num). (s:num) = (SUC:num->num) (2 * (m:num))) /\
                (m:num) = 2 EXP (r:num) * (s:num)))
      ==> ~(2 * (m:num) = 0)
      ==> (?(r:num) (s:num).
               (?(m:num). (s:num) = (SUC:num->num) (2 * (m:num))) /\
               2 * (m:num) = 2 EXP (r:num) * (s:num)) [15]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [MULT_EQ_0; ARITH; ARITH_RULE (parse_term "m < 2 * m <=> ~(m = 0)")]),14;
    qed
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "m:num")))),15;
    !(m:num).
        (!(m':num).
             (m':num) < (SUC:num->num) (2 * (m:num))
             ==> ~((m':num) = 0)
             ==> (?(r:num) (s:num).
                      (?(m:num).
                           (s:num) = (SUC:num->num) (2 * (m:num))) /\
                      (m':num) = 2 EXP (r:num) * (s:num)))
        ==> ~((SUC:num->num) (2 * (m:num)) = 0)
        ==> (?(r:num) (s:num).
                 (?(m:num). (s:num) = (SUC:num->num) (2 * (m:num))) /\
                 (SUC:num->num) (2 * (m:num)) = 2 EXP (r:num) * (s:num)) [16]
    proof
      let m be num;
      ?(s:num).
          (?(m:num). (s:num) = (SUC:num->num) (2 * (m:num))) /\
          (SUC:num->num) (2 * (m:num)) = (s:num) [17] from MESON_TAC [];
      ?(s:num).
          (?(m:num). (s:num) = (SUC:num->num) (2 * (m:num))) /\
          (SUC:num->num) (2 * (m:num)) = 2 EXP 0 * (s:num) [18]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXP; MULT_CLAUSES]),17;
      ?(r:num) (s:num).
          (?(m:num). (s:num) = (SUC:num->num) (2 * (m:num))) /\
          (SUC:num->num) (2 * (m:num)) = 2 EXP (r:num) * (s:num) [19]
        by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "0")),18;
    qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT (DISCH_THEN (K ALL_TAC))),19;
    (?(m:num). (n:num) = 2 * (m:num)) \/
    (?(m:num). (n:num) = (SUC:num->num) (2 * (m:num)))
    ==> (!(m:num).
             (m:num) < (n:num)
             ==> ~((m:num) = 0)
             ==> (?(r:num) (s:num).
                      (?(m:num).
                           (s:num) = (SUC:num->num) (2 * (m:num))) /\
                      (m:num) = 2 EXP (r:num) * (s:num)))
    ==> ~((n:num) = 0)
    ==> (?(r:num) (s:num).
             (?(m:num). (s:num) = (SUC:num->num) (2 * (m:num))) /\
             (n:num) = 2 EXP (r:num) * (s:num)) [20]
      by MIZ3_HOL_BRANCHES [] 2 (DISCH_THEN
  (DISJ_CASES_THEN (X_CHOOSE_THEN (parse_term "m:num") SUBST_ALL_TAC))),3,16;
    (EVEN:num->bool) (n:num) \/ (ODD:num->bool) (n:num)
    ==> (!(m:num).
             (m:num) < (n:num)
             ==> ~((m:num) = 0)
             ==> (?(r:num) (s:num).
                      (ODD:num->bool) (s:num) /\
                      (m:num) = 2 EXP (r:num) * (s:num)))
    ==> ~((n:num) = 0)
    ==> (?(r:num) (s:num).
             (ODD:num->bool) (s:num) /\
             (n:num) = 2 EXP (r:num) * (s:num)) [21]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EVEN_EXISTS; ODD_EXISTS]),20;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPEC (parse_term "n:num") EVEN_OR_ODD)),21;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC num_WF),2;
|miz}));;

let FINITE_DIVISORS = Miz3_inline.prove
 (`!n. ~(n = 0) ==> FINITE {d | d divides n}`,
  ("@binding:100/perfect.ml:50:4:FINITE_DIVISORS:0", {miz|!(n:num).
    ~((n:num) = 0)
    ==> (FINITE:(num->bool)->bool)
        {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)} [1]
proof
  let n be num;
  assume ~((n:num) = 0) [2];
  !(x:num).
      (num_divides:num->num->bool) (x:num) (n:num)
      ==> (x:num) <= (n:num) [3]
    by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [DIVIDES_LE]),2;
  {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)} SUBSET
  {(d:num) | (d:num) <= (n:num)} [4]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [SUBSET; IN_ELIM_THM]),2,3;
  ((((/\) :bool->bool->bool)
    ((FINITE :(num->bool)->bool)
     ((GSPEC :(num->bool)->num->bool)
      (\(v :num).
       (((?) :(num->bool)->bool)
        (\(d :num).
         ((((SETSPEC :num->bool->num->bool) (v :num))
           ((((<=) :num->num->bool) (d :num)) (n :num))) (d :num))))))))
   ((((SUBSET) :(num->bool)->(num->bool)->bool)
     ((GSPEC :(num->bool)->num->bool)
      (\(v :num).
       (((?) :(num->bool)->bool)
        (\(d :num).
         ((((SETSPEC :num->bool->num->bool) (v :num))
           (((num_divides :num->num->bool) (d :num)) (n :num)))
          (d :num)))))))
    ((GSPEC :(num->bool)->num->bool)
     (\(v :num).
      (((?) :(num->bool)->bool)
       (\(d :num).
        ((((SETSPEC :num->bool->num->bool) (v :num))
          ((((<=) :num->num->bool) (d :num)) (n :num))) (d :num)))))))) [5]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FINITE_NUMSEG_LE]),2,4;
  ?(t:num->bool).
      (FINITE:(num->bool)->bool) (t:num->bool) /\
      {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)} SUBSET
      (t:num->bool) [6]
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "{d | d <= n}")),2,5;
qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC FINITE_SUBSET),2,6;
|miz}));;

let MULT_EQ_COPRIME = Miz3_inline.prove
 (`!a b x y. a * b = x * y /\ coprime(a,x)
             ==> ?d. y = a * d /\ b = x * d`,
  ("@binding:100/perfect.ml:56:4:MULT_EQ_COPRIME:0", {miz|!(a:num) (b:num) (x:num) (y:num).
    (a:num) * (b:num) = (x:num) * (y:num) /\
    (num_coprime:num#num->bool) ((a:num),(x:num))
    ==> (?(d:num).
             (y:num) = (a:num) * (d:num) /\ (b:num) = (x:num) * (d:num)) [1]
proof
  !(y:num) (a:num) (b:num) (x:num).
      (num_coprime:num#num->bool) ((a:num),(x:num))
      ==> (a:num) * (b:num) = (x:num) * (y:num)
      ==> (?(d:num).
               (y:num) = (a:num) * (d:num) /\
               (b:num) = (x:num) * (d:num)) [2]
  proof
    let y a b x be num;
    assume (num_coprime:num#num->bool) ((a:num),(x:num)) [3];
    assume (a:num) * (b:num) = (x:num) * (y:num) [4];
    !(x'':num) (x':num).
        (y:num) = (a:num) * (x'':num)
        ==> (b:num) = (x:num) * (x':num)
        ==> (?(d:num).
                 (y:num) = (a:num) * (d:num) /\
                 (b:num) = (x:num) * (d:num)) [5]
    proof
      let x'' x' be num;
      assume (y:num) = (a:num) * (x'':num) [6];
      assume (b:num) = (x:num) * (x':num) [7];
      ((a:num) = 0 \/ (x:num) = 0) \/ (x':num) = (x'':num)
      ==> (?(d:num).
               ((a:num) = 0 \/ (x'':num) = (d:num)) /\
               ((x:num) = 0 \/ (x':num) = (d:num))) [8]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),3,7,6;
      ((a:num) * (x:num)) * (x':num) = ((a:num) * (x:num)) * (x'':num)
      ==> (?(d:num).
               (a:num) * (x'':num) = (a:num) * (d:num) /\
               (x:num) * (x':num) = (x:num) * (d:num)) [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EQ_MULT_LCANCEL; MULT_EQ_0]),3,7,6,8;
      (a:num) * (x:num) * (x':num) = (x:num) * (a:num) * (x'':num)
      ==> (?(d:num).
               (a:num) * (x'':num) = (a:num) * (d:num) /\
               (x:num) * (x':num) = (x:num) * (d:num)) [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC
  [ARITH_RULE
     (parse_term "(a * x * u = x * a * v) <=> (a * x) * u = (a * x) * v")]),3,7,6,9;
      (a:num) * (b:num) = (x:num) * (y:num)
      ==> (?(d:num).
               (y:num) = (a:num) * (d:num) /\
               (b:num) = (x:num) * (d:num)) [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),3,7,6,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "a * b = x * y")),4,3,7,6,11;
    ((num_divides:num->num->bool) (x:num) ((a:num) * (b:num)) /\
     (num_coprime:num#num->bool) ((x:num),(a:num))
     ==> (num_divides:num->num->bool) (x:num) (b:num))
    ==> ((num_divides:num->num->bool) (a:num) ((x:num) * (y:num)) /\
         (num_coprime:num#num->bool) ((a:num),(x:num))
         ==> (num_divides:num->num->bool) (a:num) (y:num))
    ==> (?(d:num).
             (y:num) = (a:num) * (d:num) /\ (b:num) = (x:num) * (d:num)) [12] by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT
  (thenl_ ANTS_TAC
     [ASM_MESON_TAC [DIVIDES_REFL; DIVIDES_RMUL; COPRIME_SYM];
     then_ (REWRITE_TAC [divides]) STRIP_TAC])),4,3,5;
    ((num_divides:num->num->bool) (a:num) ((x:num) * (y:num)) /\
     (num_coprime:num#num->bool) ((a:num),(x:num))
     ==> (num_divides:num->num->bool) (a:num) (y:num))
    ==> (?(d:num).
             (y:num) = (a:num) * (d:num) /\ (b:num) = (x:num) * (d:num)) [13] by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (SPECL [parse_term "x:num"; parse_term "a:num"; parse_term "b:num"]
     COPRIME_DIVPROD)),4,3,12;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (SPECL [parse_term "a:num"; parse_term "x:num"; parse_term "y:num"]
     COPRIME_DIVPROD)),4,3,13;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let COPRIME_ODD_POW2 = Miz3_inline.prove
 (`!k n. ODD(n) ==> coprime(2 EXP k,n)`,
  ("@binding:100/perfect.ml:70:4:COPRIME_ODD_POW2:0", {miz|!(k:num) (n:num).
    (ODD:num->bool) (n:num)
    ==> (num_coprime:num#num->bool) (2 EXP (k:num),(n:num)) [1]
proof
  !(x:num) (i:num) (k:num) (n:num) (d:num).
      (n:num) = (d:num) * (x:num)
      ==> (d:num) = 2 EXP (i:num)
      ==> (i:num) <= (k:num)
      ==> (ODD:num->bool) (n:num)
      ==> (d:num) = 1 [2]
  proof
    let x i k n d be num;
    assume (n:num) = (d:num) * (x:num) [3];
    assume (d:num) = 2 EXP (i:num) [4];
    assume (i:num) <= (k:num) [5];
    assume (ODD:num->bool) (n:num) [6];
    (ODD:num->bool) (2 EXP (i:num) * (x:num)) ==> 2 EXP (i:num) = 1 [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (SIMP_TAC [ODD_MULT; ODD_EXP; ARITH]),5,4,3;
    (ODD:num->bool) (n:num) ==> (d:num) = 1 [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,7;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "ODD n")),6,5,4,3,8;
  !(k:num) (n:num).
      (ODD:num->bool) (n:num)
      ==> (!(d:num).
               (?(i:num).
                    (i:num) <= (k:num) /\ (d:num) = 2 EXP (i:num)) /\
               (?(x:num). (n:num) = (d:num) * (x:num))
               ==> (d:num) = 1) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
  !(k:num) (n:num).
      (ODD:num->bool) (n:num)
      ==> (!(d:num).
               (?(i:num).
                    (i:num) <= (k:num) /\ (d:num) = 2 EXP (i:num)) /\
               (num_divides:num->num->bool) (d:num) (n:num)
               ==> (d:num) = 1) [10]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [divides]),9;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [coprime; PRIME_2; DIVIDES_PRIMEPOW]),10;
|miz}));;

let MULT_NSUM = Miz3_inline.prove
 (`!s t. FINITE s /\ FINITE t
         ==> nsum s f * nsum t g =
             nsum {(x:A,y:B) | x IN s /\ y IN t} (\(x,y). f(x) * g(y))`,
  ("@binding:100/perfect.ml:76:4:MULT_NSUM:0", {miz|parameter f be A->num;
parameter g be B->num;
!(s:A->bool) (t:B->bool).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (FINITE:(B->bool)->bool) (t:B->bool)
    ==> (nsum:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num) *
        (nsum:(B->bool)->(B->num)->num) (t:B->bool) (g:B->num) =
        (nsum:(A#B->bool)->(A#B->num)->num)
        {(x:A),(y:B) | (x:A) IN (s:A->bool) /\ (y:B) IN (t:B->bool)}
        (\((x:A),(y:B)). (f:A->num) (x:A) * (g:B->num) (y:B)) [1] by SIMP_TAC [GSYM NSUM_NSUM_PRODUCT; NSUM_LMUL; NSUM_RMUL];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Some elementary properties of the sigma function.                         *)
(* ------------------------------------------------------------------------- *)

let SIGMA_0 = Miz3_inline.prove
 (`sigma 0 = 0`,
  ("@binding:100/perfect.ml:86:4:SIGMA_0:0", {miz|(sigma:num->num) 0 = 0 [1] by REWRITE_TAC [sigma];
|miz}));;

let SIGMA_1 = Miz3_inline.prove
 (`sigma(1) = 1`,
  ("@binding:100/perfect.ml:90:4:SIGMA_1:0", {miz|(sigma:num->num) 1 = 1 [1]
proof
  (if 1 = 0
   then 0
   else (nsum:(num->bool)->(num->num)->num) {1} (\(i:num). (i:num))) =
  1 [2] by REWRITE_TAC [ARITH; NSUM_SING];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [sigma; DIVIDES_ONE; SET_RULE (parse_term "{d | d = 1} = {1}")]),2;
|miz}));;

let SIGMA_LBOUND = Miz3_inline.prove
 (`!n. 1 < n ==> n + 1 <= sigma(n)`,
  ("@binding:100/perfect.ml:95:4:SIGMA_LBOUND:0", {miz|!(n:num). 1 < (n:num) ==> (n:num) + 1 <= (sigma:num->num) (n:num) [1]
proof
  let n be num;
  assume 1 < (n:num) [2];
  ~((n:num) = 0) ==> (n:num) + 1 <= (sigma:num->num) (n:num) [3]
  proof
    assume ~((n:num) = 0) [4];
    (n:num) + 1 <=
    (if 1 = (n:num) then (n:num) + 0 else 1 + (n:num) + 0) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_ARITH_TAC),2,4;
    (n:num) + 1 <=
    (nsum:(num->bool)->(num->num)->num) {1, (n:num)}
    (\(i:num). (i:num)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [NSUM_CLAUSES; FINITE_RULES; IN_SING; NOT_IN_EMPTY]),2,4,5;
    !(x:num).
        (x:num) = 1 \/ (x:num) = (n:num)
        ==> (num_divides:num->num->bool) (x:num) (n:num) [7]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [DIVIDES_1; DIVIDES_REFL]),2,4;
    {1, (n:num)} SUBSET
    {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)} [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SUBSET; IN_ELIM_THM; NOT_IN_EMPTY; IN_INSERT]),2,4,7;
    ((((/\) :bool->bool->bool)
    ((FINITE :(num->bool)->bool)
    ((GSPEC :(num->bool)->num->bool)
    (\(v :num).
    (((?) :(num->bool)->bool)
    (\(d :num).
    ((((SETSPEC :num->bool->num->bool) (v :num))
    (((num_divides :num->num->bool) (d :num)) (n :num))) (d :num))))))))
    ((((SUBSET) :(num->bool)->(num->bool)->bool)
    ((((INSERT) :num->(num->bool)->num->bool)
    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
    ((((INSERT) :num->(num->bool)->num->bool) (n :num)) (EMPTY :num->bool))))
    ((GSPEC :(num->bool)->num->bool)
    (\(v :num).
    (((?) :(num->bool)->bool)
    (\(d :num).
    ((((SETSPEC :num->bool->num->bool) (v :num))
    (((num_divides :num->num->bool) (d :num)) (n :num))) (d :num)))))))) [9]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [FINITE_DIVISORS]),2,4,8;
    (nsum:(num->bool)->(num->num)->num) {1, (n:num)}
    (\(i:num). (i:num)) <=
    (nsum:(num->bool)->(num->num)->num)
    {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
    (\(i:num). (i:num)) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC NSUM_SUBSET_SIMPLE),2,4,9;
    (n:num) + 1 <=
    (nsum:(num->bool)->(num->num)->num) {1, (n:num)}
    (\(i:num). (i:num)) /\
    (nsum:(num->bool)->(num->num)->num) {1, (n:num)}
    (\(i:num). (i:num)) <=
    (nsum:(num->bool)->(num->num)->num)
    {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
    (\(i:num). (i:num)) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),2,4,6,10;
    ?(n':num).
        (n:num) + 1 <= (n':num) /\
        (n':num) <=
        (nsum:(num->bool)->(num->num)->num)
        {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
        (\(i:num). (i:num)) [12]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "nsum {1,n} (\\i. i)")),2,4,11;
    (n:num) + 1 <=
    (nsum:(num->bool)->(num->num)->num)
    {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
    (\(i:num). (i:num)) [13]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC LE_TRANS),2,4,12;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [sigma]),2,4,13;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM
  ((o) ASSUME_TAC (MATCH_MP (ARITH_RULE (parse_term "1 < n ==> ~(n = 0)"))))),2,3;
|miz}));;

let SIGMA_MULT = Miz3_inline.prove
 (`!a b. 1 < a /\ 1 < b ==> 1 + b + a * b <= sigma(a * b)`,
  ("@binding:100/perfect.ml:107:4:SIGMA_MULT:0", {miz|!(a:num) (b:num).
    1 < (a:num) /\ 1 < (b:num)
    ==> 1 + (b:num) + (a:num) * (b:num) <=
        (sigma:num->num) ((a:num) * (b:num)) [1]
proof
  !(a:num) (b:num).
      1 < (b:num)
      ==> 1 < (a:num)
      ==> 1 + (b:num) + (a:num) * (b:num) <=
          (sigma:num->num) ((a:num) * (b:num)) [2]
  proof
    let a b be num;
    assume 1 < (b:num) [3];
    assume 1 < (a:num) [4];
    ~((a:num) = 0)
    ==> ~((b:num) = 0)
    ==> 1 + (b:num) + (a:num) * (b:num) <=
        (sigma:num->num) ((a:num) * (b:num)) [5]
    proof
      assume ~((a:num) = 0) [6];
      assume ~((b:num) = 0) [7];
      1 + (b:num) + (a:num) * (b:num) <=
      (if 1 = (b:num) \/ (a:num) = 1 /\ (b:num) = 1
       then if (a:num) = 1
            then (a:num) * (b:num) + 0
            else (b:num) + (a:num) * (b:num) + 0
       else 1 +
            (if (a:num) = 1
             then (a:num) * (b:num) + 0
             else (b:num) + (a:num) * (b:num) + 0)) [8]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_ARITH_TAC),4,3,7,6;
      1 + (b:num) + (a:num) * (b:num) <=
      (if 1 = (b:num) \/ (a:num) * (b:num) = 1 * 1
       then if (a:num) = 1
            then (a:num) * (b:num) + 0
            else (b:num) + (a:num) * (b:num) + 0
       else 1 +
            (if (a:num) = 1
             then (a:num) * (b:num) + 0
             else (b:num) + (a:num) * (b:num) + 0)) [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [MULT_CLAUSES; MULT_EQ_1]),4,3,7,6,8;
      1 + (b:num) + (a:num) * (b:num) <=
      (if 1 = (b:num) \/ (a:num) * (b:num) = 1 * 1
       then if (a:num) * (b:num) = 1 * (b:num)
            then (a:num) * (b:num) + 0
            else (b:num) + (a:num) * (b:num) + 0
       else 1 +
            (if (a:num) * (b:num) = 1 * (b:num)
             then (a:num) * (b:num) + 0
             else (b:num) + (a:num) * (b:num) + 0)) [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [EQ_MULT_RCANCEL]),4,3,7,6,9;
      1 + (b:num) + (a:num) * (b:num) <=
      (if 1 = (b:num) \/ 1 = (a:num) * (b:num)
       then if (b:num) = (a:num) * (b:num)
            then (a:num) * (b:num) + 0
            else (b:num) + (a:num) * (b:num) + 0
       else 1 +
            (if (b:num) = (a:num) * (b:num)
             then (a:num) * (b:num) + 0
             else (b:num) + (a:num) * (b:num) + 0)) [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ARITH_RULE (parse_term "x = a * b <=> a * b = 1 * x")]),4,3,7,6,10;
      1 + (b:num) + (a:num) * (b:num) <=
      (nsum:(num->bool)->(num->num)->num)
      {1, (b:num), (a:num) * (b:num)}
      (\(i:num). (i:num)) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [NSUM_CLAUSES; FINITE_RULES; IN_INSERT; NOT_IN_EMPTY]),4,3,7,6,11;
      !(x:num).
          (x:num) = 1 \/
          (x:num) = (b:num) \/
          (x:num) = (a:num) * (b:num)
          ==> (num_divides:num->num->bool) (x:num) ((a:num) * (b:num)) [13]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (MESON_TAC [DIVIDES_1; DIVIDES_REFL; DIVIDES_LMUL]),4,3,7,6;
      {1, (b:num), (a:num) * (b:num)} SUBSET
      {(d:num) | (num_divides:num->num->bool) (d:num)
                 ((a:num) * (b:num))} [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_ELIM_THM; NOT_IN_EMPTY; IN_INSERT]),4,3,7,6,13;
      ((((/\) :bool->bool->bool)
        ((FINITE :(num->bool)->bool)
         ((GSPEC :(num->bool)->num->bool)
          (\(v :num).
           (((?) :(num->bool)->bool)
            (\(d :num).
             ((((SETSPEC :num->bool->num->bool) (v :num))
               (((num_divides :num->num->bool) (d :num))
                ((((*) :num->num->num) (a :num)) (b :num)))) (d :num))))))))
       ((((SUBSET) :(num->bool)->(num->bool)->bool)
         ((((INSERT) :num->(num->bool)->num->bool)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          ((((INSERT) :num->(num->bool)->num->bool) (b :num))
           ((((INSERT) :num->(num->bool)->num->bool)
             ((((*) :num->num->num) (a :num)) (b :num)))
            (EMPTY :num->bool)))))
        ((GSPEC :(num->bool)->num->bool)
         (\(v :num).
          (((?) :(num->bool)->bool)
           (\(d :num).
            ((((SETSPEC :num->bool->num->bool) (v :num))
              (((num_divides :num->num->bool) (d :num))
               ((((*) :num->num->num) (a :num)) (b :num)))) (d :num)))))))) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_DIVISORS; MULT_EQ_0]),4,3,7,6,14;
      (nsum:(num->bool)->(num->num)->num)
      {1, (b:num), (a:num) * (b:num)}
      (\(i:num). (i:num)) <=
      (nsum:(num->bool)->(num->num)->num)
      {(d:num) | (num_divides:num->num->bool) (d:num)
                 ((a:num) * (b:num))}
      (\(i:num). (i:num)) [16]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC NSUM_SUBSET_SIMPLE),4,3,7,6,15;
      (nsum:(num->bool)->(num->num)->num)
      {1, (b:num), (a:num) * (b:num)}
      (\(i:num). (i:num)) <=
      (if (a:num) * (b:num) = 0
       then 0
       else (nsum:(num->bool)->(num->num)->num)
            {(d:num) | (num_divides:num->num->bool) (d:num)
                       ((a:num) * (b:num))}
            (\(i:num). (i:num))) [17]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MULT_EQ_0]),4,3,7,6,16;
      1 + (b:num) + (a:num) * (b:num) <=
      (nsum:(num->bool)->(num->num)->num)
      {1, (b:num), (a:num) * (b:num)}
      (\(i:num). (i:num)) /\
      (nsum:(num->bool)->(num->num)->num)
      {1, (b:num), (a:num) * (b:num)}
      (\(i:num). (i:num)) <=
      (if (a:num) * (b:num) = 0
       then 0
       else (nsum:(num->bool)->(num->num)->num)
            {(d:num) | (num_divides:num->num->bool) (d:num)
                       ((a:num) * (b:num))}
            (\(i:num). (i:num))) [18]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),4,3,7,6,12,17;
      ?(n:num).
          1 + (b:num) + (a:num) * (b:num) <= (n:num) /\
          (n:num) <=
          (if (a:num) * (b:num) = 0
           then 0
           else (nsum:(num->bool)->(num->num)->num)
                {(d:num) | (num_divides:num->num->bool) (d:num)
                           ((a:num) * (b:num))}
                (\(i:num). (i:num))) [19]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "nsum {1,b,a*b} (\\i. i)")),4,3,7,6,18;
      1 + (b:num) + (a:num) * (b:num) <=
      (if (a:num) * (b:num) = 0
       then 0
       else (nsum:(num->bool)->(num->num)->num)
            {(d:num) | (num_divides:num->num->bool) (d:num)
                       ((a:num) * (b:num))}
            (\(i:num). (i:num))) [20]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),4,3,7,6,19;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [sigma]),4,3,7,6,20;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (EVERY_ASSUM
  ((o) ASSUME_TAC (MATCH_MP (ARITH_RULE (parse_term "1 < n ==> ~(n = 0)"))))),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let SIGMA_PRIME = Miz3_inline.prove
 (`!p. prime(p) ==> sigma(p) = p + 1`,
  ("@binding:100/perfect.ml:124:4:SIGMA_PRIME:0", {miz|!(p:num).
    (prime:num->bool) (p:num)
    ==> (sigma:num->num) (p:num) = (p:num) + 1 [1]
proof
  let p be num;
  (p:num) = 0
  ==> (prime:num->bool) (p:num)
  ==> (sigma:num->num) (p:num) = (p:num) + 1 [2]
  proof
    assume (p:num) = 0 [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [PRIME_0; SIGMA_0; ARITH]),3;
  ~((p:num) = 0)
  ==> (prime:num->bool) (p:num)
  ==> (sigma:num->num) (p:num) = (p:num) + 1 [4]
  proof
    assume ~((p:num) = 0) [5];
    (p:num) = 1
    ==> (prime:num->bool) (p:num)
    ==> (sigma:num->num) (p:num) = (p:num) + 1 [6]
    proof
      assume (p:num) = 1 [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [PRIME_1; SIGMA_1; ARITH]),5,7;
    ~((p:num) = 1)
    ==> (prime:num->bool) (p:num)
    ==> (sigma:num->num) (p:num) = (p:num) + 1 [8]
    proof
      assume ~((p:num) = 1) [9];
      (prime:num->bool) (p:num)
      ==> (sigma:num->num) (p:num) = (p:num) + 1 [10]
      proof
        assume (prime:num->bool) (p:num) [11];
        !(x:num).
            (num_divides:num->num->bool) (x:num) (p:num) =
            ((x:num) = 1 \/ (x:num) = (p:num)) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [prime; DIVIDES_1; DIVIDES_REFL]),5,9,11;
        {(d:num) | (num_divides:num->num->bool) (d:num) (p:num)} =
        {1, (p:num)} [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY]),5,9,11,12;
        (nsum:(num->bool)->(num->num)->num)
        {(d:num) | (num_divides:num->num->bool) (d:num) (p:num)} =
        (nsum:(num->bool)->(num->num)->num) {1, (p:num)} [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),5,9,11,13;
        (nsum:(num->bool)->(num->num)->num)
        {(d:num) | (num_divides:num->num->bool) (d:num) (p:num)}
        (\(i:num). (i:num)) =
        (nsum:(num->bool)->(num->num)->num) {1, (p:num)}
        (\(i:num). (i:num)) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_THM_TAC),5,9,11,14;
        1 + (p:num) + 0 = (p:num) + 1 [16]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),5,9,11;
        (nsum:(num->bool)->(num->num)->num) {1, (p:num)}
        (\(i:num). (i:num)) =
        (p:num) + 1 [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [NSUM_CLAUSES; IN_SING; FINITE_RULES; NOT_IN_EMPTY]),5,9,11,16;
        (nsum:(num->bool)->(num->num)->num)
        {(d:num) | (num_divides:num->num->bool) (d:num) (p:num)}
        (\(i:num). (i:num)) =
        (nsum:(num->bool)->(num->num)->num) {1, (p:num)}
        (\(i:num). (i:num)) /\
        (nsum:(num->bool)->(num->num)->num) {1, (p:num)}
        (\(i:num). (i:num)) =
        (p:num) + 1 [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),5,9,11,15,17;
        ?(y:num).
            (nsum:(num->bool)->(num->num)->num)
            {(d:num) | (num_divides:num->num->bool) (d:num) (p:num)}
            (\(i:num). (i:num)) =
            (y:num) /\
            (y:num) = (p:num) + 1 [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "nsum {1,p} (\\i. i)")),5,9,11,18;
        (nsum:(num->bool)->(num->num)->num)
        {(d:num) | (num_divides:num->num->bool) (d:num) (p:num)}
        (\(i:num). (i:num)) =
        (p:num) + 1 [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC EQ_TRANS),5,9,11,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [sigma]),5,9,11,20;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [PRIME_1; SIGMA_1; ARITH]),5,9,10;
    (prime:num->bool) (p:num)
    ==> (sigma:num->num) (p:num) = (p:num) + 1 [21]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "p = 1")),5,6,8;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [PRIME_0; SIGMA_0; ARITH]),5,21;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "p = 0")),2,4;
|miz}));;

let SIGMA_PRIME_EQ = Miz3_inline.prove
 (`!p. prime(p) <=> sigma(p) = p + 1`,
  ("@binding:100/perfect.ml:138:4:SIGMA_PRIME_EQ:0", {miz|!(p:num).
    (prime:num->bool) (p:num) = (sigma:num->num) (p:num) = (p:num) + 1 [1]
proof
  let p be num;
  (prime:num->bool) (p:num) ==> (sigma:num->num) (p:num) = (p:num) + 1 [2]
    by REWRITE_TAC [SIGMA_PRIME];
  (p:num) = 1
  ==> (p:num) = 1 \/
      ~(!(x:num).
            (num_divides:num->num->bool) (x:num) (p:num)
            ==> (x:num) = 1 \/ (x:num) = (p:num))
  ==> ~((sigma:num->num) (p:num) = (p:num) + 1) [3]
  proof
    assume (p:num) = 1 [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [SIGMA_1; ARITH]),4;
  ~((p:num) = 1)
  ==> (p:num) = 1 \/
      ~(!(x:num).
            (num_divides:num->num->bool) (x:num) (p:num)
            ==> (x:num) = 1 \/ (x:num) = (p:num))
  ==> ~((sigma:num->num) (p:num) = (p:num) + 1) [5]
  proof
    assume ~((p:num) = 1) [6];
    !(a:num).
        ~((a:num) = 1) /\ ~((a:num) = (p:num))
        ==> (?(x':num). (p:num) = (a:num) * (x':num))
        ==> ~((sigma:num->num) (p:num) = (p:num) + 1) [7]
    proof
      let a be num;
      assume ~((a:num) = 1) /\ ~((a:num) = (p:num)) [8];
      !(b:num).
          ~((a:num) = 1) /\ ~((a:num) = (a:num) * (b:num))
          ==> ~((a:num) * (b:num) = 1)
          ==> ~((sigma:num->num) ((a:num) * (b:num)) =
                (a:num) * (b:num) + 1) [9]
      proof
        let b be num;
        assume ~((a:num) = 1) /\ ~((a:num) = (a:num) * (b:num)) [10];
        assume ~((a:num) * (b:num) = 1) [11];
        (a:num) = 0
        ==> (1 < (a:num) /\ 1 < (b:num)
             ==> 1 + (b:num) + (a:num) * (b:num) <=
                 (sigma:num->num) ((a:num) * (b:num)))
        ==> ~((sigma:num->num) ((a:num) * (b:num)) =
              (a:num) * (b:num) + 1) [12]
        proof
          assume (a:num) = 0 [13];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [MULT_CLAUSES; SIGMA_0; ARITH]),11,10,13;
        ~((a:num) = 0)
        ==> (1 < (a:num) /\ 1 < (b:num)
             ==> 1 + (b:num) + (a:num) * (b:num) <=
                 (sigma:num->num) ((a:num) * (b:num)))
        ==> ~((sigma:num->num) ((a:num) * (b:num)) =
              (a:num) * (b:num) + 1) [14]
        proof
          assume ~((a:num) = 0) [15];
          (b:num) = 0
          ==> (1 < (a:num) /\ 1 < (b:num)
               ==> 1 + (b:num) + (a:num) * (b:num) <=
                   (sigma:num->num) ((a:num) * (b:num)))
          ==> ~((sigma:num->num) ((a:num) * (b:num)) =
                (a:num) * (b:num) + 1) [16]
          proof
            assume (b:num) = 0 [17];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [MULT_CLAUSES; SIGMA_0; ARITH]),11,10,15,17;
          ~((b:num) = 0)
          ==> (1 < (a:num) /\ 1 < (b:num)
               ==> 1 + (b:num) + (a:num) * (b:num) <=
                   (sigma:num->num) ((a:num) * (b:num)))
          ==> ~((sigma:num->num) ((a:num) * (b:num)) =
                (a:num) * (b:num) + 1) [18]
          proof
            assume ~((b:num) = 0) [19];
            ~((a:num) = 1 /\ (b:num) = 1)
            ==> ~((a:num) = 1) /\ ~((a:num) = 0 \/ (b:num) = 1)
            ==> ~((a:num) = 0)
            ==> ~((b:num) = 0)
            ==> (1 < (a:num) /\ 1 < (b:num)
                 ==> 1 + (b:num) + (a:num) * (b:num) <=
                     (sigma:num->num) ((a:num) * (b:num)))
            ==> ~((sigma:num->num) ((a:num) * (b:num)) =
                  (a:num) * (b:num) + 1) [20] from ARITH_TAC;
            ~((a:num) = 1 /\ (b:num) = 1)
            ==> ~((a:num) = 1) /\ ~((a:num) * (b:num) = (a:num) * 1)
            ==> ~((a:num) = 0)
            ==> ~((b:num) = 0)
            ==> (1 < (a:num) /\ 1 < (b:num)
                 ==> 1 + (b:num) + (a:num) * (b:num) <=
                     (sigma:num->num) ((a:num) * (b:num)))
            ==> ~((sigma:num->num) ((a:num) * (b:num)) =
                  (a:num) * (b:num) + 1) [21]
              by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EQ_MULT_LCANCEL]),20;
            ~((a:num) = 1 /\ (b:num) = 1)
            ==> ~((a:num) = 1) /\ ~((a:num) = (a:num) * (b:num))
            ==> ~((a:num) = 0)
            ==> ~((b:num) = 0)
            ==> (1 < (a:num) /\ 1 < (b:num)
                 ==> 1 + (b:num) + (a:num) * (b:num) <=
                     (sigma:num->num) ((a:num) * (b:num)))
            ==> ~((sigma:num->num) ((a:num) * (b:num)) =
                  (a:num) * (b:num) + 1) [22]
              by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [ARITH_RULE (parse_term "a = a * b <=> a * b = a * 1")]),21;
            ~((a:num) * (b:num) = 1)
            ==> ~((a:num) = 1) /\ ~((a:num) = (a:num) * (b:num))
            ==> ~((a:num) = 0)
            ==> ~((b:num) = 0)
            ==> (1 < (a:num) /\ 1 < (b:num)
                 ==> 1 + (b:num) + (a:num) * (b:num) <=
                     (sigma:num->num) ((a:num) * (b:num)))
            ==> ~((sigma:num->num) ((a:num) * (b:num)) =
                  (a:num) * (b:num) + 1) [23]
              by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MULT_EQ_1]),22;
            (1 < (a:num) /\ 1 < (b:num)
             ==> 1 + (b:num) + (a:num) * (b:num) <=
                 (sigma:num->num) ((a:num) * (b:num)))
            ==> ~((sigma:num->num) ((a:num) * (b:num)) =
                  (a:num) * (b:num) + 1) [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),11,10,15,19,23;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES; SIGMA_0; ARITH]),11,10,15,19,24;
          (1 < (a:num) /\ 1 < (b:num)
           ==> 1 + (b:num) + (a:num) * (b:num) <=
               (sigma:num->num) ((a:num) * (b:num)))
          ==> ~((sigma:num->num) ((a:num) * (b:num)) =
                (a:num) * (b:num) + 1) [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "b = 0")),11,10,15,16,18;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES; SIGMA_0; ARITH]),11,10,15,25;
        (1 < (a:num) /\ 1 < (b:num)
         ==> 1 + (b:num) + (a:num) * (b:num) <=
             (sigma:num->num) ((a:num) * (b:num)))
        ==> ~((sigma:num->num) ((a:num) * (b:num)) =
              (a:num) * (b:num) + 1) [26]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "a = 0")),11,10,12,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPECL [parse_term "a:num"; parse_term "b:num"] SIGMA_MULT)),11,10,26;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "b:num") SUBST_ALL_TAC)),6,8,9;
    (?(x:num).
         (?(x':num). (p:num) = (x:num) * (x':num)) /\
         ~((x:num) = 1) /\
         ~((x:num) = (p:num)))
    ==> ~((sigma:num->num) (p:num) = (p:num) + 1) [27]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "a:num") (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))),6,7;
    ~(!(x:num).
          (num_divides:num->num->bool) (x:num) (p:num)
          ==> (x:num) = 1 \/ (x:num) = (p:num))
    ==> ~((sigma:num->num) (p:num) = (p:num) + 1) [28]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NOT_FORALL_THM; NOT_IMP; divides; DE_MORGAN_THM]),6,27;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [SIGMA_1; ARITH]),6,28;
  (p:num) = 1 \/
  ~(!(x:num).
        (num_divides:num->num->bool) (x:num) (p:num)
        ==> (x:num) = 1 \/ (x:num) = (p:num))
  ==> ~((sigma:num->num) (p:num) = (p:num) + 1) [29]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "p = 1")),3,5;
  ~(prime:num->bool) (p:num)
  ==> ~((sigma:num->num) (p:num) = (p:num) + 1) [30]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [prime; DE_MORGAN_THM]),29;
  (sigma:num->num) (p:num) = (p:num) + 1 ==> (prime:num->bool) (p:num) [31]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM]),30;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,31;
|miz}));;

let SIGMA_POW2 = Miz3_inline.prove
 (`!k. sigma(2 EXP k) = 2 EXP (k + 1) - 1`,
  ("@binding:100/perfect.ml:154:4:SIGMA_POW2:0", {miz|!(k:num). (sigma:num->num) (2 EXP (k:num)) = 2 EXP ((k:num) + 1) - 1 [1]
proof
  let k be num;
  {(d:num) | (num_divides:num->num->bool) (d:num) (2 EXP (k:num))} =
  {2 EXP (i:num) | (i:num) <= (k:num)} [2]
    by SIMP_TAC [DIVIDES_PRIMEPOW; PRIME_2; EXTENSION; IN_ELIM_THM];
  (nsum:(num->bool)->(num->num)->num)
  {(d:num) | (num_divides:num->num->bool) (d:num) (2 EXP (k:num))} =
  (nsum:(num->bool)->(num->num)->num)
  {2 EXP (i:num) | (i:num) <= (k:num)} [3]
    by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),2;
  (nsum:(num->bool)->(num->num)->num)
  {(d:num) | (num_divides:num->num->bool) (d:num) (2 EXP (k:num))}
  (\(i:num). (i:num)) =
  (nsum:(num->bool)->(num->num)->num)
  {2 EXP (i:num) | (i:num) <= (k:num)}
  (\(i:num). (i:num)) [4] by MIZ3_HOL_BRANCHES [] 1 (AP_THM_TAC),3;
  (nsum:(num->bool)->(num->num)->num) {2 EXP 0} (\(i:num). (i:num)) + 1 =
  2 EXP (0 + 1) [5] from REWRITE_TAC [ARITH; NSUM_SING];
  (nsum:(num->bool)->(num->num)->num) {2 EXP (i:num) | (i:num) = 0}
  (\(i:num). (i:num)) +
  1 =
  2 EXP (0 + 1) [6]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SET_RULE (parse_term "{2 EXP i | i = 0} = {2 EXP 0}")]),5;
  (nsum:(num->bool)->(num->num)->num) {2 EXP (i:num) | (i:num) <= 0}
  (\(i:num). (i:num)) +
  1 =
  2 EXP (0 + 1) [7] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LE]),6;
  !(k:num).
      (nsum:(num->bool)->(num->num)->num)
      {2 EXP (i:num) | (i:num) <= (k:num)}
      (\(i:num). (i:num)) +
      1 =
      2 EXP ((k:num) + 1)
      ==> (nsum:(num->bool)->(num->num)->num)
          {2 EXP (i:num) | (i:num) <= (SUC:num->num) (k:num)}
          (\(i:num). (i:num)) +
          1 =
          2 EXP ((SUC:num->num) (k:num) + 1) [8]
  proof
    let k be num;
    assume (nsum:(num->bool)->(num->num)->num)
           {2 EXP (i:num) | (i:num) <= (k:num)}
           (\(i:num). (i:num)) +
           1 =
           2 EXP ((k:num) + 1) [9];
    ((((==>) :bool->bool->bool)
    ((((=) :num->num->bool)
    ((((+) :num->num->num)
    (((nsum :(num->bool)->(num->num)->num)
    (((IMAGE :(num->num)->(num->bool)->num->bool)
    (\(i :num).
     ((((EXP) :num->num->num)
       ((NUMERAL :num->num)
        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))) (i :num))))
    ((GSPEC :(num->bool)->num->bool)
    (\(v :num).
     (((?) :(num->bool)->bool)
      (\(i :num).
       ((((SETSPEC :num->bool->num->bool) (v :num))
         ((((<=) :num->num->bool) (i :num)) (k :num))) (i :num))))))))
    (\(i :num). (i :num))))
    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
    ((((EXP) :num->num->num)
    ((NUMERAL :num->num) ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
    ((((+) :num->num->num) (k :num))
    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
    ((((=) :num->num->bool)
    ((((+) :num->num->num)
    ((((+) :num->num->num)
    ((((EXP) :num->num->num)
    ((NUMERAL :num->num)
    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
    ((SUC :num->num) (k :num))))
    (((nsum :(num->bool)->(num->num)->num)
    (((IMAGE :(num->num)->(num->bool)->num->bool)
    (\(i :num).
     ((((EXP) :num->num->num)
       ((NUMERAL :num->num)
        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))) (i :num))))
    ((GSPEC :(num->bool)->num->bool)
    (\(v :num).
     (((?) :(num->bool)->bool)
      (\(i :num).
       ((((SETSPEC :num->bool->num->bool) (v :num))
         ((((<=) :num->num->bool) (i :num)) (k :num))) (i :num))))))))
    (\(i :num). (i :num)))))
    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
    ((((EXP) :num->num->num)
    ((NUMERAL :num->num) ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
    ((((+) :num->num->num) ((SUC :num->num) (k :num)))
    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))) [10]
    proof
      assume (nsum:(num->bool)->(num->num)->num)
             ((IMAGE:(num->num)->(num->bool)->num->bool)
             (\(i:num). 2 EXP (i:num))
             {(i:num) | (i:num) <= (k:num)})
             (\(i:num). (i:num)) +
             1 =
             2 EXP ((k:num) + 1) [11];
      2 * 2 EXP (k:num) + 2 EXP (k:num) * 2 = (2 * 2 EXP (k:num)) * 2 [12]
        by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),11;
      2 EXP (SUC:num->num) (k:num) + 2 EXP ((k:num) + 1) =
      2 EXP ((SUC:num->num) (k:num) + 1) [13]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXP; EXP_ADD; ARITH]),11,12;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [GSYM ADD_ASSOC]),11,13;
    ((((==>) :bool->bool->bool)
      ((((=) :num->num->bool)
        ((((+) :num->num->num)
          (((nsum :(num->bool)->(num->num)->num)
            (((IMAGE :(num->num)->(num->bool)->num->bool)
              (\(i :num).
               ((((EXP) :num->num->num)
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                (i :num))))
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(i :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((<=) :num->num->bool) (i :num)) (k :num)))
                  (i :num)))))))) (\(i :num). (i :num))))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
       ((((EXP) :num->num->num)
         ((NUMERAL :num->num)
          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
        ((((+) :num->num->num) (k :num))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
     ((((=) :num->num->bool)
       ((((+) :num->num->num)
         ((((COND :bool->num->num->num)
            ((((<=) :num->num->bool) ((SUC :num->num) (k :num)))
             (k :num)))
           (((nsum :(num->bool)->(num->num)->num)
             (((IMAGE :(num->num)->(num->bool)->num->bool)
               (\(i :num).
                ((((EXP) :num->num->num)
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                 (i :num))))
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(i :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((((<=) :num->num->bool) (i :num)) (k :num)))
                   (i :num)))))))) (\(i :num). (i :num))))
          ((((+) :num->num->num)
            ((((EXP) :num->num->num)
              ((NUMERAL :num->num)
               ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
             ((SUC :num->num) (k :num))))
           (((nsum :(num->bool)->(num->num)->num)
             (((IMAGE :(num->num)->(num->bool)->num->bool)
               (\(i :num).
                ((((EXP) :num->num->num)
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                 (i :num))))
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(i :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((((<=) :num->num->bool) (i :num)) (k :num)))
                   (i :num)))))))) (\(i :num). (i :num))))))
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
      ((((EXP) :num->num->num)
        ((NUMERAL :num->num)
         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
       ((((+) :num->num->num) ((SUC :num->num) (k :num)))
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))) [14]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ARITH_RULE (parse_term "~(SUC k <= k)")]),10;
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        ((((<=) :num->num->bool)
          ((((+) :num->num->num)
            (((nsum :(num->bool)->(num->num)->num)
              (((IMAGE :(num->num)->(num->bool)->num->bool)
                (\(i :num).
                 ((((EXP) :num->num->num)
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                  (i :num))))
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(i :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     ((((<=) :num->num->bool) (i :num)) (k :num)))
                    (i :num)))))))) (\(i :num). (i :num))))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
         ((((EXP) :num->num->num)
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
          ((((+) :num->num->num) (k :num))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
       ((((<=) :num->num->bool)
         ((((EXP) :num->num->num)
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
          ((((+) :num->num->num) (k :num))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
        ((((+) :num->num->num)
          (((nsum :(num->bool)->(num->num)->num)
            (((IMAGE :(num->num)->(num->bool)->num->bool)
              (\(i :num).
               ((((EXP) :num->num->num)
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                (i :num))))
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(i :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((<=) :num->num->bool) (i :num)) (k :num)))
                  (i :num)))))))) (\(i :num). (i :num))))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
     ((((/\) :bool->bool->bool)
       ((((<=) :num->num->bool)
         ((((+) :num->num->num)
           ((((COND :bool->num->num->num)
              (((?) :(num->bool)->bool)
               (\(x :num).
                ((((/\) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((<=) :num->num->bool)
                      ((SUC :num->num) (k :num))) (x :num)))
                   ((((<=) :num->num->bool) (x :num))
                    ((SUC :num->num) (k :num)))))
                 ((((IN) :num->(num->bool)->bool) (x :num))
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(num->bool)->bool)
                     (\(i :num).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        ((((<=) :num->num->bool) (i :num)) (k :num)))
                       (i :num)))))))))))
             (((nsum :(num->bool)->(num->num)->num)
               (((IMAGE :(num->num)->(num->bool)->num->bool)
                 (\(i :num).
                  ((((EXP) :num->num->num)
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                   (i :num))))
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(i :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      ((((<=) :num->num->bool) (i :num)) (k :num)))
                     (i :num)))))))) (\(i :num). (i :num))))
            ((((+) :num->num->num)
              ((((EXP) :num->num->num)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
               ((SUC :num->num) (k :num))))
             (((nsum :(num->bool)->(num->num)->num)
               (((IMAGE :(num->num)->(num->bool)->num->bool)
                 (\(i :num).
                  ((((EXP) :num->num->num)
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                   (i :num))))
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(i :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      ((((<=) :num->num->bool) (i :num)) (k :num)))
                     (i :num)))))))) (\(i :num). (i :num))))))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
        ((((EXP) :num->num->num)
          ((NUMERAL :num->num)
           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
         ((((+) :num->num->num) ((SUC :num->num) (k :num)))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
      ((((<=) :num->num->bool)
        ((((EXP) :num->num->num)
          ((NUMERAL :num->num)
           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
         ((((+) :num->num->num) ((SUC :num->num) (k :num)))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
       ((((+) :num->num->num)
         ((((COND :bool->num->num->num)
            (((?) :(num->bool)->bool)
             (\(x :num).
              ((((/\) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((<=) :num->num->bool) ((SUC :num->num) (k :num)))
                   (x :num)))
                 ((((<=) :num->num->bool) (x :num))
                  ((SUC :num->num) (k :num)))))
               ((((IN) :num->(num->bool)->bool) (x :num))
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(i :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      ((((<=) :num->num->bool) (i :num)) (k :num)))
                     (i :num)))))))))))
           (((nsum :(num->bool)->(num->num)->num)
             (((IMAGE :(num->num)->(num->bool)->num->bool)
               (\(i :num).
                ((((EXP) :num->num->num)
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                 (i :num))))
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(i :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((((<=) :num->num->bool) (i :num)) (k :num)))
                   (i :num)))))))) (\(i :num). (i :num))))
          ((((+) :num->num->num)
            ((((EXP) :num->num->num)
              ((NUMERAL :num->num)
               ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
             ((SUC :num->num) (k :num))))
           (((nsum :(num->bool)->(num->num)->num)
             (((IMAGE :(num->num)->(num->bool)->num->bool)
               (\(i :num).
                ((((EXP) :num->num->num)
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                 (i :num))))
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(i :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((((<=) :num->num->bool) (i :num)) (k :num)))
                   (i :num)))))))) (\(i :num). (i :num))))))
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))) [15]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LE_ANTISYM; IN_ELIM_THM; UNWIND_THM1]),14;
    ((((==>) :bool->bool->bool)
      ((((=) :num->num->bool)
        ((((+) :num->num->num)
          (((nsum :(num->bool)->(num->num)->num)
            (((IMAGE :(num->num)->(num->bool)->num->bool)
              (\(i :num).
               ((((EXP) :num->num->num)
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                (i :num))))
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(i :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((<=) :num->num->bool) (i :num)) (k :num)))
                  (i :num)))))))) (\(i :num). (i :num))))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
       ((((EXP) :num->num->num)
         ((NUMERAL :num->num)
          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
        ((((+) :num->num->num) (k :num))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
     ((((=) :num->num->bool)
       ((((+) :num->num->num)
         ((((COND :bool->num->num->num)
            ((((IN) :num->(num->bool)->bool)
              ((((EXP) :num->num->num)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
               ((SUC :num->num) (k :num))))
             (((IMAGE :(num->num)->(num->bool)->num->bool)
               (\(i :num).
                ((((EXP) :num->num->num)
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                 (i :num))))
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(i :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((((<=) :num->num->bool) (i :num)) (k :num)))
                   (i :num)))))))))
           (((nsum :(num->bool)->(num->num)->num)
             (((IMAGE :(num->num)->(num->bool)->num->bool)
               (\(i :num).
                ((((EXP) :num->num->num)
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                 (i :num))))
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(i :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((((<=) :num->num->bool) (i :num)) (k :num)))
                   (i :num)))))))) (\(i :num). (i :num))))
          ((((+) :num->num->num)
            ((((EXP) :num->num->num)
              ((NUMERAL :num->num)
               ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
             ((SUC :num->num) (k :num))))
           (((nsum :(num->bool)->(num->num)->num)
             (((IMAGE :(num->num)->(num->bool)->num->bool)
               (\(i :num).
                ((((EXP) :num->num->num)
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                 (i :num))))
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(i :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((((<=) :num->num->bool) (i :num)) (k :num)))
                   (i :num)))))))) (\(i :num). (i :num))))))
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
      ((((EXP) :num->num->num)
        ((NUMERAL :num->num)
         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
       ((((+) :num->num->num) ((SUC :num->num) (k :num)))
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))) [16]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_IMAGE; GSYM LE_ANTISYM; LE_EXP; ARITH]),15;
    ((((==>) :bool->bool->bool)
      ((((=) :num->num->bool)
        ((((+) :num->num->num)
          (((nsum :(num->bool)->(num->num)->num)
            (((IMAGE :(num->num)->(num->bool)->num->bool)
              (\(i :num).
               ((((EXP) :num->num->num)
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                (i :num))))
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(i :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((<=) :num->num->bool) (i :num)) (k :num)))
                  (i :num)))))))) (\(i :num). (i :num))))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
       ((((EXP) :num->num->num)
         ((NUMERAL :num->num)
          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
        ((((+) :num->num->num) (k :num))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
     ((((=) :num->num->bool)
       ((((+) :num->num->num)
         (((nsum :(num->bool)->(num->num)->num)
           ((((INSERT) :num->(num->bool)->num->bool)
             ((((EXP) :num->num->num)
               ((NUMERAL :num->num)
                ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
              ((SUC :num->num) (k :num))))
            (((IMAGE :(num->num)->(num->bool)->num->bool)
              (\(i :num).
               ((((EXP) :num->num->num)
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                (i :num))))
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(i :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((<=) :num->num->bool) (i :num)) (k :num)))
                  (i :num))))))))) (\(i :num). (i :num))))
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
      ((((EXP) :num->num->num)
        ((NUMERAL :num->num)
         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
       ((((+) :num->num->num) ((SUC :num->num) (k :num)))
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))) [17]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [NSUM_CLAUSES; FINITE_IMAGE; FINITE_NUMSEG_LE]),16;
    ((((==>) :bool->bool->bool)
      ((((=) :num->num->bool)
        ((((+) :num->num->num)
          (((nsum :(num->bool)->(num->num)->num)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(i :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((((<=) :num->num->bool) (i :num)) (k :num)))
                 ((((EXP) :num->num->num)
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                  (i :num)))))))) (\(i :num). (i :num))))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
       ((((EXP) :num->num->num)
         ((NUMERAL :num->num)
          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
        ((((+) :num->num->num) (k :num))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
     ((((=) :num->num->bool)
       ((((+) :num->num->num)
         (((nsum :(num->bool)->(num->num)->num)
           ((((INSERT) :num->(num->bool)->num->bool)
             ((((EXP) :num->num->num)
               ((NUMERAL :num->num)
                ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
              ((SUC :num->num) (k :num))))
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(i :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((((<=) :num->num->bool) (i :num)) (k :num)))
                 ((((EXP) :num->num->num)
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                  (i :num))))))))) (\(i :num). (i :num))))
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
      ((((EXP) :num->num->num)
        ((NUMERAL :num->num)
         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
       ((((+) :num->num->num) ((SUC :num->num) (k :num)))
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))) [18]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [SET_RULE
     (parse_term "{2 EXP i | i <= k} = IMAGE (\\i. 2 EXP i) {i | i <= k}")]),17;
    (nsum:(num->bool)->(num->num)->num)
    (2 EXP (SUC:num->num) (k:num) INSERT
     {2 EXP (i:num) | (i:num) <= (k:num)})
    (\(i:num). (i:num)) +
    1 =
    2 EXP ((SUC:num->num) (k:num) + 1) [19]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),9,18;
    (nsum:(num->bool)->(num->num)->num)
    {2 EXP (i:num) | (i:num) = (SUC:num->num) (k:num) \/
                     (i:num) <= (k:num)}
    (\(i:num). (i:num)) +
    1 =
    2 EXP ((SUC:num->num) (k:num) + 1) [20]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [SET_RULE
     (parse_term
        "{2 EXP i | i = SUC k \\/ i <= k} =\n    (2 EXP (SUC k)) INSERT {2 EXP i | i <= k}")]),9,19;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LE]),9,20;
  !(k:num).
      (nsum:(num->bool)->(num->num)->num)
      {2 EXP (i:num) | (i:num) <= (k:num)}
      (\(i:num). (i:num)) +
      1 =
      2 EXP ((k:num) + 1) [21]
    by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),7,8;
  (nsum:(num->bool)->(num->num)->num)
  {2 EXP (i:num) | (i:num) <= (k:num)}
  (\(i:num). (i:num)) +
  1 =
  2 EXP ((k:num) + 1) [22]
    by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "k:num"), (parse_term "k:num"))),21;
  (nsum:(num->bool)->(num->num)->num)
  {2 EXP (i:num) | (i:num) <= (k:num)}
  (\(i:num). (i:num)) =
  2 EXP ((k:num) + 1) - 1 [23]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "x + 1 = y ==> x = y - 1"))),22;
  ((((/\) :bool->bool->bool)
    ((((=) :num->num->bool)
      (((nsum :(num->bool)->(num->num)->num)
        ((GSPEC :(num->bool)->num->bool)
         (\(v :num).
          (((?) :(num->bool)->bool)
           (\(d :num).
            ((((SETSPEC :num->bool->num->bool) (v :num))
              (((num_divides :num->num->bool) (d :num))
               ((((EXP) :num->num->num)
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                (k :num)))) (d :num))))))) (\(i :num). (i :num))))
     (((nsum :(num->bool)->(num->num)->num)
       ((GSPEC :(num->bool)->num->bool)
        (\(v :num).
         (((?) :(num->bool)->bool)
          (\(i :num).
           ((((SETSPEC :num->bool->num->bool) (v :num))
             ((((<=) :num->num->bool) (i :num)) (k :num)))
            ((((EXP) :num->num->num)
              ((NUMERAL :num->num)
               ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
             (i :num)))))))) (\(i :num). (i :num)))))
   ((((=) :num->num->bool)
     (((nsum :(num->bool)->(num->num)->num)
       ((GSPEC :(num->bool)->num->bool)
        (\(v :num).
         (((?) :(num->bool)->bool)
          (\(i :num).
           ((((SETSPEC :num->bool->num->bool) (v :num))
             ((((<=) :num->num->bool) (i :num)) (k :num)))
            ((((EXP) :num->num->num)
              ((NUMERAL :num->num)
               ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
             (i :num)))))))) (\(i :num). (i :num))))
    ((((-) :num->num->num)
      ((((EXP) :num->num->num)
        ((NUMERAL :num->num)
         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
       ((((+) :num->num->num) (k :num))
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))) [24]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),4,23;
  ?(y:num).
      (nsum:(num->bool)->(num->num)->num)
      {(d:num) | (num_divides:num->num->bool) (d:num) (2 EXP (k:num))}
      (\(i:num). (i:num)) =
      (y:num) /\
      (y:num) = 2 EXP ((k:num) + 1) - 1 [25]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "nsum {2 EXP i | i <= k} (\\i. i)")),24;
  (nsum:(num->bool)->(num->num)->num)
  {(d:num) | (num_divides:num->num->bool) (d:num) (2 EXP (k:num))}
  (\(i:num). (i:num)) =
  2 EXP ((k:num) + 1) - 1 [26]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC EQ_TRANS),25;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [sigma; EXP_EQ_0; ARITH]),26;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Multiplicativity of sigma, the most interesting property.                 *)
(* ------------------------------------------------------------------------- *)

let SIGMA_MULTIPLICATIVE = Miz3_inline.prove
 (`!a b. coprime(a,b) ==> sigma(a * b) = sigma(a) * sigma(b)`,
  ("@binding:100/perfect.ml:184:4:SIGMA_MULTIPLICATIVE:0", {miz|!(a:num) (b:num).
    (num_coprime:num#num->bool) ((a:num),(b:num))
    ==> (sigma:num->num) ((a:num) * (b:num)) =
        (sigma:num->num) (a:num) * (sigma:num->num) (b:num) [1]
proof
  let a b be num;
  (a:num) = 0
  ==> (num_coprime:num#num->bool) ((a:num),(b:num))
  ==> (sigma:num->num) ((a:num) * (b:num)) =
      (sigma:num->num) (a:num) * (sigma:num->num) (b:num) [2]
  proof
    assume (a:num) = 0 [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [SIGMA_0; MULT_CLAUSES]),3;
  ~((a:num) = 0)
  ==> (num_coprime:num#num->bool) ((a:num),(b:num))
  ==> (sigma:num->num) ((a:num) * (b:num)) =
      (sigma:num->num) (a:num) * (sigma:num->num) (b:num) [4]
  proof
    assume ~((a:num) = 0) [5];
    (b:num) = 0
    ==> (num_coprime:num#num->bool) ((a:num),(b:num))
    ==> (sigma:num->num) ((a:num) * (b:num)) =
        (sigma:num->num) (a:num) * (sigma:num->num) (b:num) [6]
    proof
      assume (b:num) = 0 [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [SIGMA_0; MULT_CLAUSES]),5,7;
    ~((b:num) = 0)
    ==> (num_coprime:num#num->bool) ((a:num),(b:num))
    ==> (sigma:num->num) ((a:num) * (b:num)) =
        (sigma:num->num) (a:num) * (sigma:num->num) (b:num) [8]
    proof
      assume ~((b:num) = 0) [9];
      (num_coprime:num#num->bool) ((a:num),(b:num))
      ==> (sigma:num->num) ((a:num) * (b:num)) =
          (sigma:num->num) (a:num) * (sigma:num->num) (b:num) [10]
      proof
        assume (num_coprime:num#num->bool) ((a:num),(b:num)) [11];
        !(n:num).
            (num_divides:num->num->bool) (n:num) ((a:num) * (b:num)) =
            (?(p1:num) (p2:num).
                 (n:num) = (p1:num) * (p2:num) /\
                 (num_divides:num->num->bool) (p1:num) (a:num) /\
                 (num_divides:num->num->bool) (p2:num) (b:num)) [12]
        proof
          let n be num;
          (num_divides:num->num->bool) (n:num) ((a:num) * (b:num))
          ==> (?(p1:num) (p2:num).
                   (n:num) = (p1:num) * (p2:num) /\
                   (num_divides:num->num->bool) (p1:num) (a:num) /\
                   (num_divides:num->num->bool) (p2:num) (b:num)) [13]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [DIVISION_DECOMP]),5,9,11;
          !(x':num) (x:num) (p1:num) (p2:num).
              (b:num) = (p2:num) * (x':num)
              ==> (a:num) = (p1:num) * (x:num)
              ==> (n:num) = (p1:num) * (p2:num)
              ==> (?(x:num). (a:num) * (b:num) = (n:num) * (x:num)) [14]
          proof
            let x' x p1 p2 be num;
            assume (b:num) = (p2:num) * (x':num) [15];
            assume (a:num) = (p1:num) * (x:num) [16];
            assume (n:num) = (p1:num) * (p2:num) [17];
            ?(x'':num).
                ((p1:num) * (x:num)) * (p2:num) * (x':num) =
                ((p1:num) * (p2:num)) * (x'':num) [18]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (MESON_TAC [MULT_AC]),5,9,11,17,16,15;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,9,11,17,16,15,18;
          (?(p1:num) (p2:num).
               (n:num) = (p1:num) * (p2:num) /\
               (?(x:num). (a:num) = (p1:num) * (x:num)) /\
               (?(x:num). (b:num) = (p2:num) * (x:num)))
          ==> (?(x:num). (a:num) * (b:num) = (n:num) * (x:num)) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),5,9,11,14;
          (?(p1:num) (p2:num).
               (n:num) = (p1:num) * (p2:num) /\
               (num_divides:num->num->bool) (p1:num) (a:num) /\
               (num_divides:num->num->bool) (p2:num) (b:num))
          ==> (num_divides:num->num->bool) (n:num) ((a:num) * (b:num)) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [divides]),5,9,11,19;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (EQ_TAC),5,9,11,13,20;
        !(x:num).
            (num_divides:num->num->bool) (x:num) ((a:num) * (b:num)) =
            (?(p1:num) (p2:num).
                 (x:num) = (p1:num) * (p2:num) /\
                 (num_divides:num->num->bool) (p1:num) (a:num) /\
                 (num_divides:num->num->bool) (p2:num) (b:num)) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "n:num")),5,9,11,12;
        !(x:num).
            (num_divides:num->num->bool) (x:num) ((a:num) * (b:num)) =
            (?(p1:num) (p2:num).
                 (x:num) = (p1:num) * (p2:num) /\
                 (?(x:num) (y:num).
                      ((p1:num) = (x:num) /\ (p2:num) = (y:num)) /\
                      (num_divides:num->num->bool) (x:num) (a:num) /\
                      (num_divides:num->num->bool) (y:num) (b:num))) [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM1]),5,9,11,21;
        !(x:num).
            (num_divides:num->num->bool) (x:num) ((a:num) * (b:num)) =
            (?(p1:num) (p2:num).
                 (x:num) = (p1:num) * (p2:num) /\
                 (?(x:num) (y:num).
                      ((num_divides:num->num->bool) (x:num) (a:num) /\
                       (num_divides:num->num->bool) (y:num) (b:num)) /\
                      (p1:num) = (x:num) /\
                      (p2:num) = (y:num))) [23]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "(a /\\ b) /\\ c <=> c /\\ a /\\ b")]),5,9,11,22;
        !(x:num).
            (num_divides:num->num->bool) (x:num) ((a:num) * (b:num)) =
            (?(p1:num) (p2:num).
                 (x:num) = (p1:num) * (p2:num) /\
                 (?(x:num) (y:num).
                      ((num_divides:num->num->bool) (x:num) (a:num) /\
                       (num_divides:num->num->bool) (y:num) (b:num)) /\
                      (p1:num),(p2:num) = (x:num),(y:num))) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [PAIR_EQ]),5,9,11,23;
        {(d:num) | (num_divides:num->num->bool) (d:num)
                   ((a:num) * (b:num))} =
        (IMAGE:(num#num->num)->(num#num->bool)->num->bool)
        (\((x:num),(y:num)). (x:num) * (y:num))
        {(x:num),(y:num) | (num_divides:num->num->bool) (x:num) (a:num) /\
                           (num_divides:num->num->bool) (y:num) (b:num)} [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_IMAGE; IN_ELIM_THM; EXISTS_PAIR_THM]),5,9,11,24;
        (nsum:(num->bool)->(num->num)->num)
        {(d:num) | (num_divides:num->num->bool) (d:num)
                   ((a:num) * (b:num))} =
        (nsum:(num->bool)->(num->num)->num)
        ((IMAGE:(num#num->num)->(num#num->bool)->num->bool)
         (\((x:num),(y:num)). (x:num) * (y:num))
        {(x:num),(y:num) | (num_divides:num->num->bool) (x:num) (a:num) /\
                           (num_divides:num->num->bool) (y:num) (b:num)}) [26]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),5,9,11,25;
        (nsum:(num->bool)->(num->num)->num)
        {(d:num) | (num_divides:num->num->bool) (d:num)
                   ((a:num) * (b:num))}
        (\(i:num). (i:num)) =
        (nsum:(num->bool)->(num->num)->num)
        ((IMAGE:(num#num->num)->(num#num->bool)->num->bool)
         (\((x:num),(y:num)). (x:num) * (y:num))
        {(x:num),(y:num) | (num_divides:num->num->bool) (x:num) (a:num) /\
                           (num_divides:num->num->bool) (y:num) (b:num)})
        (\(i:num). (i:num)) [27]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_THM_TAC),5,9,11,26;
        !(w:num) (x:num) (y:num) (z:num).
            (?(x':num) (y:num).
                 ((num_divides:num->num->bool) (x':num) (a:num) /\
                  (num_divides:num->num->bool) (y:num) (b:num)) /\
                 (w:num),(x:num) = (x':num),(y:num)) /\
            (?(x:num) (y':num).
                 ((num_divides:num->num->bool) (x:num) (a:num) /\
                  (num_divides:num->num->bool) (y':num) (b:num)) /\
                 (y:num),(z:num) = (x:num),(y':num)) /\
            (w:num) * (x:num) = (y:num) * (z:num)
            ==> (w:num),(x:num) = (y:num),(z:num) [28]
        proof
          let w x y z be num;
          !(y'':num) (x'':num) (y':num) (x':num).
              (w:num) * (x:num) = (y:num) * (z:num)
              ==> (z:num) = (y'':num)
              ==> (y:num) = (x'':num)
              ==> (num_divides:num->num->bool) (y'':num) (b:num)
              ==> (num_divides:num->num->bool) (x'':num) (a:num)
              ==> (x:num) = (y':num)
              ==> (w:num) = (x':num)
              ==> (num_divides:num->num->bool) (y':num) (b:num)
              ==> (num_divides:num->num->bool) (x':num) (a:num)
              ==> (w:num) = (y:num) /\ (x:num) = (z:num) [29]
          proof
            let y'' x'' y' x' be num;
            assume (w:num) * (x:num) = (y:num) * (z:num) [30];
            assume (z:num) = (y'':num) [31];
            assume (y:num) = (x'':num) [32];
            assume (num_divides:num->num->bool) (y'':num) (b:num) [33];
            assume (num_divides:num->num->bool) (x'':num) (a:num) [34];
            assume (x:num) = (y':num) [35];
            assume (w:num) = (x':num) [36];
            assume (num_divides:num->num->bool) (y':num) (b:num) [37];
            assume (num_divides:num->num->bool) (x':num) (a:num) [38];
            (w:num) * (x:num) = (y:num) * (z:num)
            ==> (num_divides:num->num->bool) (z:num) (b:num)
            ==> (num_divides:num->num->bool) (y:num) (a:num)
            ==> (num_divides:num->num->bool) (x:num) (b:num)
            ==> (num_divides:num->num->bool) (w:num) (a:num)
            ==> (w:num) = (y:num) /\ (x:num) = (z:num) [39]
            proof
              assume (w:num) * (x:num) = (y:num) * (z:num) [40];
              assume (num_divides:num->num->bool) (z:num) (b:num) [41];
              assume (num_divides:num->num->bool) (y:num) (a:num) [42];
              assume (num_divides:num->num->bool) (x:num) (b:num) [43];
              assume (num_divides:num->num->bool) (w:num) (a:num) [44];
              ((num_divides:num->num->bool) (w:num) (y:num) /\
               (num_divides:num->num->bool) (y:num) (w:num)) /\
              (num_divides:num->num->bool) (x:num) (z:num) /\
              (num_divides:num->num->bool) (z:num) (x:num) [45] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [COPRIME_DIVISORS;
  COPRIME_SYM;
  COPRIME_DIVPROD;
  DIVIDES_RMUL;
  DIVIDES_REFL;
  MULT_SYM]),5,9,11,44,43,42,41,40;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM DIVIDES_ANTISYM]),5,9,11,44,43,42,41,40,45;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM) (check ((o) ((o) is_var rand) concl))))),5,9,11,38,37,36,35,34,33,32,31,30,39;
          (?(x':num) (y:num).
               ((num_divides:num->num->bool) (x':num) (a:num) /\
                (num_divides:num->num->bool) (y:num) (b:num)) /\
               (w:num) = (x':num) /\
               (x:num) = (y:num)) /\
          (?(x:num) (y':num).
               ((num_divides:num->num->bool) (x:num) (a:num) /\
                (num_divides:num->num->bool) (y':num) (b:num)) /\
               (y:num) = (x:num) /\
               (z:num) = (y':num)) /\
          (w:num) * (x:num) = (y:num) * (z:num)
          ==> (w:num) = (y:num) /\ (x:num) = (z:num) [46]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),5,9,11,29;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [PAIR_EQ]),5,9,11,46;
        !(p1:num) (p2:num) (p1':num) (p2':num).
            (?(x:num) (y:num).
                 ((num_divides:num->num->bool) (x:num) (a:num) /\
                  (num_divides:num->num->bool) (y:num) (b:num)) /\
                 (p1:num),(p2:num) = (x:num),(y:num)) /\
            (?(x:num) (y:num).
                 ((num_divides:num->num->bool) (x:num) (a:num) /\
                  (num_divides:num->num->bool) (y:num) (b:num)) /\
                 (p1':num),(p2':num) = (x:num),(y:num)) /\
            (p1:num) * (p2:num) = (p1':num) * (p2':num)
            ==> (p1:num),(p2:num) = (p1':num),(p2':num) [47] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "w:num";
  parse_term "x:num";
  parse_term "y:num";
  parse_term "z:num"]),5,9,11,28;
        (((!) :(num#num->bool)->bool)
         (\(x :num#num).
          (((!) :(num#num->bool)->bool)
           (\(y :num#num).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((IN) :num#num->(num#num->bool)->bool) (x :num#num))
                 ((GSPEC :(num#num->bool)->num#num->bool)
                  (\(v :num#num).
                   (((?) :(num->bool)->bool)
                    (\(x :num).
                     (((?) :(num->bool)->bool)
                      (\(y :num).
                       ((((SETSPEC :num#num->bool->num#num->bool)
                          (v :num#num))
                         ((((/\) :bool->bool->bool)
                           (((num_divides :num->num->bool) (x :num))
                            (a :num)))
                          (((num_divides :num->num->bool) (y :num))
                           (b :num))))
                        ((((,) :num->num->num#num) (x :num)) (y :num)))))))))))
               ((((/\) :bool->bool->bool)
                 ((((IN) :num#num->(num#num->bool)->bool) (y :num#num))
                  ((GSPEC :(num#num->bool)->num#num->bool)
                   (\(v :num#num).
                    (((?) :(num->bool)->bool)
                     (\(x :num).
                      (((?) :(num->bool)->bool)
                       (\(y :num).
                        ((((SETSPEC :num#num->bool->num#num->bool)
                           (v :num#num))
                          ((((/\) :bool->bool->bool)
                            (((num_divides :num->num->bool) (x :num))
                             (a :num)))
                           (((num_divides :num->num->bool) (y :num))
                            (b :num))))
                         ((((,) :num->num->num#num) (x :num)) (y :num)))))))))))
                ((((=) :num->num->bool)
                  (((GABS :((num#num->num)->bool)->num#num->num)
                    (\(f :num#num->num).
                     (((!) :(num->bool)->bool)
                      (\(x :num).
                       (((!) :(num->bool)->bool)
                        (\(y :num).
                         (((GEQ :num->num->bool)
                           ((f :num#num->num)
                            ((((,) :num->num->num#num) (x :num))
                             (y :num))))
                          ((((*) :num->num->num) (x :num)) (y :num)))))))))
                   (x :num#num)))
                 (((GABS :((num#num->num)->bool)->num#num->num)
                   (\(f :num#num->num).
                    (((!) :(num->bool)->bool)
                     (\(x :num).
                      (((!) :(num->bool)->bool)
                       (\(y :num).
                        (((GEQ :num->num->bool)
                          ((f :num#num->num)
                           ((((,) :num->num->num#num) (x :num))
                            (y :num))))
                         ((((*) :num->num->num) (x :num)) (y :num)))))))))
                  (y :num#num))))))
             ((((=) :num#num->num#num->bool) (x :num#num))
              (y :num#num))))))) [48]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FORALL_PAIR_THM; IN_ELIM_THM]),5,9,11,47;
        ((((==>) :bool->bool->bool)
          ((((==>) :bool->bool->bool)
            (((!) :(num#num->bool)->bool)
             (\(x :num#num).
              (((!) :(num#num->bool)->bool)
               (\(y :num#num).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((IN) :num#num->(num#num->bool)->bool)
                      (x :num#num))
                     ((GSPEC :(num#num->bool)->num#num->bool)
                      (\(v :num#num).
                       (((?) :(num->bool)->bool)
                        (\(x :num).
                         (((?) :(num->bool)->bool)
                          (\(y :num).
                           ((((SETSPEC :num#num->bool->num#num->bool)
                              (v :num#num))
                             ((((/\) :bool->bool->bool)
                               (((num_divides :num->num->bool)
                                 (x :num)) (a :num)))
                              (((num_divides :num->num->bool) (y :num))
                               (b :num))))
                            ((((,) :num->num->num#num) (x :num))
                             (y :num)))))))))))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :num#num->(num#num->bool)->bool)
                       (y :num#num))
                      ((GSPEC :(num#num->bool)->num#num->bool)
                       (\(v :num#num).
                        (((?) :(num->bool)->bool)
                         (\(x :num).
                          (((?) :(num->bool)->bool)
                           (\(y :num).
                            ((((SETSPEC :num#num->bool->num#num->bool)
                               (v :num#num))
                              ((((/\) :bool->bool->bool)
                                (((num_divides :num->num->bool)
                                  (x :num)) (a :num)))
                               (((num_divides :num->num->bool)
                                 (y :num)) (b :num))))
                             ((((,) :num->num->num#num) (x :num))
                              (y :num)))))))))))
                    ((((=) :num->num->bool)
                      (((GABS :((num#num->num)->bool)->num#num->num)
                        (\(f :num#num->num).
                         (((!) :(num->bool)->bool)
                          (\(x :num).
                           (((!) :(num->bool)->bool)
                            (\(y :num).
                             (((GEQ :num->num->bool)
                               ((f :num#num->num)
                                ((((,) :num->num->num#num) (x :num))
                                 (y :num))))
                              ((((*) :num->num->num) (x :num))
                               (y :num))))))))) (x :num#num)))
                     (((GABS :((num#num->num)->bool)->num#num->num)
                       (\(f :num#num->num).
                        (((!) :(num->bool)->bool)
                         (\(x :num).
                          (((!) :(num->bool)->bool)
                           (\(y :num).
                            (((GEQ :num->num->bool)
                              ((f :num#num->num)
                               ((((,) :num->num->num#num) (x :num))
                                (y :num))))
                             ((((*) :num->num->num) (x :num)) (y :num)))))))))
                      (y :num#num))))))
                 ((((=) :num#num->num#num->bool) (x :num#num))
                  (y :num#num))))))))
           ((((=) :num->num->bool)
             (((nsum :(num->bool)->(num->num)->num)
               (((IMAGE :(num#num->num)->(num#num->bool)->num->bool)
                 ((GABS :((num#num->num)->bool)->num#num->num)
                  (\(f :num#num->num).
                   (((!) :(num->bool)->bool)
                    (\(x :num).
                     (((!) :(num->bool)->bool)
                      (\(y :num).
                       (((GEQ :num->num->bool)
                         ((f :num#num->num)
                          ((((,) :num->num->num#num) (x :num))
                           (y :num))))
                        ((((*) :num->num->num) (x :num)) (y :num))))))))))
                ((GSPEC :(num#num->bool)->num#num->bool)
                 (\(v :num#num).
                  (((?) :(num->bool)->bool)
                   (\(x :num).
                    (((?) :(num->bool)->bool)
                     (\(y :num).
                      ((((SETSPEC :num#num->bool->num#num->bool)
                         (v :num#num))
                        ((((/\) :bool->bool->bool)
                          (((num_divides :num->num->bool) (x :num))
                           (a :num)))
                         (((num_divides :num->num->bool) (y :num))
                          (b :num))))
                       ((((,) :num->num->num#num) (x :num)) (y :num)))))))))))
              (\(i :num). (i :num))))
            (((nsum :(num#num->bool)->(num#num->num)->num)
              ((GSPEC :(num#num->bool)->num#num->bool)
               (\(v :num#num).
                (((?) :(num->bool)->bool)
                 (\(x :num).
                  (((?) :(num->bool)->bool)
                   (\(y :num).
                    ((((SETSPEC :num#num->bool->num#num->bool)
                       (v :num#num))
                      ((((/\) :bool->bool->bool)
                        (((num_divides :num->num->bool) (x :num))
                         (a :num)))
                       (((num_divides :num->num->bool) (y :num))
                        (b :num))))
                     ((((,) :num->num->num#num) (x :num)) (y :num))))))))))
             ((GABS :((num#num->num)->bool)->num#num->num)
              (\(f :num#num->num).
               (((!) :(num->bool)->bool)
                (\(x :num).
                 (((!) :(num->bool)->bool)
                  (\(y :num).
                   (((GEQ :num->num->bool)
                     ((f :num#num->num)
                      ((((,) :num->num->num#num) (x :num)) (y :num))))
                    ((((*) :num->num->num) (x :num)) (y :num)))))))))))))
         ((((=) :num->num->bool)
           (((nsum :(num->bool)->(num->num)->num)
             (((IMAGE :(num#num->num)->(num#num->bool)->num->bool)
               ((GABS :((num#num->num)->bool)->num#num->num)
                (\(f :num#num->num).
                 (((!) :(num->bool)->bool)
                  (\(x :num).
                   (((!) :(num->bool)->bool)
                    (\(y :num).
                     (((GEQ :num->num->bool)
                       ((f :num#num->num)
                        ((((,) :num->num->num#num) (x :num)) (y :num))))
                      ((((*) :num->num->num) (x :num)) (y :num))))))))))
              ((GSPEC :(num#num->bool)->num#num->bool)
               (\(v :num#num).
                (((?) :(num->bool)->bool)
                 (\(x :num).
                  (((?) :(num->bool)->bool)
                   (\(y :num).
                    ((((SETSPEC :num#num->bool->num#num->bool)
                       (v :num#num))
                      ((((/\) :bool->bool->bool)
                        (((num_divides :num->num->bool) (x :num))
                         (a :num)))
                       (((num_divides :num->num->bool) (y :num))
                        (b :num))))
                     ((((,) :num->num->num#num) (x :num)) (y :num)))))))))))
            (\(i :num). (i :num))))
          (((nsum :(num#num->bool)->(num#num->num)->num)
            ((GSPEC :(num#num->bool)->num#num->bool)
             (\(v :num#num).
              (((?) :(num->bool)->bool)
               (\(x :num).
                (((?) :(num->bool)->bool)
                 (\(y :num).
                  ((((SETSPEC :num#num->bool->num#num->bool)
                     (v :num#num))
                    ((((/\) :bool->bool->bool)
                      (((num_divides :num->num->bool) (x :num))
                       (a :num)))
                     (((num_divides :num->num->bool) (y :num))
                      (b :num))))
                   ((((,) :num->num->num#num) (x :num)) (y :num))))))))))
           ((GABS :((num#num->num)->bool)->num#num->num)
            (\(f :num#num->num).
             (((!) :(num->bool)->bool)
              (\(x :num).
               (((!) :(num->bool)->bool)
                (\(y :num).
                 (((GEQ :num->num->bool)
                   ((f :num#num->num)
                    ((((,) :num->num->num#num) (x :num)) (y :num))))
                  ((((*) :num->num->num) (x :num)) (y :num)))))))))))) [49]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),5,9,11,48;
        ((((==>) :bool->bool->bool)
          ((((==>) :bool->bool->bool)
            (((!) :(num#num->bool)->bool)
             (\(x :num#num).
              (((!) :(num#num->bool)->bool)
               (\(y :num#num).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((IN) :num#num->(num#num->bool)->bool)
                      (x :num#num))
                     ((GSPEC :(num#num->bool)->num#num->bool)
                      (\(v :num#num).
                       (((?) :(num->bool)->bool)
                        (\(x :num).
                         (((?) :(num->bool)->bool)
                          (\(y :num).
                           ((((SETSPEC :num#num->bool->num#num->bool)
                              (v :num#num))
                             ((((/\) :bool->bool->bool)
                               (((num_divides :num->num->bool)
                                 (x :num)) (a :num)))
                              (((num_divides :num->num->bool) (y :num))
                               (b :num))))
                            ((((,) :num->num->num#num) (x :num))
                             (y :num)))))))))))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :num#num->(num#num->bool)->bool)
                       (y :num#num))
                      ((GSPEC :(num#num->bool)->num#num->bool)
                       (\(v :num#num).
                        (((?) :(num->bool)->bool)
                         (\(x :num).
                          (((?) :(num->bool)->bool)
                           (\(y :num).
                            ((((SETSPEC :num#num->bool->num#num->bool)
                               (v :num#num))
                              ((((/\) :bool->bool->bool)
                                (((num_divides :num->num->bool)
                                  (x :num)) (a :num)))
                               (((num_divides :num->num->bool)
                                 (y :num)) (b :num))))
                             ((((,) :num->num->num#num) (x :num))
                              (y :num)))))))))))
                    ((((=) :num->num->bool)
                      (((GABS :((num#num->num)->bool)->num#num->num)
                        (\(f :num#num->num).
                         (((!) :(num->bool)->bool)
                          (\(x :num).
                           (((!) :(num->bool)->bool)
                            (\(y :num).
                             (((GEQ :num->num->bool)
                               ((f :num#num->num)
                                ((((,) :num->num->num#num) (x :num))
                                 (y :num))))
                              ((((*) :num->num->num) (x :num))
                               (y :num))))))))) (x :num#num)))
                     (((GABS :((num#num->num)->bool)->num#num->num)
                       (\(f :num#num->num).
                        (((!) :(num->bool)->bool)
                         (\(x :num).
                          (((!) :(num->bool)->bool)
                           (\(y :num).
                            (((GEQ :num->num->bool)
                              ((f :num#num->num)
                               ((((,) :num->num->num#num) (x :num))
                                (y :num))))
                             ((((*) :num->num->num) (x :num)) (y :num)))))))))
                      (y :num#num))))))
                 ((((=) :num#num->num#num->bool) (x :num#num))
                  (y :num#num))))))))
           ((((=) :num->num->bool)
             (((nsum :(num->bool)->(num->num)->num)
               (((IMAGE :(num#num->num)->(num#num->bool)->num->bool)
                 ((GABS :((num#num->num)->bool)->num#num->num)
                  (\(f :num#num->num).
                   (((!) :(num->bool)->bool)
                    (\(x :num).
                     (((!) :(num->bool)->bool)
                      (\(y :num).
                       (((GEQ :num->num->bool)
                         ((f :num#num->num)
                          ((((,) :num->num->num#num) (x :num))
                           (y :num))))
                        ((((*) :num->num->num) (x :num)) (y :num))))))))))
                ((GSPEC :(num#num->bool)->num#num->bool)
                 (\(v :num#num).
                  (((?) :(num->bool)->bool)
                   (\(x :num).
                    (((?) :(num->bool)->bool)
                     (\(y :num).
                      ((((SETSPEC :num#num->bool->num#num->bool)
                         (v :num#num))
                        ((((/\) :bool->bool->bool)
                          (((num_divides :num->num->bool) (x :num))
                           (a :num)))
                         (((num_divides :num->num->bool) (y :num))
                          (b :num))))
                       ((((,) :num->num->num#num) (x :num)) (y :num)))))))))))
              (\(i :num). (i :num))))
            (((nsum :(num#num->bool)->(num#num->num)->num)
              ((GSPEC :(num#num->bool)->num#num->bool)
               (\(v :num#num).
                (((?) :(num->bool)->bool)
                 (\(x :num).
                  (((?) :(num->bool)->bool)
                   (\(y :num).
                    ((((SETSPEC :num#num->bool->num#num->bool)
                       (v :num#num))
                      ((((/\) :bool->bool->bool)
                        (((num_divides :num->num->bool) (x :num))
                         (a :num)))
                       (((num_divides :num->num->bool) (y :num))
                        (b :num))))
                     ((((,) :num->num->num#num) (x :num)) (y :num))))))))))
             ((((o) :(num->num)->(num#num->num)->num#num->num)
               (\(i :num). (i :num)))
              ((GABS :((num#num->num)->bool)->num#num->num)
               (\(f :num#num->num).
                (((!) :(num->bool)->bool)
                 (\(x :num).
                  (((!) :(num->bool)->bool)
                   (\(y :num).
                    (((GEQ :num->num->bool)
                      ((f :num#num->num)
                       ((((,) :num->num->num#num) (x :num)) (y :num))))
                     ((((*) :num->num->num) (x :num)) (y :num))))))))))))))
         ((((=) :num->num->bool)
           (((nsum :(num->bool)->(num->num)->num)
             (((IMAGE :(num#num->num)->(num#num->bool)->num->bool)
               ((GABS :((num#num->num)->bool)->num#num->num)
                (\(f :num#num->num).
                 (((!) :(num->bool)->bool)
                  (\(x :num).
                   (((!) :(num->bool)->bool)
                    (\(y :num).
                     (((GEQ :num->num->bool)
                       ((f :num#num->num)
                        ((((,) :num->num->num#num) (x :num)) (y :num))))
                      ((((*) :num->num->num) (x :num)) (y :num))))))))))
              ((GSPEC :(num#num->bool)->num#num->bool)
               (\(v :num#num).
                (((?) :(num->bool)->bool)
                 (\(x :num).
                  (((?) :(num->bool)->bool)
                   (\(y :num).
                    ((((SETSPEC :num#num->bool->num#num->bool)
                       (v :num#num))
                      ((((/\) :bool->bool->bool)
                        (((num_divides :num->num->bool) (x :num))
                         (a :num)))
                       (((num_divides :num->num->bool) (y :num))
                        (b :num))))
                     ((((,) :num->num->num#num) (x :num)) (y :num)))))))))))
            (\(i :num). (i :num))))
          (((nsum :(num#num->bool)->(num#num->num)->num)
            ((GSPEC :(num#num->bool)->num#num->bool)
             (\(v :num#num).
              (((?) :(num->bool)->bool)
               (\(x :num).
                (((?) :(num->bool)->bool)
                 (\(y :num).
                  ((((SETSPEC :num#num->bool->num#num->bool)
                     (v :num#num))
                    ((((/\) :bool->bool->bool)
                      (((num_divides :num->num->bool) (x :num))
                       (a :num)))
                     (((num_divides :num->num->bool) (y :num))
                      (b :num))))
                   ((((,) :num->num->num#num) (x :num)) (y :num))))))))))
           ((GABS :((num#num->num)->bool)->num#num->num)
            (\(f :num#num->num).
             (((!) :(num->bool)->bool)
              (\(x :num).
               (((!) :(num->bool)->bool)
                (\(y :num).
                 (((GEQ :num->num->bool)
                   ((f :num#num->num)
                    ((((,) :num->num->num#num) (x :num)) (y :num))))
                  ((((*) :num->num->num) (x :num)) (y :num)))))))))))) [50]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [o_DEF; ETA_AX]),5,9,11,49;
        ((((=) :num->num->bool)
          (((nsum :(num->bool)->(num->num)->num)
            (((IMAGE :(num#num->num)->(num#num->bool)->num->bool)
              ((GABS :((num#num->num)->bool)->num#num->num)
               (\(f :num#num->num).
                (((!) :(num->bool)->bool)
                 (\(x :num).
                  (((!) :(num->bool)->bool)
                   (\(y :num).
                    (((GEQ :num->num->bool)
                      ((f :num#num->num)
                       ((((,) :num->num->num#num) (x :num)) (y :num))))
                     ((((*) :num->num->num) (x :num)) (y :num))))))))))
             ((GSPEC :(num#num->bool)->num#num->bool)
              (\(v :num#num).
               (((?) :(num->bool)->bool)
                (\(x :num).
                 (((?) :(num->bool)->bool)
                  (\(y :num).
                   ((((SETSPEC :num#num->bool->num#num->bool)
                      (v :num#num))
                     ((((/\) :bool->bool->bool)
                       (((num_divides :num->num->bool) (x :num))
                        (a :num)))
                      (((num_divides :num->num->bool) (y :num))
                       (b :num))))
                    ((((,) :num->num->num#num) (x :num)) (y :num)))))))))))
           (\(i :num). (i :num))))
         (((nsum :(num#num->bool)->(num#num->num)->num)
           ((GSPEC :(num#num->bool)->num#num->bool)
            (\(v :num#num).
             (((?) :(num->bool)->bool)
              (\(x :num).
               (((?) :(num->bool)->bool)
                (\(y :num).
                 ((((SETSPEC :num#num->bool->num#num->bool)
                    (v :num#num))
                   ((((/\) :bool->bool->bool)
                     (((num_divides :num->num->bool) (x :num))
                      (a :num)))
                    (((num_divides :num->num->bool) (y :num)) (b :num))))
                  ((((,) :num->num->num#num) (x :num)) (y :num))))))))))
          ((GABS :((num#num->num)->bool)->num#num->num)
           (\(f :num#num->num).
            (((!) :(num->bool)->bool)
             (\(x :num).
              (((!) :(num->bool)->bool)
               (\(y :num).
                (((GEQ :num->num->bool)
                  ((f :num#num->num)
                   ((((,) :num->num->num#num) (x :num)) (y :num))))
                 ((((*) :num->num->num) (x :num)) (y :num))))))))))) [51]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (W (fun (asl, w) -> MP_TAC (PART_MATCH ((o) lhs rand) NSUM_IMAGE (lhand w)))),5,9,11,50;
        ((((/\) :bool->bool->bool)
          ((((=) :num->num->bool)
            (((nsum :(num->bool)->(num->num)->num)
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(d :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    (((num_divides :num->num->bool) (d :num))
                     ((((*) :num->num->num) (a :num)) (b :num))))
                   (d :num))))))) (\(i :num). (i :num))))
           (((nsum :(num->bool)->(num->num)->num)
             (((IMAGE :(num#num->num)->(num#num->bool)->num->bool)
               ((GABS :((num#num->num)->bool)->num#num->num)
                (\(f :num#num->num).
                 (((!) :(num->bool)->bool)
                  (\(x :num).
                   (((!) :(num->bool)->bool)
                    (\(y :num).
                     (((GEQ :num->num->bool)
                       ((f :num#num->num)
                        ((((,) :num->num->num#num) (x :num)) (y :num))))
                      ((((*) :num->num->num) (x :num)) (y :num))))))))))
              ((GSPEC :(num#num->bool)->num#num->bool)
               (\(v :num#num).
                (((?) :(num->bool)->bool)
                 (\(x :num).
                  (((?) :(num->bool)->bool)
                   (\(y :num).
                    ((((SETSPEC :num#num->bool->num#num->bool)
                       (v :num#num))
                      ((((/\) :bool->bool->bool)
                        (((num_divides :num->num->bool) (x :num))
                         (a :num)))
                       (((num_divides :num->num->bool) (y :num))
                        (b :num))))
                     ((((,) :num->num->num#num) (x :num)) (y :num)))))))))))
            (\(i :num). (i :num)))))
         ((((=) :num->num->bool)
           (((nsum :(num->bool)->(num->num)->num)
             (((IMAGE :(num#num->num)->(num#num->bool)->num->bool)
               ((GABS :((num#num->num)->bool)->num#num->num)
                (\(f :num#num->num).
                 (((!) :(num->bool)->bool)
                  (\(x :num).
                   (((!) :(num->bool)->bool)
                    (\(y :num).
                     (((GEQ :num->num->bool)
                       ((f :num#num->num)
                        ((((,) :num->num->num#num) (x :num)) (y :num))))
                      ((((*) :num->num->num) (x :num)) (y :num))))))))))
              ((GSPEC :(num#num->bool)->num#num->bool)
               (\(v :num#num).
                (((?) :(num->bool)->bool)
                 (\(x :num).
                  (((?) :(num->bool)->bool)
                   (\(y :num).
                    ((((SETSPEC :num#num->bool->num#num->bool)
                       (v :num#num))
                      ((((/\) :bool->bool->bool)
                        (((num_divides :num->num->bool) (x :num))
                         (a :num)))
                       (((num_divides :num->num->bool) (y :num))
                        (b :num))))
                     ((((,) :num->num->num#num) (x :num)) (y :num)))))))))))
            (\(i :num). (i :num))))
          (((nsum :(num#num->bool)->(num#num->num)->num)
            ((GSPEC :(num#num->bool)->num#num->bool)
             (\(v :num#num).
              (((?) :(num->bool)->bool)
               (\(x :num).
                (((?) :(num->bool)->bool)
                 (\(y :num).
                  ((((SETSPEC :num#num->bool->num#num->bool)
                     (v :num#num))
                    ((((/\) :bool->bool->bool)
                      (((num_divides :num->num->bool) (x :num))
                       (a :num)))
                     (((num_divides :num->num->bool) (y :num))
                      (b :num))))
                   ((((,) :num->num->num#num) (x :num)) (y :num))))))))))
           ((GABS :((num#num->num)->bool)->num#num->num)
            (\(f :num#num->num).
             (((!) :(num->bool)->bool)
              (\(x :num).
               (((!) :(num->bool)->bool)
                (\(y :num).
                 (((GEQ :num->num->bool)
                   ((f :num#num->num)
                    ((((,) :num->num->num#num) (x :num)) (y :num))))
                  ((((*) :num->num->num) (x :num)) (y :num)))))))))))) [52]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),5,9,11,27,51;
        ?(y:num).
            (nsum:(num->bool)->(num->num)->num)
            {(d:num) | (num_divides:num->num->bool) (d:num)
                       ((a:num) * (b:num))}
            (\(i:num). (i:num)) =
            (y:num) /\
            (y:num) =
            (nsum:(num#num->bool)->(num#num->num)->num)
            {(x:num),(y:num) | (num_divides:num->num->bool) (x:num)
                               (a:num) /\
                               (num_divides:num->num->bool) (y:num)
                               (b:num)}
            (\((x:num),(y:num)). (x:num) * (y:num)) [53]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "nsum (IMAGE (\\(x,y). x * y)\n         {x,y | x divides a /\\ y divides b}) (\\i. i)")),5,9,11,52;
        (nsum:(num->bool)->(num->num)->num)
        {(d:num) | (num_divides:num->num->bool) (d:num)
                   ((a:num) * (b:num))}
        (\(i:num). (i:num)) =
        (nsum:(num#num->bool)->(num#num->num)->num)
        {(x:num),(y:num) | (num_divides:num->num->bool) (x:num) (a:num) /\
                           (num_divides:num->num->bool) (y:num) (b:num)}
        (\((x:num),(y:num)). (x:num) * (y:num)) [54]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC EQ_TRANS),5,9,11,53;
        (nsum:(num->bool)->(num->num)->num)
        {(d:num) | (num_divides:num->num->bool) (d:num)
                   ((a:num) * (b:num))}
        (\(i:num). (i:num)) =
        (nsum:(num#num->bool)->(num#num->num)->num)
        {(x:num),(y:num) | (x:num) IN
                           {(d:num) | (num_divides:num->num->bool)
                                      (d:num)
                                      (a:num)} /\
                           (y:num) IN
                           {(d:num) | (num_divides:num->num->bool)
                                      (d:num)
                                      (b:num)}}
        (\((x:num),(y:num)). (x:num) * (y:num)) [55]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),5,9,11,54;
        (nsum:(num->bool)->(num->num)->num)
        {(d:num) | (num_divides:num->num->bool) (d:num)
                   ((a:num) * (b:num))}
        (\(i:num). (i:num)) =
        (nsum:(num->bool)->(num->num)->num)
        {(d:num) | (num_divides:num->num->bool) (d:num) (a:num)}
        (\(i:num). (i:num)) *
        (nsum:(num->bool)->(num->num)->num)
        {(d:num) | (num_divides:num->num->bool) (d:num) (b:num)}
        (\(i:num). (i:num)) [56]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_DIVISORS; MULT_NSUM]),5,9,11,55;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [sigma; MULT_EQ_0]),5,9,11,56;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [SIGMA_0; MULT_CLAUSES]),5,9,10;
    (num_coprime:num#num->bool) ((a:num),(b:num))
    ==> (sigma:num->num) ((a:num) * (b:num)) =
        (sigma:num->num) (a:num) * (sigma:num->num) (b:num) [57]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "b = 0")),5,6,8;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [SIGMA_0; MULT_CLAUSES]),5,57;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "a = 0")),2,4;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence the main theorems.                                                  *)
(* ------------------------------------------------------------------------- *)

let PERFECT_EUCLID = Miz3_inline.prove
 (`!k. prime(2 EXP k - 1) ==> perfect(2 EXP (k - 1) * (2 EXP k - 1))`,
  ("@binding:100/perfect.ml:220:4:PERFECT_EUCLID:0", {miz|!(k:num).
    (prime:num->bool) (2 EXP (k:num) - 1)
    ==> (perfect:num->bool) (2 EXP ((k:num) - 1) * (2 EXP (k:num) - 1)) [1]
proof
  let k be num;
  (k:num) = 0
  ==> (prime:num->bool) (2 EXP (k:num) - 1)
  ==> (perfect:num->bool) (2 EXP ((k:num) - 1) * (2 EXP (k:num) - 1)) [2]
  proof
    assume (k:num) = 0 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ARITH; PRIME_0]),3;
  ~((k:num) = 0)
  ==> (prime:num->bool) (2 EXP (k:num) - 1)
  ==> (perfect:num->bool) (2 EXP ((k:num) - 1) * (2 EXP (k:num) - 1)) [4]
  proof
    assume ~((k:num) = 0) [5];
    (prime:num->bool) (2 EXP (k:num) - 1)
    ==> (perfect:num->bool) (2 EXP ((k:num) - 1) * (2 EXP (k:num) - 1)) [6]
    proof
      assume (prime:num->bool) (2 EXP (k:num) - 1) [7];
      (ODD:num->bool) (2 EXP (k:num) - 1) [8]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [ODD_POW2_MINUS1]),5,7;
      (num_coprime:num#num->bool)
      (2 EXP ((k:num) - 1),2 EXP (k:num) - 1) [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC COPRIME_ODD_POW2),5,7,8;
      (num_coprime:num#num->bool)
      (2 EXP ((k:num) - 1),2 EXP (k:num) - 1)
      ==> (perfect:num->bool)
          (2 EXP ((k:num) - 1) * (2 EXP (k:num) - 1)) [10]
      proof
        assume (num_coprime:num#num->bool)
               (2 EXP ((k:num) - 1),2 EXP (k:num) - 1) [11];
        ~(2 EXP (k:num) - 1 = 0) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [PRIME_0]),5,7,11;
        ~((k:num) = 0) ==> (k:num) = (SUC:num->num) ((k:num) - 1) [13]
          by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),7,11;
        (k:num) = (SUC:num->num) ((k:num) - 1) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(k = 0)")),5,7,11,13;
        2 EXP (k:num) = 2 EXP (SUC:num->num) ((k:num) - 1) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),5,7,11,14;
        2 EXP (k:num) = 2 * 2 EXP ((k:num) - 1) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM (CONJUNCT2 EXP)]),5,7,11,15;
        (2 EXP (k:num) - 1) * 2 EXP (k:num) =
        (2 EXP (k:num) - 1) * 2 * 2 EXP ((k:num) - 1) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),5,7,11,16;
        (2 EXP (k:num) - 1) * 2 EXP (k:num) =
        (2 * 2 EXP ((k:num) - 1)) * (2 EXP (k:num) - 1) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [MULT_SYM]),5,7,11,17;
        (2 EXP (k:num) - 1) * 2 EXP (k:num) =
        2 * 2 EXP ((k:num) - 1) * (2 EXP (k:num) - 1) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [MULT_ASSOC]),5,7,11,18;
        ~(2 EXP (k:num) - 1 = 0) /\
        (2 EXP (k:num) - 1) * 2 EXP (k:num) =
        2 * 2 EXP ((k:num) - 1) * (2 EXP (k:num) - 1) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),5,7,11,12,19;
        ~(2 EXP ((k:num) - 1) * (2 EXP (k:num) - 1) = 0) /\
        (2 EXP ((k:num) - 1 + 1) - 1) * (2 EXP (k:num) - 1 + 1) =
        2 * 2 EXP ((k:num) - 1) * (2 EXP (k:num) - 1) [21] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC
  [ARITH_RULE (parse_term "~(k = 0) ==> k - 1 + 1 = k");
  EXP_EQ_0;
  MULT_EQ_0;
  ARITH]),5,7,11,20;
        (perfect:num->bool) (2 EXP ((k:num) - 1) * (2 EXP (k:num) - 1)) [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [perfect; SIGMA_MULTIPLICATIVE; SIGMA_PRIME; SIGMA_POW2]),5,7,11,21;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),5,7,11,22;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "coprime(2 EXP (k - 1),2 EXP k - 1)") ASSUME_TAC),5,7,9,10;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ARITH; PRIME_0]),5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "k = 0")),2,4;
|miz}));;

let PERFECT_EULER = Miz3_inline.prove
 (`!n. EVEN(n) /\ perfect(n)
       ==> ?k. prime(2 EXP k - 1) /\ n = 2 EXP (k - 1) * (2 EXP k - 1)`,
  ("@binding:100/perfect.ml:235:4:PERFECT_EULER:0", {miz|!(n:num).
    (EVEN:num->bool) (n:num) /\ (perfect:num->bool) (n:num)
    ==> (?(k:num).
             (prime:num->bool) (2 EXP (k:num) - 1) /\
             (n:num) = 2 EXP ((k:num) - 1) * (2 EXP (k:num) - 1)) [1]
proof
  let n be num;
  (n:num) = 0
  ==> (~((n:num) = 0)
       ==> (?(r:num) (s:num).
                (ODD:num->bool) (s:num) /\
                (n:num) = 2 EXP (r:num) * (s:num)))
  ==> (EVEN:num->bool) (n:num) /\ (perfect:num->bool) (n:num)
  ==> (?(k:num).
           (prime:num->bool) (2 EXP (k:num) - 1) /\
           (n:num) = 2 EXP ((k:num) - 1) * (2 EXP (k:num) - 1)) [2]
  proof
    assume (n:num) = 0 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [perfect]),3;
  ~((n:num) = 0)
  ==> (~((n:num) = 0)
       ==> (?(r:num) (s:num).
                (ODD:num->bool) (s:num) /\
                (n:num) = 2 EXP (r:num) * (s:num)))
  ==> (EVEN:num->bool) (n:num) /\ (perfect:num->bool) (n:num)
  ==> (?(k:num).
           (prime:num->bool) (2 EXP (k:num) - 1) /\
           (n:num) = 2 EXP ((k:num) - 1) * (2 EXP (k:num) - 1)) [4]
  proof
    assume ~((n:num) = 0) [5];
    !(r:num) (s:num).
        ~(EVEN:num->bool) (s:num) /\ (n:num) = 2 EXP (r:num) * (s:num)
        ==> (EVEN:num->bool) (n:num) /\ (perfect:num->bool) (n:num)
        ==> (?(k:num).
                 (prime:num->bool) (2 EXP (k:num) - 1) /\
                 (n:num) = 2 EXP ((k:num) - 1) * (2 EXP (k:num) - 1)) [6]
    proof
      let r s be num;
      ~(EVEN:num->bool) (s:num)
      ==> ~(2 EXP (r:num) * (s:num) = 0)
      ==> (EVEN:num->bool) (2 EXP (r:num) * (s:num)) /\
          (perfect:num->bool) (2 EXP (r:num) * (s:num))
      ==> (?(k:num).
               (prime:num->bool) (2 EXP (k:num) - 1) /\
               2 EXP (r:num) * (s:num) =
               2 EXP ((k:num) - 1) * (2 EXP (k:num) - 1)) [7]
      proof
        assume ~(EVEN:num->bool) (s:num) [8];
        assume ~(2 EXP (r:num) * (s:num) = 0) [9];
        ~((r:num) = 0)
        ==> (perfect:num->bool) (2 EXP (r:num) * (s:num))
        ==> (?(k:num).
                 (prime:num->bool) (2 EXP (k:num) - 1) /\
                 2 EXP (r:num) * (s:num) =
                 2 EXP ((k:num) - 1) * (2 EXP (k:num) - 1)) [10]
        proof
          assume ~((r:num) = 0) [11];
          (2 EXP ((r:num) + 1) - 1) * (sigma:num->num) (s:num) =
          2 * 2 EXP (r:num) * (s:num)
          ==> (?(k:num).
                   (prime:num->bool) (2 EXP (k:num) - 1) /\
                   2 EXP (r:num) * (s:num) =
                   2 EXP ((k:num) - 1) * (2 EXP (k:num) - 1)) [12]
          proof
            assume (2 EXP ((r:num) + 1) - 1) * (sigma:num->num) (s:num) =
                   2 * 2 EXP (r:num) * (s:num) [13];
            (ODD:num->bool) (2 EXP ((r:num) + 1) - 1) [14]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (SIMP_TAC [ODD_POW2_MINUS1; ADD_EQ_0; ARITH_EQ]),9,8,11;
            (num_coprime:num#num->bool)
            (2 EXP ((r:num) + 1),2 EXP ((r:num) + 1) - 1) [15]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC COPRIME_ODD_POW2),9,8,11,14;
            (num_coprime:num#num->bool)
            (2 EXP ((r:num) + 1) - 1,2 EXP ((r:num) + 1)) [16]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [COPRIME_SYM]),9,8,11,15;
            !(d:num).
                (s:num) = (2 EXP ((r:num) + 1) - 1) * (d:num) /\
                (sigma:num->num) (s:num) =
                2 EXP ((r:num) + 1) * (d:num)
                ==> (prime:num->bool) (2 EXP ((r:num) + 1) - 1) /\
                    (s:num) = 2 EXP ((r:num) + 1) - 1 [17]
            proof
              let d be num;
              (d:num) = 0
              ==> (s:num) = (2 EXP ((r:num) + 1) - 1) * (d:num) /\
                  (sigma:num->num) (s:num) =
                  2 EXP ((r:num) + 1) * (d:num)
              ==> (prime:num->bool) (2 EXP ((r:num) + 1) - 1) /\
                  (s:num) = 2 EXP ((r:num) + 1) - 1 [18]
              proof
                assume (d:num) = 0 [19];
                (s:num) = 0 /\ (sigma:num->num) (s:num) = 0
                ==> (prime:num->bool) (2 EXP ((r:num) + 1) - 1) /\
                    (s:num) = 2 EXP ((r:num) + 1) - 1 [20]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [EVEN]),9,8,11,19;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES]),9,8,11,19,20;
              ~((d:num) = 0)
              ==> (s:num) = (2 EXP ((r:num) + 1) - 1) * (d:num) /\
                  (sigma:num->num) (s:num) =
                  2 EXP ((r:num) + 1) * (d:num)
              ==> (prime:num->bool) (2 EXP ((r:num) + 1) - 1) /\
                  (s:num) = 2 EXP ((r:num) + 1) - 1 [21]
              proof
                assume ~((d:num) = 0) [22];
                (d:num) = 1
                ==> (s:num) = (2 EXP ((r:num) + 1) - 1) * (d:num) /\
                    (sigma:num->num) (s:num) =
                    2 EXP ((r:num) + 1) * (d:num)
                ==> (prime:num->bool) (2 EXP ((r:num) + 1) - 1) /\
                    (s:num) = 2 EXP ((r:num) + 1) - 1 [23]
                proof
                  assume (d:num) = 1 [24];
                  (sigma:num->num) (s:num) = 2 EXP ((r:num) + 1)
                  ==> 2 EXP ((r:num) + 1) - 1 = (s:num)
                  ==> (sigma:num->num) (2 EXP ((r:num) + 1) - 1) =
                      2 EXP ((r:num) + 1) - 1 + 1 /\
                      (s:num) = 2 EXP ((r:num) + 1) - 1 [25]
                  proof
                    assume (sigma:num->num) (s:num) =
                           2 EXP ((r:num) + 1) [26];
                    assume 2 EXP ((r:num) + 1) - 1 = (s:num) [27];
                    1 <= 2 EXP ((r:num) + 1) [28]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [ARITH_RULE (parse_term "1 <= n <=> ~(n = 0)"); EXP_EQ_0; ARITH]),9,8,11,22,24,27,26;
                    2 EXP ((r:num) + 1) = 2 EXP ((r:num) + 1) - 1 + 1 [29]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (GSYM SUB_ADD)),9,8,11,22,24,27,26,28;
                    2 EXP ((r:num) + 1) = (s:num) + 1 [30]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "s"),9,8,11,22,24,27,26,29;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),9,8,11,22,24,27,26,30;
                  (s:num) = 2 EXP ((r:num) + 1) - 1 /\
                  (sigma:num->num) (s:num) = 2 EXP ((r:num) + 1)
                  ==> (sigma:num->num) (2 EXP ((r:num) + 1) - 1) =
                      2 EXP ((r:num) + 1) - 1 + 1 /\
                      (s:num) = 2 EXP ((r:num) + 1) - 1 [31]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ((o) ASSUME_TAC SYM) ASSUME_TAC)),9,8,11,22,24,25;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES; SIGMA_PRIME_EQ]),9,8,11,22,24,31;
                ~((d:num) = 1)
                ==> (s:num) = (2 EXP ((r:num) + 1) - 1) * (d:num) /\
                    (sigma:num->num) (s:num) =
                    2 EXP ((r:num) + 1) * (d:num)
                ==> (prime:num->bool) (2 EXP ((r:num) + 1) - 1) /\
                    (s:num) = 2 EXP ((r:num) + 1) - 1 [32]
                proof
                  assume ~((d:num) = 1) [33];
                  (sigma:num->num) (s:num) =
                  2 EXP ((r:num) + 1) * (d:num)
                  ==> (2 EXP ((r:num) + 1) - 1) * (d:num) = (s:num)
                  ==> (prime:num->bool) (2 EXP ((r:num) + 1) - 1) /\
                      (s:num) = 2 EXP ((r:num) + 1) - 1 [34]
                  proof
                    assume (sigma:num->num) (s:num) =
                           2 EXP ((r:num) + 1) * (d:num) [35];
                    assume (2 EXP ((r:num) + 1) - 1) * (d:num) =
                           (s:num) [36];
                    ~((r:num) = 0) ==> 1 < (r:num) + 1 [37]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ARITH_TAC),9,8,22,33,36,35;
                    1 < (r:num) + 1 [38]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(r = 0)")),9,8,11,22,33,36,35,37;
                    2 EXP 1 < 2 EXP ((r:num) + 1) [39]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LT_EXP; ARITH]),9,8,11,22,33,36,35,38;
                    1 < 2 EXP ((r:num) + 1) - 1 [40]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "2 EXP 1 < a ==> 1 < a - 1"))),9,8,11,22,33,36,35,39;
                    ~((d:num) = 1) ==> ~((d:num) = 0) ==> 1 < (d:num) [41]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ARITH_TAC),9,8,11,36,35;
                    1 < (d:num) [42]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC [parse_term "~(d = 0)"; parse_term "~(d = 1)"]),9,8,11,22,33,36,35,41;
                    ~((r:num) = 0) ==> 2 <= 2 /\ 0 < (r:num) + 1 [43]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ARITH_TAC),9,8,22,33,36,35;
                    2 <= 2 /\ 0 < (r:num) + 1 [44]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(r = 0)")),9,8,11,22,33,36,35,43;
                    2 EXP 0 < 2 EXP ((r:num) + 1) [45]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LT_EXP]),9,8,11,22,33,36,35,44;
                    1 < 2 EXP ((r:num) + 1) [46]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "2 EXP 0 < a ==> 1 < a"))),9,8,11,22,33,36,35,45;
                    1 * (d:num) < 2 EXP ((r:num) + 1) * (d:num) [47]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LT_MULT_RCANCEL]),9,8,11,22,33,36,35,46;
                    2 EXP ((r:num) + 1) * (d:num) <
                    1 +
                    (d:num) +
                    2 EXP ((r:num) + 1) * (d:num) - (d:num) [48]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE (parse_term "1 * d < x * d ==> x * d < 1 + d + x * d - d"))),9,8,11,22,33,36,35,47;
                    2 EXP ((r:num) + 1) * (d:num) <
                    1 + (d:num) + (2 EXP ((r:num) + 1) - 1) * (d:num) [49]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_SUB_DISTRIB; MULT_CLAUSES]),9,8,11,22,33,36,35,48;
                    2 EXP ((r:num) + 1) * (d:num) <
                    1 + (d:num) + (s:num) [50]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "s"),9,8,11,22,33,36,35,49;
                    ~(1 + (d:num) + (s:num) <=
                      2 EXP ((r:num) + 1) * (d:num)) [51]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_LE]),9,8,11,22,33,36,35,50;
                    (1 < 2 EXP ((r:num) + 1) - 1 /\ 1 < (d:num)) /\
                    ~(1 + (d:num) + (s:num) <=
                      2 EXP ((r:num) + 1) * (d:num)) [52]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),9,8,11,22,33,36,35,40,42,51;
                    (1 < 2 EXP ((r:num) + 1) - 1 /\ 1 < (d:num)
                     ==> 1 + (d:num) + (s:num) <=
                         2 EXP ((r:num) + 1) * (d:num))
                    ==> (prime:num->bool) (2 EXP ((r:num) + 1) - 1) /\
                        (s:num) = 2 EXP ((r:num) + 1) - 1 [53]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "a /\\ ~b ==> (a ==> b) ==> c"))),9,8,11,22,33,36,35,52;
                    (1 < 2 EXP ((r:num) + 1) - 1 /\ 1 < (d:num)
                     ==> 1 +
                         (d:num) +
                         (2 EXP ((r:num) + 1) - 1) * (d:num) <=
                         (sigma:num->num)
                         ((2 EXP ((r:num) + 1) - 1) * (d:num)))
                    ==> (prime:num->bool) (2 EXP ((r:num) + 1) - 1) /\
                        (s:num) = 2 EXP ((r:num) + 1) - 1 [54]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),9,8,11,22,33,36,35,53;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "2 EXP (r + 1) - 1"; parse_term "d:num"] SIGMA_MULT)),9,8,11,22,33,36,35,54;
                  (s:num) = (2 EXP ((r:num) + 1) - 1) * (d:num) /\
                  (sigma:num->num) (s:num) =
                  2 EXP ((r:num) + 1) * (d:num)
                  ==> (prime:num->bool) (2 EXP ((r:num) + 1) - 1) /\
                      (s:num) = 2 EXP ((r:num) + 1) - 1 [55]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ((o) ASSUME_TAC SYM) ASSUME_TAC)),9,8,11,22,33,34;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC),9,8,11,22,33,55;
                (s:num) = (2 EXP ((r:num) + 1) - 1) * (d:num) /\
                (sigma:num->num) (s:num) =
                2 EXP ((r:num) + 1) * (d:num)
                ==> (prime:num->bool) (2 EXP ((r:num) + 1) - 1) /\
                    (s:num) = 2 EXP ((r:num) + 1) - 1 [56]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "d = 1")),9,8,11,22,23,32;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES]),9,8,11,22,56;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "d = 0")),9,8,11,18,21;
            (?(d:num).
                 (s:num) = (2 EXP ((r:num) + 1) - 1) * (d:num) /\
                 (sigma:num->num) (s:num) =
                 2 EXP ((r:num) + 1) * (d:num))
            ==> (prime:num->bool) (2 EXP ((r:num) + 1) - 1) /\
                (s:num) = 2 EXP ((r:num) + 1) - 1 [57]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:num") MP_TAC)),9,8,11,17;
            ((num_coprime:num#num->bool)
             (2 EXP ((r:num) + 1) - 1,2 EXP ((r:num) + 1))
             ==> (?(d:num).
                      (s:num) = (2 EXP ((r:num) + 1) - 1) * (d:num) /\
                      (sigma:num->num) (s:num) =
                      2 EXP ((r:num) + 1) * (d:num)))
            ==> (prime:num->bool) (2 EXP ((r:num) + 1) - 1) /\
                (s:num) = 2 EXP ((r:num) + 1) - 1 [58]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ANTS_TAC),9,8,11,16,57;
            (2 EXP ((r:num) + 1) - 1) * (sigma:num->num) (s:num) =
            2 EXP ((r:num) + 1) * (s:num)
            ==> (prime:num->bool) (2 EXP ((r:num) + 1) - 1) /\
                (s:num) = 2 EXP ((r:num) + 1) - 1 [59]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ] MULT_EQ_COPRIME)))),9,8,11,58;
            (2 EXP ((r:num) + 1) - 1) * (sigma:num->num) (s:num) =
            2 * 2 EXP (r:num) * (s:num)
            ==> (prime:num->bool) (2 EXP ((r:num) + 1) - 1) /\
                (s:num) = 2 EXP ((r:num) + 1) - 1 [60]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [MULT_ASSOC; GSYM (CONJUNCT2 EXP); ADD1]),9,8,11,59;
            (prime:num->bool) (2 EXP ((r:num) + 1) - 1) /\
            (s:num) = 2 EXP ((r:num) + 1) - 1 [61]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (check ((o) is_eq concl)))),9,8,11,13,60;
            (prime:num->bool) (2 EXP ((r:num) + 1) - 1) /\
            (2 EXP (r:num) = 0 \/ (s:num) = 2 EXP ((r:num) + 1) - 1) [62]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [EXP_EQ_0; ARITH]),9,8,11,13,61;
            (prime:num->bool) (2 EXP ((r:num) + 1) - 1) /\
            2 EXP (r:num) * (s:num) =
            2 EXP (((r:num) + 1) - 1) * (2 EXP ((r:num) + 1) - 1) [63]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [ADD_SUB; EQ_MULT_LCANCEL]),9,8,11,13,62;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "r + 1")),9,8,11,13,63;
          ~(2 EXP (r:num) * (s:num) = 0) /\
          (sigma:num->num) (2 EXP (r:num) * (s:num)) =
          2 * 2 EXP (r:num) * (s:num)
          ==> (?(k:num).
                   (prime:num->bool) (2 EXP (k:num) - 1) /\
                   2 EXP (r:num) * (s:num) =
                   2 EXP ((k:num) - 1) * (2 EXP (k:num) - 1)) [64]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC
  [SIGMA_MULTIPLICATIVE; SIGMA_POW2; COPRIME_ODD_POW2; GSYM NOT_EVEN]),9,8,11,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [perfect]),9,8,11,64;
        ~((r:num) = 0) /\ (perfect:num->bool) (2 EXP (r:num) * (s:num))
        ==> (?(k:num).
                 (prime:num->bool) (2 EXP (k:num) - 1) /\
                 2 EXP (r:num) * (s:num) =
                 2 EXP ((k:num) - 1) * (2 EXP (k:num) - 1)) [65]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),9,8,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [EVEN_EXP; EVEN_MULT; ARITH]),9,8,65;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)),5,7;
    (?(r:num) (s:num).
         (ODD:num->bool) (s:num) /\ (n:num) = 2 EXP (r:num) * (s:num))
    ==> (EVEN:num->bool) (n:num) /\ (perfect:num->bool) (n:num)
    ==> (?(k:num).
             (prime:num->bool) (2 EXP (k:num) - 1) /\
             (n:num) = 2 EXP ((k:num) - 1) * (2 EXP (k:num) - 1)) [66]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM; GSYM NOT_EVEN]),5,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),5,66;
  (~((n:num) = 0)
   ==> (?(r:num) (s:num).
            (ODD:num->bool) (s:num) /\
            (n:num) = 2 EXP (r:num) * (s:num)))
  ==> (EVEN:num->bool) (n:num) /\ (perfect:num->bool) (n:num)
  ==> (?(k:num).
           (prime:num->bool) (2 EXP (k:num) - 1) /\
           (n:num) = 2 EXP ((k:num) - 1) * (2 EXP (k:num) - 1)) [67]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),2,4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPEC (parse_term "n:num") EVEN_ODD_DECOMP)),67;
|miz}));;

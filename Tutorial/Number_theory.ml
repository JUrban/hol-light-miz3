needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/binomial.ml";;

prioritize_num();;

let FERMAT_PRIME_CONV n =
  let tm = subst [mk_small_numeral n,`x:num`] `prime(2 EXP (2 EXP x) + 1)` in
  (RAND_CONV NUM_REDUCE_CONV THENC PRIME_CONV) tm;;

(Miz3_inline.theorem "@binding:Tutorial/Number_theory.ml:11:0:__miz3_expression_11_0:0" {miz|(prime:num->bool) (2 EXP (2 EXP 0) + 1) = (T:bool) [1] by ACCEPT_TAC (FERMAT_PRIME_CONV 0);
|miz});;
(Miz3_inline.theorem "@binding:Tutorial/Number_theory.ml:12:0:__miz3_expression_12_0:0" {miz|(prime:num->bool) (2 EXP (2 EXP 1) + 1) = (T:bool) [1] by ACCEPT_TAC (FERMAT_PRIME_CONV 1);
|miz});;
(Miz3_inline.theorem "@binding:Tutorial/Number_theory.ml:13:0:__miz3_expression_13_0:0" {miz|(prime:num->bool) (2 EXP (2 EXP 2) + 1) = (T:bool) [1] by ACCEPT_TAC (FERMAT_PRIME_CONV 2);
|miz});;
(Miz3_inline.theorem "@binding:Tutorial/Number_theory.ml:14:0:__miz3_expression_14_0:0" {miz|(prime:num->bool) (2 EXP (2 EXP 3) + 1) = (T:bool) [1] by ACCEPT_TAC (FERMAT_PRIME_CONV 3);
|miz});;
(Miz3_inline.theorem "@binding:Tutorial/Number_theory.ml:15:0:__miz3_expression_15_0:0" {miz|(prime:num->bool) (2 EXP (2 EXP 4) + 1) = (T:bool) [1] by ACCEPT_TAC (FERMAT_PRIME_CONV 4);
|miz});;
(Miz3_inline.theorem "@binding:Tutorial/Number_theory.ml:16:0:__miz3_expression_16_0:0" {miz|(prime:num->bool) (2 EXP (2 EXP 5) + 1) = (F:bool) [1] by ACCEPT_TAC (FERMAT_PRIME_CONV 5);
|miz});;
(Miz3_inline.theorem "@binding:Tutorial/Number_theory.ml:17:0:__miz3_expression_17_0:0" {miz|(prime:num->bool) (2 EXP (2 EXP 6) + 1) = (F:bool) [1] by ACCEPT_TAC (FERMAT_PRIME_CONV 6);
|miz});;
(Miz3_inline.theorem "@binding:Tutorial/Number_theory.ml:18:0:__miz3_expression_18_0:0" {miz|(prime:num->bool) (2 EXP (2 EXP 7) + 1) = (F:bool) [1] by ACCEPT_TAC (FERMAT_PRIME_CONV 7);
|miz});;
(Miz3_inline.theorem "@binding:Tutorial/Number_theory.ml:19:0:__miz3_expression_19_0:0" {miz|(prime:num->bool) (2 EXP (2 EXP 8) + 1) = (F:bool) [1] by ACCEPT_TAC (FERMAT_PRIME_CONV 8);
|miz});;

let CONG_TRIVIAL = Miz3_inline.prove
 (`!x y. n divides x /\ n divides y ==> (x == y) (mod n)`,
  ("@binding:Tutorial/Number_theory.ml:21:4:CONG_TRIVIAL:0", {miz|parameter n be num;
!(x:num) (y:num).
    (num_divides:num->num->bool) (n:num) (x:num) /\
    (num_divides:num->num->bool) (n:num) (y:num)
    ==> ((x:num) == (y:num)) ((num_mod:num->num->num->bool) (n:num)) [1] by MESON_TAC [CONG_0; CONG_SYM; CONG_TRANS];
|miz}));;

let LITTLE_CHECK_CONV tm =
  EQT_ELIM((RATOR_CONV(LAND_CONV NUM_EXP_CONV) THENC CONG_CONV) tm);;

(Miz3_inline.theorem "@binding:Tutorial/Number_theory.ml:28:0:__miz3_expression_28_0:0" {miz|(9 EXP 8 == 9) ((num_mod:num->num->num->bool) 3) [1] by ACCEPT_TAC (LITTLE_CHECK_CONV (parse_term "(9 EXP 8 == 9) (mod 3)"));
|miz});;
(Miz3_inline.theorem "@binding:Tutorial/Number_theory.ml:29:0:__miz3_expression_29_0:0" {miz|(9 EXP 3 == 9) ((num_mod:num->num->num->bool) 3) [1] by ACCEPT_TAC (LITTLE_CHECK_CONV (parse_term "(9 EXP 3 == 9) (mod 3)"));
|miz});;
(Miz3_inline.theorem "@binding:Tutorial/Number_theory.ml:30:0:__miz3_expression_30_0:0" {miz|(10 EXP 7 == 10) ((num_mod:num->num->num->bool) 7) [1] by ACCEPT_TAC (LITTLE_CHECK_CONV (parse_term "(10 EXP 7 == 10) (mod 7)"));
|miz});;
(Miz3_inline.theorem "@binding:Tutorial/Number_theory.ml:31:0:__miz3_expression_31_0:0" {miz|(2 EXP 7 == 2) ((num_mod:num->num->num->bool) 7) [1] by ACCEPT_TAC (LITTLE_CHECK_CONV (parse_term "(2 EXP 7 == 2) (mod 7)"));
|miz});;
(Miz3_inline.theorem "@binding:Tutorial/Number_theory.ml:32:0:__miz3_expression_32_0:0" {miz|(777 EXP 13 == 777) ((num_mod:num->num->num->bool) 13) [1] by ACCEPT_TAC (LITTLE_CHECK_CONV (parse_term "(777 EXP 13 == 777) (mod 13)"));
|miz});;

let DIVIDES_FACT_PRIME = Miz3_inline.prove
 (`!p. prime p ==> !n. p divides (FACT n) <=> p <= n`,
  ("@binding:Tutorial/Number_theory.ml:34:4:DIVIDES_FACT_PRIME:0", {miz|!(p:num).
    (prime:num->bool) (p:num)
    ==> (!(n:num).
             (num_divides:num->num->bool) (p:num)
             ((FACT:num->num) (n:num)) =
             ((p:num) <= (n:num))) [1]
proof
  let p be num;
  (prime:num->bool) (p:num)
  ==> (!(n:num).
           (num_divides:num->num->bool) (p:num)
           ((FACT:num->num) (n:num)) =
           ((p:num) <= (n:num))) [2]
  proof
    assume (prime:num->bool) (p:num) [3];
    (num_divides:num->num->bool) (p:num) 1 = (p:num) = 0 [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [DIVIDES_ONE; PRIME_0; PRIME_1]),3;
    (num_divides:num->num->bool) (p:num) ((FACT:num->num) 0) =
    ((p:num) <= 0) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FACT; LE]),3,4;
    !(n:num).
        (num_divides:num->num->bool) (p:num) ((FACT:num->num) (n:num)) =
        ((p:num) <= (n:num))
        ==> (num_divides:num->num->bool) (p:num)
            ((FACT:num->num) ((SUC:num->num) (n:num))) =
            ((p:num) <= (SUC:num->num) (n:num)) [6]
    proof
      let n be num;
      assume (num_divides:num->num->bool) (p:num)
             ((FACT:num->num) (n:num)) =
             ((p:num) <= (n:num)) [7];
      (num_divides:num->num->bool) (p:num)
      ((SUC:num->num) (n:num) * (FACT:num->num) (n:num)) =
      ((p:num) = (SUC:num->num) (n:num) \/ (p:num) <= (n:num)) [8] by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC
  [PRIME_DIVPROD_EQ;
  DIVIDES_LE;
  NOT_SUC;
  DIVIDES_REFL;
  ARITH_RULE (parse_term "~(p <= n) /\\ p <= SUC n ==> p = SUC n")]),3,7;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FACT; LE]),3,7,8;
  qed by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),3,5,6;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz}));;

let DIVIDES_BINOM_PRIME = Miz3_inline.prove
 (`!n p. prime p /\ 0 < n /\ n < p ==> p divides binom(p,n)`,
  ("@binding:Tutorial/Number_theory.ml:41:4:DIVIDES_BINOM_PRIME:0", {miz|!(n:num) (p:num).
    (prime:num->bool) (p:num) /\ 0 < (n:num) /\ (n:num) < (p:num)
    ==> (num_divides:num->num->bool) (p:num)
        ((binom:num#num->num) ((p:num),(n:num))) [1]
proof
  !(p:num) (n:num).
      (n:num) < (p:num)
      ==> 0 < (n:num)
      ==> (prime:num->bool) (p:num)
      ==> (num_divides:num->num->bool) (p:num)
          ((binom:num#num->num) ((p:num),(n:num))) [2]
  proof
    let p n be num;
    assume (n:num) < (p:num) [3];
    assume 0 < (n:num) [4];
    assume (prime:num->bool) (p:num) [5];
    ~((p:num) - (n:num) < (p:num)) \/
    (num_divides:num->num->bool) (p:num)
    ((binom:num#num->num) ((p:num),(n:num)))
    ==> (num_divides:num->num->bool) (p:num)
        ((binom:num#num->num) ((p:num),(n:num))) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [ARITH_RULE (parse_term "0 < n /\\ n < p ==> p - n < p")]),5,4,3;
    ((p:num) <= (p:num) - (n:num) \/
     (p:num) <= (n:num) \/
     (num_divides:num->num->bool) (p:num)
     ((binom:num#num->num) ((p:num),(n:num)))) =
    ((p:num) <= (p:num))
    ==> (num_divides:num->num->bool) (p:num)
        ((binom:num#num->num) ((p:num),(n:num))) [7]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM NOT_LT; LT_REFL]),5,4,3,6;
    (num_divides:num->num->bool) (p:num)
    ((FACT:num->num) ((p:num) - (n:num)) *
     (FACT:num->num) (n:num) *
     (binom:num#num->num) ((p:num) - (n:num) + (n:num),(n:num))) =
    (num_divides:num->num->bool) (p:num)
    ((FACT:num->num) ((p:num) - (n:num) + (n:num)))
    ==> (num_divides:num->num->bool) (p:num)
        ((binom:num#num->num) ((p:num),(n:num))) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [DIVIDES_FACT_PRIME; PRIME_DIVPROD_EQ; SUB_ADD; LT_IMP_LE]),5,4,3,7;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (AP_TERM (parse_term "(divides) p")
     (SPECL [parse_term "p - n"; parse_term "n:num"] BINOM_FACT))),5,4,3,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let DIVIDES_NSUM = Miz3_inline.prove
 (`!m n. (!i. m <= i /\ i <= n ==> p divides f(i)) ==> p divides nsum(m..n) f`,
  ("@binding:Tutorial/Number_theory.ml:49:4:DIVIDES_NSUM:0", {miz|parameter p be num;
parameter f be num->num;
!(m:num) (n:num).
    (!(i:num).
         (m:num) <= (i:num) /\ (i:num) <= (n:num)
         ==> (num_divides:num->num->bool) (p:num)
             ((f:num->num) (i:num)))
    ==> (num_divides:num->num->bool) (p:num)
        ((nsum:(num->bool)->(num->num)->num) ((m:num)..(n:num))
        (f:num->num)) [1]
proof
  let m be num;
  (!(i:num).
       (m:num) <= (i:num) /\ (i:num) <= 0
       ==> (num_divides:num->num->bool) (p:num) ((f:num->num) (i:num)))
  ==> (num_divides:num->num->bool) (p:num)
      (if (m:num) = 0 then (f:num->num) 0 else 0) [2]
    by ASM_MESON_TAC [LE; LE_TRANS; DIVIDES_0; DIVIDES_ADD; LE_REFL];
  (!(i:num).
       (m:num) <= (i:num) /\ (i:num) <= 0
       ==> (num_divides:num->num->bool) (p:num) ((f:num->num) (i:num)))
  ==> (num_divides:num->num->bool) (p:num)
      ((nsum:(num->bool)->(num->num)->num) ((m:num)..0) (f:num->num)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [NSUM_CLAUSES_NUMSEG]),2;
  !(n:num).
      ((!(i:num).
            (m:num) <= (i:num) /\ (i:num) <= (n:num)
            ==> (num_divides:num->num->bool) (p:num)
                ((f:num->num) (i:num)))
       ==> (num_divides:num->num->bool) (p:num)
           ((nsum:(num->bool)->(num->num)->num) ((m:num)..(n:num))
           (f:num->num)))
      ==> (!(i:num).
               (m:num) <= (i:num) /\ (i:num) <= (SUC:num->num) (n:num)
               ==> (num_divides:num->num->bool) (p:num)
                   ((f:num->num) (i:num)))
      ==> (num_divides:num->num->bool) (p:num)
          ((nsum:(num->bool)->(num->num)->num)
           ((m:num)..(SUC:num->num) (n:num))
          (f:num->num)) [4]
  proof
    let n be num;
    assume (!(i:num).
                (m:num) <= (i:num) /\ (i:num) <= (n:num)
                ==> (num_divides:num->num->bool) (p:num)
                    ((f:num->num) (i:num)))
           ==> (num_divides:num->num->bool) (p:num)
               ((nsum:(num->bool)->(num->num)->num) ((m:num)..(n:num))
               (f:num->num)) [5];
    (!(i:num).
         (m:num) <= (i:num) /\ (i:num) <= (SUC:num->num) (n:num)
         ==> (num_divides:num->num->bool) (p:num)
             ((f:num->num) (i:num)))
    ==> (num_divides:num->num->bool) (p:num)
        (if (m:num) <= (SUC:num->num) (n:num)
         then (nsum:(num->bool)->(num->num)->num) ((m:num)..(n:num))
              (f:num->num) +
              (f:num->num) ((SUC:num->num) (n:num))
         else (nsum:(num->bool)->(num->num)->num) ((m:num)..(n:num))
              (f:num->num)) [6]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [LE; LE_TRANS; DIVIDES_0; DIVIDES_ADD; LE_REFL]),5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [NSUM_CLAUSES_NUMSEG]),5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
|miz}));;

let FLT_LEMMA = Miz3_inline.prove
 (`!p a b. prime p ==> ((a + b) EXP p == a EXP p + b EXP p) (mod p)`,
  ("@binding:Tutorial/Number_theory.ml:54:4:FLT_LEMMA:0", {miz|!(p:num) (a:num) (b:num).
    (prime:num->bool) (p:num)
    ==> (((a:num) + (b:num)) EXP (p:num) ==
         (a:num) EXP (p:num) + (b:num) EXP (p:num))
        ((num_mod:num->num->num->bool) (p:num)) [1]
proof
  !(a:num) (b:num) (p:num).
      (prime:num->bool) (p:num)
      ==> (((a:num) + (b:num)) EXP (p:num) ==
           (a:num) EXP (p:num) + (b:num) EXP (p:num))
          ((num_mod:num->num->num->bool) (p:num)) [2]
  proof
    let a b p be num;
    assume (prime:num->bool) (p:num) [3];
    ~((p:num) = 0) ==> 1 <= (p:num) /\ 0 < (p:num) [4]
      by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),3;
    1 <= (p:num) /\ 0 < (p:num) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP PRIME_IMP_NZ))),3,4;
    0 < (p:num)
    ==> 1 <= (p:num)
    ==> ((nsum:(num->bool)->(num->num)->num) (0..(p:num))
         (\(k:num).
              (binom:num#num->num) ((p:num),(k:num)) *
              (a:num) EXP (k:num) *
              (b:num) EXP ((p:num) - (k:num))) ==
         (a:num) EXP (p:num) + (b:num) EXP (p:num))
        ((num_mod:num->num->num->bool) (p:num)) [6]
    proof
      assume 0 < (p:num) [7];
      assume 1 <= (p:num) [8];
      !(i:num).
          1 <= (i:num) /\ (i:num) <= (p:num) - 1
          ==> (num_divides:num->num->bool) (p:num)
              ((\(k:num).
                    (binom:num#num->num) ((p:num),(k:num)) *
                    (a:num) EXP (k:num) *
                    (b:num) EXP ((p:num) - (k:num)))
              (i:num)) [9]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC
  [DIVIDES_RMUL;
  DIVIDES_BINOM_PRIME;
  ARITH_RULE
    (parse_term "0 < p /\\ 1 <= i /\\ i <= p - 1 ==> 0 < i /\\ i < p")])),3,8,7;
      (num_divides:num->num->bool) (p:num)
      ((nsum:(num->bool)->(num->num)->num) (1..(p:num) - 1)
      (\(k:num).
           (binom:num#num->num) ((p:num),(k:num)) *
           (a:num) EXP (k:num) *
           (b:num) EXP ((p:num) - (k:num)))) [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_NSUM),3,8,7,9;
      ((nsum:(num->bool)->(num->num)->num) (1..(p:num) - 1)
       (\(k:num).
            (binom:num#num->num) ((p:num),(k:num)) *
            (a:num) EXP (k:num) *
            (b:num) EXP ((p:num) - (k:num))) ==
       0)
      ((num_mod:num->num->num->bool) (p:num)) [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [CONG_0]),3,8,7,10;
      (((b:num) EXP (p:num) +
        (nsum:(num->bool)->(num->num)->num) (1..(p:num) - 1)
        (\(k:num).
             (binom:num#num->num) ((p:num),(k:num)) *
             (a:num) EXP (k:num) *
             (b:num) EXP ((p:num) - (k:num)))) +
       (a:num) EXP (p:num) ==
       ((b:num) EXP (p:num) + 0) + (a:num) EXP (p:num))
      ((num_mod:num->num->num->bool) (p:num)) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (then_ (MATCH_MP_TAC CONG_ADD) (REWRITE_TAC [CONG_REFL]))),3,8,7,11;
      (((b:num) EXP (p:num) +
        (nsum:(num->bool)->(num->num)->num) (1..(p:num) - 1)
        (\(k:num).
             (binom:num#num->num) ((p:num),(k:num)) *
             (a:num) EXP (k:num) *
             (b:num) EXP ((p:num) - (k:num)))) +
       (a:num) EXP (p:num) ==
       (a:num) EXP (p:num) + (b:num) EXP (p:num))
      ((num_mod:num->num->num->bool) (p:num)) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [ARITH_RULE (parse_term "a + b = (b + 0) + a")]),3,8,7,12;
      (((binom:num#num->num) ((p:num),0) *
        (a:num) EXP 0 *
        (b:num) EXP ((p:num) - 0) +
        (nsum:(num->bool)->(num->num)->num) (1..(p:num) - 1)
        (\(k:num).
             (binom:num#num->num) ((p:num),(k:num)) *
             (a:num) EXP (k:num) *
             (b:num) EXP ((p:num) - (k:num)))) +
       (binom:num#num->num) ((p:num),(p:num)) *
       (a:num) EXP (p:num) *
       (b:num) EXP ((p:num) - (p:num)) ==
       (a:num) EXP (p:num) + (b:num) EXP (p:num))
      ((num_mod:num->num->num->bool) (p:num)) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SUB_0; SUB_REFL; EXP; binom; BINOM_REFL; MULT_CLAUSES]),3,8,7,13;
      ((nsum:(num->bool)->(num->num)->num) (0..(p:num))
       (\(k:num).
            (binom:num#num->num) ((p:num),(k:num)) *
            (a:num) EXP (k:num) *
            (b:num) EXP ((p:num) - (k:num))) ==
       (a:num) EXP (p:num) + (b:num) EXP (p:num))
      ((num_mod:num->num->num->bool) (p:num)) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [NSUM_CLAUSES_LEFT; LE_0; ARITH; NSUM_CLAUSES_RIGHT]),3,8,7,14;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),3,8,7,15;
    ((nsum:(num->bool)->(num->num)->num) (0..(p:num))
     (\(k:num).
          (binom:num#num->num) ((p:num),(k:num)) *
          (a:num) EXP (k:num) *
          (b:num) EXP ((p:num) - (k:num))) ==
     (a:num) EXP (p:num) + (b:num) EXP (p:num))
    ((num_mod:num->num->num->bool) (p:num)) [16]
      by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "1 <= p /\\ 0 < p") STRIP_ASSUME_TAC),3,5,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [BINOMIAL_THEOREM]),3,16;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let FERMAT_LITTLE = Miz3_inline.prove
 (`!p a. prime p ==> (a EXP p == a) (mod p)`,
  ("@binding:Tutorial/Number_theory.ml:67:4:FERMAT_LITTLE:0", {miz|!(p:num) (a:num).
    (prime:num->bool) (p:num)
    ==> ((a:num) EXP (p:num) == (a:num))
        ((num_mod:num->num->num->bool) (p:num)) [1]
proof
  let p be num;
  (prime:num->bool) (p:num)
  ==> (!(a:num).
           ((a:num) EXP (p:num) == (a:num))
           ((num_mod:num->num->num->bool) (p:num))) [2]
  proof
    assume (prime:num->bool) (p:num) [3];
    (0 EXP (p:num) == 0) ((num_mod:num->num->num->bool) (p:num)) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [EXP_EQ_0; CONG_REFL; PRIME_0]),3;
    !(a:num).
        ((a:num) EXP (p:num) == (a:num))
        ((num_mod:num->num->num->bool) (p:num))
        ==> ((SUC:num->num) (a:num) EXP (p:num) ==
             (SUC:num->num) (a:num))
            ((num_mod:num->num->num->bool) (p:num)) [5]
    proof
      let a be num;
      assume ((a:num) EXP (p:num) == (a:num))
             ((num_mod:num->num->num->bool) (p:num)) [6];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [ADD1; FLT_LEMMA; EXP_ONE; CONG_ADD; CONG_TRANS; CONG_REFL]),3,6;
  qed by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),3,4,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),2;
|miz}));;

let FERMAT_LITTLE_COPRIME = Miz3_inline.prove
 (`!p a. prime p /\ coprime(a,p) ==> (a EXP (p - 1) == 1) (mod p)`,
  ("@binding:Tutorial/Number_theory.ml:74:4:FERMAT_LITTLE_COPRIME:0", {miz|!(p:num) (a:num).
    (prime:num->bool) (p:num) /\
    (num_coprime:num#num->bool) ((a:num),(p:num))
    ==> ((a:num) EXP ((p:num) - 1) == 1)
        ((num_mod:num->num->num->bool) (p:num)) [1]
proof
  !(a:num) (p:num).
      (num_coprime:num#num->bool) ((a:num),(p:num))
      ==> (prime:num->bool) (p:num)
      ==> ((a:num) EXP ((p:num) - 1) == 1)
          ((num_mod:num->num->num->bool) (p:num)) [2]
  proof
    let a p be num;
    assume (num_coprime:num#num->bool) ((a:num),(p:num)) [3];
    assume (prime:num->bool) (p:num) [4];
    ((a:num) EXP (p:num) == (a:num) * 1)
    ((num_mod:num->num->num->bool) (p:num)) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [FERMAT_LITTLE; MULT_CLAUSES]),4,3;
    ((a:num) EXP (SUC:num->num) ((p:num) - 1) == (a:num) * 1)
    ((num_mod:num->num->num->bool) (p:num)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [PRIME_IMP_NZ; ARITH_RULE (parse_term "~(p = 0) ==> SUC(p - 1) = p")]),4,3,5;
    (num_coprime:num#num->bool) ((a:num),(p:num)) /\
    ((a:num) * (a:num) EXP ((p:num) - 1) == (a:num) * 1)
    ((num_mod:num->num->num->bool) (p:num)) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [GSYM (CONJUNCT2 EXP)]),4,3,6;
    ?(a':num).
        (num_coprime:num#num->bool) ((a':num),(p:num)) /\
        ((a':num) * (a:num) EXP ((p:num) - 1) == (a':num) * 1)
        ((num_mod:num->num->num->bool) (p:num)) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "a:num")),4,3,7;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC CONG_MULT_LCANCEL),4,3,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let FERMAT_LITTLE_VARIANT = Miz3_inline.prove
 (`!p a. prime p ==> (a EXP (1 + m * (p - 1)) == a) (mod p)`,
  ("@binding:Tutorial/Number_theory.ml:81:4:FERMAT_LITTLE_VARIANT:0", {miz|parameter m be num;
!(p:num) (a:num).
    (prime:num->bool) (p:num)
    ==> ((a:num) EXP (1 + (m:num) * ((p:num) - 1)) == (a:num))
        ((num_mod:num->num->num->bool) (p:num)) [1]
proof
  !(a:num) (p:num).
      (prime:num->bool) (p:num)
      ==> ((a:num) EXP (1 + (m:num) * ((p:num) - 1)) == (a:num))
          ((num_mod:num->num->num->bool) (p:num)) [2]
  proof
    let a p be num;
    assume (prime:num->bool) (p:num) [3];
    (num_divides:num->num->bool) (p:num) (a:num)
    ==> ((a:num) EXP (1 + (m:num) * ((p:num) - 1)) == (a:num))
        ((num_mod:num->num->num->bool) (p:num)) [4]
    proof
      assume (num_divides:num->num->bool) (p:num) (a:num) [5];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [CONG_TRIVIAL; ADD_AC; ADD1; DIVIDES_REXP_SUC]),3,5;
    (num_coprime:num#num->bool) ((p:num),(a:num))
    ==> ((a:num) EXP (1 + (m:num) * ((p:num) - 1)) == (a:num))
        ((num_mod:num->num->num->bool) (p:num)) [6]
    proof
      assume (num_coprime:num#num->bool) ((p:num),(a:num)) [7];
      ((a:num) EXP (m:num) EXP ((p:num) - 1) == 1)
      ((num_mod:num->num->num->bool) (p:num)) [8]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [COPRIME_SYM; COPRIME_EXP; PHI_PRIME; FERMAT_LITTLE_COPRIME]),3,7;
      ((a:num) == (a:num)) ((num_mod:num->num->num->bool) (p:num)) /\
      ((a:num) EXP ((m:num) * ((p:num) - 1)) == 1)
      ((num_mod:num->num->num->bool) (p:num)) [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM EXP_EXP; CONG_REFL]),3,7,8;
      ((a:num) * (a:num) EXP ((m:num) * ((p:num) - 1)) == (a:num) * 1)
      ((num_mod:num->num->num->bool) (p:num)) [10]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC CONG_MULT),3,7,9;
      ((a:num) EXP (1 + (m:num) * ((p:num) - 1)) == (a:num) * 1)
      ((num_mod:num->num->num->bool) (p:num)) [11]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXP_ADD; EXP_1]),3,7,10;
      ((a:num) EXP (1 + (m:num) * ((p:num) - 1)) == (a:num))
      ((num_mod:num->num->num->bool) (p:num)) [12]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [ARITH_RULE (parse_term "a = a * 1")]),3,7,11;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),3,7,12;
  qed by MIZ3_HOL_BRANCHES [""] 2 (FIRST_ASSUM
  ((o) ((o) DISJ_CASES_TAC (SPEC (parse_term "a:num")))
     (MATCH_MP PRIME_COPRIME_STRONG))),3,4,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let RSA = Miz3_inline.prove
 (`prime p /\ prime q /\ ~(p = q) /\
   (d * e == 1) (mod ((p - 1) * (q - 1))) /\
   plaintext < p * q /\ (ciphertext = (plaintext EXP e) MOD (p * q))
   ==> (plaintext = (ciphertext EXP d) MOD (p * q))`,
  ("@binding:Tutorial/Number_theory.ml:92:4:RSA:0", {miz|parameter e plaintext ciphertext d p q be num;
(prime:num->bool) (p:num) /\
(prime:num->bool) (q:num) /\
~((p:num) = (q:num)) /\
((d:num) * (e:num) == 1)
((num_mod:num->num->num->bool) (((p:num) - 1) * ((q:num) - 1))) /\
(plaintext:num) < (p:num) * (q:num) /\
(ciphertext:num) = (plaintext:num) EXP (e:num) MOD ((p:num) * (q:num))
==> (plaintext:num) =
    (ciphertext:num) EXP (d:num) MOD ((p:num) * (q:num)) [1]
proof
  (ciphertext:num) =
  (plaintext:num) EXP (e:num) MOD ((p:num) * (q:num))
  ==> (plaintext:num) < (p:num) * (q:num)
  ==> ((d:num) * (e:num) == 1)
      ((num_mod:num->num->num->bool) (((p:num) - 1) * ((q:num) - 1)))
  ==> ~((p:num) = (q:num))
  ==> (prime:num->bool) (q:num)
  ==> (prime:num->bool) (p:num)
  ==> (plaintext:num) =
      (ciphertext:num) EXP (d:num) MOD ((p:num) * (q:num)) [2]
  proof
    assume (ciphertext:num) =
           (plaintext:num) EXP (e:num) MOD ((p:num) * (q:num)) [3];
    assume (plaintext:num) < (p:num) * (q:num) [4];
    assume ((d:num) * (e:num) == 1)
           ((num_mod:num->num->num->bool)
           (((p:num) - 1) * ((q:num) - 1))) [5];
    assume ~((p:num) = (q:num)) [6];
    assume (prime:num->bool) (q:num) [7];
    assume (prime:num->bool) (p:num) [8];
    (d:num) * (e:num) = 0 /\ ((p:num) - 1) * ((q:num) - 1) = 1
    ==> ((plaintext:num) == (plaintext:num) EXP ((d:num) * (e:num)))
        ((num_mod:num->num->num->bool) ((p:num) * (q:num))) [9]
    proof
      assume (d:num) * (e:num) = 0 /\ ((p:num) - 1) * ((q:num) - 1) = 1 [10];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MULT_EQ_1; ARITH_RULE (parse_term "p - 1 = 1 <=> p = 2")]),8,7,6,4,3,10;
    (?(m:num).
         (d:num) * (e:num) =
         1 + (m:num) * ((p:num) - 1) * ((q:num) - 1))
    ==> ((plaintext:num) == (plaintext:num) EXP ((d:num) * (e:num)))
        ((num_mod:num->num->num->bool) ((p:num) * (q:num))) [11]
    proof
      assume ?(m:num).
                 (d:num) * (e:num) =
                 1 + (m:num) * ((p:num) - 1) * ((q:num) - 1) [12];
      ((plaintext:num) == (plaintext:num) EXP ((d:num) * (e:num)))
      ((num_mod:num->num->num->bool) (p:num)) /\
      ((plaintext:num) == (plaintext:num) EXP ((d:num) * (e:num)))
      ((num_mod:num->num->num->bool) (q:num)) [13]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [FERMAT_LITTLE_VARIANT; MULT_AC; CONG_SYM]),8,7,6,4,3,12;
      (num_coprime:num#num->bool) ((p:num),(q:num)) /\
      ((plaintext:num) == (plaintext:num) EXP ((d:num) * (e:num)))
      ((num_mod:num->num->num->bool) (p:num)) /\
      ((plaintext:num) == (plaintext:num) EXP ((d:num) * (e:num)))
      ((num_mod:num->num->num->bool) (q:num)) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [DISTINCT_PRIME_COPRIME]),8,7,6,4,3,12,13;
      ((plaintext:num) == (plaintext:num) EXP ((d:num) * (e:num)))
      ((num_mod:num->num->num->bool) ((p:num) * (q:num))) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONG_CHINESE),8,7,6,4,3,12,14;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ALL_TAC),8,7,6,4,3,12,15;
    ((plaintext:num) == (plaintext:num) EXP ((d:num) * (e:num)))
    ((num_mod:num->num->num->bool) ((p:num) * (q:num))) [16]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (FIRST_X_ASSUM ((o) DISJ_CASES_TAC (GEN_REWRITE_RULE I [CONG_TO_1]))),8,7,6,5,4,3,9,11;
    ((plaintext:num) == (plaintext:num) EXP ((e:num) * (d:num)))
    ((num_mod:num->num->num->bool) ((p:num) * (q:num))) [17]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [MULT_SYM]),8,7,6,5,4,3,16;
    ((plaintext:num) == (plaintext:num) EXP ((e:num) * (d:num)))
    ((num_mod:num->num->num->bool) ((p:num) * (q:num)))
    ==> (plaintext:num) =
        (plaintext:num) EXP ((e:num) * (d:num)) MOD ((p:num) * (q:num)) [18]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [CONG; MULT_EQ_0; PRIME_IMP_NZ; MOD_LT]),8,7,6,5,4,3;
    (plaintext:num) =
    (plaintext:num) EXP ((e:num) * (d:num)) MOD ((p:num) * (q:num)) [19]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "(plaintext == plaintext EXP (e * d)) (mod (p * q))") MP_TAC),8,7,6,5,4,3,17,18;
    (plaintext:num) =
    ((plaintext:num) EXP (e:num) MOD ((p:num) * (q:num))) EXP (d:num) MOD
    ((p:num) * (q:num)) [20]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [MOD_EXP_MOD; MULT_EQ_0; PRIME_IMP_NZ; EXP_EXP]),8,7,6,5,4,3,19;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,3,20;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

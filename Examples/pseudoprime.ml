(* ========================================================================= *)
(* Fermat, weak Euler and Euler-Jacobi pseudoprimes, Carmichael numbers etc. *)
(* ========================================================================= *)

needs "Library/jacobi.ml";;
needs "Examples/miller_rabin.ml";;

(* ------------------------------------------------------------------------- *)
(* A little set cardinality lemma we use repeatedly. In an explicitly group  *)
(* theoretic setting, Lagrange's theorem takes the place of this.            *)
(* ------------------------------------------------------------------------- *)

let CARD_SUBSET_HALF_LEMMA = Miz3_inline.prove_block
 (`!f s (t:A->bool) n.
        FINITE t /\ CARD t <= n /\
        s SUBSET t /\ IMAGE f s SUBSET t DIFF s /\
        (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
        ==> 2 * CARD s <= n`,
  ("@binding:Examples/pseudoprime.ml:13:4:CARD_SUBSET_HALF_LEMMA:0", {miz|proof
  let f be A->A;
  let s t be A->bool;
  let n be num;
  assume FINITE t /\
  CARD t <= n /\
  s SUBSET t /\
  IMAGE f s SUBSET t DIFF s /\
  (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y) [hyp];
  exists (f :A->A) t.
      CARD t <= n /\
      CARD (IMAGE (f :A->A) s) <= CARD (t DIFF s) /\
      CARD (t DIFF s) + CARD s = CARD t /\
      CARD (IMAGE (f :A->A) s) = CARD s [sufficient]
  proof
    CARD t <= n /\
    CARD (IMAGE f s) <= CARD (t DIFF s) /\
    CARD (t DIFF s) + CARD s = CARD t /\
    CARD (IMAGE f s) = CARD s [sufficient2]
    proof
      CARD (IMAGE f s) <= CARD (t DIFF s) /\
      CARD (t DIFF s) + CARD s = CARD t /\
      CARD (IMAGE f s) = CARD s [sufficient3]
      proof
        CARD (IMAGE f s) <= CARD (t DIFF s) [branch]
        proof
          IMAGE f s SUBSET t DIFF s /\ FINITE (t DIFF s) [sufficient4] by ASM_SIMP_TAC [FINITE_DIFF], hyp;
        qed by MATCH_MP_TAC CARD_SUBSET, sufficient4;
        CARD (t DIFF s) + CARD s = CARD t [branch2]
        proof
          FINITE t /\ (t DIFF s) INTER s = {} /\ t DIFF s UNION s = t [sufficient5] by ASM SET_TAC [], hyp;
        qed by MATCH_MP_TAC CARD_UNION_EQ, sufficient5;
        CARD (IMAGE f s) = CARD s [branch3]
        proof
          (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\ FINITE s [sufficient6] by ASM_MESON_TAC [FINITE_SUBSET], hyp;
        qed by MATCH_MP_TAC CARD_IMAGE_INJ, sufficient6;
      qed by REPEAT CONJ_TAC, hyp, branch, branch2, branch3;
    qed by ASM_REWRITE_TAC [], hyp, sufficient3;
  qed by MAP_EVERY EXISTS_TAC [`f:A->A`; `t:A->bool`], hyp, sufficient2;
qed by MATCH_MP_TAC
  (ARITH_RULE
     `!f t. CARD t <= n /\
          CARD(IMAGE f s) <= CARD(t DIFF s) /\
          CARD(t DIFF s) + CARD(s) = CARD t /\
          CARD(IMAGE (f:A->A) s) = CARD s
          ==> 2 * CARD s <= n`), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Fermat pseudoprimes and Carmichael numbers.                               *)
(* ------------------------------------------------------------------------- *)

let fermat_pseudoprime = new_definition
 `fermat_pseudoprime a n <=>
        (a EXP (n - 1) == 1) (mod n)`;;

let carmichael_number = new_definition
 `carmichael_number n <=>
     2 <= n /\ ~prime n /\ !a. coprime(a,n) ==> fermat_pseudoprime a n`;;

let CARMICHAEL_NUMBER,CARMICHAEL_NUMBER_KORSELT_ALT = ((Miz3_inline.theorem "@binding:Examples/pseudoprime.ml:44:4:CARMICHAEL_NUMBER:0" {miz|!(n:num).
    (carmichael_number:num->bool) (n:num) =
    (2 <= (n:num) /\
     ~(prime:num->bool) (n:num) /\
     (!(a:num).
          ((a:num) EXP (n:num) == (a:num))
          ((num_mod:num->num->num->bool) (n:num)))) [1]
proof
  !(n:num).
      (2 <= (n:num) /\
       ~(prime:num->bool) (n:num) /\
       (!(a:num).
            (num_coprime:num#num->bool) ((a:num),(n:num))
            ==> ((a:num) EXP ((n:num) - 1) == 1)
                ((num_mod:num->num->num->bool) (n:num)))) =
      (2 <= (n:num) /\
       ~(prime:num->bool) (n:num) /\
       (!(a:num).
            ((a:num) EXP (n:num) == (a:num))
            ((num_mod:num->num->num->bool) (n:num)))) /\
      (2 <= (n:num) /\
       ~(prime:num->bool) (n:num) /\
       (!(a:num).
            (num_coprime:num#num->bool) ((a:num),(n:num))
            ==> ((a:num) EXP ((n:num) - 1) == 1)
                ((num_mod:num->num->num->bool) (n:num)))) =
      (2 <= (n:num) /\
       ~(prime:num->bool) (n:num) /\
       (ODD:num->bool) (n:num) /\
       (!(p:num).
            (prime:num->bool) (p:num) /\
            (num_divides:num->num->bool) (p:num) (n:num)
            ==> ~(num_divides:num->num->bool) ((p:num) EXP 2) (n:num) /\
                (num_divides:num->num->bool) ((p:num) - 1)
                ((n:num) - 1))) [2]
  proof
    let n be num;
    (n:num) = 0
    ==> (2 <= (n:num) /\
         ~(prime:num->bool) (n:num) /\
         (!(a:num).
              (num_coprime:num#num->bool) ((a:num),(n:num))
              ==> ((a:num) EXP ((n:num) - 1) == 1)
                  ((num_mod:num->num->num->bool) (n:num)))) =
        (2 <= (n:num) /\
         ~(prime:num->bool) (n:num) /\
         (!(a:num).
              ((a:num) EXP (n:num) == (a:num))
              ((num_mod:num->num->num->bool) (n:num)))) /\
        (2 <= (n:num) /\
         ~(prime:num->bool) (n:num) /\
         (!(a:num).
              (num_coprime:num#num->bool) ((a:num),(n:num))
              ==> ((a:num) EXP ((n:num) - 1) == 1)
                  ((num_mod:num->num->num->bool) (n:num)))) =
        (2 <= (n:num) /\
         ~(prime:num->bool) (n:num) /\
         (ODD:num->bool) (n:num) /\
         (!(p:num).
              (prime:num->bool) (p:num) /\
              (num_divides:num->num->bool) (p:num) (n:num)
              ==> ~(num_divides:num->num->bool) ((p:num) EXP 2) (n:num) /\
                  (num_divides:num->num->bool) ((p:num) - 1)
                  ((n:num) - 1))) [3]
    proof
      assume (n:num) = 0 [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ARITH]),4;
    ~((n:num) = 0)
    ==> (2 <= (n:num) /\
         ~(prime:num->bool) (n:num) /\
         (!(a:num).
              (num_coprime:num#num->bool) ((a:num),(n:num))
              ==> ((a:num) EXP ((n:num) - 1) == 1)
                  ((num_mod:num->num->num->bool) (n:num)))) =
        (2 <= (n:num) /\
         ~(prime:num->bool) (n:num) /\
         (!(a:num).
              ((a:num) EXP (n:num) == (a:num))
              ((num_mod:num->num->num->bool) (n:num)))) /\
        (2 <= (n:num) /\
         ~(prime:num->bool) (n:num) /\
         (!(a:num).
              (num_coprime:num#num->bool) ((a:num),(n:num))
              ==> ((a:num) EXP ((n:num) - 1) == 1)
                  ((num_mod:num->num->num->bool) (n:num)))) =
        (2 <= (n:num) /\
         ~(prime:num->bool) (n:num) /\
         (ODD:num->bool) (n:num) /\
         (!(p:num).
              (prime:num->bool) (p:num) /\
              (num_divides:num->num->bool) (p:num) (n:num)
              ==> ~(num_divides:num->num->bool) ((p:num) EXP 2) (n:num) /\
                  (num_divides:num->num->bool) ((p:num) - 1)
                  ((n:num) - 1))) [5]
    proof
      assume ~((n:num) = 0) [6];
      (!(a:num).
           ((a:num) EXP (n:num) == (a:num))
           ((num_mod:num->num->num->bool) (n:num)))
      ==> ~(prime:num->bool) (n:num)
      ==> 2 <= (n:num)
      ==> 2 <= (n:num) /\
          ~(prime:num->bool) (n:num) /\
          (!(a:num).
               (num_coprime:num#num->bool) ((a:num),(n:num))
               ==> ((a:num) EXP ((n:num) - 1) == 1)
                   ((num_mod:num->num->num->bool) (n:num))) [7]
      proof
        assume !(a:num).
                   ((a:num) EXP (n:num) == (a:num))
                   ((num_mod:num->num->num->bool) (n:num)) [8];
        assume ~(prime:num->bool) (n:num) [9];
        assume 2 <= (n:num) [10];
        !(a:num).
            (num_coprime:num#num->bool) ((a:num),(n:num))
            ==> ((a:num) EXP ((n:num) - 1) == 1)
                ((num_mod:num->num->num->bool) (n:num)) [11]
        proof
          let a be num;
          ((a:num) * (a:num) EXP ((n:num) - 1) == (a:num))
          ((num_mod:num->num->num->bool) (n:num)) [12]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC
  [GSYM (CONJUNCT2 EXP); ARITH_RULE (parse_term "2 <= n ==> SUC(n - 1) = n")]),6,10,9,8;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (NUMBER_RULE
     (parse_term "(a * x == a) (mod n) ==> coprime(a,n) ==> (x == 1) (mod n)"))),6,10,9,8,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,10,9,8,11;
      2 <= (n:num) /\
      ~(prime:num->bool) (n:num) /\
      (!(a:num).
           ((a:num) EXP (n:num) == (a:num))
           ((num_mod:num->num->num->bool) (n:num)))
      ==> 2 <= (n:num) /\
          ~(prime:num->bool) (n:num) /\
          (!(a:num).
               (num_coprime:num#num->bool) ((a:num),(n:num))
               ==> ((a:num) EXP ((n:num) - 1) == 1)
                   ((num_mod:num->num->num->bool) (n:num))) [13]
        by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),6,7;
      (!(a:num).
           (num_coprime:num#num->bool) ((a:num),(n:num))
           ==> ((a:num) EXP ((n:num) - 1) == 1)
               ((num_mod:num->num->num->bool) (n:num)))
      ==> ~(prime:num->bool) (n:num)
      ==> 2 <= (n:num)
      ==> 2 <= (n:num) /\
          ~(prime:num->bool) (n:num) /\
          (ODD:num->bool) (n:num) /\
          (!(p:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n:num)
               ==> ~(num_divides:num->num->bool) ((p:num) EXP 2)
                    (n:num) /\
                   (num_divides:num->num->bool) ((p:num) - 1)
                   ((n:num) - 1)) [14]
      proof
        assume !(a:num).
                   (num_coprime:num#num->bool) ((a:num),(n:num))
                   ==> ((a:num) EXP ((n:num) - 1) == 1)
                       ((num_mod:num->num->num->bool) (n:num)) [15];
        assume ~(prime:num->bool) (n:num) [16];
        assume 2 <= (n:num) [17];
        (EVEN:num->bool) (n:num) ==> (F:bool) [18]
        proof
          assume (EVEN:num->bool) (n:num) [19];
          (num_coprime:num#num->bool) ((n:num) - 1,(n:num)) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC COPRIME_MINUS1),6,17,16,19,6;
          ?(m:num).
              ((n:num) - 1) EXP (n:num) =
              ((n:num) - 1) EXP (2 * (m:num)) [21]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [EVEN_EXISTS]),6,17,16,19;
          !(m:num).
              ~(((n:num) - 1) EXP (2 * (m:num)) == (n:num) - 1)
               ((num_mod:num->num->num->bool) (n:num)) [22]
          proof
            let m be num;
            1 <= (n:num) - 1 [23]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_ARITH_TAC),6,17,16,19;
            (n:num) = 2
            ==> 1 <= (n:num) /\ (n:num) <= (n:num) - 1 - 1 \/
                (n:num) - 1 - 1 = 0
            ==> (F:bool) [24]
            proof
              assume (n:num) = 2 [25];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_2]),6,17,16,19,25;
            ~((n:num) = 2)
            ==> 1 <= (n:num) /\ (n:num) <= (n:num) - 1 - 1 \/
                (n:num) - 1 - 1 = 0
            ==> (F:bool) [26]
            proof
              assume ~((n:num) = 2) [27];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_ARITH_TAC),6,17,16,19,27;
            1 <= (n:num) /\ (n:num) <= (n:num) - 1 - 1 \/
            (n:num) - 1 - 1 = 0
            ==> (F:bool) [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "n = 2")),6,17,16,19,24,26;
            ~(num_divides:num->num->bool) (n:num) ((n:num) - 1 - 1) [29]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP DIVIDES_LE_STRONG))),6,17,16,19,28;
            1 <= (n:num) - 1 /\
            ~(num_divides:num->num->bool) (n:num) ((n:num) - 1 - 1) [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),6,17,16,19,23,29;
            ((1 == 1) ((num_mod:num->num->num->bool) (n:num))
             ==> 1 <= (n:num) - 1
             ==> 1 <= 1
             ==> ((n:num) - 1 - 1 == 1 - 1)
                 ((num_mod:num->num->num->bool) (n:num)))
            ==> (F:bool) [31]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [CONG_REFL; LE_REFL; CONG_0_DIVIDES; SUB_REFL; NOT_IMP]),6,17,16,19,30;
            (!(y:num) (y':num).
                 ((y:num) == (y':num))
                 ((num_mod:num->num->num->bool) (n:num))
                 ==> (y:num) <= (n:num) - 1
                 ==> (y':num) <= 1
                 ==> ((n:num) - 1 - (y:num) == 1 - (y':num))
                     ((num_mod:num->num->num->bool) (n:num)))
            ==> (F:bool) [32]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPECL [parse_term "1"; parse_term "1"]))),6,17,16,19,31;
            ~((n:num) - 1 == 1) ((num_mod:num->num->num->bool) (n:num)) [33]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ] CONG_SUB)))),6,17,16,19,32;
            (((n:num) - 1) EXP 2 EXP (m:num) == 1)
            ((num_mod:num->num->num->bool) (n:num)) /\
            ~((n:num) - 1 == 1) ((num_mod:num->num->num->bool) (n:num)) [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [CONG_EXP_1; CONG_MINUS1_SQUARED]),6,17,16,19,33;
            ~(((n:num) - 1) EXP 2 EXP (m:num) == (n:num) - 1)
             ((num_mod:num->num->num->bool) (n:num)) [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (MESON [CONG_TRANS; CONG_SYM]
     (parse_term
        "(x == 1) (mod n) /\\ ~(y == 1) (mod n) ==> ~(x == y) (mod n)"))),6,17,16,19,34;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM EXP_EXP]),6,17,16,19,35;
          ~(((n:num) - 1) EXP (n:num) == (n:num) - 1)
           ((num_mod:num->num->num->bool) (n:num)) [36] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?m. (n - 1) EXP n = (n - 1) EXP (2 * m)")
  (X_CHOOSE_THEN (parse_term "m:num") SUBST1_TAC)),6,17,16,19,21,22;
          (((n:num) - 1) * ((n:num) - 1) EXP ((n:num) - 1) ==
           (n:num) - 1)
          ((num_mod:num->num->num->bool) (n:num))
          ==> (F:bool) [37]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [GSYM (CONJUNCT2 EXP); ARITH_RULE (parse_term "2 <= n ==> SUC(n - 1) = n")]),6,17,16,19,36;
          ~(((n:num) - 1) EXP ((n:num) - 1) == 1)
           ((num_mod:num->num->num->bool) (n:num)) [38]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP
        (NUMBER_RULE
           (parse_term
              "(a EXP k == 1) (mod n) ==> (a * a EXP k == a) (mod n)"))))),6,17,16,19,37;
          (((n:num) - 1) EXP ((n:num) - 1) == 1)
          ((num_mod:num->num->num->bool) (n:num))
          ==> (F:bool) [39]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [fermat_pseudoprime]),6,17,16,19,38;
          ((num_coprime:num#num->bool) ((n:num) - 1,(n:num))
           ==> (((n:num) - 1) EXP ((n:num) - 1) == 1)
               ((num_mod:num->num->num->bool) (n:num)))
          ==> (F:bool) [40]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ANTS_TAC),6,17,16,19,20,39;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "n - 1")))),6,17,16,15,19,40;
        ~(EVEN:num->bool) (n:num) [41]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,17,16,15,18;
        (ODD:num->bool) (n:num) [42]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM NOT_EVEN]),6,17,16,15,41;
        (ODD:num->bool) (n:num)
        ==> (!(p:num).
                 (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) (p:num) (n:num)
                 ==> ~(num_divides:num->num->bool) ((p:num) EXP 2)
                      (n:num) /\
                     (num_divides:num->num->bool) ((p:num) - 1)
                     ((n:num) - 1)) [43]
        proof
          assume (ODD:num->bool) (n:num) [44];
          !(p:num).
              (prime:num->bool) (p:num) /\
              (num_divides:num->num->bool) (p:num) (n:num)
              ==> ~(num_divides:num->num->bool) ((p:num) EXP 2) (n:num) /\
                  (num_divides:num->num->bool) ((p:num) - 1)
                  ((n:num) - 1) [45]
          proof
            let p be num;
            (num_divides:num->num->bool) (p:num) (n:num)
            ==> (prime:num->bool) (p:num)
            ==> ~(num_divides:num->num->bool) ((p:num) EXP 2) (n:num) /\
                (num_divides:num->num->bool) ((p:num) - 1)
                ((n:num) - 1) [46]
            proof
              assume (num_divides:num->num->bool) (p:num) (n:num) [47];
              assume (prime:num->bool) (p:num) [48];
              (ODD:num->bool) (p:num)
              ==> ~(num_divides:num->num->bool) ((p:num) EXP 2) (n:num) /\
                  (num_divides:num->num->bool) ((p:num) - 1)
                  ((n:num) - 1) [49]
              proof
                assume (ODD:num->bool) (p:num) [50];
                (p:num) = 0
                ==> ~(num_divides:num->num->bool) ((p:num) EXP 2)
                     (n:num) /\
                    (num_divides:num->num->bool) ((p:num) - 1)
                    ((n:num) - 1) [51]
                proof
                  assume (p:num) = 0 [52];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_0]),6,17,16,15,44,48,47,50,52;
                ~((p:num) = 0)
                ==> ~(num_divides:num->num->bool) ((p:num) EXP 2)
                     (n:num) /\
                    (num_divides:num->num->bool) ((p:num) - 1)
                    ((n:num) - 1) [53]
                proof
                  assume ~((p:num) = 0) [54];
                  (p:num) = 1
                  ==> ~(num_divides:num->num->bool) ((p:num) EXP 2)
                       (n:num) /\
                      (num_divides:num->num->bool) ((p:num) - 1)
                      ((n:num) - 1) [55]
                  proof
                    assume (p:num) = 1 [56];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_1]),6,17,16,15,44,48,47,50,54,56;
                  ~((p:num) = 1)
                  ==> ~(num_divides:num->num->bool) ((p:num) EXP 2)
                       (n:num) /\
                      (num_divides:num->num->bool) ((p:num) - 1)
                      ((n:num) - 1) [57]
                  proof
                    assume ~((p:num) = 1) [58];
                    !(m:num).
                        (p:num) EXP
                        (index:num->num->num) (p:num) (n:num) *
                        (m:num) =
                        (n:num) /\
                        (num_coprime:num#num->bool) ((p:num),(m:num))
                        ==> ~(num_divides:num->num->bool)
                             ((p:num) EXP 2)
                             (n:num) /\
                            (num_divides:num->num->bool) ((p:num) - 1)
                            ((n:num) - 1) [59]
                    proof
                      let m be num;
                      !(k:num).
                          (index:num->num->num) (p:num) (n:num) =
                          (k:num)
                          ==> (p:num) EXP (k:num) * (m:num) = (n:num) /\
                              (num_coprime:num#num->bool)
                              ((p:num),(m:num))
                          ==> ~(num_divides:num->num->bool)
                               ((p:num) EXP 2)
                               (n:num) /\
                              (num_divides:num->num->bool)
                              ((p:num) - 1)
                              ((n:num) - 1) [60]
                      proof
                        let k be num;
                        assume (index:num->num->num) (p:num) (n:num) =
                               (k:num) [61];
                        (num_coprime:num#num->bool) ((p:num),(m:num))
                        ==> (p:num) EXP (k:num) * (m:num) = (n:num)
                        ==> ~(num_divides:num->num->bool)
                             ((p:num) EXP 2)
                             (n:num) /\
                            (num_divides:num->num->bool) ((p:num) - 1)
                            ((n:num) - 1) [62]
                        proof
                          assume (num_coprime:num#num->bool)
                                 ((p:num),(m:num)) [63];
                          assume (p:num) EXP (k:num) * (m:num) =
                                 (n:num) [64];
                          ~((n:num) = 0 \/
                            (p:num) = 1 \/
                            ~(num_divides:num->num->bool) (p:num)
                             (n:num)) [65]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,17,16,15,44,48,47,50,54,58,61,64,63;
                          ~((index:num->num->num) (p:num) (n:num) = 0) [66]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INDEX_EQ_0]),6,17,16,15,44,48,47,50,54,58,61,64,63,65;
                          ~((k:num) = 0) [67]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "k"),6,17,16,15,44,48,47,50,54,58,61,64,63,66;
                          ~((k:num) = 0)
                          ==> ~(num_divides:num->num->bool)
                               ((p:num) EXP 2)
                               (n:num) /\
                              (num_divides:num->num->bool)
                              ((p:num) - 1)
                              ((n:num) - 1) [68]
                          proof
                            assume ~((k:num) = 0) [69];
                            (p:num) EXP (k:num) = 0 \/
                            (p:num) EXP (k:num) = 2 \/
                            (p:num) EXP (k:num) = 4 \/
                            (?(p':num) (k':num).
                                 (prime:num->bool) (p':num) /\
                                 3 <= (p':num) /\
                                 ((p:num) EXP (k:num) =
                                  (p':num) EXP (k':num) \/
                                  (p:num) EXP (k:num) =
                                  2 * (p':num) EXP (k':num))) [70]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ODD_PRIME]),6,17,16,15,44,48,47,50,54,58,61,64,63,69;
                            !(g:num).
                                (order:num->num->num)
                                ((p:num) EXP (k:num))
                                (g:num) =
                                (phi:num->num) ((p:num) EXP (k:num))
                                ==> ~(num_divides:num->num->bool)
                                     ((p:num) EXP 2)
                                     (n:num) /\
                                    (num_divides:num->num->bool)
                                    ((p:num) - 1)
                                    ((n:num) - 1) [71]
                            proof
                              let g be num;
                              assume (order:num->num->num)
                                     ((p:num) EXP (k:num))
                                     (g:num) =
                                     (phi:num->num)
                                     ((p:num) EXP (k:num)) [72];
                              (num_coprime:num#num->bool)
                              ((p:num),(g:num))
                              ==> ~(num_divides:num->num->bool)
                                   ((p:num) EXP 2)
                                   (n:num) /\
                                  (num_divides:num->num->bool)
                                  ((p:num) - 1)
                                  ((n:num) - 1) [73]
                              proof
                                assume (num_coprime:num#num->bool)
                                       ((p:num),(g:num)) [74];
                                !(t:num).
                                    ((t:num) == (g:num))
                                    ((num_mod:num->num->num->bool)
                                    ((p:num) EXP (k:num))) /\
                                    ((t:num) == 1)
                                    ((num_mod:num->num->num->bool)
                                    (m:num))
                                    ==> ~(num_divides:num->num->bool)
                                         ((p:num) EXP 2)
                                         (n:num) /\
                                        (num_divides:num->num->bool)
                                        ((p:num) - 1)
                                        ((n:num) - 1) [75]
                                proof
                                  let t be num;
                                  ((t:num) == 1)
                                  ((num_mod:num->num->num->bool)
                                  (m:num))
                                  ==> ((t:num) == (g:num))
                                      ((num_mod:num->num->num->bool)
                                      ((p:num) EXP (k:num)))
                                  ==> ~(num_divides:num->num->bool)
                                       ((p:num) EXP 2)
                                       (n:num) /\
                                      (num_divides:num->num->bool)
                                      ((p:num) - 1)
                                      ((n:num) - 1) [76]
                                  proof
                                    assume ((t:num) == 1)
                                           ((num_mod:num->num->num->bool)
                                           (m:num)) [77];
                                    assume ((t:num) == (g:num))
                                           ((num_mod:num->num->num->bool)
                                           ((p:num) EXP (k:num))) [78];
                                    (num_coprime:num#num->bool)
                                    ((p:num),(t:num))
                                    ==> (num_coprime:num#num->bool)
                                        ((t:num),(p:num)) [79]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [COPRIME_SYM]),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,77;
                                    (num_coprime:num#num->bool)
                                    ((p:num) EXP (k:num),(t:num)) =
                                    (num_coprime:num#num->bool)
                                    ((p:num) EXP (k:num),(g:num))
                                    ==> (num_coprime:num#num->bool)
                                        ((t:num),(p:num)) [80]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [COPRIME_LEXP]),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,77,79;
                                    ((t:num) == (g:num))
                                    ((num_mod:num->num->num->bool)
                                    ((p:num) EXP (k:num)))
                                    ==> (num_coprime:num#num->bool)
                                        ((t:num),(p:num)) [81]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP CONG_COPRIME))),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,77,80;
                                    (num_coprime:num#num->bool)
                                    ((t:num),(p:num)) [82]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(t == g) (mod (p EXP k))")),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,81;
                                    (num_coprime:num#num->bool)
                                    ((t:num),(p:num)) \/
                                    (k:num) = 0 [83]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ1_TAC),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,82;
                                    (num_coprime:num#num->bool)
                                    ((t:num),(m:num)) [84]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [NUMBER_RULE (parse_term "(t == 1) (mod m) ==> coprime(t,m)")]),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77;
                                    ((num_coprime:num#num->bool)
                                     ((t:num),(p:num)) \/
                                     (k:num) = 0) /\
                                    (num_coprime:num#num->bool)
                                    ((t:num),(m:num)) [85]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,83,84;
                                    (num_coprime:num#num->bool)
                                    ((t:num),
                                     (p:num) EXP (k:num) * (m:num)) [86]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COPRIME_RMUL; COPRIME_REXP]),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,85;
                                    (order:num->num->num)
                                    ((p:num) EXP (k:num))
                                    (t:num) =
                                    (order:num->num->num)
                                    ((p:num) EXP (k:num))
                                    (g:num) [87]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ORDER_CONG]),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77;
                                    (k:num) - 1 = 0 ==> ~(2 <= (k:num)) [88]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77;
                                    ((k:num) - 1 <= (k:num)
                                     ==> (k:num) - 1 = 0)
                                    ==> ~(num_divides:num->num->bool)
                                         ((p:num) EXP 2)
                                         (n:num) [89]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [PRIMEPOW_DIVIDES_INDEX; ARITH_RULE (parse_term "k - 1 <= k")]),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,88;
                                    ((num_divides:num->num->bool)
                                     ((p:num) EXP ((k:num) - 1))
                                     ((p:num) EXP (k:num))
                                     ==> (p:num) EXP ((k:num) - 1) = 1)
                                    ==> ~(num_divides:num->num->bool)
                                         ((p:num) EXP 2)
                                         ((p:num) EXP (k:num) *
                                          (m:num)) [90]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [DIVIDES_EXP_LE; PRIME_GE_2; EXP_EQ_1]),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,89;
                                    ((p:num) EXP (k:num) * (m:num) ==
                                     1)
                                    ((num_mod:num->num->num->bool)
                                    ((p:num) EXP ((k:num) - 1)))
                                    ==> ~(num_divides:num->num->bool)
                                         ((p:num) EXP 2)
                                         ((p:num) EXP (k:num) *
                                          (m:num)) [91]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP
        (NUMBER_RULE
           (parse_term "(p * m == 1) (mod q) ==> q divides p ==> q = 1"))))),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,90;
                                    ((n:num) == 1)
                                    ((num_mod:num->num->num->bool)
                                    ((p:num) EXP ((k:num) - 1)))
                                    ==> ~(num_divides:num->num->bool)
                                         ((p:num) EXP 2)
                                         (n:num) [92]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "n"),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,91;
                                    ((n:num) == 1)
                                    ((num_mod:num->num->num->bool)
                                    ((p:num) EXP ((k:num) - 1))) =
                                    (num_divides:num->num->bool)
                                    ((p:num) EXP ((k:num) - 1))
                                    ((n:num) - 1)
                                    ==> (num_divides:num->num->bool)
                                        ((p:num) EXP ((k:num) - 1))
                                        ((n:num) - 1)
                                    ==> ~(num_divides:num->num->bool)
                                         ((p:num) EXP 2)
                                         (n:num) [93]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,92;
                                    ((n:num) == 1)
                                    ((num_mod:num->num->num->bool)
                                    ((p:num) EXP ((k:num) - 1))) =
                                    (((n:num) = 0
                                      ==> (p:num) EXP ((k:num) - 1) = 1) /\
                                     (num_divides:num->num->bool)
                                     ((p:num) EXP ((k:num) - 1))
                                     ((n:num) - 1))
                                    ==> (num_divides:num->num->bool)
                                        ((p:num) EXP ((k:num) - 1))
                                        ((n:num) - 1)
                                    ==> ~(num_divides:num->num->bool)
                                         ((p:num) EXP 2)
                                         (n:num) [94]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,93;
                                    (num_divides:num->num->bool)
                                    ((p:num) EXP ((k:num) - 1))
                                    ((n:num) - 1)
                                    ==> ~(num_divides:num->num->bool)
                                         ((p:num) EXP 2)
                                         (n:num) [95]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "p EXP (k - 1)"; parse_term "n:num"] CONG_1_DIVIDES_EQ)),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,94;
                                    ((num_divides:num->num->bool)
                                     ((p:num) EXP ((k:num) - 1))
                                     ((n:num) - 1)
                                     ==> ~(num_divides:num->num->bool)
                                          ((p:num) EXP 2)
                                          (n:num)) /\
                                    ((num_divides:num->num->bool)
                                     ((p:num) - 1)
                                     ((n:num) - 1)
                                     ==> (num_divides:num->num->bool)
                                         ((p:num) - 1)
                                         ((n:num) - 1)) [96]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,95;
                                    (num_divides:num->num->bool)
                                    ((p:num) EXP ((k:num) - 1))
                                    ((n:num) - 1) /\
                                    (num_divides:num->num->bool)
                                    ((p:num) - 1)
                                    ((n:num) - 1)
                                    ==> ~(num_divides:num->num->bool)
                                         ((p:num) EXP 2)
                                         (n:num) /\
                                        (num_divides:num->num->bool)
                                        ((p:num) - 1)
                                        ((n:num) - 1) [97]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_AND),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,96;
                                    (num_divides:num->num->bool)
                                    ((p:num) EXP ((k:num) - 1) *
                                     ((p:num) - 1))
                                    ((n:num) - 1)
                                    ==> ~(num_divides:num->num->bool)
                                         ((p:num) EXP 2)
                                         (n:num) /\
                                        (num_divides:num->num->bool)
                                        ((p:num) - 1)
                                        ((n:num) - 1) [98]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP
        (NUMBER_RULE
           (parse_term
              "(a:num) * b divides c ==> a divides c /\\ b divides c"))))),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,97;
                                    (num_divides:num->num->bool)
                                    ((phi:num->num)
                                    ((p:num) EXP (k:num)))
                                    ((n:num) - 1)
                                    ==> ~(num_divides:num->num->bool)
                                         ((p:num) EXP 2)
                                         (n:num) /\
                                        (num_divides:num->num->bool)
                                        ((p:num) - 1)
                                        ((n:num) - 1) [99]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [PHI_PRIMEPOW_ALT]),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,98;
                                    (num_divides:num->num->bool)
                                    ((order:num->num->num)
                                     ((p:num) EXP (k:num))
                                    (g:num))
                                    ((n:num) - 1)
                                    ==> ~(num_divides:num->num->bool)
                                         ((p:num) EXP 2)
                                         (n:num) /\
                                        (num_divides:num->num->bool)
                                        ((p:num) - 1)
                                        ((n:num) - 1) [100]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,99;
                                    (num_divides:num->num->bool)
                                    ((order:num->num->num)
                                     ((p:num) EXP (k:num))
                                    (t:num))
                                    ((n:num) - 1)
                                    ==> ~(num_divides:num->num->bool)
                                         ((p:num) EXP 2)
                                         (n:num) /\
                                        (num_divides:num->num->bool)
                                        ((p:num) - 1)
                                        ((n:num) - 1) [101]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "order (p EXP k) t = order (p EXP k) g") SUBST1_TAC),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,87,100;
                                    ((t:num) EXP
                                     ((p:num) EXP (k:num) * (m:num) -
                                      1) ==
                                     1)
                                    ((num_mod:num->num->num->bool)
                                    ((p:num) EXP (k:num)))
                                    ==> ~(num_divides:num->num->bool)
                                         ((p:num) EXP 2)
                                         ((p:num) EXP (k:num) *
                                          (m:num)) /\
                                        (num_divides:num->num->bool)
                                        ((p:num) - 1)
                                        ((p:num) EXP (k:num) * (m:num) -
                                         1) [102]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ORDER_DIVIDES]),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,101;
                                    ((t:num) EXP
                                     ((p:num) EXP (k:num) * (m:num) -
                                      1) ==
                                     1)
                                    ((num_mod:num->num->num->bool)
                                    ((p:num) EXP (k:num) * (m:num)))
                                    ==> ~(num_divides:num->num->bool)
                                         ((p:num) EXP 2)
                                         ((p:num) EXP (k:num) *
                                          (m:num)) /\
                                        (num_divides:num->num->bool)
                                        ((p:num) - 1)
                                        ((p:num) EXP (k:num) * (m:num) -
                                         1) [103]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP
        (NUMBER_RULE
           (parse_term "(a == 1) (mod (n * m)) ==> (a == 1) (mod n)"))))),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,102;
                                    ((num_coprime:num#num->bool)
                                     ((t:num),
                                      (p:num) EXP (k:num) * (m:num))
                                     ==> ((t:num) EXP
                                          ((p:num) EXP (k:num) *
                                           (m:num) -
                                           1) ==
                                          1)
                                         ((num_mod:num->num->num->bool)
                                         ((p:num) EXP (k:num) *
                                          (m:num))))
                                    ==> ~(num_divides:num->num->bool)
                                         ((p:num) EXP 2)
                                         ((p:num) EXP (k:num) *
                                          (m:num)) /\
                                        (num_divides:num->num->bool)
                                        ((p:num) - 1)
                                        ((p:num) EXP (k:num) * (m:num) -
                                         1) [104]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,86,103;
                                    ((num_coprime:num#num->bool)
                                     ((t:num),(n:num))
                                     ==> ((t:num) EXP ((n:num) - 1) ==
                                          1)
                                         ((num_mod:num->num->num->bool)
                                         (n:num)))
                                    ==> ~(num_divides:num->num->bool)
                                         ((p:num) EXP 2)
                                         (n:num) /\
                                        (num_divides:num->num->bool)
                                        ((p:num) - 1)
                                        ((n:num) - 1) [105]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "n"),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,104;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "t:num")))),6,17,16,15,44,48,47,50,54,58,61,64,63,69,72,74,78,77,105;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,17,16,15,44,48,47,50,54,58,61,64,63,69,72,74,76;
                                !(x:num).
                                    ((x:num) == (g:num))
                                    ((num_mod:num->num->num->bool)
                                    ((p:num) EXP (k:num))) /\
                                    ((x:num) == 1)
                                    ((num_mod:num->num->num->bool)
                                    (m:num))
                                    ==> ~(num_divides:num->num->bool)
                                         ((p:num) EXP 2)
                                         (n:num) /\
                                        (num_divides:num->num->bool)
                                        ((p:num) - 1)
                                        ((n:num) - 1) [106]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "t:num")),6,17,16,15,44,48,47,50,54,58,61,64,63,69,72,74,75;
                                ((num_coprime:num#num->bool)
                                 ((p:num) EXP (k:num),(m:num))
                                 ==> (?(x:num).
                                          ((x:num) == (g:num))
                                          ((num_mod:num->num->num->bool)
                                          ((p:num) EXP (k:num))) /\
                                          ((x:num) == 1)
                                          ((num_mod:num->num->num->bool)
                                          (m:num))))
                                ==> ~(num_divides:num->num->bool)
                                     ((p:num) EXP 2)
                                     (n:num) /\
                                    (num_divides:num->num->bool)
                                    ((p:num) - 1)
                                    ((n:num) - 1) [107]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [COPRIME_LEXP; LEFT_IMP_EXISTS_THM]),6,17,16,15,44,48,47,50,54,58,61,64,63,69,72,74,106;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "p EXP k";
     parse_term "m:num";
     parse_term "g:num";
     parse_term "1"] CHINESE_REMAINDER_USUAL)),6,17,16,15,44,48,47,50,54,58,61,64,63,69,72,74,107;
                              (p:num) = 0 /\ ~((k:num) = 0) \/
                              (num_coprime:num#num->bool)
                              ((p:num),(g:num)) \/
                              (k:num) = 0
                              ==> ~(num_divides:num->num->bool)
                                   ((p:num) EXP 2)
                                   (n:num) /\
                                  (num_divides:num->num->bool)
                                  ((p:num) - 1)
                                  ((n:num) - 1) [108]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,17,16,15,44,48,47,50,54,58,61,64,63,69,72,73;
                              (p:num) EXP (k:num) = 0 \/
                              (num_coprime:num#num->bool)
                              ((p:num) EXP (k:num),(g:num))
                              ==> ~(num_divides:num->num->bool)
                                   ((p:num) EXP 2)
                                   (n:num) /\
                                  (num_divides:num->num->bool)
                                  ((p:num) - 1)
                                  ((n:num) - 1) [109]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXP_EQ_0; COPRIME_LEXP; ARITH_EQ]),6,17,16,15,44,48,47,50,54,58,61,64,63,69,72,108;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP PRIMITIVE_ROOT_IMP_COPRIME))),6,17,16,15,44,48,47,50,54,58,61,64,63,69,72,109;
                            (?(x:num).
                                 (order:num->num->num)
                                 ((p:num) EXP (k:num))
                                 (x:num) =
                                 (phi:num->num) ((p:num) EXP (k:num)))
                            ==> ~(num_divides:num->num->bool)
                                 ((p:num) EXP 2)
                                 (n:num) /\
                                (num_divides:num->num->bool)
                                ((p:num) - 1)
                                ((n:num) - 1) [110]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "g:num"))),6,17,16,15,44,48,47,50,54,58,61,64,63,69,71;
                            ((p:num) EXP (k:num) = 0 \/
                             (p:num) EXP (k:num) = 2 \/
                             (p:num) EXP (k:num) = 4 \/
                             (?(p':num) (k':num).
                                  (prime:num->bool) (p':num) /\
                                  3 <= (p':num) /\
                                  ((p:num) EXP (k:num) =
                                   (p':num) EXP (k':num) \/
                                   (p:num) EXP (k:num) =
                                   2 * (p':num) EXP (k':num)))
                             ==> (?(x:num).
                                      (order:num->num->num)
                                      ((p:num) EXP (k:num))
                                      (x:num) =
                                      (phi:num->num)
                                      ((p:num) EXP (k:num))))
                            ==> ~(num_divides:num->num->bool)
                                 ((p:num) EXP 2)
                                 (n:num) /\
                                (num_divides:num->num->bool)
                                ((p:num) - 1)
                                ((n:num) - 1) [111]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),6,17,16,15,44,48,47,50,54,58,61,64,63,69,70,110;
                            ~(num_divides:num->num->bool)
                             ((p:num) EXP 2)
                             (n:num) /\
                            (num_divides:num->num->bool) ((p:num) - 1)
                            ((n:num) - 1) [112]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (snd (EQ_IMP_RULE (SPEC (parse_term "p EXP k") PRIMITIVE_ROOT_EXISTS)))),6,17,16,15,44,48,47,50,54,58,61,64,63,69,111;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),6,17,16,15,44,48,47,50,54,58,61,64,63,69,112;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(k = 0)") ASSUME_TAC),6,17,16,15,44,48,47,50,54,58,61,64,63,67,68;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,17,16,15,44,48,47,50,54,58,61,62;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "k = index p n")),6,17,16,15,44,48,47,50,54,58,60;
                    ((prime:num->bool) (p:num)
                     ==> (?(m:num).
                              (p:num) EXP
                              (index:num->num->num) (p:num) (n:num) *
                              (m:num) =
                              (n:num) /\
                              ((n:num) = 0 \/
                               (num_coprime:num#num->bool)
                               ((p:num),(m:num)))))
                    ==> ~(num_divides:num->num->bool) ((p:num) EXP 2)
                         (n:num) /\
                        (num_divides:num->num->bool) ((p:num) - 1)
                        ((n:num) - 1) [113]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LEFT_IMP_EXISTS_THM]),6,17,16,15,44,48,47,50,54,58,59;
                    ~(num_divides:num->num->bool) ((p:num) EXP 2)
                     (n:num) /\
                    (num_divides:num->num->bool) ((p:num) - 1)
                    ((n:num) - 1) [114]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "n:num"; parse_term "p:num"] INDEX_DECOMPOSITION_PRIME)),6,17,16,15,44,48,47,50,54,58,113;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),6,17,16,15,44,48,47,50,54,58,114;
                  ~(num_divides:num->num->bool) ((p:num) EXP 2) (n:num) /\
                  (num_divides:num->num->bool) ((p:num) - 1)
                  ((n:num) - 1) [115]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "p = 1")),6,17,16,15,44,48,47,50,54,55,57;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),6,17,16,15,44,48,47,50,54,115;
                ~(num_divides:num->num->bool) ((p:num) EXP 2) (n:num) /\
                (num_divides:num->num->bool) ((p:num) - 1)
                ((n:num) - 1) [116]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "p = 0")),6,17,16,15,44,48,47,50,51,53;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),6,17,16,15,44,48,47,50,116;
              ~(ODD:num->bool) (p:num)
              ==> ~(num_divides:num->num->bool) ((p:num) EXP 2) (n:num) /\
                  (num_divides:num->num->bool) ((p:num) - 1)
                  ((n:num) - 1) [117]
              proof
                assume ~(ODD:num->bool) (p:num) [118];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIVIDES_TRANS; DIVIDES_2; NOT_ODD]),6,17,16,15,44,48,47,118;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "ODD p")),6,17,16,15,44,48,47,49,117;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),6,17,16,15,44,46;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "p:num")),6,17,16,15,44,45;
        (ODD:num->bool) (n:num) /\
        ((ODD:num->bool) (n:num)
         ==> (!(p:num).
                  (prime:num->bool) (p:num) /\
                  (num_divides:num->num->bool) (p:num) (n:num)
                  ==> ~(num_divides:num->num->bool) ((p:num) EXP 2)
                       (n:num) /\
                      (num_divides:num->num->bool) ((p:num) - 1)
                      ((n:num) - 1))) [119]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),6,17,16,15,42,43;
        (ODD:num->bool) (n:num) /\
        (!(p:num).
             (prime:num->bool) (p:num) /\
             (num_divides:num->num->bool) (p:num) (n:num)
             ==> ~(num_divides:num->num->bool) ((p:num) EXP 2) (n:num) /\
                 (num_divides:num->num->bool) ((p:num) - 1)
                 ((n:num) - 1)) [120]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "p /\\ (p ==> q) ==> p /\\ q"))),6,17,16,15,119;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,17,16,15,120;
      2 <= (n:num) /\
      ~(prime:num->bool) (n:num) /\
      (!(a:num).
           (num_coprime:num#num->bool) ((a:num),(n:num))
           ==> ((a:num) EXP ((n:num) - 1) == 1)
               ((num_mod:num->num->num->bool) (n:num)))
      ==> 2 <= (n:num) /\
          ~(prime:num->bool) (n:num) /\
          (ODD:num->bool) (n:num) /\
          (!(p:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n:num)
               ==> ~(num_divides:num->num->bool) ((p:num) EXP 2)
                    (n:num) /\
                   (num_divides:num->num->bool) ((p:num) - 1)
                   ((n:num) - 1)) [121]
        by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),6,14;
      (!(p:num).
           (prime:num->bool) (p:num) /\
           (num_divides:num->num->bool) (p:num) (n:num)
           ==> ~(num_divides:num->num->bool) ((p:num) EXP 2) (n:num) /\
               (num_divides:num->num->bool) ((p:num) - 1) ((n:num) - 1))
      ==> (ODD:num->bool) (n:num)
      ==> ~(prime:num->bool) (n:num)
      ==> 2 <= (n:num)
      ==> 2 <= (n:num) /\
          ~(prime:num->bool) (n:num) /\
          (!(a:num).
               ((a:num) EXP (n:num) == (a:num))
               ((num_mod:num->num->num->bool) (n:num))) [122]
      proof
        assume !(p:num).
                   (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (n:num)
                   ==> ~(num_divides:num->num->bool) ((p:num) EXP 2)
                        (n:num) /\
                       (num_divides:num->num->bool) ((p:num) - 1)
                       ((n:num) - 1) [123];
        assume (ODD:num->bool) (n:num) [124];
        assume ~(prime:num->bool) (n:num) [125];
        assume 2 <= (n:num) [126];
        !(a:num).
            ((a:num) EXP (n:num) == (a:num))
            ((num_mod:num->num->num->bool) (n:num)) [127]
        proof
          let a be num;
          !(b:num).
              (a:num) EXP (n:num) = (b:num)
              ==> ((b:num) == (a:num))
                  ((num_mod:num->num->num->bool) (n:num)) [128]
          proof
            let b be num;
            assume (a:num) EXP (n:num) = (b:num) [129];
            !(a':num) (b':num).
                1 < (a':num) /\
                1 < (b':num) /\
                (num_coprime:num#num->bool) ((a':num),(b':num)) /\
                ((num_divides:num->num->bool) (a':num) (n:num)
                 ==> ((b:num) == (a:num))
                     ((num_mod:num->num->num->bool) (a':num))) /\
                ((num_divides:num->num->bool) (b':num) (n:num)
                 ==> ((b:num) == (a:num))
                     ((num_mod:num->num->num->bool) (b':num)))
                ==> (num_divides:num->num->bool) ((a':num) * (b':num))
                    (n:num)
                ==> ((b:num) == (a:num))
                    ((num_mod:num->num->num->bool)
                    ((a':num) * (b':num))) [130]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIVIDES_LMUL2; DIVIDES_RMUL2; CONG_CHINESE]),6,126,125,124,123,129;
            !(p:num) (k:num).
                (prime:num->bool) (p:num)
                ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
                    (n:num)
                ==> ((b:num) == (a:num))
                    ((num_mod:num->num->num->bool)
                    ((p:num) EXP (k:num))) [131]
            proof
              let p k be num;
              (prime:num->bool) (p:num)
              ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
                  (n:num)
              ==> ((b:num) == (a:num))
                  ((num_mod:num->num->num->bool) ((p:num) EXP (k:num))) [132]
              proof
                assume (prime:num->bool) (p:num) [133];
                (k:num) = 0
                ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
                    (n:num)
                ==> ((b:num) == (a:num))
                    ((num_mod:num->num->num->bool)
                    ((p:num) EXP (k:num))) [134]
                proof
                  assume (k:num) = 0 [135];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [EXP; CONG_MOD_1]),6,126,125,124,123,129,133,135;
                ~((k:num) = 0)
                ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
                    (n:num)
                ==> ((b:num) == (a:num))
                    ((num_mod:num->num->num->bool)
                    ((p:num) EXP (k:num))) [136]
                proof
                  assume ~((k:num) = 0) [137];
                  (k:num) = 1
                  ==> (num_divides:num->num->bool)
                      ((p:num) EXP (k:num))
                      (n:num)
                  ==> ((b:num) == (a:num))
                      ((num_mod:num->num->num->bool)
                      ((p:num) EXP (k:num))) [138]
                  proof
                    assume (k:num) = 1 [139];
                    (num_divides:num->num->bool) (p:num) (n:num)
                    ==> ((b:num) == (a:num))
                        ((num_mod:num->num->num->bool) (p:num)) [140]
                    proof
                      assume (num_divides:num->num->bool) (p:num)
                             (n:num) [141];
                      (num_divides:num->num->bool) ((p:num) - 1)
                      ((n:num) - 1)
                      ==> ~(num_divides:num->num->bool) ((p:num) EXP 2)
                           (n:num)
                      ==> ((b:num) == (a:num))
                          ((num_mod:num->num->num->bool) (p:num)) [142]
                      proof
                        assume (num_divides:num->num->bool)
                               ((p:num) - 1)
                               ((n:num) - 1) [143];
                        assume ~(num_divides:num->num->bool)
                                ((p:num) EXP 2)
                                (n:num) [144];
                        (num_coprime:num#num->bool) ((a:num),(p:num))
                        ==> ((b:num) == (a:num))
                            ((num_mod:num->num->num->bool) (p:num)) [145]
                        proof
                          assume (num_coprime:num#num->bool)
                                 ((a:num),(p:num)) [146];
                          (b:num) =
                          (a:num) EXP (SUC:num->num) ((n:num) - 1) [147]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [ARITH_RULE (parse_term "~(n = 0) ==> SUC(n - 1) = n")]),6,126,125,124,129,133,137,139,141,144,143,146;
                          (b:num) = (a:num) * (a:num) EXP ((n:num) - 1) [148]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM (CONJUNCT2 EXP)]),6,126,125,124,129,133,137,139,141,144,143,146,147;
                          !(x:num).
                              (n:num) - 1 = ((p:num) - 1) * (x:num)
                              ==> ((a:num) EXP
                                   ((p:num) - 1) EXP
                                   (x:num) ==
                                   1)
                                  ((num_mod:num->num->num->bool)
                                  (p:num)) [149]
                          proof
                            let x be num;
                            assume (n:num) - 1 =
                                   ((p:num) - 1) * (x:num) [150];
                            ((a:num) EXP ((p:num) - 1) == 1)
                            ((num_mod:num->num->num->bool) (p:num)) [151]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [FERMAT_LITTLE_PRIME]),6,126,125,124,129,133,137,139,141,144,146,150;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONG_EXP_1),6,126,125,124,129,133,137,139,141,144,146,150,151;
                          (num_divides:num->num->bool) ((p:num) - 1)
                          ((n:num) - 1)
                          ==> ((a:num) EXP ((n:num) - 1) == 1)
                              ((num_mod:num->num->num->bool) (p:num)) [152]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [divides; LEFT_IMP_EXISTS_THM; GSYM EXP_EXP]),6,126,125,124,129,133,137,139,141,144,146,149;
                          ((a:num) EXP ((n:num) - 1) == 1)
                          ((num_mod:num->num->num->bool) (p:num)) [153]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "p - 1 divides n - 1")),6,126,125,124,129,133,137,139,141,144,143,146,152;
                          ((a:num) * (a:num) EXP ((n:num) - 1) ==
                           (a:num))
                          ((num_mod:num->num->num->bool) (p:num)) [154]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (NUMBER_RULE (parse_term "(b == 1) (mod n) ==> (a * b == a) (mod n)"))),6,126,125,124,129,133,137,139,141,144,143,146,153;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "b = a * a EXP (n - 1)") SUBST1_TAC),6,126,125,124,129,133,137,139,141,144,143,146,148,154;
                        ~(num_coprime:num#num->bool) ((a:num),(p:num))
                        ==> ((b:num) == (a:num))
                            ((num_mod:num->num->num->bool) (p:num)) [155]
                        proof
                          assume ~(num_coprime:num#num->bool)
                                  ((a:num),(p:num)) [156];
                          (num_divides:num->num->bool) (p:num) (a:num) [157]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_COPRIME_EQ; COPRIME_SYM]),6,126,125,124,129,133,137,139,141,144,143,156;
                          (num_divides:num->num->bool) (p:num) (a:num) /\
                          (num_divides:num->num->bool) (p:num)
                          ((a:num) EXP (n:num)) [158]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [PRIME_DIVEXP_EQ]),6,126,125,124,129,133,137,139,141,144,143,156,157;
                          (num_divides:num->num->bool) (p:num) (a:num) /\
                          (num_divides:num->num->bool) (p:num) (b:num) [159]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "b"),6,126,125,124,129,133,137,139,141,144,143,156,158;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (NUMBER_RULE
     (parse_term "p divides a /\\ p divides b ==> (b:num == a) (mod p)"))),6,126,125,124,129,133,137,139,141,144,143,156,159;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "coprime(a:num,p)")),6,126,125,124,129,133,137,139,141,144,143,145,155;
                      ~(num_divides:num->num->bool) ((p:num) EXP 2)
                       (n:num) /\
                      (num_divides:num->num->bool) ((p:num) - 1)
                      ((n:num) - 1)
                      ==> ((b:num) == (a:num))
                          ((num_mod:num->num->num->bool) (p:num)) [160]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,126,125,124,129,133,137,139,141,142;
                      ((prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (n:num)
                       ==> ~(num_divides:num->num->bool)
                            ((p:num) EXP 2)
                            (n:num) /\
                           (num_divides:num->num->bool) ((p:num) - 1)
                           ((n:num) - 1))
                      ==> ((b:num) == (a:num))
                          ((num_mod:num->num->num->bool) (p:num)) [161]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,126,125,124,129,133,137,139,141,160;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "p:num")))),6,126,125,124,123,129,133,137,139,141,161;
                    (num_divides:num->num->bool) ((p:num) EXP (k:num))
                    (n:num)
                    ==> ((b:num) == (a:num))
                        ((num_mod:num->num->num->bool)
                        ((p:num) EXP (k:num))) [162]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [EXP_1]),6,126,125,124,123,129,133,137,139,140;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),6,126,125,124,123,129,133,137,139,162;
                  ~((k:num) = 1)
                  ==> (num_divides:num->num->bool)
                      ((p:num) EXP (k:num))
                      (n:num)
                  ==> ((b:num) == (a:num))
                      ((num_mod:num->num->num->bool)
                      ((p:num) EXP (k:num))) [163]
                  proof
                    assume ~((k:num) = 1) [164];
                    2 <= (k:num) [165]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),6,126,125,124,129,133,137,164;
                    (num_divides:num->num->bool) ((p:num) EXP 2)
                    ((p:num) EXP (k:num)) [166]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_EXP_LE_IMP),6,126,125,124,129,133,137,164,165;
                    (num_divides:num->num->bool) ((p:num) EXP (k:num))
                    (n:num)
                    ==> (num_divides:num->num->bool) ((p:num) EXP 2)
                        (n:num) [167]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] DIVIDES_TRANS)),6,126,125,124,129,133,137,164,166;
                    1 <= (k:num) [168]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),6,126,125,124,129,133,137,164;
                    (num_divides:num->num->bool) ((p:num) EXP 1)
                    ((p:num) EXP (k:num)) [169]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_EXP_LE_IMP),6,126,125,124,129,133,137,164,168;
                    (num_divides:num->num->bool) ((p:num) EXP (k:num))
                    (n:num)
                    ==> (num_divides:num->num->bool) ((p:num) EXP 1)
                        (n:num) [170]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] DIVIDES_TRANS)),6,126,125,124,129,133,137,164,169;
                    ((num_divides:num->num->bool) ((p:num) EXP (k:num))
                     (n:num)
                     ==> (num_divides:num->num->bool) ((p:num) EXP 2)
                         (n:num)) /\
                    ((num_divides:num->num->bool) ((p:num) EXP (k:num))
                     (n:num)
                     ==> (num_divides:num->num->bool) ((p:num) EXP 1)
                         (n:num)) [171]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,126,125,124,129,133,137,164,167,170;
                    ((num_divides:num->num->bool) ((p:num) EXP (k:num))
                     (n:num)
                     ==> (num_divides:num->num->bool) ((p:num) EXP 2)
                         (n:num)) /\
                    ((num_divides:num->num->bool) ((p:num) EXP (k:num))
                     (n:num)
                     ==> (num_divides:num->num->bool) (p:num) (n:num)) [172]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) ((o) RAND_CONV RAND_CONV) LAND_CONV) [GSYM EXP_1]),6,126,125,124,129,133,137,164,171;
                    ((num_divides:num->num->bool) (p:num) (n:num)
                     ==> ~(num_divides:num->num->bool) ((p:num) EXP 2)
                          (n:num) /\
                         (num_divides:num->num->bool) ((p:num) - 1)
                         ((n:num) - 1))
                    ==> (num_divides:num->num->bool)
                        ((p:num) EXP (k:num))
                        (n:num)
                    ==> ((b:num) == (a:num))
                        ((num_mod:num->num->num->bool)
                        ((p:num) EXP (k:num))) [173]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(dk ==> d2) /\\ (dk ==> d)\n        ==> (d ==> ~d2 /\\ p) ==> dk ==> q"))),6,126,125,124,129,133,137,164,172;
                    ((prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n:num)
                     ==> ~(num_divides:num->num->bool) ((p:num) EXP 2)
                          (n:num) /\
                         (num_divides:num->num->bool) ((p:num) - 1)
                         ((n:num) - 1))
                    ==> (num_divides:num->num->bool)
                        ((p:num) EXP (k:num))
                        (n:num)
                    ==> ((b:num) == (a:num))
                        ((num_mod:num->num->num->bool)
                        ((p:num) EXP (k:num))) [174]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,126,125,124,129,133,137,164,173;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "p:num")))),6,126,125,124,123,129,133,137,164,174;
                  (num_divides:num->num->bool) ((p:num) EXP (k:num))
                  (n:num)
                  ==> ((b:num) == (a:num))
                      ((num_mod:num->num->num->bool)
                      ((p:num) EXP (k:num))) [175]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "k = 1")),6,126,125,124,123,129,133,137,138,163;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [EXP; CONG_MOD_1]),6,126,125,124,123,129,133,137,175;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "k = 0")),6,126,125,124,123,129,133,134,136;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),6,126,125,124,123,129,132;
            (!(a':num) (b':num).
                 1 < (a':num) /\
                 1 < (b':num) /\
                 (num_coprime:num#num->bool) ((a':num),(b':num)) /\
                 ((num_divides:num->num->bool) (a':num) (n:num)
                  ==> ((b:num) == (a:num))
                      ((num_mod:num->num->num->bool) (a':num))) /\
                 ((num_divides:num->num->bool) (b':num) (n:num)
                  ==> ((b:num) == (a:num))
                      ((num_mod:num->num->num->bool) (b':num)))
                 ==> (num_divides:num->num->bool) ((a':num) * (b':num))
                     (n:num)
                 ==> ((b:num) == (a:num))
                     ((num_mod:num->num->num->bool)
                     ((a':num) * (b':num)))) /\
            (!(p:num) (k:num).
                 (prime:num->bool) (p:num)
                 ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
                     (n:num)
                 ==> ((b:num) == (a:num))
                     ((num_mod:num->num->num->bool)
                     ((p:num) EXP (k:num)))) [176]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,126,125,124,123,129,130,131;
            ((num_divides:num->num->bool) 0 (n:num)
             ==> ((b:num) == (a:num)) ((num_mod:num->num->num->bool) 0)) /\
            (!(a':num) (b':num).
                 1 < (a':num) /\
                 1 < (b':num) /\
                 (num_coprime:num#num->bool) ((a':num),(b':num)) /\
                 ((num_divides:num->num->bool) (a':num) (n:num)
                  ==> ((b:num) == (a:num))
                      ((num_mod:num->num->num->bool) (a':num))) /\
                 ((num_divides:num->num->bool) (b':num) (n:num)
                  ==> ((b:num) == (a:num))
                      ((num_mod:num->num->num->bool) (b':num)))
                 ==> (num_divides:num->num->bool) ((a':num) * (b':num))
                     (n:num)
                 ==> ((b:num) == (a:num))
                     ((num_mod:num->num->num->bool)
                     ((a':num) * (b':num)))) /\
            (!(p:num) (k:num).
                 (prime:num->bool) (p:num)
                 ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
                     (n:num)
                 ==> ((b:num) == (a:num))
                     ((num_mod:num->num->num->bool)
                     ((p:num) EXP (k:num)))) [177]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [DIVIDES_ZERO]),6,126,125,124,123,129,176;
            !(m:num).
                (num_divides:num->num->bool) (m:num) (n:num)
                ==> ((b:num) == (a:num))
                    ((num_mod:num->num->num->bool) (m:num)) [178]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INDUCT_COPRIME_ALT),6,126,125,124,123,129,177;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "!m:num. m divides n ==> (b == a) (mod m)")
  (fun th -> MESON_TAC [th; DIVIDES_REFL])),6,126,125,124,123,129,178;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "b = a EXP n")),6,126,125,124,123,128;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,126,125,124,123,127;
      2 <= (n:num) /\
      ~(prime:num->bool) (n:num) /\
      (ODD:num->bool) (n:num) /\
      (!(p:num).
           (prime:num->bool) (p:num) /\
           (num_divides:num->num->bool) (p:num) (n:num)
           ==> ~(num_divides:num->num->bool) ((p:num) EXP 2) (n:num) /\
               (num_divides:num->num->bool) ((p:num) - 1) ((n:num) - 1))
      ==> 2 <= (n:num) /\
          ~(prime:num->bool) (n:num) /\
          (!(a:num).
               ((a:num) EXP (n:num) == (a:num))
               ((num_mod:num->num->num->bool) (n:num))) [179]
        by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),6,122;
      (2 <= (n:num) /\
       ~(prime:num->bool) (n:num) /\
       (!(a:num).
            ((a:num) EXP (n:num) == (a:num))
            ((num_mod:num->num->num->bool) (n:num)))
       ==> 2 <= (n:num) /\
           ~(prime:num->bool) (n:num) /\
           (!(a:num).
                (num_coprime:num#num->bool) ((a:num),(n:num))
                ==> ((a:num) EXP ((n:num) - 1) == 1)
                    ((num_mod:num->num->num->bool) (n:num)))) /\
      (2 <= (n:num) /\
       ~(prime:num->bool) (n:num) /\
       (!(a:num).
            (num_coprime:num#num->bool) ((a:num),(n:num))
            ==> ((a:num) EXP ((n:num) - 1) == 1)
                ((num_mod:num->num->num->bool) (n:num)))
       ==> 2 <= (n:num) /\
           ~(prime:num->bool) (n:num) /\
           (ODD:num->bool) (n:num) /\
           (!(p:num).
                (prime:num->bool) (p:num) /\
                (num_divides:num->num->bool) (p:num) (n:num)
                ==> ~(num_divides:num->num->bool) ((p:num) EXP 2)
                     (n:num) /\
                    (num_divides:num->num->bool) ((p:num) - 1)
                    ((n:num) - 1))) /\
      (2 <= (n:num) /\
       ~(prime:num->bool) (n:num) /\
       (ODD:num->bool) (n:num) /\
       (!(p:num).
            (prime:num->bool) (p:num) /\
            (num_divides:num->num->bool) (p:num) (n:num)
            ==> ~(num_divides:num->num->bool) ((p:num) EXP 2) (n:num) /\
                (num_divides:num->num->bool) ((p:num) - 1)
                ((n:num) - 1))
       ==> 2 <= (n:num) /\
           ~(prime:num->bool) (n:num) /\
           (!(a:num).
                ((a:num) EXP (n:num) == (a:num))
                ((num_mod:num->num->num->bool) (n:num)))) [180]
        by MIZ3_HOL_BRANCHES [""] 3 (REPEAT CONJ_TAC),6,13,121,179;
      (2 <= (n:num) /\
       ~(prime:num->bool) (n:num) /\
       (!(a:num).
            (num_coprime:num#num->bool) ((a:num),(n:num))
            ==> ((a:num) EXP ((n:num) - 1) == 1)
                ((num_mod:num->num->num->bool) (n:num)))) =
      (2 <= (n:num) /\
       ~(prime:num->bool) (n:num) /\
       (!(a:num).
            ((a:num) EXP (n:num) == (a:num))
            ((num_mod:num->num->num->bool) (n:num)))) /\
      (2 <= (n:num) /\
       ~(prime:num->bool) (n:num) /\
       (!(a:num).
            (num_coprime:num#num->bool) ((a:num),(n:num))
            ==> ((a:num) EXP ((n:num) - 1) == 1)
                ((num_mod:num->num->num->bool) (n:num)))) =
      (2 <= (n:num) /\
       ~(prime:num->bool) (n:num) /\
       (ODD:num->bool) (n:num) /\
       (!(p:num).
            (prime:num->bool) (p:num) /\
            (num_divides:num->num->bool) (p:num) (n:num)
            ==> ~(num_divides:num->num->bool) ((p:num) EXP 2) (n:num) /\
                (num_divides:num->num->bool) ((p:num) - 1)
                ((n:num) - 1))) [181]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(q ==> p) /\\ (p ==> r) /\\ (r ==> q) ==> (p <=> q) /\\ (p <=> r)"))),6,180;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ARITH]),6,181;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),3,5;
  (!(n:num).
       (carmichael_number:num->bool) (n:num) =
       (2 <= (n:num) /\
        ~(prime:num->bool) (n:num) /\
        (!(a:num).
             ((a:num) EXP (n:num) == (a:num))
             ((num_mod:num->num->num->bool) (n:num))))) /\
  (!(n:num).
       (carmichael_number:num->bool) (n:num) =
       (2 <= (n:num) /\
        ~(prime:num->bool) (n:num) /\
        (ODD:num->bool) (n:num) /\
        (!(p:num).
             (prime:num->bool) (p:num) /\
             (num_divides:num->num->bool) (p:num) (n:num)
             ==> ~(num_divides:num->num->bool) ((p:num) EXP 2) (n:num) /\
                 (num_divides:num->num->bool) ((p:num) - 1)
                 ((n:num) - 1)))) [182]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [carmichael_number; fermat_pseudoprime; AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!n. carmichael_number n <=>\n        2 <= n /\\ ~prime n /\\ !a. (a EXP n == a) (mod n)) /\\\n   (!n. carmichael_number n <=>\n        2 <= n /\\ ~prime n /\\ ODD n /\\\n        !p. prime p /\\ p divides n\n            ==> ~(p EXP 2 divides n) /\\ (p - 1) divides (n - 1))") (ACCEPT_TAC o CONJUNCT1)),182;
|miz}),(Miz3_inline.theorem "@binding:Examples/pseudoprime.ml:44:22:CARMICHAEL_NUMBER_KORSELT_ALT:0" {miz|!(n:num).
    (carmichael_number:num->bool) (n:num) =
    (2 <= (n:num) /\
     ~(prime:num->bool) (n:num) /\
     (ODD:num->bool) (n:num) /\
     (!(p:num).
          (prime:num->bool) (p:num) /\
          (num_divides:num->num->bool) (p:num) (n:num)
          ==> ~(num_divides:num->num->bool) ((p:num) EXP 2) (n:num) /\
              (num_divides:num->num->bool) ((p:num) - 1) ((n:num) - 1))) [1]
proof
  !(n:num).
      (2 <= (n:num) /\
       ~(prime:num->bool) (n:num) /\
       (!(a:num).
            (num_coprime:num#num->bool) ((a:num),(n:num))
            ==> ((a:num) EXP ((n:num) - 1) == 1)
                ((num_mod:num->num->num->bool) (n:num)))) =
      (2 <= (n:num) /\
       ~(prime:num->bool) (n:num) /\
       (!(a:num).
            ((a:num) EXP (n:num) == (a:num))
            ((num_mod:num->num->num->bool) (n:num)))) /\
      (2 <= (n:num) /\
       ~(prime:num->bool) (n:num) /\
       (!(a:num).
            (num_coprime:num#num->bool) ((a:num),(n:num))
            ==> ((a:num) EXP ((n:num) - 1) == 1)
                ((num_mod:num->num->num->bool) (n:num)))) =
      (2 <= (n:num) /\
       ~(prime:num->bool) (n:num) /\
       (ODD:num->bool) (n:num) /\
       (!(p:num).
            (prime:num->bool) (p:num) /\
            (num_divides:num->num->bool) (p:num) (n:num)
            ==> ~(num_divides:num->num->bool) ((p:num) EXP 2) (n:num) /\
                (num_divides:num->num->bool) ((p:num) - 1)
                ((n:num) - 1))) [2]
  proof
    let n be num;
    (n:num) = 0
    ==> (2 <= (n:num) /\
         ~(prime:num->bool) (n:num) /\
         (!(a:num).
              (num_coprime:num#num->bool) ((a:num),(n:num))
              ==> ((a:num) EXP ((n:num) - 1) == 1)
                  ((num_mod:num->num->num->bool) (n:num)))) =
        (2 <= (n:num) /\
         ~(prime:num->bool) (n:num) /\
         (!(a:num).
              ((a:num) EXP (n:num) == (a:num))
              ((num_mod:num->num->num->bool) (n:num)))) /\
        (2 <= (n:num) /\
         ~(prime:num->bool) (n:num) /\
         (!(a:num).
              (num_coprime:num#num->bool) ((a:num),(n:num))
              ==> ((a:num) EXP ((n:num) - 1) == 1)
                  ((num_mod:num->num->num->bool) (n:num)))) =
        (2 <= (n:num) /\
         ~(prime:num->bool) (n:num) /\
         (ODD:num->bool) (n:num) /\
         (!(p:num).
              (prime:num->bool) (p:num) /\
              (num_divides:num->num->bool) (p:num) (n:num)
              ==> ~(num_divides:num->num->bool) ((p:num) EXP 2) (n:num) /\
                  (num_divides:num->num->bool) ((p:num) - 1)
                  ((n:num) - 1))) [3]
    proof
      assume (n:num) = 0 [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ARITH]),4;
    ~((n:num) = 0)
    ==> (2 <= (n:num) /\
         ~(prime:num->bool) (n:num) /\
         (!(a:num).
              (num_coprime:num#num->bool) ((a:num),(n:num))
              ==> ((a:num) EXP ((n:num) - 1) == 1)
                  ((num_mod:num->num->num->bool) (n:num)))) =
        (2 <= (n:num) /\
         ~(prime:num->bool) (n:num) /\
         (!(a:num).
              ((a:num) EXP (n:num) == (a:num))
              ((num_mod:num->num->num->bool) (n:num)))) /\
        (2 <= (n:num) /\
         ~(prime:num->bool) (n:num) /\
         (!(a:num).
              (num_coprime:num#num->bool) ((a:num),(n:num))
              ==> ((a:num) EXP ((n:num) - 1) == 1)
                  ((num_mod:num->num->num->bool) (n:num)))) =
        (2 <= (n:num) /\
         ~(prime:num->bool) (n:num) /\
         (ODD:num->bool) (n:num) /\
         (!(p:num).
              (prime:num->bool) (p:num) /\
              (num_divides:num->num->bool) (p:num) (n:num)
              ==> ~(num_divides:num->num->bool) ((p:num) EXP 2) (n:num) /\
                  (num_divides:num->num->bool) ((p:num) - 1)
                  ((n:num) - 1))) [5]
    proof
      assume ~((n:num) = 0) [6];
      (!(a:num).
           ((a:num) EXP (n:num) == (a:num))
           ((num_mod:num->num->num->bool) (n:num)))
      ==> ~(prime:num->bool) (n:num)
      ==> 2 <= (n:num)
      ==> 2 <= (n:num) /\
          ~(prime:num->bool) (n:num) /\
          (!(a:num).
               (num_coprime:num#num->bool) ((a:num),(n:num))
               ==> ((a:num) EXP ((n:num) - 1) == 1)
                   ((num_mod:num->num->num->bool) (n:num))) [7]
      proof
        assume !(a:num).
                   ((a:num) EXP (n:num) == (a:num))
                   ((num_mod:num->num->num->bool) (n:num)) [8];
        assume ~(prime:num->bool) (n:num) [9];
        assume 2 <= (n:num) [10];
        !(a:num).
            (num_coprime:num#num->bool) ((a:num),(n:num))
            ==> ((a:num) EXP ((n:num) - 1) == 1)
                ((num_mod:num->num->num->bool) (n:num)) [11]
        proof
          let a be num;
          ((a:num) * (a:num) EXP ((n:num) - 1) == (a:num))
          ((num_mod:num->num->num->bool) (n:num)) [12]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC
  [GSYM (CONJUNCT2 EXP); ARITH_RULE (parse_term "2 <= n ==> SUC(n - 1) = n")]),6,10,9,8;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (NUMBER_RULE
     (parse_term "(a * x == a) (mod n) ==> coprime(a,n) ==> (x == 1) (mod n)"))),6,10,9,8,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,10,9,8,11;
      2 <= (n:num) /\
      ~(prime:num->bool) (n:num) /\
      (!(a:num).
           ((a:num) EXP (n:num) == (a:num))
           ((num_mod:num->num->num->bool) (n:num)))
      ==> 2 <= (n:num) /\
          ~(prime:num->bool) (n:num) /\
          (!(a:num).
               (num_coprime:num#num->bool) ((a:num),(n:num))
               ==> ((a:num) EXP ((n:num) - 1) == 1)
                   ((num_mod:num->num->num->bool) (n:num))) [13]
        by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),6,7;
      (!(a:num).
           (num_coprime:num#num->bool) ((a:num),(n:num))
           ==> ((a:num) EXP ((n:num) - 1) == 1)
               ((num_mod:num->num->num->bool) (n:num)))
      ==> ~(prime:num->bool) (n:num)
      ==> 2 <= (n:num)
      ==> 2 <= (n:num) /\
          ~(prime:num->bool) (n:num) /\
          (ODD:num->bool) (n:num) /\
          (!(p:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n:num)
               ==> ~(num_divides:num->num->bool) ((p:num) EXP 2)
                    (n:num) /\
                   (num_divides:num->num->bool) ((p:num) - 1)
                   ((n:num) - 1)) [14]
      proof
        assume !(a:num).
                   (num_coprime:num#num->bool) ((a:num),(n:num))
                   ==> ((a:num) EXP ((n:num) - 1) == 1)
                       ((num_mod:num->num->num->bool) (n:num)) [15];
        assume ~(prime:num->bool) (n:num) [16];
        assume 2 <= (n:num) [17];
        (EVEN:num->bool) (n:num) ==> (F:bool) [18]
        proof
          assume (EVEN:num->bool) (n:num) [19];
          (num_coprime:num#num->bool) ((n:num) - 1,(n:num)) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC COPRIME_MINUS1),6,17,16,19,6;
          ?(m:num).
              ((n:num) - 1) EXP (n:num) =
              ((n:num) - 1) EXP (2 * (m:num)) [21]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [EVEN_EXISTS]),6,17,16,19;
          !(m:num).
              ~(((n:num) - 1) EXP (2 * (m:num)) == (n:num) - 1)
               ((num_mod:num->num->num->bool) (n:num)) [22]
          proof
            let m be num;
            1 <= (n:num) - 1 [23]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_ARITH_TAC),6,17,16,19;
            (n:num) = 2
            ==> 1 <= (n:num) /\ (n:num) <= (n:num) - 1 - 1 \/
                (n:num) - 1 - 1 = 0
            ==> (F:bool) [24]
            proof
              assume (n:num) = 2 [25];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_2]),6,17,16,19,25;
            ~((n:num) = 2)
            ==> 1 <= (n:num) /\ (n:num) <= (n:num) - 1 - 1 \/
                (n:num) - 1 - 1 = 0
            ==> (F:bool) [26]
            proof
              assume ~((n:num) = 2) [27];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_ARITH_TAC),6,17,16,19,27;
            1 <= (n:num) /\ (n:num) <= (n:num) - 1 - 1 \/
            (n:num) - 1 - 1 = 0
            ==> (F:bool) [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "n = 2")),6,17,16,19,24,26;
            ~(num_divides:num->num->bool) (n:num) ((n:num) - 1 - 1) [29]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP DIVIDES_LE_STRONG))),6,17,16,19,28;
            1 <= (n:num) - 1 /\
            ~(num_divides:num->num->bool) (n:num) ((n:num) - 1 - 1) [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),6,17,16,19,23,29;
            ((1 == 1) ((num_mod:num->num->num->bool) (n:num))
             ==> 1 <= (n:num) - 1
             ==> 1 <= 1
             ==> ((n:num) - 1 - 1 == 1 - 1)
                 ((num_mod:num->num->num->bool) (n:num)))
            ==> (F:bool) [31]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [CONG_REFL; LE_REFL; CONG_0_DIVIDES; SUB_REFL; NOT_IMP]),6,17,16,19,30;
            (!(y:num) (y':num).
                 ((y:num) == (y':num))
                 ((num_mod:num->num->num->bool) (n:num))
                 ==> (y:num) <= (n:num) - 1
                 ==> (y':num) <= 1
                 ==> ((n:num) - 1 - (y:num) == 1 - (y':num))
                     ((num_mod:num->num->num->bool) (n:num)))
            ==> (F:bool) [32]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPECL [parse_term "1"; parse_term "1"]))),6,17,16,19,31;
            ~((n:num) - 1 == 1) ((num_mod:num->num->num->bool) (n:num)) [33]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ] CONG_SUB)))),6,17,16,19,32;
            (((n:num) - 1) EXP 2 EXP (m:num) == 1)
            ((num_mod:num->num->num->bool) (n:num)) /\
            ~((n:num) - 1 == 1) ((num_mod:num->num->num->bool) (n:num)) [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [CONG_EXP_1; CONG_MINUS1_SQUARED]),6,17,16,19,33;
            ~(((n:num) - 1) EXP 2 EXP (m:num) == (n:num) - 1)
             ((num_mod:num->num->num->bool) (n:num)) [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (MESON [CONG_TRANS; CONG_SYM]
     (parse_term
        "(x == 1) (mod n) /\\ ~(y == 1) (mod n) ==> ~(x == y) (mod n)"))),6,17,16,19,34;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM EXP_EXP]),6,17,16,19,35;
          ~(((n:num) - 1) EXP (n:num) == (n:num) - 1)
           ((num_mod:num->num->num->bool) (n:num)) [36] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?m. (n - 1) EXP n = (n - 1) EXP (2 * m)")
  (X_CHOOSE_THEN (parse_term "m:num") SUBST1_TAC)),6,17,16,19,21,22;
          (((n:num) - 1) * ((n:num) - 1) EXP ((n:num) - 1) ==
           (n:num) - 1)
          ((num_mod:num->num->num->bool) (n:num))
          ==> (F:bool) [37]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [GSYM (CONJUNCT2 EXP); ARITH_RULE (parse_term "2 <= n ==> SUC(n - 1) = n")]),6,17,16,19,36;
          ~(((n:num) - 1) EXP ((n:num) - 1) == 1)
           ((num_mod:num->num->num->bool) (n:num)) [38]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP
        (NUMBER_RULE
           (parse_term
              "(a EXP k == 1) (mod n) ==> (a * a EXP k == a) (mod n)"))))),6,17,16,19,37;
          (((n:num) - 1) EXP ((n:num) - 1) == 1)
          ((num_mod:num->num->num->bool) (n:num))
          ==> (F:bool) [39]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [fermat_pseudoprime]),6,17,16,19,38;
          ((num_coprime:num#num->bool) ((n:num) - 1,(n:num))
           ==> (((n:num) - 1) EXP ((n:num) - 1) == 1)
               ((num_mod:num->num->num->bool) (n:num)))
          ==> (F:bool) [40]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ANTS_TAC),6,17,16,19,20,39;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "n - 1")))),6,17,16,15,19,40;
        ~(EVEN:num->bool) (n:num) [41]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,17,16,15,18;
        (ODD:num->bool) (n:num) [42]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM NOT_EVEN]),6,17,16,15,41;
        (ODD:num->bool) (n:num)
        ==> (!(p:num).
                 (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) (p:num) (n:num)
                 ==> ~(num_divides:num->num->bool) ((p:num) EXP 2)
                      (n:num) /\
                     (num_divides:num->num->bool) ((p:num) - 1)
                     ((n:num) - 1)) [43]
        proof
          assume (ODD:num->bool) (n:num) [44];
          !(p:num).
              (prime:num->bool) (p:num) /\
              (num_divides:num->num->bool) (p:num) (n:num)
              ==> ~(num_divides:num->num->bool) ((p:num) EXP 2) (n:num) /\
                  (num_divides:num->num->bool) ((p:num) - 1)
                  ((n:num) - 1) [45]
          proof
            let p be num;
            (num_divides:num->num->bool) (p:num) (n:num)
            ==> (prime:num->bool) (p:num)
            ==> ~(num_divides:num->num->bool) ((p:num) EXP 2) (n:num) /\
                (num_divides:num->num->bool) ((p:num) - 1)
                ((n:num) - 1) [46]
            proof
              assume (num_divides:num->num->bool) (p:num) (n:num) [47];
              assume (prime:num->bool) (p:num) [48];
              (ODD:num->bool) (p:num)
              ==> ~(num_divides:num->num->bool) ((p:num) EXP 2) (n:num) /\
                  (num_divides:num->num->bool) ((p:num) - 1)
                  ((n:num) - 1) [49]
              proof
                assume (ODD:num->bool) (p:num) [50];
                (p:num) = 0
                ==> ~(num_divides:num->num->bool) ((p:num) EXP 2)
                     (n:num) /\
                    (num_divides:num->num->bool) ((p:num) - 1)
                    ((n:num) - 1) [51]
                proof
                  assume (p:num) = 0 [52];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_0]),6,17,16,15,44,48,47,50,52;
                ~((p:num) = 0)
                ==> ~(num_divides:num->num->bool) ((p:num) EXP 2)
                     (n:num) /\
                    (num_divides:num->num->bool) ((p:num) - 1)
                    ((n:num) - 1) [53]
                proof
                  assume ~((p:num) = 0) [54];
                  (p:num) = 1
                  ==> ~(num_divides:num->num->bool) ((p:num) EXP 2)
                       (n:num) /\
                      (num_divides:num->num->bool) ((p:num) - 1)
                      ((n:num) - 1) [55]
                  proof
                    assume (p:num) = 1 [56];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_1]),6,17,16,15,44,48,47,50,54,56;
                  ~((p:num) = 1)
                  ==> ~(num_divides:num->num->bool) ((p:num) EXP 2)
                       (n:num) /\
                      (num_divides:num->num->bool) ((p:num) - 1)
                      ((n:num) - 1) [57]
                  proof
                    assume ~((p:num) = 1) [58];
                    !(m:num).
                        (p:num) EXP
                        (index:num->num->num) (p:num) (n:num) *
                        (m:num) =
                        (n:num) /\
                        (num_coprime:num#num->bool) ((p:num),(m:num))
                        ==> ~(num_divides:num->num->bool)
                             ((p:num) EXP 2)
                             (n:num) /\
                            (num_divides:num->num->bool) ((p:num) - 1)
                            ((n:num) - 1) [59]
                    proof
                      let m be num;
                      !(k:num).
                          (index:num->num->num) (p:num) (n:num) =
                          (k:num)
                          ==> (p:num) EXP (k:num) * (m:num) = (n:num) /\
                              (num_coprime:num#num->bool)
                              ((p:num),(m:num))
                          ==> ~(num_divides:num->num->bool)
                               ((p:num) EXP 2)
                               (n:num) /\
                              (num_divides:num->num->bool)
                              ((p:num) - 1)
                              ((n:num) - 1) [60]
                      proof
                        let k be num;
                        assume (index:num->num->num) (p:num) (n:num) =
                               (k:num) [61];
                        (num_coprime:num#num->bool) ((p:num),(m:num))
                        ==> (p:num) EXP (k:num) * (m:num) = (n:num)
                        ==> ~(num_divides:num->num->bool)
                             ((p:num) EXP 2)
                             (n:num) /\
                            (num_divides:num->num->bool) ((p:num) - 1)
                            ((n:num) - 1) [62]
                        proof
                          assume (num_coprime:num#num->bool)
                                 ((p:num),(m:num)) [63];
                          assume (p:num) EXP (k:num) * (m:num) =
                                 (n:num) [64];
                          ~((n:num) = 0 \/
                            (p:num) = 1 \/
                            ~(num_divides:num->num->bool) (p:num)
                             (n:num)) [65]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,17,16,15,44,48,47,50,54,58,61,64,63;
                          ~((index:num->num->num) (p:num) (n:num) = 0) [66]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INDEX_EQ_0]),6,17,16,15,44,48,47,50,54,58,61,64,63,65;
                          ~((k:num) = 0) [67]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "k"),6,17,16,15,44,48,47,50,54,58,61,64,63,66;
                          ~((k:num) = 0)
                          ==> ~(num_divides:num->num->bool)
                               ((p:num) EXP 2)
                               (n:num) /\
                              (num_divides:num->num->bool)
                              ((p:num) - 1)
                              ((n:num) - 1) [68]
                          proof
                            assume ~((k:num) = 0) [69];
                            (p:num) EXP (k:num) = 0 \/
                            (p:num) EXP (k:num) = 2 \/
                            (p:num) EXP (k:num) = 4 \/
                            (?(p':num) (k':num).
                                 (prime:num->bool) (p':num) /\
                                 3 <= (p':num) /\
                                 ((p:num) EXP (k:num) =
                                  (p':num) EXP (k':num) \/
                                  (p:num) EXP (k:num) =
                                  2 * (p':num) EXP (k':num))) [70]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ODD_PRIME]),6,17,16,15,44,48,47,50,54,58,61,64,63,69;
                            !(g:num).
                                (order:num->num->num)
                                ((p:num) EXP (k:num))
                                (g:num) =
                                (phi:num->num) ((p:num) EXP (k:num))
                                ==> ~(num_divides:num->num->bool)
                                     ((p:num) EXP 2)
                                     (n:num) /\
                                    (num_divides:num->num->bool)
                                    ((p:num) - 1)
                                    ((n:num) - 1) [71]
                            proof
                              let g be num;
                              assume (order:num->num->num)
                                     ((p:num) EXP (k:num))
                                     (g:num) =
                                     (phi:num->num)
                                     ((p:num) EXP (k:num)) [72];
                              (num_coprime:num#num->bool)
                              ((p:num),(g:num))
                              ==> ~(num_divides:num->num->bool)
                                   ((p:num) EXP 2)
                                   (n:num) /\
                                  (num_divides:num->num->bool)
                                  ((p:num) - 1)
                                  ((n:num) - 1) [73]
                              proof
                                assume (num_coprime:num#num->bool)
                                       ((p:num),(g:num)) [74];
                                !(t:num).
                                    ((t:num) == (g:num))
                                    ((num_mod:num->num->num->bool)
                                    ((p:num) EXP (k:num))) /\
                                    ((t:num) == 1)
                                    ((num_mod:num->num->num->bool)
                                    (m:num))
                                    ==> ~(num_divides:num->num->bool)
                                         ((p:num) EXP 2)
                                         (n:num) /\
                                        (num_divides:num->num->bool)
                                        ((p:num) - 1)
                                        ((n:num) - 1) [75]
                                proof
                                  let t be num;
                                  ((t:num) == 1)
                                  ((num_mod:num->num->num->bool)
                                  (m:num))
                                  ==> ((t:num) == (g:num))
                                      ((num_mod:num->num->num->bool)
                                      ((p:num) EXP (k:num)))
                                  ==> ~(num_divides:num->num->bool)
                                       ((p:num) EXP 2)
                                       (n:num) /\
                                      (num_divides:num->num->bool)
                                      ((p:num) - 1)
                                      ((n:num) - 1) [76]
                                  proof
                                    assume ((t:num) == 1)
                                           ((num_mod:num->num->num->bool)
                                           (m:num)) [77];
                                    assume ((t:num) == (g:num))
                                           ((num_mod:num->num->num->bool)
                                           ((p:num) EXP (k:num))) [78];
                                    (num_coprime:num#num->bool)
                                    ((p:num),(t:num))
                                    ==> (num_coprime:num#num->bool)
                                        ((t:num),(p:num)) [79]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [COPRIME_SYM]),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,77;
                                    (num_coprime:num#num->bool)
                                    ((p:num) EXP (k:num),(t:num)) =
                                    (num_coprime:num#num->bool)
                                    ((p:num) EXP (k:num),(g:num))
                                    ==> (num_coprime:num#num->bool)
                                        ((t:num),(p:num)) [80]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [COPRIME_LEXP]),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,77,79;
                                    ((t:num) == (g:num))
                                    ((num_mod:num->num->num->bool)
                                    ((p:num) EXP (k:num)))
                                    ==> (num_coprime:num#num->bool)
                                        ((t:num),(p:num)) [81]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP CONG_COPRIME))),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,77,80;
                                    (num_coprime:num#num->bool)
                                    ((t:num),(p:num)) [82]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(t == g) (mod (p EXP k))")),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,81;
                                    (num_coprime:num#num->bool)
                                    ((t:num),(p:num)) \/
                                    (k:num) = 0 [83]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ1_TAC),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,82;
                                    (num_coprime:num#num->bool)
                                    ((t:num),(m:num)) [84]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [NUMBER_RULE (parse_term "(t == 1) (mod m) ==> coprime(t,m)")]),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77;
                                    ((num_coprime:num#num->bool)
                                     ((t:num),(p:num)) \/
                                     (k:num) = 0) /\
                                    (num_coprime:num#num->bool)
                                    ((t:num),(m:num)) [85]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,83,84;
                                    (num_coprime:num#num->bool)
                                    ((t:num),
                                     (p:num) EXP (k:num) * (m:num)) [86]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COPRIME_RMUL; COPRIME_REXP]),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,85;
                                    (order:num->num->num)
                                    ((p:num) EXP (k:num))
                                    (t:num) =
                                    (order:num->num->num)
                                    ((p:num) EXP (k:num))
                                    (g:num) [87]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ORDER_CONG]),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77;
                                    (k:num) - 1 = 0 ==> ~(2 <= (k:num)) [88]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77;
                                    ((k:num) - 1 <= (k:num)
                                     ==> (k:num) - 1 = 0)
                                    ==> ~(num_divides:num->num->bool)
                                         ((p:num) EXP 2)
                                         (n:num) [89]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [PRIMEPOW_DIVIDES_INDEX; ARITH_RULE (parse_term "k - 1 <= k")]),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,88;
                                    ((num_divides:num->num->bool)
                                     ((p:num) EXP ((k:num) - 1))
                                     ((p:num) EXP (k:num))
                                     ==> (p:num) EXP ((k:num) - 1) = 1)
                                    ==> ~(num_divides:num->num->bool)
                                         ((p:num) EXP 2)
                                         ((p:num) EXP (k:num) *
                                          (m:num)) [90]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [DIVIDES_EXP_LE; PRIME_GE_2; EXP_EQ_1]),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,89;
                                    ((p:num) EXP (k:num) * (m:num) ==
                                     1)
                                    ((num_mod:num->num->num->bool)
                                    ((p:num) EXP ((k:num) - 1)))
                                    ==> ~(num_divides:num->num->bool)
                                         ((p:num) EXP 2)
                                         ((p:num) EXP (k:num) *
                                          (m:num)) [91]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP
        (NUMBER_RULE
           (parse_term "(p * m == 1) (mod q) ==> q divides p ==> q = 1"))))),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,90;
                                    ((n:num) == 1)
                                    ((num_mod:num->num->num->bool)
                                    ((p:num) EXP ((k:num) - 1)))
                                    ==> ~(num_divides:num->num->bool)
                                         ((p:num) EXP 2)
                                         (n:num) [92]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "n"),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,91;
                                    ((n:num) == 1)
                                    ((num_mod:num->num->num->bool)
                                    ((p:num) EXP ((k:num) - 1))) =
                                    (num_divides:num->num->bool)
                                    ((p:num) EXP ((k:num) - 1))
                                    ((n:num) - 1)
                                    ==> (num_divides:num->num->bool)
                                        ((p:num) EXP ((k:num) - 1))
                                        ((n:num) - 1)
                                    ==> ~(num_divides:num->num->bool)
                                         ((p:num) EXP 2)
                                         (n:num) [93]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,92;
                                    ((n:num) == 1)
                                    ((num_mod:num->num->num->bool)
                                    ((p:num) EXP ((k:num) - 1))) =
                                    (((n:num) = 0
                                      ==> (p:num) EXP ((k:num) - 1) = 1) /\
                                     (num_divides:num->num->bool)
                                     ((p:num) EXP ((k:num) - 1))
                                     ((n:num) - 1))
                                    ==> (num_divides:num->num->bool)
                                        ((p:num) EXP ((k:num) - 1))
                                        ((n:num) - 1)
                                    ==> ~(num_divides:num->num->bool)
                                         ((p:num) EXP 2)
                                         (n:num) [94]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,93;
                                    (num_divides:num->num->bool)
                                    ((p:num) EXP ((k:num) - 1))
                                    ((n:num) - 1)
                                    ==> ~(num_divides:num->num->bool)
                                         ((p:num) EXP 2)
                                         (n:num) [95]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "p EXP (k - 1)"; parse_term "n:num"] CONG_1_DIVIDES_EQ)),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,94;
                                    ((num_divides:num->num->bool)
                                     ((p:num) EXP ((k:num) - 1))
                                     ((n:num) - 1)
                                     ==> ~(num_divides:num->num->bool)
                                          ((p:num) EXP 2)
                                          (n:num)) /\
                                    ((num_divides:num->num->bool)
                                     ((p:num) - 1)
                                     ((n:num) - 1)
                                     ==> (num_divides:num->num->bool)
                                         ((p:num) - 1)
                                         ((n:num) - 1)) [96]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,95;
                                    (num_divides:num->num->bool)
                                    ((p:num) EXP ((k:num) - 1))
                                    ((n:num) - 1) /\
                                    (num_divides:num->num->bool)
                                    ((p:num) - 1)
                                    ((n:num) - 1)
                                    ==> ~(num_divides:num->num->bool)
                                         ((p:num) EXP 2)
                                         (n:num) /\
                                        (num_divides:num->num->bool)
                                        ((p:num) - 1)
                                        ((n:num) - 1) [97]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_AND),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,96;
                                    (num_divides:num->num->bool)
                                    ((p:num) EXP ((k:num) - 1) *
                                     ((p:num) - 1))
                                    ((n:num) - 1)
                                    ==> ~(num_divides:num->num->bool)
                                         ((p:num) EXP 2)
                                         (n:num) /\
                                        (num_divides:num->num->bool)
                                        ((p:num) - 1)
                                        ((n:num) - 1) [98]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP
        (NUMBER_RULE
           (parse_term
              "(a:num) * b divides c ==> a divides c /\\ b divides c"))))),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,97;
                                    (num_divides:num->num->bool)
                                    ((phi:num->num)
                                    ((p:num) EXP (k:num)))
                                    ((n:num) - 1)
                                    ==> ~(num_divides:num->num->bool)
                                         ((p:num) EXP 2)
                                         (n:num) /\
                                        (num_divides:num->num->bool)
                                        ((p:num) - 1)
                                        ((n:num) - 1) [99]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [PHI_PRIMEPOW_ALT]),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,98;
                                    (num_divides:num->num->bool)
                                    ((order:num->num->num)
                                     ((p:num) EXP (k:num))
                                    (g:num))
                                    ((n:num) - 1)
                                    ==> ~(num_divides:num->num->bool)
                                         ((p:num) EXP 2)
                                         (n:num) /\
                                        (num_divides:num->num->bool)
                                        ((p:num) - 1)
                                        ((n:num) - 1) [100]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,99;
                                    (num_divides:num->num->bool)
                                    ((order:num->num->num)
                                     ((p:num) EXP (k:num))
                                    (t:num))
                                    ((n:num) - 1)
                                    ==> ~(num_divides:num->num->bool)
                                         ((p:num) EXP 2)
                                         (n:num) /\
                                        (num_divides:num->num->bool)
                                        ((p:num) - 1)
                                        ((n:num) - 1) [101]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "order (p EXP k) t = order (p EXP k) g") SUBST1_TAC),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,87,100;
                                    ((t:num) EXP
                                     ((p:num) EXP (k:num) * (m:num) -
                                      1) ==
                                     1)
                                    ((num_mod:num->num->num->bool)
                                    ((p:num) EXP (k:num)))
                                    ==> ~(num_divides:num->num->bool)
                                         ((p:num) EXP 2)
                                         ((p:num) EXP (k:num) *
                                          (m:num)) /\
                                        (num_divides:num->num->bool)
                                        ((p:num) - 1)
                                        ((p:num) EXP (k:num) * (m:num) -
                                         1) [102]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ORDER_DIVIDES]),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,101;
                                    ((t:num) EXP
                                     ((p:num) EXP (k:num) * (m:num) -
                                      1) ==
                                     1)
                                    ((num_mod:num->num->num->bool)
                                    ((p:num) EXP (k:num) * (m:num)))
                                    ==> ~(num_divides:num->num->bool)
                                         ((p:num) EXP 2)
                                         ((p:num) EXP (k:num) *
                                          (m:num)) /\
                                        (num_divides:num->num->bool)
                                        ((p:num) - 1)
                                        ((p:num) EXP (k:num) * (m:num) -
                                         1) [103]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP
        (NUMBER_RULE
           (parse_term "(a == 1) (mod (n * m)) ==> (a == 1) (mod n)"))))),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,102;
                                    ((num_coprime:num#num->bool)
                                     ((t:num),
                                      (p:num) EXP (k:num) * (m:num))
                                     ==> ((t:num) EXP
                                          ((p:num) EXP (k:num) *
                                           (m:num) -
                                           1) ==
                                          1)
                                         ((num_mod:num->num->num->bool)
                                         ((p:num) EXP (k:num) *
                                          (m:num))))
                                    ==> ~(num_divides:num->num->bool)
                                         ((p:num) EXP 2)
                                         ((p:num) EXP (k:num) *
                                          (m:num)) /\
                                        (num_divides:num->num->bool)
                                        ((p:num) - 1)
                                        ((p:num) EXP (k:num) * (m:num) -
                                         1) [104]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,86,103;
                                    ((num_coprime:num#num->bool)
                                     ((t:num),(n:num))
                                     ==> ((t:num) EXP ((n:num) - 1) ==
                                          1)
                                         ((num_mod:num->num->num->bool)
                                         (n:num)))
                                    ==> ~(num_divides:num->num->bool)
                                         ((p:num) EXP 2)
                                         (n:num) /\
                                        (num_divides:num->num->bool)
                                        ((p:num) - 1)
                                        ((n:num) - 1) [105]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "n"),6,17,16,44,48,47,50,54,58,61,64,63,69,72,74,78,77,104;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "t:num")))),6,17,16,15,44,48,47,50,54,58,61,64,63,69,72,74,78,77,105;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,17,16,15,44,48,47,50,54,58,61,64,63,69,72,74,76;
                                !(x:num).
                                    ((x:num) == (g:num))
                                    ((num_mod:num->num->num->bool)
                                    ((p:num) EXP (k:num))) /\
                                    ((x:num) == 1)
                                    ((num_mod:num->num->num->bool)
                                    (m:num))
                                    ==> ~(num_divides:num->num->bool)
                                         ((p:num) EXP 2)
                                         (n:num) /\
                                        (num_divides:num->num->bool)
                                        ((p:num) - 1)
                                        ((n:num) - 1) [106]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "t:num")),6,17,16,15,44,48,47,50,54,58,61,64,63,69,72,74,75;
                                ((num_coprime:num#num->bool)
                                 ((p:num) EXP (k:num),(m:num))
                                 ==> (?(x:num).
                                          ((x:num) == (g:num))
                                          ((num_mod:num->num->num->bool)
                                          ((p:num) EXP (k:num))) /\
                                          ((x:num) == 1)
                                          ((num_mod:num->num->num->bool)
                                          (m:num))))
                                ==> ~(num_divides:num->num->bool)
                                     ((p:num) EXP 2)
                                     (n:num) /\
                                    (num_divides:num->num->bool)
                                    ((p:num) - 1)
                                    ((n:num) - 1) [107]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [COPRIME_LEXP; LEFT_IMP_EXISTS_THM]),6,17,16,15,44,48,47,50,54,58,61,64,63,69,72,74,106;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "p EXP k";
     parse_term "m:num";
     parse_term "g:num";
     parse_term "1"] CHINESE_REMAINDER_USUAL)),6,17,16,15,44,48,47,50,54,58,61,64,63,69,72,74,107;
                              (p:num) = 0 /\ ~((k:num) = 0) \/
                              (num_coprime:num#num->bool)
                              ((p:num),(g:num)) \/
                              (k:num) = 0
                              ==> ~(num_divides:num->num->bool)
                                   ((p:num) EXP 2)
                                   (n:num) /\
                                  (num_divides:num->num->bool)
                                  ((p:num) - 1)
                                  ((n:num) - 1) [108]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,17,16,15,44,48,47,50,54,58,61,64,63,69,72,73;
                              (p:num) EXP (k:num) = 0 \/
                              (num_coprime:num#num->bool)
                              ((p:num) EXP (k:num),(g:num))
                              ==> ~(num_divides:num->num->bool)
                                   ((p:num) EXP 2)
                                   (n:num) /\
                                  (num_divides:num->num->bool)
                                  ((p:num) - 1)
                                  ((n:num) - 1) [109]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXP_EQ_0; COPRIME_LEXP; ARITH_EQ]),6,17,16,15,44,48,47,50,54,58,61,64,63,69,72,108;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP PRIMITIVE_ROOT_IMP_COPRIME))),6,17,16,15,44,48,47,50,54,58,61,64,63,69,72,109;
                            (?(x:num).
                                 (order:num->num->num)
                                 ((p:num) EXP (k:num))
                                 (x:num) =
                                 (phi:num->num) ((p:num) EXP (k:num)))
                            ==> ~(num_divides:num->num->bool)
                                 ((p:num) EXP 2)
                                 (n:num) /\
                                (num_divides:num->num->bool)
                                ((p:num) - 1)
                                ((n:num) - 1) [110]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "g:num"))),6,17,16,15,44,48,47,50,54,58,61,64,63,69,71;
                            ((p:num) EXP (k:num) = 0 \/
                             (p:num) EXP (k:num) = 2 \/
                             (p:num) EXP (k:num) = 4 \/
                             (?(p':num) (k':num).
                                  (prime:num->bool) (p':num) /\
                                  3 <= (p':num) /\
                                  ((p:num) EXP (k:num) =
                                   (p':num) EXP (k':num) \/
                                   (p:num) EXP (k:num) =
                                   2 * (p':num) EXP (k':num)))
                             ==> (?(x:num).
                                      (order:num->num->num)
                                      ((p:num) EXP (k:num))
                                      (x:num) =
                                      (phi:num->num)
                                      ((p:num) EXP (k:num))))
                            ==> ~(num_divides:num->num->bool)
                                 ((p:num) EXP 2)
                                 (n:num) /\
                                (num_divides:num->num->bool)
                                ((p:num) - 1)
                                ((n:num) - 1) [111]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),6,17,16,15,44,48,47,50,54,58,61,64,63,69,70,110;
                            ~(num_divides:num->num->bool)
                             ((p:num) EXP 2)
                             (n:num) /\
                            (num_divides:num->num->bool) ((p:num) - 1)
                            ((n:num) - 1) [112]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (snd (EQ_IMP_RULE (SPEC (parse_term "p EXP k") PRIMITIVE_ROOT_EXISTS)))),6,17,16,15,44,48,47,50,54,58,61,64,63,69,111;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),6,17,16,15,44,48,47,50,54,58,61,64,63,69,112;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(k = 0)") ASSUME_TAC),6,17,16,15,44,48,47,50,54,58,61,64,63,67,68;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,17,16,15,44,48,47,50,54,58,61,62;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "k = index p n")),6,17,16,15,44,48,47,50,54,58,60;
                    ((prime:num->bool) (p:num)
                     ==> (?(m:num).
                              (p:num) EXP
                              (index:num->num->num) (p:num) (n:num) *
                              (m:num) =
                              (n:num) /\
                              ((n:num) = 0 \/
                               (num_coprime:num#num->bool)
                               ((p:num),(m:num)))))
                    ==> ~(num_divides:num->num->bool) ((p:num) EXP 2)
                         (n:num) /\
                        (num_divides:num->num->bool) ((p:num) - 1)
                        ((n:num) - 1) [113]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LEFT_IMP_EXISTS_THM]),6,17,16,15,44,48,47,50,54,58,59;
                    ~(num_divides:num->num->bool) ((p:num) EXP 2)
                     (n:num) /\
                    (num_divides:num->num->bool) ((p:num) - 1)
                    ((n:num) - 1) [114]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "n:num"; parse_term "p:num"] INDEX_DECOMPOSITION_PRIME)),6,17,16,15,44,48,47,50,54,58,113;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),6,17,16,15,44,48,47,50,54,58,114;
                  ~(num_divides:num->num->bool) ((p:num) EXP 2) (n:num) /\
                  (num_divides:num->num->bool) ((p:num) - 1)
                  ((n:num) - 1) [115]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "p = 1")),6,17,16,15,44,48,47,50,54,55,57;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),6,17,16,15,44,48,47,50,54,115;
                ~(num_divides:num->num->bool) ((p:num) EXP 2) (n:num) /\
                (num_divides:num->num->bool) ((p:num) - 1)
                ((n:num) - 1) [116]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "p = 0")),6,17,16,15,44,48,47,50,51,53;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),6,17,16,15,44,48,47,50,116;
              ~(ODD:num->bool) (p:num)
              ==> ~(num_divides:num->num->bool) ((p:num) EXP 2) (n:num) /\
                  (num_divides:num->num->bool) ((p:num) - 1)
                  ((n:num) - 1) [117]
              proof
                assume ~(ODD:num->bool) (p:num) [118];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIVIDES_TRANS; DIVIDES_2; NOT_ODD]),6,17,16,15,44,48,47,118;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "ODD p")),6,17,16,15,44,48,47,49,117;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),6,17,16,15,44,46;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "p:num")),6,17,16,15,44,45;
        (ODD:num->bool) (n:num) /\
        ((ODD:num->bool) (n:num)
         ==> (!(p:num).
                  (prime:num->bool) (p:num) /\
                  (num_divides:num->num->bool) (p:num) (n:num)
                  ==> ~(num_divides:num->num->bool) ((p:num) EXP 2)
                       (n:num) /\
                      (num_divides:num->num->bool) ((p:num) - 1)
                      ((n:num) - 1))) [119]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),6,17,16,15,42,43;
        (ODD:num->bool) (n:num) /\
        (!(p:num).
             (prime:num->bool) (p:num) /\
             (num_divides:num->num->bool) (p:num) (n:num)
             ==> ~(num_divides:num->num->bool) ((p:num) EXP 2) (n:num) /\
                 (num_divides:num->num->bool) ((p:num) - 1)
                 ((n:num) - 1)) [120]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "p /\\ (p ==> q) ==> p /\\ q"))),6,17,16,15,119;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,17,16,15,120;
      2 <= (n:num) /\
      ~(prime:num->bool) (n:num) /\
      (!(a:num).
           (num_coprime:num#num->bool) ((a:num),(n:num))
           ==> ((a:num) EXP ((n:num) - 1) == 1)
               ((num_mod:num->num->num->bool) (n:num)))
      ==> 2 <= (n:num) /\
          ~(prime:num->bool) (n:num) /\
          (ODD:num->bool) (n:num) /\
          (!(p:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n:num)
               ==> ~(num_divides:num->num->bool) ((p:num) EXP 2)
                    (n:num) /\
                   (num_divides:num->num->bool) ((p:num) - 1)
                   ((n:num) - 1)) [121]
        by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),6,14;
      (!(p:num).
           (prime:num->bool) (p:num) /\
           (num_divides:num->num->bool) (p:num) (n:num)
           ==> ~(num_divides:num->num->bool) ((p:num) EXP 2) (n:num) /\
               (num_divides:num->num->bool) ((p:num) - 1) ((n:num) - 1))
      ==> (ODD:num->bool) (n:num)
      ==> ~(prime:num->bool) (n:num)
      ==> 2 <= (n:num)
      ==> 2 <= (n:num) /\
          ~(prime:num->bool) (n:num) /\
          (!(a:num).
               ((a:num) EXP (n:num) == (a:num))
               ((num_mod:num->num->num->bool) (n:num))) [122]
      proof
        assume !(p:num).
                   (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (n:num)
                   ==> ~(num_divides:num->num->bool) ((p:num) EXP 2)
                        (n:num) /\
                       (num_divides:num->num->bool) ((p:num) - 1)
                       ((n:num) - 1) [123];
        assume (ODD:num->bool) (n:num) [124];
        assume ~(prime:num->bool) (n:num) [125];
        assume 2 <= (n:num) [126];
        !(a:num).
            ((a:num) EXP (n:num) == (a:num))
            ((num_mod:num->num->num->bool) (n:num)) [127]
        proof
          let a be num;
          !(b:num).
              (a:num) EXP (n:num) = (b:num)
              ==> ((b:num) == (a:num))
                  ((num_mod:num->num->num->bool) (n:num)) [128]
          proof
            let b be num;
            assume (a:num) EXP (n:num) = (b:num) [129];
            !(a':num) (b':num).
                1 < (a':num) /\
                1 < (b':num) /\
                (num_coprime:num#num->bool) ((a':num),(b':num)) /\
                ((num_divides:num->num->bool) (a':num) (n:num)
                 ==> ((b:num) == (a:num))
                     ((num_mod:num->num->num->bool) (a':num))) /\
                ((num_divides:num->num->bool) (b':num) (n:num)
                 ==> ((b:num) == (a:num))
                     ((num_mod:num->num->num->bool) (b':num)))
                ==> (num_divides:num->num->bool) ((a':num) * (b':num))
                    (n:num)
                ==> ((b:num) == (a:num))
                    ((num_mod:num->num->num->bool)
                    ((a':num) * (b':num))) [130]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIVIDES_LMUL2; DIVIDES_RMUL2; CONG_CHINESE]),6,126,125,124,123,129;
            !(p:num) (k:num).
                (prime:num->bool) (p:num)
                ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
                    (n:num)
                ==> ((b:num) == (a:num))
                    ((num_mod:num->num->num->bool)
                    ((p:num) EXP (k:num))) [131]
            proof
              let p k be num;
              (prime:num->bool) (p:num)
              ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
                  (n:num)
              ==> ((b:num) == (a:num))
                  ((num_mod:num->num->num->bool) ((p:num) EXP (k:num))) [132]
              proof
                assume (prime:num->bool) (p:num) [133];
                (k:num) = 0
                ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
                    (n:num)
                ==> ((b:num) == (a:num))
                    ((num_mod:num->num->num->bool)
                    ((p:num) EXP (k:num))) [134]
                proof
                  assume (k:num) = 0 [135];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [EXP; CONG_MOD_1]),6,126,125,124,123,129,133,135;
                ~((k:num) = 0)
                ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
                    (n:num)
                ==> ((b:num) == (a:num))
                    ((num_mod:num->num->num->bool)
                    ((p:num) EXP (k:num))) [136]
                proof
                  assume ~((k:num) = 0) [137];
                  (k:num) = 1
                  ==> (num_divides:num->num->bool)
                      ((p:num) EXP (k:num))
                      (n:num)
                  ==> ((b:num) == (a:num))
                      ((num_mod:num->num->num->bool)
                      ((p:num) EXP (k:num))) [138]
                  proof
                    assume (k:num) = 1 [139];
                    (num_divides:num->num->bool) (p:num) (n:num)
                    ==> ((b:num) == (a:num))
                        ((num_mod:num->num->num->bool) (p:num)) [140]
                    proof
                      assume (num_divides:num->num->bool) (p:num)
                             (n:num) [141];
                      (num_divides:num->num->bool) ((p:num) - 1)
                      ((n:num) - 1)
                      ==> ~(num_divides:num->num->bool) ((p:num) EXP 2)
                           (n:num)
                      ==> ((b:num) == (a:num))
                          ((num_mod:num->num->num->bool) (p:num)) [142]
                      proof
                        assume (num_divides:num->num->bool)
                               ((p:num) - 1)
                               ((n:num) - 1) [143];
                        assume ~(num_divides:num->num->bool)
                                ((p:num) EXP 2)
                                (n:num) [144];
                        (num_coprime:num#num->bool) ((a:num),(p:num))
                        ==> ((b:num) == (a:num))
                            ((num_mod:num->num->num->bool) (p:num)) [145]
                        proof
                          assume (num_coprime:num#num->bool)
                                 ((a:num),(p:num)) [146];
                          (b:num) =
                          (a:num) EXP (SUC:num->num) ((n:num) - 1) [147]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [ARITH_RULE (parse_term "~(n = 0) ==> SUC(n - 1) = n")]),6,126,125,124,129,133,137,139,141,144,143,146;
                          (b:num) = (a:num) * (a:num) EXP ((n:num) - 1) [148]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM (CONJUNCT2 EXP)]),6,126,125,124,129,133,137,139,141,144,143,146,147;
                          !(x:num).
                              (n:num) - 1 = ((p:num) - 1) * (x:num)
                              ==> ((a:num) EXP
                                   ((p:num) - 1) EXP
                                   (x:num) ==
                                   1)
                                  ((num_mod:num->num->num->bool)
                                  (p:num)) [149]
                          proof
                            let x be num;
                            assume (n:num) - 1 =
                                   ((p:num) - 1) * (x:num) [150];
                            ((a:num) EXP ((p:num) - 1) == 1)
                            ((num_mod:num->num->num->bool) (p:num)) [151]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [FERMAT_LITTLE_PRIME]),6,126,125,124,129,133,137,139,141,144,146,150;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONG_EXP_1),6,126,125,124,129,133,137,139,141,144,146,150,151;
                          (num_divides:num->num->bool) ((p:num) - 1)
                          ((n:num) - 1)
                          ==> ((a:num) EXP ((n:num) - 1) == 1)
                              ((num_mod:num->num->num->bool) (p:num)) [152]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [divides; LEFT_IMP_EXISTS_THM; GSYM EXP_EXP]),6,126,125,124,129,133,137,139,141,144,146,149;
                          ((a:num) EXP ((n:num) - 1) == 1)
                          ((num_mod:num->num->num->bool) (p:num)) [153]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "p - 1 divides n - 1")),6,126,125,124,129,133,137,139,141,144,143,146,152;
                          ((a:num) * (a:num) EXP ((n:num) - 1) ==
                           (a:num))
                          ((num_mod:num->num->num->bool) (p:num)) [154]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (NUMBER_RULE (parse_term "(b == 1) (mod n) ==> (a * b == a) (mod n)"))),6,126,125,124,129,133,137,139,141,144,143,146,153;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "b = a * a EXP (n - 1)") SUBST1_TAC),6,126,125,124,129,133,137,139,141,144,143,146,148,154;
                        ~(num_coprime:num#num->bool) ((a:num),(p:num))
                        ==> ((b:num) == (a:num))
                            ((num_mod:num->num->num->bool) (p:num)) [155]
                        proof
                          assume ~(num_coprime:num#num->bool)
                                  ((a:num),(p:num)) [156];
                          (num_divides:num->num->bool) (p:num) (a:num) [157]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_COPRIME_EQ; COPRIME_SYM]),6,126,125,124,129,133,137,139,141,144,143,156;
                          (num_divides:num->num->bool) (p:num) (a:num) /\
                          (num_divides:num->num->bool) (p:num)
                          ((a:num) EXP (n:num)) [158]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [PRIME_DIVEXP_EQ]),6,126,125,124,129,133,137,139,141,144,143,156,157;
                          (num_divides:num->num->bool) (p:num) (a:num) /\
                          (num_divides:num->num->bool) (p:num) (b:num) [159]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "b"),6,126,125,124,129,133,137,139,141,144,143,156,158;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (NUMBER_RULE
     (parse_term "p divides a /\\ p divides b ==> (b:num == a) (mod p)"))),6,126,125,124,129,133,137,139,141,144,143,156,159;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "coprime(a:num,p)")),6,126,125,124,129,133,137,139,141,144,143,145,155;
                      ~(num_divides:num->num->bool) ((p:num) EXP 2)
                       (n:num) /\
                      (num_divides:num->num->bool) ((p:num) - 1)
                      ((n:num) - 1)
                      ==> ((b:num) == (a:num))
                          ((num_mod:num->num->num->bool) (p:num)) [160]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,126,125,124,129,133,137,139,141,142;
                      ((prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (n:num)
                       ==> ~(num_divides:num->num->bool)
                            ((p:num) EXP 2)
                            (n:num) /\
                           (num_divides:num->num->bool) ((p:num) - 1)
                           ((n:num) - 1))
                      ==> ((b:num) == (a:num))
                          ((num_mod:num->num->num->bool) (p:num)) [161]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,126,125,124,129,133,137,139,141,160;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "p:num")))),6,126,125,124,123,129,133,137,139,141,161;
                    (num_divides:num->num->bool) ((p:num) EXP (k:num))
                    (n:num)
                    ==> ((b:num) == (a:num))
                        ((num_mod:num->num->num->bool)
                        ((p:num) EXP (k:num))) [162]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [EXP_1]),6,126,125,124,123,129,133,137,139,140;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),6,126,125,124,123,129,133,137,139,162;
                  ~((k:num) = 1)
                  ==> (num_divides:num->num->bool)
                      ((p:num) EXP (k:num))
                      (n:num)
                  ==> ((b:num) == (a:num))
                      ((num_mod:num->num->num->bool)
                      ((p:num) EXP (k:num))) [163]
                  proof
                    assume ~((k:num) = 1) [164];
                    2 <= (k:num) [165]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),6,126,125,124,129,133,137,164;
                    (num_divides:num->num->bool) ((p:num) EXP 2)
                    ((p:num) EXP (k:num)) [166]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_EXP_LE_IMP),6,126,125,124,129,133,137,164,165;
                    (num_divides:num->num->bool) ((p:num) EXP (k:num))
                    (n:num)
                    ==> (num_divides:num->num->bool) ((p:num) EXP 2)
                        (n:num) [167]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] DIVIDES_TRANS)),6,126,125,124,129,133,137,164,166;
                    1 <= (k:num) [168]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),6,126,125,124,129,133,137,164;
                    (num_divides:num->num->bool) ((p:num) EXP 1)
                    ((p:num) EXP (k:num)) [169]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_EXP_LE_IMP),6,126,125,124,129,133,137,164,168;
                    (num_divides:num->num->bool) ((p:num) EXP (k:num))
                    (n:num)
                    ==> (num_divides:num->num->bool) ((p:num) EXP 1)
                        (n:num) [170]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] DIVIDES_TRANS)),6,126,125,124,129,133,137,164,169;
                    ((num_divides:num->num->bool) ((p:num) EXP (k:num))
                     (n:num)
                     ==> (num_divides:num->num->bool) ((p:num) EXP 2)
                         (n:num)) /\
                    ((num_divides:num->num->bool) ((p:num) EXP (k:num))
                     (n:num)
                     ==> (num_divides:num->num->bool) ((p:num) EXP 1)
                         (n:num)) [171]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,126,125,124,129,133,137,164,167,170;
                    ((num_divides:num->num->bool) ((p:num) EXP (k:num))
                     (n:num)
                     ==> (num_divides:num->num->bool) ((p:num) EXP 2)
                         (n:num)) /\
                    ((num_divides:num->num->bool) ((p:num) EXP (k:num))
                     (n:num)
                     ==> (num_divides:num->num->bool) (p:num) (n:num)) [172]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) ((o) RAND_CONV RAND_CONV) LAND_CONV) [GSYM EXP_1]),6,126,125,124,129,133,137,164,171;
                    ((num_divides:num->num->bool) (p:num) (n:num)
                     ==> ~(num_divides:num->num->bool) ((p:num) EXP 2)
                          (n:num) /\
                         (num_divides:num->num->bool) ((p:num) - 1)
                         ((n:num) - 1))
                    ==> (num_divides:num->num->bool)
                        ((p:num) EXP (k:num))
                        (n:num)
                    ==> ((b:num) == (a:num))
                        ((num_mod:num->num->num->bool)
                        ((p:num) EXP (k:num))) [173]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(dk ==> d2) /\\ (dk ==> d)\n        ==> (d ==> ~d2 /\\ p) ==> dk ==> q"))),6,126,125,124,129,133,137,164,172;
                    ((prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n:num)
                     ==> ~(num_divides:num->num->bool) ((p:num) EXP 2)
                          (n:num) /\
                         (num_divides:num->num->bool) ((p:num) - 1)
                         ((n:num) - 1))
                    ==> (num_divides:num->num->bool)
                        ((p:num) EXP (k:num))
                        (n:num)
                    ==> ((b:num) == (a:num))
                        ((num_mod:num->num->num->bool)
                        ((p:num) EXP (k:num))) [174]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,126,125,124,129,133,137,164,173;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "p:num")))),6,126,125,124,123,129,133,137,164,174;
                  (num_divides:num->num->bool) ((p:num) EXP (k:num))
                  (n:num)
                  ==> ((b:num) == (a:num))
                      ((num_mod:num->num->num->bool)
                      ((p:num) EXP (k:num))) [175]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "k = 1")),6,126,125,124,123,129,133,137,138,163;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [EXP; CONG_MOD_1]),6,126,125,124,123,129,133,137,175;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "k = 0")),6,126,125,124,123,129,133,134,136;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),6,126,125,124,123,129,132;
            (!(a':num) (b':num).
                 1 < (a':num) /\
                 1 < (b':num) /\
                 (num_coprime:num#num->bool) ((a':num),(b':num)) /\
                 ((num_divides:num->num->bool) (a':num) (n:num)
                  ==> ((b:num) == (a:num))
                      ((num_mod:num->num->num->bool) (a':num))) /\
                 ((num_divides:num->num->bool) (b':num) (n:num)
                  ==> ((b:num) == (a:num))
                      ((num_mod:num->num->num->bool) (b':num)))
                 ==> (num_divides:num->num->bool) ((a':num) * (b':num))
                     (n:num)
                 ==> ((b:num) == (a:num))
                     ((num_mod:num->num->num->bool)
                     ((a':num) * (b':num)))) /\
            (!(p:num) (k:num).
                 (prime:num->bool) (p:num)
                 ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
                     (n:num)
                 ==> ((b:num) == (a:num))
                     ((num_mod:num->num->num->bool)
                     ((p:num) EXP (k:num)))) [176]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,126,125,124,123,129,130,131;
            ((num_divides:num->num->bool) 0 (n:num)
             ==> ((b:num) == (a:num)) ((num_mod:num->num->num->bool) 0)) /\
            (!(a':num) (b':num).
                 1 < (a':num) /\
                 1 < (b':num) /\
                 (num_coprime:num#num->bool) ((a':num),(b':num)) /\
                 ((num_divides:num->num->bool) (a':num) (n:num)
                  ==> ((b:num) == (a:num))
                      ((num_mod:num->num->num->bool) (a':num))) /\
                 ((num_divides:num->num->bool) (b':num) (n:num)
                  ==> ((b:num) == (a:num))
                      ((num_mod:num->num->num->bool) (b':num)))
                 ==> (num_divides:num->num->bool) ((a':num) * (b':num))
                     (n:num)
                 ==> ((b:num) == (a:num))
                     ((num_mod:num->num->num->bool)
                     ((a':num) * (b':num)))) /\
            (!(p:num) (k:num).
                 (prime:num->bool) (p:num)
                 ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
                     (n:num)
                 ==> ((b:num) == (a:num))
                     ((num_mod:num->num->num->bool)
                     ((p:num) EXP (k:num)))) [177]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [DIVIDES_ZERO]),6,126,125,124,123,129,176;
            !(m:num).
                (num_divides:num->num->bool) (m:num) (n:num)
                ==> ((b:num) == (a:num))
                    ((num_mod:num->num->num->bool) (m:num)) [178]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INDUCT_COPRIME_ALT),6,126,125,124,123,129,177;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "!m:num. m divides n ==> (b == a) (mod m)")
  (fun th -> MESON_TAC [th; DIVIDES_REFL])),6,126,125,124,123,129,178;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "b = a EXP n")),6,126,125,124,123,128;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,126,125,124,123,127;
      2 <= (n:num) /\
      ~(prime:num->bool) (n:num) /\
      (ODD:num->bool) (n:num) /\
      (!(p:num).
           (prime:num->bool) (p:num) /\
           (num_divides:num->num->bool) (p:num) (n:num)
           ==> ~(num_divides:num->num->bool) ((p:num) EXP 2) (n:num) /\
               (num_divides:num->num->bool) ((p:num) - 1) ((n:num) - 1))
      ==> 2 <= (n:num) /\
          ~(prime:num->bool) (n:num) /\
          (!(a:num).
               ((a:num) EXP (n:num) == (a:num))
               ((num_mod:num->num->num->bool) (n:num))) [179]
        by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),6,122;
      (2 <= (n:num) /\
       ~(prime:num->bool) (n:num) /\
       (!(a:num).
            ((a:num) EXP (n:num) == (a:num))
            ((num_mod:num->num->num->bool) (n:num)))
       ==> 2 <= (n:num) /\
           ~(prime:num->bool) (n:num) /\
           (!(a:num).
                (num_coprime:num#num->bool) ((a:num),(n:num))
                ==> ((a:num) EXP ((n:num) - 1) == 1)
                    ((num_mod:num->num->num->bool) (n:num)))) /\
      (2 <= (n:num) /\
       ~(prime:num->bool) (n:num) /\
       (!(a:num).
            (num_coprime:num#num->bool) ((a:num),(n:num))
            ==> ((a:num) EXP ((n:num) - 1) == 1)
                ((num_mod:num->num->num->bool) (n:num)))
       ==> 2 <= (n:num) /\
           ~(prime:num->bool) (n:num) /\
           (ODD:num->bool) (n:num) /\
           (!(p:num).
                (prime:num->bool) (p:num) /\
                (num_divides:num->num->bool) (p:num) (n:num)
                ==> ~(num_divides:num->num->bool) ((p:num) EXP 2)
                     (n:num) /\
                    (num_divides:num->num->bool) ((p:num) - 1)
                    ((n:num) - 1))) /\
      (2 <= (n:num) /\
       ~(prime:num->bool) (n:num) /\
       (ODD:num->bool) (n:num) /\
       (!(p:num).
            (prime:num->bool) (p:num) /\
            (num_divides:num->num->bool) (p:num) (n:num)
            ==> ~(num_divides:num->num->bool) ((p:num) EXP 2) (n:num) /\
                (num_divides:num->num->bool) ((p:num) - 1)
                ((n:num) - 1))
       ==> 2 <= (n:num) /\
           ~(prime:num->bool) (n:num) /\
           (!(a:num).
                ((a:num) EXP (n:num) == (a:num))
                ((num_mod:num->num->num->bool) (n:num)))) [180]
        by MIZ3_HOL_BRANCHES [""] 3 (REPEAT CONJ_TAC),6,13,121,179;
      (2 <= (n:num) /\
       ~(prime:num->bool) (n:num) /\
       (!(a:num).
            (num_coprime:num#num->bool) ((a:num),(n:num))
            ==> ((a:num) EXP ((n:num) - 1) == 1)
                ((num_mod:num->num->num->bool) (n:num)))) =
      (2 <= (n:num) /\
       ~(prime:num->bool) (n:num) /\
       (!(a:num).
            ((a:num) EXP (n:num) == (a:num))
            ((num_mod:num->num->num->bool) (n:num)))) /\
      (2 <= (n:num) /\
       ~(prime:num->bool) (n:num) /\
       (!(a:num).
            (num_coprime:num#num->bool) ((a:num),(n:num))
            ==> ((a:num) EXP ((n:num) - 1) == 1)
                ((num_mod:num->num->num->bool) (n:num)))) =
      (2 <= (n:num) /\
       ~(prime:num->bool) (n:num) /\
       (ODD:num->bool) (n:num) /\
       (!(p:num).
            (prime:num->bool) (p:num) /\
            (num_divides:num->num->bool) (p:num) (n:num)
            ==> ~(num_divides:num->num->bool) ((p:num) EXP 2) (n:num) /\
                (num_divides:num->num->bool) ((p:num) - 1)
                ((n:num) - 1))) [181]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(q ==> p) /\\ (p ==> r) /\\ (r ==> q) ==> (p <=> q) /\\ (p <=> r)"))),6,180;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ARITH]),6,181;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),3,5;
  (!(n:num).
       (carmichael_number:num->bool) (n:num) =
       (2 <= (n:num) /\
        ~(prime:num->bool) (n:num) /\
        (!(a:num).
             ((a:num) EXP (n:num) == (a:num))
             ((num_mod:num->num->num->bool) (n:num))))) /\
  (!(n:num).
       (carmichael_number:num->bool) (n:num) =
       (2 <= (n:num) /\
        ~(prime:num->bool) (n:num) /\
        (ODD:num->bool) (n:num) /\
        (!(p:num).
             (prime:num->bool) (p:num) /\
             (num_divides:num->num->bool) (p:num) (n:num)
             ==> ~(num_divides:num->num->bool) ((p:num) EXP 2) (n:num) /\
                 (num_divides:num->num->bool) ((p:num) - 1)
                 ((n:num) - 1)))) [182]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [carmichael_number; fermat_pseudoprime; AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!n. carmichael_number n <=>\n        2 <= n /\\ ~prime n /\\ !a. (a EXP n == a) (mod n)) /\\\n   (!n. carmichael_number n <=>\n        2 <= n /\\ ~prime n /\\ ODD n /\\\n        !p. prime p /\\ p divides n\n            ==> ~(p EXP 2 divides n) /\\ (p - 1) divides (n - 1))") (ACCEPT_TAC o CONJUNCT2)),182;
|miz}));;

let CARMICHAEL_NUMBER_KORSELT = Miz3_inline.prove
 (`!n. carmichael_number n <=>
        2 <= n /\ ~prime n /\ ODD n /\ squarefree n /\
        !p. prime p /\ p divides n ==> (p - 1) divides (n - 1)`,
  ("@binding:Examples/pseudoprime.ml:163:4:CARMICHAEL_NUMBER_KORSELT:0", {miz|!n. (carmichael_number n <=>
2 <= n /\
~prime n /\
ODD n /\
squarefree n /\
(forall p. prime p /\ p divides n ==> p - 1 divides n - 1)) by (REWRITE_TAC [CARMICHAEL_NUMBER_KORSELT_ALT; SQUAREFREE_PRIME_DIVISOR] THEN MESON_TAC []);
|miz}));;

let CARMICHAEL_NUMBER_IMP_ODD = Miz3_inline.prove
 (`!n. carmichael_number n ==> ODD n`,
  ("@binding:Examples/pseudoprime.ml:170:4:CARMICHAEL_NUMBER_IMP_ODD:0", {miz|forall n. carmichael_number n ==> ODD n by SIMP_TAC [CARMICHAEL_NUMBER_KORSELT];
|miz}));;

let CARMICHAEL_NUMBER_IMP_SQUAREFREE = Miz3_inline.prove
 (`!n. carmichael_number n ==> squarefree n`,
  ("@binding:Examples/pseudoprime.ml:174:4:CARMICHAEL_NUMBER_IMP_SQUAREFREE:0", {miz|forall n. carmichael_number n ==> squarefree n by SIMP_TAC [CARMICHAEL_NUMBER_KORSELT];
|miz}));;

let CARMICHAEL_NUMBER_IMP_NZ = Miz3_inline.prove
 (`!n. carmichael_number n ==> ~(n = 0)`,
  ("@binding:Examples/pseudoprime.ml:178:4:CARMICHAEL_NUMBER_IMP_NZ:0", {miz|forall n. carmichael_number n ==> ~(n = 0) by MESON_TAC [CARMICHAEL_NUMBER_IMP_ODD; ODD];
|miz}));;

let CARMICHAEL_NUMBER_IMP_TRIPLET = Miz3_inline.prove
 (`!n. carmichael_number n ==> CARD {p | prime p /\ p divides n} >= 3`,
  ("@binding:Examples/pseudoprime.ml:182:4:CARMICHAEL_NUMBER_IMP_TRIPLET:0", {miz|!(n:num).
    (carmichael_number:num->bool) (n:num)
    ==> (CARD:(num->bool)->num)
        {(p:num) | (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (n:num)} >=
        3 [1]
proof
  let n be num;
  assume (carmichael_number:num->bool) (n:num) [2];
  {(p:num) | (prime:num->bool) (p:num) /\
             (num_divides:num->num->bool) (p:num) (n:num)} =
  {}
  ==> (F:bool) [3]
  proof
    assume {(p:num) | (prime:num->bool) (p:num) /\
                      (num_divides:num->num->bool) (p:num) (n:num)} =
           {} [4];
    2 <= (n:num) /\
    ~(prime:num->bool) (n:num) /\
    (!(a:num).
         (num_coprime:num#num->bool) ((a:num),(n:num))
         ==> (fermat_pseudoprime:num->num->bool) (a:num) (n:num))
    ==> ~(~((n:num) = 0) /\ 1 = (n:num)) [5]
      by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),4;
    ~(~((n:num) = 0) /\ 1 = (n:num)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [carmichael_number]))),2,4,5;
    (squarefree:num->bool) (n:num) ==> (F:bool) [7] by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [SQUAREFREE_EXPAND_EQ;
  NPRODUCT_CLAUSES;
  FINITE_INSERT;
  FINITE_EMPTY;
  IN_INSERT;
  NOT_IN_EMPTY;
  MULT_CLAUSES]),2,4,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP CARMICHAEL_NUMBER_IMP_SQUAREFREE))),2,4,7;
  ~({(p:num) | (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n:num)} =
    {}) [8] by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),2,3;
  !(p:num).
      ~({(p:num) | (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (n:num)} =
        {(p:num)}) [9]
  proof
    let p be num;
    {(p:num) | (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n:num)} =
    {(p:num)}
    ==> (F:bool) [10]
    proof
      assume {(p:num) | (prime:num->bool) (p:num) /\
             (num_divides:num->num->bool) (p:num) (n:num)} =
             {(p:num)} [11];
      2 <= (n:num) /\
      ~(prime:num->bool) (n:num) /\
      (!(a:num).
           (num_coprime:num#num->bool) ((a:num),(n:num))
           ==> (fermat_pseudoprime:num->num->bool) (a:num) (n:num))
      ==> ~(~((n:num) = 0) /\ (p:num) = (n:num)) [12]
        by MIZ3_HOL_CONTEXT [""] (ASM SET_TAC []),11;
      ~(~((n:num) = 0) /\ (p:num) = (n:num)) [13]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [carmichael_number]))),2,11,12;
      (squarefree:num->bool) (n:num) ==> (F:bool) [14] by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [SQUAREFREE_EXPAND_EQ;
  NPRODUCT_CLAUSES;
  FINITE_INSERT;
  FINITE_EMPTY;
  IN_INSERT;
  NOT_IN_EMPTY;
  MULT_CLAUSES]),2,11,13;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP CARMICHAEL_NUMBER_IMP_SQUAREFREE))),2,11,14;
  qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),2,10;
  !(a:num).
      ~({(p:num) | (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (n:num)} =
        {(a:num)}) [15]
    by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "p:num")),2,9;
  !(p:num) (q:num).
      ~(~((p:num) = (q:num)) /\
        {(p:num) | (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (n:num)} =
        {(p:num), (q:num)}) [16]
  proof
    let p q be num;
    {(p:num) | (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n:num)} =
    {(p:num), (q:num)}
    ==> ~((p:num) = (q:num))
    ==> (F:bool) [17]
    proof
      assume {(p:num) | (prime:num->bool) (p:num) /\
                        (num_divides:num->num->bool) (p:num) (n:num)} =
             {(p:num), (q:num)} [18];
      assume ~((p:num) = (q:num)) [19];
      !(p:num) (n':num).
          ((carmichael_number:num->bool) (n:num) /\
           ~((p:num) = (n':num)) /\
           {(p:num) | (prime:num->bool) (p:num) /\
                      (num_divides:num->num->bool) (p:num) (n:num)} =
           {(p:num), (n':num)}
           ==> ~(~((n:num) = 0) /\ (n':num) * (p:num) = (n:num))) =
          ((carmichael_number:num->bool) (n:num) /\
           ~((n':num) = (p:num)) /\
           {(p:num) | (prime:num->bool) (p:num) /\
                      (num_divides:num->num->bool) (p:num) (n:num)} =
           {(n':num), (p:num)}
           ==> ~(~((n:num) = 0) /\ (n':num) * (p:num) = (n:num))) [20]
        from SET_TAC [];
      !(p:num) (n':num).
          ((carmichael_number:num->bool) (n:num) /\
           ~((p:num) = (n':num)) /\
           {(p:num) | (prime:num->bool) (p:num) /\
                      (num_divides:num->num->bool) (p:num) (n:num)} =
           {(p:num), (n':num)}
           ==> ~(~((n:num) = 0) /\ (p:num) * (n':num) = (n:num))) =
          ((carmichael_number:num->bool) (n:num) /\
           ~((n':num) = (p:num)) /\
           {(p:num) | (prime:num->bool) (p:num) /\
                      (num_divides:num->num->bool) (p:num) (n:num)} =
           {(n':num), (p:num)}
           ==> ~(~((n:num) = 0) /\ (n':num) * (p:num) = (n:num))) [21]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MULT_SYM]),20;
      !(p:num) (q:num).
          (p:num) < (q:num)
          ==> (carmichael_number:num->bool) (n:num) /\
              ~((p:num) = (q:num)) /\
              {(p:num) | (prime:num->bool) (p:num) /\
                         (num_divides:num->num->bool) (p:num) (n:num)} =
              {(p:num), (q:num)}
          ==> ~(~((n:num) = 0) /\ (p:num) * (q:num) = (n:num)) [22]
      proof
        let p q be num;
        (p:num) < (q:num)
        ==> (carmichael_number:num->bool) (n:num) /\
            ~((p:num) = (q:num)) /\
            {(p:num) | (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (n:num)} =
            {(p:num), (q:num)}
        ==> ~(~((n:num) = 0) /\ (p:num) * (q:num) = (n:num)) [23]
        proof
          assume (p:num) < (q:num) [24];
          (p:num) * (q:num) = (n:num)
          ==> ~((n:num) = 0)
          ==> {(p:num) | (prime:num->bool) (p:num) /\
                         (num_divides:num->num->bool) (p:num) (n:num)} =
              {(p:num), (q:num)}
          ==> ~((p:num) = (q:num))
          ==> (!(p:num).
                   (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (n:num)
                   ==> ~(num_divides:num->num->bool) ((p:num) EXP 2)
                        (n:num) /\
                       (num_divides:num->num->bool) ((p:num) - 1)
                       ((n:num) - 1))
          ==> (ODD:num->bool) (n:num)
          ==> ~(prime:num->bool) (n:num)
          ==> 2 <= (n:num)
          ==> (F:bool) [25]
          proof
            assume (p:num) * (q:num) = (n:num) [26];
            assume ~((n:num) = 0) [27];
            assume {(p:num) | (prime:num->bool) (p:num) /\
                              (num_divides:num->num->bool) (p:num)
                              (n:num)} =
                   {(p:num), (q:num)} [28];
            assume ~((p:num) = (q:num)) [29];
            assume !(p:num).
                       (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (n:num)
                       ==> ~(num_divides:num->num->bool)
                            ((p:num) EXP 2)
                            (n:num) /\
                           (num_divides:num->num->bool) ((p:num) - 1)
                           ((n:num) - 1) [30];
            assume (ODD:num->bool) (n:num) [31];
            assume ~(prime:num->bool) (n:num) [32];
            assume 2 <= (n:num) [33];
            (prime:num->bool) (q:num) /\
            (num_divides:num->num->bool) (q:num) (n:num) [34]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),24,33,32,31,29,28,27,26;
            (!(p:num). (prime:num->bool) (p:num) ==> ~((p:num) = 0))
            ==> ~((p:num) = 0) /\ ((p:num) = 0 \/ ~((q:num) = 0)) [35]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),24,33,32,31,29,28,27,26;
            ~((p:num) = 0) /\ ((p:num) = 0 \/ ~((q:num) = 0)) [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC PRIME_IMP_NZ),24,33,32,31,29,28,27,26,35;
            ~((p:num) = 0) /\ (p:num) * 1 <= (p:num) * (q:num) [37]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LE_MULT_LCANCEL; ARITH_RULE (parse_term "1 <= q <=> ~(q = 0)")]),24,33,32,31,29,28,27,26,36;
            (p:num) * (q:num) - 1 =
            (p:num) * (q:num) - (p:num) * 1 + (p:num) - 1 [38]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE
     (parse_term "~(p = 0) /\\ p * 1 <= pq ==> pq - 1 = (pq - p * 1) + p - 1"))),24,33,32,31,29,28,27,26,37;
            (p:num) * (q:num) - 1 =
            (p:num) * ((q:num) - 1) + (p:num) - 1 [39]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_SUB_DISTRIB]),24,33,32,31,29,28,27,26,38;
            (n:num) - 1 = (p:num) * ((q:num) - 1) + (p:num) - 1 [40]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "n"),24,33,32,31,29,28,27,26,39;
            (prime:num->bool) (p:num) [41]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),24,33,32,31,29,28,27,26;
            2 <= (p:num) [42]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PRIME_GE_2),24,33,32,31,29,28,27,26,41;
            (prime:num->bool) (q:num) [43]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),24,33,32,31,29,28,27,26;
            2 <= (q:num) [44]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PRIME_GE_2),24,33,32,31,29,28,27,26,43;
            2 <= (p:num) /\ 2 <= (q:num) [45]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),24,33,32,31,29,28,27,26,42,44;
            2 <= (p:num) /\ 2 <= (q:num)
            ==> 1 <= (q:num) - 1 /\ (q:num) - 1 <= (p:num) - 1 \/
                (p:num) - 1 = 0
            ==> (F:bool) [46]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),24,33,32,31,29,28,27,26;
            1 <= (q:num) - 1 /\ (q:num) - 1 <= (p:num) - 1 \/
            (p:num) - 1 = 0
            ==> (F:bool) [47]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "2 <= p /\\ 2 <= q") MP_TAC),24,33,32,31,29,28,27,26,45,46;
            (num_divides:num->num->bool) ((q:num) - 1) ((p:num) - 1)
            ==> (F:bool) [48]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP DIVIDES_LE_STRONG))),24,33,32,31,29,28,27,26,47;
            (num_divides:num->num->bool) ((q:num) - 1)
            ((p:num) * ((q:num) - 1) + (p:num) - 1)
            ==> (F:bool) [49]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP
        (NUMBER_RULE (parse_term "(q:num) divides p * q + r ==> q divides r"))))),24,33,32,31,29,28,27,26,48;
            (num_divides:num->num->bool) ((q:num) - 1) ((n:num) - 1)
            ==> (F:bool) [50]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "n - 1 = p * (q - 1) + p - 1") SUBST1_TAC),24,33,32,31,29,28,27,26,40,49;
            ~(num_divides:num->num->bool) ((q:num) EXP 2) (n:num) /\
            (num_divides:num->num->bool) ((q:num) - 1) ((n:num) - 1)
            ==> (F:bool) [51]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC CONJUNCT2)),24,33,32,31,29,28,27,26,50;
            ((prime:num->bool) (q:num) /\
             (num_divides:num->num->bool) (q:num) (n:num)
             ==> ~(num_divides:num->num->bool) ((q:num) EXP 2) (n:num) /\
                 (num_divides:num->num->bool) ((q:num) - 1)
                 ((n:num) - 1))
            ==> (F:bool) [52]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),24,33,32,31,29,28,27,26,34,51;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "q:num")))),24,33,32,31,30,29,28,27,26,52;
          (2 <= (n:num) /\
           ~(prime:num->bool) (n:num) /\
           (ODD:num->bool) (n:num) /\
           (!(p:num).
                (prime:num->bool) (p:num) /\
                (num_divides:num->num->bool) (p:num) (n:num)
                ==> ~(num_divides:num->num->bool) ((p:num) EXP 2)
                     (n:num) /\
                    (num_divides:num->num->bool) ((p:num) - 1)
                    ((n:num) - 1))) /\
          ~((p:num) = (q:num)) /\
          {(p:num) | (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n:num)} =
          {(p:num), (q:num)}
          ==> ~(~((n:num) = 0) /\ (p:num) * (q:num) = (n:num)) [53]
            by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),24,25;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [CARMICHAEL_NUMBER_KORSELT_ALT]),24,53;
      qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),23;
      !(p:num) (n':num).
          (p:num) < (n':num)
          ==> (carmichael_number:num->bool) (n:num) /\
              ~((p:num) = (n':num)) /\
              {(p:num) | (prime:num->bool) (p:num) /\
                         (num_divides:num->num->bool) (p:num) (n:num)} =
              {(p:num), (n':num)}
          ==> ~(~((n:num) = 0) /\ (p:num) * (n':num) = (n:num)) [54]
        by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "p:num"; parse_term "q:num"]),22;
      (!(p:num) (n':num).
           ((carmichael_number:num->bool) (n:num) /\
            ~((p:num) = (n':num)) /\
            {(p:num) | (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (n:num)} =
            {(p:num), (n':num)}
            ==> ~(~((n:num) = 0) /\ (p:num) * (n':num) = (n:num))) =
           ((carmichael_number:num->bool) (n:num) /\
            ~((n':num) = (p:num)) /\
            {(p:num) | (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (n:num)} =
            {(n':num), (p:num)}
            ==> ~(~((n:num) = 0) /\ (n':num) * (p:num) = (n:num)))) /\
      (!(p:num) (n':num).
           (p:num) < (n':num)
           ==> (carmichael_number:num->bool) (n:num) /\
               ~((p:num) = (n':num)) /\
               {(p:num) | (prime:num->bool) (p:num) /\
                          (num_divides:num->num->bool) (p:num) (n:num)} =
               {(p:num), (n':num)}
           ==> ~(~((n:num) = 0) /\ (p:num) * (n':num) = (n:num))) [55]
        by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),21,54;
      (!(p:num).
           (carmichael_number:num->bool) (n:num) /\
           ~((p:num) = (p:num)) /\
           {(p:num) | (prime:num->bool) (p:num) /\
                      (num_divides:num->num->bool) (p:num) (n:num)} =
           {(p:num), (p:num)}
           ==> ~(~((n:num) = 0) /\ (p:num) * (p:num) = (n:num))) /\
      (!(p:num) (n':num).
           ((carmichael_number:num->bool) (n:num) /\
            ~((p:num) = (n':num)) /\
            {(p:num) | (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (n:num)} =
            {(p:num), (n':num)}
            ==> ~(~((n:num) = 0) /\ (p:num) * (n':num) = (n:num))) =
           ((carmichael_number:num->bool) (n:num) /\
            ~((n':num) = (p:num)) /\
            {(p:num) | (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (n:num)} =
            {(n':num), (p:num)}
            ==> ~(~((n:num) = 0) /\ (n':num) * (p:num) = (n:num)))) /\
      (!(p:num) (n':num).
           (p:num) < (n':num)
           ==> (carmichael_number:num->bool) (n:num) /\
               ~((p:num) = (n':num)) /\
               {(p:num) | (prime:num->bool) (p:num) /\
                          (num_divides:num->num->bool) (p:num) (n:num)} =
               {(p:num), (n':num)}
           ==> ~(~((n:num) = 0) /\ (p:num) * (n':num) = (n:num))) [56]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC []),55;
      !(p:num) (q:num).
          (carmichael_number:num->bool) (n:num) /\
          ~((p:num) = (q:num)) /\
          {(p:num) | (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n:num)} =
          {(p:num), (q:num)}
          ==> ~(~((n:num) = 0) /\ (p:num) * (q:num) = (n:num)) [57]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC WLOG_LT),56;
      (carmichael_number:num->bool) (n:num) /\
      ~((p:num) = (q:num)) /\
      {(p:num) | (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) (p:num) (n:num)} =
      {(p:num), (q:num)}
      ==> ~(~((n:num) = 0) /\ (p:num) * (q:num) = (n:num)) [58]
        by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY (fun t -> SPEC_TAC (t, t)) [parse_term "q:num"; parse_term "p:num"]),57;
      ~(~((n:num) = 0) /\ (p:num) * (q:num) = (n:num)) [59]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (POP_ASSUM_LIST ((o) ((o) MP_TAC (end_itlist CONJ)) rev)),2,19,18,58;
      (squarefree:num->bool) (n:num) ==> (F:bool) [60] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC
  [SQUAREFREE_EXPAND_EQ;
  NPRODUCT_CLAUSES;
  FINITE_INSERT;
  FINITE_EMPTY;
  IN_INSERT;
  NOT_IN_EMPTY;
  MULT_CLAUSES]),2,19,18,59;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP CARMICHAEL_NUMBER_IMP_SQUAREFREE))),2,19,18,60;
  qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),2,17;
  !(a:num) (a':num).
      ~(~((a:num) = (a':num)) /\
        {(p:num) | (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (n:num)} =
        {(a:num), (a':num)}) [61]
    by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY X_GEN_TAC [parse_term "p:num"; parse_term "q:num"]),2,16;
  ~({(p:num) | (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n:num)} =
    {}) /\
  (!(a:num).
       ~({(p:num) | (prime:num->bool) (p:num) /\
                    (num_divides:num->num->bool) (p:num) (n:num)} =
         {(a:num)})) /\
  (!(a:num) (a':num).
       ~(~((a:num) = (a':num)) /\
         {(p:num) | (prime:num->bool) (p:num) /\
                    (num_divides:num->num->bool) (p:num) (n:num)} =
         {(a:num), (a':num)})) [62]
    by MIZ3_HOL_BRANCHES [""] 3 (REPEAT CONJ_TAC),2,8,15,61;
  ~({(p:num) | (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n:num)} =
    {}) /\
  ~(?(a:num).
        {(p:num) | (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (n:num)} =
        {(a:num)}) /\
  ~(?(a:num) (a':num).
        ~((a:num) = (a':num)) /\
        {(p:num) | (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (n:num)} =
        {(a:num), (a':num)}) [63]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NOT_EXISTS_THM]),2,62;
  ~({(p:num) | (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n:num)} HAS_SIZE
    0) /\
  ~({(p:num) | (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n:num)} HAS_SIZE
    1) /\
  ~({(p:num) | (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n:num)} HAS_SIZE
    2) [64]
    by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC (ONCE_DEPTH_CONV HAS_SIZE_CONV)),2,63;
  ~((CARD:(num->bool)->num)
    {(p:num) | (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n:num)} =
    0) /\
  ~((CARD:(num->bool)->num)
    {(p:num) | (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n:num)} =
    1) /\
  ~((CARD:(num->bool)->num)
    {(p:num) | (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n:num)} =
    2) [65] by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC
  [MESON [HAS_SIZE] (parse_term "FINITE s ==> (CARD s = n <=> s HAS_SIZE n)");
  FINITE_SPECIAL_DIVISORS;
  CARMICHAEL_NUMBER_IMP_NZ]),2,64;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [ARITH_RULE (parse_term "n >= 3 <=> ~(n = 0) /\\ ~(n = 1) /\\ ~(n = 2)")]),2,65;
|miz}));;

let CARMICHAEL_NUMBER_PRIME_FACTOR_CONG_1 = Miz3_inline.prove_block
 (`!n p q.
        carmichael_number n /\
        prime p /\ p divides n /\
        prime q /\ q divides n
        ==> ~((q == 1) (mod p))`,
  ("@binding:Examples/pseudoprime.ml:220:4:CARMICHAEL_NUMBER_PRIME_FACTOR_CONG_1:0", {miz|proof
  now [sufficient]
    let q p n be num;
    assume carmichael_number n [hyp];
    assume prime p [hyp2];
    assume p divides n [hyp3];
    assume prime q [hyp4];
    assume q divides n [hyp5];
    assume (q == 1) (mod p) [hyp6];
    thus false
    proof
      now [sufficient2]
        assume 2 <= n [hyp7];
        assume ~prime n [hyp8];
        assume ODD n [hyp9];
        assume squarefree n [hyp10];
        assume forall p. prime p /\ p divides n ==> p - 1 divides n - 1 [hyp11];
        thus false
        proof
          prime q /\ q divides n ==> q - 1 divides n - 1 [fact] by SPEC `q:num`, hyp11;
          p divides q - 1 [fact2] by MATCH_MP CONG_1_DIVIDES, hyp6;
          ~(n == n + 1) (mod p) [sufficient9] by (REWRITE_TAC [NUMBER_RULE `(n == n + 1) (mod q) <=> q = 1`] THEN ASM_MESON_TAC [PRIME_1]), hyp2, hyp4, hyp5, hyp7, hyp8, hyp9, hyp10;
          (n - 1 + 1 == n + 1) (mod p) ==> false [sufficient8] by ASM_SIMP_TAC [ARITH_RULE `2 <= n ==> n - 1 + 1 = n`], hyp2, hyp4, hyp5, hyp7, hyp8, hyp9, hyp10, sufficient9;
          ~(p divides n /\ p divides q - 1 /\ q - 1 divides n - 1) [sufficient7] by DISCH_THEN
            ((o) MP_TAC
               (MATCH_MP
                  (NUMBER_RULE
                     `q divides n /\ q divides q' /\ q' divides n'
              ==> (n' + 1 == n + 1) (mod q)`))), hyp2, hyp4, hyp5, hyp7, hyp8, hyp9, hyp10, sufficient8;
          p divides n ==> p divides q - 1 ==> ~(q - 1 divides n - 1) [sufficient6] by REWRITE_TAC [TAUT `p ==> ~q <=> ~(p /\ q)`], sufficient7;
          p divides q - 1 ==> ~(q - 1 divides n - 1) [sufficient5] by MATCH_MP_TAC, sufficient6, hyp3;
          ~(q - 1 divides n - 1) [sufficient4] by MATCH_MP_TAC, sufficient5, fact2;
          (prime q /\ q divides n ==> q - 1 divides n - 1) ==> false [sufficient3] by ASM_REWRITE_TAC [], hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, sufficient4;
        qed by MATCH_MP_TAC, sufficient3, fact;
      end;
    qed by FIRST_X_ASSUM
      ((o) STRIP_ASSUME_TAC (GEN_REWRITE_RULE I [CARMICHAEL_NUMBER_KORSELT])), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient2;
  end;
qed by REPEAT STRIP_TAC, sufficient;
|miz}));;

let FERMAT_PSEUDOPRIME_IMP_COPRIME = Miz3_inline.prove_block
 (`!a n. fermat_pseudoprime a n ==> n = 0 \/ coprime(a,n)`,
  ("@binding:Examples/pseudoprime.ml:240:4:FERMAT_PSEUDOPRIME_IMP_COPRIME:0", {miz|proof
  let a n be num;
  cases;
  suppose n = 0 [case_hyp];
    cases;
    suppose n = 1 [case_hyp2];
    qed by ASM_REWRITE_TAC [COPRIME_1], case_hyp2;
    suppose ~(n = 1) [case_hyp3];
    qed by ASM_REWRITE_TAC [COPRIME_1], case_hyp;
  end;
  suppose ~(n = 0) [case_hyp4];
    cases;
    suppose n = 1 [case_hyp5];
    qed by ASM_REWRITE_TAC [COPRIME_1], case_hyp5;
    suppose ~(n = 1) [case_hyp6];
      fermat_pseudoprime a n ==> coprime (a,n) [sufficient]
      proof
        (a EXP (n - 1) == 1) (mod n) ==> coprime (a,n) [sufficient2]
        proof
          coprime (a EXP (n - 1),n) ==> coprime (a,n) [sufficient3]
          proof
            coprime (a,n) \/ n - 1 = 0 ==> coprime (a,n) [sufficient4]
            proof
              now [sufficient5]
                assume n - 1 = 0 [hyp];
                thus coprime (a,n) by ASM_ARITH_TAC, case_hyp4, case_hyp6, hyp;
              end;
            qed by STRIP_TAC, case_hyp4, case_hyp6, sufficient5;
          qed by ASM_REWRITE_TAC [COPRIME_LEXP], case_hyp4, case_hyp6, sufficient4;
        qed by DISCH_THEN
          ((o) MP_TAC
             (MATCH_MP (NUMBER_RULE `(a == 1) (mod n) ==> coprime(a,n)`))), case_hyp4, case_hyp6, sufficient3;
      qed by REWRITE_TAC [fermat_pseudoprime], sufficient2;
    qed by ASM_REWRITE_TAC [COPRIME_1], case_hyp4, case_hyp6, sufficient;
  end;
end;
|miz}));;

let PRIME_IMP_FERMAT_PSEUDOPRIME = Miz3_inline.prove_block
 (`!p a. prime p /\ ~(p divides a) ==> fermat_pseudoprime a p`,
  ("@binding:Examples/pseudoprime.ml:249:4:PRIME_IMP_FERMAT_PSEUDOPRIME:0", {miz|proof
  let p a be num;
  assume prime p /\ ~(p divides a) [hyp];
  prime p /\ coprime (a,p) [sufficient2] by ASM_MESON_TAC [PRIME_COPRIME_EQ; COPRIME_SYM], hyp;
  (a EXP (p - 1) == 1) (mod p) [sufficient] by MATCH_MP_TAC FERMAT_LITTLE_PRIME, sufficient2;
qed by REWRITE_TAC [fermat_pseudoprime], sufficient;
|miz}));;

let PRIME_EQ_FERMAT_PSEUDOPRIME = Miz3_inline.prove_block
 (`!p. prime p <=> 2 <= p /\ (!a. 0 < a /\ a < p ==> fermat_pseudoprime a p)`,
  ("@binding:Examples/pseudoprime.ml:255:4:PRIME_EQ_FERMAT_PSEUDOPRIME:0", {miz|proof
  let p be num;
  prime p
  ==> 2 <= p /\ (forall a. 0 < a /\ a < p ==> fermat_pseudoprime a p) [forward]
  proof
    now [first]
      assume prime p [hyp];
      thus 2 <= p by ASM_SIMP_TAC [PRIME_GE_2], hyp;
    end;
    now [second]
      let a be num;
      assume prime p [hyp2];
      assume 0 < a [hyp3];
      assume a < p [hyp4];
      thus fermat_pseudoprime a p
      proof
        ~(p divides a) [sufficient2] by (DISCH_THEN ((o) MP_TAC (MATCH_MP DIVIDES_LE_STRONG)) THEN ASM_ARITH_TAC), hyp2, hyp3, hyp4;
        prime p /\ ~(p divides a) [sufficient] by ASM_REWRITE_TAC [], hyp2, hyp3, hyp4, sufficient2;
      qed by MATCH_MP_TAC PRIME_IMP_FERMAT_PSEUDOPRIME, sufficient;
    end;
  qed by REPEAT STRIP_TAC, first, second;
  now [backward]
    assume 2 <= p /\ (forall a. 0 < a /\ a < p ==> fermat_pseudoprime a p) [hyp5];
    2 <= p [part] by MESON_TAC, hyp5;
    forall a. 0 < a /\ a < p ==> fermat_pseudoprime a p [part2] by MESON_TAC, hyp5;
    thus prime p
    proof
      ~(p = 0) /\ ~(p = 1) /\ (forall m. 0 < m /\ m < p ==> coprime (p,m)) [sufficient3]
      proof
        forall m. 0 < m /\ m < p ==> coprime (p,m) [sufficient4]
        proof
          now [sufficient5]
            let a be num;
            thus 0 < a /\ a < p ==> coprime (p,a)
            proof
              assume 0 < a /\ a < p [hyp6];
              0 < a [part3] by MESON_TAC, hyp6;
              a < p [part4] by MESON_TAC, hyp6;
              0 < a /\ a < p ==> fermat_pseudoprime a p [fact] by SPEC `a:num`, part2;
              (0 < a /\ a < p ==> fermat_pseudoprime a p) ==> coprime (p,a) [sufficient6]
              proof
                fermat_pseudoprime a p ==> coprime (p,a) [sufficient7]
                proof
                  now [first2]
                    assume p = 0 [hyp7];
                    thus coprime (p,a)
                    proof
                      coprime (a,p) [sufficient8] by (ASM_REWRITE_TAC [] THEN ASM_ARITH_TAC), part, part3, part4, hyp7;
                    qed by ONCE_REWRITE_TAC [COPRIME_SYM], sufficient8;
                  end;
                  now [second2]
                    assume coprime (a,p) [hyp8];
                    thus coprime (p,a) by (ONCE_REWRITE_TAC [COPRIME_SYM] THEN ASM_REWRITE_TAC []), part, part3, part4, hyp8;
                  end;
                qed by DISCH_THEN ((o) STRIP_ASSUME_TAC (MATCH_MP FERMAT_PSEUDOPRIME_IMP_COPRIME)), part, part3, part4, first2, second2;
              qed by ASM_REWRITE_TAC [], part, part3, part4, sufficient7;
            qed by MATCH_MP_TAC, sufficient6, fact;
          end;
        qed by X_GEN_TAC `a:num`, part, part2, sufficient5;
      qed by REPEAT (thenl_ CONJ_TAC [ASM_ARITH_TAC; ALL_TAC]), part, part2, sufficient4;
    qed by REWRITE_TAC [PRIME], sufficient3;
  end;
qed by EQ_TAC, forward, backward;
|miz}));;

let ABSOLUTE_FERMAT_PSEUDOPRIME = Miz3_inline.prove_block
 (`!n. (!a. coprime(a,n) ==> fermat_pseudoprime a n) <=>
       n = 0 \/ n = 1 \/ prime n \/ carmichael_number n`,
  ("@binding:Examples/pseudoprime.ml:268:4:ABSOLUTE_FERMAT_PSEUDOPRIME:0", {miz|proof
  let n be num;
  cases;
  suppose n = 0 [case_hyp];
  qed by (ASM_SIMP_TAC [fermat_pseudoprime; COPRIME_0; CONG_MOD_0] THEN CONV_TAC NUM_REDUCE_CONV), case_hyp;
  suppose ~(n = 0) [case_hyp2];
    cases;
    suppose n = 1 [case_hyp3];
    qed by ASM_SIMP_TAC [fermat_pseudoprime; CONG_MOD_1], case_hyp3;
    suppose ~(n = 1) [case_hyp4];
      (forall a. coprime (a,n) ==> fermat_pseudoprime a n) <=>
      prime n \/
      ~prime n /\ (forall a. coprime (a,n) ==> fermat_pseudoprime a n) [sufficient]
      proof
        cases;
        suppose prime n [case_hyp5];
        qed by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [PRIME_IMP_FERMAT_PSEUDOPRIME; PRIME_COPRIME_EQ; COPRIME_SYM]), case_hyp2, case_hyp4, case_hyp5;
        suppose ~prime n [case_hyp6];
        qed by ASM_REWRITE_TAC [], case_hyp6;
      end;
    qed by ASM_REWRITE_TAC
      [carmichael_number;
      ARITH_RULE `2 <= n <=> ~(n = 0 \/ n = 1)`], case_hyp2, case_hyp4, sufficient;
  end;
end;
|miz}));;

let FERMAT_PSEUDOPRIME_BOUND_PHI_ALT = Miz3_inline.prove_block
 (`!n. ~(n = 1) /\ ~prime n /\ ~carmichael_number n
        ==> 2 * CARD {a | a < n /\ fermat_pseudoprime a n} <= phi n`,
  ("@binding:Examples/pseudoprime.ml:283:4:FERMAT_PSEUDOPRIME_BOUND_PHI_ALT:0", {miz|proof
  let n be num;
  cases;
  suppose n = 0 [case_hyp];
  qed by ASM_REWRITE_TAC [LT; EMPTY_GSPEC; CARD_CLAUSES; MULT_CLAUSES; LE_0], case_hyp;
  suppose ~(n = 0) [case_hyp2];
    now [sufficient]
      assume ~(n = 1) [hyp];
      assume ~prime n [hyp2];
      thus ~carmichael_number n
      ==> 2 * CARD {a | a < n /\ fermat_pseudoprime a n} <= phi n
      proof
        forall a.
            coprime (a,n) /\ ~fermat_pseudoprime a n
            ==> 2 * CARD {a | a < n /\ fermat_pseudoprime a n} <= phi n [sufficient2]
        proof
          now [sufficient3]
            let b be num;
            thus coprime (b,n) /\ ~fermat_pseudoprime b n
            ==> 2 * CARD {a | a < n /\ fermat_pseudoprime a n} <= phi n
            proof
              assume coprime (b,n) /\ ~fermat_pseudoprime b n [hyp3];
              coprime (b,n) [part] by MESON_TAC, hyp3;
              ~fermat_pseudoprime b n [part2] by MESON_TAC, hyp3;
              exists f t.
                  FINITE t /\
                  CARD t <= phi n /\
                  {a | a < n /\ fermat_pseudoprime a n} SUBSET t /\
                  IMAGE f {a | a < n /\ fermat_pseudoprime a n} SUBSET
                  t DIFF {a | a < n /\ fermat_pseudoprime a n} /\
                  (forall x y.
                       x IN {a | a < n /\ fermat_pseudoprime a n} /\
                       y IN {a | a < n /\ fermat_pseudoprime a n} /\
                       f x = f y
                       ==> x = y) [sufficient4]
              proof
                take \a. (a * b) MOD n;
                take {a | coprime (a,n) /\ a < n};
                FINITE {a | coprime (a,n) /\ a < n} /\
                (forall x.
                     x IN {a | a < n /\ fermat_pseudoprime a n}
                     ==> x IN {a | coprime (a,n) /\ a < n}) /\
                (forall x.
                     x IN {a | a < n /\ fermat_pseudoprime a n}
                     ==> (x * b) MOD n IN
                         {a | coprime (a,n) /\ a < n} DIFF
                         {a | a < n /\ fermat_pseudoprime a n}) /\
                (forall x y.
                     x IN {a | a < n /\ fermat_pseudoprime a n} /\
                     y IN {a | a < n /\ fermat_pseudoprime a n} /\
                     (x * b) MOD n = (y * b) MOD n
                     ==> x = y) [sufficient5]
                proof
                  FINITE {a | coprime (a,n) /\ a < n} /\
                  (forall x. x < n /\ fermat_pseudoprime x n ==> coprime (x,n) /\ x < n) /\
                  (forall x.
                       x < n /\ fermat_pseudoprime x n
                       ==> (coprime ((x * b) MOD n,n) /\ (x * b) MOD n < n) /\
                           ~((x * b) MOD n < n /\ fermat_pseudoprime ((x * b) MOD n) n)) /\
                  (forall x y.
                       (x < n /\ fermat_pseudoprime x n) /\
                       (y < n /\ fermat_pseudoprime y n) /\
                       (x * b) MOD n = (y * b) MOD n
                       ==> x = y) [sufficient6]
                  proof
                    FINITE {a | coprime (a,n) /\ a < n} [branch]
                    proof
                      exists t. FINITE t /\ {a | coprime (a,n) /\ a < n} SUBSET t [sufficient7]
                      proof
                        take {i | i < n};
                      qed by (REWRITE_TAC [FINITE_NUMSEG_LT] THEN SET_TAC []), case_hyp2, hyp, hyp2, part, part2;
                    qed by MATCH_MP_TAC FINITE_SUBSET, sufficient7;
                    forall x. x < n /\ fermat_pseudoprime x n ==> coprime (x,n) /\ x < n [branch2] by ASM_MESON_TAC [FERMAT_PSEUDOPRIME_IMP_COPRIME; LT], case_hyp2, hyp, hyp2, part, part2;
                    forall x.
                        x < n /\ fermat_pseudoprime x n
                        ==> (coprime ((x * b) MOD n,n) /\ (x * b) MOD n < n) /\
                            ~((x * b) MOD n < n /\ fermat_pseudoprime ((x * b) MOD n) n) [branch3]
                    proof
                      now [sufficient8]
                        let a be num;
                        thus a < n /\ fermat_pseudoprime a n
                        ==> (coprime ((a * b) MOD n,n) /\ (a * b) MOD n < n) /\
                            ~((a * b) MOD n < n /\ fermat_pseudoprime ((a * b) MOD n) n)
                        proof
                          now [first]
                            assume n = 0 [hyp4];
                            thus a < n /\ fermat_pseudoprime a n
                            ==> (coprime ((a * b) MOD n,n) /\ (a * b) MOD n < n) /\
                                ~((a * b) MOD n < n /\ fermat_pseudoprime ((a * b) MOD n) n) by ASM_REWRITE_TAC [LT], case_hyp2, hyp, hyp2, part, part2, hyp4;
                          end;
                          a < n /\ fermat_pseudoprime a n
                          ==> (coprime ((a * b) MOD n,n) /\ (a * b) MOD n < n) /\
                              ~((a * b) MOD n < n /\ fermat_pseudoprime ((a * b) MOD n) n) [second]
                          proof
                            assume a < n /\ fermat_pseudoprime a n [hyp5];
                            a < n [part3] by MESON_TAC, hyp5;
                            fermat_pseudoprime a n [part4] by MESON_TAC, hyp5;
                            n = 0 \/ coprime (a,n) [fact] by MATCH_MP FERMAT_PSEUDOPRIME_IMP_COPRIME, part4;
                            n = 0 \/ coprime (a,n)
                            ==> (coprime ((a * b) MOD n,n) /\ (a * b) MOD n < n) /\
                                ~((a * b) MOD n < n /\ fermat_pseudoprime ((a * b) MOD n) n) [sufficient9]
                            proof
                              coprime (a,n)
                              ==> (coprime (a,n) /\ (a * b) MOD n < n) /\
                                  ~((a * b) MOD n < n /\ fermat_pseudoprime ((a * b) MOD n) n) [sufficient10]
                              proof
                                assume coprime (a,n) [hyp6];
                                ~(((a * b) MOD n) EXP (n - 1) == 1) (mod n) [sufficient11]
                                proof
                                  now [sufficient12]
                                    assume ~(b EXP (n - 1) == 1) (mod n) [hyp7];
                                    assume (a EXP (n - 1) == 1) (mod n) [hyp8];
                                    thus ~(((a * b) MOD n) EXP (n - 1) == 1) (mod n)
                                    proof
                                      ((a EXP (n - 1) == 1) (mod n) ==> (b EXP (n - 1) == 1) (mod n))
                                      ==> false [sufficient15] by ASM_REWRITE_TAC [], case_hyp2, hyp, hyp2, part, hyp7, case_hyp2, part3, hyp8, hyp6;
                                      ~(a EXP (n - 1) * b EXP (n - 1) == 1) (mod n) [sufficient14] by DISCH_THEN
                                        ((o) MP_TAC
                                           (MATCH_MP
                                              (NUMBER_RULE
                                                 `(a * b == 1) (mod n) ==> (a == 1) (mod n) ==> (b == 1) (mod n)`))), case_hyp2, hyp, hyp2, part, hyp7, case_hyp2, part3, hyp8, hyp6, sufficient15;
                                      ~((a * b) EXP (n - 1) MOD n = 1 MOD n) [sufficient13] by REWRITE_TAC [GSYM CONG; MULT_EXP], sufficient14;
                                    qed by REWRITE_TAC [MOD_EXP_MOD; CONG], sufficient13;
                                  end;
                                qed by RULE_ASSUM_TAC (REWRITE_RULE [fermat_pseudoprime]), case_hyp2, hyp, hyp2, part, part2, case_hyp2, part3, part4, hyp6, sufficient12;
                              qed by ASM_REWRITE_TAC [MOD_LT_EQ; fermat_pseudoprime], case_hyp2, hyp, hyp2, part, part2, case_hyp2, part3, part4, hyp6, sufficient11;
                            qed by ASM_REWRITE_TAC [COPRIME_LMOD; COPRIME_LMUL], case_hyp2, hyp, hyp2, part, part2, case_hyp2, part3, part4, sufficient10;
                          qed by MATCH_MP_TAC, sufficient9, fact;
                        qed by ASM_CASES_TAC `n = 0`, case_hyp2, hyp, hyp2, part, part2, first, second;
                      end;
                    qed by X_GEN_TAC `a:num`, case_hyp2, hyp, hyp2, part, part2, sufficient8;
                    forall x y.
                        (x < n /\ fermat_pseudoprime x n) /\
                        (y < n /\ fermat_pseudoprime y n) /\
                        (x * b) MOD n = (y * b) MOD n
                        ==> x = y [branch4]
                    proof
                      forall x y.
                          (x < n /\ fermat_pseudoprime x n) /\
                          (y < n /\ fermat_pseudoprime y n) /\
                          (x * b == y * b) (mod n)
                          ==> x = y [sufficient16]
                      proof
                        let x y be num;
                        assume (x < n /\ fermat_pseudoprime x n) /\
                        (y < n /\ fermat_pseudoprime y n) /\
                        (x * b == y * b) (mod n) [hyp9];
                        x < n [part5] by MESON_TAC, hyp9;
                        fermat_pseudoprime x n [part6] by MESON_TAC, hyp9;
                        y < n [part7] by MESON_TAC, hyp9;
                        fermat_pseudoprime y n [part8] by MESON_TAC, hyp9;
                        (x * b == y * b) (mod n) [part9] by MESON_TAC, hyp9;
                        exists n. x < n /\ y < n /\ (x == y) (mod n) [sufficient17] by (EXISTS_TAC `n:num` THEN ASM_MESON_TAC [CONG_MULT_RCANCEL]), case_hyp2, hyp, hyp2, part, part2, part5, part6, part7, part8, part9;
                      qed by MATCH_MP_TAC CONG_IMP_EQ, sufficient17;
                    qed by REWRITE_TAC [GSYM CONG], sufficient16;
                  qed by REPEAT CONJ_TAC, case_hyp2, hyp, hyp2, part, part2, branch, branch2, branch3, branch4;
                qed by REWRITE_TAC [IN_ELIM_THM; IN_DIFF], sufficient6;
              qed by SIMP_TAC [PHI_ALT; LE_REFL; SUBSET; FORALL_IN_IMAGE], case_hyp2, hyp, hyp2, part, part2, sufficient5;
            qed by MATCH_MP_TAC CARD_SUBSET_HALF_LEMMA, sufficient4;
          end;
        qed by X_GEN_TAC `b:num`, case_hyp2, hyp, hyp2, sufficient3;
      qed by ASM_REWRITE_TAC
        [carmichael_number;
        NOT_FORALL_THM;
        NOT_IMP;
        LEFT_IMP_EXISTS_THM;
        ARITH_RULE `2 <= n <=> ~(n = 0 \/ n = 1)`], case_hyp2, hyp, hyp2, sufficient2;
    end;
  qed by REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)), case_hyp2, sufficient;
end;
|miz}));;

let FERMAT_PSEUDOPRIME_BOUND_PHI = Miz3_inline.prove
 (`!n. ~(n = 1) /\ ~prime n /\ ~carmichael_number n
        ==> CARD {a | a < n /\ fermat_pseudoprime a n} <= phi n DIV 2`,
  ("@binding:Examples/pseudoprime.ml:315:4:FERMAT_PSEUDOPRIME_BOUND_PHI:0", {miz|!n. (~(n = 1) /\ ~prime n /\ ~carmichael_number n
==> CARD {a | a < n /\ fermat_pseudoprime a n} <= phi n DIV 2) by REWRITE_TAC [ARITH_RULE `a <= b DIV 2 <=> 2 * a <= b`; FERMAT_PSEUDOPRIME_BOUND_PHI_ALT];
|miz}));;

let FERMAT_PSEUDOPRIME_BOUND_LT = Miz3_inline.prove_block
 (`!n. ~(n = 0) /\ ~(n = 1) /\ ~prime n /\ ~carmichael_number n
        ==> CARD {a | a < n /\ fermat_pseudoprime a n} < n DIV 2`,
  ("@binding:Examples/pseudoprime.ml:321:4:FERMAT_PSEUDOPRIME_BOUND_LT:0", {miz|proof
  let n be num;
  assume ~(n = 0) /\ ~(n = 1) /\ ~prime n /\ ~carmichael_number n [hyp];
  ~prime n /\ ~(n = 0) /\ ~(n = 1) [sufficient4] by ASM_REWRITE_TAC [], hyp;
  phi n < n - 1 [sufficient3] by MATCH_MP_TAC PHI_LIMIT_COMPOSITE, sufficient4;
  2 * CARD {a | a < n /\ fermat_pseudoprime a n} <= phi n
  ==> CARD {a | a < n /\ fermat_pseudoprime a n} < n DIV 2 [sufficient2] by MATCH_MP_TAC
    (ARITH_RULE `p < n - 1  ==> 2 * a <= p ==> a < n DIV 2`), sufficient3;
  (~(n = 1) /\ ~prime n /\ ~carmichael_number n
   ==> 2 * CARD {a | a < n /\ fermat_pseudoprime a n} <= phi n)
  ==> CARD {a | a < n /\ fermat_pseudoprime a n} < n DIV 2 [sufficient] by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by MP_TAC (SPEC `n:num` FERMAT_PSEUDOPRIME_BOUND_PHI_ALT), hyp, sufficient;
|miz}));;

let MILLER_RABIN_IMP_FERMAT_PSEUDOPRIME = Miz3_inline.prove
 (`!a q. miller_rabin_pseudoprime a q /\ ~(q = 2) ==> fermat_pseudoprime a q`,
  ("@binding:Examples/pseudoprime.ml:330:4:MILLER_RABIN_IMP_FERMAT_PSEUDOPRIME:0", {miz|forall a q.
    miller_rabin_pseudoprime a q /\ ~(q = 2) ==> fermat_pseudoprime a q by REWRITE_TAC [fermat_pseudoprime; MILLER_RABIN_IMP_FERMAT_PSEUDOPRIME_EXPLICIT];
|miz}));;

let MILLER_RABIN_EQ_FERMAT_PSEUDOPRIME = Miz3_inline.prove
 (`!a q. (?p k. prime p /\ ODD p /\ p EXP k = q)
         ==> (miller_rabin_pseudoprime a q <=> fermat_pseudoprime a q)`,
  ("@binding:Examples/pseudoprime.ml:335:4:MILLER_RABIN_EQ_FERMAT_PSEUDOPRIME:0", {miz|!a q. ((exists p k. prime p /\ ODD p /\ p EXP k = q)
==> (miller_rabin_pseudoprime a q <=> fermat_pseudoprime a q)) by REWRITE_TAC [fermat_pseudoprime; MILLER_RABIN_EQ_FERMAT_PSEUDOPRIME_EXPLICIT];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Weak Euler pseudoprimes.                                                  *)
(* ------------------------------------------------------------------------- *)

let weak_euler_pseudoprime = new_definition
 `weak_euler_pseudoprime a n <=>
        ODD n /\
        ((&a pow ((n - 1) DIV 2) == (&1:int)) (mod &n) \/
         (&a pow ((n - 1) DIV 2) == (-- &1:int)) (mod &n))`;;

let WEAK_EULER_IMP_FERMAT_PSEUDOPRIME = Miz3_inline.prove_block
 (`!a n. weak_euler_pseudoprime a n ==> fermat_pseudoprime a n`,
  ("@binding:Examples/pseudoprime.ml:351:4:WEAK_EULER_IMP_FERMAT_PSEUDOPRIME:0", {miz|proof
  forall a n.
      ODD n /\
      ((&a pow ((n - 1) DIV 2) == (&1 :int)) (mod &n) \/
       (&a pow ((n - 1) DIV 2) == -- (&1 :int)) (mod &n))
      ==> (a EXP (n - 1) == 1) (mod n) [sufficient]
  proof
    now [first]
      let a n be num;
      assume ODD n [hyp];
      assume (&a pow ((n - 1) DIV 2) == (&1 :int)) (mod &n) [hyp2];
      thus (a EXP (n - 1) == 1) (mod n)
      proof
        (&a pow ((n - 1) DIV 2) pow 2 == (&1 :int) pow 2) (mod &n) [fact] by MATCH_MP
          (INTEGER_RULE
             `(x:int == y) (mod m) ==> (x pow 2 == y pow 2) (mod m)`), hyp2;
        (&a pow ((n - 1) DIV 2) pow 2 == (&1 :int) pow 2) (mod &n)
        ==> (a EXP (n - 1) == 1) (mod n) [sufficient2]
        proof
          (&a pow ((n - 1) DIV 2) pow 2 == (&1 :int)) (mod &n)
          ==> (a EXP (n - 1) == 1) (mod n) [sufficient3]
          proof
            (&a pow ((n - 1) DIV 2 * 2) == (&1 :int)) (mod &n)
            ==> (&a pow (n - 1) == (&1 :int)) (mod &n) [sufficient4]
            proof
              ((((=) :int->int->bool)
                (((int_pow :int->num->int) ((int_of_num :num->int) (a :num)))
                 ((((*) :num->num->num)
                   ((((DIV) :num->num->num)
                     ((((-) :num->num->num) (n :num))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
               (((int_pow :int->num->int) ((int_of_num :num->int) (a :num)))
                ((((-) :num->num->num) (n :num))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))) [sufficient5]
              proof
                (n - 1) DIV 2 * 2 = n - 1 [sufficient6]
                proof
                  now [sufficient7]
                    let m be num;
                    thus (SUC (2 * m) - 1) DIV 2 * 2 = SUC (2 * m) - 1 by (REWRITE_TAC [SUC_SUB1; ARITH_RULE `(2 * m) DIV 2 = m`] THEN ARITH_TAC);
                  end;
                qed by FIRST_X_ASSUM ((o) (CHOOSE_THEN SUBST1_TAC) (REWRITE_RULE [ODD_EXISTS])), hyp, sufficient7;
              qed by AP_TERM_TAC, sufficient6;
            qed by MATCH_MP_TAC
              (INTEGER_RULE
                 `x:int = y ==> (x == &1) (mod n) ==> (y == &1) (mod n)`), sufficient5;
          qed by REWRITE_TAC [num_congruent; GSYM INT_OF_NUM_POW; INT_POW_POW], sufficient4;
        qed by CONV_TAC INT_REDUCE_CONV, hyp, sufficient3;
      qed by MATCH_MP_TAC, sufficient2, fact;
    end;
    now [second]
      let a n be num;
      assume ODD n [hyp3];
      assume (&a pow ((n - 1) DIV 2) == -- (&1 :int)) (mod &n) [hyp4];
      thus (a EXP (n - 1) == 1) (mod n)
      proof
        (&a pow ((n - 1) DIV 2) pow 2 == -- (&1 :int) pow 2) (mod &n) [fact2] by MATCH_MP
          (INTEGER_RULE
             `(x:int == y) (mod m) ==> (x pow 2 == y pow 2) (mod m)`), hyp4;
        (&a pow ((n - 1) DIV 2) pow 2 == -- (&1 :int) pow 2) (mod &n)
        ==> (a EXP (n - 1) == 1) (mod n) [sufficient8]
        proof
          (&a pow ((n - 1) DIV 2) pow 2 == (&1 :int)) (mod &n)
          ==> (a EXP (n - 1) == 1) (mod n) [sufficient9]
          proof
            (&a pow ((n - 1) DIV 2 * 2) == (&1 :int)) (mod &n)
            ==> (&a pow (n - 1) == (&1 :int)) (mod &n) [sufficient10]
            proof
              ((((=) :int->int->bool)
                (((int_pow :int->num->int) ((int_of_num :num->int) (a :num)))
                 ((((*) :num->num->num)
                   ((((DIV) :num->num->num)
                     ((((-) :num->num->num) (n :num))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
               (((int_pow :int->num->int) ((int_of_num :num->int) (a :num)))
                ((((-) :num->num->num) (n :num))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))) [sufficient11]
              proof
                (n - 1) DIV 2 * 2 = n - 1 [sufficient12]
                proof
                  now [sufficient13]
                    let m be num;
                    thus (SUC (2 * m) - 1) DIV 2 * 2 = SUC (2 * m) - 1 by (REWRITE_TAC [SUC_SUB1; ARITH_RULE `(2 * m) DIV 2 = m`] THEN ARITH_TAC);
                  end;
                qed by FIRST_X_ASSUM ((o) (CHOOSE_THEN SUBST1_TAC) (REWRITE_RULE [ODD_EXISTS])), hyp3, sufficient13;
              qed by AP_TERM_TAC, sufficient12;
            qed by MATCH_MP_TAC
              (INTEGER_RULE
                 `x:int = y ==> (x == &1) (mod n) ==> (y == &1) (mod n)`), sufficient11;
          qed by REWRITE_TAC [num_congruent; GSYM INT_OF_NUM_POW; INT_POW_POW], sufficient10;
        qed by CONV_TAC INT_REDUCE_CONV, hyp3, sufficient9;
      qed by MATCH_MP_TAC, sufficient8, fact2;
    end;
  qed by REPEAT STRIP_TAC, first, second;
qed by REWRITE_TAC [fermat_pseudoprime; weak_euler_pseudoprime], sufficient;
|miz}));;

let WEAK_EULER_PSEUDOPRIME_IMP_ODD = Miz3_inline.prove
 (`!a n. weak_euler_pseudoprime a n ==> ODD n`,
  ("@binding:Examples/pseudoprime.ml:364:4:WEAK_EULER_PSEUDOPRIME_IMP_ODD:0", {miz|forall a n. weak_euler_pseudoprime a n ==> ODD n by SIMP_TAC [weak_euler_pseudoprime];
|miz}));;

let WEAK_EULER_PSEUDOPRIME_IMP_COPRIME = Miz3_inline.prove
 (`!a n. weak_euler_pseudoprime a n ==> coprime(a,n)`,
  ("@binding:Examples/pseudoprime.ml:368:4:WEAK_EULER_PSEUDOPRIME_IMP_COPRIME:0", {miz|forall a n. weak_euler_pseudoprime a n ==> coprime (a,n) by MESON_TAC
  [WEAK_EULER_IMP_FERMAT_PSEUDOPRIME;
  FERMAT_PSEUDOPRIME_IMP_COPRIME;
  ODD;
  weak_euler_pseudoprime];
|miz}));;

let PRIME_IMP_WEAK_EULER_PSEUDOPRIME = Miz3_inline.prove_block
 (`!p a. prime p /\ ~(p = 2) /\ ~(p divides a) ==> weak_euler_pseudoprime a p`,
  ("@binding:Examples/pseudoprime.ml:373:4:PRIME_IMP_WEAK_EULER_PSEUDOPRIME:0", {miz|proof
  let p a be num;
  assume prime p /\ ~(p = 2) /\ ~(p divides a) [hyp];
  ODD p /\
  ((&a pow ((p - 1) DIV 2) == (&1 :int)) (mod &p) \/
   (&a pow ((p - 1) DIV 2) == -- (&1 :int)) (mod &p)) [sufficient]
  proof
    thus ODD p by ASM_MESON_TAC [PRIME_ODD], hyp;
    thus (&a pow ((p - 1) DIV 2) == (&1 :int)) (mod &p) \/
    (&a pow ((p - 1) DIV 2) == -- (&1 :int)) (mod &p)
    proof
      (jacobi (a,p) == &a pow ((p - 1) DIV 2)) (mod &p)
      ==> jacobi (a,p) = -- (&1 :int) \/ jacobi (a,p) = (&1 :int)
      ==> (&a pow ((p - 1) DIV 2) == -- (&1 :int)) (mod &p) \/
          (&a pow ((p - 1) DIV 2) == (&1 :int)) (mod &p) [sufficient7] by ASM_MESON_TAC
        [INTEGER_RULE
           `(j == a) (mod p) ==> j:int = z ==> (a == z) (mod p)`], hyp;
      (jacobi (a,p) == &a pow ((p - 1) DIV 2)) (mod &p)
      ==> jacobi (a,p) = -- (&1 :int) \/
          ~coprime (p,a) \/
          jacobi (a,p) = (&1 :int)
      ==> (&a pow ((p - 1) DIV 2) == -- (&1 :int)) (mod &p) \/
          (&a pow ((p - 1) DIV 2) == (&1 :int)) (mod &p) [sufficient6] by ASM_SIMP_TAC [PRIME_COPRIME_EQ], hyp, sufficient7;
      (jacobi (a,p) == &a pow ((p - 1) DIV 2)) (mod &p)
      ==> jacobi (a,p) = -- (&1 :int) \/
          ~coprime (a,p) \/
          jacobi (a,p) = (&1 :int)
      ==> (&a pow ((p - 1) DIV 2) == -- (&1 :int)) (mod &p) \/
          (&a pow ((p - 1) DIV 2) == (&1 :int)) (mod &p) [sufficient5] by ONCE_REWRITE_TAC [COPRIME_SYM], sufficient6;
      (prime p /\ ~(p = 2)
       ==> (jacobi (a,p) == &a pow ((p - 1) DIV 2)) (mod &p))
      ==> jacobi (a,p) = -- (&1 :int) \/
          jacobi (a,p) = &0 \/
          jacobi (a,p) = (&1 :int)
      ==> (&a pow ((p - 1) DIV 2) == -- (&1 :int)) (mod &p) \/
          (&a pow ((p - 1) DIV 2) == (&1 :int)) (mod &p) [sufficient4] by ASM_REWRITE_TAC [JACOBI_EQ_0], hyp, sufficient5;
      jacobi (a,p) = -- (&1 :int) \/
      jacobi (a,p) = &0 \/
      jacobi (a,p) = (&1 :int)
      ==> (&a pow ((p - 1) DIV 2) == -- (&1 :int)) (mod &p) \/
          (&a pow ((p - 1) DIV 2) == (&1 :int)) (mod &p) [sufficient3] by MP_TAC (SPECL [`a:num`; `p:num`] JACOBI_EULER), hyp, sufficient4;
      (&a pow ((p - 1) DIV 2) == -- (&1 :int)) (mod &p) \/
      (&a pow ((p - 1) DIV 2) == (&1 :int)) (mod &p) [sufficient2] by MP_TAC (SPECL [`a:num`; `p:num`] JACOBI_CASES), hyp, sufficient3;
    qed by ONCE_REWRITE_TAC [DISJ_SYM], sufficient2;
  end;
qed by REWRITE_TAC [weak_euler_pseudoprime], sufficient;
|miz}));;

let PRIME_EQ_WEAK_EULER_PSEUDOPRIME = Miz3_inline.prove_block
 (`!p. prime p <=>
       p = 2 \/ 2 <= p /\
       (!a. 0 < a /\ a < p ==> weak_euler_pseudoprime a p)`,
  ("@binding:Examples/pseudoprime.ml:383:4:PRIME_EQ_WEAK_EULER_PSEUDOPRIME:0", {miz|proof
  let p be num;
  cases;
  suppose p = 2 [case_hyp];
  qed by ASM_REWRITE_TAC [PRIME_2], case_hyp;
  suppose ~(p = 2) [case_hyp2];
    prime p <=>
    2 <= p /\ (forall a. 0 < a /\ a < p ==> weak_euler_pseudoprime a p) [sufficient]
    proof
      prime p
      ==> 2 <= p /\ (forall a. 0 < a /\ a < p ==> weak_euler_pseudoprime a p) [forward]
      proof
        prime p ==> (forall a. 0 < a /\ a < p ==> weak_euler_pseudoprime a p) [sufficient2]
        proof
          assume prime p [hyp];
          let a be num;
          assume 0 < a /\ a < p [hyp2];
          ~(p divides a) [sufficient4] by (DISCH_THEN ((o) MP_TAC (MATCH_MP DIVIDES_LE_STRONG)) THEN ASM_ARITH_TAC), case_hyp2, hyp, hyp2;
          prime p /\ ~(p = 2) /\ ~(p divides a) [sufficient3] by ASM_REWRITE_TAC [], case_hyp2, hyp, hyp2, sufficient4;
        qed by MATCH_MP_TAC PRIME_IMP_WEAK_EULER_PSEUDOPRIME, sufficient3;
      qed by SIMP_TAC [PRIME_GE_2], case_hyp2, sufficient2;
      2 <= p /\ (forall a. 0 < a /\ a < p ==> weak_euler_pseudoprime a p)
      ==> prime p [backward] by MESON_TAC [WEAK_EULER_IMP_FERMAT_PSEUDOPRIME; PRIME_EQ_FERMAT_PSEUDOPRIME], case_hyp2;
    qed by EQ_TAC, forward, backward;
  qed by ASM_REWRITE_TAC [PRIME_2], case_hyp2, sufficient;
end;
|miz}));;

let MILLER_RABIN_IMP_WEAK_EULER_PSEUDOPRIME = Miz3_inline.prove_block
 (`!a q. miller_rabin_pseudoprime a q /\ ~(q = 2)
         ==> weak_euler_pseudoprime a q`,
  ("@binding:Examples/pseudoprime.ml:395:4:MILLER_RABIN_IMP_WEAK_EULER_PSEUDOPRIME:0", {miz|proof
  now [sufficient]
    let a n be num;
    thus miller_rabin_pseudoprime a n /\ ~(n = 2) ==> weak_euler_pseudoprime a n
    proof
      (n = 2 \/
       ODD n /\
       (let e = index 2 (n - 1) in
        let k = (n - 1) DIV 2 EXP e in
        (a EXP k == 1) (mod n) \/
        (exists i. i < e /\ (a EXP (2 EXP i * k) == n - 1) (mod n)))) /\
      ~(n = 2)
      ==> ODD n /\
          ((&a pow ((n - 1) DIV 2) == (&1 :int)) (mod &n) \/
           (&a pow ((n - 1) DIV 2) == -- (&1 :int)) (mod &n)) [sufficient2]
      proof
        cases;
        suppose n = 2 [case_hyp];
        qed by ASM_REWRITE_TAC [], case_hyp;
        suppose ~(n = 2) [case_hyp2];
          ODD n /\
          (let e = index 2 (n - 1) in
           let k = (n - 1) DIV 2 EXP e in
           (a EXP k == 1) (mod n) \/
           (exists i. i < e /\ (a EXP (2 EXP i * k) == n - 1) (mod n)))
          ==> ODD n /\
              ((&a pow ((n - 1) DIV 2) == (&1 :int)) (mod &n) \/
               (&a pow ((n - 1) DIV 2) == -- (&1 :int)) (mod &n)) [sufficient3]
          proof
            cases;
            suppose n = 0 [case_hyp3];
            qed by ASM_REWRITE_TAC [ODD], case_hyp3;
            suppose ~(n = 0) [case_hyp4];
              cases;
              suppose n = 1 [case_hyp5];
              qed by ASM_REWRITE_TAC [INT_CONG_MOD_1; ARITH], case_hyp5;
              suppose ~(n = 1) [case_hyp6];
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool) ((ODD :num->bool) (n :num)))
                   (((LET :(num->bool)->num->bool)
                     (\(e :num).
                      ((LET_END :bool->bool)
                       (((LET :(num->bool)->num->bool)
                         (\(k :num).
                          ((LET_END :bool->bool)
                           ((((\/) :bool->bool->bool)
                             (((((==) :int->int->(int->int->bool)->bool)
                                (((int_pow :int->num->int)
                                  ((int_of_num :num->int) (a :num))) (k :num)))
                               ((int_of_num :num->int)
                                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                              ((int_mod :int->int->int->bool)
                               ((int_of_num :num->int) (n :num)))))
                            (((?) :(num->bool)->bool)
                             (\(i :num).
                              ((((/\) :bool->bool->bool)
                                ((((<) :num->num->bool) (i :num)) (e :num)))
                               (((((==) :int->int->(int->int->bool)->bool)
                                  (((int_pow :int->num->int)
                                    ((int_of_num :num->int) (a :num)))
                                   ((((*) :num->num->num)
                                     ((((EXP) :num->num->num)
                                       ((NUMERAL :num->num)
                                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                                      (i :num))) (k :num))))
                                 ((int_of_num :num->int)
                                  ((((-) :num->num->num) (n :num))
                                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                                ((int_mod :int->int->int->bool)
                                 ((int_of_num :num->int) (n :num)))))))))))
                        ((((DIV) :num->num->num)
                          ((((-) :num->num->num) (n :num))
                           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                         ((((EXP) :num->num->num)
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))) (e :num)))))))
                    (((index :num->num->num)
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                     ((((-) :num->num->num) (n :num))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
                 ((((/\) :bool->bool->bool) ((ODD :num->bool) (n :num)))
                  ((((\/) :bool->bool->bool)
                    (((((==) :int->int->(int->int->bool)->bool)
                       (((int_pow :int->num->int) ((int_of_num :num->int) (a :num)))
                        ((((DIV) :num->num->num)
                          ((((-) :num->num->num) (n :num))
                           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                      ((int_of_num :num->int)
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                     ((int_mod :int->int->int->bool) ((int_of_num :num->int) (n :num)))))
                   (((((==) :int->int->(int->int->bool)->bool)
                      (((int_pow :int->num->int) ((int_of_num :num->int) (a :num)))
                       ((((DIV) :num->num->num)
                         ((((-) :num->num->num) (n :num))
                          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                     ((int_neg :int->int)
                      ((int_of_num :num->int)
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                    ((int_mod :int->int->int->bool) ((int_of_num :num->int) (n :num))))))) [sufficient4]
                proof
                  ODD n /\
                  (let e = index 2 (n - 1) in
                   let k = (n - 1) DIV 2 EXP e in
                   (&a pow k == (&1 :int)) (mod &n) \/
                   (exists i. i < e /\ (&a pow (2 EXP i * k) == &n - (&1 :int)) (mod &n)))
                  ==> (&a pow ((n - 1) DIV 2) == (&1 :int)) (mod &n) \/
                      (&a pow ((n - 1) DIV 2) == -- (&1 :int)) (mod &n) [sufficient5]
                  proof
                    ODD n /\
                    (let e = index 2 (n - 1) in
                     let k = (n - 1) DIV 2 EXP e in
                     (&a pow k == (&1 :int)) (mod &n) \/
                     (exists i. i < e /\ (&a pow (2 EXP i * k) == -- (&1 :int)) (mod &n)))
                    ==> (&a pow ((n - 1) DIV 2) == (&1 :int)) (mod &n) \/
                        (&a pow ((n - 1) DIV 2) == -- (&1 :int)) (mod &n) [sufficient6]
                    proof
                      (exists m.
                           2 EXP index 2 (n - 1) * m = n - 1 /\
                           (n - 1 = 0 \/ 2 = 1 \/ ~(2 divides m)))
                      ==> ODD n /\
                          (let e = index 2 (n - 1) in
                           let k = (n - 1) DIV 2 EXP e in
                           (&a pow k == (&1 :int)) (mod &n) \/
                           (exists i.
                                i < e /\ (&a pow (2 EXP i * k) == -- (&1 :int)) (mod &n)))
                      ==> (&a pow ((n - 1) DIV 2) == (&1 :int)) (mod &n) \/
                          (&a pow ((n - 1) DIV 2) == -- (&1 :int)) (mod &n) [sufficient7]
                      proof
                        (exists m. 2 EXP index 2 (n - 1) * m = n - 1 /\ ~(2 divides m))
                        ==> ODD n /\
                            (let e = index 2 (n - 1) in
                             let k = (n - 1) DIV 2 EXP e in
                             (&a pow k == (&1 :int)) (mod &n) \/
                             (exists i.
                                  i < e /\ (&a pow (2 EXP i * k) == -- (&1 :int)) (mod &n)))
                        ==> (&a pow ((n - 1) DIV 2) == (&1 :int)) (mod &n) \/
                            (&a pow ((n - 1) DIV 2) == -- (&1 :int)) (mod &n) [sufficient8]
                        proof
                          now [sufficient9]
                            let e be num;
                            assume index 2 (n - 1) = e [hyp];
                            thus (exists m. 2 EXP e * m = n - 1 /\ ~(2 divides m))
                            ==> ODD n /\
                                (let e = e in
                                 let k = (n - 1) DIV 2 EXP e in
                                 (&a pow k == (&1 :int)) (mod &n) \/
                                 (exists i.
                                      i < e /\ (&a pow (2 EXP i * k) == -- (&1 :int)) (mod &n)))
                            ==> (&a pow ((n - 1) DIV 2) == (&1 :int)) (mod &n) \/
                                (&a pow ((n - 1) DIV 2) == -- (&1 :int)) (mod &n)
                            proof
                              forall m.
                                  2 EXP e * m = n - 1 /\ ODD m
                                  ==> ODD n /\
                                      (let e = e in
                                       let k = (n - 1) DIV 2 EXP e in
                                       (&a pow k == (&1 :int)) (mod &n) \/
                                       (exists i.
                                            i < e /\ (&a pow (2 EXP i * k) == -- (&1 :int)) (mod &n)))
                                  ==> (&a pow ((n - 1) DIV 2) == (&1 :int)) (mod &n) \/
                                      (&a pow ((n - 1) DIV 2) == -- (&1 :int)) (mod &n) [sufficient10]
                              proof
                                let m be num;
                                assume 2 EXP e * m = n - 1 /\ ODD m [hyp2];
                                2 EXP e * m = n - 1 [part] by MESON_TAC, hyp2;
                                ODD m [part2] by MESON_TAC, hyp2;
                                ODD n /\
                                ((&a pow ((n - 1) DIV 2 EXP e) == (&1 :int)) (mod &n) \/
                                 (exists i.
                                      i < e /\
                                      (&a pow (2 EXP i * (n - 1) DIV 2 EXP e) == -- (&1 :int)) (mod &n)))
                                ==> (&a pow ((n - 1) DIV 2) == (&1 :int)) (mod &n) \/
                                    (&a pow ((n - 1) DIV 2) == -- (&1 :int)) (mod &n) [sufficient11]
                                proof
                                  ODD n /\
                                  ((&a pow ((2 EXP e * m) DIV 2 EXP e) == (&1 :int)) (mod &n) \/
                                   (exists i.
                                        i < e /\
                                        (&a pow (2 EXP i * (2 EXP e * m) DIV 2 EXP e) == -- (&1 :int))
                                        (mod &n)))
                                  ==> (&a pow ((2 EXP e * m) DIV 2) == (&1 :int)) (mod &n) \/
                                      (&a pow ((2 EXP e * m) DIV 2) == -- (&1 :int)) (mod &n) [sufficient12]
                                  proof
                                    ODD n /\
                                    ((&a pow m == (&1 :int)) (mod &n) \/
                                     (exists i. i < e /\ (&a pow (2 EXP i * m) == -- (&1 :int)) (mod &n)))
                                    ==> (&a pow ((2 EXP e * m) DIV 2) == (&1 :int)) (mod &n) \/
                                        (&a pow ((2 EXP e * m) DIV 2) == -- (&1 :int)) (mod &n) [sufficient13]
                                    proof
                                      now [sufficient14]
                                        assume ODD n [hyp3];
                                        thus (&a pow m == (&1 :int)) (mod &n) \/
                                        (exists i. i < e /\ (&a pow (2 EXP i * m) == -- (&1 :int)) (mod &n))
                                        ==> (&a pow ((2 EXP e * m) DIV 2) == (&1 :int)) (mod &n) \/
                                            (&a pow ((2 EXP e * m) DIV 2) == -- (&1 :int)) (mod &n)
                                        proof
                                          (2 EXP e * m) DIV 2 = 2 EXP (e - 1) * m [first]
                                          proof
                                            exists r. 2 EXP e * m = (2 EXP (e - 1) * m) * 2 + r /\ r < 2 [sufficient15]
                                            proof
                                              take 0;
                                              ~(n - 1 = 0 \/ 2 = 1 \/ ~(2 divides n - 1)) [sufficient24] by (ASM_REWRITE_TAC [NOT_EVEN; DIVIDES_2; ODD_SUB] THEN ASM_ARITH_TAC), case_hyp2, case_hyp4, case_hyp6, hyp, part, part2, hyp3;
                                              ~(index 2 (n - 1) = 0) [sufficient23] by REWRITE_TAC [INDEX_EQ_0], sufficient24;
                                              ~(e = 0) [sufficient22] by EXPAND_TAC "e", case_hyp2, case_hyp4, case_hyp6, hyp, part, part2, hyp3, sufficient23;
                                              e = SUC (e - 1) [sufficient21] by REWRITE_TAC [ARITH_RULE `e = SUC(e - 1) <=> ~(e = 0)`], sufficient22;
                                              2 EXP e = 2 EXP SUC (e - 1) [sufficient20] by AP_TERM_TAC, sufficient21;
                                              2 EXP e = 2 * 2 EXP (e - 1) [sufficient19] by REWRITE_TAC [GSYM (CONJUNCT2 EXP)], sufficient20;
                                              (*) (2 EXP e) = (*) (2 * 2 EXP (e - 1)) [sufficient18] by AP_TERM_TAC, sufficient19;
                                              2 EXP e * m = (2 * 2 EXP (e - 1)) * m [sufficient17] by AP_THM_TAC, case_hyp2, case_hyp4, case_hyp6, hyp, part, part2, hyp3, sufficient18;
                                              2 EXP e * m = (2 * 2 EXP (e - 1)) * m /\ 0 < 2 [sufficient16] by REWRITE_TAC [ARITH], sufficient17;
                                            qed by REWRITE_TAC [ARITH_RULE `(ee * m) * 2 + 0 = (2 * ee) * m`], sufficient16;
                                          qed by MATCH_MP_TAC DIV_UNIQ, sufficient15;
                                          (&a pow m == (&1 :int)) (mod &n) \/
                                          (exists i. i < e /\ (&a pow (2 EXP i * m) == -- (&1 :int)) (mod &n))
                                          ==> (&a pow (2 EXP (e - 1) * m) == (&1 :int)) (mod &n) \/
                                              (&a pow (2 EXP (e - 1) * m) == -- (&1 :int)) (mod &n) [second]
                                          proof
                                            now [first2]
                                              assume (&a pow m == (&1 :int)) (mod &n) [hyp4];
                                              thus (&a pow (2 EXP (e - 1) * m) == (&1 :int)) (mod &n) \/
                                              (&a pow (2 EXP (e - 1) * m) == -- (&1 :int)) (mod &n)
                                              proof
                                                (&a pow (2 EXP (e - 1) * m) == (&1 :int)) (mod &n) [sufficient25] by (REWRITE_TAC [ONCE_REWRITE_RULE [MULT_SYM] (GSYM INT_POW_POW)] THEN ASM_SIMP_TAC [INT_CONG_POW_1]), case_hyp2, case_hyp4, case_hyp6, hyp, part, part2, hyp3, hyp4;
                                              qed by DISJ1_TAC, case_hyp2, case_hyp4, case_hyp6, hyp, part, part2, hyp3, hyp4, sufficient25;
                                            end;
                                            (exists i. i < e /\ (&a pow (2 EXP i * m) == -- (&1 :int)) (mod &n))
                                            ==> (&a pow (2 EXP (e - 1) * m) == (&1 :int)) (mod &n) \/
                                                (&a pow (2 EXP (e - 1) * m) == -- (&1 :int)) (mod &n) [second2]
                                            proof
                                              now [sufficient26]
                                                let i be num;
                                                assume i < e [hyp5];
                                                assume (&a pow (2 EXP i * m) == -- (&1 :int)) (mod &n) [hyp6];
                                                thus (&a pow (2 EXP (e - 1) * m) == (&1 :int)) (mod &n) \/
                                                (&a pow (2 EXP (e - 1) * m) == -- (&1 :int)) (mod &n)
                                                proof
                                                  e - 1 = SUC (i + e - i - 2) \/ e - 1 = i [fact] by MATCH_MP
                                                    (ARITH_RULE
                                                       `i < e ==> e - 1 = SUC(i + (e - i - 2)) \/ e - 1 = i`), hyp5;
                                                  (&a pow (2 EXP i) pow m pow 2 pow (2 EXP (e - i - 2)) ==
                                                   (if EVEN (2 * 2 EXP (e - i - 2)) then (&1 :int) else -- (&1 :int)))
                                                  (mod &n)
                                                  ==> (&a pow 2 pow (2 EXP i) pow (2 EXP (e - i - 2)) pow m == (&1 :int))
                                                      (mod &n) [sufficient33] by REWRITE_TAC [EVEN_MULT; ARITH; INT_POW_POW; MULT_AC];
                                                  (&a pow (2 EXP i * m) pow (2 * 2 EXP (e - i - 2)) ==
                                                   -- (&1 :int) pow (2 * 2 EXP (e - i - 2)))
                                                  (mod &n)
                                                  ==> (&a pow ((2 * 2 EXP i * 2 EXP (e - i - 2)) * m) == (&1 :int))
                                                      (mod &n) [sufficient32] by REWRITE_TAC [GSYM INT_POW_POW; INT_POW_NEG; INT_POW_ONE], sufficient33;
                                                  (&a pow ((2 * 2 EXP i * 2 EXP (e - i - 2)) * m) == (&1 :int)) (mod &n) [sufficient31] by FIRST_X_ASSUM
                                                    ((o) ((o) MP_TAC (SPEC `2 * 2 EXP (e - i - 2)`))
                                                       (MATCH_MP INT_CONG_POW)), case_hyp2, case_hyp4, case_hyp6, hyp, part, part2, hyp3, hyp5, hyp6, sufficient32;
                                                  (&a pow (2 EXP SUC (i + e - i - 2) * m) == (&1 :int)) (mod &n) [sufficient30] by REWRITE_TAC [EXP; EXP_ADD], sufficient31;
                                                  e - 1 = SUC (i + e - i - 2)
                                                  ==> (&a pow (2 EXP SUC (i + e - i - 2) * m) == (&1 :int)) (mod &n) [sufficient29] by DISCH_THEN SUBST1_TAC, case_hyp2, case_hyp4, case_hyp6, hyp, part, part2, hyp3, hyp5, hyp6, sufficient30;
                                                  (e - 1 = SUC (i + e - i - 2)
                                                   ==> (&a pow (2 EXP (e - 1) * m) == (&1 :int)) (mod &n)) /\
                                                  (e - 1 = i ==> (&a pow (2 EXP (e - 1) * m) == -- (&1 :int)) (mod &n)) [sufficient28] by ASM_SIMP_TAC [], case_hyp2, case_hyp4, case_hyp6, hyp, part, part2, hyp3, hyp5, hyp6, sufficient29;
                                                  e - 1 = SUC (i + e - i - 2) \/ e - 1 = i
                                                  ==> (&a pow (2 EXP (e - 1) * m) == (&1 :int)) (mod &n) \/
                                                      (&a pow (2 EXP (e - 1) * m) == -- (&1 :int)) (mod &n) [sufficient27] by MATCH_MP_TAC MONO_OR, sufficient28;
                                                qed by MATCH_MP_TAC, sufficient27, fact;
                                              end;
                                            qed by DISCH_THEN (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC), case_hyp2, case_hyp4, case_hyp6, hyp, part, part2, hyp3, sufficient26;
                                          qed by DISCH_THEN (DISJ_CASES_THEN2 ASSUME_TAC MP_TAC), case_hyp2, case_hyp4, case_hyp6, hyp, part, part2, hyp3, first2, second2;
                                        qed by SUBGOAL_THEN `(2 EXP e * m) DIV 2 = 2 EXP (e - 1) * m`
                                          SUBST1_TAC, case_hyp2, case_hyp4, case_hyp6, hyp, part, part2, hyp3, first, second;
                                      end;
                                    qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), case_hyp2, case_hyp4, case_hyp6, hyp, part, part2, sufficient14;
                                  qed by SIMP_TAC [DIV_MULT; EXP_EQ_0; ARITH_EQ], case_hyp2, case_hyp4, case_hyp6, hyp, part, part2, sufficient13;
                                qed by SUBST1_TAC (SYM (ASSUME `2 EXP e * m = n - 1`)), case_hyp2, case_hyp4, case_hyp6, hyp, part, part2, sufficient12;
                              qed by CONV_TAC (TOP_DEPTH_CONV let_CONV), case_hyp2, case_hyp4, case_hyp6, hyp, part, part2, sufficient11;
                            qed by REWRITE_TAC [DIVIDES_2; NOT_EVEN; LEFT_IMP_EXISTS_THM], sufficient10;
                          end;
                        qed by ABBREV_TAC `e = index 2 (n - 1)`, case_hyp2, case_hyp4, case_hyp6, sufficient9;
                      qed by ASM_REWRITE_TAC
                        [ARITH_EQ; ARITH_RULE `n - 1 = 0 <=> n = 0 \/ n = 1`], case_hyp2, case_hyp4, case_hyp6, sufficient8;
                    qed by MP_TAC (SPECL [`n - 1`; `2`] INDEX_DECOMPOSITION), case_hyp2, case_hyp4, case_hyp6, sufficient7;
                  qed by REWRITE_TAC
                    [INTEGER_RULE
                       `(x:int == n - z) (mod n) <=> (x == --z) (mod n)`], sufficient6;
                qed by ASM_SIMP_TAC [GSYM INT_OF_NUM_SUB; LE_1], case_hyp2, case_hyp4, case_hyp6, sufficient5;
              qed by REWRITE_TAC [num_congruent; GSYM INT_OF_NUM_POW], sufficient4;
            end;
          end;
        qed by ASM_REWRITE_TAC [], case_hyp2, sufficient3;
      end;
    qed by REWRITE_TAC [miller_rabin_pseudoprime; weak_euler_pseudoprime], sufficient2;
  end;
qed by MAP_EVERY X_GEN_TAC [`a:num`; `n:num`], sufficient;
|miz}));;

let MILLER_RABIN_EQ_WEAK_EULER_PSEUDOPRIME = Miz3_inline.prove_block
 (`!a n. ~(n = 2) /\ (?p k. prime p /\ ODD p /\ p EXP k = n) \/
         (n == 3) (mod 4)
         ==> (miller_rabin_pseudoprime a n <=> weak_euler_pseudoprime a n)`,
  ("@binding:Examples/pseudoprime.ml:438:4:MILLER_RABIN_EQ_WEAK_EULER_PSEUDOPRIME:0", {miz|proof
  let a n be num;
  cases;
  suppose n = 2 [case_hyp];
    (2 == 3) (mod 4)
    ==> (miller_rabin_pseudoprime a 2 <=> weak_euler_pseudoprime a 2) [sufficient] by (REWRITE_TAC [CONG] THEN CONV_TAC NUM_REDUCE_CONV), case_hyp;
  qed by ASM_REWRITE_TAC [], case_hyp, sufficient;
  suppose ~(n = 2) [case_hyp2];
    (exists p k. prime p /\ ODD p /\ p EXP k = n) \/ (n == 3) (mod 4)
    ==> (miller_rabin_pseudoprime a n <=> weak_euler_pseudoprime a n) [sufficient2]
    proof
      now [first]
        assume exists p k. prime p /\ ODD p /\ p EXP k = n [hyp];
        thus miller_rabin_pseudoprime a n <=> weak_euler_pseudoprime a n
        proof
          miller_rabin_pseudoprime a n ==> weak_euler_pseudoprime a n [forward] by ASM_SIMP_TAC [MILLER_RABIN_IMP_WEAK_EULER_PSEUDOPRIME], case_hyp2;
          weak_euler_pseudoprime a n ==> miller_rabin_pseudoprime a n [backward] by (ASM_SIMP_TAC [MILLER_RABIN_EQ_FERMAT_PSEUDOPRIME] THEN REWRITE_TAC [WEAK_EULER_IMP_FERMAT_PSEUDOPRIME]), case_hyp2, hyp;
        qed by EQ_TAC, forward, backward;
      end;
      (n == 3) (mod 4)
      ==> (miller_rabin_pseudoprime a n <=> weak_euler_pseudoprime a n) [second]
      proof
        n MOD 4 = 3 MOD 4
        ==> (miller_rabin_pseudoprime a n <=> weak_euler_pseudoprime a n) [sufficient3]
        proof
          n MOD 4 = 3 MOD 4
          ==> (n = 2 \/
               ODD n /\
               (let e = index 2 (n - 1) in
                let k = (n - 1) DIV 2 EXP e in
                (a EXP k == 1) (mod n) \/
                (exists i. i < e /\ (a EXP (2 EXP i * k) == n - 1) (mod n))) <=>
               ODD n /\
               ((&a pow ((n - 1) DIV 2) == (&1 :int)) (mod &n) \/
                (&a pow ((n - 1) DIV 2) == -- (&1 :int)) (mod &n))) [sufficient4]
          proof
            cases;
            suppose n = 0 [case_hyp3];
            qed by (ASM_REWRITE_TAC [] THEN CONV_TAC NUM_REDUCE_CONV), case_hyp2, case_hyp3;
            suppose ~(n = 0) [case_hyp4];
              n MOD 4 = 3 MOD 4
              ==> (ODD n /\
                   (let e = index 2 (n - 1) in
                    let k = (n - 1) DIV 2 EXP e in
                    (a EXP k == 1) (mod n) \/
                    (exists i. i < e /\ (a EXP (2 EXP i * k) == n - 1) (mod n))) <=>
                   ODD n /\
                   ((&a pow ((n - 1) DIV 2) == (&1 :int)) (mod &n) \/
                    (&a pow ((n - 1) DIV 2) == -- (&1 :int)) (mod &n))) [sufficient5]
              proof
                n MOD 4 = 3
                ==> (ODD n /\
                     (let e = index 2 (n - 1) in
                      let k = (n - 1) DIV 2 EXP e in
                      (a EXP k == 1) (mod n) \/
                      (exists i. i < e /\ (a EXP (2 EXP i * k) == n - 1) (mod n))) <=>
                     ODD n /\
                     ((&a pow ((n - 1) DIV 2) == (&1 :int)) (mod &n) \/
                      (&a pow ((n - 1) DIV 2) == -- (&1 :int)) (mod &n))) [sufficient6]
                proof
                  cases;
                  suppose ODD n [case_hyp5];
                    n MOD 4 = 3
                    ==> ((let e = index 2 (n - 1) in
                          let k = (n - 1) DIV 2 EXP e in
                          (a EXP k == 1) (mod n) \/
                          (exists i. i < e /\ n divides a EXP (2 EXP i * k) + 1)) <=>
                         (&a pow ((n - 1) DIV 2) == (&1 :int)) (mod &n) \/
                         (&a pow ((n - 1) DIV 2) == -- (&1 :int)) (mod &n)) [sufficient7]
                    proof
                      n MOD 4 = 3
                      ==> ((let e = index 2 (n - 1) in
                            let k = (n - 1) DIV 2 EXP e in
                            (&(a EXP k) == (&1 :int)) (mod &n) \/
                            (exists i.
                                 i < e /\ &n divides &(a EXP (2 EXP i * k)) + (&1 :int))) <=>
                           (&a pow ((n - 1) DIV 2) == (&1 :int)) (mod &n) \/
                           (&a pow ((n - 1) DIV 2) == -- (&1 :int)) (mod &n)) [sufficient8]
                      proof
                        n MOD 4 = 3
                        ==> ((let e = index 2 (n - 1) in
                              let k = (n - 1) DIV 2 EXP e in
                              (&a pow k == (&1 :int)) (mod &n) \/
                              (exists i.
                                   i < e /\ (&a pow (2 EXP i * k) == -- (&1 :int)) (mod &n))) <=>
                             (&a pow ((n - 1) DIV 2) == (&1 :int)) (mod &n) \/
                             (&a pow ((n - 1) DIV 2) == -- (&1 :int)) (mod &n)) [sufficient9]
                        proof
                          (let e = index 2 (2 * (2 * n DIV 4 + 1)) in
                           let k = (2 * (2 * n DIV 4 + 1)) DIV 2 EXP e in
                           (&a pow k == (&1 :int)) (mod &n) \/
                           (exists i. i < e /\ (&a pow (2 EXP i * k) == -- (&1 :int)) (mod &n))) <=>
                          (&a pow ((2 * (2 * n DIV 4 + 1)) DIV 2) == (&1 :int)) (mod &n) \/
                          (&a pow ((2 * (2 * n DIV 4 + 1)) DIV 2) == -- (&1 :int)) (mod &n) [sufficient10]
                          proof
                            now [sufficient11]
                              let m be num;
                              assume n DIV 4 = m [hyp2];
                              thus (let e = index 2 (2 * (2 * m + 1)) in
                               let k = (2 * (2 * m + 1)) DIV 2 EXP e in
                               (&a pow k == (&1 :int)) (mod &n) \/
                               (exists i. i < e /\ (&a pow (2 EXP i * k) == -- (&1 :int)) (mod &n))) <=>
                              (&a pow ((2 * (2 * m + 1)) DIV 2) == (&1 :int)) (mod &n) \/
                              (&a pow ((2 * (2 * m + 1)) DIV 2) == -- (&1 :int)) (mod &n)
                              proof
                                (&a pow (2 * m + 1) == (&1 :int)) (mod &n) \/
                                (exists i.
                                     i < 1 /\ (&a pow (2 EXP i * (2 * m + 1)) == -- (&1 :int)) (mod &n)) <=>
                                (&a pow (2 * m + 1) == (&1 :int)) (mod &n) \/
                                (&a pow (2 * m + 1) == -- (&1 :int)) (mod &n) [sufficient16] by REWRITE_TAC [ARITH_RULE `i < 1 <=> i = 0`; UNWIND_THM2; EXP; MULT_CLAUSES];
                                (&a pow ((2 * (2 * m + 1)) DIV 2) == (&1 :int)) (mod &n) \/
                                (exists i.
                                     i < 1 /\
                                     (&a pow (2 EXP i * (2 * (2 * m + 1)) DIV 2) == -- (&1 :int))
                                     (mod &n)) <=>
                                (&a pow ((2 * (2 * m + 1)) DIV 2) == (&1 :int)) (mod &n) \/
                                (&a pow ((2 * (2 * m + 1)) DIV 2) == -- (&1 :int)) (mod &n) [sufficient15] by REWRITE_TAC [ARITH_RULE `(2 * n) DIV 2 = n`], sufficient16;
                                (&a pow ((2 * (2 * m + 1)) DIV 2 EXP 1) == (&1 :int)) (mod &n) \/
                                (exists i.
                                     i < 1 /\
                                     (&a pow (2 EXP i * (2 * (2 * m + 1)) DIV 2 EXP 1) == -- (&1 :int))
                                     (mod &n)) <=>
                                (&a pow ((2 * (2 * m + 1)) DIV 2) == (&1 :int)) (mod &n) \/
                                (&a pow ((2 * (2 * m + 1)) DIV 2) == -- (&1 :int)) (mod &n) [sufficient14] by CONV_TAC NUM_REDUCE_CONV, case_hyp2, case_hyp4, case_hyp5, hyp2, sufficient15;
                                (let e = 1 in
                                 let k = (2 * (2 * m + 1)) DIV 2 EXP e in
                                 (&a pow k == (&1 :int)) (mod &n) \/
                                 (exists i. i < e /\ (&a pow (2 EXP i * k) == -- (&1 :int)) (mod &n))) <=>
                                (&a pow ((2 * (2 * m + 1)) DIV 2) == (&1 :int)) (mod &n) \/
                                (&a pow ((2 * (2 * m + 1)) DIV 2) == -- (&1 :int)) (mod &n) [sufficient13] by CONV_TAC (TOP_DEPTH_CONV let_CONV), case_hyp2, case_hyp4, case_hyp5, hyp2, sufficient14;
                                (let e = 1 + index 2 (2 * m + 1) in
                                 let k = (2 * (2 * m + 1)) DIV 2 EXP e in
                                 (&a pow k == (&1 :int)) (mod &n) \/
                                 (exists i. i < e /\ (&a pow (2 EXP i * k) == -- (&1 :int)) (mod &n))) <=>
                                (&a pow ((2 * (2 * m + 1)) DIV 2) == (&1 :int)) (mod &n) \/
                                (&a pow ((2 * (2 * m + 1)) DIV 2) == -- (&1 :int)) (mod &n) [sufficient12] by SIMP_TAC [INDEX_ZERO; DIVIDES_2; EVEN_ADD; EVEN_MULT; ARITH], case_hyp2, case_hyp4, case_hyp5, hyp2, sufficient13;
                              qed by SIMP_TAC
                                [INDEX_MUL;
                                PRIME_2;
                                INDEX_REFL;
                                ARITH;
                                ARITH_RULE `~(2 * n + 1 = 0)`], case_hyp2, case_hyp4, case_hyp5, hyp2, sufficient12;
                            end;
                          qed by ABBREV_TAC `m = n DIV 4`, case_hyp2, case_hyp4, case_hyp5, sufficient11;
                        qed by DISCH_THEN
                          ((o) SUBST1_TAC
                             (MATCH_MP
                                (ARITH_RULE
                                   `n MOD 4 = 3 ==> n - 1 = 2 * (2 * (n DIV 4) + 1)`))), case_hyp2, case_hyp4, case_hyp5, sufficient10;
                      qed by REWRITE_TAC
                        [GSYM INT_OF_NUM_POW;
                        INTEGER_RULE `n divides (x + &1:int) <=> (x == -- &1) (mod n)`], sufficient9;
                    qed by REWRITE_TAC [num_divides; GSYM INT_OF_NUM_ADD; num_congruent], sufficient8;
                  qed by ASM_REWRITE_TAC [CONG_MINUS1], case_hyp2, case_hyp4, case_hyp5, sufficient7;
                  suppose ~ODD n [case_hyp6];
                  qed by ASM_REWRITE_TAC [CONG_MINUS1], case_hyp6;
                end;
              qed by CONV_TAC NUM_REDUCE_CONV, case_hyp2, case_hyp4, sufficient6;
            qed by ASM_REWRITE_TAC [], case_hyp2, case_hyp4, sufficient5;
          end;
        qed by REWRITE_TAC [weak_euler_pseudoprime; miller_rabin_pseudoprime], sufficient4;
      qed by REWRITE_TAC [CONG], sufficient3;
    qed by DISCH_THEN (DISJ_CASES_THEN2 ASSUME_TAC MP_TAC), case_hyp2, first, second;
  qed by ASM_REWRITE_TAC [], case_hyp2, sufficient2;
end;
|miz}));;

let ABSOLUTE_WEAK_EULER_PSEUDOPRIME,ABSOLUTE_WEAK_EULER_PSEUDOPRIME_ALT =
 ((Miz3_inline.theorem "@binding:Examples/pseudoprime.ml:467:4:ABSOLUTE_WEAK_EULER_PSEUDOPRIME:0" {miz|!(n:num).
    (!(a:num).
         (num_coprime:num#num->bool) ((a:num),(n:num))
         ==> (weak_euler_pseudoprime:num->num->bool) (a:num) (n:num)) =
    ((ODD:num->bool) (n:num) /\
     ((prime:num->bool) (n:num) \/
      (squarefree:num->bool) (n:num) /\
      (!(p:num).
           (prime:num->bool) (p:num) /\
           (num_divides:num->num->bool) (p:num) (n:num)
           ==> (num_divides:num->num->bool) ((p:num) - 1)
               (((n:num) - 1) DIV 2)))) [1]
proof
  !(n:num).
      (!(a:num).
           (num_coprime:num#num->bool) ((a:num),(n:num))
           ==> (weak_euler_pseudoprime:num->num->bool) (a:num) (n:num)) =
      ((ODD:num->bool) (n:num) /\
       ((prime:num->bool) (n:num) \/
        (squarefree:num->bool) (n:num) /\
        (!(p:num).
             (prime:num->bool) (p:num) /\
             (num_divides:num->num->bool) (p:num) (n:num)
             ==> (num_divides:num->num->bool) ((p:num) - 1)
                 (((n:num) - 1) DIV 2)))) /\
      (!(a:num).
           (num_coprime:num#num->bool) ((a:num),(n:num))
           ==> (weak_euler_pseudoprime:num->num->bool) (a:num) (n:num)) =
      ((ODD:num->bool) (n:num) /\
       ((prime:num->bool) (n:num) \/
        (!(a:num).
             (num_coprime:num#num->bool) ((a:num),(n:num))
             ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                 ((num_mod:num->num->num->bool) (n:num))))) [2]
  proof
    let n be num;
    (ODD:num->bool) (n:num)
    ==> (!(a:num).
             (num_coprime:num#num->bool) ((a:num),(n:num))
             ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                 (n:num)) =
        ((ODD:num->bool) (n:num) /\
         ((prime:num->bool) (n:num) \/
          (squarefree:num->bool) (n:num) /\
          (!(p:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n:num)
               ==> (num_divides:num->num->bool) ((p:num) - 1)
                   (((n:num) - 1) DIV 2)))) /\
        (!(a:num).
             (num_coprime:num#num->bool) ((a:num),(n:num))
             ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                 (n:num)) =
        ((ODD:num->bool) (n:num) /\
         ((prime:num->bool) (n:num) \/
          (!(a:num).
               (num_coprime:num#num->bool) ((a:num),(n:num))
               ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                   ((num_mod:num->num->num->bool) (n:num))))) [3]
    proof
      assume (ODD:num->bool) (n:num) [4];
      (prime:num->bool) (n:num)
      ==> (!(a:num).
               (num_coprime:num#num->bool) ((a:num),(n:num))
               ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                   (n:num)) =
          ((prime:num->bool) (n:num) \/
           (squarefree:num->bool) (n:num) /\
           (!(p:num).
                (prime:num->bool) (p:num) /\
                (num_divides:num->num->bool) (p:num) (n:num)
                ==> (num_divides:num->num->bool) ((p:num) - 1)
                    (((n:num) - 1) DIV 2))) /\
          (!(a:num).
               (num_coprime:num#num->bool) ((a:num),(n:num))
               ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                   (n:num)) =
          ((prime:num->bool) (n:num) \/
           (!(a:num).
                (num_coprime:num#num->bool) ((a:num),(n:num))
                ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                    ((num_mod:num->num->num->bool) (n:num)))) [5]
      proof
        assume (prime:num->bool) (n:num) [6];
        !(a:num).
            (num_coprime:num#num->bool) ((a:num),(n:num))
            ==> (weak_euler_pseudoprime:num->num->bool) (a:num) (n:num) [7] by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC
  [COPRIME_SYM;
  PRIME_COPRIME_EQ;
  PRIME_IMP_WEAK_EULER_PSEUDOPRIME;
  NUM_REDUCE_CONV (parse_term "ODD 2")]),4,6;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,6,7;
      ~(prime:num->bool) (n:num)
      ==> (!(a:num).
               (num_coprime:num#num->bool) ((a:num),(n:num))
               ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                   (n:num)) =
          ((prime:num->bool) (n:num) \/
           (squarefree:num->bool) (n:num) /\
           (!(p:num).
                (prime:num->bool) (p:num) /\
                (num_divides:num->num->bool) (p:num) (n:num)
                ==> (num_divides:num->num->bool) ((p:num) - 1)
                    (((n:num) - 1) DIV 2))) /\
          (!(a:num).
               (num_coprime:num#num->bool) ((a:num),(n:num))
               ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                   (n:num)) =
          ((prime:num->bool) (n:num) \/
           (!(a:num).
                (num_coprime:num#num->bool) ((a:num),(n:num))
                ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                    ((num_mod:num->num->num->bool) (n:num)))) [8]
      proof
        assume ~(prime:num->bool) (n:num) [9];
        (n:num) = 1
        ==> (!(a:num).
                 (num_coprime:num#num->bool) ((a:num),(n:num))
                 ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                     (n:num)) =
            ((squarefree:num->bool) (n:num) /\
             (!(p:num).
                  (prime:num->bool) (p:num) /\
                  (num_divides:num->num->bool) (p:num) (n:num)
                  ==> (num_divides:num->num->bool) ((p:num) - 1)
                      (((n:num) - 1) DIV 2))) /\
            (!(a:num).
                 (num_coprime:num#num->bool) ((a:num),(n:num))
                 ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                     (n:num)) =
            (!(a:num).
                 (num_coprime:num#num->bool) ((a:num),(n:num))
                 ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                     ((num_mod:num->num->num->bool) (n:num))) [10]
        proof
          assume (n:num) = 1 [11];
          (squarefree:num->bool) 1 /\
          (!(p:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) 1
               ==> (num_divides:num->num->bool) ((p:num) - 1) 0) [12]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [DIVIDES_0; SQUAREFREE_1]),4,9,11;
          (squarefree:num->bool) 1 /\
          (!(p:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) 1
               ==> (num_divides:num->num->bool) ((p:num) - 1)
                   ((1 - 1) DIV 2)) [13]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC NUM_REDUCE_CONV),4,9,11,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [weak_euler_pseudoprime; CONG_MOD_1; INT_CONG_MOD_1]),4,9,11,13;
        ~((n:num) = 1)
        ==> (!(a:num).
                 (num_coprime:num#num->bool) ((a:num),(n:num))
                 ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                     (n:num)) =
            ((squarefree:num->bool) (n:num) /\
             (!(p:num).
                  (prime:num->bool) (p:num) /\
                  (num_divides:num->num->bool) (p:num) (n:num)
                  ==> (num_divides:num->num->bool) ((p:num) - 1)
                      (((n:num) - 1) DIV 2))) /\
            (!(a:num).
                 (num_coprime:num#num->bool) ((a:num),(n:num))
                 ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                     (n:num)) =
            (!(a:num).
                 (num_coprime:num#num->bool) ((a:num),(n:num))
                 ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                     ((num_mod:num->num->num->bool) (n:num))) [14]
        proof
          assume ~((n:num) = 1) [15];
          (!(a:num).
               (num_coprime:num#num->bool) ((a:num),(n:num))
               ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                   ((num_mod:num->num->num->bool) (n:num)))
          ==> (!(a:num).
                   (num_coprime:num#num->bool) ((a:num),(n:num))
                   ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                       (n:num)) [16]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [weak_euler_pseudoprime; INT_OF_NUM_POW; GSYM num_congruent]),4,9,15;
          (!(p:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n:num)
               ==> (num_divides:num->num->bool) ((p:num) - 1)
                   (((n:num) - 1) DIV 2))
          ==> (squarefree:num->bool) (n:num)
          ==> (!(a:num).
                   (num_coprime:num#num->bool) ((a:num),(n:num))
                   ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                       ((num_mod:num->num->num->bool) (n:num))) [17]
          proof
            assume !(p:num).
                       (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (n:num)
                       ==> (num_divides:num->num->bool) ((p:num) - 1)
                           (((n:num) - 1) DIV 2) [18];
            assume (squarefree:num->bool) (n:num) [19];
            !(a:num).
                (num_coprime:num#num->bool) ((a:num),(n:num))
                ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                    ((num_mod:num->num->num->bool) (n:num)) [20]
            proof
              let a be num;
              (num_coprime:num#num->bool) ((a:num),(n:num))
              ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                  ((num_mod:num->num->num->bool) (n:num)) [21]
              proof
                assume (num_coprime:num#num->bool) ((a:num),(n:num)) [22];
                !(p:num).
                    (prime:num->bool) (p:num) /\
                    (num_divides:num->num->bool) (p:num) (n:num)
                    ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                        ((num_mod:num->num->num->bool) (p:num)) [23]
                proof
                  let p be num;
                  (num_divides:num->num->bool) (p:num) (n:num)
                  ==> (prime:num->bool) (p:num)
                  ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                      ((num_mod:num->num->num->bool) (p:num)) [24]
                  proof
                    assume (num_divides:num->num->bool) (p:num) (n:num) [25];
                    assume (prime:num->bool) (p:num) [26];
                    !(m:num).
                        ((a:num) EXP (((p:num) - 1) * (m:num)) == 1)
                        ((num_mod:num->num->num->bool) (p:num)) [27]
                    proof
                      let m be num;
                      (num_divides:num->num->bool) (p:num) (n:num)
                      ==> (num_coprime:num#num->bool) ((a:num),(n:num))
                      ==> (num_coprime:num#num->bool) ((a:num),(p:num)) [28]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (CONV_TAC NUMBER_RULE),4,9,15,19,26;
                      (num_divides:num->num->bool) (p:num) (n:num)
                      ==> (num_coprime:num#num->bool) ((a:num),(n:num))
                      ==> (prime:num->bool) (p:num) /\
                          (num_coprime:num#num->bool) ((a:num),(p:num)) [29]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,9,15,19,26,28;
                      (prime:num->bool) (p:num) /\
                      (num_coprime:num#num->bool) ((a:num),(p:num)) [30]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "coprime(a:num,n)"; parse_term "(p:num) divides n"]),4,9,15,19,22,26,25,29;
                      ((a:num) EXP ((p:num) - 1) == 1)
                      ((num_mod:num->num->num->bool) (p:num)) [31]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FERMAT_LITTLE_PRIME),4,9,15,19,22,26,25,30;
                      ((a:num) EXP ((p:num) - 1) EXP (m:num) == 1)
                      ((num_mod:num->num->num->bool) (p:num)) [32]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONG_EXP_1),4,9,15,19,22,26,25,31;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM EXP_EXP]),4,9,15,19,22,26,25,32;
                    (?(x:num).
                         ((n:num) - 1) DIV 2 = ((p:num) - 1) * (x:num))
                    ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                        ((num_mod:num->num->num->bool) (p:num)) [33]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "m:num") SUBST1_TAC)),4,9,15,19,22,26,25,27;
                    ((prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n:num)
                     ==> (num_divides:num->num->bool) ((p:num) - 1)
                         (((n:num) - 1) DIV 2))
                    ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                        ((num_mod:num->num->num->bool) (p:num)) [34]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [divides]),4,9,15,19,22,26,25,33;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "p:num")))),4,9,15,19,18,22,26,25,34;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,9,15,19,18,22,24;
                (squarefree:num->bool) (n:num) /\
                (!(p:num).
                     (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n:num)
                     ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                         ((num_mod:num->num->num->bool) (p:num))) [35]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,9,15,19,18,22,23;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONG_MOD_SQUAREFREE),4,9,15,19,18,22,35;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),4,9,15,19,18,21;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "a:num")),4,9,15,19,18,20;
          (squarefree:num->bool) (n:num) /\
          (!(p:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n:num)
               ==> (num_divides:num->num->bool) ((p:num) - 1)
                   (((n:num) - 1) DIV 2))
          ==> (!(a:num).
                   (num_coprime:num#num->bool) ((a:num),(n:num))
                   ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                       ((num_mod:num->num->num->bool) (n:num))) [36]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),4,9,15,17;
          (!(a:num).
               (num_coprime:num#num->bool) ((a:num),(n:num))
               ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                   (n:num))
          ==> (squarefree:num->bool) (n:num) /\
              (!(p:num).
                   (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (n:num)
                   ==> (num_divides:num->num->bool) ((p:num) - 1)
                       (((n:num) - 1) DIV 2)) [37]
          proof
            assume !(a:num).
                       (num_coprime:num#num->bool) ((a:num),(n:num))
                       ==> (weak_euler_pseudoprime:num->num->bool)
                           (a:num)
                           (n:num) [38];
            (n:num) = 0
            ==> (squarefree:num->bool) (n:num) /\
                (!(p:num).
                     (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n:num)
                     ==> (num_divides:num->num->bool) ((p:num) - 1)
                         (((n:num) - 1) DIV 2)) [39]
            proof
              assume (n:num) = 0 [40];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [ODD]),4,9,15,38,40;
            (carmichael_number:num->bool) (n:num)
            ==> (squarefree:num->bool) (n:num) /\
                (!(p:num).
                     (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n:num)
                     ==> (num_divides:num->num->bool) ((p:num) - 1)
                         (((n:num) - 1) DIV 2)) [41]
            proof
              assume (carmichael_number:num->bool) (n:num) [42];
              (squarefree:num->bool) (n:num)
              ==> 2 <= (n:num)
              ==> (!(p:num).
                       (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (n:num)
                       ==> (num_divides:num->num->bool) ((p:num) - 1)
                           ((n:num) - 1))
              ==> (squarefree:num->bool) (n:num) /\
                  (!(p:num).
                       (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (n:num)
                       ==> (num_divides:num->num->bool) ((p:num) - 1)
                           (((n:num) - 1) DIV 2)) [43]
              proof
                assume (squarefree:num->bool) (n:num) [44];
                assume 2 <= (n:num) [45];
                !(p:num).
                    ((prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n:num)
                     ==> (num_divides:num->num->bool) ((p:num) - 1)
                         ((n:num) - 1))
                    ==> (prime:num->bool) (p:num) /\
                        (num_divides:num->num->bool) (p:num) (n:num)
                    ==> (num_divides:num->num->bool) ((p:num) - 1)
                        (((n:num) - 1) DIV 2) [46]
                proof
                  let p be num;
                  (num_divides:num->num->bool) (p:num) (n:num)
                  ==> (prime:num->bool) (p:num)
                  ==> ((prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (n:num)
                       ==> (num_divides:num->num->bool) ((p:num) - 1)
                           ((n:num) - 1))
                  ==> (num_divides:num->num->bool) ((p:num) - 1)
                      (((n:num) - 1) DIV 2) [47]
                  proof
                    assume (num_divides:num->num->bool) (p:num) (n:num) [48];
                    assume (prime:num->bool) (p:num) [49];
                    !(m:num).
                        (n:num) - 1 = ((p:num) - 1) * (m:num)
                        ==> (num_divides:num->num->bool) ((p:num) - 1)
                            (((n:num) - 1) DIV 2) [50]
                    proof
                      let m be num;
                      (EVEN:num->bool) (m:num)
                      ==> (n:num) - 1 = ((p:num) - 1) * (m:num)
                      ==> (num_divides:num->num->bool) ((p:num) - 1)
                          (((n:num) - 1) DIV 2) [51]
                      proof
                        assume (EVEN:num->bool) (m:num) [52];
                        !(q:num).
                            (n:num) - 1 = ((p:num) - 1) * 2 * (q:num)
                            ==> (num_divides:num->num->bool)
                                ((p:num) - 1)
                                (((n:num) - 1) DIV 2) [53]
                        proof
                          let q be num;
                          (num_divides:num->num->bool) ((p:num) - 1)
                          (((p:num) - 1) * (q:num)) [54]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC NUMBER_RULE),4,9,15,38,45,44,49,48;
                          (num_divides:num->num->bool) ((p:num) - 1)
                          ((((p:num) - 1) * 2 * (q:num)) DIV 2) [55]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "(a * 2 * b) DIV 2 = a * b")]),4,9,15,38,45,44,49,48,54;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),4,9,15,38,45,44,49,48,55;
                        (?(m':num). (m:num) = 2 * (m':num))
                        ==> (n:num) - 1 = ((p:num) - 1) * (m:num)
                        ==> (num_divides:num->num->bool) ((p:num) - 1)
                            (((n:num) - 1) DIV 2) [56]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "q:num") SUBST1_TAC)),4,9,15,38,45,44,49,48,53;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [EVEN_EXISTS]))),4,9,15,38,45,44,49,48,52,56;
                      (ODD:num->bool) (m:num)
                      ==> (n:num) - 1 = ((p:num) - 1) * (m:num)
                      ==> (num_divides:num->num->bool) ((p:num) - 1)
                          (((n:num) - 1) DIV 2) [57]
                      proof
                        assume (ODD:num->bool) (m:num) [58];
                        ((p:num) - 1) * (m:num) = (n:num) - 1
                        ==> (num_divides:num->num->bool) ((p:num) - 1)
                            (((n:num) - 1) DIV 2) [59]
                        proof
                          assume ((p:num) - 1) * (m:num) = (n:num) - 1 [60];
                          ?(q:num). (p:num) * (q:num) = (n:num) [61]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [divides]),4,9,15,38,45,44,49,48,58,60;
                          !(q:num).
                              (p:num) * (q:num) = (n:num) ==> (F:bool) [62]
                          proof
                            let q be num;
                            assume (p:num) * (q:num) = (n:num) [63];
                            (num_coprime:num#num->bool)
                            ((p:num),(q:num)) [64]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SQUAREFREE_MUL]),4,9,15,38,45,44,49,48,58,60,63;
                            (num_coprime:num#num->bool)
                            ((p:num),(q:num))
                            ==> (F:bool) [65]
                            proof
                              assume (num_coprime:num#num->bool)
                                     ((p:num),(q:num)) [66];
                              3 <= (p:num) [67] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [ODD_PRIME;
  PRIME_ODD;
  CARMICHAEL_NUMBER_IMP_ODD;
  ODD_MULT;
  NUM_ODD_CONV (parse_term "ODD 2")]),4,9,15,38,45,44,49,48,58,60,63,66;
                              !(b:num).
                                  ~(?(x:num).
                                        ((x:num) EXP 2 == (b:num))
                                        ((num_mod:num->num->num->bool)
                                        (p:num)))
                                  ==> (num_coprime:num#num->bool)
                                      ((p:num),(b:num))
                                  ==> (b:num) < (p:num)
                                  ==> (F:bool) [68]
                              proof
                                let b be num;
                                assume ~(?(x:num).
                                             ((x:num) EXP 2 == (b:num))
                                             ((num_mod:num->num->num->bool)
                                             (p:num))) [69];
                                assume (num_coprime:num#num->bool)
                                       ((p:num),(b:num)) [70];
                                assume (b:num) < (p:num) [71];
                                !(a:num).
                                    ~(((a:num) == (b:num))
                                      ((num_mod:num->num->num->bool)
                                      (p:num)) /\
                                      ((a:num) == 1)
                                      ((num_mod:num->num->num->bool)
                                      (q:num))) [72]
                                proof
                                  let a be num;
                                  ((a:num) == 1)
                                  ((num_mod:num->num->num->bool)
                                  (q:num))
                                  ==> ((a:num) == (b:num))
                                      ((num_mod:num->num->num->bool)
                                      (p:num))
                                  ==> (F:bool) [73]
                                  proof
                                    assume ((a:num) == 1)
                                           ((num_mod:num->num->num->bool)
                                           (q:num)) [74];
                                    assume ((a:num) == (b:num))
                                           ((num_mod:num->num->num->bool)
                                           (p:num)) [75];
                                    ((a:num) == (b:num))
                                    ((num_mod:num->num->num->bool)
                                    (p:num))
                                    ==> (num_coprime:num#num->bool)
                                        ((p:num),(b:num))
                                    ==> (num_coprime:num#num->bool)
                                        ((a:num),(p:num)) [76]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC NUMBER_RULE),4,9,15,45,44,49,48,58,60,63,66,71,69,74;
                                    (num_coprime:num#num->bool)
                                    ((a:num),(p:num)) [77]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "coprime(p:num,b)"; parse_term "(a:num == b) (mod p)"]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,76;
                                    (num_coprime:num#num->bool)
                                    ((a:num),(p:num)) /\
                                    (num_coprime:num#num->bool)
                                    ((a:num),(q:num)) [78]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [NUMBER_RULE (parse_term "(a == 1) (mod q) ==> coprime(a,q)")]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,77;
                                    (num_coprime:num#num->bool)
                                    ((a:num),(p:num) * (q:num)) [79]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COPRIME_RMUL]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,78;
                                    (num_coprime:num#num->bool)
                                    ((a:num),(n:num)) [80]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "n"),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,79;
                                    (prime:num->bool) (p:num) /\
                                    ~((p:num) = 2) [81]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ODD_MULT; NUM_REDUCE_CONV (parse_term "ODD 2")]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74;
                                    (jacobi:num#num->int)
                                    ((a:num),(p:num)) =
                                    (jacobi:num#num->int)
                                    ((b:num),(p:num)) [82]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [JACOBI_CONG]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74;
                                    (num_divides:num->num->bool)
                                    (p:num)
                                    (b:num)
                                    ==> ((int_of_num:num->int)0 ==
                                         (int_pow:int->num->int)
                                         ((int_of_num:num->int)(a:num))
                                         (((p:num) - 1) DIV 2))
                                        ((int_mod:int->int->int->bool)
                                        ((int_of_num:num->int)(p:num)))
                                    ==> ~((int_pow:int->num->int)
                                          ((int_of_num:num->int)
                                          (a:num))
                                          (((n:num) - 1) DIV 2) ==
                                          (int_of_num:num->int)1)
                                         ((int_mod:int->int->int->bool)
                                         ((int_mul:int->int->int)
                                          ((int_of_num:num->int)
                                          (p:num))
                                         ((int_of_num:num->int)(q:num)))) [83]
                                    proof
                                      assume (num_divides:num->num->bool)
                                             (p:num)
                                             (b:num) [84];
                                      (b:num) = 0
                                      ==> ((int_of_num:num->int)0 ==
                                           (int_pow:int->num->int)
                                           ((int_of_num:num->int)
                                           (a:num))
                                           (((p:num) - 1) DIV 2))
                                          ((int_mod:int->int->int->bool)
                                          ((int_of_num:num->int)
                                          (p:num)))
                                      ==> ~((int_pow:int->num->int)
                                            ((int_of_num:num->int)
                                            (a:num))
                                            (((n:num) - 1) DIV 2) ==
                                            (int_of_num:num->int)1)
                                           ((int_mod:int->int->int->bool)
                                           ((int_mul:int->int->int)
                                            ((int_of_num:num->int)
                                            (p:num))
                                           ((int_of_num:num->int)
                                           (q:num)))) [85]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [COPRIME_0; PRIME_1]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,84;
                                      ((num_divides:num->num->bool)
                                       (p:num)
                                       (b:num)
                                       ==> (p:num) <= (b:num) \/
                                           (b:num) = 0)
                                      ==> ((int_of_num:num->int)0 ==
                                           (int_pow:int->num->int)
                                           ((int_of_num:num->int)
                                           (a:num))
                                           (((p:num) - 1) DIV 2))
                                          ((int_mod:int->int->int->bool)
                                          ((int_of_num:num->int)
                                          (p:num)))
                                      ==> ~((int_pow:int->num->int)
                                            ((int_of_num:num->int)
                                            (a:num))
                                            (((n:num) - 1) DIV 2) ==
                                            (int_of_num:num->int)1)
                                           ((int_mod:int->int->int->bool)
                                           ((int_mul:int->int->int)
                                            ((int_of_num:num->int)
                                            (p:num))
                                           ((int_of_num:num->int)
                                           (q:num)))) [86]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM NOT_LT]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,84,85;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPECL [parse_term "p:num"; parse_term "b:num"] DIVIDES_LE)),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,84,86;
                                    ~(num_divides:num->num->bool)
                                     (p:num)
                                     (b:num)
                                    ==> ((int_neg:int->int)
                                         ((int_of_num:num->int)1) ==
                                         (int_pow:int->num->int)
                                         ((int_of_num:num->int)(a:num))
                                         (((p:num) - 1) DIV 2))
                                        ((int_mod:int->int->int->bool)
                                        ((int_of_num:num->int)(p:num)))
                                    ==> ~((int_pow:int->num->int)
                                          ((int_of_num:num->int)
                                          (a:num))
                                          (((n:num) - 1) DIV 2) ==
                                          (int_of_num:num->int)1)
                                         ((int_mod:int->int->int->bool)
                                         ((int_mul:int->int->int)
                                          ((int_of_num:num->int)
                                          (p:num))
                                         ((int_of_num:num->int)(q:num)))) [87]
                                    proof
                                      assume ~(num_divides:num->num->bool)
                                              (p:num)
                                              (b:num) [88];
                                      (ODD:num->bool) (p:num) [89]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ODD_MULT]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,88;
                                      !(r:num).
                                          (p:num) =
                                          (SUC:num->num) (2 * (r:num))
                                          ==> ((p:num) - 1) DIV 2 *
                                              (m:num) =
                                              (((p:num) - 1) * (m:num)) DIV
                                              2 [90]
                                      proof
                                        let r be num;
                                        (2 * (r:num)) DIV 2 * (m:num) =
                                        (2 * (r:num) * (m:num)) DIV 2 [91]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [ARITH_RULE (parse_term "(2 * r) DIV 2 = r")]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,88;
                                        ((SUC:num->num) (2 * (r:num)) -
                                         1) DIV
                                        2 *
                                        (m:num) =
                                        (((SUC:num->num) (2 * (r:num)) -
                                          1) *
                                         (m:num)) DIV
                                        2 [92]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUC_SUB1; GSYM MULT_ASSOC]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,88,91;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,88,92;
                                      !(m':num).
                                          (p:num) =
                                          (SUC:num->num) (2 * (m':num))
                                          ==> ((p:num) - 1) DIV 2 *
                                              (m:num) =
                                              (((p:num) - 1) * (m:num)) DIV
                                              2 [93]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "r:num")),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,88,90;
                                      (ODD:num->bool) (p:num)
                                      ==> ((p:num) - 1) DIV 2 * (m:num) =
                                          (((p:num) - 1) * (m:num)) DIV
                                          2 [94]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ODD_EXISTS; LEFT_IMP_EXISTS_THM]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,88,93;
                                      ((p:num) - 1) DIV 2 * (m:num) =
                                      (((p:num) - 1) * (m:num)) DIV 2 [95]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "ODD p") MP_TAC),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,88,89,94;
                                      ((p:num) - 1) DIV 2 * (m:num) =
                                      ((n:num) - 1) DIV 2 [96]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBST1_TAC (SYM (ASSUME (parse_term "(p - 1) * m = n - 1")))),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,88,95;
                                      ~(num_divides:num->num->bool)
                                       (p:num)
                                       2 [97] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [DIVIDES_PRIME_PRIME;
  ODD_MULT;
  NUM_REDUCE_CONV (parse_term "ODD 2");
  PRIME_2]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,88;
                                      (int_divides:int->int->bool)
                                      ((int_of_num:num->int)(p:num))
                                      ((int_mul:int->int->int)
                                       ((int_of_num:num->int)2)
                                      ((int_of_num:num->int)1))
                                      ==> (F:bool) [98]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INT_OF_NUM_MUL; MULT_CLAUSES; GSYM num_divides]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,88,97;
                                      ~(((int_neg:int->int)
                                         ((int_of_num:num->int)1) ==
                                         (int_pow:int->num->int)
                                         ((int_of_num:num->int)(a:num))
                                         (((n:num) - 1) DIV 2))
                                        ((int_mod:int->int->int->bool)
                                        ((int_of_num:num->int)(p:num))) /\
                                        ((int_pow:int->num->int)
                                         ((int_of_num:num->int)(a:num))
                                         (((n:num) - 1) DIV 2) ==
                                         (int_of_num:num->int)1)
                                        ((int_mod:int->int->int->bool)
                                        ((int_mul:int->int->int)
                                         ((int_of_num:num->int)(p:num))
                                        ((int_of_num:num->int)(q:num))))) [99]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP
        (INTEGER_RULE
           (parse_term
              "(--z:int == a) (mod p) /\\ (a == z) (mod (p * q))\n    ==> p divides &2 * z"))))),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,88,98;
                                      ~(((int_pow:int->num->int)
                                         ((int_neg:int->int)
                                         ((int_of_num:num->int)1))
                                         (m:num) ==
                                         (int_pow:int->num->int)
                                         ((int_of_num:num->int)(a:num))
                                         (((n:num) - 1) DIV 2))
                                        ((int_mod:int->int->int->bool)
                                        ((int_of_num:num->int)(p:num))) /\
                                        ((int_pow:int->num->int)
                                         ((int_of_num:num->int)(a:num))
                                         (((n:num) - 1) DIV 2) ==
                                         (int_of_num:num->int)1)
                                        ((int_mod:int->int->int->bool)
                                        ((int_mul:int->int->int)
                                         ((int_of_num:num->int)(p:num))
                                        ((int_of_num:num->int)(q:num))))) [100]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [INT_POW_NEG; INT_POW_ONE; GSYM NOT_ODD]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,88,99;
                                      ((int_pow:int->num->int)
                                       ((int_neg:int->int)
                                       ((int_of_num:num->int)1))
                                       (m:num) ==
                                       (int_pow:int->num->int)
                                       ((int_of_num:num->int)(a:num))
                                       (((n:num) - 1) DIV 2))
                                      ((int_mod:int->int->int->bool)
                                      ((int_of_num:num->int)(p:num)))
                                      ==> ~((int_pow:int->num->int)
                                            ((int_of_num:num->int)
                                            (a:num))
                                            (((n:num) - 1) DIV 2) ==
                                            (int_of_num:num->int)1)
                                           ((int_mod:int->int->int->bool)
                                           ((int_mul:int->int->int)
                                            ((int_of_num:num->int)
                                            (p:num))
                                           ((int_of_num:num->int)
                                           (q:num)))) [101]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "p ==> ~q <=> ~(p /\\ q)")]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,88,100;
                                      ((int_pow:int->num->int)
                                       ((int_neg:int->int)
                                       ((int_of_num:num->int)1))
                                       (m:num) ==
                                       (int_pow:int->num->int)
                                       ((int_of_num:num->int)(a:num))
                                       (((p:num) - 1) DIV 2 * (m:num)))
                                      ((int_mod:int->int->int->bool)
                                      ((int_of_num:num->int)(p:num)))
                                      ==> ~((int_pow:int->num->int)
                                            ((int_of_num:num->int)
                                            (a:num))
                                            (((n:num) - 1) DIV 2) ==
                                            (int_of_num:num->int)1)
                                           ((int_mod:int->int->int->bool)
                                           ((int_mul:int->int->int)
                                            ((int_of_num:num->int)
                                            (p:num))
                                           ((int_of_num:num->int)
                                           (q:num)))) [102]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(p - 1) DIV 2 * m = (n - 1) DIV 2") SUBST1_TAC),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,88,96,101;
                                      ((int_pow:int->num->int)
                                       ((int_neg:int->int)
                                       ((int_of_num:num->int)1))
                                       (m:num) ==
                                       (int_pow:int->num->int)
                                       ((int_pow:int->num->int)
                                        ((int_of_num:num->int)(a:num))
                                       (((p:num) - 1) DIV 2))
                                       (m:num))
                                      ((int_mod:int->int->int->bool)
                                      ((int_of_num:num->int)(p:num)))
                                      ==> ~((int_pow:int->num->int)
                                            ((int_of_num:num->int)
                                            (a:num))
                                            (((n:num) - 1) DIV 2) ==
                                            (int_of_num:num->int)1)
                                           ((int_mod:int->int->int->bool)
                                           ((int_mul:int->int->int)
                                            ((int_of_num:num->int)
                                            (p:num))
                                           ((int_of_num:num->int)
                                           (q:num)))) [103]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INT_POW_POW]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,88,102;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (SPEC (parse_term "m:num"))) (MATCH_MP INT_CONG_POW))),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,88,103;
                                    ((if (num_divides:num->num->bool)
                                         (p:num)
                                         (b:num)
                                      then (int_of_num:num->int)0
                                      else (int_neg:int->int)
                                           ((int_of_num:num->int)1)) ==
                                     (int_pow:int->num->int)
                                     ((int_of_num:num->int)(a:num))
                                     (((p:num) - 1) DIV 2))
                                    ((int_mod:int->int->int->bool)
                                    ((int_of_num:num->int)(p:num)))
                                    ==> ~((int_pow:int->num->int)
                                          ((int_of_num:num->int)
                                          (a:num))
                                          (((n:num) - 1) DIV 2) ==
                                          (int_of_num:num->int)1)
                                         ((int_mod:int->int->int->bool)
                                         ((int_mul:int->int->int)
                                          ((int_of_num:num->int)
                                          (p:num))
                                         ((int_of_num:num->int)(q:num)))) [104]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,83,87;
                                    ((jacobi:num#num->int)
                                     ((b:num),(p:num)) ==
                                     (int_pow:int->num->int)
                                     ((int_of_num:num->int)(a:num))
                                     (((p:num) - 1) DIV 2))
                                    ((int_mod:int->int->int->bool)
                                    ((int_of_num:num->int)(p:num)))
                                    ==> ~((int_pow:int->num->int)
                                          ((int_of_num:num->int)
                                          (a:num))
                                          (((n:num) - 1) DIV 2) ==
                                          (int_of_num:num->int)1)
                                         ((int_mod:int->int->int->bool)
                                         ((int_mul:int->int->int)
                                          ((int_of_num:num->int)
                                          (p:num))
                                         ((int_of_num:num->int)(q:num)))) [105]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [JACOBI_PRIME]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,104;
                                    ((jacobi:num#num->int)
                                     ((a:num),(p:num)) ==
                                     (int_pow:int->num->int)
                                     ((int_of_num:num->int)(a:num))
                                     (((p:num) - 1) DIV 2))
                                    ((int_mod:int->int->int->bool)
                                    ((int_of_num:num->int)(p:num)))
                                    ==> ~((int_pow:int->num->int)
                                          ((int_of_num:num->int)
                                          (a:num))
                                          (((n:num) - 1) DIV 2) ==
                                          (int_of_num:num->int)1)
                                         ((int_mod:int->int->int->bool)
                                         ((int_mul:int->int->int)
                                          ((int_of_num:num->int)
                                          (p:num))
                                         ((int_of_num:num->int)(q:num)))) [106]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "jacobi(a,p) = jacobi(b,p)") SUBST1_TAC),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,82,105;
                                    ((prime:num->bool) (p:num) /\
                                     ~((p:num) = 2)
                                     ==> ((jacobi:num#num->int)
                                          ((a:num),(p:num)) ==
                                          (int_pow:int->num->int)
                                          ((int_of_num:num->int)
                                          (a:num))
                                          (((p:num) - 1) DIV 2))
                                         ((int_mod:int->int->int->bool)
                                         ((int_of_num:num->int)(p:num))))
                                    ==> ~((int_pow:int->num->int)
                                          ((int_of_num:num->int)
                                          (a:num))
                                          (((n:num) - 1) DIV 2) ==
                                          (int_of_num:num->int)1)
                                         ((int_mod:int->int->int->bool)
                                         ((int_mul:int->int->int)
                                          ((int_of_num:num->int)
                                          (p:num))
                                         ((int_of_num:num->int)(q:num)))) [107]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,81,106;
                                    ~((int_pow:int->num->int)
                                      ((int_of_num:num->int)(a:num))
                                      (((n:num) - 1) DIV 2) ==
                                      (int_of_num:num->int)1)
                                     ((int_mod:int->int->int->bool)
                                     ((int_mul:int->int->int)
                                      ((int_of_num:num->int)(p:num))
                                     ((int_of_num:num->int)(q:num)))) [108]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPECL [parse_term "a:num"; parse_term "p:num"] JACOBI_EULER)),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,107;
                                    ~((q:num) = 0 \/
                                      (q:num) = 1 \/
                                      (q:num) = 2) [109]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [NUM_REDUCE_CONV (parse_term "~ODD 0 /\\ ~ODD 2"); ODD_MULT; MULT_CLAUSES]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74;
                                    (q:num) <= 2 \/ 2 = 0 ==> (F:bool) [110]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [ARITH_RULE (parse_term "q <= 2 \\/ 2 = 0 <=> q = 0 \\/ q = 1 \\/ q = 2")]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,109;
                                    ~(num_divides:num->num->bool)
                                     (q:num)
                                     2 [111]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP DIVIDES_LE))),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,110;
                                    ~(int_divides:int->int->bool)
                                     ((int_of_num:num->int)(q:num))
                                     ((int_mul:int->int->int)
                                      ((int_of_num:num->int)2)
                                     ((int_of_num:num->int)1)) [112]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INT_OF_NUM_MUL; MULT_CLAUSES; GSYM num_divides]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,111;
                                    (((int_pow:int->num->int)
                                      ((int_of_num:num->int)(a:num))
                                      (((n:num) - 1) DIV 2) ==
                                      (int_of_num:num->int)1)
                                     ((int_mod:int->int->int->bool)
                                     ((int_of_num:num->int)(q:num)))
                                     ==> (int_divides:int->int->bool)
                                         ((int_of_num:num->int)(q:num))
                                         ((int_mul:int->int->int)
                                          ((int_of_num:num->int)2)
                                         ((int_of_num:num->int)1)))
                                    ==> (F:bool) [113]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [INT_OF_NUM_POW; GSYM num_congruent; CONG_EXP_1]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,112;
                                    ~((int_pow:int->num->int)
                                      ((int_of_num:num->int)(a:num))
                                      (((n:num) - 1) DIV 2) ==
                                      (int_neg:int->int)
                                      ((int_of_num:num->int)1))
                                     ((int_mod:int->int->int->bool)
                                     ((int_mul:int->int->int)
                                      ((int_of_num:num->int)(p:num))
                                     ((int_of_num:num->int)(q:num)))) [114]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP
        (INTEGER_RULE
           (parse_term
              "(a:int == --z) (mod (p * q))\n       ==> (a == z) (mod q) ==> q divides (&2 * z)"))))),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,113;
                                    ~((int_pow:int->num->int)
                                      ((int_of_num:num->int)(a:num))
                                      (((n:num) - 1) DIV 2) ==
                                      (int_of_num:num->int)1)
                                     ((int_mod:int->int->int->bool)
                                     ((int_mul:int->int->int)
                                      ((int_of_num:num->int)(p:num))
                                     ((int_of_num:num->int)(q:num)))) /\
                                    ~((int_pow:int->num->int)
                                      ((int_of_num:num->int)(a:num))
                                      (((n:num) - 1) DIV 2) ==
                                      (int_neg:int->int)
                                      ((int_of_num:num->int)1))
                                     ((int_mod:int->int->int->bool)
                                     ((int_mul:int->int->int)
                                      ((int_of_num:num->int)(p:num))
                                     ((int_of_num:num->int)(q:num)))) [115]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,108,114;
                                    ~((int_pow:int->num->int)
                                      ((int_of_num:num->int)(a:num))
                                      (((p:num) * (q:num) - 1) DIV 2) ==
                                      (int_of_num:num->int)1)
                                     ((int_mod:int->int->int->bool)
                                     ((int_mul:int->int->int)
                                      ((int_of_num:num->int)(p:num))
                                     ((int_of_num:num->int)(q:num)))) /\
                                    ~((int_pow:int->num->int)
                                      ((int_of_num:num->int)(a:num))
                                      (((p:num) * (q:num) - 1) DIV 2) ==
                                      (int_neg:int->int)
                                      ((int_of_num:num->int)1))
                                     ((int_mod:int->int->int->bool)
                                     ((int_mul:int->int->int)
                                      ((int_of_num:num->int)(p:num))
                                     ((int_of_num:num->int)(q:num)))) [116]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,115;
                                    ~((int_pow:int->num->int)
                                      ((int_of_num:num->int)(a:num))
                                      (((p:num) * (q:num) - 1) DIV 2) ==
                                      (int_of_num:num->int)1)
                                     ((int_mod:int->int->int->bool)
                                     ((int_of_num:num->int)
                                     ((p:num) *
                                      (q:num)))) /\
                                    ~((int_pow:int->num->int)
                                      ((int_of_num:num->int)(a:num))
                                      (((p:num) * (q:num) - 1) DIV 2) ==
                                      (int_neg:int->int)
                                      ((int_of_num:num->int)1))
                                     ((int_mod:int->int->int->bool)
                                     ((int_of_num:num->int)
                                     ((p:num) *
                                      (q:num)))) [117]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM INT_OF_NUM_MUL]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,116;
                                    ~((int_pow:int->num->int)
                                      ((int_of_num:num->int)(a:num))
                                      (((n:num) - 1) DIV 2) ==
                                      (int_of_num:num->int)1)
                                     ((int_mod:int->int->int->bool)
                                     ((int_of_num:num->int)(n:num))) /\
                                    ~((int_pow:int->num->int)
                                      ((int_of_num:num->int)(a:num))
                                      (((n:num) - 1) DIV 2) ==
                                      (int_neg:int->int)
                                      ((int_of_num:num->int)1))
                                     ((int_mod:int->int->int->bool)
                                     ((int_of_num:num->int)(n:num))) [118]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "n"),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,117;
                                    (weak_euler_pseudoprime:num->num->bool)
                                    (a:num)
                                    (n:num)
                                    ==> (F:bool) [119]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [weak_euler_pseudoprime; DE_MORGAN_THM]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,118;
                                    ((num_coprime:num#num->bool)
                                     ((a:num),(n:num))
                                     ==> (weak_euler_pseudoprime:num->num->bool)
                                         (a:num)
                                         (n:num))
                                    ==> (F:bool) [120]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,80,119;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "a:num")))),4,9,15,38,45,44,49,48,58,60,63,66,71,70,69,75,74,120;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,9,15,38,45,44,49,48,58,60,63,66,71,70,69,73;
                                !(x:num).
                                    ~(((x:num) == (b:num))
                                      ((num_mod:num->num->num->bool)
                                      (p:num)) /\
                                      ((x:num) == 1)
                                      ((num_mod:num->num->num->bool)
                                      (q:num))) [121]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "a:num")),4,9,15,38,45,44,49,48,58,60,63,66,71,70,69,72;
                                ((num_coprime:num#num->bool)
                                 ((p:num),(q:num))
                                 ==> (?(x:num).
                                          ((x:num) == (b:num))
                                          ((num_mod:num->num->num->bool)
                                          (p:num)) /\
                                          ((x:num) == 1)
                                          ((num_mod:num->num->num->bool)
                                          (q:num))))
                                ==> (F:bool) [122]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [NOT_EXISTS_THM]),4,9,15,38,45,44,49,48,58,60,63,66,71,70,69,121;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "p:num";
     parse_term "q:num";
     parse_term "b:num";
     parse_term "1"] CHINESE_REMAINDER_USUAL)),4,9,15,38,45,44,49,48,58,60,63,66,71,70,69,122;
                              (?(a:num).
                                   (a:num) < (p:num) /\
                                   (num_coprime:num#num->bool)
                                   ((p:num),(a:num)) /\
                                   ~(?(x:num).
                                         ((x:num) EXP 2 == (a:num))
                                         ((num_mod:num->num->num->bool)
                                         (p:num))))
                              ==> (F:bool) [123]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "b:num") STRIP_ASSUME_TAC)),4,9,15,38,45,44,49,48,58,60,63,66,68;
                              (3 <= (p:num)
                               ==> (?(a:num).
                                        (a:num) < (p:num) /\
                                        (num_coprime:num#num->bool)
                                        ((p:num),(a:num)) /\
                                        ~(?(x:num).
                                              ((x:num) EXP 2 ==
                                               (a:num))
                                              ((num_mod:num->num->num->bool)
                                              (p:num)))))
                              ==> (F:bool) [124]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,9,15,38,45,44,49,48,58,60,63,66,67,123;
                              (F:bool) [125]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (snd (EQ_IMP_RULE (SPEC (parse_term "p:num") QUADRATIC_NONRESIDUE_EXISTS)))),4,9,15,38,45,44,49,48,58,60,63,66,124;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),4,9,15,38,45,44,49,48,58,60,63,66,125;
                            (F:bool) [126]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "coprime(p:num,q)") ASSUME_TAC),4,9,15,38,45,44,49,48,58,60,63,64,65;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),4,9,15,38,45,44,49,48,58,60,63,126;
                          (F:bool) [127]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?q:num. p * q = n") STRIP_ASSUME_TAC),4,9,15,38,45,44,49,48,58,60,61,62;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "F ==> p"))),4,9,15,38,45,44,49,48,58,60,127;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) ASSUME_TAC SYM)),4,9,15,38,45,44,49,48,58,59;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (DISJ_CASES_TAC (SPEC (parse_term "m:num") EVEN_OR_ODD)),4,9,15,38,45,44,49,48,51,57;
                    (?(x:num). (n:num) - 1 = ((p:num) - 1) * (x:num))
                    ==> (num_divides:num->num->bool) ((p:num) - 1)
                        (((n:num) - 1) DIV 2) [128]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "m:num") MP_TAC)),4,9,15,38,45,44,49,48,50;
                    (num_divides:num->num->bool) ((p:num) - 1)
                    ((n:num) - 1)
                    ==> (num_divides:num->num->bool) ((p:num) - 1)
                        (((n:num) - 1) DIV 2) [129]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [divides]),4,9,15,38,45,44,49,48,128;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,9,15,38,45,44,49,48,129;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th))),4,9,15,38,45,44,47;
                (!(p:num).
                     (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n:num)
                     ==> (num_divides:num->num->bool) ((p:num) - 1)
                         ((n:num) - 1))
                ==> (!(p:num).
                         (prime:num->bool) (p:num) /\
                         (num_divides:num->num->bool) (p:num) (n:num)
                         ==> (num_divides:num->num->bool) ((p:num) - 1)
                             (((n:num) - 1) DIV 2)) [130]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_FORALL),4,9,15,38,45,44,46;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,9,15,38,45,44,130;
              2 <= (n:num) /\
              (squarefree:num->bool) (n:num) /\
              (!(p:num).
                   (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (n:num)
                   ==> (num_divides:num->num->bool) ((p:num) - 1)
                       ((n:num) - 1))
              ==> (squarefree:num->bool) (n:num) /\
                  (!(p:num).
                       (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (n:num)
                       ==> (num_divides:num->num->bool) ((p:num) - 1)
                           (((n:num) - 1) DIV 2)) [131]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),4,9,15,38,43;
              2 <= (n:num) /\
              ~(prime:num->bool) (n:num) /\
              (ODD:num->bool) (n:num) /\
              (squarefree:num->bool) (n:num) /\
              (!(p:num).
                   (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (n:num)
                   ==> (num_divides:num->num->bool) ((p:num) - 1)
                       ((n:num) - 1))
              ==> (squarefree:num->bool) (n:num) /\
                  (!(p:num).
                       (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (n:num)
                       ==> (num_divides:num->num->bool) ((p:num) - 1)
                           (((n:num) - 1) DIV 2)) [132]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,9,15,38,131;
              (squarefree:num->bool) (n:num) /\
              (!(p:num).
                   (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (n:num)
                   ==> (num_divides:num->num->bool) ((p:num) - 1)
                       (((n:num) - 1) DIV 2)) [133]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [CARMICHAEL_NUMBER_KORSELT]))),4,9,15,38,42,132;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC),4,9,15,38,42,133;
            (n:num) = 0 \/ (carmichael_number:num->bool) (n:num)
            ==> (squarefree:num->bool) (n:num) /\
                (!(p:num).
                     (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n:num)
                     ==> (num_divides:num->num->bool) ((p:num) - 1)
                         (((n:num) - 1) DIV 2)) [134]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (STRIP_TAC),4,9,15,38,39,41;
            (!(a:num).
                 (num_coprime:num#num->bool) ((a:num),(n:num))
                 ==> (fermat_pseudoprime:num->num->bool) (a:num)
                     (n:num)) =
            ((n:num) = 0 \/
             (n:num) = 1 \/
             (prime:num->bool) (n:num) \/
             (carmichael_number:num->bool) (n:num))
            ==> (squarefree:num->bool) (n:num) /\
                (!(p:num).
                     (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n:num)
                     ==> (num_divides:num->num->bool) ((p:num) - 1)
                         (((n:num) - 1) DIV 2)) [135]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [WEAK_EULER_IMP_FERMAT_PSEUDOPRIME]),4,9,15,38,134;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "n:num") ABSOLUTE_FERMAT_PSEUDOPRIME)),4,9,15,38,135;
          ((squarefree:num->bool) (n:num) /\
           (!(p:num).
                (prime:num->bool) (p:num) /\
                (num_divides:num->num->bool) (p:num) (n:num)
                ==> (num_divides:num->num->bool) ((p:num) - 1)
                    (((n:num) - 1) DIV 2))
           ==> (!(a:num).
                    (num_coprime:num#num->bool) ((a:num),(n:num))
                    ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                        ((num_mod:num->num->num->bool) (n:num)))) /\
          ((!(a:num).
                (num_coprime:num#num->bool) ((a:num),(n:num))
                ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                    (n:num))
           ==> (squarefree:num->bool) (n:num) /\
               (!(p:num).
                    (prime:num->bool) (p:num) /\
                    (num_divides:num->num->bool) (p:num) (n:num)
                    ==> (num_divides:num->num->bool) ((p:num) - 1)
                        (((n:num) - 1) DIV 2))) [136]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,9,15,36,37;
          ((!(a:num).
                (num_coprime:num#num->bool) ((a:num),(n:num))
                ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                    ((num_mod:num->num->num->bool) (n:num)))
           ==> (!(a:num).
                    (num_coprime:num#num->bool) ((a:num),(n:num))
                    ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                        (n:num))) /\
          ((squarefree:num->bool) (n:num) /\
           (!(p:num).
                (prime:num->bool) (p:num) /\
                (num_divides:num->num->bool) (p:num) (n:num)
                ==> (num_divides:num->num->bool) ((p:num) - 1)
                    (((n:num) - 1) DIV 2))
           ==> (!(a:num).
                    (num_coprime:num#num->bool) ((a:num),(n:num))
                    ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                        ((num_mod:num->num->num->bool) (n:num)))) /\
          ((!(a:num).
                (num_coprime:num#num->bool) ((a:num),(n:num))
                ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                    (n:num))
           ==> (squarefree:num->bool) (n:num) /\
               (!(p:num).
                    (prime:num->bool) (p:num) /\
                    (num_divides:num->num->bool) (p:num) (n:num)
                    ==> (num_divides:num->num->bool) ((p:num) - 1)
                        (((n:num) - 1) DIV 2))) [137]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,9,15,16,136;
          (!(a:num).
               (num_coprime:num#num->bool) ((a:num),(n:num))
               ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                   (n:num)) =
          ((squarefree:num->bool) (n:num) /\
           (!(p:num).
                (prime:num->bool) (p:num) /\
                (num_divides:num->num->bool) (p:num) (n:num)
                ==> (num_divides:num->num->bool) ((p:num) - 1)
                    (((n:num) - 1) DIV 2))) /\
          (!(a:num).
               (num_coprime:num#num->bool) ((a:num),(n:num))
               ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                   (n:num)) =
          (!(a:num).
               (num_coprime:num#num->bool) ((a:num),(n:num))
               ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                   ((num_mod:num->num->num->bool) (n:num))) [138]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(r ==> p) /\\ (q ==> r) /\\ (p ==> q)\n    ==> (p <=> q) /\\ (p <=> r)"))),4,9,15,137;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),4,9,15,138;
        (!(a:num).
             (num_coprime:num#num->bool) ((a:num),(n:num))
             ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                 (n:num)) =
        ((squarefree:num->bool) (n:num) /\
         (!(p:num).
              (prime:num->bool) (p:num) /\
              (num_divides:num->num->bool) (p:num) (n:num)
              ==> (num_divides:num->num->bool) ((p:num) - 1)
                  (((n:num) - 1) DIV 2))) /\
        (!(a:num).
             (num_coprime:num#num->bool) ((a:num),(n:num))
             ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                 (n:num)) =
        (!(a:num).
             (num_coprime:num#num->bool) ((a:num),(n:num))
             ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                 ((num_mod:num->num->num->bool) (n:num))) [139]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "n = 1")),4,9,10,14;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,9,139;
      (!(a:num).
           (num_coprime:num#num->bool) ((a:num),(n:num))
           ==> (weak_euler_pseudoprime:num->num->bool) (a:num) (n:num)) =
      ((prime:num->bool) (n:num) \/
       (squarefree:num->bool) (n:num) /\
       (!(p:num).
            (prime:num->bool) (p:num) /\
            (num_divides:num->num->bool) (p:num) (n:num)
            ==> (num_divides:num->num->bool) ((p:num) - 1)
                (((n:num) - 1) DIV 2))) /\
      (!(a:num).
           (num_coprime:num#num->bool) ((a:num),(n:num))
           ==> (weak_euler_pseudoprime:num->num->bool) (a:num) (n:num)) =
      ((prime:num->bool) (n:num) \/
       (!(a:num).
            (num_coprime:num#num->bool) ((a:num),(n:num))
            ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                ((num_mod:num->num->num->bool) (n:num)))) [140]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "prime n")),4,5,8;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,140;
    ~(ODD:num->bool) (n:num)
    ==> (!(a:num).
             (num_coprime:num#num->bool) ((a:num),(n:num))
             ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                 (n:num)) =
        ((ODD:num->bool) (n:num) /\
         ((prime:num->bool) (n:num) \/
          (squarefree:num->bool) (n:num) /\
          (!(p:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n:num)
               ==> (num_divides:num->num->bool) ((p:num) - 1)
                   (((n:num) - 1) DIV 2)))) /\
        (!(a:num).
             (num_coprime:num#num->bool) ((a:num),(n:num))
             ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                 (n:num)) =
        ((ODD:num->bool) (n:num) /\
         ((prime:num->bool) (n:num) \/
          (!(a:num).
               (num_coprime:num#num->bool) ((a:num),(n:num))
               ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                   ((num_mod:num->num->num->bool) (n:num))))) [141]
    proof
      assume ~(ODD:num->bool) (n:num) [142];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [WEAK_EULER_PSEUDOPRIME_IMP_ODD; COPRIME_1]),142;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "ODD n")),3,141;
  (!(n:num).
       (!(a:num).
            (num_coprime:num#num->bool) ((a:num),(n:num))
            ==> (weak_euler_pseudoprime:num->num->bool) (a:num) (n:num)) =
       ((ODD:num->bool) (n:num) /\
        ((prime:num->bool) (n:num) \/
         (squarefree:num->bool) (n:num) /\
         (!(p:num).
              (prime:num->bool) (p:num) /\
              (num_divides:num->num->bool) (p:num) (n:num)
              ==> (num_divides:num->num->bool) ((p:num) - 1)
                  (((n:num) - 1) DIV 2))))) /\
  (!(n:num).
       (!(a:num).
            (num_coprime:num#num->bool) ((a:num),(n:num))
            ==> (weak_euler_pseudoprime:num->num->bool) (a:num) (n:num)) =
       ((ODD:num->bool) (n:num) /\
        ((prime:num->bool) (n:num) \/
         (!(a:num).
              (num_coprime:num#num->bool) ((a:num),(n:num))
              ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                  ((num_mod:num->num->num->bool) (n:num)))))) [143]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!n. (!a. coprime(a,n) ==> weak_euler_pseudoprime a n) <=>\n        ODD n /\\\n        (prime n \\/\n         squarefree n /\\\n         !p. prime p /\\ p divides n ==> (p - 1) divides ((n - 1) DIV 2))) /\\\n   (!n. (!a. coprime(a,n) ==> weak_euler_pseudoprime a n) <=>\n        ODD n /\\\n        (prime n \\/\n         !a. coprime(a,n) ==> (a EXP ((n - 1) DIV 2) == 1) (mod n)))") (ACCEPT_TAC o CONJUNCT1)),143;
|miz}),(Miz3_inline.theorem "@binding:Examples/pseudoprime.ml:467:36:ABSOLUTE_WEAK_EULER_PSEUDOPRIME_ALT:0" {miz|!(n:num).
    (!(a:num).
         (num_coprime:num#num->bool) ((a:num),(n:num))
         ==> (weak_euler_pseudoprime:num->num->bool) (a:num) (n:num)) =
    ((ODD:num->bool) (n:num) /\
     ((prime:num->bool) (n:num) \/
      (!(a:num).
           (num_coprime:num#num->bool) ((a:num),(n:num))
           ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
               ((num_mod:num->num->num->bool) (n:num))))) [1]
proof
  !(n:num).
      (!(a:num).
           (num_coprime:num#num->bool) ((a:num),(n:num))
           ==> (weak_euler_pseudoprime:num->num->bool) (a:num) (n:num)) =
      ((ODD:num->bool) (n:num) /\
       ((prime:num->bool) (n:num) \/
        (squarefree:num->bool) (n:num) /\
        (!(p:num).
             (prime:num->bool) (p:num) /\
             (num_divides:num->num->bool) (p:num) (n:num)
             ==> (num_divides:num->num->bool) ((p:num) - 1)
                 (((n:num) - 1) DIV 2)))) /\
      (!(a:num).
           (num_coprime:num#num->bool) ((a:num),(n:num))
           ==> (weak_euler_pseudoprime:num->num->bool) (a:num) (n:num)) =
      ((ODD:num->bool) (n:num) /\
       ((prime:num->bool) (n:num) \/
        (!(a:num).
             (num_coprime:num#num->bool) ((a:num),(n:num))
             ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                 ((num_mod:num->num->num->bool) (n:num))))) [2]
  proof
    let n be num;
    (ODD:num->bool) (n:num)
    ==> (!(a:num).
             (num_coprime:num#num->bool) ((a:num),(n:num))
             ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                 (n:num)) =
        ((ODD:num->bool) (n:num) /\
         ((prime:num->bool) (n:num) \/
          (squarefree:num->bool) (n:num) /\
          (!(p:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n:num)
               ==> (num_divides:num->num->bool) ((p:num) - 1)
                   (((n:num) - 1) DIV 2)))) /\
        (!(a:num).
             (num_coprime:num#num->bool) ((a:num),(n:num))
             ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                 (n:num)) =
        ((ODD:num->bool) (n:num) /\
         ((prime:num->bool) (n:num) \/
          (!(a:num).
               (num_coprime:num#num->bool) ((a:num),(n:num))
               ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                   ((num_mod:num->num->num->bool) (n:num))))) [3]
    proof
      assume (ODD:num->bool) (n:num) [4];
      (prime:num->bool) (n:num)
      ==> (!(a:num).
               (num_coprime:num#num->bool) ((a:num),(n:num))
               ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                   (n:num)) =
          ((prime:num->bool) (n:num) \/
           (squarefree:num->bool) (n:num) /\
           (!(p:num).
                (prime:num->bool) (p:num) /\
                (num_divides:num->num->bool) (p:num) (n:num)
                ==> (num_divides:num->num->bool) ((p:num) - 1)
                    (((n:num) - 1) DIV 2))) /\
          (!(a:num).
               (num_coprime:num#num->bool) ((a:num),(n:num))
               ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                   (n:num)) =
          ((prime:num->bool) (n:num) \/
           (!(a:num).
                (num_coprime:num#num->bool) ((a:num),(n:num))
                ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                    ((num_mod:num->num->num->bool) (n:num)))) [5]
      proof
        assume (prime:num->bool) (n:num) [6];
        !(a:num).
            (num_coprime:num#num->bool) ((a:num),(n:num))
            ==> (weak_euler_pseudoprime:num->num->bool) (a:num) (n:num) [7] by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC
  [COPRIME_SYM;
  PRIME_COPRIME_EQ;
  PRIME_IMP_WEAK_EULER_PSEUDOPRIME;
  NUM_REDUCE_CONV (parse_term "ODD 2")]),4,6;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,6,7;
      ~(prime:num->bool) (n:num)
      ==> (!(a:num).
               (num_coprime:num#num->bool) ((a:num),(n:num))
               ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                   (n:num)) =
          ((prime:num->bool) (n:num) \/
           (squarefree:num->bool) (n:num) /\
           (!(p:num).
                (prime:num->bool) (p:num) /\
                (num_divides:num->num->bool) (p:num) (n:num)
                ==> (num_divides:num->num->bool) ((p:num) - 1)
                    (((n:num) - 1) DIV 2))) /\
          (!(a:num).
               (num_coprime:num#num->bool) ((a:num),(n:num))
               ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                   (n:num)) =
          ((prime:num->bool) (n:num) \/
           (!(a:num).
                (num_coprime:num#num->bool) ((a:num),(n:num))
                ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                    ((num_mod:num->num->num->bool) (n:num)))) [8]
      proof
        assume ~(prime:num->bool) (n:num) [9];
        (n:num) = 1
        ==> (!(a:num).
                 (num_coprime:num#num->bool) ((a:num),(n:num))
                 ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                     (n:num)) =
            ((squarefree:num->bool) (n:num) /\
             (!(p:num).
                  (prime:num->bool) (p:num) /\
                  (num_divides:num->num->bool) (p:num) (n:num)
                  ==> (num_divides:num->num->bool) ((p:num) - 1)
                      (((n:num) - 1) DIV 2))) /\
            (!(a:num).
                 (num_coprime:num#num->bool) ((a:num),(n:num))
                 ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                     (n:num)) =
            (!(a:num).
                 (num_coprime:num#num->bool) ((a:num),(n:num))
                 ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                     ((num_mod:num->num->num->bool) (n:num))) [10]
        proof
          assume (n:num) = 1 [11];
          (squarefree:num->bool) 1 /\
          (!(p:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) 1
               ==> (num_divides:num->num->bool) ((p:num) - 1) 0) [12]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [DIVIDES_0; SQUAREFREE_1]),4,9,11;
          (squarefree:num->bool) 1 /\
          (!(p:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) 1
               ==> (num_divides:num->num->bool) ((p:num) - 1)
                   ((1 - 1) DIV 2)) [13]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC NUM_REDUCE_CONV),4,9,11,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [weak_euler_pseudoprime; CONG_MOD_1; INT_CONG_MOD_1]),4,9,11,13;
        ~((n:num) = 1)
        ==> (!(a:num).
                 (num_coprime:num#num->bool) ((a:num),(n:num))
                 ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                     (n:num)) =
            ((squarefree:num->bool) (n:num) /\
             (!(p:num).
                  (prime:num->bool) (p:num) /\
                  (num_divides:num->num->bool) (p:num) (n:num)
                  ==> (num_divides:num->num->bool) ((p:num) - 1)
                      (((n:num) - 1) DIV 2))) /\
            (!(a:num).
                 (num_coprime:num#num->bool) ((a:num),(n:num))
                 ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                     (n:num)) =
            (!(a:num).
                 (num_coprime:num#num->bool) ((a:num),(n:num))
                 ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                     ((num_mod:num->num->num->bool) (n:num))) [14]
        proof
          assume ~((n:num) = 1) [15];
          (!(a:num).
               (num_coprime:num#num->bool) ((a:num),(n:num))
               ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                   ((num_mod:num->num->num->bool) (n:num)))
          ==> (!(a:num).
                   (num_coprime:num#num->bool) ((a:num),(n:num))
                   ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                       (n:num)) [16]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [weak_euler_pseudoprime; INT_OF_NUM_POW; GSYM num_congruent]),4,9,15;
          (!(p:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n:num)
               ==> (num_divides:num->num->bool) ((p:num) - 1)
                   (((n:num) - 1) DIV 2))
          ==> (squarefree:num->bool) (n:num)
          ==> (!(a:num).
                   (num_coprime:num#num->bool) ((a:num),(n:num))
                   ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                       ((num_mod:num->num->num->bool) (n:num))) [17]
          proof
            assume !(p:num).
                       (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (n:num)
                       ==> (num_divides:num->num->bool) ((p:num) - 1)
                           (((n:num) - 1) DIV 2) [18];
            assume (squarefree:num->bool) (n:num) [19];
            !(a:num).
                (num_coprime:num#num->bool) ((a:num),(n:num))
                ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                    ((num_mod:num->num->num->bool) (n:num)) [20]
            proof
              let a be num;
              (num_coprime:num#num->bool) ((a:num),(n:num))
              ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                  ((num_mod:num->num->num->bool) (n:num)) [21]
              proof
                assume (num_coprime:num#num->bool) ((a:num),(n:num)) [22];
                !(p:num).
                    (prime:num->bool) (p:num) /\
                    (num_divides:num->num->bool) (p:num) (n:num)
                    ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                        ((num_mod:num->num->num->bool) (p:num)) [23]
                proof
                  let p be num;
                  (num_divides:num->num->bool) (p:num) (n:num)
                  ==> (prime:num->bool) (p:num)
                  ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                      ((num_mod:num->num->num->bool) (p:num)) [24]
                  proof
                    assume (num_divides:num->num->bool) (p:num) (n:num) [25];
                    assume (prime:num->bool) (p:num) [26];
                    !(m:num).
                        ((a:num) EXP (((p:num) - 1) * (m:num)) == 1)
                        ((num_mod:num->num->num->bool) (p:num)) [27]
                    proof
                      let m be num;
                      (num_divides:num->num->bool) (p:num) (n:num)
                      ==> (num_coprime:num#num->bool) ((a:num),(n:num))
                      ==> (num_coprime:num#num->bool) ((a:num),(p:num)) [28]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (CONV_TAC NUMBER_RULE),4,9,15,19,26;
                      (num_divides:num->num->bool) (p:num) (n:num)
                      ==> (num_coprime:num#num->bool) ((a:num),(n:num))
                      ==> (prime:num->bool) (p:num) /\
                          (num_coprime:num#num->bool) ((a:num),(p:num)) [29]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,9,15,19,26,28;
                      (prime:num->bool) (p:num) /\
                      (num_coprime:num#num->bool) ((a:num),(p:num)) [30]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "coprime(a:num,n)"; parse_term "(p:num) divides n"]),4,9,15,19,22,26,25,29;
                      ((a:num) EXP ((p:num) - 1) == 1)
                      ((num_mod:num->num->num->bool) (p:num)) [31]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FERMAT_LITTLE_PRIME),4,9,15,19,22,26,25,30;
                      ((a:num) EXP ((p:num) - 1) EXP (m:num) == 1)
                      ((num_mod:num->num->num->bool) (p:num)) [32]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONG_EXP_1),4,9,15,19,22,26,25,31;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM EXP_EXP]),4,9,15,19,22,26,25,32;
                    (?(x:num).
                         ((n:num) - 1) DIV 2 = ((p:num) - 1) * (x:num))
                    ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                        ((num_mod:num->num->num->bool) (p:num)) [33]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "m:num") SUBST1_TAC)),4,9,15,19,22,26,25,27;
                    ((prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n:num)
                     ==> (num_divides:num->num->bool) ((p:num) - 1)
                         (((n:num) - 1) DIV 2))
                    ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                        ((num_mod:num->num->num->bool) (p:num)) [34]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [divides]),4,9,15,19,22,26,25,33;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "p:num")))),4,9,15,19,18,22,26,25,34;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,9,15,19,18,22,24;
                (squarefree:num->bool) (n:num) /\
                (!(p:num).
                     (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n:num)
                     ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                         ((num_mod:num->num->num->bool) (p:num))) [35]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,9,15,19,18,22,23;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONG_MOD_SQUAREFREE),4,9,15,19,18,22,35;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),4,9,15,19,18,21;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "a:num")),4,9,15,19,18,20;
          (squarefree:num->bool) (n:num) /\
          (!(p:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n:num)
               ==> (num_divides:num->num->bool) ((p:num) - 1)
                   (((n:num) - 1) DIV 2))
          ==> (!(a:num).
                   (num_coprime:num#num->bool) ((a:num),(n:num))
                   ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                       ((num_mod:num->num->num->bool) (n:num))) [36]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),4,9,15,17;
          (!(a:num).
               (num_coprime:num#num->bool) ((a:num),(n:num))
               ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                   (n:num))
          ==> (squarefree:num->bool) (n:num) /\
              (!(p:num).
                   (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (n:num)
                   ==> (num_divides:num->num->bool) ((p:num) - 1)
                       (((n:num) - 1) DIV 2)) [37]
          proof
            assume !(a:num).
                       (num_coprime:num#num->bool) ((a:num),(n:num))
                       ==> (weak_euler_pseudoprime:num->num->bool)
                           (a:num)
                           (n:num) [38];
            (n:num) = 0
            ==> (squarefree:num->bool) (n:num) /\
                (!(p:num).
                     (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n:num)
                     ==> (num_divides:num->num->bool) ((p:num) - 1)
                         (((n:num) - 1) DIV 2)) [39]
            proof
              assume (n:num) = 0 [40];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [ODD]),4,9,15,38,40;
            (carmichael_number:num->bool) (n:num)
            ==> (squarefree:num->bool) (n:num) /\
                (!(p:num).
                     (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n:num)
                     ==> (num_divides:num->num->bool) ((p:num) - 1)
                         (((n:num) - 1) DIV 2)) [41]
            proof
              assume (carmichael_number:num->bool) (n:num) [42];
              (squarefree:num->bool) (n:num)
              ==> 2 <= (n:num)
              ==> (!(p:num).
                       (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (n:num)
                       ==> (num_divides:num->num->bool) ((p:num) - 1)
                           ((n:num) - 1))
              ==> (squarefree:num->bool) (n:num) /\
                  (!(p:num).
                       (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (n:num)
                       ==> (num_divides:num->num->bool) ((p:num) - 1)
                           (((n:num) - 1) DIV 2)) [43]
              proof
                assume (squarefree:num->bool) (n:num) [44];
                assume 2 <= (n:num) [45];
                !(p:num).
                    ((prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n:num)
                     ==> (num_divides:num->num->bool) ((p:num) - 1)
                         ((n:num) - 1))
                    ==> (prime:num->bool) (p:num) /\
                        (num_divides:num->num->bool) (p:num) (n:num)
                    ==> (num_divides:num->num->bool) ((p:num) - 1)
                        (((n:num) - 1) DIV 2) [46]
                proof
                  let p be num;
                  (num_divides:num->num->bool) (p:num) (n:num)
                  ==> (prime:num->bool) (p:num)
                  ==> ((prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (n:num)
                       ==> (num_divides:num->num->bool) ((p:num) - 1)
                           ((n:num) - 1))
                  ==> (num_divides:num->num->bool) ((p:num) - 1)
                      (((n:num) - 1) DIV 2) [47]
                  proof
                    assume (num_divides:num->num->bool) (p:num) (n:num) [48];
                    assume (prime:num->bool) (p:num) [49];
                    !(m:num).
                        (n:num) - 1 = ((p:num) - 1) * (m:num)
                        ==> (num_divides:num->num->bool) ((p:num) - 1)
                            (((n:num) - 1) DIV 2) [50]
                    proof
                      let m be num;
                      (EVEN:num->bool) (m:num)
                      ==> (n:num) - 1 = ((p:num) - 1) * (m:num)
                      ==> (num_divides:num->num->bool) ((p:num) - 1)
                          (((n:num) - 1) DIV 2) [51]
                      proof
                        assume (EVEN:num->bool) (m:num) [52];
                        !(q:num).
                            (n:num) - 1 = ((p:num) - 1) * 2 * (q:num)
                            ==> (num_divides:num->num->bool)
                                ((p:num) - 1)
                                (((n:num) - 1) DIV 2) [53]
                        proof
                          let q be num;
                          (num_divides:num->num->bool) ((p:num) - 1)
                          (((p:num) - 1) * (q:num)) [54]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC NUMBER_RULE),4,9,15,38,45,44,49,48;
                          (num_divides:num->num->bool) ((p:num) - 1)
                          ((((p:num) - 1) * 2 * (q:num)) DIV 2) [55]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "(a * 2 * b) DIV 2 = a * b")]),4,9,15,38,45,44,49,48,54;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),4,9,15,38,45,44,49,48,55;
                        (?(m':num). (m:num) = 2 * (m':num))
                        ==> (n:num) - 1 = ((p:num) - 1) * (m:num)
                        ==> (num_divides:num->num->bool) ((p:num) - 1)
                            (((n:num) - 1) DIV 2) [56]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "q:num") SUBST1_TAC)),4,9,15,38,45,44,49,48,53;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [EVEN_EXISTS]))),4,9,15,38,45,44,49,48,52,56;
                      (ODD:num->bool) (m:num)
                      ==> (n:num) - 1 = ((p:num) - 1) * (m:num)
                      ==> (num_divides:num->num->bool) ((p:num) - 1)
                          (((n:num) - 1) DIV 2) [57]
                      proof
                        assume (ODD:num->bool) (m:num) [58];
                        ((p:num) - 1) * (m:num) = (n:num) - 1
                        ==> (num_divides:num->num->bool) ((p:num) - 1)
                            (((n:num) - 1) DIV 2) [59]
                        proof
                          assume ((p:num) - 1) * (m:num) = (n:num) - 1 [60];
                          ?(q:num). (p:num) * (q:num) = (n:num) [61]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [divides]),4,9,15,38,45,44,49,48,58,60;
                          !(q:num).
                              (p:num) * (q:num) = (n:num) ==> (F:bool) [62]
                          proof
                            let q be num;
                            assume (p:num) * (q:num) = (n:num) [63];
                            (num_coprime:num#num->bool)
                            ((p:num),(q:num)) [64]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SQUAREFREE_MUL]),4,9,15,38,45,44,49,48,58,60,63;
                            (num_coprime:num#num->bool)
                            ((p:num),(q:num))
                            ==> (F:bool) [65]
                            proof
                              assume (num_coprime:num#num->bool)
                                     ((p:num),(q:num)) [66];
                              3 <= (p:num) [67] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [ODD_PRIME;
  PRIME_ODD;
  CARMICHAEL_NUMBER_IMP_ODD;
  ODD_MULT;
  NUM_ODD_CONV (parse_term "ODD 2")]),4,9,15,38,45,44,49,48,58,60,63,66;
                              !(b:num).
                                  ~(?(x:num).
                                        ((x:num) EXP 2 == (b:num))
                                        ((num_mod:num->num->num->bool)
                                        (p:num)))
                                  ==> (num_coprime:num#num->bool)
                                      ((p:num),(b:num))
                                  ==> (b:num) < (p:num)
                                  ==> (F:bool) [68]
                              proof
                                let b be num;
                                assume ~(?(x:num).
                                             ((x:num) EXP 2 == (b:num))
                                             ((num_mod:num->num->num->bool)
                                             (p:num))) [69];
                                assume (num_coprime:num#num->bool)
                                       ((p:num),(b:num)) [70];
                                assume (b:num) < (p:num) [71];
                                !(a:num).
                                    ~(((a:num) == (b:num))
                                      ((num_mod:num->num->num->bool)
                                      (p:num)) /\
                                      ((a:num) == 1)
                                      ((num_mod:num->num->num->bool)
                                      (q:num))) [72]
                                proof
                                  let a be num;
                                  ((a:num) == 1)
                                  ((num_mod:num->num->num->bool)
                                  (q:num))
                                  ==> ((a:num) == (b:num))
                                      ((num_mod:num->num->num->bool)
                                      (p:num))
                                  ==> (F:bool) [73]
                                  proof
                                    assume ((a:num) == 1)
                                           ((num_mod:num->num->num->bool)
                                           (q:num)) [74];
                                    assume ((a:num) == (b:num))
                                           ((num_mod:num->num->num->bool)
                                           (p:num)) [75];
                                    ((a:num) == (b:num))
                                    ((num_mod:num->num->num->bool)
                                    (p:num))
                                    ==> (num_coprime:num#num->bool)
                                        ((p:num),(b:num))
                                    ==> (num_coprime:num#num->bool)
                                        ((a:num),(p:num)) [76]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC NUMBER_RULE),4,9,15,45,44,49,48,58,60,63,66,71,69,74;
                                    (num_coprime:num#num->bool)
                                    ((a:num),(p:num)) [77]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "coprime(p:num,b)"; parse_term "(a:num == b) (mod p)"]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,76;
                                    (num_coprime:num#num->bool)
                                    ((a:num),(p:num)) /\
                                    (num_coprime:num#num->bool)
                                    ((a:num),(q:num)) [78]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [NUMBER_RULE (parse_term "(a == 1) (mod q) ==> coprime(a,q)")]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,77;
                                    (num_coprime:num#num->bool)
                                    ((a:num),(p:num) * (q:num)) [79]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COPRIME_RMUL]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,78;
                                    (num_coprime:num#num->bool)
                                    ((a:num),(n:num)) [80]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "n"),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,79;
                                    (prime:num->bool) (p:num) /\
                                    ~((p:num) = 2) [81]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ODD_MULT; NUM_REDUCE_CONV (parse_term "ODD 2")]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74;
                                    (jacobi:num#num->int)
                                    ((a:num),(p:num)) =
                                    (jacobi:num#num->int)
                                    ((b:num),(p:num)) [82]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [JACOBI_CONG]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74;
                                    (num_divides:num->num->bool)
                                    (p:num)
                                    (b:num)
                                    ==> ((int_of_num:num->int)0 ==
                                         (int_pow:int->num->int)
                                         ((int_of_num:num->int)(a:num))
                                         (((p:num) - 1) DIV 2))
                                        ((int_mod:int->int->int->bool)
                                        ((int_of_num:num->int)(p:num)))
                                    ==> ~((int_pow:int->num->int)
                                          ((int_of_num:num->int)
                                          (a:num))
                                          (((n:num) - 1) DIV 2) ==
                                          (int_of_num:num->int)1)
                                         ((int_mod:int->int->int->bool)
                                         ((int_mul:int->int->int)
                                          ((int_of_num:num->int)
                                          (p:num))
                                         ((int_of_num:num->int)(q:num)))) [83]
                                    proof
                                      assume (num_divides:num->num->bool)
                                             (p:num)
                                             (b:num) [84];
                                      (b:num) = 0
                                      ==> ((int_of_num:num->int)0 ==
                                           (int_pow:int->num->int)
                                           ((int_of_num:num->int)
                                           (a:num))
                                           (((p:num) - 1) DIV 2))
                                          ((int_mod:int->int->int->bool)
                                          ((int_of_num:num->int)
                                          (p:num)))
                                      ==> ~((int_pow:int->num->int)
                                            ((int_of_num:num->int)
                                            (a:num))
                                            (((n:num) - 1) DIV 2) ==
                                            (int_of_num:num->int)1)
                                           ((int_mod:int->int->int->bool)
                                           ((int_mul:int->int->int)
                                            ((int_of_num:num->int)
                                            (p:num))
                                           ((int_of_num:num->int)
                                           (q:num)))) [85]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [COPRIME_0; PRIME_1]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,84;
                                      ((num_divides:num->num->bool)
                                       (p:num)
                                       (b:num)
                                       ==> (p:num) <= (b:num) \/
                                           (b:num) = 0)
                                      ==> ((int_of_num:num->int)0 ==
                                           (int_pow:int->num->int)
                                           ((int_of_num:num->int)
                                           (a:num))
                                           (((p:num) - 1) DIV 2))
                                          ((int_mod:int->int->int->bool)
                                          ((int_of_num:num->int)
                                          (p:num)))
                                      ==> ~((int_pow:int->num->int)
                                            ((int_of_num:num->int)
                                            (a:num))
                                            (((n:num) - 1) DIV 2) ==
                                            (int_of_num:num->int)1)
                                           ((int_mod:int->int->int->bool)
                                           ((int_mul:int->int->int)
                                            ((int_of_num:num->int)
                                            (p:num))
                                           ((int_of_num:num->int)
                                           (q:num)))) [86]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM NOT_LT]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,84,85;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPECL [parse_term "p:num"; parse_term "b:num"] DIVIDES_LE)),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,84,86;
                                    ~(num_divides:num->num->bool)
                                     (p:num)
                                     (b:num)
                                    ==> ((int_neg:int->int)
                                         ((int_of_num:num->int)1) ==
                                         (int_pow:int->num->int)
                                         ((int_of_num:num->int)(a:num))
                                         (((p:num) - 1) DIV 2))
                                        ((int_mod:int->int->int->bool)
                                        ((int_of_num:num->int)(p:num)))
                                    ==> ~((int_pow:int->num->int)
                                          ((int_of_num:num->int)
                                          (a:num))
                                          (((n:num) - 1) DIV 2) ==
                                          (int_of_num:num->int)1)
                                         ((int_mod:int->int->int->bool)
                                         ((int_mul:int->int->int)
                                          ((int_of_num:num->int)
                                          (p:num))
                                         ((int_of_num:num->int)(q:num)))) [87]
                                    proof
                                      assume ~(num_divides:num->num->bool)
                                              (p:num)
                                              (b:num) [88];
                                      (ODD:num->bool) (p:num) [89]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ODD_MULT]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,88;
                                      !(r:num).
                                          (p:num) =
                                          (SUC:num->num) (2 * (r:num))
                                          ==> ((p:num) - 1) DIV 2 *
                                              (m:num) =
                                              (((p:num) - 1) * (m:num)) DIV
                                              2 [90]
                                      proof
                                        let r be num;
                                        (2 * (r:num)) DIV 2 * (m:num) =
                                        (2 * (r:num) * (m:num)) DIV 2 [91]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [ARITH_RULE (parse_term "(2 * r) DIV 2 = r")]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,88;
                                        ((SUC:num->num) (2 * (r:num)) -
                                         1) DIV
                                        2 *
                                        (m:num) =
                                        (((SUC:num->num) (2 * (r:num)) -
                                          1) *
                                         (m:num)) DIV
                                        2 [92]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUC_SUB1; GSYM MULT_ASSOC]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,88,91;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,88,92;
                                      !(m':num).
                                          (p:num) =
                                          (SUC:num->num) (2 * (m':num))
                                          ==> ((p:num) - 1) DIV 2 *
                                              (m:num) =
                                              (((p:num) - 1) * (m:num)) DIV
                                              2 [93]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "r:num")),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,88,90;
                                      (ODD:num->bool) (p:num)
                                      ==> ((p:num) - 1) DIV 2 * (m:num) =
                                          (((p:num) - 1) * (m:num)) DIV
                                          2 [94]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ODD_EXISTS; LEFT_IMP_EXISTS_THM]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,88,93;
                                      ((p:num) - 1) DIV 2 * (m:num) =
                                      (((p:num) - 1) * (m:num)) DIV 2 [95]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "ODD p") MP_TAC),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,88,89,94;
                                      ((p:num) - 1) DIV 2 * (m:num) =
                                      ((n:num) - 1) DIV 2 [96]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBST1_TAC (SYM (ASSUME (parse_term "(p - 1) * m = n - 1")))),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,88,95;
                                      ~(num_divides:num->num->bool)
                                       (p:num)
                                       2 [97] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [DIVIDES_PRIME_PRIME;
  ODD_MULT;
  NUM_REDUCE_CONV (parse_term "ODD 2");
  PRIME_2]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,88;
                                      (int_divides:int->int->bool)
                                      ((int_of_num:num->int)(p:num))
                                      ((int_mul:int->int->int)
                                       ((int_of_num:num->int)2)
                                      ((int_of_num:num->int)1))
                                      ==> (F:bool) [98]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INT_OF_NUM_MUL; MULT_CLAUSES; GSYM num_divides]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,88,97;
                                      ~(((int_neg:int->int)
                                         ((int_of_num:num->int)1) ==
                                         (int_pow:int->num->int)
                                         ((int_of_num:num->int)(a:num))
                                         (((n:num) - 1) DIV 2))
                                        ((int_mod:int->int->int->bool)
                                        ((int_of_num:num->int)(p:num))) /\
                                        ((int_pow:int->num->int)
                                         ((int_of_num:num->int)(a:num))
                                         (((n:num) - 1) DIV 2) ==
                                         (int_of_num:num->int)1)
                                        ((int_mod:int->int->int->bool)
                                        ((int_mul:int->int->int)
                                         ((int_of_num:num->int)(p:num))
                                        ((int_of_num:num->int)(q:num))))) [99]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP
        (INTEGER_RULE
           (parse_term
              "(--z:int == a) (mod p) /\\ (a == z) (mod (p * q))\n    ==> p divides &2 * z"))))),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,88,98;
                                      ~(((int_pow:int->num->int)
                                         ((int_neg:int->int)
                                         ((int_of_num:num->int)1))
                                         (m:num) ==
                                         (int_pow:int->num->int)
                                         ((int_of_num:num->int)(a:num))
                                         (((n:num) - 1) DIV 2))
                                        ((int_mod:int->int->int->bool)
                                        ((int_of_num:num->int)(p:num))) /\
                                        ((int_pow:int->num->int)
                                         ((int_of_num:num->int)(a:num))
                                         (((n:num) - 1) DIV 2) ==
                                         (int_of_num:num->int)1)
                                        ((int_mod:int->int->int->bool)
                                        ((int_mul:int->int->int)
                                         ((int_of_num:num->int)(p:num))
                                        ((int_of_num:num->int)(q:num))))) [100]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [INT_POW_NEG; INT_POW_ONE; GSYM NOT_ODD]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,88,99;
                                      ((int_pow:int->num->int)
                                       ((int_neg:int->int)
                                       ((int_of_num:num->int)1))
                                       (m:num) ==
                                       (int_pow:int->num->int)
                                       ((int_of_num:num->int)(a:num))
                                       (((n:num) - 1) DIV 2))
                                      ((int_mod:int->int->int->bool)
                                      ((int_of_num:num->int)(p:num)))
                                      ==> ~((int_pow:int->num->int)
                                            ((int_of_num:num->int)
                                            (a:num))
                                            (((n:num) - 1) DIV 2) ==
                                            (int_of_num:num->int)1)
                                           ((int_mod:int->int->int->bool)
                                           ((int_mul:int->int->int)
                                            ((int_of_num:num->int)
                                            (p:num))
                                           ((int_of_num:num->int)
                                           (q:num)))) [101]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "p ==> ~q <=> ~(p /\\ q)")]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,88,100;
                                      ((int_pow:int->num->int)
                                       ((int_neg:int->int)
                                       ((int_of_num:num->int)1))
                                       (m:num) ==
                                       (int_pow:int->num->int)
                                       ((int_of_num:num->int)(a:num))
                                       (((p:num) - 1) DIV 2 * (m:num)))
                                      ((int_mod:int->int->int->bool)
                                      ((int_of_num:num->int)(p:num)))
                                      ==> ~((int_pow:int->num->int)
                                            ((int_of_num:num->int)
                                            (a:num))
                                            (((n:num) - 1) DIV 2) ==
                                            (int_of_num:num->int)1)
                                           ((int_mod:int->int->int->bool)
                                           ((int_mul:int->int->int)
                                            ((int_of_num:num->int)
                                            (p:num))
                                           ((int_of_num:num->int)
                                           (q:num)))) [102]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(p - 1) DIV 2 * m = (n - 1) DIV 2") SUBST1_TAC),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,88,96,101;
                                      ((int_pow:int->num->int)
                                       ((int_neg:int->int)
                                       ((int_of_num:num->int)1))
                                       (m:num) ==
                                       (int_pow:int->num->int)
                                       ((int_pow:int->num->int)
                                        ((int_of_num:num->int)(a:num))
                                       (((p:num) - 1) DIV 2))
                                       (m:num))
                                      ((int_mod:int->int->int->bool)
                                      ((int_of_num:num->int)(p:num)))
                                      ==> ~((int_pow:int->num->int)
                                            ((int_of_num:num->int)
                                            (a:num))
                                            (((n:num) - 1) DIV 2) ==
                                            (int_of_num:num->int)1)
                                           ((int_mod:int->int->int->bool)
                                           ((int_mul:int->int->int)
                                            ((int_of_num:num->int)
                                            (p:num))
                                           ((int_of_num:num->int)
                                           (q:num)))) [103]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INT_POW_POW]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,88,102;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (SPEC (parse_term "m:num"))) (MATCH_MP INT_CONG_POW))),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,88,103;
                                    ((if (num_divides:num->num->bool)
                                         (p:num)
                                         (b:num)
                                      then (int_of_num:num->int)0
                                      else (int_neg:int->int)
                                           ((int_of_num:num->int)1)) ==
                                     (int_pow:int->num->int)
                                     ((int_of_num:num->int)(a:num))
                                     (((p:num) - 1) DIV 2))
                                    ((int_mod:int->int->int->bool)
                                    ((int_of_num:num->int)(p:num)))
                                    ==> ~((int_pow:int->num->int)
                                          ((int_of_num:num->int)
                                          (a:num))
                                          (((n:num) - 1) DIV 2) ==
                                          (int_of_num:num->int)1)
                                         ((int_mod:int->int->int->bool)
                                         ((int_mul:int->int->int)
                                          ((int_of_num:num->int)
                                          (p:num))
                                         ((int_of_num:num->int)(q:num)))) [104]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,83,87;
                                    ((jacobi:num#num->int)
                                     ((b:num),(p:num)) ==
                                     (int_pow:int->num->int)
                                     ((int_of_num:num->int)(a:num))
                                     (((p:num) - 1) DIV 2))
                                    ((int_mod:int->int->int->bool)
                                    ((int_of_num:num->int)(p:num)))
                                    ==> ~((int_pow:int->num->int)
                                          ((int_of_num:num->int)
                                          (a:num))
                                          (((n:num) - 1) DIV 2) ==
                                          (int_of_num:num->int)1)
                                         ((int_mod:int->int->int->bool)
                                         ((int_mul:int->int->int)
                                          ((int_of_num:num->int)
                                          (p:num))
                                         ((int_of_num:num->int)(q:num)))) [105]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [JACOBI_PRIME]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,104;
                                    ((jacobi:num#num->int)
                                     ((a:num),(p:num)) ==
                                     (int_pow:int->num->int)
                                     ((int_of_num:num->int)(a:num))
                                     (((p:num) - 1) DIV 2))
                                    ((int_mod:int->int->int->bool)
                                    ((int_of_num:num->int)(p:num)))
                                    ==> ~((int_pow:int->num->int)
                                          ((int_of_num:num->int)
                                          (a:num))
                                          (((n:num) - 1) DIV 2) ==
                                          (int_of_num:num->int)1)
                                         ((int_mod:int->int->int->bool)
                                         ((int_mul:int->int->int)
                                          ((int_of_num:num->int)
                                          (p:num))
                                         ((int_of_num:num->int)(q:num)))) [106]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "jacobi(a,p) = jacobi(b,p)") SUBST1_TAC),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,82,105;
                                    ((prime:num->bool) (p:num) /\
                                     ~((p:num) = 2)
                                     ==> ((jacobi:num#num->int)
                                          ((a:num),(p:num)) ==
                                          (int_pow:int->num->int)
                                          ((int_of_num:num->int)
                                          (a:num))
                                          (((p:num) - 1) DIV 2))
                                         ((int_mod:int->int->int->bool)
                                         ((int_of_num:num->int)(p:num))))
                                    ==> ~((int_pow:int->num->int)
                                          ((int_of_num:num->int)
                                          (a:num))
                                          (((n:num) - 1) DIV 2) ==
                                          (int_of_num:num->int)1)
                                         ((int_mod:int->int->int->bool)
                                         ((int_mul:int->int->int)
                                          ((int_of_num:num->int)
                                          (p:num))
                                         ((int_of_num:num->int)(q:num)))) [107]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,81,106;
                                    ~((int_pow:int->num->int)
                                      ((int_of_num:num->int)(a:num))
                                      (((n:num) - 1) DIV 2) ==
                                      (int_of_num:num->int)1)
                                     ((int_mod:int->int->int->bool)
                                     ((int_mul:int->int->int)
                                      ((int_of_num:num->int)(p:num))
                                     ((int_of_num:num->int)(q:num)))) [108]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPECL [parse_term "a:num"; parse_term "p:num"] JACOBI_EULER)),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,107;
                                    ~((q:num) = 0 \/
                                      (q:num) = 1 \/
                                      (q:num) = 2) [109]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [NUM_REDUCE_CONV (parse_term "~ODD 0 /\\ ~ODD 2"); ODD_MULT; MULT_CLAUSES]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74;
                                    (q:num) <= 2 \/ 2 = 0 ==> (F:bool) [110]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [ARITH_RULE (parse_term "q <= 2 \\/ 2 = 0 <=> q = 0 \\/ q = 1 \\/ q = 2")]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,109;
                                    ~(num_divides:num->num->bool)
                                     (q:num)
                                     2 [111]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP DIVIDES_LE))),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,110;
                                    ~(int_divides:int->int->bool)
                                     ((int_of_num:num->int)(q:num))
                                     ((int_mul:int->int->int)
                                      ((int_of_num:num->int)2)
                                     ((int_of_num:num->int)1)) [112]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INT_OF_NUM_MUL; MULT_CLAUSES; GSYM num_divides]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,111;
                                    (((int_pow:int->num->int)
                                      ((int_of_num:num->int)(a:num))
                                      (((n:num) - 1) DIV 2) ==
                                      (int_of_num:num->int)1)
                                     ((int_mod:int->int->int->bool)
                                     ((int_of_num:num->int)(q:num)))
                                     ==> (int_divides:int->int->bool)
                                         ((int_of_num:num->int)(q:num))
                                         ((int_mul:int->int->int)
                                          ((int_of_num:num->int)2)
                                         ((int_of_num:num->int)1)))
                                    ==> (F:bool) [113]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [INT_OF_NUM_POW; GSYM num_congruent; CONG_EXP_1]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,112;
                                    ~((int_pow:int->num->int)
                                      ((int_of_num:num->int)(a:num))
                                      (((n:num) - 1) DIV 2) ==
                                      (int_neg:int->int)
                                      ((int_of_num:num->int)1))
                                     ((int_mod:int->int->int->bool)
                                     ((int_mul:int->int->int)
                                      ((int_of_num:num->int)(p:num))
                                     ((int_of_num:num->int)(q:num)))) [114]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP
        (INTEGER_RULE
           (parse_term
              "(a:int == --z) (mod (p * q))\n       ==> (a == z) (mod q) ==> q divides (&2 * z)"))))),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,113;
                                    ~((int_pow:int->num->int)
                                      ((int_of_num:num->int)(a:num))
                                      (((n:num) - 1) DIV 2) ==
                                      (int_of_num:num->int)1)
                                     ((int_mod:int->int->int->bool)
                                     ((int_mul:int->int->int)
                                      ((int_of_num:num->int)(p:num))
                                     ((int_of_num:num->int)(q:num)))) /\
                                    ~((int_pow:int->num->int)
                                      ((int_of_num:num->int)(a:num))
                                      (((n:num) - 1) DIV 2) ==
                                      (int_neg:int->int)
                                      ((int_of_num:num->int)1))
                                     ((int_mod:int->int->int->bool)
                                     ((int_mul:int->int->int)
                                      ((int_of_num:num->int)(p:num))
                                     ((int_of_num:num->int)(q:num)))) [115]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,108,114;
                                    ~((int_pow:int->num->int)
                                      ((int_of_num:num->int)(a:num))
                                      (((p:num) * (q:num) - 1) DIV 2) ==
                                      (int_of_num:num->int)1)
                                     ((int_mod:int->int->int->bool)
                                     ((int_mul:int->int->int)
                                      ((int_of_num:num->int)(p:num))
                                     ((int_of_num:num->int)(q:num)))) /\
                                    ~((int_pow:int->num->int)
                                      ((int_of_num:num->int)(a:num))
                                      (((p:num) * (q:num) - 1) DIV 2) ==
                                      (int_neg:int->int)
                                      ((int_of_num:num->int)1))
                                     ((int_mod:int->int->int->bool)
                                     ((int_mul:int->int->int)
                                      ((int_of_num:num->int)(p:num))
                                     ((int_of_num:num->int)(q:num)))) [116]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,115;
                                    ~((int_pow:int->num->int)
                                      ((int_of_num:num->int)(a:num))
                                      (((p:num) * (q:num) - 1) DIV 2) ==
                                      (int_of_num:num->int)1)
                                     ((int_mod:int->int->int->bool)
                                     ((int_of_num:num->int)
                                     ((p:num) *
                                      (q:num)))) /\
                                    ~((int_pow:int->num->int)
                                      ((int_of_num:num->int)(a:num))
                                      (((p:num) * (q:num) - 1) DIV 2) ==
                                      (int_neg:int->int)
                                      ((int_of_num:num->int)1))
                                     ((int_mod:int->int->int->bool)
                                     ((int_of_num:num->int)
                                     ((p:num) *
                                      (q:num)))) [117]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM INT_OF_NUM_MUL]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,116;
                                    ~((int_pow:int->num->int)
                                      ((int_of_num:num->int)(a:num))
                                      (((n:num) - 1) DIV 2) ==
                                      (int_of_num:num->int)1)
                                     ((int_mod:int->int->int->bool)
                                     ((int_of_num:num->int)(n:num))) /\
                                    ~((int_pow:int->num->int)
                                      ((int_of_num:num->int)(a:num))
                                      (((n:num) - 1) DIV 2) ==
                                      (int_neg:int->int)
                                      ((int_of_num:num->int)1))
                                     ((int_mod:int->int->int->bool)
                                     ((int_of_num:num->int)(n:num))) [118]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "n"),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,117;
                                    (weak_euler_pseudoprime:num->num->bool)
                                    (a:num)
                                    (n:num)
                                    ==> (F:bool) [119]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [weak_euler_pseudoprime; DE_MORGAN_THM]),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,118;
                                    ((num_coprime:num#num->bool)
                                     ((a:num),(n:num))
                                     ==> (weak_euler_pseudoprime:num->num->bool)
                                         (a:num)
                                         (n:num))
                                    ==> (F:bool) [120]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,9,15,45,44,49,48,58,60,63,66,71,70,69,75,74,80,119;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "a:num")))),4,9,15,38,45,44,49,48,58,60,63,66,71,70,69,75,74,120;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,9,15,38,45,44,49,48,58,60,63,66,71,70,69,73;
                                !(x:num).
                                    ~(((x:num) == (b:num))
                                      ((num_mod:num->num->num->bool)
                                      (p:num)) /\
                                      ((x:num) == 1)
                                      ((num_mod:num->num->num->bool)
                                      (q:num))) [121]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "a:num")),4,9,15,38,45,44,49,48,58,60,63,66,71,70,69,72;
                                ((num_coprime:num#num->bool)
                                 ((p:num),(q:num))
                                 ==> (?(x:num).
                                          ((x:num) == (b:num))
                                          ((num_mod:num->num->num->bool)
                                          (p:num)) /\
                                          ((x:num) == 1)
                                          ((num_mod:num->num->num->bool)
                                          (q:num))))
                                ==> (F:bool) [122]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [NOT_EXISTS_THM]),4,9,15,38,45,44,49,48,58,60,63,66,71,70,69,121;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "p:num";
     parse_term "q:num";
     parse_term "b:num";
     parse_term "1"] CHINESE_REMAINDER_USUAL)),4,9,15,38,45,44,49,48,58,60,63,66,71,70,69,122;
                              (?(a:num).
                                   (a:num) < (p:num) /\
                                   (num_coprime:num#num->bool)
                                   ((p:num),(a:num)) /\
                                   ~(?(x:num).
                                         ((x:num) EXP 2 == (a:num))
                                         ((num_mod:num->num->num->bool)
                                         (p:num))))
                              ==> (F:bool) [123]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "b:num") STRIP_ASSUME_TAC)),4,9,15,38,45,44,49,48,58,60,63,66,68;
                              (3 <= (p:num)
                               ==> (?(a:num).
                                        (a:num) < (p:num) /\
                                        (num_coprime:num#num->bool)
                                        ((p:num),(a:num)) /\
                                        ~(?(x:num).
                                              ((x:num) EXP 2 ==
                                               (a:num))
                                              ((num_mod:num->num->num->bool)
                                              (p:num)))))
                              ==> (F:bool) [124]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,9,15,38,45,44,49,48,58,60,63,66,67,123;
                              (F:bool) [125]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (snd (EQ_IMP_RULE (SPEC (parse_term "p:num") QUADRATIC_NONRESIDUE_EXISTS)))),4,9,15,38,45,44,49,48,58,60,63,66,124;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),4,9,15,38,45,44,49,48,58,60,63,66,125;
                            (F:bool) [126]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "coprime(p:num,q)") ASSUME_TAC),4,9,15,38,45,44,49,48,58,60,63,64,65;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),4,9,15,38,45,44,49,48,58,60,63,126;
                          (F:bool) [127]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?q:num. p * q = n") STRIP_ASSUME_TAC),4,9,15,38,45,44,49,48,58,60,61,62;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "F ==> p"))),4,9,15,38,45,44,49,48,58,60,127;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) ASSUME_TAC SYM)),4,9,15,38,45,44,49,48,58,59;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (DISJ_CASES_TAC (SPEC (parse_term "m:num") EVEN_OR_ODD)),4,9,15,38,45,44,49,48,51,57;
                    (?(x:num). (n:num) - 1 = ((p:num) - 1) * (x:num))
                    ==> (num_divides:num->num->bool) ((p:num) - 1)
                        (((n:num) - 1) DIV 2) [128]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "m:num") MP_TAC)),4,9,15,38,45,44,49,48,50;
                    (num_divides:num->num->bool) ((p:num) - 1)
                    ((n:num) - 1)
                    ==> (num_divides:num->num->bool) ((p:num) - 1)
                        (((n:num) - 1) DIV 2) [129]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [divides]),4,9,15,38,45,44,49,48,128;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,9,15,38,45,44,49,48,129;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th))),4,9,15,38,45,44,47;
                (!(p:num).
                     (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n:num)
                     ==> (num_divides:num->num->bool) ((p:num) - 1)
                         ((n:num) - 1))
                ==> (!(p:num).
                         (prime:num->bool) (p:num) /\
                         (num_divides:num->num->bool) (p:num) (n:num)
                         ==> (num_divides:num->num->bool) ((p:num) - 1)
                             (((n:num) - 1) DIV 2)) [130]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_FORALL),4,9,15,38,45,44,46;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,9,15,38,45,44,130;
              2 <= (n:num) /\
              (squarefree:num->bool) (n:num) /\
              (!(p:num).
                   (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (n:num)
                   ==> (num_divides:num->num->bool) ((p:num) - 1)
                       ((n:num) - 1))
              ==> (squarefree:num->bool) (n:num) /\
                  (!(p:num).
                       (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (n:num)
                       ==> (num_divides:num->num->bool) ((p:num) - 1)
                           (((n:num) - 1) DIV 2)) [131]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),4,9,15,38,43;
              2 <= (n:num) /\
              ~(prime:num->bool) (n:num) /\
              (ODD:num->bool) (n:num) /\
              (squarefree:num->bool) (n:num) /\
              (!(p:num).
                   (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (n:num)
                   ==> (num_divides:num->num->bool) ((p:num) - 1)
                       ((n:num) - 1))
              ==> (squarefree:num->bool) (n:num) /\
                  (!(p:num).
                       (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (n:num)
                       ==> (num_divides:num->num->bool) ((p:num) - 1)
                           (((n:num) - 1) DIV 2)) [132]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,9,15,38,131;
              (squarefree:num->bool) (n:num) /\
              (!(p:num).
                   (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (n:num)
                   ==> (num_divides:num->num->bool) ((p:num) - 1)
                       (((n:num) - 1) DIV 2)) [133]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [CARMICHAEL_NUMBER_KORSELT]))),4,9,15,38,42,132;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC),4,9,15,38,42,133;
            (n:num) = 0 \/ (carmichael_number:num->bool) (n:num)
            ==> (squarefree:num->bool) (n:num) /\
                (!(p:num).
                     (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n:num)
                     ==> (num_divides:num->num->bool) ((p:num) - 1)
                         (((n:num) - 1) DIV 2)) [134]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (STRIP_TAC),4,9,15,38,39,41;
            (!(a:num).
                 (num_coprime:num#num->bool) ((a:num),(n:num))
                 ==> (fermat_pseudoprime:num->num->bool) (a:num)
                     (n:num)) =
            ((n:num) = 0 \/
             (n:num) = 1 \/
             (prime:num->bool) (n:num) \/
             (carmichael_number:num->bool) (n:num))
            ==> (squarefree:num->bool) (n:num) /\
                (!(p:num).
                     (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n:num)
                     ==> (num_divides:num->num->bool) ((p:num) - 1)
                         (((n:num) - 1) DIV 2)) [135]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [WEAK_EULER_IMP_FERMAT_PSEUDOPRIME]),4,9,15,38,134;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "n:num") ABSOLUTE_FERMAT_PSEUDOPRIME)),4,9,15,38,135;
          ((squarefree:num->bool) (n:num) /\
           (!(p:num).
                (prime:num->bool) (p:num) /\
                (num_divides:num->num->bool) (p:num) (n:num)
                ==> (num_divides:num->num->bool) ((p:num) - 1)
                    (((n:num) - 1) DIV 2))
           ==> (!(a:num).
                    (num_coprime:num#num->bool) ((a:num),(n:num))
                    ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                        ((num_mod:num->num->num->bool) (n:num)))) /\
          ((!(a:num).
                (num_coprime:num#num->bool) ((a:num),(n:num))
                ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                    (n:num))
           ==> (squarefree:num->bool) (n:num) /\
               (!(p:num).
                    (prime:num->bool) (p:num) /\
                    (num_divides:num->num->bool) (p:num) (n:num)
                    ==> (num_divides:num->num->bool) ((p:num) - 1)
                        (((n:num) - 1) DIV 2))) [136]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,9,15,36,37;
          ((!(a:num).
                (num_coprime:num#num->bool) ((a:num),(n:num))
                ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                    ((num_mod:num->num->num->bool) (n:num)))
           ==> (!(a:num).
                    (num_coprime:num#num->bool) ((a:num),(n:num))
                    ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                        (n:num))) /\
          ((squarefree:num->bool) (n:num) /\
           (!(p:num).
                (prime:num->bool) (p:num) /\
                (num_divides:num->num->bool) (p:num) (n:num)
                ==> (num_divides:num->num->bool) ((p:num) - 1)
                    (((n:num) - 1) DIV 2))
           ==> (!(a:num).
                    (num_coprime:num#num->bool) ((a:num),(n:num))
                    ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                        ((num_mod:num->num->num->bool) (n:num)))) /\
          ((!(a:num).
                (num_coprime:num#num->bool) ((a:num),(n:num))
                ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                    (n:num))
           ==> (squarefree:num->bool) (n:num) /\
               (!(p:num).
                    (prime:num->bool) (p:num) /\
                    (num_divides:num->num->bool) (p:num) (n:num)
                    ==> (num_divides:num->num->bool) ((p:num) - 1)
                        (((n:num) - 1) DIV 2))) [137]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,9,15,16,136;
          (!(a:num).
               (num_coprime:num#num->bool) ((a:num),(n:num))
               ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                   (n:num)) =
          ((squarefree:num->bool) (n:num) /\
           (!(p:num).
                (prime:num->bool) (p:num) /\
                (num_divides:num->num->bool) (p:num) (n:num)
                ==> (num_divides:num->num->bool) ((p:num) - 1)
                    (((n:num) - 1) DIV 2))) /\
          (!(a:num).
               (num_coprime:num#num->bool) ((a:num),(n:num))
               ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                   (n:num)) =
          (!(a:num).
               (num_coprime:num#num->bool) ((a:num),(n:num))
               ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                   ((num_mod:num->num->num->bool) (n:num))) [138]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(r ==> p) /\\ (q ==> r) /\\ (p ==> q)\n    ==> (p <=> q) /\\ (p <=> r)"))),4,9,15,137;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),4,9,15,138;
        (!(a:num).
             (num_coprime:num#num->bool) ((a:num),(n:num))
             ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                 (n:num)) =
        ((squarefree:num->bool) (n:num) /\
         (!(p:num).
              (prime:num->bool) (p:num) /\
              (num_divides:num->num->bool) (p:num) (n:num)
              ==> (num_divides:num->num->bool) ((p:num) - 1)
                  (((n:num) - 1) DIV 2))) /\
        (!(a:num).
             (num_coprime:num#num->bool) ((a:num),(n:num))
             ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                 (n:num)) =
        (!(a:num).
             (num_coprime:num#num->bool) ((a:num),(n:num))
             ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                 ((num_mod:num->num->num->bool) (n:num))) [139]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "n = 1")),4,9,10,14;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,9,139;
      (!(a:num).
           (num_coprime:num#num->bool) ((a:num),(n:num))
           ==> (weak_euler_pseudoprime:num->num->bool) (a:num) (n:num)) =
      ((prime:num->bool) (n:num) \/
       (squarefree:num->bool) (n:num) /\
       (!(p:num).
            (prime:num->bool) (p:num) /\
            (num_divides:num->num->bool) (p:num) (n:num)
            ==> (num_divides:num->num->bool) ((p:num) - 1)
                (((n:num) - 1) DIV 2))) /\
      (!(a:num).
           (num_coprime:num#num->bool) ((a:num),(n:num))
           ==> (weak_euler_pseudoprime:num->num->bool) (a:num) (n:num)) =
      ((prime:num->bool) (n:num) \/
       (!(a:num).
            (num_coprime:num#num->bool) ((a:num),(n:num))
            ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                ((num_mod:num->num->num->bool) (n:num)))) [140]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "prime n")),4,5,8;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,140;
    ~(ODD:num->bool) (n:num)
    ==> (!(a:num).
             (num_coprime:num#num->bool) ((a:num),(n:num))
             ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                 (n:num)) =
        ((ODD:num->bool) (n:num) /\
         ((prime:num->bool) (n:num) \/
          (squarefree:num->bool) (n:num) /\
          (!(p:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n:num)
               ==> (num_divides:num->num->bool) ((p:num) - 1)
                   (((n:num) - 1) DIV 2)))) /\
        (!(a:num).
             (num_coprime:num#num->bool) ((a:num),(n:num))
             ==> (weak_euler_pseudoprime:num->num->bool) (a:num)
                 (n:num)) =
        ((ODD:num->bool) (n:num) /\
         ((prime:num->bool) (n:num) \/
          (!(a:num).
               (num_coprime:num#num->bool) ((a:num),(n:num))
               ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                   ((num_mod:num->num->num->bool) (n:num))))) [141]
    proof
      assume ~(ODD:num->bool) (n:num) [142];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [WEAK_EULER_PSEUDOPRIME_IMP_ODD; COPRIME_1]),142;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "ODD n")),3,141;
  (!(n:num).
       (!(a:num).
            (num_coprime:num#num->bool) ((a:num),(n:num))
            ==> (weak_euler_pseudoprime:num->num->bool) (a:num) (n:num)) =
       ((ODD:num->bool) (n:num) /\
        ((prime:num->bool) (n:num) \/
         (squarefree:num->bool) (n:num) /\
         (!(p:num).
              (prime:num->bool) (p:num) /\
              (num_divides:num->num->bool) (p:num) (n:num)
              ==> (num_divides:num->num->bool) ((p:num) - 1)
                  (((n:num) - 1) DIV 2))))) /\
  (!(n:num).
       (!(a:num).
            (num_coprime:num#num->bool) ((a:num),(n:num))
            ==> (weak_euler_pseudoprime:num->num->bool) (a:num) (n:num)) =
       ((ODD:num->bool) (n:num) /\
        ((prime:num->bool) (n:num) \/
         (!(a:num).
              (num_coprime:num#num->bool) ((a:num),(n:num))
              ==> ((a:num) EXP (((n:num) - 1) DIV 2) == 1)
                  ((num_mod:num->num->num->bool) (n:num)))))) [143]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!n. (!a. coprime(a,n) ==> weak_euler_pseudoprime a n) <=>\n        ODD n /\\\n        (prime n \\/\n         squarefree n /\\\n         !p. prime p /\\ p divides n ==> (p - 1) divides ((n - 1) DIV 2))) /\\\n   (!n. (!a. coprime(a,n) ==> weak_euler_pseudoprime a n) <=>\n        ODD n /\\\n        (prime n \\/\n         !a. coprime(a,n) ==> (a EXP ((n - 1) DIV 2) == 1) (mod n)))") (ACCEPT_TAC o CONJUNCT2)),143;
|miz}));;

let WEAK_EULER_PSEUDOPRIME_BOUND_PHI_ALT = Miz3_inline.prove_block
 (`!n. ~prime n /\
       ~(squarefree n /\
         !p. prime p /\ p divides n ==> p - 1 divides (n - 1) DIV 2)
        ==> 2 * CARD {a | a < n /\ weak_euler_pseudoprime a n} <= phi n`,
  ("@binding:Examples/pseudoprime.ml:583:4:WEAK_EULER_PSEUDOPRIME_BOUND_PHI_ALT:0", {miz|proof
  let n be num;
  cases;
  suppose n = 0 [case_hyp];
  qed by ASM_REWRITE_TAC [LT; EMPTY_GSPEC; CARD_CLAUSES; MULT_CLAUSES; LE_0], case_hyp;
  suppose ~(n = 0) [case_hyp2];
    assume ~prime n /\
    ~(squarefree n /\
      (forall p. prime p /\ p divides n ==> p - 1 divides (n - 1) DIV 2)) [hyp];
    ~prime n [part] by MESON_TAC, hyp;
    ~(squarefree n /\
      (forall p. prime p /\ p divides n ==> p - 1 divides (n - 1) DIV 2)) [part2] by MESON_TAC, hyp;
    ((forall a. coprime (a,n) ==> weak_euler_pseudoprime a n) <=>
     ODD n /\
     (prime n \/
      squarefree n /\
      (forall p. prime p /\ p divides n ==> p - 1 divides (n - 1) DIV 2)))
    ==> 2 * CARD {a | a < n /\ weak_euler_pseudoprime a n} <= phi n [sufficient]
    proof
      forall a.
          coprime (a,n) /\ ~weak_euler_pseudoprime a n
          ==> 2 * CARD {a | a < n /\ weak_euler_pseudoprime a n} <= phi n [sufficient2]
      proof
        now [sufficient3]
          let b be num;
          thus coprime (b,n) /\ ~weak_euler_pseudoprime b n
          ==> 2 * CARD {a | a < n /\ weak_euler_pseudoprime a n} <= phi n
          proof
            assume coprime (b,n) /\ ~weak_euler_pseudoprime b n [hyp2];
            coprime (b,n) [part3] by MESON_TAC, hyp2;
            ~weak_euler_pseudoprime b n [part4] by MESON_TAC, hyp2;
            exists f t.
                FINITE t /\
                CARD t <= phi n /\
                {a | a < n /\ weak_euler_pseudoprime a n} SUBSET t /\
                IMAGE f {a | a < n /\ weak_euler_pseudoprime a n} SUBSET
                t DIFF {a | a < n /\ weak_euler_pseudoprime a n} /\
                (forall x y.
                     x IN {a | a < n /\ weak_euler_pseudoprime a n} /\
                     y IN {a | a < n /\ weak_euler_pseudoprime a n} /\
                     f x = f y
                     ==> x = y) [sufficient4]
            proof
              take \a. (a * b) MOD n;
              take {a | coprime (a,n) /\ a < n};
              FINITE {a | coprime (a,n) /\ a < n} /\
              (forall x.
                   x IN {a | a < n /\ weak_euler_pseudoprime a n}
                   ==> x IN {a | coprime (a,n) /\ a < n}) /\
              (forall x.
                   x IN {a | a < n /\ weak_euler_pseudoprime a n}
                   ==> (x * b) MOD n IN
                       {a | coprime (a,n) /\ a < n} DIFF
                       {a | a < n /\ weak_euler_pseudoprime a n}) /\
              (forall x y.
                   x IN {a | a < n /\ weak_euler_pseudoprime a n} /\
                   y IN {a | a < n /\ weak_euler_pseudoprime a n} /\
                   (x * b) MOD n = (y * b) MOD n
                   ==> x = y) [sufficient5]
              proof
                FINITE {a | coprime (a,n) /\ a < n} /\
                (forall x.
                     x < n /\ weak_euler_pseudoprime x n ==> coprime (x,n) /\ x < n) /\
                (forall x.
                     x < n /\ weak_euler_pseudoprime x n
                     ==> (coprime ((x * b) MOD n,n) /\ (x * b) MOD n < n) /\
                         ~((x * b) MOD n < n /\
                           weak_euler_pseudoprime ((x * b) MOD n) n)) /\
                (forall x y.
                     (x < n /\ weak_euler_pseudoprime x n) /\
                     (y < n /\ weak_euler_pseudoprime y n) /\
                     (x * b) MOD n = (y * b) MOD n
                     ==> x = y) [sufficient6]
                proof
                  FINITE {a | coprime (a,n) /\ a < n} [branch]
                  proof
                    exists t. FINITE t /\ {a | coprime (a,n) /\ a < n} SUBSET t [sufficient7]
                    proof
                      take {i | i < n};
                    qed by (REWRITE_TAC [FINITE_NUMSEG_LT] THEN SET_TAC []), case_hyp2, part, part2, part3, part4;
                  qed by MATCH_MP_TAC FINITE_SUBSET, sufficient7;
                  forall x.
                      x < n /\ weak_euler_pseudoprime x n ==> coprime (x,n) /\ x < n [branch2] by ASM_MESON_TAC [WEAK_EULER_PSEUDOPRIME_IMP_COPRIME; LT], case_hyp2, part, part2, part3, part4;
                  forall x.
                      x < n /\ weak_euler_pseudoprime x n
                      ==> (coprime ((x * b) MOD n,n) /\ (x * b) MOD n < n) /\
                          ~((x * b) MOD n < n /\
                            weak_euler_pseudoprime ((x * b) MOD n) n) [branch3]
                  proof
                    now [sufficient8]
                      let a be num;
                      thus a < n /\ weak_euler_pseudoprime a n
                      ==> (coprime ((a * b) MOD n,n) /\ (a * b) MOD n < n) /\
                          ~((a * b) MOD n < n /\ weak_euler_pseudoprime ((a * b) MOD n) n)
                      proof
                        now [first]
                          assume n = 0 [hyp3];
                          thus a < n /\ weak_euler_pseudoprime a n
                          ==> (coprime ((a * b) MOD n,n) /\ (a * b) MOD n < n) /\
                              ~((a * b) MOD n < n /\ weak_euler_pseudoprime ((a * b) MOD n) n) by ASM_REWRITE_TAC [LT], case_hyp2, part, part2, part3, part4, hyp3;
                        end;
                        a < n /\ weak_euler_pseudoprime a n
                        ==> (coprime ((a * b) MOD n,n) /\ (a * b) MOD n < n) /\
                            ~((a * b) MOD n < n /\ weak_euler_pseudoprime ((a * b) MOD n) n) [second]
                        proof
                          assume a < n /\ weak_euler_pseudoprime a n [hyp4];
                          a < n [part5] by MESON_TAC, hyp4;
                          weak_euler_pseudoprime a n [part6] by MESON_TAC, hyp4;
                          coprime (a,n) [fact] by MATCH_MP WEAK_EULER_PSEUDOPRIME_IMP_COPRIME, part6;
                          coprime (a,n)
                          ==> (coprime ((a * b) MOD n,n) /\ (a * b) MOD n < n) /\
                              ~((a * b) MOD n < n /\ weak_euler_pseudoprime ((a * b) MOD n) n) [sufficient9]
                          proof
                            coprime (a,n)
                            ==> (coprime (a,n) /\ (a * b) MOD n < n) /\
                                ~((a * b) MOD n < n /\ weak_euler_pseudoprime ((a * b) MOD n) n) [sufficient10]
                            proof
                              assume coprime (a,n) [hyp5];
                              ~(ODD n /\
                                ((&((a * b) MOD n) pow ((n - 1) DIV 2) == (&1 :int)) (mod &n) \/
                                 (&((a * b) MOD n) pow ((n - 1) DIV 2) == -- (&1 :int)) (mod &n))) [sufficient11]
                              proof
                                ~(ODD n /\
                                  (&(a * b) pow ((n - 1) DIV 2) rem &n = &1 rem &n \/
                                   &(a * b) pow ((n - 1) DIV 2) rem &n = -- &1 rem &n)) [sufficient12]
                                proof
                                  ~(ODD n /\
                                    ((&a pow ((n - 1) DIV 2) * &b pow ((n - 1) DIV 2) == (&1 :int))
                                     (mod &n) \/
                                     (&a pow ((n - 1) DIV 2) * &b pow ((n - 1) DIV 2) == -- (&1 :int))
                                     (mod &n))) [sufficient13]
                                  proof
                                    ODD n /\
                                    ((&a pow ((n - 1) DIV 2) == (&1 :int)) (mod &n) \/
                                     (&a pow ((n - 1) DIV 2) == -- (&1 :int)) (mod &n))
                                    ==> ~(ODD n /\
                                          ((&a pow ((n - 1) DIV 2) * &b pow ((n - 1) DIV 2) == (&1 :int))
                                           (mod &n) \/
                                           (&a pow ((n - 1) DIV 2) * &b pow ((n - 1) DIV 2) ==
                                            -- (&1 :int))
                                           (mod &n))) [sufficient14]
                                    proof
                                      ~(ODD n /\
                                        ((&b pow ((n - 1) DIV 2) == (&1 :int)) (mod &n) \/
                                         (&b pow ((n - 1) DIV 2) == -- (&1 :int)) (mod &n)))
                                      ==> ODD n /\
                                          ((&a pow ((n - 1) DIV 2) == (&1 :int)) (mod &n) \/
                                           (&a pow ((n - 1) DIV 2) == -- (&1 :int)) (mod &n))
                                      ==> ~(ODD n /\
                                            ((&a pow ((n - 1) DIV 2) * &b pow ((n - 1) DIV 2) == (&1 :int))
                                             (mod &n) \/
                                             (&a pow ((n - 1) DIV 2) * &b pow ((n - 1) DIV 2) ==
                                              -- (&1 :int))
                                             (mod &n))) [sufficient15]
                                      proof
                                        cases;
                                        suppose ODD n [case_hyp3];
                                          ~((&b pow ((n - 1) DIV 2) == (&1 :int)) (mod &n) \/
                                            (&b pow ((n - 1) DIV 2) == -- (&1 :int)) (mod &n))
                                          ==> (&a pow ((n - 1) DIV 2) == (&1 :int)) (mod &n) \/
                                              (&a pow ((n - 1) DIV 2) == -- (&1 :int)) (mod &n)
                                          ==> ~((&a pow ((n - 1) DIV 2) * &b pow ((n - 1) DIV 2) == (&1 :int))
                                                (mod &n) \/
                                                (&a pow ((n - 1) DIV 2) * &b pow ((n - 1) DIV 2) == -- (&1 :int))
                                                (mod &n)) [sufficient16] by MESON_TAC
                                            (map INTEGER_RULE
                                               [`(a * b:int == &1) (mod n)
                                               ==> (a == &1) (mod n) ==> (b == &1) (mod n)`;
                                               `(a * b:int == &1) (mod n)
                                               ==> (a == -- &1) (mod n) ==> (b == -- &1) (mod n)`;
                                               `(a * b:int == -- &1) (mod n)
                                               ==> (a == &1) (mod n) ==> (b == -- &1) (mod n)`;
                                               `(a * b:int == -- &1) (mod n)
                                               ==> (a == -- &1) (mod n) ==> (b == &1) (mod n)`]), case_hyp2, part, part2, part3, case_hyp2, part5, hyp5, case_hyp3;
                                        qed by ASM_REWRITE_TAC [], case_hyp2, part, part2, part3, case_hyp2, part5, hyp5, case_hyp3, sufficient16;
                                        suppose ~ODD n [case_hyp4];
                                        qed by ASM_REWRITE_TAC [], case_hyp2, part, part2, part3, case_hyp2, part5, hyp5, case_hyp4;
                                      end;
                                    qed by FIRST_X_ASSUM
                                      ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [weak_euler_pseudoprime])), case_hyp2, part, part2, part3, part4, case_hyp2, part5, hyp5, sufficient15;
                                  qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [weak_euler_pseudoprime])), case_hyp2, part, part2, part3, part4, case_hyp2, part5, part6, hyp5, sufficient14;
                                qed by REWRITE_TAC [INT_REM_EQ; GSYM INT_OF_NUM_MUL; INT_POW_MUL], sufficient13;
                              qed by REWRITE_TAC [GSYM INT_OF_NUM_REM; INT_POW_REM; GSYM INT_REM_EQ], sufficient12;
                            qed by ASM_REWRITE_TAC [MOD_LT_EQ; weak_euler_pseudoprime], case_hyp2, part, part2, part3, part4, case_hyp2, part5, part6, hyp5, sufficient11;
                          qed by ASM_REWRITE_TAC [COPRIME_LMOD; COPRIME_LMUL], case_hyp2, part, part2, part3, part4, case_hyp2, part5, part6, sufficient10;
                        qed by MATCH_MP_TAC, sufficient9, fact;
                      qed by ASM_CASES_TAC `n = 0`, case_hyp2, part, part2, part3, part4, first, second;
                    end;
                  qed by X_GEN_TAC `a:num`, case_hyp2, part, part2, part3, part4, sufficient8;
                  forall x y.
                      (x < n /\ weak_euler_pseudoprime x n) /\
                      (y < n /\ weak_euler_pseudoprime y n) /\
                      (x * b) MOD n = (y * b) MOD n
                      ==> x = y [branch4]
                  proof
                    forall x y.
                        (x < n /\ weak_euler_pseudoprime x n) /\
                        (y < n /\ weak_euler_pseudoprime y n) /\
                        (x * b == y * b) (mod n)
                        ==> x = y [sufficient17]
                    proof
                      let x y be num;
                      assume (x < n /\ weak_euler_pseudoprime x n) /\
                      (y < n /\ weak_euler_pseudoprime y n) /\
                      (x * b == y * b) (mod n) [hyp6];
                      x < n [part7] by MESON_TAC, hyp6;
                      weak_euler_pseudoprime x n [part8] by MESON_TAC, hyp6;
                      y < n [part9] by MESON_TAC, hyp6;
                      weak_euler_pseudoprime y n [part10] by MESON_TAC, hyp6;
                      (x * b == y * b) (mod n) [part11] by MESON_TAC, hyp6;
                      exists n. x < n /\ y < n /\ (x == y) (mod n) [sufficient18] by (EXISTS_TAC `n:num` THEN ASM_MESON_TAC [CONG_MULT_RCANCEL]), case_hyp2, part, part2, part3, part4, part7, part8, part9, part10, part11;
                    qed by MATCH_MP_TAC CONG_IMP_EQ, sufficient18;
                  qed by REWRITE_TAC [GSYM CONG], sufficient17;
                qed by REPEAT CONJ_TAC, case_hyp2, part, part2, part3, part4, branch, branch2, branch3, branch4;
              qed by REWRITE_TAC [IN_ELIM_THM; IN_DIFF], sufficient6;
            qed by SIMP_TAC [PHI_ALT; LE_REFL; SUBSET; FORALL_IN_IMAGE], case_hyp2, part, part2, part3, part4, sufficient5;
          qed by MATCH_MP_TAC CARD_SUBSET_HALF_LEMMA, sufficient4;
        end;
      qed by X_GEN_TAC `b:num`, case_hyp2, part, part2, sufficient3;
    qed by ASM_REWRITE_TAC [NOT_FORALL_THM; NOT_IMP; LEFT_IMP_EXISTS_THM], case_hyp2, part, part2, sufficient2;
  qed by MP_TAC (SPEC `n:num` ABSOLUTE_WEAK_EULER_PSEUDOPRIME), case_hyp2, part, part2, sufficient;
end;
|miz}));;

let WEAK_EULER_PSEUDOPRIME_BOUND_PHI = Miz3_inline.prove
 (`!n. ~prime n /\
       ~(squarefree n /\
         !p. prime p /\ p divides n ==> p - 1 divides (n - 1) DIV 2)
        ==> CARD {a | a < n /\ weak_euler_pseudoprime a n} <= phi n DIV 2`,
  ("@binding:Examples/pseudoprime.ml:627:4:WEAK_EULER_PSEUDOPRIME_BOUND_PHI:0", {miz|!n. (~prime n /\
~(squarefree n /\
  (forall p. prime p /\ p divides n ==> p - 1 divides (n - 1) DIV 2))
==> CARD {a | a < n /\ weak_euler_pseudoprime a n} <= phi n DIV 2) by REWRITE_TAC [ARITH_RULE `a <= b DIV 2 <=> 2 * a <= b`; WEAK_EULER_PSEUDOPRIME_BOUND_PHI_ALT];
|miz}));;

let WEAK_EULER_PSEUDOPRIME_BOUND_LT = Miz3_inline.prove_block
 (`!n. ~(n = 0) /\ ~(n = 1) /\ ~prime n /\
       ~(squarefree n /\
         !p. prime p /\ p divides n ==> p - 1 divides (n - 1) DIV 2)
       ==> CARD {a | a < n /\ weak_euler_pseudoprime a n} < n DIV 2`,
  ("@binding:Examples/pseudoprime.ml:635:4:WEAK_EULER_PSEUDOPRIME_BOUND_LT:0", {miz|proof
  let n be num;
  assume ~(n = 0) /\
  ~(n = 1) /\
  ~prime n /\
  ~(squarefree n /\
    (forall p. prime p /\ p divides n ==> p - 1 divides (n - 1) DIV 2)) [hyp];
  ~prime n /\ ~(n = 0) /\ ~(n = 1) [sufficient4] by ASM_REWRITE_TAC [], hyp;
  phi n < n - 1 [sufficient3] by MATCH_MP_TAC PHI_LIMIT_COMPOSITE, sufficient4;
  2 * CARD {a | a < n /\ weak_euler_pseudoprime a n} <= phi n
  ==> CARD {a | a < n /\ weak_euler_pseudoprime a n} < n DIV 2 [sufficient2] by MATCH_MP_TAC
    (ARITH_RULE `p < n - 1  ==> 2 * a <= p ==> a < n DIV 2`), sufficient3;
  (~prime n /\
   ~(squarefree n /\
     (forall p. prime p /\ p divides n ==> p - 1 divides (n - 1) DIV 2))
   ==> 2 * CARD {a | a < n /\ weak_euler_pseudoprime a n} <= phi n)
  ==> CARD {a | a < n /\ weak_euler_pseudoprime a n} < n DIV 2 [sufficient] by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by MP_TAC (SPEC `n:num` WEAK_EULER_PSEUDOPRIME_BOUND_PHI_ALT), hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Euler (-Jacobi) pseudoprimes, as used in the Solovay-Strassen test.       *)
(* ------------------------------------------------------------------------- *)

let euler_jacobi_pseudoprime = new_definition
 `euler_jacobi_pseudoprime a n <=>
        ODD n /\ coprime(a,n) /\
        (jacobi(a,n) == &a pow ((n - 1) DIV 2)) (mod &n)`;;

let EULER_JACOBI_PSEUDOPRIME_IMP_COPRIME = Miz3_inline.prove
 (`!a n. euler_jacobi_pseudoprime a n ==> coprime(a,n)`,
  ("@binding:Examples/pseudoprime.ml:655:4:EULER_JACOBI_PSEUDOPRIME_IMP_COPRIME:0", {miz|forall a n. euler_jacobi_pseudoprime a n ==> coprime (a,n) by SIMP_TAC [euler_jacobi_pseudoprime];
|miz}));;

let EULER_JACOBI_PSEUDOPRIME_IMP_ODD = Miz3_inline.prove
 (`!a n. euler_jacobi_pseudoprime a n ==> ODD n`,
  ("@binding:Examples/pseudoprime.ml:659:4:EULER_JACOBI_PSEUDOPRIME_IMP_ODD:0", {miz|forall a n. euler_jacobi_pseudoprime a n ==> ODD n by SIMP_TAC [euler_jacobi_pseudoprime];
|miz}));;

let EULER_JACOBI_IMP_WEAK_EULER_PSEUDOPRIME = Miz3_inline.prove_block
 (`!a n. euler_jacobi_pseudoprime a n ==> weak_euler_pseudoprime a n`,
  ("@binding:Examples/pseudoprime.ml:663:4:EULER_JACOBI_IMP_WEAK_EULER_PSEUDOPRIME:0", {miz|proof
  let a n be num;
  ODD n /\
  coprime (a,n) /\
  (jacobi (a,n) == &a pow ((n - 1) DIV 2)) (mod &n)
  ==> (&a pow ((n - 1) DIV 2) == (&1 :int)) (mod &n) \/
      (&a pow ((n - 1) DIV 2) == -- (&1 :int)) (mod &n) [sufficient]
  proof
    jacobi (a,n) = -- (&1 :int) \/
    jacobi (a,n) = &0 \/
    jacobi (a,n) = (&1 :int)
    ==> ODD n /\
        coprime (a,n) /\
        (jacobi (a,n) == &a pow ((n - 1) DIV 2)) (mod &n)
    ==> (&a pow ((n - 1) DIV 2) == (&1 :int)) (mod &n) \/
        (&a pow ((n - 1) DIV 2) == -- (&1 :int)) (mod &n) [sufficient2]
    proof
      jacobi (a,n) = -- (&1 :int) \/
      ~coprime (a,n) \/
      jacobi (a,n) = (&1 :int)
      ==> ODD n /\
          coprime (a,n) /\
          (jacobi (a,n) == &a pow ((n - 1) DIV 2)) (mod &n)
      ==> (&a pow ((n - 1) DIV 2) == (&1 :int)) (mod &n) \/
          (&a pow ((n - 1) DIV 2) == -- (&1 :int)) (mod &n) [sufficient3]
      proof
        now [branch]
          assume jacobi (a,n) = -- &1 [hyp];
          thus ODD n /\
          coprime (a,n) /\
          (jacobi (a,n) == &a pow ((n - 1) DIV 2)) (mod &n)
          ==> (&a pow ((n - 1) DIV 2) == (&1 :int)) (mod &n) \/
              (&a pow ((n - 1) DIV 2) == -- (&1 :int)) (mod &n) by ASM_SIMP_TAC [INT_CONG_SYM], hyp;
        end;
        now [branch2]
          assume ~coprime (a,n) [hyp2];
          thus ODD n /\
          coprime (a,n) /\
          (jacobi (a,n) == &a pow ((n - 1) DIV 2)) (mod &n)
          ==> (&a pow ((n - 1) DIV 2) == (&1 :int)) (mod &n) \/
              (&a pow ((n - 1) DIV 2) == -- (&1 :int)) (mod &n) by ASM_SIMP_TAC [INT_CONG_SYM], hyp2;
        end;
        now [branch3]
          assume jacobi (a,n) = &1 [hyp3];
          thus ODD n /\
          coprime (a,n) /\
          (jacobi (a,n) == &a pow ((n - 1) DIV 2)) (mod &n)
          ==> (&a pow ((n - 1) DIV 2) == (&1 :int)) (mod &n) \/
              (&a pow ((n - 1) DIV 2) == -- (&1 :int)) (mod &n) by ASM_SIMP_TAC [INT_CONG_SYM], hyp3;
        end;
      qed by STRIP_TAC, branch, branch2, branch3;
    qed by REWRITE_TAC [JACOBI_EQ_0; COPRIME_SYM], sufficient3;
  qed by MP_TAC (SPECL [`a:num`; `n:num`] JACOBI_CASES), sufficient2;
qed by SIMP_TAC [weak_euler_pseudoprime; euler_jacobi_pseudoprime], sufficient;
|miz}));;

let EULER_JACOBI_IMP_FERMAT_PSEUDOPRIME = Miz3_inline.prove
 (`!a n. euler_jacobi_pseudoprime a n ==> fermat_pseudoprime a n`,
  ("@binding:Examples/pseudoprime.ml:671:4:EULER_JACOBI_IMP_FERMAT_PSEUDOPRIME:0", {miz|forall a n. euler_jacobi_pseudoprime a n ==> fermat_pseudoprime a n by MESON_TAC
  [EULER_JACOBI_IMP_WEAK_EULER_PSEUDOPRIME;
  WEAK_EULER_IMP_FERMAT_PSEUDOPRIME];
|miz}));;

let PRIME_IMP_EULER_JACOBI_PSEUDOPRIME = Miz3_inline.prove
 (`!p a. prime p /\ ~(p = 2) /\ ~(p divides a)
         ==> euler_jacobi_pseudoprime a p`,
  ("@binding:Examples/pseudoprime.ml:676:4:PRIME_IMP_EULER_JACOBI_PSEUDOPRIME:0", {miz|!p a. (prime p /\ ~(p = 2) /\ ~(p divides a) ==> euler_jacobi_pseudoprime a p) by (SIMP_TAC [euler_jacobi_pseudoprime; JACOBI_EULER] THEN ASM_MESON_TAC [PRIME_COPRIME_EQ; COPRIME_SYM; PRIME_ODD]);
|miz}));;

let PRIME_EQ_EULER_JACOBI_PSEUDOPRIME = Miz3_inline.prove_block
 (`!p. prime p <=>
       p = 2 \/ 2 <= p /\
       (!a. 0 < a /\ a < p ==> euler_jacobi_pseudoprime a p)`,
  ("@binding:Examples/pseudoprime.ml:682:4:PRIME_EQ_EULER_JACOBI_PSEUDOPRIME:0", {miz|proof
  let p be num;
  cases;
  suppose p = 2 [case_hyp];
  qed by ASM_REWRITE_TAC [PRIME_2], case_hyp;
  suppose ~(p = 2) [case_hyp2];
    prime p <=>
    2 <= p /\ (forall a. 0 < a /\ a < p ==> euler_jacobi_pseudoprime a p) [sufficient]
    proof
      prime p
      ==> 2 <= p /\
          (forall a. 0 < a /\ a < p ==> euler_jacobi_pseudoprime a p) [forward]
      proof
        prime p ==> (forall a. 0 < a /\ a < p ==> euler_jacobi_pseudoprime a p) [sufficient2]
        proof
          assume prime p [hyp];
          let a be num;
          assume 0 < a /\ a < p [hyp2];
          ~(p divides a) [sufficient4] by (DISCH_THEN ((o) MP_TAC (MATCH_MP DIVIDES_LE_STRONG)) THEN ASM_ARITH_TAC), case_hyp2, hyp, hyp2;
          prime p /\ ~(p = 2) /\ ~(p divides a) [sufficient3] by ASM_REWRITE_TAC [], case_hyp2, hyp, hyp2, sufficient4;
        qed by MATCH_MP_TAC PRIME_IMP_EULER_JACOBI_PSEUDOPRIME, sufficient3;
      qed by SIMP_TAC [PRIME_GE_2], case_hyp2, sufficient2;
      2 <= p /\ (forall a. 0 < a /\ a < p ==> euler_jacobi_pseudoprime a p)
      ==> prime p [backward] by MESON_TAC [EULER_JACOBI_IMP_FERMAT_PSEUDOPRIME; PRIME_EQ_FERMAT_PSEUDOPRIME], case_hyp2;
    qed by EQ_TAC, forward, backward;
  qed by ASM_REWRITE_TAC [PRIME_2], case_hyp2, sufficient;
end;
|miz}));;

let ABSOLUTE_EULER_JACOBI_PSEUDOPRIME = Miz3_inline.prove
 (`!n. (!a. coprime(a,n) ==> euler_jacobi_pseudoprime a n) <=>
       n = 1 \/ ODD n /\ prime n`,
  ("@binding:Examples/pseudoprime.ml:694:4:ABSOLUTE_EULER_JACOBI_PSEUDOPRIME:0", {miz|!(n:num).
    (!(a:num).
         (num_coprime:num#num->bool) ((a:num),(n:num))
         ==> (euler_jacobi_pseudoprime:num->num->bool) (a:num) (n:num)) =
    ((n:num) = 1 \/
     (ODD:num->bool) (n:num) /\ (prime:num->bool) (n:num)) [1]
proof
  let n be num;
  (n:num) = 1
  ==> (!(a:num).
           (num_coprime:num#num->bool) ((a:num),(n:num))
           ==> (euler_jacobi_pseudoprime:num->num->bool) (a:num)
               (n:num)) =
      ((n:num) = 1 \/
       (ODD:num->bool) (n:num) /\ (prime:num->bool) (n:num)) [2]
  proof
    assume (n:num) = 1 [3];
    !(a:num).
        (num_coprime:num#num->bool) ((a:num),1)
        ==> (ODD:num->bool) 1 /\
            (num_coprime:num#num->bool) ((a:num),1) /\
            ((int_of_num:num->int)1 ==
             (int_pow:int->num->int) ((int_of_num:num->int)(a:num))
             ((1 - 1) DIV 2))
            ((int_mod:int->int->int->bool) ((int_of_num:num->int)1)) [4]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [INT_CONG_MOD_1; COPRIME_1; ARITH]),3;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [euler_jacobi_pseudoprime; JACOBI_1]),3,4;
  ~((n:num) = 1)
  ==> (!(a:num).
           (num_coprime:num#num->bool) ((a:num),(n:num))
           ==> (euler_jacobi_pseudoprime:num->num->bool) (a:num)
               (n:num)) =
      ((n:num) = 1 \/
       (ODD:num->bool) (n:num) /\ (prime:num->bool) (n:num)) [5]
  proof
    assume ~((n:num) = 1) [6];
    (prime:num->bool) (n:num)
    ==> (!(a:num).
             (num_coprime:num#num->bool) ((a:num),(n:num))
             ==> (euler_jacobi_pseudoprime:num->num->bool) (a:num)
                 (n:num)) =
        ((n:num) = 1 \/
         (ODD:num->bool) (n:num) /\ (prime:num->bool) (n:num)) [7]
    proof
      assume (prime:num->bool) (n:num) [8];
      (!(a:num).
           (num_coprime:num#num->bool) ((a:num),(n:num))
           ==> (euler_jacobi_pseudoprime:num->num->bool) (a:num)
               (n:num))
      ==> (ODD:num->bool) (n:num) [9]
        by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [EULER_JACOBI_PSEUDOPRIME_IMP_ODD; COPRIME_1]),6,8;
      (ODD:num->bool) (n:num)
      ==> (!(a:num).
               (num_coprime:num#num->bool) ((a:num),(n:num))
               ==> (euler_jacobi_pseudoprime:num->num->bool) (a:num)
                   (n:num)) [10]
      proof
        assume (ODD:num->bool) (n:num) [11];
        !(a:num).
            (num_coprime:num#num->bool) ((a:num),(n:num))
            ==> (euler_jacobi_pseudoprime:num->num->bool) (a:num)
                (n:num) [12]
        proof
          let a be num;
          assume (num_coprime:num#num->bool) ((a:num),(n:num)) [13];
          (prime:num->bool) (n:num) /\
          ~((n:num) = 2) /\
          ~(num_divides:num->num->bool) (n:num) (a:num) [14]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC
  [NUM_REDUCE_CONV (parse_term "ODD 2"); PRIME_COPRIME_EQ; COPRIME_SYM]),6,8,11,13;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC PRIME_IMP_EULER_JACOBI_PSEUDOPRIME),6,8,11,13,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),6,8,11,12;
      (!(a:num).
           (num_coprime:num#num->bool) ((a:num),(n:num))
           ==> (euler_jacobi_pseudoprime:num->num->bool) (a:num)
               (n:num)) =
      (ODD:num->bool) (n:num) [15]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (EQ_TAC),6,8,9,10;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),6,8,15;
    ~(prime:num->bool) (n:num)
    ==> (!(a:num).
             (num_coprime:num#num->bool) ((a:num),(n:num))
             ==> (euler_jacobi_pseudoprime:num->num->bool) (a:num)
                 (n:num)) =
        ((n:num) = 1 \/
         (ODD:num->bool) (n:num) /\ (prime:num->bool) (n:num)) [16]
    proof
      assume ~(prime:num->bool) (n:num) [17];
      (n:num) = 0
      ==> (?(a:num).
               (num_coprime:num#num->bool) ((a:num),(n:num)) /\
               ~(euler_jacobi_pseudoprime:num->num->bool) (a:num)
                (n:num)) [18]
      proof
        assume (n:num) = 0 [19];
        ?(a:num). (num_coprime:num#num->bool) ((a:num),0) [20]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC [COPRIME_1]),6,17,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [euler_jacobi_pseudoprime; ARITH]),6,17,19,20;
      ~((n:num) = 0)
      ==> (?(a:num).
               (num_coprime:num#num->bool) ((a:num),(n:num)) /\
               ~(euler_jacobi_pseudoprime:num->num->bool) (a:num)
                (n:num)) [21]
      proof
        assume ~((n:num) = 0) [22];
        (carmichael_number:num->bool) (n:num)
        ==> (?(a:num).
                 (num_coprime:num#num->bool) ((a:num),(n:num)) /\
                 ~(euler_jacobi_pseudoprime:num->num->bool) (a:num)
                  (n:num)) [23]
        proof
          assume (carmichael_number:num->bool) (n:num) [24];
          !(p:num).
              (prime:num->bool) (p:num) /\
              (num_divides:num->num->bool) (p:num) (n:num)
              ==> (?(a:num).
                       (num_coprime:num#num->bool) ((a:num),(n:num)) /\
                       ~(euler_jacobi_pseudoprime:num->num->bool)
                        (a:num)
                        (n:num)) [25]
          proof
            let p be num;
            (num_divides:num->num->bool) (p:num) (n:num)
            ==> (prime:num->bool) (p:num)
            ==> (?(a:num).
                     (num_coprime:num#num->bool) ((a:num),(n:num)) /\
                     ~(euler_jacobi_pseudoprime:num->num->bool) (a:num)
                      (n:num)) [26]
            proof
              assume (num_divides:num->num->bool) (p:num) (n:num) [27];
              assume (prime:num->bool) (p:num) [28];
              !(q:num).
                  (p:num) * (q:num) = (n:num)
                  ==> (?(a:num).
                           (num_coprime:num#num->bool)
                           ((a:num),(n:num)) /\
                           ~(euler_jacobi_pseudoprime:num->num->bool)
                            (a:num)
                            (n:num)) [29]
              proof
                let q be num;
                (q:num) = 0
                ==> (p:num) * (q:num) = (n:num)
                ==> (?(a:num).
                         (num_coprime:num#num->bool) ((a:num),(n:num)) /\
                         ~(euler_jacobi_pseudoprime:num->num->bool)
                          (a:num)
                          (n:num)) [30]
                proof
                  assume (q:num) = 0 [31];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [MULT_CLAUSES]),6,17,22,24,28,31;
                ~((q:num) = 0)
                ==> (p:num) * (q:num) = (n:num)
                ==> (?(a:num).
                         (num_coprime:num#num->bool) ((a:num),(n:num)) /\
                         ~(euler_jacobi_pseudoprime:num->num->bool)
                          (a:num)
                          (n:num)) [32]
                proof
                  assume ~((q:num) = 0) [33];
                  (q:num) = 1
                  ==> (p:num) * (q:num) = (n:num)
                  ==> (?(a:num).
                           (num_coprime:num#num->bool)
                           ((a:num),(n:num)) /\
                           ~(euler_jacobi_pseudoprime:num->num->bool)
                            (a:num)
                            (n:num)) [34]
                  proof
                    assume (q:num) = 1 [35];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MULT_CLAUSES]),6,17,22,24,28,33,35;
                  ~((q:num) = 1)
                  ==> (p:num) * (q:num) = (n:num)
                  ==> (?(a:num).
                           (num_coprime:num#num->bool)
                           ((a:num),(n:num)) /\
                           ~(euler_jacobi_pseudoprime:num->num->bool)
                            (a:num)
                            (n:num)) [36]
                  proof
                    assume ~((q:num) = 1) [37];
                    (p:num) * (q:num) = (n:num)
                    ==> (?(a:num).
                             (num_coprime:num#num->bool)
                             ((a:num),(n:num)) /\
                             ~(euler_jacobi_pseudoprime:num->num->bool)
                              (a:num)
                              (n:num)) [38]
                    proof
                      assume (p:num) * (q:num) = (n:num) [39];
                      (num_coprime:num#num->bool) ((p:num),(q:num))
                      ==> (?(a:num).
                               (num_coprime:num#num->bool)
                               ((a:num),(n:num)) /\
                               ~(euler_jacobi_pseudoprime:num->num->bool)
                                (a:num)
                                (n:num)) [40]
                      proof
                        assume (num_coprime:num#num->bool)
                               ((p:num),(q:num)) [41];
                        3 <= (p:num) [42] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [ODD_PRIME;
  PRIME_ODD;
  CARMICHAEL_NUMBER_IMP_ODD;
  ODD_MULT;
  NUM_ODD_CONV (parse_term "ODD 2")]),6,17,22,24,28,33,37,39,41;
                        !(a:num).
                            ~(?(x:num).
                                  ((x:num) EXP 2 == (a:num))
                                  ((num_mod:num->num->num->bool)
                                  (p:num)))
                            ==> (num_coprime:num#num->bool)
                                ((p:num),(a:num))
                            ==> (a:num) < (p:num)
                            ==> (?(a:num).
                                     (num_coprime:num#num->bool)
                                     ((a:num),(n:num)) /\
                                     ~(euler_jacobi_pseudoprime:num->num->bool)
                                      (a:num)
                                      (n:num)) [43]
                        proof
                          let a be num;
                          assume ~(?(x:num).
                                       ((x:num) EXP 2 == (a:num))
                                       ((num_mod:num->num->num->bool)
                                       (p:num))) [44];
                          assume (num_coprime:num#num->bool)
                                 ((p:num),(a:num)) [45];
                          assume (a:num) < (p:num) [46];
                          !(t:num).
                              ((t:num) == (a:num))
                              ((num_mod:num->num->num->bool) (p:num)) /\
                              ((t:num) == 1)
                              ((num_mod:num->num->num->bool) (q:num))
                              ==> (num_coprime:num#num->bool)
                                  ((t:num),(n:num)) /\
                                  ~(euler_jacobi_pseudoprime:num->num->bool)
                                   (t:num)
                                   (n:num) [47]
                          proof
                            let t be num;
                            ((t:num) == 1)
                            ((num_mod:num->num->num->bool) (q:num))
                            ==> ((t:num) == (a:num))
                                ((num_mod:num->num->num->bool) (p:num))
                            ==> (num_coprime:num#num->bool)
                                ((t:num),(n:num)) /\
                                ~(euler_jacobi_pseudoprime:num->num->bool)
                                 (t:num)
                                 (n:num) [48]
                            proof
                              assume ((t:num) == 1)
                                     ((num_mod:num->num->num->bool)
                                     (q:num)) [49];
                              assume ((t:num) == (a:num))
                                     ((num_mod:num->num->num->bool)
                                     (p:num)) [50];
                              (num_coprime:num#num->bool)
                              ((t:num),(p:num)) [51]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [CONG_COPRIME; COPRIME_SYM]),6,17,22,24,28,33,37,39,41,46,45,44,50,49;
                              (jacobi:num#num->int) ((t:num),(q:num)) =
                              (int_of_num:num->int)1 [52]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [JACOBI_CONG; JACOBI_1]),6,17,22,24,28,33,37,39,41,46,45,44,50,49;
                              (num_divides:num->num->bool) (p:num)
                              (t:num)
                              ==> ((num_coprime:num#num->bool)
                                   ((p:num),(a:num)) /\
                                   ((t:num) == (a:num))
                                   ((num_mod:num->num->num->bool)
                                   (p:num)) /\
                                   (T:bool)
                                   ==> (p:num) = 1)
                              ==> ~((int_of_num:num->int)0 ==
                                    (int_pow:int->num->int)
                                    ((int_of_num:num->int)(t:num))
                                    (((n:num) - 1) DIV 2))
                                   ((int_mod:int->int->int->bool)
                                   ((int_of_num:num->int)(q:num))) [53]
                              proof
                                assume (num_divides:num->num->bool)
                                       (p:num)
                                       (t:num) [54];
                              qed
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_1]),6,17,22,24,28,33,37,39,41,46,45,44,50,49,54;
                              ~(num_divides:num->num->bool) (p:num)
                               (t:num)
                              ==> ((num_coprime:num#num->bool)
                                   ((p:num),(a:num)) /\
                                   ((t:num) == (a:num))
                                   ((num_mod:num->num->num->bool)
                                   (p:num)) /\
                                   (F:bool)
                                   ==> (p:num) = 1)
                              ==> ~((if ?(x:num).
                                            ((x:num) EXP 2 == (t:num))
                                            ((num_mod:num->num->num->bool)
                                            (p:num))
                                     then (int_of_num:num->int)1
                                     else (int_neg:int->int)
                                          ((int_of_num:num->int)1)) ==
                                    (int_pow:int->num->int)
                                    ((int_of_num:num->int)(t:num))
                                    (((n:num) - 1) DIV 2))
                                   ((int_mod:int->int->int->bool)
                                   ((int_of_num:num->int)(q:num))) [55]
                              proof
                                assume ~(num_divides:num->num->bool)
                                        (p:num)
                                        (t:num) [56];
                                (?(x:num).
                                     ((x:num) EXP 2 == (t:num))
                                     ((num_mod:num->num->num->bool)
                                     (p:num)))
                                ==> ~((int_of_num:num->int)1 ==
                                      (int_pow:int->num->int)
                                      ((int_of_num:num->int)(t:num))
                                      (((n:num) - 1) DIV 2))
                                     ((int_mod:int->int->int->bool)
                                     ((int_of_num:num->int)(q:num))) [57]
                                proof
                                  assume ?(x:num).
                                             ((x:num) EXP 2 == (t:num))
                                             ((num_mod:num->num->num->bool)
                                             (p:num)) [58];
                                qed
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [CONG_TRANS; CONG_SYM]),6,17,22,24,28,33,37,39,41,46,45,44,50,49,56,58;
                                ~(?(x:num).
                                      ((x:num) EXP 2 == (t:num))
                                      ((num_mod:num->num->num->bool)
                                      (p:num)))
                                ==> ~((int_neg:int->int)
                                      ((int_of_num:num->int)1) ==
                                      (int_pow:int->num->int)
                                      ((int_of_num:num->int)(t:num))
                                      (((n:num) - 1) DIV 2))
                                     ((int_mod:int->int->int->bool)
                                     ((int_of_num:num->int)(q:num))) [59]
                                proof
                                  assume ~(?(x:num).
                                               ((x:num) EXP 2 ==
                                                (t:num))
                                               ((num_mod:num->num->num->bool)
                                               (p:num))) [60];
                                  ~((q:num) = 1 \/ (q:num) = 2) [61]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [CARMICHAEL_NUMBER_IMP_ODD;
  NOT_ODD;
  ODD_MULT;
  NUM_ODD_CONV (parse_term "ODD 2")]),6,17,22,24,28,33,37,39,41,46,45,44,50,49,56,60;
                                  1 <= (q:num) /\ (q:num) <= 2 \/ 2 = 0
                                  ==> (F:bool) [62]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [ARITH_RULE (parse_term "1 <= q /\\ q <= 2 <=> q = 1 \\/ q = 2"); ARITH_EQ]),6,17,22,24,28,33,37,39,41,46,45,44,50,49,56,60,61;
                                  ~(num_divides:num->num->bool) (q:num)
                                   2 [63]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP DIVIDES_LE_STRONG))),6,17,22,24,28,33,37,39,41,46,45,44,50,49,56,60,62;
                                  ~(((t:num) EXP (((n:num) - 1) DIV 2) ==
                                     1)
                                    ((num_mod:num->num->num->bool)
                                    (q:num))
                                    ==> (num_divides:num->num->bool)
                                        (q:num)
                                        2) [64]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CONG_EXP_1]),6,17,22,24,28,33,37,39,41,46,45,44,50,49,56,60,63;
                                  ~(((int_pow:int->num->int)
                                     ((int_of_num:num->int)(t:num))
                                     (((n:num) - 1) DIV 2) ==
                                     (int_of_num:num->int)1)
                                    ((int_mod:int->int->int->bool)
                                    ((int_of_num:num->int)(q:num)))
                                    ==> (int_divides:int->int->bool)
                                        ((int_of_num:num->int)(q:num))
                                        ((int_of_num:num->int)2)) [65]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM num_congruent; GSYM num_divides; INT_OF_NUM_POW]),6,17,22,24,28,33,37,39,41,46,45,44,50,49,56,60,64;
                                  (((int_pow:int->num->int)
                                    ((int_of_num:num->int)(t:num))
                                    (((n:num) - 1) DIV 2) ==
                                    (int_of_num:num->int)1)
                                   ((int_mod:int->int->int->bool)
                                   ((int_of_num:num->int)(q:num)))
                                   ==> (int_divides:int->int->bool)
                                       ((int_of_num:num->int)(q:num))
                                       ((int_sub:int->int->int)
                                        ((int_of_num:num->int)1)
                                       ((int_neg:int->int)
                                       ((int_of_num:num->int)1))))
                                  ==> (F:bool) [66]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC INT_REDUCE_CONV),6,17,22,24,28,33,37,39,41,46,45,44,50,49,56,60,65;
                                  ~((int_neg:int->int)
                                    ((int_of_num:num->int)1) ==
                                    (int_pow:int->num->int)
                                    ((int_of_num:num->int)(t:num))
                                    (((n:num) - 1) DIV 2))
                                   ((int_mod:int->int->int->bool)
                                   ((int_of_num:num->int)(q:num))) [67]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP
        (INTEGER_RULE
           (parse_term
              "(--a == y) (mod q) ==> (y == a) (mod q) ==> q divides (a - --a)"))))),6,17,22,24,28,33,37,39,41,46,45,44,50,49,56,60,66;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),6,17,22,24,28,33,37,39,41,46,45,44,50,49,56,60,67;
                                ~((if ?(x:num).
                                          ((x:num) EXP 2 == (t:num))
                                          ((num_mod:num->num->num->bool)
                                          (p:num))
                                   then (int_of_num:num->int)1
                                   else (int_neg:int->int)
                                        ((int_of_num:num->int)1)) ==
                                  (int_pow:int->num->int)
                                  ((int_of_num:num->int)(t:num))
                                  (((n:num) - 1) DIV 2))
                                 ((int_mod:int->int->int->bool)
                                 ((int_of_num:num->int)(q:num))) [68]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),6,17,22,24,28,33,37,39,41,46,45,44,50,49,56,57,59;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),6,17,22,24,28,33,37,39,41,46,45,44,50,49,56,68;
                              ((num_coprime:num#num->bool)
                               ((p:num),(a:num)) /\
                               ((t:num) == (a:num))
                               ((num_mod:num->num->num->bool) (p:num)) /\
                               (num_divides:num->num->bool) (p:num)
                               (t:num)
                               ==> (p:num) = 1)
                              ==> ~((if (num_divides:num->num->bool)
                                        (p:num)
                                        (t:num)
                                     then (int_of_num:num->int)0
                                     else if ?(x:num).
                                                 ((x:num) EXP 2 ==
                                                  (t:num))
                                                 ((num_mod:num->num->num->bool)
                                                 (p:num))
                                          then (int_of_num:num->int)1
                                          else (int_neg:int->int)
                                               ((int_of_num:num->int)1)) ==
                                    (int_pow:int->num->int)
                                    ((int_of_num:num->int)(t:num))
                                    (((n:num) - 1) DIV 2))
                                   ((int_mod:int->int->int->bool)
                                   ((int_of_num:num->int)(q:num))) [69]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),6,17,22,24,28,33,37,39,41,46,45,44,50,49,53,55;
                              ~((if (num_divides:num->num->bool)
                                    (p:num)
                                    (t:num)
                                 then (int_of_num:num->int)0
                                 else if ?(x:num).
                                             ((x:num) EXP 2 == (t:num))
                                             ((num_mod:num->num->num->bool)
                                             (p:num))
                                      then (int_of_num:num->int)1
                                      else (int_neg:int->int)
                                           ((int_of_num:num->int)1)) ==
                                (int_pow:int->num->int)
                                ((int_of_num:num->int)(t:num))
                                (((n:num) - 1) DIV 2))
                               ((int_mod:int->int->int->bool)
                               ((int_of_num:num->int)(q:num))) [70]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (NUMBER_RULE
     (parse_term
        "coprime(p:num,a) /\\ (t == a) (mod p) /\\ p divides t ==> p = 1"))),6,17,22,24,28,33,37,39,41,46,45,44,50,49,69;
                              ((jacobi:num#num->int) ((t:num),(p:num)) ==
                               (int_pow:int->num->int)
                               ((int_of_num:num->int)(t:num))
                               (((p:num) * (q:num) - 1) DIV 2))
                              ((int_mod:int->int->int->bool)
                              ((int_of_num:num->int)(q:num)))
                              ==> (F:bool) [71]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [JACOBI_PRIME]),6,17,22,24,28,33,37,39,41,46,45,44,50,49,70;
                              ~((jacobi:num#num->int) ((t:num),(p:num)) ==
                                (int_pow:int->num->int)
                                ((int_of_num:num->int)(t:num))
                                (((p:num) * (q:num) - 1) DIV 2))
                               ((int_mod:int->int->int->bool)
                               ((int_mul:int->int->int)
                                ((int_of_num:num->int)(p:num))
                               ((int_of_num:num->int)(q:num)))) [72]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP
        (INTEGER_RULE
           (parse_term "(x:int == y) (mod (p * q)) ==> (x == y) (mod q)"))))),6,17,22,24,28,33,37,39,41,46,45,44,50,49,71;
                              ~((int_mul:int->int->int)
                                ((jacobi:num#num->int)
                                ((t:num),(p:num)))
                                ((int_of_num:num->int)1) ==
                                (int_pow:int->num->int)
                                ((int_of_num:num->int)(t:num))
                                (((p:num) * (q:num) - 1) DIV 2))
                               ((int_mod:int->int->int->bool)
                               ((int_of_num:num->int)((p:num) *
                                                      (q:num)))) [73]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM INT_OF_NUM_MUL; INT_MUL_RID]),6,17,22,24,28,33,37,39,41,46,45,44,50,49,72;
                              ~((int_mul:int->int->int)
                                ((jacobi:num#num->int)
                                ((t:num),(p:num)))
                                ((jacobi:num#num->int)
                                ((t:num),(q:num))) ==
                                (int_pow:int->num->int)
                                ((int_of_num:num->int)(t:num))
                                (((p:num) * (q:num) - 1) DIV 2))
                               ((int_mod:int->int->int->bool)
                               ((int_of_num:num->int)((p:num) *
                                                      (q:num)))) [74]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "jacobi(t,q) = &1") SUBST1_TAC),6,17,22,24,28,33,37,39,41,46,45,44,50,49,52,73;
                              ((jacobi:num#num->int)
                               ((t:num),(p:num) * (q:num)) ==
                               (int_pow:int->num->int)
                               ((int_of_num:num->int)(t:num))
                               (((p:num) * (q:num) - 1) DIV 2))
                              ((int_mod:int->int->int->bool)
                              ((int_of_num:num->int)((p:num) * (q:num))))
                              ==> (F:bool) [75]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [JACOBI_RMUL]),6,17,22,24,28,33,37,39,41,46,45,44,50,49,74;
                              ((jacobi:num#num->int) ((t:num),(n:num)) ==
                               (int_pow:int->num->int)
                               ((int_of_num:num->int)(t:num))
                               (((n:num) - 1) DIV 2))
                              ((int_mod:int->int->int->bool)
                              ((int_of_num:num->int)(n:num)))
                              ==> (F:bool) [76]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "n"),6,17,22,24,28,33,37,39,41,46,45,44,50,49,75;
                              ~((ODD:num->bool) (n:num) /\
                                (num_coprime:num#num->bool)
                                ((t:num),(n:num)) /\
                                ((jacobi:num#num->int)
                                 ((t:num),(n:num)) ==
                                 (int_pow:int->num->int)
                                 ((int_of_num:num->int)(t:num))
                                 (((n:num) - 1) DIV 2))
                                ((int_mod:int->int->int->bool)
                                ((int_of_num:num->int)(n:num)))) [77]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) ((o) MP_TAC last) CONJUNCTS)),6,17,22,24,28,33,37,39,41,46,45,44,50,49,76;
                              ~(euler_jacobi_pseudoprime:num->num->bool)
                               (t:num)
                               (n:num) [78]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [euler_jacobi_pseudoprime]),6,17,22,24,28,33,37,39,41,46,45,44,50,49,77;
                              (num_coprime:num#num->bool)
                              ((t:num),(p:num)) /\
                              ~(euler_jacobi_pseudoprime:num->num->bool)
                               (t:num)
                               (n:num) [79]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,17,22,24,28,33,37,39,41,46,45,44,50,49,51,78;
                              ((num_coprime:num#num->bool)
                               ((t:num),(p:num)) /\
                               (num_coprime:num#num->bool)
                               ((t:num),(q:num))) /\
                              ~(euler_jacobi_pseudoprime:num->num->bool)
                               (t:num)
                               ((p:num) * (q:num)) [80]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [NUMBER_RULE (parse_term "(t == 1) (mod q) ==> coprime(t,q)")]),6,17,22,24,28,33,37,39,41,46,45,44,50,49,79;
                              (num_coprime:num#num->bool)
                              ((t:num),(p:num) * (q:num)) /\
                              ~(euler_jacobi_pseudoprime:num->num->bool)
                               (t:num)
                               ((p:num) * (q:num)) [81]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COPRIME_RMUL]),6,17,22,24,28,33,37,39,41,46,45,44,50,49,80;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "n"),6,17,22,24,28,33,37,39,41,46,45,44,50,49,81;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,17,22,24,28,33,37,39,41,46,45,44,48;
                          !(a':num).
                              ((a':num) == (a:num))
                              ((num_mod:num->num->num->bool) (p:num)) /\
                              ((a':num) == 1)
                              ((num_mod:num->num->num->bool) (q:num))
                              ==> (num_coprime:num#num->bool)
                                  ((a':num),(n:num)) /\
                                  ~(euler_jacobi_pseudoprime:num->num->bool)
                                   (a':num)
                                   (n:num) [82]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "t:num")),6,17,22,24,28,33,37,39,41,46,45,44,47;
                          (?(x:num).
                               ((x:num) == (a:num))
                               ((num_mod:num->num->num->bool) (p:num)) /\
                               ((x:num) == 1)
                               ((num_mod:num->num->num->bool) (q:num)))
                          ==> (?(a:num).
                                   (num_coprime:num#num->bool)
                                   ((a:num),(n:num)) /\
                                   ~(euler_jacobi_pseudoprime:num->num->bool)
                                    (a:num)
                                    (n:num)) [83]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),6,17,22,24,28,33,37,39,41,46,45,44,82;
                          ((num_coprime:num#num->bool)
                           ((p:num),(q:num))
                           ==> (?(x:num).
                                    ((x:num) == (a:num))
                                    ((num_mod:num->num->num->bool)
                                    (p:num)) /\
                                    ((x:num) == 1)
                                    ((num_mod:num->num->num->bool)
                                    (q:num))))
                          ==> (?(a:num).
                                   (num_coprime:num#num->bool)
                                   ((a:num),(n:num)) /\
                                   ~(euler_jacobi_pseudoprime:num->num->bool)
                                    (a:num)
                                    (n:num)) [84]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,17,22,24,28,33,37,39,41,46,45,44,83;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "p:num";
     parse_term "q:num";
     parse_term "a:num";
     parse_term "1"] CHINESE_REMAINDER_USUAL)),6,17,22,24,28,33,37,39,41,46,45,44,84;
                        (?(a:num).
                             (a:num) < (p:num) /\
                             (num_coprime:num#num->bool)
                             ((p:num),(a:num)) /\
                             ~(?(x:num).
                                   ((x:num) EXP 2 == (a:num))
                                   ((num_mod:num->num->num->bool)
                                   (p:num))))
                        ==> (?(a:num).
                                 (num_coprime:num#num->bool)
                                 ((a:num),(n:num)) /\
                                 ~(euler_jacobi_pseudoprime:num->num->bool)
                                  (a:num)
                                  (n:num)) [85]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "a:num") STRIP_ASSUME_TAC)),6,17,22,24,28,33,37,39,41,43;
                        (3 <= (p:num)
                         ==> (?(a:num).
                                  (a:num) < (p:num) /\
                                  (num_coprime:num#num->bool)
                                  ((p:num),(a:num)) /\
                                  ~(?(x:num).
                                        ((x:num) EXP 2 == (a:num))
                                        ((num_mod:num->num->num->bool)
                                        (p:num)))))
                        ==> (?(a:num).
                                 (num_coprime:num#num->bool)
                                 ((a:num),(n:num)) /\
                                 ~(euler_jacobi_pseudoprime:num->num->bool)
                                  (a:num)
                                  (n:num)) [86]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),6,17,22,24,28,33,37,39,41,42,85;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (snd (EQ_IMP_RULE (SPEC (parse_term "p:num") QUADRATIC_NONRESIDUE_EXISTS)))),6,17,22,24,28,33,37,39,41,86;
                      ((p:num) * (q:num) = (n:num)
                       ==> (num_coprime:num#num->bool)
                           ((p:num),(q:num)))
                      ==> (?(a:num).
                               (num_coprime:num#num->bool)
                               ((a:num),(n:num)) /\
                               ~(euler_jacobi_pseudoprime:num->num->bool)
                                (a:num)
                                (n:num)) [87]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,17,22,24,28,33,37,39,40;
                      (!(a:num) (b:num).
                           (a:num) * (b:num) = (n:num)
                           ==> (num_coprime:num#num->bool)
                               ((a:num),(b:num)))
                      ==> (?(a:num).
                               (num_coprime:num#num->bool)
                               ((a:num),(n:num)) /\
                               ~(euler_jacobi_pseudoprime:num->num->bool)
                                (a:num)
                                (n:num)) [88]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPECL [parse_term "p:num"; parse_term "q:num"]))),6,17,22,24,28,33,37,39,87;
                      (squarefree:num->bool) (n:num)
                      ==> (?(a:num).
                               (num_coprime:num#num->bool)
                               ((a:num),(n:num)) /\
                               ~(euler_jacobi_pseudoprime:num->num->bool)
                                (a:num)
                                (n:num)) [89]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SQUAREFREE_COPRIME]),6,17,22,24,28,33,37,39,88;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP CARMICHAEL_NUMBER_IMP_SQUAREFREE))),6,17,22,24,28,33,37,39,89;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),6,17,22,24,28,33,37,38;
                  (p:num) * (q:num) = (n:num)
                  ==> (?(a:num).
                           (num_coprime:num#num->bool)
                           ((a:num),(n:num)) /\
                           ~(euler_jacobi_pseudoprime:num->num->bool)
                            (a:num)
                            (n:num)) [90]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "q = 1")),6,17,22,24,28,33,34,36;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES]),6,17,22,24,28,33,90;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "q = 0")),6,17,22,24,28,30,32;
              (?(x:num). (n:num) = (p:num) * (x:num))
              ==> (?(a:num).
                       (num_coprime:num#num->bool) ((a:num),(n:num)) /\
                       ~(euler_jacobi_pseudoprime:num->num->bool)
                        (a:num)
                        (n:num)) [91]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "q:num") ((o) MP_TAC SYM))),6,17,22,24,28,29;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [divides]))),6,17,22,24,28,27,91;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),6,17,22,24,26;
          (~((n:num) = 1)
           ==> (?(p:num).
                    (prime:num->bool) (p:num) /\
                    (num_divides:num->num->bool) (p:num) (n:num)))
          ==> (?(a:num).
                   (num_coprime:num#num->bool) ((a:num),(n:num)) /\
                   ~(euler_jacobi_pseudoprime:num->num->bool) (a:num)
                    (n:num)) [92]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LEFT_IMP_EXISTS_THM]),6,17,22,24,25;
          ?(a:num).
              (num_coprime:num#num->bool) ((a:num),(n:num)) /\
              ~(euler_jacobi_pseudoprime:num->num->bool) (a:num)
               (n:num) [93]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "n:num") PRIME_FACTOR)),6,17,22,24,92;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ALL_TAC),6,17,22,24,93;
        ~(carmichael_number:num->bool) (n:num)
        ==> (?(a:num).
                 (num_coprime:num#num->bool) ((a:num),(n:num)) /\
                 ~(euler_jacobi_pseudoprime:num->num->bool) (a:num)
                  (n:num)) [94]
        proof
          assume ~(carmichael_number:num->bool) (n:num) [95];
          ~(!(a:num).
                (num_coprime:num#num->bool) ((a:num),(n:num))
                ==> (fermat_pseudoprime:num->num->bool) (a:num) (n:num))
          ==> (?(a:num).
                   (num_coprime:num#num->bool) ((a:num),(n:num)) /\
                   ~(euler_jacobi_pseudoprime:num->num->bool) (a:num)
                    (n:num)) [96]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC [EULER_JACOBI_IMP_FERMAT_PSEUDOPRIME]),6,17,22;
          ~(2 <= (n:num) /\
            ~(prime:num->bool) (n:num) /\
            (!(a:num).
                 (num_coprime:num#num->bool) ((a:num),(n:num))
                 ==> (fermat_pseudoprime:num->num->bool) (a:num)
                     (n:num)))
          ==> (?(a:num).
                   (num_coprime:num#num->bool) ((a:num),(n:num)) /\
                   ~(euler_jacobi_pseudoprime:num->num->bool) (a:num)
                    (n:num)) [97]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [ARITH_RULE (parse_term "2 <= n <=> ~(n = 0) /\\ ~(n = 1)")]),6,17,22,96;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [carmichael_number]))),6,17,22,95,97;
        ?(a:num).
            (num_coprime:num#num->bool) ((a:num),(n:num)) /\
            ~(euler_jacobi_pseudoprime:num->num->bool) (a:num) (n:num) [98]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "carmichael_number n")),6,17,22,23,94;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),6,17,22,98;
      ?(a:num).
          (num_coprime:num#num->bool) ((a:num),(n:num)) /\
          ~(euler_jacobi_pseudoprime:num->num->bool) (a:num) (n:num) [99]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "n = 0")),6,17,18,21;
      ~(!(a:num).
            (num_coprime:num#num->bool) ((a:num),(n:num))
            ==> (euler_jacobi_pseudoprime:num->num->bool) (a:num)
                (n:num)) [100]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NOT_FORALL_THM; NOT_IMP]),6,17,99;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),6,17,100;
    (!(a:num).
         (num_coprime:num#num->bool) ((a:num),(n:num))
         ==> (euler_jacobi_pseudoprime:num->num->bool) (a:num) (n:num)) =
    ((n:num) = 1 \/
     (ODD:num->bool) (n:num) /\ (prime:num->bool) (n:num)) [101]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "prime n")),6,7,16;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),6,101;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 1")),2,5;
|miz}));;

let EULER_JACOBI_PSEUDOPRIME_BOUND_PHI_ALT = Miz3_inline.prove
 (`!n. ~(n = 1) /\ ~prime n
        ==> 2 * CARD {a | a < n /\ euler_jacobi_pseudoprime a n} <= phi n`,
  ("@binding:Examples/pseudoprime.ml:761:4:EULER_JACOBI_PSEUDOPRIME_BOUND_PHI_ALT:0", {miz|!(n:num).
    ~((n:num) = 1) /\ ~(prime:num->bool) (n:num)
    ==> 2 *
        (CARD:(num->bool)->num)
        {(a:num) | (a:num) < (n:num) /\
                   (euler_jacobi_pseudoprime:num->num->bool) (a:num)
                   (n:num)} <=
        (phi:num->num) (n:num) [1]
proof
  let n be num;
  (n:num) = 0
  ==> ~((n:num) = 1) /\ ~(prime:num->bool) (n:num)
  ==> 2 *
      (CARD:(num->bool)->num)
      {(a:num) | (a:num) < (n:num) /\
                 (euler_jacobi_pseudoprime:num->num->bool) (a:num)
                 (n:num)} <=
      (phi:num->num) (n:num) [2]
  proof
    assume (n:num) = 0 [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [LT; EMPTY_GSPEC; CARD_CLAUSES; MULT_CLAUSES; LE_0]),3;
  ~((n:num) = 0)
  ==> ~((n:num) = 1) /\ ~(prime:num->bool) (n:num)
  ==> 2 *
      (CARD:(num->bool)->num)
      {(a:num) | (a:num) < (n:num) /\
                 (euler_jacobi_pseudoprime:num->num->bool) (a:num)
                 (n:num)} <=
      (phi:num->num) (n:num) [4]
  proof
    assume ~((n:num) = 0) [5];
    ~(prime:num->bool) (n:num)
    ==> ~((n:num) = 1)
    ==> 2 *
        (CARD:(num->bool)->num)
        {(a:num) | (a:num) < (n:num) /\
                   (euler_jacobi_pseudoprime:num->num->bool) (a:num)
                   (n:num)} <=
        (phi:num->num) (n:num) [6]
    proof
      assume ~(prime:num->bool) (n:num) [7];
      assume ~((n:num) = 1) [8];
      !(b:num).
          ~(euler_jacobi_pseudoprime:num->num->bool) (b:num) (n:num)
          ==> (num_coprime:num#num->bool) ((b:num),(n:num))
          ==> 2 *
              (CARD:(num->bool)->num)
              {(a:num) | (a:num) < (n:num) /\
                         (euler_jacobi_pseudoprime:num->num->bool)
                         (a:num)
                         (n:num)} <=
              (phi:num->num) (n:num) [9]
      proof
        let b be num;
        assume ~(euler_jacobi_pseudoprime:num->num->bool) (b:num)
                (n:num) [10];
        assume (num_coprime:num#num->bool) ((b:num),(n:num)) [11];
        {(a:num) | (num_coprime:num#num->bool) ((a:num),(n:num)) /\
                   (a:num) < (n:num)} SUBSET
        {(i:num) | (i:num) < (n:num)} [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (SET_TAC []),5,8,7,11,10;
        (FINITE:(num->bool)->bool) {(i:num) | (i:num) < (n:num)} /\
        {(a:num) | (num_coprime:num#num->bool) ((a:num),(n:num)) /\
                   (a:num) < (n:num)} SUBSET
        {(i:num) | (i:num) < (n:num)} [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [FINITE_NUMSEG_LT]),5,8,7,11,10,12;
        ?(t:num->bool).
            (FINITE:(num->bool)->bool) (t:num->bool) /\
            {(a:num) | (num_coprime:num#num->bool) ((a:num),(n:num)) /\
                       (a:num) < (n:num)} SUBSET
            (t:num->bool) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "{i:num | i < n}")),5,8,7,11,10,13;
        (FINITE:(num->bool)->bool)
        {(a:num) | (num_coprime:num#num->bool) ((a:num),(n:num)) /\
                   (a:num) < (n:num)} [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),5,8,7,11,10,14;
        !(x:num).
            (x:num) < (n:num) /\
            (euler_jacobi_pseudoprime:num->num->bool) (x:num) (n:num)
            ==> (num_coprime:num#num->bool) ((x:num),(n:num)) /\
                (x:num) < (n:num) [16]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [EULER_JACOBI_PSEUDOPRIME_IMP_COPRIME; LT]),5,8,7,11,10;
        !(a:num).
            (a:num) < (n:num) /\
            (euler_jacobi_pseudoprime:num->num->bool) (a:num) (n:num)
            ==> ((num_coprime:num#num->bool)
                 (((a:num) * (b:num)) MOD (n:num),(n:num)) /\
                 ((a:num) * (b:num)) MOD (n:num) < (n:num)) /\
                ~(((a:num) * (b:num)) MOD (n:num) < (n:num) /\
                  (euler_jacobi_pseudoprime:num->num->bool)
                  (((a:num) * (b:num)) MOD (n:num))
                  (n:num)) [17]
        proof
          let a be num;
          (euler_jacobi_pseudoprime:num->num->bool) (a:num) (n:num)
          ==> (a:num) < (n:num)
          ==> ((num_coprime:num#num->bool)
               (((a:num) * (b:num)) MOD (n:num),(n:num)) /\
               ((a:num) * (b:num)) MOD (n:num) < (n:num)) /\
              ~(((a:num) * (b:num)) MOD (n:num) < (n:num) /\
                (euler_jacobi_pseudoprime:num->num->bool)
                (((a:num) * (b:num)) MOD (n:num))
                (n:num)) [18]
          proof
            assume (euler_jacobi_pseudoprime:num->num->bool) (a:num)
                   (n:num) [19];
            assume (a:num) < (n:num) [20];
            (num_coprime:num#num->bool) ((a:num),(n:num))
            ==> ((num_coprime:num#num->bool) ((a:num),(n:num)) /\
                 ((a:num) * (b:num)) MOD (n:num) < (n:num)) /\
                ~(((a:num) * (b:num)) MOD (n:num) < (n:num) /\
                  (ODD:num->bool) (n:num) /\
                  (num_coprime:num#num->bool) ((a:num),(n:num)) /\
                  ((jacobi:num#num->int)
                   (((a:num) * (b:num)) MOD (n:num),(n:num)) ==
                   (int_pow:int->num->int)
                   ((int_of_num:num->int)(((a:num) * (b:num)) MOD
                                          (n:num)))
                   (((n:num) - 1) DIV 2))
                  ((int_mod:int->int->int->bool)
                  ((int_of_num:num->int)(n:num)))) [21]
            proof
              assume (num_coprime:num#num->bool) ((a:num),(n:num)) [22];
              (num_coprime:num#num->bool) ((a:num),(n:num))
              ==> (ODD:num->bool) (n:num) /\
                  (num_coprime:num#num->bool) ((a:num),(n:num)) /\
                  ((jacobi:num#num->int) ((a:num),(n:num)) ==
                   (int_pow:int->num->int)
                   ((int_of_num:num->int)(a:num))
                   (((n:num) - 1) DIV 2))
                  ((int_mod:int->int->int->bool)
                  ((int_of_num:num->int)(n:num)))
              ==> (a:num) < (n:num)
              ==> ~((ODD:num->bool) (n:num) /\
                    (num_coprime:num#num->bool) ((b:num),(n:num)) /\
                    ((jacobi:num#num->int) ((b:num),(n:num)) ==
                     (int_pow:int->num->int)
                     ((int_of_num:num->int)(b:num))
                     (((n:num) - 1) DIV 2))
                    ((int_mod:int->int->int->bool)
                    ((int_of_num:num->int)(n:num))))
              ==> (((jacobi:num#num->int) ((a:num),(n:num)) ==
                    (int_pow:int->num->int)
                    ((int_of_num:num->int)(a:num))
                    (((n:num) - 1) DIV 2))
                   ((int_mod:int->int->int->bool)
                   ((int_of_num:num->int)(n:num))) /\
                   (int_coprime:int#int->bool)
                   ((int_pow:int->num->int)
                    ((int_of_num:num->int)(a:num))
                    (((n:num) - 1) DIV 2),
                    (int_of_num:num->int)(n:num))
                   ==> ((jacobi:num#num->int) ((b:num),(n:num)) ==
                        (int_pow:int->num->int)
                        ((int_of_num:num->int)(b:num))
                        (((n:num) - 1) DIV 2))
                       ((int_mod:int->int->int->bool)
                       ((int_of_num:num->int)(n:num))))
              ==> (F:bool) [23]
              proof
                assume (num_coprime:num#num->bool) ((a:num),(n:num)) [24];
                assume (ODD:num->bool) (n:num) /\
                       (num_coprime:num#num->bool) ((a:num),(n:num)) /\
                       ((jacobi:num#num->int) ((a:num),(n:num)) ==
                        (int_pow:int->num->int)
                        ((int_of_num:num->int)(a:num))
                        (((n:num) - 1) DIV 2))
                       ((int_mod:int->int->int->bool)
                       ((int_of_num:num->int)(n:num))) [25];
                assume (a:num) < (n:num) [26];
                assume ~((ODD:num->bool) (n:num) /\
                         (num_coprime:num#num->bool) ((b:num),(n:num)) /\
                         ((jacobi:num#num->int) ((b:num),(n:num)) ==
                          (int_pow:int->num->int)
                          ((int_of_num:num->int)(b:num))
                          (((n:num) - 1) DIV 2))
                         ((int_mod:int->int->int->bool)
                         ((int_of_num:num->int)(n:num)))) [27];
                ~((jacobi:num#num->int) ((b:num),(n:num)) ==
                  (int_pow:int->num->int)
                  ((int_of_num:num->int)(b:num))
                  (((n:num) - 1) DIV 2))
                 ((int_mod:int->int->int->bool)
                 ((int_of_num:num->int)(n:num))) [28]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,8,7,11,27,26,25,24;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [INT_COPRIME_LPOW; GSYM num_coprime]),5,8,7,11,27,26,25,24,28;
              (((jacobi:num#num->int) ((a:num),(n:num)) ==
                (int_pow:int->num->int) ((int_of_num:num->int)(a:num))
                (((n:num) - 1) DIV 2))
               ((int_mod:int->int->int->bool)
               ((int_of_num:num->int)(n:num))) /\
               (int_coprime:int#int->bool)
               ((int_pow:int->num->int) ((int_of_num:num->int)(a:num))
                (((n:num) - 1) DIV 2),
                (int_of_num:num->int)(n:num))
               ==> ((jacobi:num#num->int) ((b:num),(n:num)) ==
                    (int_pow:int->num->int)
                    ((int_of_num:num->int)(b:num))
                    (((n:num) - 1) DIV 2))
                   ((int_mod:int->int->int->bool)
                   ((int_of_num:num->int)(n:num))))
              ==> (F:bool) [29]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [euler_jacobi_pseudoprime])),5,8,7,11,10,20,19,22,23;
              ~((int_mul:int->int->int)
                ((jacobi:num#num->int) ((a:num),(n:num)))
                ((jacobi:num#num->int) ((b:num),(n:num))) ==
                (int_mul:int->int->int)
                ((int_pow:int->num->int) ((int_of_num:num->int)(a:num))
                (((n:num) - 1) DIV 2))
                ((int_pow:int->num->int) ((int_of_num:num->int)(b:num))
                (((n:num) - 1) DIV 2)))
               ((int_mod:int->int->int->bool)
               ((int_of_num:num->int)(n:num))) [30]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP
        (INTEGER_RULE
           (parse_term
              "(x * y:int == a * b) (mod n)\n    ==> (x == a) (mod n) /\\ coprime(a,n) ==> (y == b) (mod n)"))))),5,8,7,11,10,20,19,22,29;
              ~((int_mul:int->int->int)
                ((jacobi:num#num->int) ((a:num),(n:num)))
                ((jacobi:num#num->int) ((b:num),(n:num))) rem
                (int_of_num:num->int)(n:num) =
                (int_pow:int->num->int)
                ((int_of_num:num->int)((a:num) * (b:num)))
                (((n:num) - 1) DIV 2) rem
                (int_of_num:num->int)(n:num)) [31]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INT_REM_EQ; GSYM INT_OF_NUM_MUL; INT_POW_MUL]),5,8,7,11,10,20,19,22,30;
              ~((int_mul:int->int->int)
                ((jacobi:num#num->int) ((a:num),(n:num)))
                ((jacobi:num#num->int) ((b:num),(n:num))) ==
                (int_pow:int->num->int)
                ((int_of_num:num->int)((a:num) * (b:num)) rem
                 (int_of_num:num->int)(n:num))
                (((n:num) - 1) DIV 2))
               ((int_mod:int->int->int->bool)
               ((int_of_num:num->int)(n:num))) [32]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM INT_REM_EQ; INT_POW_REM]),5,8,7,11,10,20,19,22,31;
              ((jacobi:num#num->int)
               (((a:num) * (b:num)) MOD (n:num),(n:num)) ==
               (int_pow:int->num->int)
               ((int_of_num:num->int)(((a:num) * (b:num)) MOD (n:num)))
               (((n:num) - 1) DIV 2))
              ((int_mod:int->int->int->bool)
              ((int_of_num:num->int)(n:num)))
              ==> (F:bool) [33]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [JACOBI_MOD; GSYM INT_OF_NUM_REM; JACOBI_LMUL]),5,8,7,11,10,20,19,22,32;
              ~((ODD:num->bool) (n:num) /\
                ((jacobi:num#num->int)
                 (((a:num) * (b:num)) MOD (n:num),(n:num)) ==
                 (int_pow:int->num->int)
                 ((int_of_num:num->int)(((a:num) * (b:num)) MOD
                                        (n:num)))
                 (((n:num) - 1) DIV 2))
                ((int_mod:int->int->int->bool)
                ((int_of_num:num->int)(n:num)))) [34]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC CONJUNCT2)),5,8,7,11,10,20,19,22,33;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MOD_LT_EQ]),5,8,7,11,10,20,19,22,34;
            (num_coprime:num#num->bool) ((a:num),(n:num))
            ==> ((num_coprime:num#num->bool)
                 (((a:num) * (b:num)) MOD (n:num),(n:num)) /\
                 ((a:num) * (b:num)) MOD (n:num) < (n:num)) /\
                ~(((a:num) * (b:num)) MOD (n:num) < (n:num) /\
                  (euler_jacobi_pseudoprime:num->num->bool)
                  (((a:num) * (b:num)) MOD (n:num))
                  (n:num)) [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [euler_jacobi_pseudoprime; COPRIME_LMOD; COPRIME_LMUL]),5,8,7,11,10,20,19,21;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP EULER_JACOBI_PSEUDOPRIME_IMP_COPRIME))),5,8,7,11,10,20,19,35;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),5,8,7,11,10,18;
        !(x:num).
            (x:num) < (n:num) /\
            (euler_jacobi_pseudoprime:num->num->bool) (x:num) (n:num)
            ==> ((num_coprime:num#num->bool)
                 (((x:num) * (b:num)) MOD (n:num),(n:num)) /\
                 ((x:num) * (b:num)) MOD (n:num) < (n:num)) /\
                ~(((x:num) * (b:num)) MOD (n:num) < (n:num) /\
                  (euler_jacobi_pseudoprime:num->num->bool)
                  (((x:num) * (b:num)) MOD (n:num))
                  (n:num)) [36]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "a:num")),5,8,7,11,10,17;
        !(x:num) (y:num).
            ((x:num) * (b:num) == (y:num) * (b:num))
            ((num_mod:num->num->num->bool) (n:num))
            ==> (euler_jacobi_pseudoprime:num->num->bool) (y:num)
                (n:num)
            ==> (y:num) < (n:num)
            ==> (euler_jacobi_pseudoprime:num->num->bool) (x:num)
                (n:num)
            ==> (x:num) < (n:num)
            ==> (x:num) = (y:num) [37]
        proof
          let x y be num;
          assume ((x:num) * (b:num) == (y:num) * (b:num))
                 ((num_mod:num->num->num->bool) (n:num)) [38];
          assume (euler_jacobi_pseudoprime:num->num->bool) (y:num)
                 (n:num) [39];
          assume (y:num) < (n:num) [40];
          assume (euler_jacobi_pseudoprime:num->num->bool) (x:num)
                 (n:num) [41];
          assume (x:num) < (n:num) [42];
          (x:num) < (n:num) /\
          (y:num) < (n:num) /\
          ((x:num) == (y:num)) ((num_mod:num->num->num->bool) (n:num)) [43]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [CONG_MULT_RCANCEL]),5,8,7,11,10,42,41,40,39,38;
          ?(n:num).
              (x:num) < (n:num) /\
              (y:num) < (n:num) /\
              ((x:num) == (y:num))
              ((num_mod:num->num->num->bool) (n:num)) [44]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "n:num")),5,8,7,11,10,42,41,40,39,38,43;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONG_IMP_EQ),5,8,7,11,10,42,41,40,39,38,44;
        !(x:num) (y:num).
            ((x:num) < (n:num) /\
             (euler_jacobi_pseudoprime:num->num->bool) (x:num) (n:num)) /\
            ((y:num) < (n:num) /\
             (euler_jacobi_pseudoprime:num->num->bool) (y:num) (n:num)) /\
            ((x:num) * (b:num) == (y:num) * (b:num))
            ((num_mod:num->num->num->bool) (n:num))
            ==> (x:num) = (y:num) [45]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),5,8,7,11,10,37;
        !(x:num) (y:num).
            ((x:num) < (n:num) /\
             (euler_jacobi_pseudoprime:num->num->bool) (x:num) (n:num)) /\
            ((y:num) < (n:num) /\
             (euler_jacobi_pseudoprime:num->num->bool) (y:num) (n:num)) /\
            ((x:num) * (b:num)) MOD (n:num) =
            ((y:num) * (b:num)) MOD (n:num)
            ==> (x:num) = (y:num) [46]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM CONG]),5,8,7,11,10,45;
        (FINITE:(num->bool)->bool)
        {(a:num) | (num_coprime:num#num->bool) ((a:num),(n:num)) /\
                   (a:num) < (n:num)} /\
        (!(x:num).
             (x:num) < (n:num) /\
             (euler_jacobi_pseudoprime:num->num->bool) (x:num) (n:num)
             ==> (num_coprime:num#num->bool) ((x:num),(n:num)) /\
                 (x:num) < (n:num)) /\
        (!(x:num).
             (x:num) < (n:num) /\
             (euler_jacobi_pseudoprime:num->num->bool) (x:num) (n:num)
             ==> ((num_coprime:num#num->bool)
                  (((x:num) * (b:num)) MOD (n:num),(n:num)) /\
                  ((x:num) * (b:num)) MOD (n:num) < (n:num)) /\
                 ~(((x:num) * (b:num)) MOD (n:num) < (n:num) /\
                   (euler_jacobi_pseudoprime:num->num->bool)
                   (((x:num) * (b:num)) MOD (n:num))
                   (n:num))) /\
        (!(x:num) (y:num).
             ((x:num) < (n:num) /\
              (euler_jacobi_pseudoprime:num->num->bool) (x:num) (n:num)) /\
             ((y:num) < (n:num) /\
              (euler_jacobi_pseudoprime:num->num->bool) (y:num) (n:num)) /\
             ((x:num) * (b:num)) MOD (n:num) =
             ((y:num) * (b:num)) MOD (n:num)
             ==> (x:num) = (y:num)) [47]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 4 (REPEAT CONJ_TAC),5,8,7,11,10,15,16,36,46;
        (FINITE:(num->bool)->bool)
        {(a:num) | (num_coprime:num#num->bool) ((a:num),(n:num)) /\
                   (a:num) < (n:num)} /\
        (!(x:num).
             (x:num) IN
             {(a:num) | (a:num) < (n:num) /\
                        (euler_jacobi_pseudoprime:num->num->bool)
                        (a:num)
                        (n:num)}
             ==> (x:num) IN
                 {(a:num) | (num_coprime:num#num->bool)
                            ((a:num),(n:num)) /\
                            (a:num) < (n:num)}) /\
        (!(x:num).
             (x:num) IN
             {(a:num) | (a:num) < (n:num) /\
                        (euler_jacobi_pseudoprime:num->num->bool)
                        (a:num)
                        (n:num)}
             ==> ((x:num) * (b:num)) MOD (n:num) IN
                 {(a:num) | (num_coprime:num#num->bool)
                            ((a:num),(n:num)) /\
                            (a:num) < (n:num)} DIFF
                 {(a:num) | (a:num) < (n:num) /\
                            (euler_jacobi_pseudoprime:num->num->bool)
                            (a:num)
                            (n:num)}) /\
        (!(x:num) (y:num).
             (x:num) IN
             {(a:num) | (a:num) < (n:num) /\
                        (euler_jacobi_pseudoprime:num->num->bool)
                        (a:num)
                        (n:num)} /\
             (y:num) IN
             {(a:num) | (a:num) < (n:num) /\
                        (euler_jacobi_pseudoprime:num->num->bool)
                        (a:num)
                        (n:num)} /\
             ((x:num) * (b:num)) MOD (n:num) =
             ((y:num) * (b:num)) MOD (n:num)
             ==> (x:num) = (y:num)) [48]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; IN_DIFF]),5,8,7,11,10,47;
        (FINITE:(num->bool)->bool)
        {(a:num) | (num_coprime:num#num->bool) ((a:num),(n:num)) /\
                   (a:num) < (n:num)} /\
        (CARD:(num->bool)->num)
        {(a:num) | (num_coprime:num#num->bool) ((a:num),(n:num)) /\
                   (a:num) < (n:num)} <=
        (phi:num->num) (n:num) /\
        {(a:num) | (a:num) < (n:num) /\
                   (euler_jacobi_pseudoprime:num->num->bool) (a:num)
                   (n:num)} SUBSET
        {(a:num) | (num_coprime:num#num->bool) ((a:num),(n:num)) /\
                   (a:num) < (n:num)} /\
        (IMAGE:(num->num)->(num->bool)->num->bool)
        (\(a:num). ((a:num) * (b:num)) MOD (n:num))
        {(a:num) | (a:num) < (n:num) /\
                   (euler_jacobi_pseudoprime:num->num->bool) (a:num)
                   (n:num)} SUBSET
        {(a:num) | (num_coprime:num#num->bool) ((a:num),(n:num)) /\
                   (a:num) < (n:num)} DIFF
        {(a:num) | (a:num) < (n:num) /\
                   (euler_jacobi_pseudoprime:num->num->bool) (a:num)
                   (n:num)} /\
        (!(x:num) (y:num).
             (x:num) IN
             {(a:num) | (a:num) < (n:num) /\
                        (euler_jacobi_pseudoprime:num->num->bool)
                        (a:num)
                        (n:num)} /\
             (y:num) IN
             {(a:num) | (a:num) < (n:num) /\
                        (euler_jacobi_pseudoprime:num->num->bool)
                        (a:num)
                        (n:num)} /\
             (\(a:num). ((a:num) * (b:num)) MOD (n:num)) (x:num) =
             (\(a:num). ((a:num) * (b:num)) MOD (n:num)) (y:num)
             ==> (x:num) = (y:num)) [49]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC [PHI_ALT; LE_REFL; SUBSET; FORALL_IN_IMAGE])),5,8,7,11,10,48;
        ?(t:num->bool).
            (FINITE:(num->bool)->bool) (t:num->bool) /\
            (CARD:(num->bool)->num) (t:num->bool) <=
            (phi:num->num) (n:num) /\
            {(a:num) | (a:num) < (n:num) /\
                       (euler_jacobi_pseudoprime:num->num->bool)
                       (a:num)
                       (n:num)} SUBSET
            (t:num->bool) /\
            (IMAGE:(num->num)->(num->bool)->num->bool)
            (\(a:num). ((a:num) * (b:num)) MOD (n:num))
            {(a:num) | (a:num) < (n:num) /\
                       (euler_jacobi_pseudoprime:num->num->bool)
                       (a:num)
                       (n:num)} SUBSET
            (t:num->bool) DIFF
            {(a:num) | (a:num) < (n:num) /\
                       (euler_jacobi_pseudoprime:num->num->bool)
                       (a:num)
                       (n:num)} /\
            (!(x:num) (y:num).
                 (x:num) IN
                 {(a:num) | (a:num) < (n:num) /\
                            (euler_jacobi_pseudoprime:num->num->bool)
                            (a:num)
                            (n:num)} /\
                 (y:num) IN
                 {(a:num) | (a:num) < (n:num) /\
                            (euler_jacobi_pseudoprime:num->num->bool)
                            (a:num)
                            (n:num)} /\
                 (\(a:num). ((a:num) * (b:num)) MOD (n:num)) (x:num) =
                 (\(a:num). ((a:num) * (b:num)) MOD (n:num)) (y:num)
                 ==> (x:num) = (y:num)) [50]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "{a:num | coprime(a,n) /\\ a < n}"))),5,8,7,11,10,49;
        ?(f:num->num) (t:num->bool).
            (FINITE:(num->bool)->bool) (t:num->bool) /\
            (CARD:(num->bool)->num) (t:num->bool) <=
            (phi:num->num) (n:num) /\
            {(a:num) | (a:num) < (n:num) /\
                       (euler_jacobi_pseudoprime:num->num->bool)
                       (a:num)
                       (n:num)} SUBSET
            (t:num->bool) /\
            (IMAGE:(num->num)->(num->bool)->num->bool) (f:num->num)
            {(a:num) | (a:num) < (n:num) /\
                       (euler_jacobi_pseudoprime:num->num->bool)
                       (a:num)
                       (n:num)} SUBSET
            (t:num->bool) DIFF
            {(a:num) | (a:num) < (n:num) /\
                       (euler_jacobi_pseudoprime:num->num->bool)
                       (a:num)
                       (n:num)} /\
            (!(x:num) (y:num).
                 (x:num) IN
                 {(a:num) | (a:num) < (n:num) /\
                            (euler_jacobi_pseudoprime:num->num->bool)
                            (a:num)
                            (n:num)} /\
                 (y:num) IN
                 {(a:num) | (a:num) < (n:num) /\
                            (euler_jacobi_pseudoprime:num->num->bool)
                            (a:num)
                            (n:num)} /\
                 (f:num->num) (x:num) = (f:num->num) (y:num)
                 ==> (x:num) = (y:num)) [51]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\a. (a * b) MOD n")),5,8,7,11,10,50;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_SUBSET_HALF_LEMMA),5,8,7,11,10,51;
      (?(a:num).
           (num_coprime:num#num->bool) ((a:num),(n:num)) /\
           ~(euler_jacobi_pseudoprime:num->num->bool) (a:num) (n:num))
      ==> 2 *
          (CARD:(num->bool)->num)
          {(a:num) | (a:num) < (n:num) /\
                     (euler_jacobi_pseudoprime:num->num->bool) (a:num)
                     (n:num)} <=
          (phi:num->num) (n:num) [52]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "b:num") STRIP_ASSUME_TAC)),5,8,7,9;
      (!(a:num).
           (num_coprime:num#num->bool) ((a:num),(n:num))
           ==> (euler_jacobi_pseudoprime:num->num->bool) (a:num)
               (n:num)) =
      ((n:num) = 1 \/
       (ODD:num->bool) (n:num) /\ (prime:num->bool) (n:num))
      ==> 2 *
          (CARD:(num->bool)->num)
          {(a:num) | (a:num) < (n:num) /\
                     (euler_jacobi_pseudoprime:num->num->bool) (a:num)
                     (n:num)} <=
          (phi:num->num) (n:num) [53]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [NOT_FORALL_THM; NOT_IMP]),5,8,7,52;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (SPEC (parse_term "n:num") ABSOLUTE_EULER_JACOBI_PSEUDOPRIME)),5,8,7,53;
    ~((n:num) = 1) /\ ~(prime:num->bool) (n:num)
    ==> 2 *
        (CARD:(num->bool)->num)
        {(a:num) | (a:num) < (n:num) /\
                   (euler_jacobi_pseudoprime:num->num->bool) (a:num)
                   (n:num)} <=
        (phi:num->num) (n:num) [54]
      by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),5,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LT; EMPTY_GSPEC; CARD_CLAUSES; MULT_CLAUSES; LE_0]),5,54;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),2,4;
|miz}));;

let EULER_JACOBI_PSEUDOPRIME_BOUND_PHI = Miz3_inline.prove
 (`!n. ~(n = 1) /\ ~prime n
        ==> CARD {a | a < n /\ euler_jacobi_pseudoprime a n} <= phi n DIV 2`,
  ("@binding:Examples/pseudoprime.ml:797:4:EULER_JACOBI_PSEUDOPRIME_BOUND_PHI:0", {miz|!n. (~(n = 1) /\ ~prime n
==> CARD {a | a < n /\ euler_jacobi_pseudoprime a n} <= phi n DIV 2) by REWRITE_TAC [ARITH_RULE `a <= b DIV 2 <=> 2 * a <= b`; EULER_JACOBI_PSEUDOPRIME_BOUND_PHI_ALT];
|miz}));;

let EULER_JACOBI_PSEUDOPRIME_BOUND_LT = Miz3_inline.prove_block
 (`!n. ~(n = 0) /\ ~(n = 1) /\ ~prime n
        ==> CARD {a | a < n /\ euler_jacobi_pseudoprime a n} < n DIV 2`,
  ("@binding:Examples/pseudoprime.ml:803:4:EULER_JACOBI_PSEUDOPRIME_BOUND_LT:0", {miz|proof
  let n be num;
  assume ~(n = 0) /\ ~(n = 1) /\ ~prime n [hyp];
  ~prime n /\ ~(n = 0) /\ ~(n = 1) [sufficient4] by ASM_REWRITE_TAC [], hyp;
  phi n < n - 1 [sufficient3] by MATCH_MP_TAC PHI_LIMIT_COMPOSITE, sufficient4;
  2 * CARD {a | a < n /\ euler_jacobi_pseudoprime a n} <= phi n
  ==> CARD {a | a < n /\ euler_jacobi_pseudoprime a n} < n DIV 2 [sufficient2] by MATCH_MP_TAC
    (ARITH_RULE `p < n - 1  ==> 2 * a <= p ==> a < n DIV 2`), sufficient3;
  (~(n = 1) /\ ~prime n
   ==> 2 * CARD {a | a < n /\ euler_jacobi_pseudoprime a n} <= phi n)
  ==> CARD {a | a < n /\ euler_jacobi_pseudoprime a n} < n DIV 2 [sufficient] by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by MP_TAC (SPEC `n:num` EULER_JACOBI_PSEUDOPRIME_BOUND_PHI_ALT), hyp, sufficient;
|miz}));;

let MILLER_RABIN_IMP_EULER_JACOBI_PSEUDOPRIME = Miz3_inline.prove
 (`!a q. miller_rabin_pseudoprime a q /\ ~(q = 2)
         ==> euler_jacobi_pseudoprime a q`,
  ("@binding:Examples/pseudoprime.ml:812:4:MILLER_RABIN_IMP_EULER_JACOBI_PSEUDOPRIME:0", {miz|!(a:num) (q:num).
    (miller_rabin_pseudoprime:num->num->bool) (a:num) (q:num) /\
    ~((q:num) = 2)
    ==> (euler_jacobi_pseudoprime:num->num->bool) (a:num) (q:num) [1]
proof
  !(a:num) (n:num).
      (miller_rabin_pseudoprime:num->num->bool) (a:num) (n:num) /\
      ~((n:num) = 2)
      ==> (euler_jacobi_pseudoprime:num->num->bool) (a:num) (n:num) [2]
  proof
    let a n be num;
    (n:num) = 2
    ==> (miller_rabin_pseudoprime:num->num->bool) (a:num) (n:num) /\
        ~((n:num) = 2)
    ==> (euler_jacobi_pseudoprime:num->num->bool) (a:num) (n:num) [3]
    proof
      assume (n:num) = 2 [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),4;
    ~((n:num) = 2)
    ==> (miller_rabin_pseudoprime:num->num->bool) (a:num) (n:num) /\
        ~((n:num) = 2)
    ==> (euler_jacobi_pseudoprime:num->num->bool) (a:num) (n:num) [5]
    proof
      assume ~((n:num) = 2) [6];
      (num_coprime:num#num->bool) ((a:num),(n:num))
      ==> (miller_rabin_pseudoprime:num->num->bool) (a:num) (n:num)
      ==> (euler_jacobi_pseudoprime:num->num->bool) (a:num) (n:num) [7]
      proof
        assume (num_coprime:num#num->bool) ((a:num),(n:num)) [8];
        (n:num) = 0
        ==> (n:num) = 2 \/
            (ODD:num->bool) (n:num) /\
            (let (e:num) = (index:num->num->num) 2 ((n:num) - 1) in
             let (k:num) = ((n:num) - 1) DIV 2 EXP (e:num) in
             ((a:num) EXP (k:num) == 1)
             ((num_mod:num->num->num->bool) (n:num)) \/
             (?(i:num).
                  (i:num) < (e:num) /\
                  ((a:num) EXP (2 EXP (i:num) * (k:num)) ==
                   (n:num) - 1)
                  ((num_mod:num->num->num->bool) (n:num))))
        ==> (ODD:num->bool) (n:num) /\
            (num_coprime:num#num->bool) ((a:num),(n:num)) /\
            ((jacobi:num#num->int) ((a:num),(n:num)) ==
             (int_pow:int->num->int) ((int_of_num:num->int)(a:num))
             (((n:num) - 1) DIV 2))
            ((int_mod:int->int->int->bool)
            ((int_of_num:num->int)(n:num))) [9]
        proof
          assume (n:num) = 0 [10];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [ODD]),6,8,10;
        ~((n:num) = 0)
        ==> (n:num) = 2 \/
            (ODD:num->bool) (n:num) /\
            (let (e:num) = (index:num->num->num) 2 ((n:num) - 1) in
             let (k:num) = ((n:num) - 1) DIV 2 EXP (e:num) in
             ((a:num) EXP (k:num) == 1)
             ((num_mod:num->num->num->bool) (n:num)) \/
             (?(i:num).
                  (i:num) < (e:num) /\
                  ((a:num) EXP (2 EXP (i:num) * (k:num)) ==
                   (n:num) - 1)
                  ((num_mod:num->num->num->bool) (n:num))))
        ==> (ODD:num->bool) (n:num) /\
            (num_coprime:num#num->bool) ((a:num),(n:num)) /\
            ((jacobi:num#num->int) ((a:num),(n:num)) ==
             (int_pow:int->num->int) ((int_of_num:num->int)(a:num))
             (((n:num) - 1) DIV 2))
            ((int_mod:int->int->int->bool)
            ((int_of_num:num->int)(n:num))) [11]
        proof
          assume ~((n:num) = 0) [12];
          (n:num) = 1
          ==> (ODD:num->bool) (n:num) /\
              (let (e:num) = (index:num->num->num) 2 ((n:num) - 1) in
               let (k:num) = ((n:num) - 1) DIV 2 EXP (e:num) in
               ((a:num) EXP (k:num) == 1)
               ((num_mod:num->num->num->bool) (n:num)) \/
               (?(i:num).
                    (i:num) < (e:num) /\
                    ((a:num) EXP (2 EXP (i:num) * (k:num)) ==
                     (n:num) - 1)
                    ((num_mod:num->num->num->bool) (n:num))))
          ==> (ODD:num->bool) (n:num) /\
              ((jacobi:num#num->int) ((a:num),(n:num)) ==
               (int_pow:int->num->int) ((int_of_num:num->int)(a:num))
               (((n:num) - 1) DIV 2))
              ((int_mod:int->int->int->bool)
              ((int_of_num:num->int)(n:num))) [13]
          proof
            assume (n:num) = 1 [14];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [INT_CONG_MOD_1; ARITH]),6,8,12,14;
          ~((n:num) = 1)
          ==> (ODD:num->bool) (n:num) /\
              (let (e:num) = (index:num->num->num) 2 ((n:num) - 1) in
               let (k:num) = ((n:num) - 1) DIV 2 EXP (e:num) in
               ((a:num) EXP (k:num) == 1)
               ((num_mod:num->num->num->bool) (n:num)) \/
               (?(i:num).
                    (i:num) < (e:num) /\
                    ((a:num) EXP (2 EXP (i:num) * (k:num)) ==
                     (n:num) - 1)
                    ((num_mod:num->num->num->bool) (n:num))))
          ==> (ODD:num->bool) (n:num) /\
              ((jacobi:num#num->int) ((a:num),(n:num)) ==
               (int_pow:int->num->int) ((int_of_num:num->int)(a:num))
               (((n:num) - 1) DIV 2))
              ((int_mod:int->int->int->bool)
              ((int_of_num:num->int)(n:num))) [15]
          proof
            assume ~((n:num) = 1) [16];
            (ODD:num->bool) (n:num)
            ==> (let (e:num) = (index:num->num->num) 2 ((n:num) - 1) in
                 let (k:num) = ((n:num) - 1) DIV 2 EXP (e:num) in
                 ((a:num) EXP (k:num) == 1)
                 ((num_mod:num->num->num->bool) (n:num)) \/
                 (?(i:num).
                      (i:num) < (e:num) /\
                      ((a:num) EXP (2 EXP (i:num) * (k:num)) ==
                       (n:num) - 1)
                      ((num_mod:num->num->num->bool) (n:num))))
            ==> (ODD:num->bool) (n:num) /\
                ((jacobi:num#num->int) ((a:num),(n:num)) ==
                 (int_pow:int->num->int) ((int_of_num:num->int)(a:num))
                 (((n:num) - 1) DIV 2))
                ((int_mod:int->int->int->bool)
                ((int_of_num:num->int)(n:num))) [17]
            proof
              assume (ODD:num->bool) (n:num) [18];
              !(e:num).
                  (index:num->num->num) 2 ((n:num) - 1) = (e:num)
                  ==> (?(m:num).
                           2 EXP (e:num) * (m:num) = (n:num) - 1 /\
                           ~(num_divides:num->num->bool) 2 (m:num))
                  ==> (let (e:num) = (e:num) in
                       let (k:num) = ((n:num) - 1) DIV 2 EXP (e:num) in
                       ((int_pow:int->num->int)
                        ((int_of_num:num->int)(a:num))
                        (k:num) ==
                        (int_of_num:num->int)1)
                       ((int_mod:int->int->int->bool)
                       ((int_of_num:num->int)(n:num))) \/
                       (?(i:num).
                            (i:num) < (e:num) /\
                            ((int_pow:int->num->int)
                             ((int_of_num:num->int)(a:num))
                             (2 EXP (i:num) * (k:num)) ==
                             (int_neg:int->int)
                             ((int_of_num:num->int)1))
                            ((int_mod:int->int->int->bool)
                            ((int_of_num:num->int)(n:num)))))
                  ==> ((jacobi:num#num->int) ((a:num),(n:num)) ==
                       (int_pow:int->num->int)
                       ((int_of_num:num->int)(a:num))
                       (((n:num) - 1) DIV 2))
                      ((int_mod:int->int->int->bool)
                      ((int_of_num:num->int)(n:num))) [19]
              proof
                let e be num;
                assume (index:num->num->num) 2 ((n:num) - 1) = (e:num) [20];
                !(m:num).
                    2 EXP (e:num) * (m:num) = (n:num) - 1 /\
                    (ODD:num->bool) (m:num)
                    ==> (let (e:num) = (e:num) in
                         let (k:num) = ((n:num) - 1) DIV 2 EXP (e:num) in
                         ((int_pow:int->num->int)
                          ((int_of_num:num->int)(a:num))
                          (k:num) ==
                          (int_of_num:num->int)1)
                         ((int_mod:int->int->int->bool)
                         ((int_of_num:num->int)(n:num))) \/
                         (?(i:num).
                              (i:num) < (e:num) /\
                              ((int_pow:int->num->int)
                               ((int_of_num:num->int)(a:num))
                               (2 EXP (i:num) * (k:num)) ==
                               (int_neg:int->int)
                               ((int_of_num:num->int)1))
                              ((int_mod:int->int->int->bool)
                              ((int_of_num:num->int)(n:num)))))
                    ==> ((jacobi:num#num->int) ((a:num),(n:num)) ==
                         (int_pow:int->num->int)
                         ((int_of_num:num->int)(a:num))
                         (((n:num) - 1) DIV 2))
                        ((int_mod:int->int->int->bool)
                        ((int_of_num:num->int)(n:num))) [21]
                proof
                  let m be num;
                  (ODD:num->bool) (m:num)
                  ==> 2 EXP (e:num) * (m:num) = (n:num) - 1
                  ==> (let (e:num) = (e:num) in
                       let (k:num) = ((n:num) - 1) DIV 2 EXP (e:num) in
                       ((int_pow:int->num->int)
                        ((int_of_num:num->int)(a:num))
                        (k:num) ==
                        (int_of_num:num->int)1)
                       ((int_mod:int->int->int->bool)
                       ((int_of_num:num->int)(n:num))) \/
                       (?(i:num).
                            (i:num) < (e:num) /\
                            ((int_pow:int->num->int)
                             ((int_of_num:num->int)(a:num))
                             (2 EXP (i:num) * (k:num)) ==
                             (int_neg:int->int)
                             ((int_of_num:num->int)1))
                            ((int_mod:int->int->int->bool)
                            ((int_of_num:num->int)(n:num)))))
                  ==> ((jacobi:num#num->int) ((a:num),(n:num)) ==
                       (int_pow:int->num->int)
                       ((int_of_num:num->int)(a:num))
                       (((n:num) - 1) DIV 2))
                      ((int_mod:int->int->int->bool)
                      ((int_of_num:num->int)(n:num))) [22]
                  proof
                    assume (ODD:num->bool) (m:num) [23];
                    assume 2 EXP (e:num) * (m:num) = (n:num) - 1 [24];
                    ~((n:num) - 1 = 0 \/
                      2 = 1 \/
                      1 < (n:num) /\ ~(ODD:num->bool) 1) [25]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),6,8,12,16,18,20,24,23;
                    ~((n:num) - 1 = 0 \/
                      2 = 1 \/
                      ~(num_divides:num->num->bool) 2 ((n:num) - 1)) [26]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [NOT_EVEN; DIVIDES_2; ODD_SUB]),6,8,12,16,18,20,24,23,25;
                    ~((index:num->num->num) 2 ((n:num) - 1) = 0) [27]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INDEX_EQ_0]),6,8,12,16,18,20,24,23,26;
                    ~((e:num) = 0) [28]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "e"),6,8,12,16,18,20,24,23,27;
                    ~((e:num) = 0)
                    ==> ((int_pow:int->num->int)
                         ((int_of_num:num->int)(a:num))
                         (m:num) ==
                         (int_of_num:num->int)1)
                        ((int_mod:int->int->int->bool)
                        ((int_of_num:num->int)(n:num))) \/
                        (?(i:num).
                             (i:num) < (e:num) /\
                             ((int_pow:int->num->int)
                              ((int_of_num:num->int)(a:num))
                              (2 EXP (i:num) * (m:num)) ==
                              (int_neg:int->int)
                              ((int_of_num:num->int)1))
                             ((int_mod:int->int->int->bool)
                             ((int_of_num:num->int)(n:num))))
                    ==> ((jacobi:num#num->int) ((a:num),(n:num)) ==
                         (int_pow:int->num->int)
                         ((int_of_num:num->int)(a:num))
                         ((2 EXP (e:num) * (m:num)) DIV 2))
                        ((int_mod:int->int->int->bool)
                        ((int_of_num:num->int)(n:num))) [29]
                    proof
                      assume ~((e:num) = 0) [30];
                      (e:num) = (SUC:num->num) ((e:num) - 1) [31]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),6,8,12,16,18,20,24,23,30;
                      2 EXP (e:num) =
                      2 EXP (SUC:num->num) ((e:num) - 1) [32]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),6,8,12,16,18,20,24,23,30,31;
                      2 EXP (e:num) = 2 * 2 EXP ((e:num) - 1) [33]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM (CONJUNCT2 EXP)]),6,8,12,16,18,20,24,23,30,32;
                      ((*):num->num->num) (2 EXP (e:num)) =
                      ((*):num->num->num) (2 * 2 EXP ((e:num) - 1)) [34]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),6,8,12,16,18,20,24,23,30,33;
                      2 EXP (e:num) * (m:num) =
                      (2 * 2 EXP ((e:num) - 1)) * (m:num) [35]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_THM_TAC),6,8,12,16,18,20,24,23,30,34;
                      2 EXP (e:num) * (m:num) =
                      (2 * 2 EXP ((e:num) - 1)) * (m:num) /\
                      0 < 2 [36]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH]),6,8,12,16,18,20,24,23,30,35;
                      2 EXP (e:num) * (m:num) =
                      (2 EXP ((e:num) - 1) * (m:num)) * 2 + 0 /\
                      0 < 2 [37]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "(ee * m) * 2 + 0 = (2 * ee) * m")]),6,8,12,16,18,20,24,23,30,36;
                      ?(r:num).
                          2 EXP (e:num) * (m:num) =
                          (2 EXP ((e:num) - 1) * (m:num)) * 2 + (r:num) /\
                          (r:num) < 2 [38]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "0")),6,8,12,16,18,20,24,23,30,37;
                      (2 EXP (e:num) * (m:num)) DIV 2 =
                      2 EXP ((e:num) - 1) * (m:num) [39]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIV_UNIQ),6,8,12,16,18,20,24,23,30,38;
                      ((int_pow:int->num->int)
                       ((int_of_num:num->int)(a:num))
                       (m:num) ==
                       (int_of_num:num->int)1)
                      ((int_mod:int->int->int->bool)
                      ((int_of_num:num->int)(n:num)))
                      ==> ((jacobi:num#num->int) ((a:num),(n:num)) ==
                           (int_pow:int->num->int)
                           ((int_of_num:num->int)(a:num))
                           (2 EXP ((e:num) - 1) * (m:num)))
                          ((int_mod:int->int->int->bool)
                          ((int_of_num:num->int)(n:num))) [40]
                      proof
                        assume ((int_pow:int->num->int)
                                ((int_of_num:num->int)(a:num))
                                (m:num) ==
                                (int_of_num:num->int)1)
                               ((int_mod:int->int->int->bool)
                               ((int_of_num:num->int)(n:num))) [41];
                        !(p:num).
                            (p:num) IN
                            {(p:num) | (prime:num->bool) (p:num) /\
                                       (num_divides:num->num->bool)
                                       (p:num)
                                       (n:num)}
                            ==> (\(x:num).
                                     (jacobi:num#num->int)
                                     ((a:num),
                                      (x:num) EXP
                                      (index:num->num->num) (x:num)
                                      (n:num)))
                                (p:num) =
                                (int_of_num:num->int)1 [42]
                        proof
                          let p be num;
                          (num_divides:num->num->bool) (p:num) (n:num)
                          ==> (prime:num->bool) (p:num)
                          ==> (int_pow:int->num->int)
                              ((jacobi:num#num->int) ((a:num),(p:num)))
                              ((index:num->num->num) (p:num) (n:num)) =
                              (int_of_num:num->int)1 [43]
                          proof
                            assume (num_divides:num->num->bool) (p:num)
                                   (n:num) [44];
                            assume (prime:num->bool) (p:num) [45];
                            (num_coprime:num#num->bool)
                            ((a:num),(p:num)) [46]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [NUMBER_RULE
     (parse_term "coprime(a:num,n) /\\ p divides n ==> coprime(a,p)")]),6,8,12,16,18,20,24,23,30,41,45,44;
                            (num_coprime:num#num->bool)
                            ((a:num),(p:num))
                            ==> (num_divides:num->num->bool) (p:num)
                                (a:num) \/
                                ((a:num) EXP (((p:num) - 1) DIV 2) ==
                                 1)
                                ((num_mod:num->num->num->bool) (p:num)) [47]
                            proof
                              assume (num_coprime:num#num->bool)
                                     ((a:num),(p:num)) [48];
                              (p:num) <= 1 \/ ~(EVEN:num->bool) (p:num) [49]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [NOT_EVEN; divides; EVEN_MULT]),6,8,12,16,18,20,24,23,30,41,45,44,48;
                              (num_divides:num->num->bool)
                              ((order:num->num->num) (p:num) (a:num))
                              ((phi:num->num) (p:num)) [50]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ORDER_DIVIDES_PHI; COPRIME_SYM]),6,8,12,16,18,20,24,23,30,41,45,44,48;
                              (int_divides:int->int->bool)
                              ((int_of_num:num->int)(p:num))
                              ((int_of_num:num->int)(n:num)) [51]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [GSYM num_divides]),6,8,12,16,18,20,24,23,30,45,44,48;
                              ((int_pow:int->num->int)
                               ((int_of_num:num->int)(a:num))
                               (m:num) ==
                               (int_of_num:num->int)1)
                              ((int_mod:int->int->int->bool)
                              ((int_of_num:num->int)(p:num))) [52]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC
     (MATCH_MP
        (INTEGER_RULE
           (parse_term
              "(x:int == y) (mod n) ==> p divides n ==> (x == y) (mod p)"))))),6,8,12,16,18,20,24,23,30,41,45,44,48,51;
                              ((a:num) EXP (m:num) == 1)
                              ((num_mod:num->num->num->bool) (p:num)) [53]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [num_congruent; GSYM INT_OF_NUM_POW]),6,8,12,16,18,20,24,23,30,41,45,44,48,52;
                              (ODD:num->bool) (m:num) /\
                              (num_divides:num->num->bool)
                              ((order:num->num->num) (p:num) (a:num))
                              (m:num) [54]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM ORDER_DIVIDES]),6,8,12,16,18,20,24,23,30,41,45,44,48,53;
                              ?(n:num).
                                  (ODD:num->bool) (n:num) /\
                                  (num_divides:num->num->bool)
                                  ((order:num->num->num) (p:num)
                                  (a:num))
                                  (n:num) [55]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "m:num")),6,8,12,16,18,20,24,23,30,41,45,44,48,54;
                              (ODD:num->bool)
                              ((order:num->num->num) (p:num) (a:num)) [56]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (MESON [divides; ODD_MULT]
     (parse_term "!n. ODD n /\\ m divides n ==> ODD m"))),6,8,12,16,18,20,24,23,30,41,45,44,48,55;
                              (num_divides:num->num->bool)
                              ((order:num->num->num) (p:num) (a:num))
                              ((phi:num->num) (p:num)) /\
                              (ODD:num->bool)
                              ((order:num->num->num) (p:num) (a:num)) [57]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,8,12,16,18,20,24,23,30,41,45,44,48,50,56;
                              (num_divides:num->num->bool)
                              ((order:num->num->num) (p:num) (a:num))
                              ((p:num) - 1) /\
                              (ODD:num->bool)
                              ((order:num->num->num) (p:num) (a:num)) [58]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM PHI_PRIME]),6,8,12,16,18,20,24,23,30,41,45,44,48,57;
                              ((p:num) <= 1 \/
                               ~(EVEN:num->bool) (p:num)) /\
                              (num_divides:num->num->bool)
                              ((order:num->num->num) (p:num) (a:num))
                              ((p:num) - 1) /\
                              (ODD:num->bool)
                              ((order:num->num->num) (p:num) (a:num)) [59]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,8,12,16,18,20,24,23,30,41,45,44,48,49,58;
                              (num_divides:num->num->bool) 2
                              ((p:num) - 1) /\
                              (num_divides:num->num->bool)
                              ((order:num->num->num) (p:num) (a:num))
                              ((p:num) - 1) /\
                              (num_coprime:num#num->bool)
                              (2,(order:num->num->num) (p:num) (a:num)) [60]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [COPRIME_2; DIVIDES_2; EVEN_SUB; ARITH]),6,8,12,16,18,20,24,23,30,41,45,44,48,59;
                              (num_divides:num->num->bool)
                              (2 *
                               (order:num->num->num) (p:num) (a:num))
                              ((p:num) - 1) [61]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_MUL),6,8,12,16,18,20,24,23,30,41,45,44,48,60;
                              (num_divides:num->num->bool)
                              ((order:num->num->num) (p:num) (a:num))
                              (((p:num) - 1) DIV 2) [62]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_DIVIDES_DIV_IMP),6,8,12,16,18,20,24,23,30,41,45,44,48,61;
                              ((a:num) EXP (((p:num) - 1) DIV 2) == 1)
                              ((num_mod:num->num->num->bool) (p:num)) [63]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ORDER_DIVIDES]),6,8,12,16,18,20,24,23,30,41,45,44,48,62;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC),6,8,12,16,18,20,24,23,30,41,45,44,48,63;
                            (num_coprime:num#num->bool)
                            ((a:num),(p:num)) /\
                            ((num_coprime:num#num->bool)
                             ((a:num),(p:num))
                             ==> (num_divides:num->num->bool) (p:num)
                                 (a:num) \/
                                 ((a:num) EXP (((p:num) - 1) DIV 2) ==
                                  1)
                                 ((num_mod:num->num->num->bool)
                                 (p:num))) [64]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,8,12,16,18,20,24,23,30,41,45,44,46,47;
                            (num_coprime:num#num->bool)
                            ((a:num),(p:num)) /\
                            ((num_divides:num->num->bool) (p:num)
                             (a:num) \/
                             ((a:num) EXP (((p:num) - 1) DIV 2) == 1)
                             ((num_mod:num->num->num->bool) (p:num))) [65]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "p /\\ (p ==> q) ==> p /\\ q"))),6,8,12,16,18,20,24,23,30,41,45,44,64;
                            (num_coprime:num#num->bool)
                            ((a:num),(p:num)) /\
                            (?(x:num).
                                 ((x:num) EXP 2 == (a:num))
                                 ((num_mod:num->num->num->bool)
                                 (p:num))) [66]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [EULER_CRITERION]),6,8,12,16,18,20,24,23,30,41,45,44,65;
                            (jacobi:num#num->int) ((a:num),(p:num)) =
                            (int_of_num:num->int)1 [67]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC JACOBI_EQ_1),6,8,12,16,18,20,24,23,30,41,45,44,66;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (MESON [INT_POW_ONE] (parse_term "x:int = &1 ==> x pow n = &1"))),6,8,12,16,18,20,24,23,30,41,45,44,67;
                          (prime:num->bool) (p:num) /\
                          (num_divides:num->num->bool) (p:num) (n:num)
                          ==> (int_pow:int->num->int)
                              ((jacobi:num#num->int) ((a:num),(p:num)))
                              ((index:num->num->num) (p:num) (n:num)) =
                              (int_of_num:num->int)1 [68]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,8,12,16,18,20,24,23,30,41,43;
                        qed
                          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; JACOBI_REXP])),6,8,12,16,18,20,24,23,30,41,68;
                        !(x:num).
                            (x:num) IN
                            {(p:num) | (prime:num->bool) (p:num) /\
                                       (num_divides:num->num->bool)
                                       (p:num)
                                       (n:num)}
                            ==> (\(x:num).
                                     (jacobi:num#num->int)
                                     ((a:num),
                                      (x:num) EXP
                                      (index:num->num->num) (x:num)
                                      (n:num)))
                                (x:num) =
                                (int_of_num:num->int)1 [69]
                          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "p:num"))),6,8,12,16,18,20,24,23,30,41,42;
                        (iproduct:(num->bool)->(num->int)->int)
                        {(p:num) | (prime:num->bool) (p:num) /\
                                   (num_divides:num->num->bool) (p:num)
                                   (n:num)}
                        (\(x:num).
                             (jacobi:num#num->int)
                             ((a:num),
                              (x:num) EXP
                              (index:num->num->num) (x:num) (n:num))) =
                        (int_of_num:num->int)1 [70]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC IPRODUCT_EQ_1),6,8,12,16,18,20,24,23,30,41,69;
                        (jacobi:num#num->int)
                        ((a:num),
                         (nproduct:(num->bool)->(num->num)->num)
                         {(p:num) | (prime:num->bool) (p:num) /\
                                    (num_divides:num->num->bool)
                                    (p:num)
                                    (n:num)}
                         (\(p:num).
                              (p:num) EXP
                              (index:num->num->num) (p:num) (n:num))) =
                        (int_of_num:num->int)1 [71]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [JACOBI_NPRODUCT_RIGHT; FINITE_SPECIAL_DIVISORS]),6,8,12,16,18,20,24,23,30,41,70;
                        (jacobi:num#num->int) ((a:num),(n:num)) =
                        (int_of_num:num->int)1 [72]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  (fun th ->
     GEN_REWRITE_TAC ((o) ((o) LAND_CONV RAND_CONV) RAND_CONV)
       [SYM (MATCH_MP PRIME_FACTORIZATION th)])),6,8,12,16,18,20,24,23,30,41,71;
                        ((int_pow:int->num->int)
                         ((int_pow:int->num->int)
                          ((int_of_num:num->int)(a:num))
                         (m:num))
                         (2 EXP ((e:num) - 1)) ==
                         (int_of_num:num->int)1)
                        ((int_mod:int->int->int->bool)
                        ((int_of_num:num->int)(n:num))) /\
                        (jacobi:num#num->int) ((a:num),(n:num)) =
                        (int_of_num:num->int)1 [73]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [INT_CONG_POW_1]),6,8,12,16,18,20,24,23,30,41,72;
                        ((jacobi:num#num->int) ((a:num),(n:num)) ==
                         (int_pow:int->num->int)
                         ((int_pow:int->num->int)
                          ((int_of_num:num->int)(a:num))
                         (m:num))
                         (2 EXP ((e:num) - 1)))
                        ((int_mod:int->int->int->bool)
                        ((int_of_num:num->int)(n:num))) [74]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (INTEGER_RULE
     (parse_term "(a:int == &1) (mod n) /\\ j = &1 ==> (j == a) (mod n)"))),6,8,12,16,18,20,24,23,30,41,73;
                        ((jacobi:num#num->int) ((a:num),(n:num)) ==
                         (int_pow:int->num->int)
                         ((int_of_num:num->int)(a:num))
                         ((m:num) * 2 EXP ((e:num) - 1)))
                        ((int_mod:int->int->int->bool)
                        ((int_of_num:num->int)(n:num))) [75]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM INT_POW_POW]),6,8,12,16,18,20,24,23,30,41,74;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [MULT_SYM]),6,8,12,16,18,20,24,23,30,41,75;
                      !(r:num).
                          ((int_pow:int->num->int)
                           ((int_of_num:num->int)(a:num))
                           (2 EXP (r:num) * (m:num)) ==
                           (int_neg:int->int) ((int_of_num:num->int)1))
                          ((int_mod:int->int->int->bool)
                          ((int_of_num:num->int)(n:num)))
                          ==> (r:num) < (e:num)
                          ==> ((jacobi:num#num->int) ((a:num),(n:num)) ==
                               (int_pow:int->num->int)
                               ((int_of_num:num->int)(a:num))
                               (2 EXP ((e:num) - 1) * (m:num)))
                              ((int_mod:int->int->int->bool)
                              ((int_of_num:num->int)(n:num))) [76]
                      proof
                        let r be num;
                        assume ((int_pow:int->num->int)
                                ((int_of_num:num->int)(a:num))
                                (2 EXP (r:num) * (m:num)) ==
                                (int_neg:int->int)
                                ((int_of_num:num->int)1))
                               ((int_mod:int->int->int->bool)
                               ((int_of_num:num->int)(n:num))) [77];
                        assume (r:num) < (e:num) [78];
                        !(p:num).
                            (prime:num->bool) (p:num) /\
                            (num_divides:num->num->bool) (p:num)
                            (n:num)
                            ==> (?(d:num).
                                     (jacobi:num#num->int)
                                     ((a:num),(p:num)) =
                                     (int_pow:int->num->int)
                                     ((int_neg:int->int)
                                     ((int_of_num:num->int)1))
                                     (d:num) /\
                                     2 EXP ((r:num) + 1) * (d:num) + 1 =
                                     (p:num)) [79]
                        proof
                          let p be num;
                          (num_divides:num->num->bool) (p:num) (n:num)
                          ==> (prime:num->bool) (p:num)
                          ==> (?(d:num).
                                   (jacobi:num#num->int)
                                   ((a:num),(p:num)) =
                                   (int_pow:int->num->int)
                                   ((int_neg:int->int)
                                   ((int_of_num:num->int)1))
                                   (d:num) /\
                                   2 EXP ((r:num) + 1) * (d:num) + 1 =
                                   (p:num)) [80]
                          proof
                            assume (num_divides:num->num->bool) (p:num)
                                   (n:num) [81];
                            assume (prime:num->bool) (p:num) [82];
                            (num_coprime:num#num->bool)
                            ((p:num),(a:num))
                            ==> (?(d:num).
                                     (jacobi:num#num->int)
                                     ((a:num),(p:num)) =
                                     (int_pow:int->num->int)
                                     ((int_neg:int->int)
                                     ((int_of_num:num->int)1))
                                     (d:num) /\
                                     2 EXP ((r:num) + 1) * (d:num) + 1 =
                                     (p:num)) [83]
                            proof
                              assume (num_coprime:num#num->bool)
                                     ((p:num),(a:num)) [84];
                              (ODD:num->bool) (p:num) /\ ~((p:num) = 2) [85]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [PRIME_ODD;
  ODD_PRIME;
  divides;
  ODD_MULT;
  NUM_REDUCE_CONV (parse_term "ODD 2")]),6,8,12,16,18,20,24,23,30,78,77,82,81,84;
                              ~((p:num) = 2)
                              ==> (ODD:num->bool) (p:num)
                              ==> (?(d:num).
                                       (jacobi:num#num->int)
                                       ((a:num),(p:num)) =
                                       (int_pow:int->num->int)
                                       ((int_neg:int->int)
                                       ((int_of_num:num->int)1))
                                       (d:num) /\
                                       2 EXP ((r:num) + 1) * (d:num) +
                                       1 =
                                       (p:num)) [86]
                              proof
                                assume ~((p:num) = 2) [87];
                                assume (ODD:num->bool) (p:num) [88];
                                !(i:num).
                                    2 EXP
                                    (index:num->num->num) 2
                                    ((order:num->num->num) (p:num)
                                    (a:num)) *
                                    (i:num) =
                                    (order:num->num->num) (p:num)
                                    (a:num) /\
                                    ((order:num->num->num) (p:num)
                                     (a:num) =
                                     0 \/
                                     2 = 1 \/
                                     ~(num_divides:num->num->bool) 2
                                      (i:num))
                                    ==> (?(d:num).
                                             (jacobi:num#num->int)
                                             ((a:num),(p:num)) =
                                             (int_pow:int->num->int)
                                             ((int_neg:int->int)
                                             ((int_of_num:num->int)1))
                                             (d:num) /\
                                             2 EXP ((r:num) + 1) *
                                             (d:num) +
                                             1 =
                                             (p:num)) [89]
                                proof
                                  let i be num;
                                  !(j:num).
                                      (index:num->num->num) 2
                                      ((order:num->num->num) (p:num)
                                      (a:num)) =
                                      (j:num)
                                      ==> 2 EXP (j:num) * (i:num) =
                                          (order:num->num->num) (p:num)
                                          (a:num) /\
                                          ((order:num->num->num)
                                           (p:num)
                                           (a:num) =
                                           0 \/
                                           2 = 1 \/
                                           ~(num_divides:num->num->bool)
                                            2
                                            (i:num))
                                      ==> (?(d:num).
                                               (jacobi:num#num->int)
                                               ((a:num),(p:num)) =
                                               (int_pow:int->num->int)
                                               ((int_neg:int->int)
                                               ((int_of_num:num->int)1))
                                               (d:num) /\
                                               2 EXP ((r:num) + 1) *
                                               (d:num) +
                                               1 =
                                               (p:num)) [90]
                                  proof
                                    let j be num;
                                    assume (index:num->num->num) 2
                                           ((order:num->num->num)
                                            (p:num)
                                           (a:num)) =
                                           (j:num) [91];
                                    (ODD:num->bool) (i:num)
                                    ==> 2 EXP (j:num) * (i:num) =
                                        (order:num->num->num) (p:num)
                                        (a:num)
                                    ==> (?(d:num).
                                             (jacobi:num#num->int)
                                             ((a:num),(p:num)) =
                                             (int_pow:int->num->int)
                                             ((int_neg:int->int)
                                             ((int_of_num:num->int)1))
                                             (d:num) /\
                                             2 EXP ((r:num) + 1) *
                                             (d:num) +
                                             1 =
                                             (p:num)) [92]
                                    proof
                                      assume (ODD:num->bool) (i:num) [93];
                                      assume 2 EXP (j:num) * (i:num) =
                                             (order:num->num->num)
                                             (p:num)
                                             (a:num) [94];
                                      (int_divides:int->int->bool)
                                      ((int_of_num:num->int)(p:num))
                                      ((int_of_num:num->int)2)
                                      ==> (F:bool) [95]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [GSYM num_divides; DIVIDES_PRIME_PRIME; PRIME_2]),6,8,12,16,18,20,24,23,30,78,82,81,84,88,87,91,94,93;
                                      ~(((int_pow:int->num->int)
                                         ((int_of_num:num->int)(a:num))
                                         (2 EXP (r:num) * (m:num)) ==
                                         (int_neg:int->int)
                                         ((int_of_num:num->int)1))
                                        ((int_mod:int->int->int->bool)
                                        ((int_of_num:num->int)(p:num))) /\
                                        ((int_pow:int->num->int)
                                         ((int_of_num:num->int)(a:num))
                                         (2 EXP (r:num) * (m:num)) ==
                                         (int_of_num:num->int)1)
                                        ((int_mod:int->int->int->bool)
                                        ((int_of_num:num->int)(p:num)))) [96]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP
        (INTEGER_RULE
           (parse_term
              "(x:int == -- &1) (mod p) /\\ (x == &1) (mod p)\n          ==> p divides &2"))))),6,8,12,16,18,20,24,23,30,78,82,81,84,88,87,91,94,93,95;
                                      ((int_pow:int->num->int)
                                       ((int_of_num:num->int)(a:num))
                                       (2 EXP (r:num) * (m:num)) ==
                                       (int_neg:int->int)
                                       ((int_of_num:num->int)1))
                                      ((int_mod:int->int->int->bool)
                                      ((int_of_num:num->int)(p:num)))
                                      ==> ~((int_pow:int->num->int)
                                            ((int_of_num:num->int)
                                            (a:num))
                                            (2 EXP (r:num) * (m:num)) ==
                                            (int_of_num:num->int)1)
                                           ((int_mod:int->int->int->bool)
                                           ((int_of_num:num->int)
                                           (p:num))) [97]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "p ==> ~q <=> ~(p /\\ q)")]),6,8,12,16,18,20,24,23,30,78,82,81,84,88,87,91,94,93,96;
                                      ((int_divides:int->int->bool)
                                       ((int_of_num:num->int)(p:num))
                                       ((int_of_num:num->int)(n:num))
                                       ==> ((int_pow:int->num->int)
                                            ((int_of_num:num->int)
                                            (a:num))
                                            (2 EXP (r:num) * (m:num)) ==
                                            (int_neg:int->int)
                                            ((int_of_num:num->int)1))
                                           ((int_mod:int->int->int->bool)
                                           ((int_of_num:num->int)
                                           (p:num))))
                                      ==> ((int_pow:int->num->int)
                                           ((int_pow:int->num->int)
                                            ((int_of_num:num->int)
                                            (a:num))
                                           (2 EXP (r:num) * (m:num)))
                                           2 ==
                                           (int_of_num:num->int)1)
                                          ((int_mod:int->int->int->bool)
                                          ((int_of_num:num->int)
                                          (p:num))) /\
                                          ~((int_pow:int->num->int)
                                            ((int_of_num:num->int)
                                            (a:num))
                                            (2 EXP (r:num) * (m:num)) ==
                                            (int_of_num:num->int)1)
                                           ((int_mod:int->int->int->bool)
                                           ((int_of_num:num->int)
                                           (p:num))) [98]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [GSYM num_divides;
  INTEGER_RULE
    (parse_term "(a:int == -- &1) (mod n) ==> (a pow 2 == &1) (mod n)")]),6,8,12,16,18,20,24,23,30,78,82,81,84,88,87,91,94,93,97;
                                      ((int_pow:int->num->int)
                                       ((int_pow:int->num->int)
                                        ((int_of_num:num->int)(a:num))
                                       (2 EXP (r:num) * (m:num)))
                                       2 ==
                                       (int_of_num:num->int)1)
                                      ((int_mod:int->int->int->bool)
                                      ((int_of_num:num->int)(p:num))) /\
                                      ~((int_pow:int->num->int)
                                        ((int_of_num:num->int)(a:num))
                                        (2 EXP (r:num) * (m:num)) ==
                                        (int_of_num:num->int)1)
                                       ((int_mod:int->int->int->bool)
                                       ((int_of_num:num->int)(p:num))) [99]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "&p:int")))
     (MATCH_MP
        (INTEGER_RULE
           (parse_term
              "(x:int == y) (mod n) ==> !p. p divides n ==> (x == y) (mod p)"))))),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,91,94,93,98;
                                      ((a:num) EXP
                                       (2 EXP (r:num) * (m:num)) EXP
                                       2 ==
                                       1)
                                      ((num_mod:num->num->num->bool)
                                      (p:num)) /\
                                      ~((a:num) EXP
                                        (2 EXP (r:num) * (m:num)) ==
                                        1)
                                       ((num_mod:num->num->num->bool)
                                       (p:num)) [100]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [num_congruent; GSYM INT_OF_NUM_POW]),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,91,94,93,99;
                                      ((a:num) EXP
                                       (2 EXP (r:num) * (m:num) +
                                        2 EXP (r:num) * (m:num)) ==
                                       1)
                                      ((num_mod:num->num->num->bool)
                                      (p:num)) /\
                                      ~((a:num) EXP
                                        (2 EXP (r:num) * (m:num)) ==
                                        1)
                                       ((num_mod:num->num->num->bool)
                                       (p:num)) [101]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXP_ADD; GSYM EXP_2]),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,91,94,93,100;
                                      ((a:num) EXP
                                       ((2 EXP (r:num) * 2) * (m:num)) ==
                                       1)
                                      ((num_mod:num->num->num->bool)
                                      (p:num)) /\
                                      ~((a:num) EXP
                                        (2 EXP (r:num) * (m:num)) ==
                                        1)
                                       ((num_mod:num->num->num->bool)
                                       (p:num)) [102]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "(a * 2) * b = a * b + a * b")]),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,91,94,93,101;
                                      ((a:num) EXP
                                       (2 EXP ((r:num) + 1) * (m:num)) ==
                                       1)
                                      ((num_mod:num->num->num->bool)
                                      (p:num)) /\
                                      ~((a:num) EXP
                                        (2 EXP (r:num) * (m:num)) ==
                                        1)
                                       ((num_mod:num->num->num->bool)
                                       (p:num)) [103]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXP_ADD; EXP_1]),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,91,94,93,102;
                                      (num_divides:num->num->bool)
                                      (2 EXP (j:num) * (i:num))
                                      (2 EXP ((r:num) + 1) * (m:num)) /\
                                      ~(num_divides:num->num->bool)
                                       (2 EXP (j:num) * (i:num))
                                       (2 EXP (r:num) * (m:num)) [104]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM ORDER_DIVIDES]),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,91,94,93,103;
                                      (j:num) = (r:num) + 1
                                      ==> ((j:num) = (r:num) + 1 \/
                                           (j:num) <= (r:num)) /\
                                          (num_divides:num->num->bool)
                                          (i:num)
                                          (m:num)
                                      ==> ~(num_divides:num->num->bool)
                                           ((order:num->num->num)
                                            (p:num)
                                           (a:num))
                                           (2 EXP (r:num) * (m:num))
                                      ==> (j:num) = (r:num) + 1 [105]
                                      proof
                                        assume (j:num) = (r:num) + 1 [106];
                                      qed
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,91,94,93,106;
                                      ~((j:num) = (r:num) + 1)
                                      ==> ((j:num) = (r:num) + 1 \/
                                           (j:num) <= (r:num)) /\
                                          (num_divides:num->num->bool)
                                          (i:num)
                                          (m:num)
                                      ==> ~(num_divides:num->num->bool)
                                           ((order:num->num->num)
                                            (p:num)
                                           (a:num))
                                           (2 EXP (r:num) * (m:num))
                                      ==> (j:num) = (r:num) + 1 [107]
                                      proof
                                        assume ~((j:num) = (r:num) + 1) [108];
                                        (num_divides:num->num->bool)
                                        (i:num)
                                        (m:num)
                                        ==> (j:num) <= (r:num)
                                        ==> (num_divides:num->num->bool)
                                            ((order:num->num->num)
                                             (p:num)
                                            (a:num))
                                            (2 EXP (r:num) * (m:num)) [109]
                                        proof
                                          assume (num_divides:num->num->bool)
                                                 (i:num)
                                                 (m:num) [110];
                                          assume (j:num) <= (r:num) [111];
                                          (num_divides:num->num->bool)
                                          (2 EXP (j:num))
                                          (2 EXP (r:num)) /\
                                          (num_divides:num->num->bool)
                                          (i:num)
                                          (m:num) [112]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [DIVIDES_EXP_LE; LE_REFL]),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,91,93,108,111,110;
                                          (num_divides:num->num->bool)
                                          (2 EXP (j:num) * (i:num))
                                          (2 EXP (r:num) * (m:num)) [113]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_MUL2),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,91,93,108,111,110,112;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (fun th -> GEN_REWRITE_TAC LAND_CONV [GSYM th])),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,91,94,93,108,111,110,113;
                                        (j:num) <= (r:num) /\
                                        (num_divides:num->num->bool)
                                        (i:num)
                                        (m:num)
                                        ==> (num_divides:num->num->bool)
                                            ((order:num->num->num)
                                             (p:num)
                                            (a:num))
                                            (2 EXP (r:num) * (m:num)) [114]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,91,94,93,108,109;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,91,94,93,108,114;
                                      ((j:num) = (r:num) + 1 \/
                                       (j:num) <= (r:num)) /\
                                      (num_divides:num->num->bool)
                                      (i:num)
                                      (m:num)
                                      ==> ~(num_divides:num->num->bool)
                                           ((order:num->num->num)
                                            (p:num)
                                           (a:num))
                                           (2 EXP (r:num) * (m:num))
                                      ==> (j:num) = (r:num) + 1 [115]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "j = r + 1")),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,91,94,93,105,107;
                                      (j:num) <= (r:num) + 1 /\
                                      (num_divides:num->num->bool)
                                      (i:num)
                                      (m:num)
                                      ==> ~(num_divides:num->num->bool)
                                           ((order:num->num->num)
                                            (p:num)
                                           (a:num))
                                           (2 EXP (r:num) * (m:num))
                                      ==> (j:num) = (r:num) + 1 [116]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "j <= r + 1 <=> j = r + 1 \\/ j <= r")]),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,91,94,93,115;
                                      (num_divides:num->num->bool)
                                      (2 EXP (j:num))
                                      (2 EXP ((r:num) + 1)) /\
                                      (num_divides:num->num->bool)
                                      (i:num)
                                      (m:num)
                                      ==> ~(num_divides:num->num->bool)
                                           ((order:num->num->num)
                                            (p:num)
                                           (a:num))
                                           (2 EXP (r:num) * (m:num))
                                      ==> (j:num) = (r:num) + 1 [117]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [DIVIDES_EXP_LE; LE_REFL]),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,91,94,93,116;
                                      ((num_coprime:num#num->bool)
                                       (2 EXP (j:num),(m:num)) /\
                                       (num_coprime:num#num->bool)
                                       (2 EXP ((r:num) + 1),(i:num))
                                       ==> (num_divides:num->num->bool)
                                           (2 EXP (j:num))
                                           (2 EXP ((r:num) + 1)) /\
                                           (num_divides:num->num->bool)
                                           (i:num)
                                           (m:num))
                                      ==> ~(num_divides:num->num->bool)
                                           (2 EXP (j:num) * (i:num))
                                           (2 EXP (r:num) * (m:num))
                                      ==> (j:num) = (r:num) + 1 [118]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [COPRIME_LEXP; COPRIME_2]),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,91,94,93,117;
                                      (num_divides:num->num->bool)
                                      (2 EXP (j:num) * (i:num))
                                      (2 EXP ((r:num) + 1) * (m:num))
                                      ==> ~(num_divides:num->num->bool)
                                           (2 EXP (j:num) * (i:num))
                                           (2 EXP (r:num) * (m:num))
                                      ==> (j:num) = (r:num) + 1 [119]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP
        (NUMBER_RULE
           (parse_term
              "e1 * m divides e2 * n\n           ==> coprime(e1:num,n) /\\ coprime(e2,m)\n                ==> e1 divides e2 /\\ m divides n"))))),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,91,94,93,118;
                                      (num_divides:num->num->bool)
                                      (2 EXP (j:num) * (i:num))
                                      (2 EXP ((r:num) + 1) * (m:num)) /\
                                      ~(num_divides:num->num->bool)
                                       (2 EXP (j:num) * (i:num))
                                       (2 EXP (r:num) * (m:num))
                                      ==> (j:num) = (r:num) + 1 [120]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMP_CONJ]),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,91,94,93,119;
                                      (j:num) = (r:num) + 1 [121] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "2 EXP j * i divides 2 EXP (r + 1) * m /\\\n        ~(2 EXP j * i divides 2 EXP r * m)")
  MP_TAC),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,91,94,93,104,120;
                                      (ODD:num->bool) (i:num)
                                      ==> 2 EXP ((r:num) + 1) * (i:num) =
                                          (order:num->num->num) (p:num)
                                          (a:num)
                                      ==> (index:num->num->num) 2
                                          ((order:num->num->num)
                                           (p:num)
                                          (a:num)) =
                                          (r:num) + 1
                                      ==> (?(d:num).
                                               (jacobi:num#num->int)
                                               ((a:num),(p:num)) =
                                               (int_pow:int->num->int)
                                               ((int_neg:int->int)
                                               ((int_of_num:num->int)1))
                                               (d:num) /\
                                               2 EXP ((r:num) + 1) *
                                               (d:num) +
                                               1 =
                                               (p:num)) [122]
                                      proof
                                        assume (ODD:num->bool) (i:num) [123];
                                        assume 2 EXP ((r:num) + 1) *
                                               (i:num) =
                                               (order:num->num->num)
                                               (p:num)
                                               (a:num) [124];
                                        assume (index:num->num->num) 2
                                               ((order:num->num->num)
                                                (p:num)
                                               (a:num)) =
                                               (r:num) + 1 [125];
                                        !(q:num).
                                            (p:num) - 1 =
                                            (order:num->num->num)
                                            (p:num)
                                            (a:num) *
                                            (q:num)
                                            ==> (?(d:num).
                                                     (jacobi:num#num->int)
                                                     ((a:num),(p:num)) =
                                                     (int_pow:int->num->int)
                                                     ((int_neg:int->int)
                                                     ((int_of_num:num->int)1))
                                                     (d:num) /\
                                                     2 EXP
                                                     ((r:num) + 1) *
                                                     (d:num) +
                                                     1 =
                                                     (p:num)) [126]
                                        proof
                                          let q be num;
                                          ~((p:num) = 0) [127]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_0]),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123;
                                          (order:num->num->num) (p:num)
                                          (a:num) *
                                          (q:num) +
                                          1 =
                                          (p:num)
                                          ==> (?(d:num).
                                                   (jacobi:num#num->int)
                                                   ((a:num),(p:num)) =
                                                   (int_pow:int->num->int)
                                                   ((int_neg:int->int)
                                                   ((int_of_num:num->int)1))
                                                   (d:num) /\
                                                   2 EXP ((r:num) + 1) *
                                                   (d:num) +
                                                   1 =
                                                   (p:num)) [128]
                                          proof
                                            assume (order:num->num->num)
                                                   (p:num)
                                                   (a:num) *
                                                   (q:num) +
                                                   1 =
                                                   (p:num) [129];
                                            (int_le:int->int->bool)
                                            ((int_of_num:num->int)3)
                                            ((int_of_num:num->int)
                                            (p:num)) [130]
                                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [INT_OF_NUM_LE; ODD_PRIME; divides; ODD_MULT]),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,129;
                                            (int_le:int->int->bool)
                                            ((int_of_num:num->int)3)
                                            ((int_of_num:num->int)
                                            (p:num)) /\
                                            (int_le:int->int->bool)
                                            ((int_pow:int->num->int)
                                             ((int_abs:int->int)
                                             ((int_of_num:num->int)1))
                                            ((i:num) * (q:num)))
                                            ((int_of_num:num->int)1) [131]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INT_ABS_NUM; INT_POW_ONE; INT_LE_REFL]),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,129,130;
                                            (int_le:int->int->bool)
                                            ((int_of_num:num->int)3)
                                            ((int_of_num:num->int)
                                            (p:num)) /\
                                            (int_le:int->int->bool)
                                            ((int_abs:int->int)
                                            ((jacobi:num#num->int)
                                            ((a:num),(p:num))))
                                            ((int_of_num:num->int)1) /\
                                            (int_le:int->int->bool)
                                            ((int_abs:int->int)
                                            ((int_pow:int->num->int)
                                             ((int_neg:int->int)
                                             ((int_of_num:num->int)1))
                                            ((i:num) * (q:num))))
                                            ((int_of_num:num->int)1) [132]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [JACOBI_BOUND; INT_ABS_POW; INT_ABS_NEG]),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,129,131;
                                            (int_lt:int->int->bool)
                                            ((int_abs:int->int)
                                            ((int_sub:int->int->int)
                                             ((jacobi:num#num->int)
                                             ((a:num),(p:num)))
                                            ((int_pow:int->num->int)
                                             ((int_neg:int->int)
                                             ((int_of_num:num->int)1))
                                            ((i:num) * (q:num)))))
                                            ((int_of_num:num->int)
                                            (p:num)) [133]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (INT_ARITH
     (parse_term
        "&3 <= p /\\ abs(x) <= &1 /\\ abs(y) <= &1 ==> abs(x - y:int) < p"))),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,129,132;
                                            (if ~(ODD:num->bool)
                                                 ((i:num) * (q:num))
                                             then (int_of_num:num->int)1
                                             else (int_neg:int->int)
                                                  ((int_of_num:num->int)1)) =
                                            (if ~(ODD:num->bool)
                                                 (q:num)
                                             then (int_of_num:num->int)1
                                             else (int_neg:int->int)
                                                  ((int_of_num:num->int)1)) [134]
                                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ODD_MULT]),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,129;
                                            (int_pow:int->num->int)
                                            ((int_neg:int->int)
                                            ((int_of_num:num->int)1))
                                            ((i:num) * (q:num)) =
                                            (int_pow:int->num->int)
                                            ((int_neg:int->int)
                                            ((int_of_num:num->int)1))
                                            (q:num) [135]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [INT_POW_NEG; INT_POW_ONE; GSYM NOT_ODD]),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,129,134;
                                            2 EXP (r:num) *
                                            (i:num) *
                                            (q:num) =
                                            (2 EXP (r:num) * (i:num)) *
                                            (q:num) [136]
                                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [MULT_AC]),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123;
                                            (2 *
                                             2 EXP (r:num) *
                                             (i:num) *
                                             (q:num)) DIV
                                            2 =
                                            (2 *
                                             2 EXP (r:num) *
                                             (i:num)) DIV
                                            2 *
                                            (q:num) [137]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [DIV_MULT; ARITH_EQ]),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,136;
                                            ((2 EXP ((r:num) + 1) *
                                              (i:num)) *
                                             (q:num)) DIV
                                            2 =
                                            (2 EXP ((r:num) + 1) *
                                             (i:num)) DIV
                                            2 *
                                            (q:num) [138]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM ADD1; EXP; GSYM MULT_ASSOC]),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,137;
                                            ((order:num->num->num)
                                             (p:num)
                                             (a:num) *
                                             (q:num)) DIV
                                            2 =
                                            (order:num->num->num)
                                            (p:num)
                                            (a:num) DIV
                                            2 *
                                            (q:num) [139]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBST1_TAC (SYM (ASSUME (parse_term "2 EXP (r + 1) * i = order p a")))),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,138;
                                            ((p:num) - 1) DIV 2 =
                                            (order:num->num->num)
                                            (p:num)
                                            (a:num) DIV
                                            2 *
                                            (q:num) [140]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) SUBST1_TAC
     (MATCH_MP (ARITH_RULE (parse_term "a + 1 = p ==> p - 1 = a"))))),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,129,139;
                                            ~((p:num) = 0 /\
                                              (a:num) EXP
                                              ((order:num->num->num)
                                               (p:num)
                                               (a:num) DIV
                                               2) =
                                              0) [141]
                                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_0]),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,129;
                                            ~((i:num) = 0) [142]
                                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ODD]),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,129;
                                            ~(2 EXP (r:num) * (i:num) =
                                              0) [143]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXP_EQ_0; MULT_EQ_0; ARITH_EQ]),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,129,142;
                                            2 * 2 EXP (r:num) * (i:num) <=
                                            2 EXP (r:num) * (i:num) \/
                                            2 EXP (r:num) * (i:num) = 0
                                            ==> (F:bool) [144]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "2 * n <= n <=> n = 0")]),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,129,143;
                                            ~(num_divides:num->num->bool)
                                             (2 *
                                              2 EXP (r:num) *
                                              (i:num))
                                             (2 EXP (r:num) * (i:num)) [145]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP DIVIDES_LE))),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,129,144;
                                            (num_divides:num->num->bool)
                                            (2 *
                                             2 EXP (r:num) *
                                             (i:num))
                                            ((2 EXP (r:num) * (i:num)) *
                                             2) [146]
                                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [MULT_AC; DIVIDES_REFL]),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,129;
                                            ~(num_divides:num->num->bool)
                                             (2 *
                                              2 EXP (r:num) *
                                              (i:num))
                                             (2 EXP (r:num) * (i:num)) /\
                                            (num_divides:num->num->bool)
                                            (2 *
                                             2 EXP (r:num) *
                                             (i:num))
                                            ((2 EXP (r:num) * (i:num)) *
                                             2) [147]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,129,145,146;
                                            ~(num_divides:num->num->bool)
                                             (2 *
                                              2 EXP (r:num) *
                                              (i:num))
                                             ((2 *
                                               2 EXP (r:num) *
                                               (i:num)) DIV
                                              2) /\
                                            (num_divides:num->num->bool)
                                            (2 *
                                             2 EXP (r:num) *
                                             (i:num))
                                            ((2 *
                                              2 EXP (r:num) *
                                              (i:num)) DIV
                                             2 *
                                             2) [148]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [DIV_MULT; ARITH_EQ]),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,129,147;
                                            ~(num_divides:num->num->bool)
                                             (2 EXP ((r:num) + 1) *
                                              (i:num))
                                             ((2 EXP ((r:num) + 1) *
                                               (i:num)) DIV
                                              2) /\
                                            (num_divides:num->num->bool)
                                            (2 EXP ((r:num) + 1) *
                                             (i:num))
                                            ((2 EXP ((r:num) + 1) *
                                              (i:num)) DIV
                                             2 *
                                             2) [149]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM ADD1; EXP; GSYM MULT_ASSOC]),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,129,148;
                                            ~(num_divides:num->num->bool)
                                             ((order:num->num->num)
                                              (p:num)
                                             (a:num))
                                             ((order:num->num->num)
                                              (p:num)
                                              (a:num) DIV
                                              2) /\
                                            (num_divides:num->num->bool)
                                            ((order:num->num->num)
                                             (p:num)
                                            (a:num))
                                            ((order:num->num->num)
                                             (p:num)
                                             (a:num) DIV
                                             2 *
                                             2) [150]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBST1_TAC (SYM (ASSUME (parse_term "2 EXP (r + 1) * i = order p a")))),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,129,149;
                                            ~((p:num) = 0 /\
                                              (a:num) EXP
                                              ((order:num->num->num)
                                               (p:num)
                                               (a:num) DIV
                                               2) =
                                              0) /\
                                            ~(num_divides:num->num->bool)
                                             ((order:num->num->num)
                                              (p:num)
                                             (a:num))
                                             ((order:num->num->num)
                                              (p:num)
                                              (a:num) DIV
                                              2) /\
                                            (num_divides:num->num->bool)
                                            ((order:num->num->num)
                                             (p:num)
                                            (a:num))
                                            ((order:num->num->num)
                                             (p:num)
                                             (a:num) DIV
                                             2 *
                                             2) [151]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,129,141,150;
                                            (num_divides:num->num->bool)
                                            ((order:num->num->num)
                                             (p:num)
                                            (a:num))
                                            ((order:num->num->num)
                                             (p:num)
                                             (a:num) DIV
                                             2 *
                                             2) =
                                            ((num_divides:num->num->bool)
                                             ((order:num->num->num)
                                              (p:num)
                                             (a:num))
                                             ((order:num->num->num)
                                              (p:num)
                                              (a:num) DIV
                                              2) \/
                                             (p:num) = 0 /\
                                             (a:num) EXP
                                             ((order:num->num->num)
                                              (p:num)
                                              (a:num) DIV
                                              2) =
                                             0 \/
                                             (num_divides:num->num->bool)
                                             (p:num)
                                             ((a:num) EXP
                                              ((order:num->num->num)
                                               (p:num)
                                               (a:num) DIV
                                               2) +
                                              1))
                                            ==> (num_divides:num->num->bool)
                                                (p:num)
                                                ((a:num) EXP
                                                 ((order:num->num->num)
                                                  (p:num)
                                                  (a:num) DIV
                                                  2) +
                                                 1) [152]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "~r /\\ ~q /\\ p ==> (p <=> q \\/ r \\/ s) ==> s"))),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,129,151;
                                            ((a:num) EXP
                                             ((order:num->num->num)
                                              (p:num)
                                              (a:num) DIV
                                              2 *
                                              2) ==
                                             1)
                                            ((num_mod:num->num->num->bool)
                                            (p:num)) =
                                            (((a:num) EXP
                                              ((order:num->num->num)
                                               (p:num)
                                               (a:num) DIV
                                               2) ==
                                              1)
                                             ((num_mod:num->num->num->bool)
                                             (p:num)) \/
                                             (p:num) = 0 /\
                                             (a:num) EXP
                                             ((order:num->num->num)
                                              (p:num)
                                              (a:num) DIV
                                              2) =
                                             0 \/
                                             (num_divides:num->num->bool)
                                             (p:num)
                                             ((a:num) EXP
                                              ((order:num->num->num)
                                               (p:num)
                                               (a:num) DIV
                                               2) +
                                              1))
                                            ==> (num_divides:num->num->bool)
                                                (p:num)
                                                ((a:num) EXP
                                                 ((order:num->num->num)
                                                  (p:num)
                                                  (a:num) DIV
                                                  2) +
                                                 1) [153]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ORDER_DIVIDES]),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,129,152;
                                            ((a:num) EXP
                                             ((order:num->num->num)
                                              (p:num)
                                              (a:num) DIV
                                              2) EXP
                                             2 ==
                                             1)
                                            ((num_mod:num->num->num->bool)
                                            (p:num)) =
                                            (((a:num) EXP
                                              ((order:num->num->num)
                                               (p:num)
                                               (a:num) DIV
                                               2) ==
                                              1)
                                             ((num_mod:num->num->num->bool)
                                             (p:num)) \/
                                             ((a:num) EXP
                                              ((order:num->num->num)
                                               (p:num)
                                               (a:num) DIV
                                               2) ==
                                              (p:num) - 1)
                                             ((num_mod:num->num->num->bool)
                                             (p:num)))
                                            ==> (int_divides:int->int->bool)
                                                ((int_of_num:num->int)
                                                (p:num))
                                                ((int_of_num:num->int)
                                                ((a:num) EXP
                                                 ((order:num->num->num)
                                                  (p:num)
                                                  (a:num) DIV
                                                  2) +
                                                 1)) [154]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONG_MINUS1; EXP_EXP; GSYM num_divides]),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,129,153;
                                            ((prime:num->bool) (p:num) /\
                                             ~((p:num) = 2)
                                             ==> ((a:num) EXP
                                                  ((order:num->num->num)
                                                   (p:num)
                                                   (a:num) DIV
                                                   2) EXP
                                                  2 ==
                                                  1)
                                                 ((num_mod:num->num->num->bool)
                                                 ((p:num) EXP 1)) =
                                                 (((a:num) EXP
                                                   ((order:num->num->num)
                                                    (p:num)
                                                    (a:num) DIV
                                                    2) ==
                                                   1)
                                                  ((num_mod:num->num->num->bool)
                                                  ((p:num) EXP 1)) \/
                                                  ((a:num) EXP
                                                   ((order:num->num->num)
                                                    (p:num)
                                                    (a:num) DIV
                                                    2) ==
                                                   (p:num) EXP 1 - 1)
                                                  ((num_mod:num->num->num->bool)
                                                  ((p:num) EXP 1))))
                                            ==> (int_divides:int->int->bool)
                                                ((int_of_num:num->int)
                                                (p:num))
                                                ((int_add:int->int->int)
                                                 ((int_pow:int->num->int)
                                                  ((int_of_num:num->int)
                                                  (a:num))
                                                 ((order:num->num->num)
                                                  (p:num)
                                                  (a:num) DIV
                                                  2))
                                                ((int_of_num:num->int)1)) [155]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [EXP_1; INT_OF_NUM_ADD; INT_OF_NUM_POW]),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,129,154;
                                            (int_divides:int->int->bool)
                                            ((int_of_num:num->int)
                                            (p:num))
                                            ((int_add:int->int->int)
                                             ((int_pow:int->num->int)
                                              ((int_of_num:num->int)
                                              (a:num))
                                             ((order:num->num->num)
                                              (p:num)
                                              (a:num) DIV
                                              2))
                                            ((int_of_num:num->int)1)) [156]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "p:num";
     parse_term "1";
     parse_term "a EXP (order p a DIV 2)"] CONG_SQUARE_1_PRIME_POWER)),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,129,155;
                                            ((int_pow:int->num->int)
                                             ((int_of_num:num->int)
                                             (a:num))
                                             ((order:num->num->num)
                                              (p:num)
                                              (a:num) DIV
                                              2) ==
                                             (int_neg:int->int)
                                             ((int_of_num:num->int)1))
                                            ((int_mod:int->int->int->bool)
                                            ((int_of_num:num->int)
                                            (p:num))) [157]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [INTEGER_RULE
     (parse_term "(a:int == -- &1) (mod p) <=> p divides (a + &1)")]),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,129,156;
                                            ((int_pow:int->num->int)
                                             ((int_pow:int->num->int)
                                              ((int_of_num:num->int)
                                              (a:num))
                                             ((order:num->num->num)
                                              (p:num)
                                              (a:num) DIV
                                              2))
                                             (q:num) ==
                                             (int_pow:int->num->int)
                                             ((int_neg:int->int)
                                             ((int_of_num:num->int)1))
                                             (q:num))
                                            ((int_mod:int->int->int->bool)
                                            ((int_of_num:num->int)
                                            (p:num))) [158]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INT_CONG_POW),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,129,157;
                                            ((int_pow:int->num->int)
                                             ((int_of_num:num->int)
                                             (a:num))
                                             ((order:num->num->num)
                                              (p:num)
                                              (a:num) DIV
                                              2 *
                                              (q:num)) ==
                                             (int_pow:int->num->int)
                                             ((int_neg:int->int)
                                             ((int_of_num:num->int)1))
                                             (q:num))
                                            ((int_mod:int->int->int->bool)
                                            ((int_of_num:num->int)
                                            (p:num))) [159]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM INT_POW_POW]),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,129,158;
                                            ((int_pow:int->num->int)
                                             ((int_of_num:num->int)
                                             (a:num))
                                             (((p:num) - 1) DIV 2) ==
                                             (int_pow:int->num->int)
                                             ((int_neg:int->int)
                                             ((int_of_num:num->int)1))
                                             (q:num))
                                            ((int_mod:int->int->int->bool)
                                            ((int_of_num:num->int)
                                            (p:num))) [160]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(p - 1) DIV 2 = order p a DIV 2 * q") SUBST1_TAC),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,129,140,159;
                                            ((int_pow:int->num->int)
                                             ((int_of_num:num->int)
                                             (a:num))
                                             (((p:num) - 1) DIV 2) ==
                                             (int_pow:int->num->int)
                                             ((int_neg:int->int)
                                             ((int_of_num:num->int)1))
                                             ((i:num) * (q:num)))
                                            ((int_mod:int->int->int->bool)
                                            ((int_of_num:num->int)
                                            (p:num))) [161]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(-- &1:int) pow (i * q) = -- &1 pow q") SUBST1_TAC),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,129,135,160;
                                            ((jacobi:num#num->int)
                                             ((a:num),(p:num)) ==
                                             (int_pow:int->num->int)
                                             ((int_of_num:num->int)
                                             (a:num))
                                             (((p:num) - 1) DIV 2))
                                            ((int_mod:int->int->int->bool)
                                            ((int_of_num:num->int)
                                            (p:num))) /\
                                            ((int_pow:int->num->int)
                                             ((int_of_num:num->int)
                                             (a:num))
                                             (((p:num) - 1) DIV 2) ==
                                             (int_pow:int->num->int)
                                             ((int_neg:int->int)
                                             ((int_of_num:num->int)1))
                                             ((i:num) * (q:num)))
                                            ((int_mod:int->int->int->bool)
                                            ((int_of_num:num->int)
                                            (p:num))) [162]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [JACOBI_EULER]),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,129,161;
                                            ?(y:int).
                                                ((jacobi:num#num->int)
                                                 ((a:num),(p:num)) ==
                                                 (y:int))
                                                ((int_mod:int->int->int->bool)
                                                ((int_of_num:num->int)
                                                (p:num))) /\
                                                ((y:int) ==
                                                 (int_pow:int->num->int)
                                                 ((int_neg:int->int)
                                                 ((int_of_num:num->int)1))
                                                 ((i:num) * (q:num)))
                                                ((int_mod:int->int->int->bool)
                                                ((int_of_num:num->int)
                                                (p:num))) [163]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(&a:int) pow ((p - 1) DIV 2)")),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,129,162;
                                            ((jacobi:num#num->int)
                                             ((a:num),(p:num)) ==
                                             (int_pow:int->num->int)
                                             ((int_neg:int->int)
                                             ((int_of_num:num->int)1))
                                             ((i:num) * (q:num)))
                                            ((int_mod:int->int->int->bool)
                                            ((int_of_num:num->int)
                                            (p:num))) [164]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INT_CONG_TRANS),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,129,163;
                                            (int_lt:int->int->bool)
                                            ((int_abs:int->int)
                                            ((int_sub:int->int->int)
                                             ((jacobi:num#num->int)
                                             ((a:num),(p:num)))
                                            ((int_pow:int->num->int)
                                             ((int_neg:int->int)
                                             ((int_of_num:num->int)1))
                                            ((i:num) * (q:num)))))
                                            ((int_of_num:num->int)
                                            (p:num)) /\
                                            ((jacobi:num#num->int)
                                             ((a:num),(p:num)) ==
                                             (int_pow:int->num->int)
                                             ((int_neg:int->int)
                                             ((int_of_num:num->int)1))
                                             ((i:num) * (q:num)))
                                            ((int_mod:int->int->int->bool)
                                            ((int_of_num:num->int)
                                            (p:num))) [165]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,129,133,164;
                                            ?(n:int).
                                                (int_lt:int->int->bool)
                                                ((int_abs:int->int)
                                                ((int_sub:int->int->int)
                                                 ((jacobi:num#num->int)
                                                 ((a:num),(p:num)))
                                                ((int_pow:int->num->int)
                                                 ((int_neg:int->int)
                                                 ((int_of_num:num->int)1))
                                                ((i:num) * (q:num)))))
                                                (n:int) /\
                                                ((jacobi:num#num->int)
                                                 ((a:num),(p:num)) ==
                                                 (int_pow:int->num->int)
                                                 ((int_neg:int->int)
                                                 ((int_of_num:num->int)1))
                                                 ((i:num) * (q:num)))
                                                ((int_mod:int->int->int->bool)
                                                (n:int)) [166]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&p:int")),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,129,165;
                                            (jacobi:num#num->int)
                                            ((a:num),(p:num)) =
                                            (int_pow:int->num->int)
                                            ((int_neg:int->int)
                                            ((int_of_num:num->int)1))
                                            ((i:num) * (q:num)) [167]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INT_CONG_IMP_EQ),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,129,166;
                                            (jacobi:num#num->int)
                                            ((a:num),(p:num)) =
                                            (int_pow:int->num->int)
                                            ((int_neg:int->int)
                                            ((int_of_num:num->int)1))
                                            ((i:num) * (q:num)) /\
                                            2 EXP ((r:num) + 1) *
                                            (i:num) *
                                            (q:num) +
                                            1 =
                                            (p:num) [168]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MULT_ASSOC]),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,129,167;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "i * q:num")),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,129,168;
                                          (~((p:num) = 0)
                                           ==> (order:num->num->num)
                                               (p:num)
                                               (a:num) *
                                               (q:num) +
                                               1 =
                                               (p:num))
                                          ==> (?(d:num).
                                                   (jacobi:num#num->int)
                                                   ((a:num),(p:num)) =
                                                   (int_pow:int->num->int)
                                                   ((int_neg:int->int)
                                                   ((int_of_num:num->int)1))
                                                   (d:num) /\
                                                   2 EXP ((r:num) + 1) *
                                                   (d:num) +
                                                   1 =
                                                   (p:num)) [169]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,127,128;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP
        (ARITH_RULE (parse_term "p - 1 = d ==> ~(p = 0) ==> d + 1 = p"))))),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,169;
                                        !(x:num).
                                            (p:num) - 1 =
                                            (order:num->num->num)
                                            (p:num)
                                            (a:num) *
                                            (x:num)
                                            ==> (?(d:num).
                                                     (jacobi:num#num->int)
                                                     ((a:num),(p:num)) =
                                                     (int_pow:int->num->int)
                                                     ((int_neg:int->int)
                                                     ((int_of_num:num->int)1))
                                                     (d:num) /\
                                                     2 EXP
                                                     ((r:num) + 1) *
                                                     (d:num) +
                                                     1 =
                                                     (p:num)) [170]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "q:num")),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,126;
                                        ((num_coprime:num#num->bool)
                                         ((p:num),(a:num))
                                         ==> (num_divides:num->num->bool)
                                             ((order:num->num->num)
                                              (p:num)
                                             (a:num))
                                             ((phi:num->num) (p:num)))
                                        ==> (?(d:num).
                                                 (jacobi:num#num->int)
                                                 ((a:num),(p:num)) =
                                                 (int_pow:int->num->int)
                                                 ((int_neg:int->int)
                                                 ((int_of_num:num->int)1))
                                                 (d:num) /\
                                                 2 EXP ((r:num) + 1) *
                                                 (d:num) +
                                                 1 =
                                                 (p:num)) [171]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [PHI_PRIME; divides; LEFT_IMP_EXISTS_THM]),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,170;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPECL [parse_term "a:num"; parse_term "p:num"] ORDER_DIVIDES_PHI)),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,125,124,123,171;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "j = r + 1") SUBST_ALL_TAC),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,91,94,93,121,122;
                                    2 EXP (j:num) * (i:num) =
                                    (order:num->num->num) (p:num)
                                    (a:num) /\
                                    (ODD:num->bool) (i:num)
                                    ==> (?(d:num).
                                             (jacobi:num#num->int)
                                             ((a:num),(p:num)) =
                                             (int_pow:int->num->int)
                                             ((int_neg:int->int)
                                             ((int_of_num:num->int)1))
                                             (d:num) /\
                                             2 EXP ((r:num) + 1) *
                                             (d:num) +
                                             1 =
                                             (p:num)) [172]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,91,92;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ORDER_EQ_0; ARITH_EQ; DIVIDES_2; NOT_EVEN]),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,91,172;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "j = index 2 (order p a)")),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,90;
                                (?(m:num).
                                     2 EXP
                                     (index:num->num->num) 2
                                     ((order:num->num->num) (p:num)
                                     (a:num)) *
                                     (m:num) =
                                     (order:num->num->num) (p:num)
                                     (a:num) /\
                                     ((order:num->num->num) (p:num)
                                      (a:num) =
                                      0 \/
                                      2 = 1 \/
                                      ~(num_divides:num->num->bool) 2
                                       (m:num)))
                                ==> (?(d:num).
                                         (jacobi:num#num->int)
                                         ((a:num),(p:num)) =
                                         (int_pow:int->num->int)
                                         ((int_neg:int->int)
                                         ((int_of_num:num->int)1))
                                         (d:num) /\
                                         2 EXP ((r:num) + 1) * (d:num) +
                                         1 =
                                         (p:num)) [173]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "i:num") MP_TAC)),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,89;
                                ?(d:num).
                                    (jacobi:num#num->int)
                                    ((a:num),(p:num)) =
                                    (int_pow:int->num->int)
                                    ((int_neg:int->int)
                                    ((int_of_num:num->int)1))
                                    (d:num) /\
                                    2 EXP ((r:num) + 1) * (d:num) + 1 =
                                    (p:num) [174]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPECL [parse_term "order p a"; parse_term "2"] INDEX_DECOMPOSITION)),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,173;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),6,8,12,16,18,20,24,23,30,78,77,82,81,84,88,87,174;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "ODD p /\\ ~(p = 2)") STRIP_ASSUME_TAC),6,8,12,16,18,20,24,23,30,78,77,82,81,84,85,86;
                            ((num_divides:num->num->bool) (p:num)
                             (n:num)
                             ==> (num_coprime:num#num->bool)
                                 ((p:num),(a:num)))
                            ==> (?(d:num).
                                     (jacobi:num#num->int)
                                     ((a:num),(p:num)) =
                                     (int_pow:int->num->int)
                                     ((int_neg:int->int)
                                     ((int_of_num:num->int)1))
                                     (d:num) /\
                                     2 EXP ((r:num) + 1) * (d:num) + 1 =
                                     (p:num)) [175]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,8,12,16,18,20,24,23,30,78,77,82,81,83;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "p:num")))
     (MATCH_MP
        (NUMBER_RULE
           (parse_term
              "coprime(a:num,n) ==> !p. p divides n ==> coprime(p,a)"))))),6,8,12,16,18,20,24,23,30,78,77,82,81,175;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,8,12,16,18,20,24,23,30,78,77,80;
                        !(d:num->num).
                            (!(p:num).
                                 (prime:num->bool) (p:num) /\
                                 (num_divides:num->num->bool) (p:num)
                                 (n:num)
                                 ==> (jacobi:num#num->int)
                                     ((a:num),(p:num)) =
                                     (int_pow:int->num->int)
                                     ((int_neg:int->int)
                                     ((int_of_num:num->int)1))
                                     ((d:num->num) (p:num)) /\
                                     2 EXP ((r:num) + 1) *
                                     (d:num->num) (p:num) +
                                     1 =
                                     (p:num))
                            ==> ((jacobi:num#num->int)
                                 ((a:num),(n:num)) ==
                                 (int_pow:int->num->int)
                                 ((int_of_num:num->int)(a:num))
                                 (2 EXP ((e:num) - 1) * (m:num)))
                                ((int_mod:int->int->int->bool)
                                ((int_of_num:num->int)(n:num))) [176]
                        proof
                          let d be num->num;
                          (!(p:num).
                               (prime:num->bool) (p:num) /\
                               (num_divides:num->num->bool) (p:num)
                               (n:num)
                               ==> 2 EXP ((r:num) + 1) *
                                   (d:num->num) (p:num) +
                                   1 =
                                   (p:num))
                          ==> (!(p:num).
                                   (prime:num->bool) (p:num) /\
                                   (num_divides:num->num->bool) (p:num)
                                   (n:num)
                                   ==> (jacobi:num#num->int)
                                       ((a:num),(p:num)) =
                                       (int_pow:int->num->int)
                                       ((int_neg:int->int)
                                       ((int_of_num:num->int)1))
                                       ((d:num->num) (p:num)))
                          ==> ((jacobi:num#num->int) ((a:num),(n:num)) ==
                               (int_pow:int->num->int)
                               ((int_of_num:num->int)(a:num))
                               (2 EXP ((e:num) - 1) * (m:num)))
                              ((int_mod:int->int->int->bool)
                              ((int_of_num:num->int)(n:num))) [177]
                          proof
                            assume !(p:num).
                                       (prime:num->bool) (p:num) /\
                                       (num_divides:num->num->bool)
                                       (p:num)
                                       (n:num)
                                       ==> 2 EXP ((r:num) + 1) *
                                           (d:num->num) (p:num) +
                                           1 =
                                           (p:num) [178];
                            assume !(p:num).
                                       (prime:num->bool) (p:num) /\
                                       (num_divides:num->num->bool)
                                       (p:num)
                                       (n:num)
                                       ==> (jacobi:num#num->int)
                                           ((a:num),(p:num)) =
                                           (int_pow:int->num->int)
                                           ((int_neg:int->int)
                                           ((int_of_num:num->int)1))
                                           ((d:num->num) (p:num)) [179];
                            ((FINITE:(num->bool)->bool)
                             {(p:num) | (prime:num->bool) (p:num) /\
                                        (num_divides:num->num->bool)
                                        (p:num)
                                        (n:num)}
                             ==> ((nproduct:(num->bool)->(num->num)->num)
                                  {(p:num) | (prime:num->bool) (p:num) /\
                                             (num_divides:num->num->bool)
                                             (p:num)
                                             (n:num)}
                                  (\(x:num).
                                       (2 EXP ((r:num) + 1) *
                                        (d:num->num) (x:num) +
                                        1) EXP
                                       (index:num->num->num) (x:num)
                                       (n:num)) ==
                                  2 EXP ((r:num) + 1) *
                                  (nsum:(num->bool)->(num->num)->num)
                                  {(p:num) | (prime:num->bool) (p:num) /\
                                             (num_divides:num->num->bool)
                                             (p:num)
                                             (n:num)}
                                  (\(x:num).
                                       (index:num->num->num) (x:num)
                                       (n:num) *
                                       (d:num->num) (x:num)) +
                                  1)
                                 ((num_mod:num->num->num->bool)
                                 (2 EXP ((r:num) + 2))))
                            ==> ((n:num) ==
                                 2 EXP ((r:num) + 1) *
                                 (nsum:(num->bool)->(num->num)->num)
                                 {(p:num) | (prime:num->bool) (p:num) /\
                                            (num_divides:num->num->bool)
                                            (p:num)
                                            (n:num)}
                                 (\(p:num).
                                      (index:num->num->num) (p:num)
                                      (n:num) *
                                      (d:num->num) (p:num)) +
                                 1)
                                ((num_mod:num->num->num->bool)
                                (2 EXP ((r:num) + 2))) [180]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [FINITE_SPECIAL_DIVISORS; PRIME_FACTORIZATION]),6,8,12,16,18,20,24,23,30,78,77,179,178;
                            ((r:num) + 2 <= ((r:num) + 1) * 2 /\
                             (FINITE:(num->bool)->bool)
                             {(p:num) | (prime:num->bool) (p:num) /\
                                        (num_divides:num->num->bool)
                                        (p:num)
                                        (n:num)}
                             ==> ((nproduct:(num->bool)->(num->num)->num)
                                  {(p:num) | (prime:num->bool) (p:num) /\
                                             (num_divides:num->num->bool)
                                             (p:num)
                                             (n:num)}
                                  (\(x:num).
                                       (2 EXP ((r:num) + 1) *
                                        (d:num->num) (x:num) +
                                        1) EXP
                                       (index:num->num->num) (x:num)
                                       (n:num)) ==
                                  2 EXP ((r:num) + 1) *
                                  (nsum:(num->bool)->(num->num)->num)
                                  {(p:num) | (prime:num->bool) (p:num) /\
                                             (num_divides:num->num->bool)
                                             (p:num)
                                             (n:num)}
                                  (\(x:num).
                                       (index:num->num->num) (x:num)
                                       (n:num) *
                                       (d:num->num) (x:num)) +
                                  1)
                                 ((num_mod:num->num->num->bool)
                                 (2 EXP ((r:num) + 2))))
                            ==> ((n:num) ==
                                 2 EXP ((r:num) + 1) *
                                 (nsum:(num->bool)->(num->num)->num)
                                 {(p:num) | (prime:num->bool) (p:num) /\
                                            (num_divides:num->num->bool)
                                            (p:num)
                                            (n:num)}
                                 (\(p:num).
                                      (index:num->num->num) (p:num)
                                      (n:num) *
                                      (d:num->num) (p:num)) +
                                 1)
                                ((num_mod:num->num->num->bool)
                                (2 EXP ((r:num) + 2))) [181]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "r + 2 <= (r + 1) * 2")]),6,8,12,16,18,20,24,23,30,78,77,179,178,180;
                            ((num_divides:num->num->bool)
                             (2 EXP ((r:num) + 2))
                             (2 EXP ((r:num) + 1) EXP 2) /\
                             (FINITE:(num->bool)->bool)
                             {(p:num) | (prime:num->bool) (p:num) /\
                                        (num_divides:num->num->bool)
                                        (p:num)
                                        (n:num)}
                             ==> ((nproduct:(num->bool)->(num->num)->num)
                                  {(p:num) | (prime:num->bool) (p:num) /\
                                             (num_divides:num->num->bool)
                                             (p:num)
                                             (n:num)}
                                  (\(i:num).
                                       (2 EXP ((r:num) + 1) *
                                        (d:num->num) (i:num) +
                                        1) EXP
                                       (\(p:num).
                                            (index:num->num->num)
                                            (p:num)
                                            (n:num))
                                       (i:num)) ==
                                  2 EXP ((r:num) + 1) *
                                  (nsum:(num->bool)->(num->num)->num)
                                  {(p:num) | (prime:num->bool) (p:num) /\
                                             (num_divides:num->num->bool)
                                             (p:num)
                                             (n:num)}
                                  (\(i:num).
                                       (\(p:num).
                                            (index:num->num->num)
                                            (p:num)
                                            (n:num))
                                       (i:num) *
                                       (d:num->num) (i:num)) +
                                  1)
                                 ((num_mod:num->num->num->bool)
                                 (2 EXP ((r:num) + 2))))
                            ==> ((n:num) ==
                                 2 EXP ((r:num) + 1) *
                                 (nsum:(num->bool)->(num->num)->num)
                                 {(p:num) | (prime:num->bool) (p:num) /\
                                            (num_divides:num->num->bool)
                                            (p:num)
                                            (n:num)}
                                 (\(p:num).
                                      (index:num->num->num) (p:num)
                                      (n:num) *
                                      (d:num->num) (p:num)) +
                                 1)
                                ((num_mod:num->num->num->bool)
                                (2 EXP ((r:num) + 2))) [182]
                              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [EXP_EXP; DIVIDES_EXP_LE; LE_REFL])),6,8,12,16,18,20,24,23,30,78,77,179,178,181;
                            ((n:num) ==
                             2 EXP ((r:num) + 1) *
                             (nsum:(num->bool)->(num->num)->num)
                             {(p:num) | (prime:num->bool) (p:num) /\
                                        (num_divides:num->num->bool)
                                        (p:num)
                                        (n:num)}
                             (\(p:num).
                                  (index:num->num->num) (p:num) (n:num) *
                                  (d:num->num) (p:num)) +
                             1)
                            ((num_mod:num->num->num->bool)
                            (2 EXP ((r:num) + 2))) [183]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let lemma0 =\n  prove\n    ((parse_term\n        \"!x m n (k:A->bool).\\n          n divides m EXP 2 /\\\\ FINITE k\\n          ==> (nproduct k (\\\\i. m * x i + 1) == m * nsum k x + 1) (mod n)\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (then_\n                           (then_\n                              (then_\n                                 (REWRITE_TAC\n                                    [IMP_CONJ; RIGHT_FORALL_IMP_THM])\n                                 (REPEAT GEN_TAC)) STRIP_TAC)\n                           (MATCH_MP_TAC FINITE_INDUCT_STRONG))\n                        (SIMP_TAC\n                           [NPRODUCT_CLAUSES;\n                           NSUM_CLAUSES;\n                           ADD_CLAUSES;\n                           MULT_CLAUSES])) (REWRITE_TAC [CONG_REFL]))\n                  (MAP_EVERY X_GEN_TAC\n                     [parse_term \"a:A\"; parse_term \"s:A->bool\"]))\n               (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC (K ALL_TAC))))\n            (POP_ASSUM MP_TAC)) (CONV_TAC NUMBER_RULE))) in\nlet lemma1 =\n  prove\n    ((parse_term\n        \"!x k m n (s:A->bool).\\n          n divides m EXP 2 /\\\\ FINITE s\\n          ==> (nproduct s (\\\\i. (m * x i + 1) EXP k i) ==\\n               m * nsum s (\\\\i. k i * x i) + 1) (mod n)\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (then_\n                           (then_\n                              (then_\n                                 (then_\n                                    (then_ (REPEAT STRIP_TAC)\n                                       (MATCH_MP_TAC CONG_TRANS))\n                                    (EXISTS_TAC\n                                       (parse_term\n                                          \"nproduct s (\\\\i:A. m * k i * x i + 1)\")))\n                                 (ASM_SIMP_TAC [lemma0]))\n                              (MATCH_MP_TAC CONG_NPRODUCT))\n                           (ASM_REWRITE_TAC []))\n                        (X_GEN_TAC (parse_term \"i:A\"))) DISCH_TAC)\n                  (ONCE_REWRITE_TAC\n                     [MESON [CARD_NUMSEG_1]\n                        (parse_term \"a EXP k = a EXP CARD(1..k)\")]))\n               (SIMP_TAC [GSYM NPRODUCT_CONST; FINITE_NUMSEG]))\n            (W\n               ((o)\n                  ((o)\n                     ((o)\n                        ((o) MP_TAC\n                           (PART_MATCH ((o) ((o) lhand rator) rand) lemma0))\n                        lhand) rator) snd)))\n         (ASM_SIMP_TAC [FINITE_NUMSEG; NSUM_CONST; CARD_NUMSEG_1]))) in\nMP_TAC\n  (ISPECL\n     [parse_term \"d:num->num\";\n     parse_term \"\\\\p. index p n\";\n     parse_term \"2 EXP (r + 1)\";\n     parse_term \"2 EXP (r + 2)\";\n     parse_term \"{p | prime p /\\\\ p divides n}\"] lemma1)"),6,8,12,16,18,20,24,23,30,78,77,179,178,182;
                            ((n:num) ==
                             2 EXP ((r:num) + 1) *
                             (nsum:(num->bool)->(num->num)->num)
                             {(p:num) | (prime:num->bool) (p:num) /\
                                        (num_divides:num->num->bool)
                                        (p:num)
                                        (n:num)}
                             (\(p:num).
                                  (index:num->num->num) (p:num) (n:num) *
                                  (d:num->num) (p:num)) +
                             1)
                            ((num_mod:num->num->num->bool)
                            (2 EXP (SUC:num->num) ((r:num) + 1))) [184]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "SUC(r + 1) = r + 2")]),6,8,12,16,18,20,24,23,30,78,77,179,178,183;
                            ((n:num) ==
                             2 EXP ((r:num) + 1) *
                             (nsum:(num->bool)->(num->num)->num)
                             {(p:num) | (prime:num->bool) (p:num) /\
                                        (num_divides:num->num->bool)
                                        (p:num)
                                        (n:num)}
                             (\(p:num).
                                  (index:num->num->num) (p:num) (n:num) *
                                  (d:num->num) (p:num)) +
                             1)
                            ((num_mod:num->num->num->bool)
                            (2 EXP ((r:num) + 1) * 2)) [185]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ONCE_REWRITE_RULE [MULT_SYM] (GSYM (CONJUNCT2 EXP))]),6,8,12,16,18,20,24,23,30,78,77,179,178,184;
                            ((n:num) - 1 + 1 ==
                             2 EXP ((r:num) + 1) *
                             (nsum:(num->bool)->(num->num)->num)
                             {(p:num) | (prime:num->bool) (p:num) /\
                                        (num_divides:num->num->bool)
                                        (p:num)
                                        (n:num)}
                             (\(p:num).
                                  (index:num->num->num) (p:num) (n:num) *
                                  (d:num->num) (p:num)) +
                             1)
                            ((num_mod:num->num->num->bool)
                            (2 EXP ((r:num) + 1) * 2)) [186]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "~(n = 0) ==> n - 1 + 1 = n")]),6,8,12,16,18,20,24,23,30,78,77,179,178,185;
                            (2 EXP ((r:num) + 1) *
                             (nsum:(num->bool)->(num->num)->num)
                             {(p:num) | (prime:num->bool) (p:num) /\
                                        (num_divides:num->num->bool)
                                        (p:num)
                                        (n:num)}
                             (\(p:num).
                                  (index:num->num->num) (p:num) (n:num) *
                                  (d:num->num) (p:num)) ==
                             (n:num) - 1)
                            ((num_mod:num->num->num->bool)
                            (2 EXP ((r:num) + 1) * 2)) [187]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (NUMBER_RULE (parse_term "(x + 1 == y + 1) (mod n) ==> (y == x) (mod n)"))),6,8,12,16,18,20,24,23,30,78,77,179,178,186;
                            (2 EXP ((r:num) + 1) *
                             (nsum:(num->bool)->(num->num)->num)
                             {(p:num) | (prime:num->bool) (p:num) /\
                                        (num_divides:num->num->bool)
                                        (p:num)
                                        (n:num)}
                             (\(p:num).
                                  (index:num->num->num) (p:num) (n:num) *
                                  (d:num->num) (p:num)) ==
                             2 EXP
                             (((r:num) + 1) + (e:num) - (r:num) - 1) *
                             (m:num))
                            ((num_mod:num->num->num->bool)
                            (2 EXP ((r:num) + 1) * 2)) [188]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "r < e ==> (r + 1) + e - r - 1 = e")]),6,8,12,16,18,20,24,23,30,78,77,179,178,187;
                            (2 EXP ((r:num) + 1) *
                             (nsum:(num->bool)->(num->num)->num)
                             {(p:num) | (prime:num->bool) (p:num) /\
                                        (num_divides:num->num->bool)
                                        (p:num)
                                        (n:num)}
                             (\(p:num).
                                  (index:num->num->num) (p:num) (n:num) *
                                  (d:num->num) (p:num)) ==
                             2 EXP ((r:num) + 1) *
                             2 EXP ((e:num) - (r:num) - 1) *
                             (m:num))
                            ((num_mod:num->num->num->bool)
                            (2 EXP ((r:num) + 1) * 2)) /\
                            ~(2 EXP ((r:num) + 1) = 0) [189]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXP_EQ_0; ARITH_EQ; MULT_ASSOC; GSYM EXP_ADD]),6,8,12,16,18,20,24,23,30,78,77,179,178,188;
                            ?(a:num).
                                ((a:num) *
                                 (nsum:(num->bool)->(num->num)->num)
                                 {(p:num) | (prime:num->bool) (p:num) /\
                                            (num_divides:num->num->bool)
                                            (p:num)
                                            (n:num)}
                                 (\(p:num).
                                      (index:num->num->num) (p:num)
                                      (n:num) *
                                      (d:num->num) (p:num)) ==
                                 (a:num) *
                                 2 EXP ((e:num) - (r:num) - 1) *
                                 (m:num))
                                ((num_mod:num->num->num->bool)
                                ((a:num) * 2)) /\
                                ~((a:num) = 0) [190]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "2 EXP (r + 1)")),6,8,12,16,18,20,24,23,30,78,77,179,178,189;
                            ((nsum:(num->bool)->(num->num)->num)
                             {(p:num) | (prime:num->bool) (p:num) /\
                                        (num_divides:num->num->bool)
                                        (p:num)
                                        (n:num)}
                             (\(p:num).
                                  (index:num->num->num) (p:num) (n:num) *
                                  (d:num->num) (p:num)) ==
                             2 EXP ((e:num) - (r:num) - 1) * (m:num))
                            ((num_mod:num->num->num->bool) 2) [191]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (NUMBER_RULE
     (parse_term
        "!a. (a * x == a * y) (mod (a * n)) /\\ ~(a = 0)\n          ==> (x == y) (mod n)"))),6,8,12,16,18,20,24,23,30,78,77,179,178,190;
                            ((nsum:(num->bool)->(num->num)->num)
                             {(p:num) | (prime:num->bool) (p:num) /\
                                        (num_divides:num->num->bool)
                                        (p:num)
                                        (n:num)}
                             (\(p:num).
                                  (index:num->num->num) (p:num) (n:num) *
                                  (d:num->num) (p:num)) ==
                             2 EXP ((e:num) - (r:num) - 1) * (m:num))
                            ((num_mod:num->num->num->bool) 2)
                            ==> ((jacobi:num#num->int)
                                 ((a:num),(n:num)) ==
                                 (int_pow:int->num->int)
                                 ((int_of_num:num->int)(a:num))
                                 (2 EXP ((e:num) - 1) * (m:num)))
                                ((int_mod:int->int->int->bool)
                                ((int_of_num:num->int)(n:num))) [192]
                            proof
                              assume ((nsum:(num->bool)->(num->num)->num)
                                      {(p:num) | (prime:num->bool)
                                                 (p:num) /\
                                                 (num_divides:num->num->bool)
                                                 (p:num)
                                                 (n:num)}
                                      (\(p:num).
                                           (index:num->num->num)
                                           (p:num)
                                           (n:num) *
                                           (d:num->num) (p:num)) ==
                                      2 EXP ((e:num) - (r:num) - 1) *
                                      (m:num))
                                     ((num_mod:num->num->num->bool) 2) [193];
                              ((int_pow:int->num->int)
                               ((int_of_num:num->int)(a:num))
                               (2 EXP (r:num) * (m:num)) ==
                               (int_pow:int->num->int)
                               ((int_neg:int->int)
                               ((int_of_num:num->int)1))
                               (m:num))
                              ((int_mod:int->int->int->bool)
                              ((int_of_num:num->int)(n:num))) [194]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [INT_POW_NEG; INT_POW_ONE; GSYM NOT_ODD]),6,8,12,16,18,20,24,23,30,78,77,179,178,193;
                              ((int_pow:int->num->int)
                               ((int_neg:int->int)
                               ((int_of_num:num->int)1))
                               (m:num) ==
                               (int_pow:int->num->int)
                               ((int_of_num:num->int)(a:num))
                               (2 EXP (r:num) * (m:num)))
                              ((int_mod:int->int->int->bool)
                              ((int_of_num:num->int)(n:num))) [195]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [INT_CONG_SYM]),6,8,12,16,18,20,24,23,30,78,77,179,178,193,194;
                              ((int_pow:int->num->int)
                               ((int_pow:int->num->int)
                                ((int_neg:int->int)
                                ((int_of_num:num->int)1))
                               (m:num))
                               (2 EXP ((e:num) - (r:num) - 1)) ==
                               (int_pow:int->num->int)
                               ((int_pow:int->num->int)
                                ((int_of_num:num->int)(a:num))
                               (2 EXP (r:num) * (m:num)))
                               (2 EXP ((e:num) - (r:num) - 1)))
                              ((int_mod:int->int->int->bool)
                              ((int_of_num:num->int)(n:num))) [196]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INT_CONG_POW),6,8,12,16,18,20,24,23,30,78,77,179,178,193,195;
                              ((int_pow:int->num->int)
                               ((int_neg:int->int)
                               ((int_of_num:num->int)1))
                               ((m:num) *
                                2 EXP ((e:num) - (r:num) - 1)) ==
                               (int_pow:int->num->int)
                               ((int_of_num:num->int)(a:num))
                               ((2 EXP (r:num) * (m:num)) *
                                2 EXP ((e:num) - (r:num) - 1)))
                              ((int_mod:int->int->int->bool)
                              ((int_of_num:num->int)(n:num))) [197]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM INT_POW_POW]),6,8,12,16,18,20,24,23,30,78,77,179,178,193,196;
                              ((int_pow:int->num->int)
                               ((int_neg:int->int)
                               ((int_of_num:num->int)1))
                               (2 EXP ((e:num) - (r:num) - 1) *
                                (m:num)) ==
                               (int_pow:int->num->int)
                               ((int_of_num:num->int)(a:num))
                               (2 EXP ((e:num) - (r:num) - 1) *
                                2 EXP (r:num) *
                                (m:num)))
                              ((int_mod:int->int->int->bool)
                              ((int_of_num:num->int)(n:num))) [198]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [MULT_SYM]),6,8,12,16,18,20,24,23,30,78,77,179,178,193,197;
                              ((int_pow:int->num->int)
                               ((int_neg:int->int)
                               ((int_of_num:num->int)1))
                               (2 EXP ((e:num) - (r:num) - 1) *
                                (m:num)) ==
                               (int_pow:int->num->int)
                               ((int_of_num:num->int)(a:num))
                               (2 EXP ((r:num) + (e:num) - (r:num) - 1) *
                                (m:num)))
                              ((int_mod:int->int->int->bool)
                              ((int_of_num:num->int)(n:num))) [199]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXP_ADD; ARITH_RULE (parse_term "(a * b) * m:num = b * a * m")]),6,8,12,16,18,20,24,23,30,78,77,179,178,193,198;
                              ((int_pow:int->num->int)
                               ((int_neg:int->int)
                               ((int_of_num:num->int)1))
                               (2 EXP ((e:num) - (r:num) - 1) *
                                (m:num)) ==
                               (int_pow:int->num->int)
                               ((int_of_num:num->int)(a:num))
                               (2 EXP ((e:num) - 1) * (m:num)))
                              ((int_mod:int->int->int->bool)
                              ((int_of_num:num->int)(n:num))) [200]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) SUBST1_TAC
     (MATCH_MP (ARITH_RULE (parse_term "r < e ==> e - 1 = r + (e - r - 1)"))))),6,8,12,16,18,20,24,23,30,78,77,179,178,193,199;
                              (EVEN:num->bool)
                              ((nsum:(num->bool)->(num->num)->num)
                               {(p:num) | (prime:num->bool) (p:num) /\
                                          (num_divides:num->num->bool)
                                          (p:num)
                                          (n:num)}
                              (\(p:num).
                                   (index:num->num->num) (p:num)
                                   (n:num) *
                                   (d:num->num) (p:num))) =
                              (EVEN:num->bool)
                              (2 EXP ((e:num) - (r:num) - 1) * (m:num))
                              ==> ((int_pow:int->num->int)
                                   ((int_neg:int->int)
                                   ((int_of_num:num->int)1))
                                   ((nsum:(num->bool)->(num->num)->num)
                                    {(p:num) | (prime:num->bool)
                                               (p:num) /\
                                               (num_divides:num->num->bool)
                                               (p:num)
                                               (n:num)}
                                   (\(x:num).
                                        (index:num->num->num) (x:num)
                                        (n:num) *
                                        (d:num->num) (x:num))) ==
                                   (int_pow:int->num->int)
                                   ((int_of_num:num->int)(a:num))
                                   (2 EXP ((e:num) - 1) * (m:num)))
                                  ((int_mod:int->int->int->bool)
                                  ((int_of_num:num->int)(n:num))) [201]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) SUBST1_TAC
     (MATCH_MP
        (METIS [INT_POW_NEG; INT_POW_ONE]
           (parse_term
              "(EVEN m <=> EVEN n) ==> (--(&1:int) pow m = --(&1) pow n)"))))),6,8,12,16,18,20,24,23,30,78,77,179,178,193,200;
                              (num_divides:num->num->bool) 2
                              ((nsum:(num->bool)->(num->num)->num)
                               {(p:num) | (prime:num->bool) (p:num) /\
                                          (num_divides:num->num->bool)
                                          (p:num)
                                          (n:num)}
                              (\(p:num).
                                   (index:num->num->num) (p:num)
                                   (n:num) *
                                   (d:num->num) (p:num))) =
                              (num_divides:num->num->bool) 2
                              (2 EXP ((e:num) - (r:num) - 1) * (m:num))
                              ==> ((int_pow:int->num->int)
                                   ((int_neg:int->int)
                                   ((int_of_num:num->int)1))
                                   ((nsum:(num->bool)->(num->num)->num)
                                    {(p:num) | (prime:num->bool)
                                               (p:num) /\
                                               (num_divides:num->num->bool)
                                               (p:num)
                                               (n:num)}
                                   (\(x:num).
                                        (index:num->num->num) (x:num)
                                        (n:num) *
                                        (d:num->num) (x:num))) ==
                                   (int_pow:int->num->int)
                                   ((int_of_num:num->int)(a:num))
                                   (2 EXP ((e:num) - 1) * (m:num)))
                                  ((int_mod:int->int->int->bool)
                                  ((int_of_num:num->int)(n:num))) [202]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [DIVIDES_2]),6,8,12,16,18,20,24,23,30,78,77,179,178,193,201;
                              ((int_pow:int->num->int)
                               ((int_neg:int->int)
                               ((int_of_num:num->int)1))
                               ((nsum:(num->bool)->(num->num)->num)
                                {(p:num) | (prime:num->bool) (p:num) /\
                                           (num_divides:num->num->bool)
                                           (p:num)
                                           (n:num)}
                               (\(x:num).
                                    (index:num->num->num) (x:num)
                                    (n:num) *
                                    (d:num->num) (x:num))) ==
                               (int_pow:int->num->int)
                               ((int_of_num:num->int)(a:num))
                               (2 EXP ((e:num) - 1) * (m:num)))
                              ((int_mod:int->int->int->bool)
                              ((int_of_num:num->int)(n:num))) [203]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP CONG_DIVIDES))),6,8,12,16,18,20,24,23,30,78,77,179,178,193,202;
                              ((iproduct:(num->bool)->(num->int)->int)
                               {(p:num) | (prime:num->bool) (p:num) /\
                                          (num_divides:num->num->bool)
                                          (p:num)
                                          (n:num)}
                               (\(x:num).
                                    (int_pow:int->num->int)
                                    ((int_neg:int->int)
                                    ((int_of_num:num->int)1))
                                    ((index:num->num->num) (x:num)
                                     (n:num) *
                                     (d:num->num) (x:num))) ==
                               (int_pow:int->num->int)
                               ((int_of_num:num->int)(a:num))
                               (2 EXP ((e:num) - 1) * (m:num)))
                              ((int_mod:int->int->int->bool)
                              ((int_of_num:num->int)(n:num))) [204]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM INT_POW_NSUM; FINITE_SPECIAL_DIVISORS]),6,8,12,16,18,20,24,23,30,78,77,179,178,193,203;
                              ((iproduct:(num->bool)->(num->int)->int)
                               {(p:num) | (prime:num->bool) (p:num) /\
                                          (num_divides:num->num->bool)
                                          (p:num)
                                          (n:num)}
                               (\(x:num).
                                    (int_pow:int->num->int)
                                    ((int_pow:int->num->int)
                                     ((int_neg:int->int)
                                     ((int_of_num:num->int)1))
                                    ((d:num->num) (x:num)))
                                    ((index:num->num->num) (x:num)
                                    (n:num))) ==
                               (int_pow:int->num->int)
                               ((int_of_num:num->int)(a:num))
                               (2 EXP ((e:num) - 1) * (m:num)))
                              ((int_mod:int->int->int->bool)
                              ((int_of_num:num->int)(n:num))) [205]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ONCE_REWRITE_RULE [MULT_SYM] INT_POW_POW]),6,8,12,16,18,20,24,23,30,78,77,179,178,193,204;
                              ((iproduct:(num->bool)->(num->int)->int)
                               {(p:num) | (prime:num->bool) (p:num) /\
                                          (num_divides:num->num->bool)
                                          (p:num)
                                          (n:num)}
                               (\(x:num).
                                    (jacobi:num#num->int)
                                    ((a:num),
                                     (x:num) EXP
                                     (index:num->num->num) (x:num)
                                     (n:num))) ==
                               (int_pow:int->num->int)
                               ((int_of_num:num->int)(a:num))
                               (2 EXP ((e:num) - 1) * (m:num)))
                              ((int_mod:int->int->int->bool)
                              ((int_of_num:num->int)(n:num))) [206]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [JACOBI_REXP]),6,8,12,16,18,20,24,23,30,78,77,179,178,193,205;
                              ((jacobi:num#num->int)
                               ((a:num),
                                (nproduct:(num->bool)->(num->num)->num)
                                {(p:num) | (prime:num->bool) (p:num) /\
                                           (num_divides:num->num->bool)
                                           (p:num)
                                           (n:num)}
                                (\(p:num).
                                     (p:num) EXP
                                     (index:num->num->num) (p:num)
                                     (n:num))) ==
                               (int_pow:int->num->int)
                               ((int_of_num:num->int)(a:num))
                               (2 EXP ((e:num) - 1) * (m:num)))
                              ((int_mod:int->int->int->bool)
                              ((int_of_num:num->int)(n:num))) [207]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [JACOBI_NPRODUCT_RIGHT; FINITE_SPECIAL_DIVISORS]),6,8,12,16,18,20,24,23,30,78,77,179,178,193,206;
                              ((jacobi:num#num->int) ((a:num),(n:num)) ==
                               (int_pow:int->num->int)
                               ((int_of_num:num->int)(a:num))
                               (2 EXP ((e:num) - 1) * (m:num)))
                              ((int_mod:int->int->int->bool)
                              ((int_of_num:num->int)(n:num))) [208]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  (fun th ->
     GEN_REWRITE_TAC
       ((o) ((o) ((o) RATOR_CONV LAND_CONV) RAND_CONV) RAND_CONV)
       [SYM (MATCH_MP PRIME_FACTORIZATION th)])),6,8,12,16,18,20,24,23,30,78,77,179,178,193,207;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),6,8,12,16,18,20,24,23,30,78,77,179,178,193,208;
                          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(nsum {p | prime p /\\ p divides n} (\\p. index p n * d p) ==\n     2 EXP (e - r - 1) * m) (mod 2)")
  ASSUME_TAC),6,8,12,16,18,20,24,23,30,78,77,179,178,191,192;
                          (!(p:num).
                               (prime:num->bool) (p:num) /\
                               (num_divides:num->num->bool) (p:num)
                               (n:num)
                               ==> (jacobi:num#num->int)
                                   ((a:num),(p:num)) =
                                   (int_pow:int->num->int)
                                   ((int_neg:int->int)
                                   ((int_of_num:num->int)1))
                                   ((d:num->num) (p:num))) /\
                          (!(p:num).
                               (prime:num->bool) (p:num) /\
                               (num_divides:num->num->bool) (p:num)
                               (n:num)
                               ==> 2 EXP ((r:num) + 1) *
                                   (d:num->num) (p:num) +
                                   1 =
                                   (p:num))
                          ==> ((jacobi:num#num->int) ((a:num),(n:num)) ==
                               (int_pow:int->num->int)
                               ((int_of_num:num->int)(a:num))
                               (2 EXP ((e:num) - 1) * (m:num)))
                              ((int_mod:int->int->int->bool)
                              ((int_of_num:num->int)(n:num))) [209]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,8,12,16,18,20,24,23,30,78,77,177;
                          (!(p:num).
                               ((prime:num->bool) (p:num) /\
                                (num_divides:num->num->bool) (p:num)
                                (n:num)
                                ==> (jacobi:num#num->int)
                                    ((a:num),(p:num)) =
                                    (int_pow:int->num->int)
                                    ((int_neg:int->int)
                                    ((int_of_num:num->int)1))
                                    ((d:num->num) (p:num))) /\
                               ((prime:num->bool) (p:num) /\
                                (num_divides:num->num->bool) (p:num)
                                (n:num)
                                ==> 2 EXP ((r:num) + 1) *
                                    (d:num->num) (p:num) +
                                    1 =
                                    (p:num)))
                          ==> ((jacobi:num#num->int) ((a:num),(n:num)) ==
                               (int_pow:int->num->int)
                               ((int_of_num:num->int)(a:num))
                               (2 EXP ((e:num) - 1) * (m:num)))
                              ((int_mod:int->int->int->bool)
                              ((int_of_num:num->int)(n:num))) [210]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_AND_THM]),6,8,12,16,18,20,24,23,30,78,77,209;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "p ==> q /\\ r <=> (p ==> q) /\\ (p ==> r)")]),6,8,12,16,18,20,24,23,30,78,77,210;
                        (!(p:num).
                             (prime:num->bool) (p:num) /\
                             (num_divides:num->num->bool) (p:num)
                             (n:num)
                             ==> (?(d:num).
                                      (jacobi:num#num->int)
                                      ((a:num),(p:num)) =
                                      (int_pow:int->num->int)
                                      ((int_neg:int->int)
                                      ((int_of_num:num->int)1))
                                      (d:num) /\
                                      2 EXP ((r:num) + 1) * (d:num) + 1 =
                                      (p:num)))
                        ==> ((jacobi:num#num->int) ((a:num),(n:num)) ==
                             (int_pow:int->num->int)
                             ((int_of_num:num->int)(a:num))
                             (2 EXP ((e:num) - 1) * (m:num)))
                            ((int_mod:int->int->int->bool)
                            ((int_of_num:num->int)(n:num))) [211]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_IMP_EXISTS_THM; SKOLEM_THM; LEFT_IMP_EXISTS_THM]),6,8,12,16,18,20,24,23,30,78,77,176;
                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!p. prime p /\\ p divides n\n        ==> ?d. jacobi(a,p) = --(&1) pow d /\\ 2 EXP (r + 1) * d + 1 = p")
  MP_TAC),6,8,12,16,18,20,24,23,30,78,77,79,211;
                      (?(i:num).
                           (i:num) < (e:num) /\
                           ((int_pow:int->num->int)
                            ((int_of_num:num->int)(a:num))
                            (2 EXP (i:num) * (m:num)) ==
                            (int_neg:int->int) ((int_of_num:num->int)1))
                           ((int_mod:int->int->int->bool)
                           ((int_of_num:num->int)(n:num))))
                      ==> ((jacobi:num#num->int) ((a:num),(n:num)) ==
                           (int_pow:int->num->int)
                           ((int_of_num:num->int)(a:num))
                           (2 EXP ((e:num) - 1) * (m:num)))
                          ((int_mod:int->int->int->bool)
                          ((int_of_num:num->int)(n:num))) [212]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "r:num") STRIP_ASSUME_TAC)),6,8,12,16,18,20,24,23,30,76;
                      ((int_pow:int->num->int)
                       ((int_of_num:num->int)(a:num))
                       (m:num) ==
                       (int_of_num:num->int)1)
                      ((int_mod:int->int->int->bool)
                      ((int_of_num:num->int)(n:num))) \/
                      (?(i:num).
                           (i:num) < (e:num) /\
                           ((int_pow:int->num->int)
                            ((int_of_num:num->int)(a:num))
                            (2 EXP (i:num) * (m:num)) ==
                            (int_neg:int->int) ((int_of_num:num->int)1))
                           ((int_mod:int->int->int->bool)
                           ((int_of_num:num->int)(n:num))))
                      ==> ((jacobi:num#num->int) ((a:num),(n:num)) ==
                           (int_pow:int->num->int)
                           ((int_of_num:num->int)(a:num))
                           (2 EXP ((e:num) - 1) * (m:num)))
                          ((int_mod:int->int->int->bool)
                          ((int_of_num:num->int)(n:num))) [213]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN2 ASSUME_TAC MP_TAC)),6,8,12,16,18,20,24,23,30,40,212;
                      ((int_pow:int->num->int)
                       ((int_of_num:num->int)(a:num))
                       (m:num) ==
                       (int_of_num:num->int)1)
                      ((int_mod:int->int->int->bool)
                      ((int_of_num:num->int)(n:num))) \/
                      (?(i:num).
                           (i:num) < (e:num) /\
                           ((int_pow:int->num->int)
                            ((int_of_num:num->int)(a:num))
                            (2 EXP (i:num) * (m:num)) ==
                            (int_neg:int->int) ((int_of_num:num->int)1))
                           ((int_mod:int->int->int->bool)
                           ((int_of_num:num->int)(n:num))))
                      ==> ((jacobi:num#num->int) ((a:num),(n:num)) ==
                           (int_pow:int->num->int)
                           ((int_of_num:num->int)(a:num))
                           ((2 EXP (e:num) * (m:num)) DIV 2))
                          ((int_mod:int->int->int->bool)
                          ((int_of_num:num->int)(n:num))) [214] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(2 EXP e * m) DIV 2 = 2 EXP (e - 1) * m")
  SUBST1_TAC),6,8,12,16,18,20,24,23,30,39,213;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),6,8,12,16,18,20,24,23,30,214;
                    ((int_pow:int->num->int)
                     ((int_of_num:num->int)(a:num))
                     (m:num) ==
                     (int_of_num:num->int)1)
                    ((int_mod:int->int->int->bool)
                    ((int_of_num:num->int)(n:num))) \/
                    (?(i:num).
                         (i:num) < (e:num) /\
                         ((int_pow:int->num->int)
                          ((int_of_num:num->int)(a:num))
                          (2 EXP (i:num) * (m:num)) ==
                          (int_neg:int->int) ((int_of_num:num->int)1))
                         ((int_mod:int->int->int->bool)
                         ((int_of_num:num->int)(n:num))))
                    ==> ((jacobi:num#num->int) ((a:num),(n:num)) ==
                         (int_pow:int->num->int)
                         ((int_of_num:num->int)(a:num))
                         ((2 EXP (e:num) * (m:num)) DIV 2))
                        ((int_mod:int->int->int->bool)
                        ((int_of_num:num->int)(n:num))) [215]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(e = 0)") ASSUME_TAC),6,8,12,16,18,20,24,23,28,29;
                    ((int_pow:int->num->int)
                     ((int_of_num:num->int)(a:num))
                     ((2 EXP (e:num) * (m:num)) DIV 2 EXP (e:num)) ==
                     (int_of_num:num->int)1)
                    ((int_mod:int->int->int->bool)
                    ((int_of_num:num->int)(n:num))) \/
                    (?(i:num).
                         (i:num) < (e:num) /\
                         ((int_pow:int->num->int)
                          ((int_of_num:num->int)(a:num))
                          (2 EXP (i:num) *
                           (2 EXP (e:num) * (m:num)) DIV 2 EXP (e:num)) ==
                          (int_neg:int->int) ((int_of_num:num->int)1))
                         ((int_mod:int->int->int->bool)
                         ((int_of_num:num->int)(n:num))))
                    ==> ((jacobi:num#num->int) ((a:num),(n:num)) ==
                         (int_pow:int->num->int)
                         ((int_of_num:num->int)(a:num))
                         ((2 EXP (e:num) * (m:num)) DIV 2))
                        ((int_mod:int->int->int->bool)
                        ((int_of_num:num->int)(n:num))) [216]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [DIV_MULT; EXP_EQ_0; ARITH_EQ]),6,8,12,16,18,20,24,23,215;
                    ((int_pow:int->num->int)
                     ((int_of_num:num->int)(a:num))
                     (((n:num) - 1) DIV 2 EXP (e:num)) ==
                     (int_of_num:num->int)1)
                    ((int_mod:int->int->int->bool)
                    ((int_of_num:num->int)(n:num))) \/
                    (?(i:num).
                         (i:num) < (e:num) /\
                         ((int_pow:int->num->int)
                          ((int_of_num:num->int)(a:num))
                          (2 EXP (i:num) *
                           ((n:num) - 1) DIV 2 EXP (e:num)) ==
                          (int_neg:int->int) ((int_of_num:num->int)1))
                         ((int_mod:int->int->int->bool)
                         ((int_of_num:num->int)(n:num))))
                    ==> ((jacobi:num#num->int) ((a:num),(n:num)) ==
                         (int_pow:int->num->int)
                         ((int_of_num:num->int)(a:num))
                         (((n:num) - 1) DIV 2))
                        ((int_mod:int->int->int->bool)
                        ((int_of_num:num->int)(n:num))) [217]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBST1_TAC (SYM (ASSUME (parse_term "2 EXP e * m = n - 1")))),6,8,12,16,18,20,24,23,216;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (TOP_DEPTH_CONV let_CONV)),6,8,12,16,18,20,24,23,217;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,8,12,16,18,20,22;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [DIVIDES_2; NOT_EVEN; LEFT_IMP_EXISTS_THM]),6,8,12,16,18,20,21;
              (?(m:num).
                   2 EXP (index:num->num->num) 2 ((n:num) - 1) *
                   (m:num) =
                   (n:num) - 1 /\
                   ~(num_divides:num->num->bool) 2 (m:num))
              ==> (let (e:num) = (index:num->num->num) 2 ((n:num) - 1) in
                   let (k:num) = ((n:num) - 1) DIV 2 EXP (e:num) in
                   ((int_pow:int->num->int)
                    ((int_of_num:num->int)(a:num))
                    (k:num) ==
                    (int_of_num:num->int)1)
                   ((int_mod:int->int->int->bool)
                   ((int_of_num:num->int)(n:num))) \/
                   (?(i:num).
                        (i:num) < (e:num) /\
                        ((int_pow:int->num->int)
                         ((int_of_num:num->int)(a:num))
                         (2 EXP (i:num) * (k:num)) ==
                         (int_neg:int->int) ((int_of_num:num->int)1))
                        ((int_mod:int->int->int->bool)
                        ((int_of_num:num->int)(n:num)))))
              ==> ((jacobi:num#num->int) ((a:num),(n:num)) ==
                   (int_pow:int->num->int)
                   ((int_of_num:num->int)(a:num))
                   (((n:num) - 1) DIV 2))
                  ((int_mod:int->int->int->bool)
                  ((int_of_num:num->int)(n:num))) [218]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "e = index 2 (n - 1)")),6,8,12,16,18,19;
              (?(m:num).
                   2 EXP (index:num->num->num) 2 ((n:num) - 1) *
                   (m:num) =
                   (n:num) - 1 /\
                   ((n:num) - 1 = 0 \/
                    2 = 1 \/
                    ~(num_divides:num->num->bool) 2 (m:num)))
              ==> (let (e:num) = (index:num->num->num) 2 ((n:num) - 1) in
                   let (k:num) = ((n:num) - 1) DIV 2 EXP (e:num) in
                   ((int_pow:int->num->int)
                    ((int_of_num:num->int)(a:num))
                    (k:num) ==
                    (int_of_num:num->int)1)
                   ((int_mod:int->int->int->bool)
                   ((int_of_num:num->int)(n:num))) \/
                   (?(i:num).
                        (i:num) < (e:num) /\
                        ((int_pow:int->num->int)
                         ((int_of_num:num->int)(a:num))
                         (2 EXP (i:num) * (k:num)) ==
                         (int_neg:int->int) ((int_of_num:num->int)1))
                        ((int_mod:int->int->int->bool)
                        ((int_of_num:num->int)(n:num)))))
              ==> ((jacobi:num#num->int) ((a:num),(n:num)) ==
                   (int_pow:int->num->int)
                   ((int_of_num:num->int)(a:num))
                   (((n:num) - 1) DIV 2))
                  ((int_mod:int->int->int->bool)
                  ((int_of_num:num->int)(n:num))) [219]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [ARITH_EQ; ARITH_RULE (parse_term "n - 1 = 0 <=> n = 0 \\/ n = 1")]),6,8,12,16,18,218;
              (let (e:num) = (index:num->num->num) 2 ((n:num) - 1) in
               let (k:num) = ((n:num) - 1) DIV 2 EXP (e:num) in
               ((int_pow:int->num->int) ((int_of_num:num->int)(a:num))
                (k:num) ==
                (int_of_num:num->int)1)
               ((int_mod:int->int->int->bool)
               ((int_of_num:num->int)(n:num))) \/
               (?(i:num).
                    (i:num) < (e:num) /\
                    ((int_pow:int->num->int)
                     ((int_of_num:num->int)(a:num))
                     (2 EXP (i:num) * (k:num)) ==
                     (int_neg:int->int) ((int_of_num:num->int)1))
                    ((int_mod:int->int->int->bool)
                    ((int_of_num:num->int)(n:num)))))
              ==> ((jacobi:num#num->int) ((a:num),(n:num)) ==
                   (int_pow:int->num->int)
                   ((int_of_num:num->int)(a:num))
                   (((n:num) - 1) DIV 2))
                  ((int_mod:int->int->int->bool)
                  ((int_of_num:num->int)(n:num))) [220]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC (SPECL [parse_term "n - 1"; parse_term "2"] INDEX_DECOMPOSITION)),6,8,12,16,18,219;
              (let (e:num) = (index:num->num->num) 2 ((n:num) - 1) in
               let (k:num) = ((n:num) - 1) DIV 2 EXP (e:num) in
               ((int_pow:int->num->int) ((int_of_num:num->int)(a:num))
                (k:num) ==
                (int_of_num:num->int)1)
               ((int_mod:int->int->int->bool)
               ((int_of_num:num->int)(n:num))) \/
               (?(i:num).
                    (i:num) < (e:num) /\
                    ((int_pow:int->num->int)
                     ((int_of_num:num->int)(a:num))
                     (2 EXP (i:num) * (k:num)) ==
                     (int_sub:int->int->int)
                     ((int_of_num:num->int)(n:num))
                     ((int_of_num:num->int)1))
                    ((int_mod:int->int->int->bool)
                    ((int_of_num:num->int)(n:num)))))
              ==> ((jacobi:num#num->int) ((a:num),(n:num)) ==
                   (int_pow:int->num->int)
                   ((int_of_num:num->int)(a:num))
                   (((n:num) - 1) DIV 2))
                  ((int_mod:int->int->int->bool)
                  ((int_of_num:num->int)(n:num))) [221]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [INTEGER_RULE
     (parse_term "(x:int == n - z) (mod n) <=> (x == --z) (mod n)")]),6,8,12,16,18,220;
              (let (e:num) = (index:num->num->num) 2 ((n:num) - 1) in
               let (k:num) = ((n:num) - 1) DIV 2 EXP (e:num) in
               ((int_pow:int->num->int) ((int_of_num:num->int)(a:num))
                (k:num) ==
                (int_of_num:num->int)1)
               ((int_mod:int->int->int->bool)
               ((int_of_num:num->int)(n:num))) \/
               (?(i:num).
                    (i:num) < (e:num) /\
                    ((int_pow:int->num->int)
                     ((int_of_num:num->int)(a:num))
                     (2 EXP (i:num) * (k:num)) ==
                     (int_of_num:num->int)((n:num) - 1))
                    ((int_mod:int->int->int->bool)
                    ((int_of_num:num->int)(n:num)))))
              ==> (ODD:num->bool) (n:num) /\
                  ((jacobi:num#num->int) ((a:num),(n:num)) ==
                   (int_pow:int->num->int)
                   ((int_of_num:num->int)(a:num))
                   (((n:num) - 1) DIV 2))
                  ((int_mod:int->int->int->bool)
                  ((int_of_num:num->int)(n:num))) [222]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM INT_OF_NUM_SUB; LE_1]),6,8,12,16,18,221;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [num_congruent; GSYM INT_OF_NUM_POW]),6,8,12,16,18,222;
            (ODD:num->bool) (n:num) /\
            (let (e:num) = (index:num->num->num) 2 ((n:num) - 1) in
             let (k:num) = ((n:num) - 1) DIV 2 EXP (e:num) in
             ((a:num) EXP (k:num) == 1)
             ((num_mod:num->num->num->bool) (n:num)) \/
             (?(i:num).
                  (i:num) < (e:num) /\
                  ((a:num) EXP (2 EXP (i:num) * (k:num)) ==
                   (n:num) - 1)
                  ((num_mod:num->num->num->bool) (n:num))))
            ==> (ODD:num->bool) (n:num) /\
                ((jacobi:num#num->int) ((a:num),(n:num)) ==
                 (int_pow:int->num->int) ((int_of_num:num->int)(a:num))
                 (((n:num) - 1) DIV 2))
                ((int_mod:int->int->int->bool)
                ((int_of_num:num->int)(n:num))) [223]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),6,8,12,16,17;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [INT_CONG_MOD_1; ARITH]),6,8,12,16,223;
          (ODD:num->bool) (n:num) /\
          (let (e:num) = (index:num->num->num) 2 ((n:num) - 1) in
           let (k:num) = ((n:num) - 1) DIV 2 EXP (e:num) in
           ((a:num) EXP (k:num) == 1)
           ((num_mod:num->num->num->bool) (n:num)) \/
           (?(i:num).
                (i:num) < (e:num) /\
                ((a:num) EXP (2 EXP (i:num) * (k:num)) == (n:num) - 1)
                ((num_mod:num->num->num->bool) (n:num))))
          ==> (ODD:num->bool) (n:num) /\
              ((jacobi:num#num->int) ((a:num),(n:num)) ==
               (int_pow:int->num->int) ((int_of_num:num->int)(a:num))
               (((n:num) - 1) DIV 2))
              ((int_mod:int->int->int->bool)
              ((int_of_num:num->int)(n:num))) [224]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "n = 1")),6,8,12,13,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [ODD]),6,8,12,224;
        (n:num) = 2 \/
        (ODD:num->bool) (n:num) /\
        (let (e:num) = (index:num->num->num) 2 ((n:num) - 1) in
         let (k:num) = ((n:num) - 1) DIV 2 EXP (e:num) in
         ((a:num) EXP (k:num) == 1)
         ((num_mod:num->num->num->bool) (n:num)) \/
         (?(i:num).
              (i:num) < (e:num) /\
              ((a:num) EXP (2 EXP (i:num) * (k:num)) == (n:num) - 1)
              ((num_mod:num->num->num->bool) (n:num))))
        ==> (ODD:num->bool) (n:num) /\
            (num_coprime:num#num->bool) ((a:num),(n:num)) /\
            ((jacobi:num#num->int) ((a:num),(n:num)) ==
             (int_pow:int->num->int) ((int_of_num:num->int)(a:num))
             (((n:num) - 1) DIV 2))
            ((int_mod:int->int->int->bool)
            ((int_of_num:num->int)(n:num))) [225]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "n = 0")),6,8,9,11;
        (miller_rabin_pseudoprime:num->num->bool) (a:num) (n:num)
        ==> (euler_jacobi_pseudoprime:num->num->bool) (a:num) (n:num) [226]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [miller_rabin_pseudoprime; euler_jacobi_pseudoprime]),6,8,225;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),6,8,226;
      ~(num_coprime:num#num->bool) ((a:num),(n:num))
      ==> (miller_rabin_pseudoprime:num->num->bool) (a:num) (n:num)
      ==> (euler_jacobi_pseudoprime:num->num->bool) (a:num) (n:num) [227]
      proof
        assume ~(num_coprime:num#num->bool) ((a:num),(n:num)) [228];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [MILLER_RABIN_PSEUDOPRIME_IMP_COPRIME]),6,228;
      (miller_rabin_pseudoprime:num->num->bool) (a:num) (n:num)
      ==> (euler_jacobi_pseudoprime:num->num->bool) (a:num) (n:num) [229]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "coprime(a:num,n)")),6,7,227;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),6,229;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 2")),3,5;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "a:num"; parse_term "n:num"]),2;
|miz}));;

let MILLER_RABIN_EQ_EULER_JACOBI_PSEUDOPRIME = Miz3_inline.prove_block
 (`!a n. ~(n = 2) /\ (?p k. prime p /\ ODD p /\ p EXP k = n) \/
         (n == 3) (mod 4)
         ==> (miller_rabin_pseudoprime a n <=> euler_jacobi_pseudoprime a n)`,
  ("@binding:Examples/pseudoprime.ml:1035:4:MILLER_RABIN_EQ_EULER_JACOBI_PSEUDOPRIME:0", {miz|proof
  let a n be num;
  cases;
  suppose n = 2 [case_hyp];
    (2 == 3) (mod 4)
    ==> (miller_rabin_pseudoprime a 2 <=> euler_jacobi_pseudoprime a 2) [sufficient] by (REWRITE_TAC [CONG] THEN CONV_TAC NUM_REDUCE_CONV), case_hyp;
  qed by ASM_REWRITE_TAC [], case_hyp, sufficient;
  suppose ~(n = 2) [case_hyp2];
    (exists p k. prime p /\ ODD p /\ p EXP k = n) \/ (n == 3) (mod 4)
    ==> (miller_rabin_pseudoprime a n <=> euler_jacobi_pseudoprime a n) [sufficient2]
    proof
      assume (exists p k. prime p /\ ODD p /\ p EXP k = n) \/ (n == 3) (mod 4) [hyp];
      (euler_jacobi_pseudoprime a n ==> weak_euler_pseudoprime a n) /\
      (miller_rabin_pseudoprime a n ==> euler_jacobi_pseudoprime a n) [sufficient5] by (REWRITE_TAC [EULER_JACOBI_IMP_WEAK_EULER_PSEUDOPRIME] THEN ASM_SIMP_TAC [MILLER_RABIN_IMP_EULER_JACOBI_PSEUDOPRIME]), case_hyp2, hyp;
      (miller_rabin_pseudoprime a n <=> weak_euler_pseudoprime a n)
      ==> (miller_rabin_pseudoprime a n <=> euler_jacobi_pseudoprime a n) [sufficient4] by MATCH_MP_TAC
        (TAUT
           `(q ==> r) /\ (p ==> q)
          ==> (p <=> r) ==> (p <=> q)`), sufficient5;
      (~(n = 2) /\ (exists p k. prime p /\ ODD p /\ p EXP k = n) \/
       (n == 3) (mod 4)
       ==> (miller_rabin_pseudoprime a n <=> weak_euler_pseudoprime a n))
      ==> (miller_rabin_pseudoprime a n <=> euler_jacobi_pseudoprime a n) [sufficient3] by ASM_REWRITE_TAC [], case_hyp2, hyp, sufficient4;
    qed by MP_TAC
      (SPECL [`a:num`; `n:num`]
         MILLER_RABIN_EQ_WEAK_EULER_PSEUDOPRIME), case_hyp2, hyp, sufficient3;
  qed by ASM_REWRITE_TAC [], case_hyp2, sufficient2;
end;
|miz}));;

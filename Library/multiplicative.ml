(* ========================================================================= *)
(* Multiplicative functions into N or R (could add Z, C etc.)                *)
(* ========================================================================= *)

needs "Library/products.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;

(* ------------------------------------------------------------------------- *)
(* Definition of multiplicativity of functions into N.                       *)
(* ------------------------------------------------------------------------- *)

let multiplicative = new_definition
 `multiplicative f <=>
     f(1) = 1 /\ !m n. coprime(m,n) ==> f(m * n) = f(m) * f(n)`;;

let MULTIPLICATIVE_1 = Miz3_inline.prove
 (`!f. multiplicative f ==> f(1) = 1`,
  ("@binding:Library/multiplicative.ml:17:4:MULTIPLICATIVE_1:0", {miz|!(f:num->num).
    (multiplicative:(num->num)->bool) (f:num->num)
    ==> (f:num->num) 1 = 1 [1] by SIMP_TAC [multiplicative];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* We can really ignore the value at zero.                                   *)
(* ------------------------------------------------------------------------- *)

let MULTIPLICATIVE = Miz3_inline.prove
 (`multiplicative f <=>
        f(1) = 1 /\
        !m n. ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) ==> f(m * n) = f(m) * f(n)`,
  ("@binding:Library/multiplicative.ml:25:4:MULTIPLICATIVE:0", {miz|parameter f be num->num;
(multiplicative:(num->num)->bool) (f:num->num) =
((f:num->num) 1 = 1 /\
 (!(m:num) (n:num).
      ~((m:num) = 0) /\
      ~((n:num) = 0) /\
      (num_coprime:num#num->bool) ((m:num),(n:num))
      ==> (f:num->num) ((m:num) * (n:num)) =
          (f:num->num) (m:num) * (f:num->num) (n:num))) [1]
proof
  (!(m:num) (n:num).
       (num_coprime:num#num->bool) ((m:num),(n:num))
       ==> (f:num->num) ((m:num) * (n:num)) =
           (f:num->num) (m:num) * (f:num->num) (n:num))
  ==> (f:num->num) 1 = 1
  ==> (f:num->num) 1 = 1 /\
      (!(m:num) (n:num).
           ~((m:num) = 0) /\
           ~((n:num) = 0) /\
           (num_coprime:num#num->bool) ((m:num),(n:num))
           ==> (f:num->num) ((m:num) * (n:num)) =
               (f:num->num) (m:num) * (f:num->num) (n:num)) [2]
  proof
    assume !(m:num) (n:num).
               (num_coprime:num#num->bool) ((m:num),(n:num))
               ==> (f:num->num) ((m:num) * (n:num)) =
                   (f:num->num) (m:num) * (f:num->num) (n:num) [3];
    assume (f:num->num) 1 = 1 [4];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC []),4,3;
  (f:num->num) 1 = 1 /\
  (!(m:num) (n:num).
       (num_coprime:num#num->bool) ((m:num),(n:num))
       ==> (f:num->num) ((m:num) * (n:num)) =
           (f:num->num) (m:num) * (f:num->num) (n:num))
  ==> (f:num->num) 1 = 1 /\
      (!(m:num) (n:num).
           ~((m:num) = 0) /\
           ~((n:num) = 0) /\
           (num_coprime:num#num->bool) ((m:num),(n:num))
           ==> (f:num->num) ((m:num) * (n:num)) =
               (f:num->num) (m:num) * (f:num->num) (n:num)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
  (!(m:num) (n:num).
       ~((m:num) = 0) /\
       ~((n:num) = 0) /\
       (num_coprime:num#num->bool) ((m:num),(n:num))
       ==> (f:num->num) ((m:num) * (n:num)) =
           (f:num->num) (m:num) * (f:num->num) (n:num))
  ==> (f:num->num) 1 = 1
  ==> (f:num->num) 1 = 1 /\
      (!(m:num) (n:num).
           (num_coprime:num#num->bool) ((m:num),(n:num))
           ==> (f:num->num) ((m:num) * (n:num)) =
               (f:num->num) (m:num) * (f:num->num) (n:num)) [6]
  proof
    assume !(m:num) (n:num).
               ~((m:num) = 0) /\
               ~((n:num) = 0) /\
               (num_coprime:num#num->bool) ((m:num),(n:num))
               ==> (f:num->num) ((m:num) * (n:num)) =
                   (f:num->num) (m:num) * (f:num->num) (n:num) [7];
    assume (f:num->num) 1 = 1 [8];
    !(m:num) (n:num).
        (num_coprime:num#num->bool) ((m:num),(n:num))
        ==> (f:num->num) ((m:num) * (n:num)) =
            (f:num->num) (m:num) * (f:num->num) (n:num) [9]
    proof
      let m n be num;
      (n:num) = 0
      ==> (num_coprime:num#num->bool) ((m:num),(n:num))
      ==> (f:num->num) ((m:num) * (n:num)) =
          (f:num->num) (m:num) * (f:num->num) (n:num) [10]
      proof
        assume (n:num) = 0 [11];
        (m:num) = 0
        ==> (num_coprime:num#num->bool) (0,(m:num))
        ==> (f:num->num) 0 = (f:num->num) (m:num) * (f:num->num) 0 [12]
        proof
          assume (m:num) = 0 [13];
          (num_coprime:num#num->bool) (0,0)
          ==> (f:num->num) 0 = (f:num->num) 0 * (f:num->num) 0 [14]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [COPRIME_SYM; COPRIME_0; DIVIDES_ONE; MULT_CLAUSES]),8,7,11,13;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [MULT_CLAUSES]),8,7,11,13,14;
        ~((m:num) = 0)
        ==> (num_coprime:num#num->bool) (0,(m:num))
        ==> (f:num->num) 0 = (f:num->num) (m:num) * (f:num->num) 0 [15]
        proof
          assume ~((m:num) = 0) [16];
          (num_coprime:num#num->bool) (0,(m:num))
          ==> (f:num->num) 0 = (f:num->num) (m:num) * (f:num->num) 0 [17]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [COPRIME_SYM; COPRIME_0; DIVIDES_ONE; MULT_CLAUSES]),8,7,11,16;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [MULT_CLAUSES]),8,7,11,16,17;
        (num_coprime:num#num->bool) (0,(m:num))
        ==> (f:num->num) 0 = (f:num->num) (m:num) * (f:num->num) 0 [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "m = 0")),8,7,11,12,15;
        (num_coprime:num#num->bool) ((m:num),0)
        ==> (f:num->num) 0 = (f:num->num) (m:num) * (f:num->num) 0 [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [COPRIME_SYM]),8,7,11,18;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [MULT_CLAUSES]),8,7,11,19;
      ~((n:num) = 0)
      ==> (num_coprime:num#num->bool) ((m:num),(n:num))
      ==> (f:num->num) ((m:num) * (n:num)) =
          (f:num->num) (m:num) * (f:num->num) (n:num) [20]
      proof
        assume ~((n:num) = 0) [21];
        (m:num) = 0
        ==> (num_coprime:num#num->bool) ((n:num),(m:num))
        ==> (f:num->num) ((m:num) * (n:num)) =
            (f:num->num) (m:num) * (f:num->num) (n:num) [22]
        proof
          assume (m:num) = 0 [23];
          (num_coprime:num#num->bool) ((n:num),0)
          ==> (f:num->num) 0 = (f:num->num) 0 * (f:num->num) (n:num) [24]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [COPRIME_SYM; COPRIME_0; DIVIDES_ONE; MULT_CLAUSES]),8,7,21,23;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [MULT_CLAUSES]),8,7,21,23,24;
        ~((m:num) = 0)
        ==> (num_coprime:num#num->bool) ((n:num),(m:num))
        ==> (f:num->num) ((m:num) * (n:num)) =
            (f:num->num) (m:num) * (f:num->num) (n:num) [25]
        proof
          assume ~((m:num) = 0) [26];
          (num_coprime:num#num->bool) ((n:num),(m:num))
          ==> (f:num->num) ((m:num) * (n:num)) =
              (f:num->num) (m:num) * (f:num->num) (n:num) [27]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [COPRIME_SYM; COPRIME_0; DIVIDES_ONE; MULT_CLAUSES]),8,7,21,26;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [MULT_CLAUSES]),8,7,21,26,27;
        (num_coprime:num#num->bool) ((n:num),(m:num))
        ==> (f:num->num) ((m:num) * (n:num)) =
            (f:num->num) (m:num) * (f:num->num) (n:num) [28]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "m = 0")),8,7,21,22,25;
        (num_coprime:num#num->bool) ((m:num),(n:num))
        ==> (f:num->num) ((m:num) * (n:num)) =
            (f:num->num) (m:num) * (f:num->num) (n:num) [29]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [COPRIME_SYM]),8,7,21,28;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [MULT_CLAUSES]),8,7,21,29;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "n = 0")),8,7,10,20;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC []),8,7,9;
  (f:num->num) 1 = 1 /\
  (!(m:num) (n:num).
       ~((m:num) = 0) /\
       ~((n:num) = 0) /\
       (num_coprime:num#num->bool) ((m:num),(n:num))
       ==> (f:num->num) ((m:num) * (n:num)) =
           (f:num->num) (m:num) * (f:num->num) (n:num))
  ==> (f:num->num) 1 = 1 /\
      (!(m:num) (n:num).
           (num_coprime:num#num->bool) ((m:num),(n:num))
           ==> (f:num->num) ((m:num) * (n:num)) =
               (f:num->num) (m:num) * (f:num->num) (n:num)) [30]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),6;
  ((f:num->num) 1 = 1 /\
   (!(m:num) (n:num).
        (num_coprime:num#num->bool) ((m:num),(n:num))
        ==> (f:num->num) ((m:num) * (n:num)) =
            (f:num->num) (m:num) * (f:num->num) (n:num))) =
  ((f:num->num) 1 = 1 /\
   (!(m:num) (n:num).
        ~((m:num) = 0) /\
        ~((n:num) = 0) /\
        (num_coprime:num#num->bool) ((m:num),(n:num))
        ==> (f:num->num) ((m:num) * (n:num)) =
            (f:num->num) (m:num) * (f:num->num) (n:num))) [31]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),5,30;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [multiplicative]),31;
|miz}));;

let MULTIPLICATIVE_IGNOREZERO = Miz3_inline.prove
 (`!f g. (!n. ~(n = 0) ==> g(n) = f(n)) /\ multiplicative f
         ==> multiplicative g`,
  ("@binding:Library/multiplicative.ml:37:4:MULTIPLICATIVE_IGNOREZERO:0", {miz|!(f:num->num) (g:num->num).
    (!(n:num).
         ~((n:num) = 0) ==> (g:num->num) (n:num) = (f:num->num) (n:num)) /\
    (multiplicative:(num->num)->bool) (f:num->num)
    ==> (multiplicative:(num->num)->bool) (g:num->num) [1]
proof
  let f g be num->num;
  (f:num->num) 1 = 1
  ==> (!(n:num).
           ~((n:num) = 0)
           ==> (g:num->num) (n:num) = (f:num->num) (n:num))
  ==> (!(m:num) (n:num).
           ~((m:num) = 0) /\
           ~((n:num) = 0) /\
           (num_coprime:num#num->bool) ((m:num),(n:num))
           ==> (f:num->num) ((m:num) * (n:num)) =
               (f:num->num) (m:num) * (f:num->num) (n:num))
  ==> (!(m:num) (n:num).
           ~((m:num) = 0) /\
           ~((n:num) = 0) /\
           (num_coprime:num#num->bool) ((m:num),(n:num))
           ==> (g:num->num) ((m:num) * (n:num)) =
               (f:num->num) (m:num) * (f:num->num) (n:num)) [2]
  proof
    assume (f:num->num) 1 = 1 [3];
    assume !(n:num).
               ~((n:num) = 0)
               ==> (g:num->num) (n:num) = (f:num->num) (n:num) [4];
    !(m:num) (n:num).
        (~((m:num) = 0) /\
         ~((n:num) = 0) /\
         (num_coprime:num#num->bool) ((m:num),(n:num))
         ==> (f:num->num) ((m:num) * (n:num)) =
             (f:num->num) (m:num) * (f:num->num) (n:num))
        ==> ~((m:num) = 0) /\
            ~((n:num) = 0) /\
            (num_coprime:num#num->bool) ((m:num),(n:num))
        ==> (g:num->num) ((m:num) * (n:num)) =
            (f:num->num) (m:num) * (f:num->num) (n:num) [5]
    proof
      let m n be num;
      (num_coprime:num#num->bool) ((m:num),(n:num))
      ==> ~((n:num) = 0)
      ==> ~((m:num) = 0)
      ==> (~((m:num) = 0) /\
           ~((n:num) = 0) /\
           (num_coprime:num#num->bool) ((m:num),(n:num))
           ==> (f:num->num) ((m:num) * (n:num)) =
               (f:num->num) (m:num) * (f:num->num) (n:num))
      ==> (g:num->num) ((m:num) * (n:num)) =
          (f:num->num) (m:num) * (f:num->num) (n:num) [6]
      proof
        assume (num_coprime:num#num->bool) ((m:num),(n:num)) [7];
        assume ~((n:num) = 0) [8];
        assume ~((m:num) = 0) [9];
        (f:num->num) ((m:num) * (n:num)) =
        (f:num->num) (m:num) * (f:num->num) (n:num)
        ==> (g:num->num) ((m:num) * (n:num)) =
            (f:num->num) (m:num) * (f:num->num) (n:num) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [MULT_EQ_0]),4,3,9,8,7;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,9,8,7,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th))),4,3,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (then_ (MATCH_MP_TAC MONO_FORALL) GEN_TAC)),4,3,5;
  (!(n:num).
       ~((n:num) = 0) ==> (g:num->num) (n:num) = (f:num->num) (n:num)) /\
  (f:num->num) 1 = 1 /\
  (!(m:num) (n:num).
       ~((m:num) = 0) /\
       ~((n:num) = 0) /\
       (num_coprime:num#num->bool) ((m:num),(n:num))
       ==> (f:num->num) ((m:num) * (n:num)) =
           (f:num->num) (m:num) * (f:num->num) (n:num))
  ==> (!(m:num) (n:num).
           ~((m:num) = 0) /\
           ~((n:num) = 0) /\
           (num_coprime:num#num->bool) ((m:num),(n:num))
           ==> (g:num->num) ((m:num) * (n:num)) =
               (f:num->num) (m:num) * (f:num->num) (n:num)) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),2;
qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [MULTIPLICATIVE; ARITH_EQ]),11;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Expanding a multiplicative function in terms of values on prime powers.   *)
(* ------------------------------------------------------------------------- *)

let MULTIPLICATIVE_EXPAND = Miz3_inline.prove
 (`!f n.
       multiplicative f /\ ~(n = 0)
       ==> f n = nproduct {p | prime p /\ p divides n}
                          (\p. f(p EXP index p n))`,
  ("@binding:Library/multiplicative.ml:50:4:MULTIPLICATIVE_EXPAND:0", {miz|!(f:num->num) (n:num).
    (multiplicative:(num->num)->bool) (f:num->num) /\ ~((n:num) = 0)
    ==> (f:num->num) (n:num) =
        (nproduct:(num->bool)->(num->num)->num)
        {(p:num) | (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (n:num)}
        (\(p:num).
             (f:num->num)
             ((p:num) EXP (index:num->num->num) (p:num) (n:num))) [1]
proof
  !(f:num->num) (n:num).
      ~((n:num) = 0)
      ==> (!(m:num) (n:num).
               (num_coprime:num#num->bool) ((m:num),(n:num))
               ==> (f:num->num) ((m:num) * (n:num)) =
                   (f:num->num) (m:num) * (f:num->num) (n:num))
      ==> (f:num->num) 1 = 1
      ==> (f:num->num) (n:num) =
          (nproduct:(num->bool)->(num->num)->num)
          {(p:num) | (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n:num)}
          (\(p:num).
               (f:num->num)
               ((p:num) EXP (index:num->num->num) (p:num) (n:num))) [2]
  proof
    let f be num->num;
    let n be num;
    assume ~((n:num) = 0) [3];
    assume !(m:num) (n:num).
               (num_coprime:num#num->bool) ((m:num),(n:num))
               ==> (f:num->num) ((m:num) * (n:num)) =
                   (f:num->num) (m:num) * (f:num->num) (n:num) [4];
    assume (f:num->num) 1 = 1 [5];
    (n:num) = 1
    ==> (f:num->num) (n:num) =
        (nproduct:(num->bool)->(num->num)->num)
        {(p:num) | (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (n:num)}
        (\(p:num).
             (f:num->num)
             ((p:num) EXP (index:num->num->num) (p:num) (n:num))) [6]
    proof
      assume (n:num) = 1 [7];
      1 =
      (nproduct:(num->bool)->(num->num)->num) {(p:num) | (F:bool)}
      (\(p:num).
           (f:num->num) ((p:num) EXP (index:num->num->num) (p:num) 1)) [8]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [EMPTY_GSPEC; NPRODUCT_CLAUSES]),5,4,3,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [MESON [PRIME_1; DIVIDES_ONE] (parse_term "~(prime p /\\ p divides 1)")]),5,4,3,7,8;
    ~((n:num) = 1)
    ==> (f:num->num) (n:num) =
        (nproduct:(num->bool)->(num->num)->num)
        {(p:num) | (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (n:num)}
        (\(p:num).
             (f:num->num)
             ((p:num) EXP (index:num->num->num) (p:num) (n:num))) [9]
    proof
      assume ~((n:num) = 1) [10];
      !(a:num) (b:num).
          1 < (a:num) /\
          1 < (b:num) /\
          (num_coprime:num#num->bool) ((a:num),(b:num)) /\
          (f:num->num) (a:num) =
          (nproduct:(num->bool)->(num->num)->num)
          {(p:num) | (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (a:num)}
          (\(p:num).
               (f:num->num)
               ((p:num) EXP (index:num->num->num) (p:num) (a:num))) /\
          (f:num->num) (b:num) =
          (nproduct:(num->bool)->(num->num)->num)
          {(p:num) | (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (b:num)}
          (\(p:num).
               (f:num->num)
               ((p:num) EXP (index:num->num->num) (p:num) (b:num)))
          ==> (f:num->num) ((a:num) * (b:num)) =
              (nproduct:(num->bool)->(num->num)->num)
              {(p:num) | (prime:num->bool) (p:num) /\
                         (num_divides:num->num->bool) (p:num)
                         ((a:num) * (b:num))}
              (\(p:num).
                   (f:num->num)
                   ((p:num) EXP
                    (index:num->num->num) (p:num) ((a:num) * (b:num)))) [11]
      proof
        let a b be num;
        ((((==>) :bool->bool->bool)
          ((num_coprime :num#num->bool)
           ((((,) :num->num->num#num) (a :num)) (b :num))))
         ((((==>) :bool->bool->bool)
           ((((<) :num->num->bool)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
            (b :num)))
          ((((==>) :bool->bool->bool)
            ((((<) :num->num->bool)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
             (a :num)))
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               ((((=) :num->num->bool) ((f :num->num) (a :num)))
                (((nproduct :(num->bool)->(num->num)->num)
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(num->bool)->bool)
                     (\(p :num).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        ((((/\) :bool->bool->bool)
                          ((prime :num->bool) (p :num)))
                         (((num_divides :num->num->bool) (p :num))
                          (a :num)))) (p :num)))))))
                 (\(p :num).
                  ((f :num->num)
                   ((((EXP) :num->num->num) (p :num))
                    (((index :num->num->num) (p :num)) (a :num))))))))
              ((((=) :num->num->bool) ((f :num->num) (b :num)))
               (((nproduct :(num->bool)->(num->num)->num)
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(p :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       ((((/\) :bool->bool->bool)
                         ((prime :num->bool) (p :num)))
                        (((num_divides :num->num->bool) (p :num))
                         (b :num)))) (p :num)))))))
                (\(p :num).
                 ((f :num->num)
                  ((((EXP) :num->num->num) (p :num))
                   (((index :num->num->num) (p :num)) (b :num)))))))))
            ((((=) :num->num->bool)
              ((((*) :num->num->num)
                (((nproduct :(num->bool)->(num->num)->num)
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(num->bool)->bool)
                     (\(p :num).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        ((((/\) :bool->bool->bool)
                          ((prime :num->bool) (p :num)))
                         (((num_divides :num->num->bool) (p :num))
                          (a :num)))) (p :num)))))))
                 (\(p :num).
                  ((f :num->num)
                   ((((EXP) :num->num->num) (p :num))
                    (((index :num->num->num) (p :num)) (a :num)))))))
               (((nproduct :(num->bool)->(num->num)->num)
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(p :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       ((((/\) :bool->bool->bool)
                         ((prime :num->bool) (p :num)))
                        (((num_divides :num->num->bool) (p :num))
                         (b :num)))) (p :num)))))))
                (\(p :num).
                 ((f :num->num)
                  ((((EXP) :num->num->num) (p :num))
                   (((index :num->num->num) (p :num)) (b :num))))))))
             (((nproduct :(num->bool)->(num->num)->num)
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(p :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     ((((/\) :bool->bool->bool)
                       ((prime :num->bool) (p :num)))
                      (((num_divides :num->num->bool) (p :num))
                       ((((*) :num->num->num) (a :num)) (b :num)))))
                    (p :num)))))))
              (\(p :num).
               ((f :num->num)
                ((((EXP) :num->num->num) (p :num))
                 (((index :num->num->num) (p :num))
                  ((((*) :num->num->num) (a :num)) (b :num)))))))))))) [12]
        proof
          assume (num_coprime:num#num->bool) ((a:num),(b:num)) [13];
          assume 1 < (b:num) [14];
          assume 1 < (a:num) [15];
          !(x:num).
              ~(((prime:num->bool) (x:num) /\
                 (num_divides:num->num->bool) (x:num) (a:num)) /\
                (prime:num->bool) (x:num) /\
                (num_divides:num->num->bool) (x:num) (b:num)) [16]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [COPRIME_PRIME_EQ]),5,4,15,14,13;
          (DISJOINT:(num->bool)->(num->bool)->bool)
          {(p:num) | (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (a:num)}
          {(p:num) | (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (b:num)} [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [DISJOINT; EXTENSION; IN_ELIM_THM; IN_INTER; NOT_IN_EMPTY]),5,4,15,14,13,16;
          !(p:num).
              (p:num) IN
              {(p:num) | (prime:num->bool) (p:num) /\
                         (num_divides:num->num->bool) (p:num) (a:num)}
              ==> (\(p:num).
                       (f:num->num)
                       ((p:num) EXP
                        (index:num->num->num) (p:num) (a:num)))
                  (p:num) =
                  (\(p:num).
                       (f:num->num)
                       ((p:num) EXP
                        (index:num->num->num) (p:num)
                        ((a:num) * (b:num))))
                  (p:num) [18]
          proof
            let p be num;
            (num_divides:num->num->bool) (p:num) (a:num)
            ==> (prime:num->bool) (p:num)
            ==> (f:num->num)
                ((p:num) EXP (index:num->num->num) (p:num) (a:num)) =
                (f:num->num)
                ((p:num) EXP
                 (index:num->num->num) (p:num) ((a:num) * (b:num))) [19]
            proof
              assume (num_divides:num->num->bool) (p:num) (a:num) [20];
              assume (prime:num->bool) (p:num) [21];
              (b:num) = 0 \/
              (p:num) = 1 \/
              ~(num_divides:num->num->bool) (p:num) (b:num) [22]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [COPRIME_PRIME_EQ]),5,4,15,14,13,21,20;
              (index:num->num->num) (p:num) (b:num) = 0 [23]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INDEX_EQ_0]),5,4,15,14,13,21,20,22;
              (index:num->num->num) (p:num) (a:num) +
              (index:num->num->num) (p:num) (b:num) =
              (index:num->num->num) (p:num) (a:num) [24]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EQ_ADD_LCANCEL_0; EQ_ADD_RCANCEL_0]),5,4,15,14,13,21,20,23;
              (index:num->num->num) (p:num) ((a:num) * (b:num)) =
              (index:num->num->num) (p:num) (a:num) [25]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [INDEX_MUL; ARITH_RULE (parse_term "1 < p ==> ~(p = 0)")]),5,4,15,14,13,21,20,24;
              (index:num->num->num) (p:num) (a:num) =
              (index:num->num->num) (p:num) ((a:num) * (b:num)) [26]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),5,4,15,14,13,21,20,25;
              (p:num) EXP (index:num->num->num) (p:num) (a:num) =
              (p:num) EXP
              (index:num->num->num) (p:num) ((a:num) * (b:num)) [27]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),5,4,15,14,13,21,20,26;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),5,4,15,14,13,21,20,27;
            (prime:num->bool) (p:num) /\
            (num_divides:num->num->bool) (p:num) (a:num)
            ==> (f:num->num)
                ((p:num) EXP (index:num->num->num) (p:num) (a:num)) =
                (f:num->num)
                ((p:num) EXP
                 (index:num->num->num) (p:num) ((a:num) * (b:num))) [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),5,4,15,14,13,19;
          qed
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM])),5,4,15,14,13,28;
          !(x:num).
              (x:num) IN
              {(p:num) | (prime:num->bool) (p:num) /\
                         (num_divides:num->num->bool) (p:num) (a:num)}
              ==> (\(p:num).
                       (f:num->num)
                       ((p:num) EXP
                        (index:num->num->num) (p:num) (a:num)))
                  (x:num) =
                  (\(p:num).
                       (f:num->num)
                       ((p:num) EXP
                        (index:num->num->num) (p:num)
                        ((a:num) * (b:num))))
                  (x:num) [29]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "p:num"))),5,4,15,14,13,18;
          ((((=) :num->num->bool)
            (((nproduct :(num->bool)->(num->num)->num)
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(p :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((((/\) :bool->bool->bool)
                      ((prime :num->bool) (p :num)))
                     (((num_divides :num->num->bool) (p :num))
                      (a :num)))) (p :num)))))))
             (\(p :num).
              ((f :num->num)
               ((((EXP) :num->num->num) (p :num))
                (((index :num->num->num) (p :num)) (a :num)))))))
           (((nproduct :(num->bool)->(num->num)->num)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(p :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((/\) :bool->bool->bool)
                     ((prime :num->bool) (p :num)))
                    (((num_divides :num->num->bool) (p :num)) (a :num))))
                  (p :num)))))))
            (\(p :num).
             ((f :num->num)
              ((((EXP) :num->num->num) (p :num))
               (((index :num->num->num) (p :num))
                ((((*) :num->num->num) (a :num)) (b :num)))))))) [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NPRODUCT_EQ),5,4,15,14,13,29;
          !(p:num).
              (p:num) IN
              {(p:num) | (prime:num->bool) (p:num) /\
                         (num_divides:num->num->bool) (p:num) (b:num)}
              ==> (\(p:num).
                       (f:num->num)
                       ((p:num) EXP
                        (index:num->num->num) (p:num) (b:num)))
                  (p:num) =
                  (\(p:num).
                       (f:num->num)
                       ((p:num) EXP
                        (index:num->num->num) (p:num)
                        ((a:num) * (b:num))))
                  (p:num) [31]
          proof
            let p be num;
            (num_divides:num->num->bool) (p:num) (b:num)
            ==> (prime:num->bool) (p:num)
            ==> (f:num->num)
                ((p:num) EXP (index:num->num->num) (p:num) (b:num)) =
                (f:num->num)
                ((p:num) EXP
                 (index:num->num->num) (p:num) ((a:num) * (b:num))) [32]
            proof
              assume (num_divides:num->num->bool) (p:num) (b:num) [33];
              assume (prime:num->bool) (p:num) [34];
              (a:num) = 0 \/
              (p:num) = 1 \/
              ~(num_divides:num->num->bool) (p:num) (a:num) [35]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [COPRIME_PRIME_EQ]),5,4,15,14,13,34,33;
              (index:num->num->num) (p:num) (a:num) = 0 [36]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INDEX_EQ_0]),5,4,15,14,13,34,33,35;
              (index:num->num->num) (p:num) (a:num) +
              (index:num->num->num) (p:num) (b:num) =
              (index:num->num->num) (p:num) (b:num) [37]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EQ_ADD_LCANCEL_0; EQ_ADD_RCANCEL_0]),5,4,15,14,13,34,33,36;
              (index:num->num->num) (p:num) ((a:num) * (b:num)) =
              (index:num->num->num) (p:num) (b:num) [38]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [INDEX_MUL; ARITH_RULE (parse_term "1 < p ==> ~(p = 0)")]),5,4,15,14,13,34,33,37;
              (index:num->num->num) (p:num) (b:num) =
              (index:num->num->num) (p:num) ((a:num) * (b:num)) [39]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),5,4,15,14,13,34,33,38;
              (p:num) EXP (index:num->num->num) (p:num) (b:num) =
              (p:num) EXP
              (index:num->num->num) (p:num) ((a:num) * (b:num)) [40]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),5,4,15,14,13,34,33,39;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),5,4,15,14,13,34,33,40;
            (prime:num->bool) (p:num) /\
            (num_divides:num->num->bool) (p:num) (b:num)
            ==> (f:num->num)
                ((p:num) EXP (index:num->num->num) (p:num) (b:num)) =
                (f:num->num)
                ((p:num) EXP
                 (index:num->num->num) (p:num) ((a:num) * (b:num))) [41]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),5,4,15,14,13,32;
          qed
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM])),5,4,15,14,13,41;
          !(x:num).
              (x:num) IN
              {(p:num) | (prime:num->bool) (p:num) /\
                         (num_divides:num->num->bool) (p:num) (b:num)}
              ==> (\(p:num).
                       (f:num->num)
                       ((p:num) EXP
                        (index:num->num->num) (p:num) (b:num)))
                  (x:num) =
                  (\(p:num).
                       (f:num->num)
                       ((p:num) EXP
                        (index:num->num->num) (p:num)
                        ((a:num) * (b:num))))
                  (x:num) [42]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "p:num"))),5,4,15,14,13,31;
          ((((=) :num->num->bool)
            (((nproduct :(num->bool)->(num->num)->num)
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(p :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((((/\) :bool->bool->bool)
                      ((prime :num->bool) (p :num)))
                     (((num_divides :num->num->bool) (p :num))
                      (b :num)))) (p :num)))))))
             (\(p :num).
              ((f :num->num)
               ((((EXP) :num->num->num) (p :num))
                (((index :num->num->num) (p :num)) (b :num)))))))
           (((nproduct :(num->bool)->(num->num)->num)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(p :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((/\) :bool->bool->bool)
                     ((prime :num->bool) (p :num)))
                    (((num_divides :num->num->bool) (p :num)) (b :num))))
                  (p :num)))))))
            (\(p :num).
             ((f :num->num)
              ((((EXP) :num->num->num) (p :num))
               (((index :num->num->num) (p :num))
                ((((*) :num->num->num) (a :num)) (b :num)))))))) [43]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NPRODUCT_EQ),5,4,15,14,13,42;
          ((((=) :num->num->bool)
            ((((*) :num->num->num)
              (((nproduct :(num->bool)->(num->num)->num)
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(p :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      ((((/\) :bool->bool->bool)
                        ((prime :num->bool) (p :num)))
                       (((num_divides :num->num->bool) (p :num))
                        (a :num)))) (p :num)))))))
               (\(p :num).
                ((f :num->num)
                 ((((EXP) :num->num->num) (p :num))
                  (((index :num->num->num) (p :num)) (a :num)))))))
             (((nproduct :(num->bool)->(num->num)->num)
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(p :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     ((((/\) :bool->bool->bool)
                       ((prime :num->bool) (p :num)))
                      (((num_divides :num->num->bool) (p :num))
                       (b :num)))) (p :num)))))))
              (\(p :num).
               ((f :num->num)
                ((((EXP) :num->num->num) (p :num))
                 (((index :num->num->num) (p :num)) (b :num))))))))
           ((((*) :num->num->num)
             (((nproduct :(num->bool)->(num->num)->num)
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(p :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     ((((/\) :bool->bool->bool)
                       ((prime :num->bool) (p :num)))
                      (((num_divides :num->num->bool) (p :num))
                       (a :num)))) (p :num)))))))
              (\(p :num).
               ((f :num->num)
                ((((EXP) :num->num->num) (p :num))
                 (((index :num->num->num) (p :num))
                  ((((*) :num->num->num) (a :num)) (b :num))))))))
            (((nproduct :(num->bool)->(num->num)->num)
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(p :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((((/\) :bool->bool->bool)
                      ((prime :num->bool) (p :num)))
                     (((num_divides :num->num->bool) (p :num))
                      (b :num)))) (p :num)))))))
             (\(p :num).
              ((f :num->num)
               ((((EXP) :num->num->num) (p :num))
                (((index :num->num->num) (p :num))
                 ((((*) :num->num->num) (a :num)) (b :num))))))))) [44]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (BINOP_TAC),5,4,15,14,13,30,43;
          ((((==>) :bool->bool->bool)
            ((((=) :num->num->bool)
              (((nproduct :(num->bool)->(num->num)->num)
                ((((UNION) :(num->bool)->(num->bool)->num->bool)
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(num->bool)->bool)
                     (\(p :num).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        ((((/\) :bool->bool->bool)
                          ((prime :num->bool) (p :num)))
                         (((num_divides :num->num->bool) (p :num))
                          (a :num)))) (p :num)))))))
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(p :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       ((((/\) :bool->bool->bool)
                         ((prime :num->bool) (p :num)))
                        (((num_divides :num->num->bool) (p :num))
                         (b :num)))) (p :num))))))))
               (\(p :num).
                ((f :num->num)
                 ((((EXP) :num->num->num) (p :num))
                  (((index :num->num->num) (p :num))
                   ((((*) :num->num->num) (a :num)) (b :num))))))))
             ((((*) :num->num->num)
               (((nproduct :(num->bool)->(num->num)->num)
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(p :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       ((((/\) :bool->bool->bool)
                         ((prime :num->bool) (p :num)))
                        (((num_divides :num->num->bool) (p :num))
                         (a :num)))) (p :num)))))))
                (\(p :num).
                 ((f :num->num)
                  ((((EXP) :num->num->num) (p :num))
                   (((index :num->num->num) (p :num))
                    ((((*) :num->num->num) (a :num)) (b :num))))))))
              (((nproduct :(num->bool)->(num->num)->num)
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(p :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      ((((/\) :bool->bool->bool)
                        ((prime :num->bool) (p :num)))
                       (((num_divides :num->num->bool) (p :num))
                        (b :num)))) (p :num)))))))
               (\(p :num).
                ((f :num->num)
                 ((((EXP) :num->num->num) (p :num))
                  (((index :num->num->num) (p :num))
                   ((((*) :num->num->num) (a :num)) (b :num))))))))))
           ((((=) :num->num->bool)
             ((((*) :num->num->num)
               (((nproduct :(num->bool)->(num->num)->num)
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(p :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       ((((/\) :bool->bool->bool)
                         ((prime :num->bool) (p :num)))
                        (((num_divides :num->num->bool) (p :num))
                         (a :num)))) (p :num)))))))
                (\(p :num).
                 ((f :num->num)
                  ((((EXP) :num->num->num) (p :num))
                   (((index :num->num->num) (p :num)) (a :num)))))))
              (((nproduct :(num->bool)->(num->num)->num)
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(p :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      ((((/\) :bool->bool->bool)
                        ((prime :num->bool) (p :num)))
                       (((num_divides :num->num->bool) (p :num))
                        (b :num)))) (p :num)))))))
               (\(p :num).
                ((f :num->num)
                 ((((EXP) :num->num->num) (p :num))
                  (((index :num->num->num) (p :num)) (b :num))))))))
            (((nproduct :(num->bool)->(num->num)->num)
              ((((UNION) :(num->bool)->(num->bool)->num->bool)
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(p :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      ((((/\) :bool->bool->bool)
                        ((prime :num->bool) (p :num)))
                       (((num_divides :num->num->bool) (p :num))
                        (a :num)))) (p :num)))))))
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(p :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     ((((/\) :bool->bool->bool)
                       ((prime :num->bool) (p :num)))
                      (((num_divides :num->num->bool) (p :num))
                       (b :num)))) (p :num))))))))
             (\(p :num).
              ((f :num->num)
               ((((EXP) :num->num->num) (p :num))
                (((index :num->num->num) (p :num))
                 ((((*) :num->num->num) (a :num)) (b :num))))))))) [45]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),5,4,15,14,13,44;
          ((((==>) :bool->bool->bool)
            ((((==>) :bool->bool->bool)
              (((DISJOINT :(num->bool)->(num->bool)->bool)
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(p :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      ((((/\) :bool->bool->bool)
                        ((prime :num->bool) (p :num)))
                       (((num_divides :num->num->bool) (p :num))
                        (a :num)))) (p :num)))))))
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(p :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     ((((/\) :bool->bool->bool)
                       ((prime :num->bool) (p :num)))
                      (((num_divides :num->num->bool) (p :num))
                       (b :num)))) (p :num))))))))
             ((((=) :num->num->bool)
               (((nproduct :(num->bool)->(num->num)->num)
                 ((((UNION) :(num->bool)->(num->bool)->num->bool)
                   ((GSPEC :(num->bool)->num->bool)
                    (\(v :num).
                     (((?) :(num->bool)->bool)
                      (\(p :num).
                       ((((SETSPEC :num->bool->num->bool) (v :num))
                         ((((/\) :bool->bool->bool)
                           ((prime :num->bool) (p :num)))
                          (((num_divides :num->num->bool) (p :num))
                           (a :num)))) (p :num)))))))
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(num->bool)->bool)
                     (\(p :num).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        ((((/\) :bool->bool->bool)
                          ((prime :num->bool) (p :num)))
                         (((num_divides :num->num->bool) (p :num))
                          (b :num)))) (p :num))))))))
                (\(p :num).
                 ((f :num->num)
                  ((((EXP) :num->num->num) (p :num))
                   (((index :num->num->num) (p :num))
                    ((((*) :num->num->num) (a :num)) (b :num))))))))
              ((((*) :num->num->num)
                (((nproduct :(num->bool)->(num->num)->num)
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(num->bool)->bool)
                     (\(p :num).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        ((((/\) :bool->bool->bool)
                          ((prime :num->bool) (p :num)))
                         (((num_divides :num->num->bool) (p :num))
                          (a :num)))) (p :num)))))))
                 (\(p :num).
                  ((f :num->num)
                   ((((EXP) :num->num->num) (p :num))
                    (((index :num->num->num) (p :num))
                     ((((*) :num->num->num) (a :num)) (b :num))))))))
               (((nproduct :(num->bool)->(num->num)->num)
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(p :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       ((((/\) :bool->bool->bool)
                         ((prime :num->bool) (p :num)))
                        (((num_divides :num->num->bool) (p :num))
                         (b :num)))) (p :num)))))))
                (\(p :num).
                 ((f :num->num)
                  ((((EXP) :num->num->num) (p :num))
                   (((index :num->num->num) (p :num))
                    ((((*) :num->num->num) (a :num)) (b :num)))))))))))
           ((((=) :num->num->bool)
             ((((*) :num->num->num)
               (((nproduct :(num->bool)->(num->num)->num)
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(p :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       ((((/\) :bool->bool->bool)
                         ((prime :num->bool) (p :num)))
                        (((num_divides :num->num->bool) (p :num))
                         (a :num)))) (p :num)))))))
                (\(p :num).
                 ((f :num->num)
                  ((((EXP) :num->num->num) (p :num))
                   (((index :num->num->num) (p :num)) (a :num)))))))
              (((nproduct :(num->bool)->(num->num)->num)
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(p :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      ((((/\) :bool->bool->bool)
                        ((prime :num->bool) (p :num)))
                       (((num_divides :num->num->bool) (p :num))
                        (b :num)))) (p :num)))))))
               (\(p :num).
                ((f :num->num)
                 ((((EXP) :num->num->num) (p :num))
                  (((index :num->num->num) (p :num)) (b :num))))))))
            (((nproduct :(num->bool)->(num->num)->num)
              ((((UNION) :(num->bool)->(num->bool)->num->bool)
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(p :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      ((((/\) :bool->bool->bool)
                        ((prime :num->bool) (p :num)))
                       (((num_divides :num->num->bool) (p :num))
                        (a :num)))) (p :num)))))))
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(p :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     ((((/\) :bool->bool->bool)
                       ((prime :num->bool) (p :num)))
                      (((num_divides :num->num->bool) (p :num))
                       (b :num)))) (p :num))))))))
             (\(p :num).
              ((f :num->num)
               ((((EXP) :num->num->num) (p :num))
                (((index :num->num->num) (p :num))
                 ((((*) :num->num->num) (a :num)) (b :num))))))))) [46]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ANTS_TAC),5,4,15,14,13,17,45;
          ((((==>) :bool->bool->bool)
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((FINITE :(num->bool)->bool)
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(p :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       ((((/\) :bool->bool->bool)
                         ((prime :num->bool) (p :num)))
                        (((num_divides :num->num->bool) (p :num))
                         (a :num)))) (p :num))))))))
               ((((/\) :bool->bool->bool)
                 ((FINITE :(num->bool)->bool)
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(num->bool)->bool)
                     (\(p :num).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        ((((/\) :bool->bool->bool)
                          ((prime :num->bool) (p :num)))
                         (((num_divides :num->num->bool) (p :num))
                          (b :num)))) (p :num))))))))
                (((DISJOINT :(num->bool)->(num->bool)->bool)
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(num->bool)->bool)
                     (\(p :num).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        ((((/\) :bool->bool->bool)
                          ((prime :num->bool) (p :num)))
                         (((num_divides :num->num->bool) (p :num))
                          (a :num)))) (p :num)))))))
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(p :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       ((((/\) :bool->bool->bool)
                         ((prime :num->bool) (p :num)))
                        (((num_divides :num->num->bool) (p :num))
                         (b :num)))) (p :num))))))))))
             ((((=) :num->num->bool)
               (((nproduct :(num->bool)->(num->num)->num)
                 ((((UNION) :(num->bool)->(num->bool)->num->bool)
                   ((GSPEC :(num->bool)->num->bool)
                    (\(v :num).
                     (((?) :(num->bool)->bool)
                      (\(p :num).
                       ((((SETSPEC :num->bool->num->bool) (v :num))
                         ((((/\) :bool->bool->bool)
                           ((prime :num->bool) (p :num)))
                          (((num_divides :num->num->bool) (p :num))
                           (a :num)))) (p :num)))))))
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(num->bool)->bool)
                     (\(p :num).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        ((((/\) :bool->bool->bool)
                          ((prime :num->bool) (p :num)))
                         (((num_divides :num->num->bool) (p :num))
                          (b :num)))) (p :num))))))))
                (\(p :num).
                 ((f :num->num)
                  ((((EXP) :num->num->num) (p :num))
                   (((index :num->num->num) (p :num))
                    ((((*) :num->num->num) (a :num)) (b :num))))))))
              ((((*) :num->num->num)
                (((nproduct :(num->bool)->(num->num)->num)
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(num->bool)->bool)
                     (\(p :num).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        ((((/\) :bool->bool->bool)
                          ((prime :num->bool) (p :num)))
                         (((num_divides :num->num->bool) (p :num))
                          (a :num)))) (p :num)))))))
                 (\(p :num).
                  ((f :num->num)
                   ((((EXP) :num->num->num) (p :num))
                    (((index :num->num->num) (p :num))
                     ((((*) :num->num->num) (a :num)) (b :num))))))))
               (((nproduct :(num->bool)->(num->num)->num)
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(p :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       ((((/\) :bool->bool->bool)
                         ((prime :num->bool) (p :num)))
                        (((num_divides :num->num->bool) (p :num))
                         (b :num)))) (p :num)))))))
                (\(p :num).
                 ((f :num->num)
                  ((((EXP) :num->num->num) (p :num))
                   (((index :num->num->num) (p :num))
                    ((((*) :num->num->num) (a :num)) (b :num)))))))))))
           ((((=) :num->num->bool)
             ((((*) :num->num->num)
               (((nproduct :(num->bool)->(num->num)->num)
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(p :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       ((((/\) :bool->bool->bool)
                         ((prime :num->bool) (p :num)))
                        (((num_divides :num->num->bool) (p :num))
                         (a :num)))) (p :num)))))))
                (\(p :num).
                 ((f :num->num)
                  ((((EXP) :num->num->num) (p :num))
                   (((index :num->num->num) (p :num)) (a :num)))))))
              (((nproduct :(num->bool)->(num->num)->num)
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(p :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      ((((/\) :bool->bool->bool)
                        ((prime :num->bool) (p :num)))
                       (((num_divides :num->num->bool) (p :num))
                        (b :num)))) (p :num)))))))
               (\(p :num).
                ((f :num->num)
                 ((((EXP) :num->num->num) (p :num))
                  (((index :num->num->num) (p :num)) (b :num))))))))
            (((nproduct :(num->bool)->(num->num)->num)
              ((((UNION) :(num->bool)->(num->bool)->num->bool)
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(p :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      ((((/\) :bool->bool->bool)
                        ((prime :num->bool) (p :num)))
                       (((num_divides :num->num->bool) (p :num))
                        (a :num)))) (p :num)))))))
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(p :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     ((((/\) :bool->bool->bool)
                       ((prime :num->bool) (p :num)))
                      (((num_divides :num->num->bool) (p :num))
                       (b :num)))) (p :num))))))))
             (\(p :num).
              ((f :num->num)
               ((((EXP) :num->num->num) (p :num))
                (((index :num->num->num) (p :num))
                 ((((*) :num->num->num) (a :num)) (b :num))))))))) [47]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [FINITE_SPECIAL_DIVISORS; ARITH_RULE (parse_term "1 < p ==> ~(p = 0)")]),5,4,15,14,13,46;
          ((((=) :num->num->bool)
            ((((*) :num->num->num)
              (((nproduct :(num->bool)->(num->num)->num)
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(p :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      ((((/\) :bool->bool->bool)
                        ((prime :num->bool) (p :num)))
                       (((num_divides :num->num->bool) (p :num))
                        (a :num)))) (p :num)))))))
               (\(p :num).
                ((f :num->num)
                 ((((EXP) :num->num->num) (p :num))
                  (((index :num->num->num) (p :num)) (a :num)))))))
             (((nproduct :(num->bool)->(num->num)->num)
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(p :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     ((((/\) :bool->bool->bool)
                       ((prime :num->bool) (p :num)))
                      (((num_divides :num->num->bool) (p :num))
                       (b :num)))) (p :num)))))))
              (\(p :num).
               ((f :num->num)
                ((((EXP) :num->num->num) (p :num))
                 (((index :num->num->num) (p :num)) (b :num))))))))
           (((nproduct :(num->bool)->(num->num)->num)
             ((((UNION) :(num->bool)->(num->bool)->num->bool)
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(p :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     ((((/\) :bool->bool->bool)
                       ((prime :num->bool) (p :num)))
                      (((num_divides :num->num->bool) (p :num))
                       (a :num)))) (p :num)))))))
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(p :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((((/\) :bool->bool->bool)
                      ((prime :num->bool) (p :num)))
                     (((num_divides :num->num->bool) (p :num))
                      (b :num)))) (p :num))))))))
            (\(p :num).
             ((f :num->num)
              ((((EXP) :num->num->num) (p :num))
               (((index :num->num->num) (p :num))
                ((((*) :num->num->num) (a :num)) (b :num)))))))) [48] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (W
  ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhand rand) NPRODUCT_UNION)) rand)
     snd)),5,4,15,14,13,47;
          (nproduct:(num->bool)->(num->num)->num)
          {(p:num) | (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (a:num)}
          (\(p:num).
               (f:num->num)
               ((p:num) EXP (index:num->num->num) (p:num) (a:num))) *
          (nproduct:(num->bool)->(num->num)->num)
          {(p:num) | (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (b:num)}
          (\(p:num).
               (f:num->num)
               ((p:num) EXP (index:num->num->num) (p:num) (b:num))) =
          (nproduct:(num->bool)->(num->num)->num)
          {(p:num) | (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (a:num) \/
                     (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (b:num)}
          (\(p:num).
               (f:num->num)
               ((p:num) EXP
                (index:num->num->num) (p:num) ((a:num) * (b:num)))) [49]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [SET_RULE (parse_term "{x | P x \\/ Q x} = {x | P x} UNION {x | Q x}")]),5,4,15,14,13,48;
          (nproduct:(num->bool)->(num->num)->num)
          {(p:num) | (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (a:num)}
          (\(p:num).
               (f:num->num)
               ((p:num) EXP (index:num->num->num) (p:num) (a:num))) *
          (nproduct:(num->bool)->(num->num)->num)
          {(p:num) | (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (b:num)}
          (\(p:num).
               (f:num->num)
               ((p:num) EXP (index:num->num->num) (p:num) (b:num))) =
          (nproduct:(num->bool)->(num->num)->num)
          {(p:num) | (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num)
                     ((a:num) * (b:num))}
          (\(p:num).
               (f:num->num)
               ((p:num) EXP
                (index:num->num->num) (p:num) ((a:num) * (b:num)))) [50]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [MESON [PRIME_DIVPROD_EQ]
     (parse_term
        "prime p /\\ p divides a * b <=>\n      prime p /\\ p divides a \\/ prime p /\\ p divides b")]),5,4,15,14,13,49;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN SUBST1_TAC)),5,4,15,14,13,50;
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((<) :num->num->bool)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
             (a :num)))
           ((((/\) :bool->bool->bool)
             ((((<) :num->num->bool)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              (b :num)))
            ((((/\) :bool->bool->bool)
              ((num_coprime :num#num->bool)
               ((((,) :num->num->num#num) (a :num)) (b :num))))
             ((((/\) :bool->bool->bool)
               ((((=) :num->num->bool) ((f :num->num) (a :num)))
                (((nproduct :(num->bool)->(num->num)->num)
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(num->bool)->bool)
                     (\(p :num).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        ((((/\) :bool->bool->bool)
                          ((prime :num->bool) (p :num)))
                         (((num_divides :num->num->bool) (p :num))
                          (a :num)))) (p :num)))))))
                 (\(p :num).
                  ((f :num->num)
                   ((((EXP) :num->num->num) (p :num))
                    (((index :num->num->num) (p :num)) (a :num))))))))
              ((((=) :num->num->bool) ((f :num->num) (b :num)))
               (((nproduct :(num->bool)->(num->num)->num)
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(p :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       ((((/\) :bool->bool->bool)
                         ((prime :num->bool) (p :num)))
                        (((num_divides :num->num->bool) (p :num))
                         (b :num)))) (p :num)))))))
                (\(p :num).
                 ((f :num->num)
                  ((((EXP) :num->num->num) (p :num))
                   (((index :num->num->num) (p :num)) (b :num))))))))))))
         ((((=) :num->num->bool)
           ((((*) :num->num->num)
             (((nproduct :(num->bool)->(num->num)->num)
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(p :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     ((((/\) :bool->bool->bool)
                       ((prime :num->bool) (p :num)))
                      (((num_divides :num->num->bool) (p :num))
                       (a :num)))) (p :num)))))))
              (\(p :num).
               ((f :num->num)
                ((((EXP) :num->num->num) (p :num))
                 (((index :num->num->num) (p :num)) (a :num)))))))
            (((nproduct :(num->bool)->(num->num)->num)
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(p :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((((/\) :bool->bool->bool)
                      ((prime :num->bool) (p :num)))
                     (((num_divides :num->num->bool) (p :num))
                      (b :num)))) (p :num)))))))
             (\(p :num).
              ((f :num->num)
               ((((EXP) :num->num->num) (p :num))
                (((index :num->num->num) (p :num)) (b :num))))))))
          (((nproduct :(num->bool)->(num->num)->num)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(p :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((((/\) :bool->bool->bool)
                    ((prime :num->bool) (p :num)))
                   (((num_divides :num->num->bool) (p :num))
                    ((((*) :num->num->num) (a :num)) (b :num)))))
                 (p :num)))))))
           (\(p :num).
            ((f :num->num)
             ((((EXP) :num->num->num) (p :num))
              (((index :num->num->num) (p :num))
               ((((*) :num->num->num) (a :num)) (b :num))))))))) [51]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REPLICATE_TAC 3 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),5,4,12;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC []),5,4,51;
      !(p:num) (k:num).
          (prime:num->bool) (p:num) /\ ~((k:num) = 0)
          ==> (f:num->num) ((p:num) EXP (k:num)) =
              (f:num->num)
              ((p:num) EXP
               ((k:num) *
                (if (p:num) = 0 \/ (p:num) = 1 then 0 else 1))) [52]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [PRIME_0; PRIME_1; MULT_CLAUSES]),5,4;
      !(p:num) (k:num).
          (prime:num->bool) (p:num) /\ ~((k:num) = 0)
          ==> (f:num->num) ((p:num) EXP (k:num)) =
              (f:num->num)
              ((p:num) EXP ((k:num) * (if (p:num) <= 1 then 0 else 1))) [53]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "p <= 1 <=> p = 0 \\/ p = 1")]),5,4,52;
      !(p:num) (k:num).
          (prime:num->bool) (p:num) /\ ~((k:num) = 0)
          ==> (f:num->num) ((p:num) EXP (k:num)) =
              (f:num->num)
              ((p:num) EXP
               (index:num->num->num) (p:num) ((p:num) EXP (k:num))) [54]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [INDEX_EXP; INDEX_REFL]),5,4,53;
      !(p:num) (k:num).
          (prime:num->bool) (p:num) /\ ~((k:num) = 0)
          ==> (f:num->num) ((p:num) EXP (k:num)) =
              (nproduct:(num->bool)->(num->num)->num)
              {(p':num) | (p':num) = (p:num)}
              (\(p':num).
                   (f:num->num)
                   ((p':num) EXP
                    (index:num->num->num) (p':num)
                    ((p:num) EXP (k:num)))) [55]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SING_GSPEC; NPRODUCT_SING]),5,4,54;
      !(p:num) (k:num).
          (prime:num->bool) (p:num) /\ ~((k:num) = 0)
          ==> (f:num->num) ((p:num) EXP (k:num)) =
              (nproduct:(num->bool)->(num->num)->num)
              {(p':num) | (prime:num->bool) (p':num) /\
                          (num_divides:num->num->bool) (p':num)
                          ((p:num) EXP (k:num))}
              (\(p':num).
                   (f:num->num)
                   ((p':num) EXP
                    (index:num->num->num) (p':num)
                    ((p:num) EXP (k:num)))) [56]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC
  [MESON [PRIME_DIVEXP_EQ; DIVIDES_PRIME_PRIME]
     (parse_term
        "prime p ==> (prime q /\\ q divides p EXP k <=> q = p /\\ ~(k = 0))")]),5,4,55;
      (!(a:num) (b:num).
           1 < (a:num) /\
           1 < (b:num) /\
           (num_coprime:num#num->bool) ((a:num),(b:num)) /\
           (f:num->num) (a:num) =
           (nproduct:(num->bool)->(num->num)->num)
           {(p:num) | (prime:num->bool) (p:num) /\
                      (num_divides:num->num->bool) (p:num) (a:num)}
           (\(p:num).
                (f:num->num)
                ((p:num) EXP (index:num->num->num) (p:num) (a:num))) /\
           (f:num->num) (b:num) =
           (nproduct:(num->bool)->(num->num)->num)
           {(p:num) | (prime:num->bool) (p:num) /\
                      (num_divides:num->num->bool) (p:num) (b:num)}
           (\(p:num).
                (f:num->num)
                ((p:num) EXP (index:num->num->num) (p:num) (b:num)))
           ==> (f:num->num) ((a:num) * (b:num)) =
               (nproduct:(num->bool)->(num->num)->num)
               {(p:num) | (prime:num->bool) (p:num) /\
                          (num_divides:num->num->bool) (p:num)
                          ((a:num) * (b:num))}
               (\(p:num).
                    (f:num->num)
                    ((p:num) EXP
                     (index:num->num->num) (p:num) ((a:num) * (b:num))))) /\
      (!(p:num) (k:num).
           (prime:num->bool) (p:num) /\ ~((k:num) = 0)
           ==> (f:num->num) ((p:num) EXP (k:num)) =
               (nproduct:(num->bool)->(num->num)->num)
               {(p':num) | (prime:num->bool) (p':num) /\
                           (num_divides:num->num->bool) (p':num)
                           ((p:num) EXP (k:num))}
               (\(p':num).
                    (f:num->num)
                    ((p':num) EXP
                     (index:num->num->num) (p':num)
                     ((p:num) EXP (k:num))))) [57]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),5,4,11,56;
      !(n:num).
          1 < (n:num)
          ==> (f:num->num) (n:num) =
              (nproduct:(num->bool)->(num->num)->num)
              {(p:num) | (prime:num->bool) (p:num) /\
                         (num_divides:num->num->bool) (p:num) (n:num)}
              (\(p:num).
                   (f:num->num)
                   ((p:num) EXP (index:num->num->num) (p:num) (n:num))) [58]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC INDUCT_COPRIME_STRONG),5,4,57;
      1 < (n:num)
      ==> (f:num->num) (n:num) =
          (nproduct:(num->bool)->(num->num)->num)
          {(p:num) | (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n:num)}
          (\(p:num).
               (f:num->num)
               ((p:num) EXP (index:num->num->num) (p:num) (n:num))) [59]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),5,4,58;
      ~((n:num) = 0)
      ==> ~((n:num) = 1)
      ==> (f:num->num) (n:num) =
          (nproduct:(num->bool)->(num->num)->num)
          {(p:num) | (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n:num)}
          (\(p:num).
               (f:num->num)
               ((p:num) EXP (index:num->num->num) (p:num) (n:num))) [60]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [IMP_IMP; ARITH_RULE (parse_term "~(n = 0) /\\ ~(n = 1) <=> 1 < n")]),5,4,59;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC [parse_term "~(n = 1)"; parse_term "~(n = 0)"]),5,4,3,10,60;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "n = 1")),5,4,3,6,9;
  !(f:num->num) (n:num).
      ((f:num->num) 1 = 1 /\
       (!(m:num) (n:num).
            (num_coprime:num#num->bool) ((m:num),(n:num))
            ==> (f:num->num) ((m:num) * (n:num)) =
                (f:num->num) (m:num) * (f:num->num) (n:num))) /\
      ~((n:num) = 0)
      ==> (f:num->num) (n:num) =
          (nproduct:(num->bool)->(num->num)->num)
          {(p:num) | (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n:num)}
          (\(p:num).
               (f:num->num)
               ((p:num) EXP (index:num->num->num) (p:num) (n:num))) [61]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [multiplicative]),61;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A key "building block" theorem.                                           *)
(* ------------------------------------------------------------------------- *)

let MULTIPLICATIVE_CONVOLUTION = Miz3_inline.prove
 (`!f g. multiplicative f /\ multiplicative g
         ==> multiplicative (\n. nsum {d | d divides n}
                                      (\d. f(d) * g(n DIV d)))`,
  ("@binding:Library/multiplicative.ml:95:4:MULTIPLICATIVE_CONVOLUTION:0", {miz|!(f:num->num) (g:num->num).
    (multiplicative:(num->num)->bool) (f:num->num) /\
    (multiplicative:(num->num)->bool) (g:num->num)
    ==> (multiplicative:(num->num)->bool)
        (\(n:num).
             (nsum:(num->bool)->(num->num)->num)
             {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
             (\(d:num).
                  (f:num->num) (d:num) *
                  (g:num->num) ((n:num) DIV (d:num)))) [1]
proof
  let f g be num->num;
  (!(m:num) (n:num).
       (num_coprime:num#num->bool) ((m:num),(n:num))
       ==> (g:num->num) ((m:num) * (n:num)) =
           (g:num->num) (m:num) * (g:num->num) (n:num))
  ==> (g:num->num) 1 = 1
  ==> (!(m:num) (n:num).
           (num_coprime:num#num->bool) ((m:num),(n:num))
           ==> (f:num->num) ((m:num) * (n:num)) =
               (f:num->num) (m:num) * (f:num->num) (n:num))
  ==> (f:num->num) 1 = 1
  ==> (nsum:(num->bool)->(num->num)->num)
      {(d:num) | (num_divides:num->num->bool) (d:num) 1}
      (\(d:num). (f:num->num) (d:num) * (g:num->num) (1 DIV (d:num))) =
      1 /\
      (!(m:num) (n:num).
           ~((m:num) = 0) /\
           ~((n:num) = 0) /\
           (num_coprime:num#num->bool) ((m:num),(n:num))
           ==> (nsum:(num->bool)->(num->num)->num)
               {(d:num) | (num_divides:num->num->bool) (d:num)
                          ((m:num) * (n:num))}
               (\(d:num).
                    (f:num->num) (d:num) *
                    (g:num->num) (((m:num) * (n:num)) DIV (d:num))) =
               (nsum:(num->bool)->(num->num)->num)
               {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
               (\(x:num).
                    (nsum:(num->bool)->(num->num)->num)
                    {(d:num) | (num_divides:num->num->bool) (d:num)
                               (m:num)}
                    (\(d:num).
                         (f:num->num) (d:num) *
                         (g:num->num) ((m:num) DIV (d:num))) *
                    (f:num->num) (x:num) *
                    (g:num->num) ((n:num) DIV (x:num)))) [2]
  proof
    assume !(m:num) (n:num).
               (num_coprime:num#num->bool) ((m:num),(n:num))
               ==> (g:num->num) ((m:num) * (n:num)) =
                   (g:num->num) (m:num) * (g:num->num) (n:num) [3];
    assume (g:num->num) 1 = 1 [4];
    assume !(m:num) (n:num).
               (num_coprime:num#num->bool) ((m:num),(n:num))
               ==> (f:num->num) ((m:num) * (n:num)) =
                   (f:num->num) (m:num) * (f:num->num) (n:num) [5];
    assume (f:num->num) 1 = 1 [6];
    !(m:num) (n:num).
        ~((m:num) = 0) /\
        ~((n:num) = 0) /\
        (num_coprime:num#num->bool) ((m:num),(n:num))
        ==> (nsum:(num->bool)->(num->num)->num)
            {(d:num) | (num_divides:num->num->bool) (d:num)
                       ((m:num) * (n:num))}
            (\(d:num).
                 (f:num->num) (d:num) *
                 (g:num->num) (((m:num) * (n:num)) DIV (d:num))) =
            (nsum:(num->bool)->(num->num)->num)
            {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
            (\(x:num).
                 (nsum:(num->bool)->(num->num)->num)
                 {(d:num) | (num_divides:num->num->bool) (d:num)
                            (m:num)}
                 (\(d:num).
                      (f:num->num) (d:num) *
                      (g:num->num) ((m:num) DIV (d:num))) *
                 (f:num->num) (x:num) *
                 (g:num->num) ((n:num) DIV (x:num))) [7]
    proof
      let m n be num;
      (num_coprime:num#num->bool) ((m:num),(n:num))
      ==> ~((n:num) = 0)
      ==> ~((m:num) = 0)
      ==> (nsum:(num->bool)->(num->num)->num)
          {(d:num) | (num_divides:num->num->bool) (d:num)
                     ((m:num) * (n:num))}
          (\(d:num).
               (f:num->num) (d:num) *
               (g:num->num) (((m:num) * (n:num)) DIV (d:num))) =
          (nsum:(num->bool)->(num->num)->num)
          {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
          (\(x:num).
               (nsum:(num->bool)->(num->num)->num)
               {(d:num) | (num_divides:num->num->bool) (d:num) (m:num)}
               (\(d:num).
                    (f:num->num) (d:num) *
                    (g:num->num) ((m:num) DIV (d:num))) *
               (f:num->num) (x:num) *
               (g:num->num) ((n:num) DIV (x:num))) [8]
      proof
        assume (num_coprime:num#num->bool) ((m:num),(n:num)) [9];
        assume ~((n:num) = 0) [10];
        assume ~((m:num) = 0) [11];
        !(b1:num) (a2:num) (a1:num) (b2:num).
            (num_divides:num->num->bool) (b2:num) (m:num)
            ==> (num_divides:num->num->bool) (a2:num) (n:num)
            ==> (a1:num) * (b1:num) = (a2:num) * (b2:num)
            ==> (num_divides:num->num->bool) (b1:num) (m:num)
            ==> (num_divides:num->num->bool) (a1:num) (n:num)
            ==> (?(b':num) (c':num).
                     (a2:num) * (b2:num) = (b':num) * (c':num) /\
                     (num_divides:num->num->bool) (b':num) (m:num) /\
                     (num_divides:num->num->bool) (c':num) (n:num))
            ==> (num_divides:num->num->bool) (a1:num)
                ((b2:num) * (a2:num)) /\
                (num_coprime:num#num->bool) ((a1:num),(b2:num)) [12]
        proof
          let b1 a2 a1 b2 be num;
          assume (num_divides:num->num->bool) (b2:num) (m:num) [13];
          assume (num_divides:num->num->bool) (a2:num) (n:num) [14];
          assume (a1:num) * (b1:num) = (a2:num) * (b2:num) [15];
          assume (num_divides:num->num->bool) (b1:num) (m:num) [16];
          assume (num_divides:num->num->bool) (a1:num) (n:num) [17];
          assume ?(b':num) (c':num).
                     (a2:num) * (b2:num) = (b':num) * (c':num) /\
                     (num_divides:num->num->bool) (b':num) (m:num) /\
                     (num_divides:num->num->bool) (c':num) (n:num) [18];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [COPRIME_DIVISORS; DIVIDES_REFL; DIVIDES_RMUL; COPRIME_SYM; MULT_SYM]),6,5,4,3,11,10,9,18,17,16,15,14,13;
        !(b2:num) (a1:num) (a2:num) (b1:num).
            (num_divides:num->num->bool) (b2:num) (m:num)
            ==> (num_divides:num->num->bool) (a2:num) (n:num)
            ==> (a1:num) * (b1:num) = (a2:num) * (b2:num)
            ==> (num_divides:num->num->bool) (b1:num) (m:num)
            ==> (num_divides:num->num->bool) (a1:num) (n:num)
            ==> (?(b':num) (c':num).
                     (a2:num) * (b2:num) = (b':num) * (c':num) /\
                     (num_divides:num->num->bool) (b':num) (m:num) /\
                     (num_divides:num->num->bool) (c':num) (n:num))
            ==> (num_divides:num->num->bool) (a2:num)
                ((b1:num) * (a1:num)) /\
                (num_coprime:num#num->bool) ((a2:num),(b1:num)) [19]
        proof
          let b2 a1 a2 b1 be num;
          assume (num_divides:num->num->bool) (b2:num) (m:num) [20];
          assume (num_divides:num->num->bool) (a2:num) (n:num) [21];
          assume (a1:num) * (b1:num) = (a2:num) * (b2:num) [22];
          assume (num_divides:num->num->bool) (b1:num) (m:num) [23];
          assume (num_divides:num->num->bool) (a1:num) (n:num) [24];
          assume ?(b':num) (c':num).
                     (a2:num) * (b2:num) = (b':num) * (c':num) /\
                     (num_divides:num->num->bool) (b':num) (m:num) /\
                     (num_divides:num->num->bool) (c':num) (n:num) [25];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [COPRIME_DIVISORS; DIVIDES_REFL; DIVIDES_RMUL; COPRIME_SYM; MULT_SYM]),6,5,4,3,11,10,9,25,24,23,22,21,20;
        !(a1:num) (b2:num) (b1:num) (a2:num).
            (num_divides:num->num->bool) (b2:num) (m:num)
            ==> (num_divides:num->num->bool) (a2:num) (n:num)
            ==> (a1:num) * (b1:num) = (a2:num) * (b2:num)
            ==> (num_divides:num->num->bool) (b1:num) (m:num)
            ==> (num_divides:num->num->bool) (a1:num) (n:num)
            ==> (?(b':num) (c':num).
                     (a2:num) * (b2:num) = (b':num) * (c':num) /\
                     (num_divides:num->num->bool) (b':num) (m:num) /\
                     (num_divides:num->num->bool) (c':num) (n:num))
            ==> (num_divides:num->num->bool) (b1:num)
                ((a2:num) * (b2:num)) /\
                (num_coprime:num#num->bool) ((b1:num),(a2:num)) [26]
        proof
          let a1 b2 b1 a2 be num;
          assume (num_divides:num->num->bool) (b2:num) (m:num) [27];
          assume (num_divides:num->num->bool) (a2:num) (n:num) [28];
          assume (a1:num) * (b1:num) = (a2:num) * (b2:num) [29];
          assume (num_divides:num->num->bool) (b1:num) (m:num) [30];
          assume (num_divides:num->num->bool) (a1:num) (n:num) [31];
          assume ?(b':num) (c':num).
                     (a2:num) * (b2:num) = (b':num) * (c':num) /\
                     (num_divides:num->num->bool) (b':num) (m:num) /\
                     (num_divides:num->num->bool) (c':num) (n:num) [32];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [COPRIME_DIVISORS; DIVIDES_REFL; DIVIDES_RMUL; COPRIME_SYM; MULT_SYM]),6,5,4,3,11,10,9,32,31,30,29,28,27;
        !(a2:num) (b1:num) (b2:num) (a1:num).
            (num_divides:num->num->bool) (b2:num) (m:num)
            ==> (num_divides:num->num->bool) (a2:num) (n:num)
            ==> (a1:num) * (b1:num) = (a2:num) * (b2:num)
            ==> (num_divides:num->num->bool) (b1:num) (m:num)
            ==> (num_divides:num->num->bool) (a1:num) (n:num)
            ==> (?(b':num) (c':num).
                     (a2:num) * (b2:num) = (b':num) * (c':num) /\
                     (num_divides:num->num->bool) (b':num) (m:num) /\
                     (num_divides:num->num->bool) (c':num) (n:num))
            ==> (num_divides:num->num->bool) (b2:num)
                ((a1:num) * (b1:num)) /\
                (num_coprime:num#num->bool) ((b2:num),(a1:num)) [33]
        proof
          let a2 b1 b2 a1 be num;
          assume (num_divides:num->num->bool) (b2:num) (m:num) [34];
          assume (num_divides:num->num->bool) (a2:num) (n:num) [35];
          assume (a1:num) * (b1:num) = (a2:num) * (b2:num) [36];
          assume (num_divides:num->num->bool) (b1:num) (m:num) [37];
          assume (num_divides:num->num->bool) (a1:num) (n:num) [38];
          assume ?(b':num) (c':num).
                     (a2:num) * (b2:num) = (b':num) * (c':num) /\
                     (num_divides:num->num->bool) (b':num) (m:num) /\
                     (num_divides:num->num->bool) (c':num) (n:num) [39];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [COPRIME_DIVISORS; DIVIDES_REFL; DIVIDES_RMUL; COPRIME_SYM; MULT_SYM]),6,5,4,3,11,10,9,39,38,37,36,35,34;
        !(y:num).
            (num_divides:num->num->bool) (y:num) ((m:num) * (n:num))
            ==> (?(p1:num) (p2:num).
                     ((num_divides:num->num->bool) (p1:num) (n:num) /\
                      (num_divides:num->num->bool) (p2:num) (m:num)) /\
                     (p1:num) * (p2:num) = (y:num)) /\
                (!(p1:num) (p2:num) (p1':num) (p2':num).
                     (((num_divides:num->num->bool) (p1:num) (n:num) /\
                       (num_divides:num->num->bool) (p2:num) (m:num)) /\
                      (p1:num) * (p2:num) = (y:num)) /\
                     ((num_divides:num->num->bool) (p1':num) (n:num) /\
                      (num_divides:num->num->bool) (p2':num) (m:num)) /\
                     (p1':num) * (p2':num) = (y:num)
                     ==> (p1:num) = (p1':num) /\ (p2:num) = (p2':num)) [40] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 4 (thenl_
  (then_
     (then_
        (then_
           (then_
              (then_
                 (then_
                    (thenl_
                       (then_
                          (then_ GEN_TAC
                             (DISCH_THEN
                                ((o) ASSUME_TAC (MATCH_MP DIVISION_DECOMP))))
                          CONJ_TAC) [ASM_MESON_TAC [MULT_SYM]; ALL_TAC])
                    (MAP_EVERY X_GEN_TAC
                       [parse_term "a1:num";
                       parse_term "b1:num";
                       parse_term "a2:num";
                       parse_term "b2:num"])) STRIP_TAC)
              (FIRST_X_ASSUM ((o) SUBST_ALL_TAC SYM)))
           (REWRITE_TAC [GSYM DIVIDES_ANTISYM])) (REPEAT CONJ_TAC))
     (MATCH_MP_TAC COPRIME_DIVPROD))
  (map EXISTS_TAC
     [parse_term "b2:num";
     parse_term "b1:num";
     parse_term "a2:num";
     parse_term "a1:num"])),6,5,4,3,11,10,9,12,19,26,33;
        !(d:num) (e:num).
            (num_divides:num->num->bool) (d:num) (n:num) /\
            (num_divides:num->num->bool) (e:num) (m:num)
            ==> (num_divides:num->num->bool) ((d:num) * (e:num))
                ((m:num) * (n:num)) /\
                (f:num->num) ((d:num) * (e:num)) *
                (g:num->num)
                (((m:num) * (n:num)) DIV ((d:num) * (e:num))) =
                ((f:num->num) (d:num) *
                 (g:num->num) ((n:num) DIV (d:num))) *
                (f:num->num) (e:num) *
                (g:num->num) ((m:num) DIV (e:num)) [41]
        proof
          let d e be num;
          (num_divides:num->num->bool) (e:num) (m:num)
          ==> (num_divides:num->num->bool) (d:num) (n:num)
          ==> (num_divides:num->num->bool) ((d:num) * (e:num))
              ((m:num) * (n:num)) /\
              (f:num->num) ((d:num) * (e:num)) *
              (g:num->num)
              (((m:num) * (n:num)) DIV ((d:num) * (e:num))) =
              ((f:num->num) (d:num) *
               (g:num->num) ((n:num) DIV (d:num))) *
              (f:num->num) (e:num) *
              (g:num->num) ((m:num) DIV (e:num)) [42]
          proof
            assume (num_divides:num->num->bool) (e:num) (m:num) [43];
            assume (num_divides:num->num->bool) (d:num) (n:num) [44];
            (num_divides:num->num->bool) ((d:num) * (e:num))
            ((m:num) * (n:num)) [45]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIVIDES_MUL2; MULT_SYM]),6,5,4,3,11,10,9,44,43;
            !(d':num).
                (num_divides:num->num->bool) (e:num) (m:num)
                ==> (num_divides:num->num->bool) (d:num)
                    ((d:num) * (d':num))
                ==> (num_coprime:num#num->bool)
                    ((m:num),(d:num) * (d':num))
                ==> ~((d:num) * (d':num) = 0)
                ==> (f:num->num) ((d:num) * (e:num)) *
                    (g:num->num)
                    (((m:num) * (d:num) * (d':num)) DIV
                     ((d:num) * (e:num))) =
                    ((f:num->num) (d:num) *
                     (g:num->num) (((d:num) * (d':num)) DIV (d:num))) *
                    (f:num->num) (e:num) *
                    (g:num->num) ((m:num) DIV (e:num)) [46]
            proof
              let d' be num;
              assume (num_divides:num->num->bool) (e:num) (m:num) [47];
              assume (num_divides:num->num->bool) (d:num)
                     ((d:num) * (d':num)) [48];
              assume (num_coprime:num#num->bool)
                     ((m:num),(d:num) * (d':num)) [49];
              assume ~((d:num) * (d':num) = 0) [50];
              !(e':num).
                  (num_divides:num->num->bool) (e:num)
                  ((e:num) * (e':num))
                  ==> (num_divides:num->num->bool) (d:num)
                      ((d:num) * (d':num))
                  ==> (num_coprime:num#num->bool)
                      ((e:num) * (e':num),(d:num) * (d':num))
                  ==> ~((d:num) * (d':num) = 0)
                  ==> ~((e:num) * (e':num) = 0)
                  ==> (f:num->num) ((d:num) * (e:num)) *
                      (g:num->num)
                      ((((e:num) * (e':num)) * (d:num) * (d':num)) DIV
                       ((d:num) * (e:num))) =
                      ((f:num->num) (d:num) *
                       (g:num->num) (((d:num) * (d':num)) DIV (d:num))) *
                      (f:num->num) (e:num) *
                      (g:num->num) (((e:num) * (e':num)) DIV (e:num)) [51]
              proof
                let e' be num;
                assume (num_divides:num->num->bool) (e:num)
                       ((e:num) * (e':num)) [52];
                assume (num_divides:num->num->bool) (d:num)
                       ((d:num) * (d':num)) [53];
                assume (num_coprime:num#num->bool)
                       ((e:num) * (e':num),(d:num) * (d':num)) [54];
                assume ~((d:num) * (d':num) = 0) [55];
                assume ~((e:num) * (e':num) = 0) [56];
                (num_divides:num->num->bool) (e:num)
                ((e:num) * (e':num))
                ==> (num_divides:num->num->bool) (d:num)
                    ((d:num) * (d':num))
                ==> (num_coprime:num#num->bool)
                    ((e:num) * (e':num),(d:num) * (d':num))
                ==> ~((d:num) = 0) /\ ~((d':num) = 0)
                ==> ~((e:num) = 0) /\ ~((e':num) = 0)
                ==> (f:num->num) ((d:num) * (e:num)) *
                    (g:num->num)
                    ((((e:num) * (e':num)) * (d:num) * (d':num)) DIV
                     ((d:num) * (e:num))) =
                    ((f:num->num) (d:num) *
                     (g:num->num) (((d:num) * (d':num)) DIV (d:num))) *
                    (f:num->num) (e:num) *
                    (g:num->num) (((e:num) * (e':num)) DIV (e:num)) [57]
                proof
                  assume (num_divides:num->num->bool) (e:num)
                         ((e:num) * (e':num)) [58];
                  assume (num_divides:num->num->bool) (d:num)
                         ((d:num) * (d':num)) [59];
                  assume (num_coprime:num#num->bool)
                         ((e:num) * (e':num),(d:num) * (d':num)) [60];
                  assume ~((d:num) = 0) /\ ~((d':num) = 0) [61];
                  assume ~((e:num) = 0) /\ ~((e':num) = 0) [62];
                  (num_coprime:num#num->bool) ((d:num),(e:num)) /\
                  (num_coprime:num#num->bool) ((d':num),(e':num))
                  ==> (f:num->num) ((d:num) * (e:num)) *
                      (g:num->num) ((d':num) * (e':num)) =
                      ((f:num->num) (e:num) * (f:num->num) (d:num)) *
                      (g:num->num) (e':num) *
                      (g:num->num) (d':num) [63]
                  proof
                    assume (num_coprime:num#num->bool)
                           ((d:num),(e:num)) /\
                           (num_coprime:num#num->bool)
                           ((d':num),(e':num)) [64];
                    ((f:num->num) (d:num) * (f:num->num) (e:num)) *
                    (g:num->num) (d':num) *
                    (g:num->num) (e':num) =
                    ((f:num->num) (e:num) * (f:num->num) (d:num)) *
                    (g:num->num) (e':num) *
                    (g:num->num) (d':num) [65]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),6,5,4,3,62,61,60,59,58,64;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),6,5,4,3,62,61,60,59,58,64,65;
                  (f:num->num) ((d:num) * (e:num)) *
                  (g:num->num) ((d':num) * (e':num)) =
                  ((f:num->num) (e:num) * (f:num->num) (d:num)) *
                  (g:num->num) (e':num) *
                  (g:num->num) (d':num) [66]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ASSUME_TAC
     (MATCH_MP
        (NUMBER_RULE
           (parse_term
              "coprime(a * b:num,c * d) ==> coprime(c,a) /\\ coprime(d,b)"))))),6,5,4,3,62,61,60,59,58,63;
                  (f:num->num) ((d:num) * (e:num)) *
                  (g:num->num)
                  ((((d:num) * (e:num)) * (d':num) * (e':num)) DIV
                   ((d:num) * (e:num))) =
                  ((f:num->num) (e:num) * (f:num->num) (d:num)) *
                  (g:num->num) (((e:num) * (e':num)) DIV (e:num)) *
                  (g:num->num) (((d:num) * (d':num)) DIV (d:num)) [67]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [DIV_MULT; MULT_EQ_0]),6,5,4,3,62,61,60,59,58,66;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [AC MULT_AC (parse_term "(e * e') * d * d':num = (d * e) * (d' * e')")]),6,5,4,3,62,61,60,59,58,67;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [MULT_EQ_0; DE_MORGAN_THM])),6,5,4,3,56,55,54,53,52,57;
              (?(x:num). (m:num) = (e:num) * (x:num))
              ==> (f:num->num) ((d:num) * (e:num)) *
                  (g:num->num)
                  (((m:num) * (d:num) * (d':num)) DIV
                   ((d:num) * (e:num))) =
                  ((f:num->num) (d:num) *
                   (g:num->num) (((d:num) * (d':num)) DIV (d:num))) *
                  (f:num->num) (e:num) *
                  (g:num->num) ((m:num) DIV (e:num)) [68]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "e':num") SUBST_ALL_TAC)),6,5,4,3,11,50,49,48,47,51;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (REWRITE_RULE [divides] (ASSUME (parse_term "(e:num) divides m")))),6,5,4,3,11,50,49,48,47,68;
            (?(x:num). (n:num) = (d:num) * (x:num))
            ==> (f:num->num) ((d:num) * (e:num)) *
                (g:num->num)
                (((m:num) * (n:num)) DIV ((d:num) * (e:num))) =
                ((f:num->num) (d:num) *
                 (g:num->num) ((n:num) DIV (d:num))) *
                (f:num->num) (e:num) *
                (g:num->num) ((m:num) DIV (e:num)) [69]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d':num") SUBST_ALL_TAC)),6,5,4,3,11,10,9,44,43,46;
            (f:num->num) ((d:num) * (e:num)) *
            (g:num->num) (((m:num) * (n:num)) DIV ((d:num) * (e:num))) =
            ((f:num->num) (d:num) * (g:num->num) ((n:num) DIV (d:num))) *
            (f:num->num) (e:num) *
            (g:num->num) ((m:num) DIV (e:num)) [70]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (REWRITE_RULE [divides] (ASSUME (parse_term "(d:num) divides n")))),6,5,4,3,11,10,9,44,43,69;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,11,10,9,44,43,45,70;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,11,10,9,42;
        !(p1:num) (p2:num).
            (num_divides:num->num->bool) (p1:num) (n:num) /\
            (num_divides:num->num->bool) (p2:num) (m:num)
            ==> (num_divides:num->num->bool) ((p1:num) * (p2:num))
                ((m:num) * (n:num)) /\
                (f:num->num) ((p1:num) * (p2:num)) *
                (g:num->num)
                (((m:num) * (n:num)) DIV ((p1:num) * (p2:num))) =
                ((f:num->num) (p1:num) *
                 (g:num->num) ((n:num) DIV (p1:num))) *
                (f:num->num) (p2:num) *
                (g:num->num) ((m:num) DIV (p2:num)) [71]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "d:num"; parse_term "e:num"]),6,5,4,3,11,10,9,41;
        (!(y:num).
             (num_divides:num->num->bool) (y:num) ((m:num) * (n:num))
             ==> (?(p1:num) (p2:num).
                      ((num_divides:num->num->bool) (p1:num) (n:num) /\
                       (num_divides:num->num->bool) (p2:num) (m:num)) /\
                      (p1:num) * (p2:num) = (y:num)) /\
                 (!(p1:num) (p2:num) (p1':num) (p2':num).
                      (((num_divides:num->num->bool) (p1:num) (n:num) /\
                        (num_divides:num->num->bool) (p2:num) (m:num)) /\
                       (p1:num) * (p2:num) = (y:num)) /\
                      ((num_divides:num->num->bool) (p1':num) (n:num) /\
                       (num_divides:num->num->bool) (p2':num) (m:num)) /\
                      (p1':num) * (p2':num) = (y:num)
                      ==> (p1:num) = (p1':num) /\ (p2:num) = (p2':num))) /\
        (!(p1:num) (p2:num).
             (num_divides:num->num->bool) (p1:num) (n:num) /\
             (num_divides:num->num->bool) (p2:num) (m:num)
             ==> (num_divides:num->num->bool) ((p1:num) * (p2:num))
                 ((m:num) * (n:num)) /\
                 (f:num->num) ((p1:num) * (p2:num)) *
                 (g:num->num)
                 (((m:num) * (n:num)) DIV ((p1:num) * (p2:num))) =
                 ((f:num->num) (p1:num) *
                  (g:num->num) ((n:num) DIV (p1:num))) *
                 (f:num->num) (p2:num) *
                 (g:num->num) ((m:num) DIV (p2:num))) [72]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,11,10,9,40,71;
        (!(y:num).
             (num_divides:num->num->bool) (y:num) ((m:num) * (n:num))
             ==> (?(p1:num) (p2:num).
                      ((num_divides:num->num->bool) (p1:num) (n:num) /\
                       (num_divides:num->num->bool) (p2:num) (m:num)) /\
                      (p1:num) * (p2:num) = (y:num)) /\
                 (!(p1:num) (p2:num) (p1':num) (p2':num).
                      (((num_divides:num->num->bool) (p1:num) (n:num) /\
                        (num_divides:num->num->bool) (p2:num) (m:num)) /\
                       (p1:num) * (p2:num) = (y:num)) /\
                      ((num_divides:num->num->bool) (p1':num) (n:num) /\
                       (num_divides:num->num->bool) (p2':num) (m:num)) /\
                      (p1':num) * (p2':num) = (y:num)
                      ==> (p1:num),(p2:num) = (p1':num),(p2':num))) /\
        (!(p1:num) (p2:num).
             (num_divides:num->num->bool) (p1:num) (n:num) /\
             (num_divides:num->num->bool) (p2:num) (m:num)
             ==> (num_divides:num->num->bool) ((p1:num) * (p2:num))
                 ((m:num) * (n:num)) /\
                 (f:num->num) ((p1:num) * (p2:num)) *
                 (g:num->num)
                 (((m:num) * (n:num)) DIV ((p1:num) * (p2:num))) =
                 ((f:num->num) (p1:num) *
                  (g:num->num) ((n:num) DIV (p1:num))) *
                 (f:num->num) (p2:num) *
                 (g:num->num) ((m:num) DIV (p2:num))) [73]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [PAIR_EQ]),6,5,4,3,11,10,9,72;
        ((((/\) :bool->bool->bool)
          (((!) :(num->bool)->bool)
           (\(y :num).
            ((((==>) :bool->bool->bool)
              ((((IN) :num->(num->bool)->bool) (y :num))
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(d :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     (((num_divides :num->num->bool) (d :num))
                      ((((*) :num->num->num) (m :num)) (n :num))))
                    (d :num))))))))
             ((((/\) :bool->bool->bool)
               (((?) :(num->bool)->bool)
                (\(p1 :num).
                 (((?) :(num->bool)->bool)
                  (\(p2 :num).
                   ((((/\) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (p1 :num))
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(d :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              (((num_divides :num->num->bool) (d :num))
                               (n :num))) (d :num))))))))
                      ((((IN) :num->(num->bool)->bool) (p2 :num))
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(d :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             (((num_divides :num->num->bool) (d :num))
                              (m :num))) (d :num)))))))))
                    ((((=) :num->num->bool)
                      ((((*) :num->num->num) (p1 :num)) (p2 :num)))
                     (y :num))))))))
              (((!) :(num->bool)->bool)
               (\(p1 :num).
                (((!) :(num->bool)->bool)
                 (\(p2 :num).
                  (((!) :(num->bool)->bool)
                   (\(p1' :num).
                    (((!) :(num->bool)->bool)
                     (\(p2' :num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((/\) :bool->bool->bool)
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (p1 :num))
                               ((GSPEC :(num->bool)->num->bool)
                                (\(v :num).
                                 (((?) :(num->bool)->bool)
                                  (\(d :num).
                                   ((((SETSPEC :num->bool->num->bool)
                                      (v :num))
                                     (((num_divides :num->num->bool)
                                       (d :num)) (n :num))) (d :num))))))))
                             ((((IN) :num->(num->bool)->bool)
                               (p2 :num))
                              ((GSPEC :(num->bool)->num->bool)
                               (\(v :num).
                                (((?) :(num->bool)->bool)
                                 (\(d :num).
                                  ((((SETSPEC :num->bool->num->bool)
                                     (v :num))
                                    (((num_divides :num->num->bool)
                                      (d :num)) (m :num))) (d :num)))))))))
                           ((((=) :num->num->bool)
                             ((((*) :num->num->num) (p1 :num))
                              (p2 :num))) (y :num))))
                         ((((/\) :bool->bool->bool)
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool)
                               (p1' :num))
                              ((GSPEC :(num->bool)->num->bool)
                               (\(v :num).
                                (((?) :(num->bool)->bool)
                                 (\(d :num).
                                  ((((SETSPEC :num->bool->num->bool)
                                     (v :num))
                                    (((num_divides :num->num->bool)
                                      (d :num)) (n :num))) (d :num))))))))
                            ((((IN) :num->(num->bool)->bool)
                              (p2' :num))
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(d :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   (((num_divides :num->num->bool)
                                     (d :num)) (m :num))) (d :num)))))))))
                          ((((=) :num->num->bool)
                            ((((*) :num->num->num) (p1' :num))
                             (p2' :num))) (y :num)))))
                       ((((=) :num#num->num#num->bool)
                         ((((,) :num->num->num#num) (p1 :num))
                          (p2 :num)))
                        ((((,) :num->num->num#num) (p1' :num))
                         (p2' :num)))))))))))))))))
         (((!) :(num->bool)->bool)
          (\(p1 :num).
           (((!) :(num->bool)->bool)
            (\(p2 :num).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((((IN) :num->(num->bool)->bool) (p1 :num))
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(num->bool)->bool)
                     (\(d :num).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        (((num_divides :num->num->bool) (d :num))
                         (n :num))) (d :num))))))))
                ((((IN) :num->(num->bool)->bool) (p2 :num))
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(d :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       (((num_divides :num->num->bool) (d :num))
                        (m :num))) (d :num)))))))))
              ((((/\) :bool->bool->bool)
                ((((IN) :num->(num->bool)->bool)
                  ((((*) :num->num->num) (p1 :num)) (p2 :num)))
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(d :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       (((num_divides :num->num->bool) (d :num))
                        ((((*) :num->num->num) (m :num)) (n :num))))
                      (d :num))))))))
               ((((=) :num->num->bool)
                 ((((*) :num->num->num)
                   ((f :num->num)
                    ((((*) :num->num->num) (p1 :num)) (p2 :num))))
                  ((g :num->num)
                   ((((DIV) :num->num->num)
                     ((((*) :num->num->num) (m :num)) (n :num)))
                    ((((*) :num->num->num) (p1 :num)) (p2 :num))))))
                ((((*) :num->num->num)
                  ((((*) :num->num->num) ((f :num->num) (p1 :num)))
                   ((g :num->num)
                    ((((DIV) :num->num->num) (n :num)) (p1 :num)))))
                 ((((*) :num->num->num) ((f :num->num) (p2 :num)))
                  ((g :num->num)
                   ((((DIV) :num->num->num) (m :num)) (p2 :num))))))))))))) [74]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),6,5,4,3,11,10,9,73;
        ((((/\) :bool->bool->bool)
          (((!) :(num->bool)->bool)
           (\(y :num).
            ((((==>) :bool->bool->bool)
              ((((IN) :num->(num->bool)->bool) (y :num))
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(d :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     (((num_divides :num->num->bool) (d :num))
                      ((((*) :num->num->num) (m :num)) (n :num))))
                    (d :num))))))))
             ((((/\) :bool->bool->bool)
               (((?) :(num#num->bool)->bool)
                (\(x :num#num).
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num#num->(num#num->bool)->bool)
                     (x :num#num))
                    ((GSPEC :(num#num->bool)->num#num->bool)
                     (\(v :num#num).
                      (((?) :(num->bool)->bool)
                       (\(x :num).
                        (((?) :(num->bool)->bool)
                         (\(j :num).
                          ((((SETSPEC :num#num->bool->num#num->bool)
                             (v :num#num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (x :num))
                               ((GSPEC :(num->bool)->num->bool)
                                (\(v :num).
                                 (((?) :(num->bool)->bool)
                                  (\(d :num).
                                   ((((SETSPEC :num->bool->num->bool)
                                      (v :num))
                                     (((num_divides :num->num->bool)
                                       (d :num)) (n :num))) (d :num))))))))
                             ((((IN) :num->(num->bool)->bool) (j :num))
                              ((GSPEC :(num->bool)->num->bool)
                               (\(v :num).
                                (((?) :(num->bool)->bool)
                                 (\(d :num).
                                  ((((SETSPEC :num->bool->num->bool)
                                     (v :num))
                                    (((num_divides :num->num->bool)
                                      (d :num)) (m :num))) (d :num)))))))))
                           ((((,) :num->num->num#num) (x :num))
                            (j :num)))))))))))
                  ((((=) :num->num->bool)
                    (((GABS :((num#num->num)->bool)->num#num->num)
                      (\(f :num#num->num).
                       (((!) :(num->bool)->bool)
                        (\(a :num).
                         (((!) :(num->bool)->bool)
                          (\(b :num).
                           (((GEQ :num->num->bool)
                             ((f :num#num->num)
                              ((((,) :num->num->num#num) (a :num))
                               (b :num))))
                            ((((*) :num->num->num) (a :num)) (b :num)))))))))
                     (x :num#num))) (y :num))))))
              (((!) :(num#num->bool)->bool)
               (\(x :num#num).
                (((!) :(num#num->bool)->bool)
                 (\(y' :num#num).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((IN) :num#num->(num#num->bool)->bool)
                          (x :num#num))
                         ((GSPEC :(num#num->bool)->num#num->bool)
                          (\(v :num#num).
                           (((?) :(num->bool)->bool)
                            (\(x :num).
                             (((?) :(num->bool)->bool)
                              (\(j :num).
                               ((((SETSPEC :num#num->bool->num#num->bool)
                                  (v :num#num))
                                 ((((/\) :bool->bool->bool)
                                   ((((IN) :num->(num->bool)->bool)
                                     (x :num))
                                    ((GSPEC :(num->bool)->num->bool)
                                     (\(v :num).
                                      (((?) :(num->bool)->bool)
                                       (\(d :num).
                                        ((((SETSPEC :num->bool->num->bool)
                                           (v :num))
                                          (((num_divides :num->num->bool)
                                            (d :num)) (n :num)))
                                         (d :num))))))))
                                  ((((IN) :num->(num->bool)->bool)
                                    (j :num))
                                   ((GSPEC :(num->bool)->num->bool)
                                    (\(v :num).
                                     (((?) :(num->bool)->bool)
                                      (\(d :num).
                                       ((((SETSPEC :num->bool->num->bool)
                                          (v :num))
                                         (((num_divides :num->num->bool)
                                           (d :num)) (m :num)))
                                        (d :num)))))))))
                                ((((,) :num->num->num#num) (x :num))
                                 (j :num)))))))))))
                       ((((=) :num->num->bool)
                         (((GABS :((num#num->num)->bool)->num#num->num)
                           (\(f :num#num->num).
                            (((!) :(num->bool)->bool)
                             (\(a :num).
                              (((!) :(num->bool)->bool)
                               (\(b :num).
                                (((GEQ :num->num->bool)
                                  ((f :num#num->num)
                                   ((((,) :num->num->num#num) (a :num))
                                    (b :num))))
                                 ((((*) :num->num->num) (a :num))
                                  (b :num))))))))) (x :num#num)))
                        (y :num))))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :num#num->(num#num->bool)->bool)
                         (y' :num#num))
                        ((GSPEC :(num#num->bool)->num#num->bool)
                         (\(v :num#num).
                          (((?) :(num->bool)->bool)
                           (\(x :num).
                            (((?) :(num->bool)->bool)
                             (\(j :num).
                              ((((SETSPEC :num#num->bool->num#num->bool)
                                 (v :num#num))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (x :num))
                                   ((GSPEC :(num->bool)->num->bool)
                                    (\(v :num).
                                     (((?) :(num->bool)->bool)
                                      (\(d :num).
                                       ((((SETSPEC :num->bool->num->bool)
                                          (v :num))
                                         (((num_divides :num->num->bool)
                                           (d :num)) (n :num)))
                                        (d :num))))))))
                                 ((((IN) :num->(num->bool)->bool)
                                   (j :num))
                                  ((GSPEC :(num->bool)->num->bool)
                                   (\(v :num).
                                    (((?) :(num->bool)->bool)
                                     (\(d :num).
                                      ((((SETSPEC :num->bool->num->bool)
                                         (v :num))
                                        (((num_divides :num->num->bool)
                                          (d :num)) (m :num)))
                                       (d :num)))))))))
                               ((((,) :num->num->num#num) (x :num))
                                (j :num)))))))))))
                      ((((=) :num->num->bool)
                        (((GABS :((num#num->num)->bool)->num#num->num)
                          (\(f :num#num->num).
                           (((!) :(num->bool)->bool)
                            (\(a :num).
                             (((!) :(num->bool)->bool)
                              (\(b :num).
                               (((GEQ :num->num->bool)
                                 ((f :num#num->num)
                                  ((((,) :num->num->num#num) (a :num))
                                   (b :num))))
                                ((((*) :num->num->num) (a :num))
                                 (b :num))))))))) (y' :num#num)))
                       (y :num)))))
                   ((((=) :num#num->num#num->bool) (x :num#num))
                    (y' :num#num))))))))))))
         (((!) :(num#num->bool)->bool)
          (\(x :num#num).
           ((((==>) :bool->bool->bool)
             ((((IN) :num#num->(num#num->bool)->bool) (x :num#num))
              ((GSPEC :(num#num->bool)->num#num->bool)
               (\(v :num#num).
                (((?) :(num->bool)->bool)
                 (\(x :num).
                  (((?) :(num->bool)->bool)
                   (\(j :num).
                    ((((SETSPEC :num#num->bool->num#num->bool)
                       (v :num#num))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (x :num))
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(d :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               (((num_divides :num->num->bool)
                                 (d :num)) (n :num))) (d :num))))))))
                       ((((IN) :num->(num->bool)->bool) (j :num))
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(d :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              (((num_divides :num->num->bool) (d :num))
                               (m :num))) (d :num)))))))))
                     ((((,) :num->num->num#num) (x :num)) (j :num)))))))))))
            ((((/\) :bool->bool->bool)
              ((((IN) :num->(num->bool)->bool)
                (((GABS :((num#num->num)->bool)->num#num->num)
                  (\(f :num#num->num).
                   (((!) :(num->bool)->bool)
                    (\(a :num).
                     (((!) :(num->bool)->bool)
                      (\(b :num).
                       (((GEQ :num->num->bool)
                         ((f :num#num->num)
                          ((((,) :num->num->num#num) (a :num))
                           (b :num))))
                        ((((*) :num->num->num) (a :num)) (b :num)))))))))
                 (x :num#num)))
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(d :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     (((num_divides :num->num->bool) (d :num))
                      ((((*) :num->num->num) (m :num)) (n :num))))
                    (d :num))))))))
             ((((=) :num->num->bool)
               ((((*) :num->num->num)
                 ((f :num->num)
                  (((GABS :((num#num->num)->bool)->num#num->num)
                    (\(f :num#num->num).
                     (((!) :(num->bool)->bool)
                      (\(a :num).
                       (((!) :(num->bool)->bool)
                        (\(b :num).
                         (((GEQ :num->num->bool)
                           ((f :num#num->num)
                            ((((,) :num->num->num#num) (a :num))
                             (b :num))))
                          ((((*) :num->num->num) (a :num)) (b :num)))))))))
                   (x :num#num))))
                ((g :num->num)
                 ((((DIV) :num->num->num)
                   ((((*) :num->num->num) (m :num)) (n :num)))
                  (((GABS :((num#num->num)->bool)->num#num->num)
                    (\(f :num#num->num).
                     (((!) :(num->bool)->bool)
                      (\(a :num).
                       (((!) :(num->bool)->bool)
                        (\(b :num).
                         (((GEQ :num->num->bool)
                           ((f :num#num->num)
                            ((((,) :num->num->num#num) (a :num))
                             (b :num))))
                          ((((*) :num->num->num) (a :num)) (b :num)))))))))
                   (x :num#num))))))
              (((GABS :((num#num->num)->bool)->num#num->num)
                (\(f' :num#num->num).
                 (((!) :(num->bool)->bool)
                  (\(x :num).
                   (((!) :(num->bool)->bool)
                    (\(j :num).
                     (((GEQ :num->num->bool)
                       ((f' :num#num->num)
                        ((((,) :num->num->num#num) (x :num)) (j :num))))
                      ((((*) :num->num->num)
                        ((((*) :num->num->num)
                          ((f :num->num) (x :num)))
                         ((g :num->num)
                          ((((DIV) :num->num->num) (n :num)) (x :num)))))
                       ((((*) :num->num->num) ((f :num->num) (j :num)))
                        ((g :num->num)
                         ((((DIV) :num->num->num) (m :num)) (j :num))))))))))))
               (x :num#num)))))))) [75]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_PAIR_THM; EXISTS_PAIR_THM; IN_ELIM_PAIR_THM]),6,5,4,3,11,10,9,74;
        ((((/\) :bool->bool->bool)
          (((!) :(num->bool)->bool)
           (\(y :num).
            ((((==>) :bool->bool->bool)
              ((((IN) :num->(num->bool)->bool) (y :num))
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(d :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     (((num_divides :num->num->bool) (d :num))
                      ((((*) :num->num->num) (m :num)) (n :num))))
                    (d :num))))))))
             (((?!) :(num#num->bool)->bool)
              (\(x :num#num).
               ((((/\) :bool->bool->bool)
                 ((((IN) :num#num->(num#num->bool)->bool) (x :num#num))
                  ((GSPEC :(num#num->bool)->num#num->bool)
                   (\(v :num#num).
                    (((?) :(num->bool)->bool)
                     (\(x :num).
                      (((?) :(num->bool)->bool)
                       (\(j :num).
                        ((((SETSPEC :num#num->bool->num#num->bool)
                           (v :num#num))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (x :num))
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(d :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   (((num_divides :num->num->bool)
                                     (d :num)) (n :num))) (d :num))))))))
                           ((((IN) :num->(num->bool)->bool) (j :num))
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(d :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  (((num_divides :num->num->bool)
                                    (d :num)) (m :num))) (d :num)))))))))
                         ((((,) :num->num->num#num) (x :num)) (j :num)))))))))))
                ((((=) :num->num->bool)
                  (((GABS :((num#num->num)->bool)->num#num->num)
                    (\(f :num#num->num).
                     (((!) :(num->bool)->bool)
                      (\(a :num).
                       (((!) :(num->bool)->bool)
                        (\(b :num).
                         (((GEQ :num->num->bool)
                           ((f :num#num->num)
                            ((((,) :num->num->num#num) (a :num))
                             (b :num))))
                          ((((*) :num->num->num) (a :num)) (b :num)))))))))
                   (x :num#num))) (y :num)))))))))
         (((!) :(num#num->bool)->bool)
          (\(x :num#num).
           ((((==>) :bool->bool->bool)
             ((((IN) :num#num->(num#num->bool)->bool) (x :num#num))
              ((GSPEC :(num#num->bool)->num#num->bool)
               (\(v :num#num).
                (((?) :(num->bool)->bool)
                 (\(x :num).
                  (((?) :(num->bool)->bool)
                   (\(j :num).
                    ((((SETSPEC :num#num->bool->num#num->bool)
                       (v :num#num))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (x :num))
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(d :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               (((num_divides :num->num->bool)
                                 (d :num)) (n :num))) (d :num))))))))
                       ((((IN) :num->(num->bool)->bool) (j :num))
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(d :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              (((num_divides :num->num->bool) (d :num))
                               (m :num))) (d :num)))))))))
                     ((((,) :num->num->num#num) (x :num)) (j :num)))))))))))
            ((((/\) :bool->bool->bool)
              ((((IN) :num->(num->bool)->bool)
                (((GABS :((num#num->num)->bool)->num#num->num)
                  (\(f :num#num->num).
                   (((!) :(num->bool)->bool)
                    (\(a :num).
                     (((!) :(num->bool)->bool)
                      (\(b :num).
                       (((GEQ :num->num->bool)
                         ((f :num#num->num)
                          ((((,) :num->num->num#num) (a :num))
                           (b :num))))
                        ((((*) :num->num->num) (a :num)) (b :num)))))))))
                 (x :num#num)))
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(d :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     (((num_divides :num->num->bool) (d :num))
                      ((((*) :num->num->num) (m :num)) (n :num))))
                    (d :num))))))))
             ((((=) :num->num->bool)
               ((\(d :num).
                 ((((*) :num->num->num) ((f :num->num) (d :num)))
                  ((g :num->num)
                   ((((DIV) :num->num->num)
                     ((((*) :num->num->num) (m :num)) (n :num)))
                    (d :num)))))
                (((GABS :((num#num->num)->bool)->num#num->num)
                  (\(f :num#num->num).
                   (((!) :(num->bool)->bool)
                    (\(a :num).
                     (((!) :(num->bool)->bool)
                      (\(b :num).
                       (((GEQ :num->num->bool)
                         ((f :num#num->num)
                          ((((,) :num->num->num#num) (a :num))
                           (b :num))))
                        ((((*) :num->num->num) (a :num)) (b :num)))))))))
                 (x :num#num))))
              (((GABS :((num#num->num)->bool)->num#num->num)
                (\(f' :num#num->num).
                 (((!) :(num->bool)->bool)
                  (\(x :num).
                   (((!) :(num->bool)->bool)
                    (\(j :num).
                     (((GEQ :num->num->bool)
                       ((f' :num#num->num)
                        ((((,) :num->num->num#num) (x :num)) (j :num))))
                      ((((*) :num->num->num)
                        ((((*) :num->num->num)
                          ((f :num->num) (x :num)))
                         ((g :num->num)
                          ((((DIV) :num->num->num) (n :num)) (x :num)))))
                       ((((*) :num->num->num) ((f :num->num) (j :num)))
                        ((g :num->num)
                         ((((DIV) :num->num->num) (m :num)) (j :num))))))))))))
               (x :num#num)))))))) [76]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXISTS_UNIQUE_DEF])),6,5,4,3,11,10,9,75;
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
                    (\(d :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       (((num_divides :num->num->bool) (d :num))
                        ((((*) :num->num->num) (m :num)) (n :num))))
                      (d :num))))))))
               (((?!) :(num#num->bool)->bool)
                (\(x :num#num).
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num#num->(num#num->bool)->bool)
                     (x :num#num))
                    ((GSPEC :(num#num->bool)->num#num->bool)
                     (\(v :num#num).
                      (((?) :(num->bool)->bool)
                       (\(x :num).
                        (((?) :(num->bool)->bool)
                         (\(j :num).
                          ((((SETSPEC :num#num->bool->num#num->bool)
                             (v :num#num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (x :num))
                               ((GSPEC :(num->bool)->num->bool)
                                (\(v :num).
                                 (((?) :(num->bool)->bool)
                                  (\(d :num).
                                   ((((SETSPEC :num->bool->num->bool)
                                      (v :num))
                                     (((num_divides :num->num->bool)
                                       (d :num)) (n :num))) (d :num))))))))
                             ((((IN) :num->(num->bool)->bool) (j :num))
                              ((GSPEC :(num->bool)->num->bool)
                               (\(v :num).
                                (((?) :(num->bool)->bool)
                                 (\(d :num).
                                  ((((SETSPEC :num->bool->num->bool)
                                     (v :num))
                                    (((num_divides :num->num->bool)
                                      (d :num)) (m :num))) (d :num)))))))))
                           ((((,) :num->num->num#num) (x :num))
                            (j :num)))))))))))
                  ((((=) :num->num->bool)
                    ((h :num#num->num) (x :num#num))) (y :num)))))))))
           (((!) :(num#num->bool)->bool)
            (\(x :num#num).
             ((((==>) :bool->bool->bool)
               ((((IN) :num#num->(num#num->bool)->bool) (x :num#num))
                ((GSPEC :(num#num->bool)->num#num->bool)
                 (\(v :num#num).
                  (((?) :(num->bool)->bool)
                   (\(x :num).
                    (((?) :(num->bool)->bool)
                     (\(j :num).
                      ((((SETSPEC :num#num->bool->num#num->bool)
                         (v :num#num))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (x :num))
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(d :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 (((num_divides :num->num->bool)
                                   (d :num)) (n :num))) (d :num))))))))
                         ((((IN) :num->(num->bool)->bool) (j :num))
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(d :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                (((num_divides :num->num->bool)
                                  (d :num)) (m :num))) (d :num)))))))))
                       ((((,) :num->num->num#num) (x :num)) (j :num)))))))))))
              ((((/\) :bool->bool->bool)
                ((((IN) :num->(num->bool)->bool)
                  ((h :num#num->num) (x :num#num)))
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(d :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       (((num_divides :num->num->bool) (d :num))
                        ((((*) :num->num->num) (m :num)) (n :num))))
                      (d :num))))))))
               ((((=) :num->num->bool)
                 ((\(d :num).
                   ((((*) :num->num->num) ((f :num->num) (d :num)))
                    ((g :num->num)
                     ((((DIV) :num->num->num)
                       ((((*) :num->num->num) (m :num)) (n :num)))
                      (d :num))))) ((h :num#num->num) (x :num#num))))
                (((GABS :((num#num->num)->bool)->num#num->num)
                  (\(f' :num#num->num).
                   (((!) :(num->bool)->bool)
                    (\(x :num).
                     (((!) :(num->bool)->bool)
                      (\(j :num).
                       (((GEQ :num->num->bool)
                         ((f' :num#num->num)
                          ((((,) :num->num->num#num) (x :num))
                           (j :num))))
                        ((((*) :num->num->num)
                          ((((*) :num->num->num)
                            ((f :num->num) (x :num)))
                           ((g :num->num)
                            ((((DIV) :num->num->num) (n :num))
                             (x :num)))))
                         ((((*) :num->num->num)
                           ((f :num->num) (j :num)))
                          ((g :num->num)
                           ((((DIV) :num->num->num) (m :num)) (j :num))))))))))))
                 (x :num#num)))))))))) [77]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\(a:num,b). a * b"))),6,5,4,3,11,10,9,76;
        (nsum:(num#num->bool)->(num#num->num)->num)
        {(x:num),(j:num) | (x:num) IN
                           {(d:num) | (num_divides:num->num->bool)
                                      (d:num)
                                      (n:num)} /\
                           (j:num) IN
                           {(d:num) | (num_divides:num->num->bool)
                                      (d:num)
                                      (m:num)}}
        (\((x:num),(j:num)).
             ((f:num->num) (x:num) *
              (g:num->num) ((n:num) DIV (x:num))) *
             (f:num->num) (j:num) *
             (g:num->num) ((m:num) DIV (j:num))) =
        (nsum:(num->bool)->(num->num)->num)
        {(d:num) | (num_divides:num->num->bool) (d:num)
                   ((m:num) * (n:num))}
        (\(d:num).
             (f:num->num) (d:num) *
             (g:num->num) (((m:num) * (n:num)) DIV (d:num))) [78]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NSUM_EQ_GENERAL),6,5,4,3,11,10,9,77;
        (nsum:(num->bool)->(num->num)->num)
        {(d:num) | (num_divides:num->num->bool) (d:num)
                   ((m:num) * (n:num))}
        (\(d:num).
             (f:num->num) (d:num) *
             (g:num->num) (((m:num) * (n:num)) DIV (d:num))) =
        (nsum:(num#num->bool)->(num#num->num)->num)
        {(x:num),(j:num) | (x:num) IN
                           {(d:num) | (num_divides:num->num->bool)
                                      (d:num)
                                      (n:num)} /\
                           (j:num) IN
                           {(d:num) | (num_divides:num->num->bool)
                                      (d:num)
                                      (m:num)}}
        (\((x:num),(j:num)).
             ((f:num->num) (x:num) *
              (g:num->num) ((n:num) DIV (x:num))) *
             (f:num->num) (j:num) *
             (g:num->num) ((m:num) DIV (j:num))) [79]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),6,5,4,3,11,10,9,78;
        (nsum:(num->bool)->(num->num)->num)
        {(d:num) | (num_divides:num->num->bool) (d:num)
                   ((m:num) * (n:num))}
        (\(d:num).
             (f:num->num) (d:num) *
             (g:num->num) (((m:num) * (n:num)) DIV (d:num))) =
        (nsum:(num->bool)->(num->num)->num)
        {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
        (\(x:num).
             ((f:num->num) (x:num) *
              (g:num->num) ((n:num) DIV (x:num))) *
             (nsum:(num->bool)->(num->num)->num)
             {(d:num) | (num_divides:num->num->bool) (d:num) (m:num)}
             (\(d:num).
                  (f:num->num) (d:num) *
                  (g:num->num) ((m:num) DIV (d:num)))) [80]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM NSUM_LMUL; NSUM_NSUM_PRODUCT; FINITE_DIVISORS]),6,5,4,3,11,10,9,79;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV ONCE_DEPTH_CONV) [MULT_SYM]),6,5,4,3,11,10,9,80;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,8;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [DIVIDES_ONE; DIV_1; SING_GSPEC; NSUM_SING; MULT_CLAUSES]),6,5,4,3,7;
  ((f:num->num) 1 = 1 /\
   (!(m:num) (n:num).
        (num_coprime:num#num->bool) ((m:num),(n:num))
        ==> (f:num->num) ((m:num) * (n:num)) =
            (f:num->num) (m:num) * (f:num->num) (n:num))) /\
  (g:num->num) 1 = 1 /\
  (!(m:num) (n:num).
       (num_coprime:num#num->bool) ((m:num),(n:num))
       ==> (g:num->num) ((m:num) * (n:num)) =
           (g:num->num) (m:num) * (g:num->num) (n:num))
  ==> (nsum:(num->bool)->(num->num)->num)
      {(d:num) | (num_divides:num->num->bool) (d:num) 1}
      (\(d:num). (f:num->num) (d:num) * (g:num->num) (1 DIV (d:num))) =
      1 /\
      (!(m:num) (n:num).
           ~((m:num) = 0) /\
           ~((n:num) = 0) /\
           (num_coprime:num#num->bool) ((m:num),(n:num))
           ==> (nsum:(num->bool)->(num->num)->num)
               {(d:num) | (num_divides:num->num->bool) (d:num)
                          ((m:num) * (n:num))}
               (\(d:num).
                    (f:num->num) (d:num) *
                    (g:num->num) (((m:num) * (n:num)) DIV (d:num))) =
               (nsum:(num->bool)->(num->num)->num)
               {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
               (\(x:num).
                    (nsum:(num->bool)->(num->num)->num)
                    {(d:num) | (num_divides:num->num->bool) (d:num)
                               (m:num)}
                    (\(d:num).
                         (f:num->num) (d:num) *
                         (g:num->num) ((m:num) DIV (d:num))) *
                    (f:num->num) (x:num) *
                    (g:num->num) ((n:num) DIV (x:num)))) [81]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
  ((f:num->num) 1 = 1 /\
   (!(m:num) (n:num).
        (num_coprime:num#num->bool) ((m:num),(n:num))
        ==> (f:num->num) ((m:num) * (n:num)) =
            (f:num->num) (m:num) * (f:num->num) (n:num))) /\
  (g:num->num) 1 = 1 /\
  (!(m:num) (n:num).
       (num_coprime:num#num->bool) ((m:num),(n:num))
       ==> (g:num->num) ((m:num) * (n:num)) =
           (g:num->num) (m:num) * (g:num->num) (n:num))
  ==> (multiplicative:(num->num)->bool)
      (\(n:num).
           (nsum:(num->bool)->(num->num)->num)
           {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
           (\(d:num).
                (f:num->num) (d:num) *
                (g:num->num) ((n:num) DIV (d:num)))) [82]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MULTIPLICATIVE; GSYM NSUM_LMUL]),81;
qed
  by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) LAND_CONV BINOP_CONV) [multiplicative]),82;
|miz}));;

let MULTIPLICATIVE_CONST = Miz3_inline.prove
 (`!c. multiplicative(\n. c) <=> c = 1`,
  ("@binding:Library/multiplicative.ml:134:4:MULTIPLICATIVE_CONST:0", {miz|!(c:num).
    (multiplicative:(num->num)->bool) (\(n:num). (c:num)) = (c:num) = 1 [1]
proof
  let c be num;
  (c:num) = 1
  ==> ((c:num) = 1 /\
       (!(m:num) (n:num).
            (num_coprime:num#num->bool) ((m:num),(n:num))
            ==> (c:num) = (c:num) * (c:num))) =
      (c:num) =
      1 [2]
  proof
    assume (c:num) = 1 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MULT_CLAUSES]),3;
  ~((c:num) = 1)
  ==> ((c:num) = 1 /\
       (!(m:num) (n:num).
            (num_coprime:num#num->bool) ((m:num),(n:num))
            ==> (c:num) = (c:num) * (c:num))) =
      (c:num) =
      1 [4]
  proof
    assume ~((c:num) = 1) [5];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MULT_CLAUSES]),5;
  ((c:num) = 1 /\
   (!(m:num) (n:num).
        (num_coprime:num#num->bool) ((m:num),(n:num))
        ==> (c:num) = (c:num) * (c:num))) =
  (c:num) =
  1 [6]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "c = 1")),2,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [multiplicative]),6;
|miz}));;

let MULTIPLICATIVE_DELTA = Miz3_inline.prove
 (`multiplicative(\n. if n = 1 then 1 else 0)`,
  ("@binding:Library/multiplicative.ml:139:4:MULTIPLICATIVE_DELTA:0", {miz|(multiplicative:(num->num)->bool)
(\(n:num). if (n:num) = 1 then 1 else 0) [1]
proof
  !(m:num) (n:num).
      ~((m:num) = 0) /\
      ~((n:num) = 0) /\
      (num_coprime:num#num->bool) ((m:num),(n:num))
      ==> (if (m:num) = 1 /\ (n:num) = 1 then 1 else 0) =
          (if (m:num) = 1 then 1 else 0) *
          (if (n:num) = 1 then 1 else 0) [2] by ARITH_TAC;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MULTIPLICATIVE; MULT_EQ_1]),2;
|miz}));;

let MULTIPLICATIVE_DIVISORSUM = Miz3_inline.prove
 (`!f. multiplicative f ==> multiplicative (\n. nsum {d | d divides n} f)`,
  ("@binding:Library/multiplicative.ml:143:4:MULTIPLICATIVE_DIVISORSUM:0", {miz|!(f:num->num).
    (multiplicative:(num->num)->bool) (f:num->num)
    ==> (multiplicative:(num->num)->bool)
        (\(n:num).
             (nsum:(num->bool)->(num->num)->num)
             {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
             (f:num->num)) [1]
proof
  let f be num->num;
  assume (multiplicative:(num->num)->bool) (f:num->num) [2];
  ((((==>) :bool->bool->bool)
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        ((multiplicative :(num->num)->bool) (f :num->num)))
       ((multiplicative :(num->num)->bool)
        (\(n :num). ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
     ((multiplicative :(num->num)->bool)
      (\(n :num).
       (((nsum :(num->bool)->(num->num)->num)
         ((GSPEC :(num->bool)->num->bool)
          (\(v :num).
           (((?) :(num->bool)->bool)
            (\(d :num).
             ((((SETSPEC :num->bool->num->bool) (v :num))
               (((num_divides :num->num->bool) (d :num)) (n :num)))
              (d :num)))))))
        (\(d :num).
         ((((*) :num->num->num) ((f :num->num) (d :num)))
          ((\(n :num).
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
           ((((DIV) :num->num->num) (n :num)) (d :num))))))))))
   ((multiplicative :(num->num)->bool)
    (\(n :num).
     (((nsum :(num->bool)->(num->num)->num)
       ((GSPEC :(num->bool)->num->bool)
        (\(v :num).
         (((?) :(num->bool)->bool)
          (\(d :num).
           ((((SETSPEC :num->bool->num->bool) (v :num))
             (((num_divides :num->num->bool) (d :num)) (n :num)))
            (d :num))))))) (f :num->num))))) [3]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MULT_CLAUSES; MULTIPLICATIVE_CONST; ETA_AX])),2;
qed by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (ISPECL [parse_term "f:num->num"; parse_term "\\n:num. 1"]
     MULTIPLICATIVE_CONVOLUTION)),2,3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Some particular multiplicative functions.                                 *)
(* ------------------------------------------------------------------------- *)

let MULTIPLICATIVE_ID = Miz3_inline.prove
 (`multiplicative(\n. n)`,
  ("@binding:Library/multiplicative.ml:153:4:MULTIPLICATIVE_ID:0", {miz|(multiplicative:(num->num)->bool) (\(n:num). (n:num)) [1] by REWRITE_TAC [multiplicative];
|miz}));;

let MULTIPLICATIVE_POWERSUM = Miz3_inline.prove
 (`!k. multiplicative(\n. nsum {d | d divides n} (\d. d EXP k))`,
  ("@binding:Library/multiplicative.ml:157:4:MULTIPLICATIVE_POWERSUM:0", {miz|!(k:num).
    (multiplicative:(num->num)->bool)
    (\(n:num).
         (nsum:(num->bool)->(num->num)->num)
         {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
         (\(d:num). (d:num) EXP (k:num))) [1]
proof
  let k be num;
  (multiplicative:(num->num)->bool) (\(d:num). (d:num) EXP (k:num)) [2]
    by REWRITE_TAC [MULTIPLICATIVE; EXP_ONE; MULT_EXP];
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MULTIPLICATIVE_DIVISORSUM),2;
|miz}));;

let sigma = new_definition
 `sigma(n) = if n = 0 then 0 else nsum {d | d divides n} (\i. i)`;;

let tau = new_definition
 `tau(n) = if n = 0 then 0 else CARD {d | d divides n}`;;

let MULTIPLICATIVE_SIGMA = Miz3_inline.prove
 (`multiplicative(sigma)`,
  ("@binding:Library/multiplicative.ml:168:4:MULTIPLICATIVE_SIGMA:0", {miz|(multiplicative:(num->num)->bool) (sigma:num->num) [1]
proof
  !(n:num).
      ~((n:num) = 0)
      ==> (sigma:num->num) (n:num) =
          (\(n:num).
               (nsum:(num->bool)->(num->num)->num)
               {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
               (\(d:num). (d:num) EXP 1))
          (n:num) [2]
    by MIZ3_HOL_RAW (fun () -> (fun _ -> (SIMP_TAC [sigma; EXP_1])));
  (multiplicative:(num->num)->bool)
  (\(n:num).
       (nsum:(num->bool)->(num->num)->num)
       {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
       (\(d:num). (d:num) EXP 1))
  ==> (multiplicative:(num->num)->bool) (sigma:num->num) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (REWRITE_RULE [GSYM IMP_IMP] MULTIPLICATIVE_IGNOREZERO)),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPEC (parse_term "1") MULTIPLICATIVE_POWERSUM)),3;
|miz}));;

let MULTIPLICATIVE_TAU = Miz3_inline.prove
 (`multiplicative(tau)`,
  ("@binding:Library/multiplicative.ml:174:4:MULTIPLICATIVE_TAU:0", {miz|(multiplicative:(num->num)->bool) (tau:num->num) [1]
proof
  !(n:num).
      ~((n:num) = 0)
      ==> (tau:num->num) (n:num) =
          (\(n:num).
               (nsum:(num->bool)->(num->num)->num)
               {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
               (\(d:num). (d:num) EXP 0))
          (n:num) [2]
    by MIZ3_HOL_RAW (fun () -> (fun _ -> (SIMP_TAC [tau; EXP; NSUM_CONST; MULT_CLAUSES; FINITE_DIVISORS])));
  (multiplicative:(num->num)->bool)
  (\(n:num).
       (nsum:(num->bool)->(num->num)->num)
       {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
       (\(d:num). (d:num) EXP 0))
  ==> (multiplicative:(num->num)->bool) (tau:num->num) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (REWRITE_RULE [GSYM IMP_IMP] MULTIPLICATIVE_IGNOREZERO)),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPEC (parse_term "0") MULTIPLICATIVE_POWERSUM)),3;
|miz}));;

let MULTIPLICATIVE_PHI = Miz3_inline.prove
 (`multiplicative(phi)`,
  ("@binding:Library/multiplicative.ml:180:4:MULTIPLICATIVE_PHI:0", {miz|(multiplicative:(num->num)->bool) (phi:num->num) [1] by REWRITE_TAC [multiplicative; PHI_MULTIPLICATIVE; PHI_1];
|miz}));;

let MULTIPLICATIVE_GCD = Miz3_inline.prove
 (`!n. multiplicative(\m. gcd(n,m))`,
  ("@binding:Library/multiplicative.ml:184:4:MULTIPLICATIVE_GCD:0", {miz|!(n:num).
    (multiplicative:(num->num)->bool)
    (\(m:num). (num_gcd:num#num->num) ((n:num),(m:num))) [1]
proof
  !(n:num) (m:num) (n':num).
      (num_coprime:num#num->bool) ((m:num),(n':num))
      ==> (num_divides:num->num->bool)
          ((num_gcd:num#num->num) ((n:num),(m:num) * (n':num)))
          ((num_gcd:num#num->num) ((n:num),(m:num)) *
           (num_gcd:num#num->num) ((n:num),(n':num))) /\
          (num_divides:num->num->bool)
          ((num_gcd:num#num->num) ((n:num),(m:num)) *
           (num_gcd:num#num->num) ((n:num),(n':num)))
          ((num_gcd:num#num->num) ((n:num),(m:num) * (n':num))) [2]
    by NUMBER_TAC;
  !(n:num) (m:num) (n':num).
      (num_coprime:num#num->bool) ((m:num),(n':num))
      ==> (num_gcd:num#num->num) ((n:num),(m:num) * (n':num)) =
          (num_gcd:num#num->num) ((n:num),(m:num)) *
          (num_gcd:num#num->num) ((n:num),(n':num)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM DIVIDES_ANTISYM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [multiplicative; ONCE_REWRITE_RULE [GCD_SYM] GCD_1]),3;
|miz}));;

let PHI_EXPAND = Miz3_inline.prove
 (`!n. phi n = if n = 0 then 0
               else nproduct {p | prime p /\ p divides n}
                             (\p. p EXP (index p n - 1) * (p - 1))`,
  ("@binding:Library/multiplicative.ml:189:4:PHI_EXPAND:0", {miz|!(n:num).
    (phi:num->num) (n:num) =
    (if (n:num) = 0
     then 0
     else (nproduct:(num->bool)->(num->num)->num)
          {(p:num) | (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n:num)}
          (\(p:num).
               (p:num) EXP ((index:num->num->num) (p:num) (n:num) - 1) *
               ((p:num) - 1))) [1]
proof
  let n be num;
  (n:num) = 0 ==> (phi:num->num) (n:num) = 0 [2]
  proof
    assume (n:num) = 0 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [PHI_0]),3;
  ~((n:num) = 0)
  ==> (phi:num->num) (n:num) =
      (nproduct:(num->bool)->(num->num)->num)
      {(p:num) | (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) (p:num) (n:num)}
      (\(p:num).
           (p:num) EXP ((index:num->num->num) (p:num) (n:num) - 1) *
           ((p:num) - 1)) [4]
  proof
    assume ~((n:num) = 0) [5];
    !(x:num).
        (prime:num->bool) (x:num) /\
        (num_divides:num->num->bool) (x:num) (n:num)
        ==> (if (x:num) = 1
             then 1
             else (x:num) EXP
                  ((index:num->num->num) (x:num) (n:num) - 1) *
                  ((x:num) - 1)) =
            (x:num) EXP ((index:num->num->num) (x:num) (n:num) - 1) *
            ((x:num) - 1) [6]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC [PRIME_1]),5;
    !(x:num).
        (prime:num->bool) (x:num) /\
        (num_divides:num->num->bool) (x:num) (n:num)
        ==> (if (index:num->num->num) (x:num) (n:num) = 0
             then 1
             else (x:num) EXP
                  ((index:num->num->num) (x:num) (n:num) - 1) *
                  ((x:num) - 1)) =
            (x:num) EXP ((index:num->num->num) (x:num) (n:num) - 1) *
            ((x:num) - 1) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [INDEX_EQ_0]),5,6;
    !(x:num).
        (x:num) IN
        {(p:num) | (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (n:num)}
        ==> (\(p:num).
                 (phi:num->num)
                 ((p:num) EXP (index:num->num->num) (p:num) (n:num)))
            (x:num) =
            (\(p:num).
                 (p:num) EXP
                 ((index:num->num->num) (p:num) (n:num) - 1) *
                 ((p:num) - 1))
            (x:num) [8]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [IN_ELIM_THM; PHI_PRIMEPOW_ALT])),5,7;
    ((((=) :num->num->bool)
    (((nproduct :(num->bool)->(num->num)->num)
    ((GSPEC :(num->bool)->num->bool)
    (\(v :num).
    (((?) :(num->bool)->bool)
    (\(p :num).
    ((((SETSPEC :num->bool->num->bool) (v :num))
    ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
     (((num_divides :num->num->bool) (p :num)) (n :num)))) (p :num)))))))
    (\(p :num).
    ((phi :num->num)
    ((((EXP) :num->num->num) (p :num))
    (((index :num->num->num) (p :num)) (n :num)))))))
    (((nproduct :(num->bool)->(num->num)->num)
    ((GSPEC :(num->bool)->num->bool)
    (\(v :num).
    (((?) :(num->bool)->bool)
    (\(p :num).
    ((((SETSPEC :num->bool->num->bool) (v :num))
    ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
    (((num_divides :num->num->bool) (p :num)) (n :num)))) (p :num)))))))
    (\(p :num).
    ((((*) :num->num->num)
    ((((EXP) :num->num->num) (p :num))
    ((((-) :num->num->num) (((index :num->num->num) (p :num)) (n :num)))
    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
    ((((-) :num->num->num) (p :num))
    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC NPRODUCT_EQ),5,8;
    ((((==>) :bool->bool->bool)
      ((((=) :num->num->bool) ((phi :num->num) (n :num)))
       (((nproduct :(num->bool)->(num->num)->num)
         ((GSPEC :(num->bool)->num->bool)
          (\(v :num).
           (((?) :(num->bool)->bool)
            (\(p :num).
             ((((SETSPEC :num->bool->num->bool) (v :num))
               ((((/\) :bool->bool->bool)
                 ((prime :num->bool) (p :num)))
                (((num_divides :num->num->bool) (p :num)) (n :num))))
              (p :num)))))))
        (\(p :num).
         ((phi :num->num)
          ((((EXP) :num->num->num) (p :num))
           (((index :num->num->num) (p :num)) (n :num))))))))
     ((((=) :num->num->bool) ((phi :num->num) (n :num)))
      (((nproduct :(num->bool)->(num->num)->num)
        ((GSPEC :(num->bool)->num->bool)
         (\(v :num).
          (((?) :(num->bool)->bool)
           (\(p :num).
            ((((SETSPEC :num->bool->num->bool) (v :num))
              ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
               (((num_divides :num->num->bool) (p :num)) (n :num))))
             (p :num)))))))
       (\(p :num).
        ((((*) :num->num->num)
          ((((EXP) :num->num->num) (p :num))
           ((((-) :num->num->num)
             (((index :num->num->num) (p :num)) (n :num)))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
         ((((-) :num->num->num) (p :num))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN SUBST1_TAC),5,9;
    ((((==>) :bool->bool->bool)
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((multiplicative :(num->num)->bool) (phi :num->num)))
         (((~) :bool->bool)
          ((((=) :num->num->bool) (n :num))
           ((NUMERAL :num->num) (_0 :num))))))
       ((((=) :num->num->bool) ((phi :num->num) (n :num)))
        (((nproduct :(num->bool)->(num->num)->num)
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(p :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((((/\) :bool->bool->bool)
                  ((prime :num->bool) (p :num)))
                 (((num_divides :num->num->bool) (p :num)) (n :num))))
               (p :num)))))))
         (\(p :num).
          ((phi :num->num)
           ((((EXP) :num->num->num) (p :num))
            (((index :num->num->num) (p :num)) (n :num)))))))))
     ((((=) :num->num->bool) ((phi :num->num) (n :num)))
      (((nproduct :(num->bool)->(num->num)->num)
        ((GSPEC :(num->bool)->num->bool)
         (\(v :num).
          (((?) :(num->bool)->bool)
           (\(p :num).
            ((((SETSPEC :num->bool->num->bool) (v :num))
              ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
               (((num_divides :num->num->bool) (p :num)) (n :num))))
             (p :num)))))))
       (\(p :num).
        ((((*) :num->num->num)
          ((((EXP) :num->num->num) (p :num))
           ((((-) :num->num->num)
             (((index :num->num->num) (p :num)) (n :num)))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
         ((((-) :num->num->num) (p :num))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MULTIPLICATIVE_PHI]),5,10;
    (phi:num->num) (n:num) =
    (nproduct:(num->bool)->(num->num)->num)
    {(p:num) | (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n:num)}
    (\(p:num).
         (p:num) EXP ((index:num->num->num) (p:num) (n:num) - 1) *
         ((p:num) - 1)) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPECL [parse_term "phi"; parse_term "n:num"] MULTIPLICATIVE_EXPAND)),5,11;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [PHI_0]),5,12;
qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,4;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Uniqueness of multiplicative functions if equal on prime powers.          *)
(* ------------------------------------------------------------------------- *)

let MULTIPLICATIVE_UNIQUE = Miz3_inline.prove
 (`!f g. multiplicative f /\ multiplicative g /\
         (!p k. prime p ==> f(p EXP k) = g(p EXP k))
         ==> !n. ~(n = 0) ==> f n = g n`,
  ("@binding:Library/multiplicative.ml:203:4:MULTIPLICATIVE_UNIQUE:0", {miz|!(f:num->num) (g:num->num).
    (multiplicative:(num->num)->bool) (f:num->num) /\
    (multiplicative:(num->num)->bool) (g:num->num) /\
    (!(p:num) (k:num).
         (prime:num->bool) (p:num)
         ==> (f:num->num) ((p:num) EXP (k:num)) =
             (g:num->num) ((p:num) EXP (k:num)))
    ==> (!(n:num).
             ~((n:num) = 0)
             ==> (f:num->num) (n:num) = (g:num->num) (n:num)) [1]
proof
  let f g be num->num;
  (!(p:num) (k:num).
       (prime:num->bool) (p:num)
       ==> (f:num->num) ((p:num) EXP (k:num)) =
           (g:num->num) ((p:num) EXP (k:num)))
  ==> (multiplicative:(num->num)->bool) (g:num->num)
  ==> (multiplicative:(num->num)->bool) (f:num->num)
  ==> (!(n:num).
           ~((n:num) = 0)
           ==> (f:num->num) (n:num) = (g:num->num) (n:num)) [2]
  proof
    assume !(p:num) (k:num).
               (prime:num->bool) (p:num)
               ==> (f:num->num) ((p:num) EXP (k:num)) =
                   (g:num->num) ((p:num) EXP (k:num)) [3];
    assume (multiplicative:(num->num)->bool) (g:num->num) [4];
    assume (multiplicative:(num->num)->bool) (f:num->num) [5];
    !(n:num).
        (!(m:num).
             (m:num) < (n:num)
             ==> ~((m:num) = 0)
             ==> (f:num->num) (m:num) = (g:num->num) (m:num))
        ==> ~((n:num) = 0)
        ==> (f:num->num) (n:num) = (g:num->num) (n:num) [6]
    proof
      let n be num;
      ~((n:num) = 0)
      ==> (!(m:num).
               (m:num) < (n:num)
               ==> ~((m:num) = 0)
               ==> (f:num->num) (m:num) = (g:num->num) (m:num))
      ==> (f:num->num) (n:num) = (g:num->num) (n:num) [7]
      proof
        assume ~((n:num) = 0) [8];
        assume !(m:num).
                   (m:num) < (n:num)
                   ==> ~((m:num) = 0)
                   ==> (f:num->num) (m:num) = (g:num->num) (m:num) [9];
        (n:num) = 1 ==> (f:num->num) (n:num) = (g:num->num) (n:num) [10]
        proof
          assume (n:num) = 1 [11];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [multiplicative]),5,4,3,9,11;
        (!(a:num) (b:num).
             1 < (a:num) /\
             1 < (b:num) /\
             (num_coprime:num#num->bool) ((a:num),(b:num)) /\
             (f:num->num) (a:num) = (g:num->num) (a:num) /\
             (f:num->num) (b:num) = (g:num->num) (b:num)
             ==> (f:num->num) ((a:num) * (b:num)) =
                 (g:num->num) ((a:num) * (b:num))) /\
        (!(p:num) (k:num).
             (prime:num->bool) (p:num) /\ ~((k:num) = 0)
             ==> (f:num->num) ((p:num) EXP (k:num)) =
                 (g:num->num) ((p:num) EXP (k:num))) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [multiplicative]),5,4,3,9;
        !(n:num).
            1 < (n:num) ==> (f:num->num) (n:num) = (g:num->num) (n:num) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC INDUCT_COPRIME_STRONG),5,4,3,9,12;
        1 < (n:num) ==> (f:num->num) (n:num) = (g:num->num) (n:num) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),5,4,3,9,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (FIRST_X_ASSUM
  ((o) (DISJ_CASES_THEN2 ASSUME_TAC MP_TAC)
     (MATCH_MP (ARITH_RULE (parse_term "~(n = 0) ==> n = 1 \\/ 1 < n"))))),5,4,3,9,8,10,14;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),5,4,3,7;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC num_WF),5,4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Derive the divisor-sum identity for phi from this.                        *)
(* ------------------------------------------------------------------------- *)

let PHI_DIVISORSUM = Miz3_inline.prove
 (`!n. ~(n = 0) ==> nsum {d | d divides n} (\d. phi(d)) = n`,
  ("@binding:Library/multiplicative.ml:219:4:PHI_DIVISORSUM:0", {miz|!(n:num).
    ~((n:num) = 0)
    ==> (nsum:(num->bool)->(num->num)->num)
        {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
        (\(d:num). (phi:num->num) (d:num)) =
        (n:num) [1]
proof
  !(p:num).
      (prime:num->bool) (p:num)
      ==> (!(k:num).
               (nsum:(num->bool)->(num->num)->num)
               {(i:num) | (i:num) <= (k:num)}
               (\(x:num).
                    if (x:num) = 0
                    then 1
                    else (p:num) EXP (x:num) -
                         (p:num) EXP ((x:num) - 1)) =
               (p:num) EXP (k:num)) [2]
  proof
    let p be num;
    (prime:num->bool) (p:num)
    ==> (!(k:num).
             (nsum:(num->bool)->(num->num)->num)
             {(i:num) | (i:num) <= (k:num)}
             (\(x:num).
                  if (x:num) = 0
                  then 1
                  else (p:num) EXP (x:num) - (p:num) EXP ((x:num) - 1)) =
             (p:num) EXP (k:num)) [3]
    proof
      assume (prime:num->bool) (p:num) [4];
      (nsum:(num->bool)->(num->num)->num) {(i:num) | (i:num) = 0}
      (\(x:num).
           if (x:num) = 0
           then 1
           else (p:num) EXP (x:num) - (p:num) EXP ((x:num) - 1)) =
      (p:num) EXP 0 [5]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC
  [CONJUNCT1 EXP; SET_RULE (parse_term "{x | x = 0} = {0}"); NSUM_SING]),4;
      (nsum:(num->bool)->(num->num)->num) {(i:num) | (i:num) <= 0}
      (\(x:num).
           if (x:num) = 0
           then 1
           else (p:num) EXP (x:num) - (p:num) EXP ((x:num) - 1)) =
      (p:num) EXP 0 [6]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LE; NOT_SUC]),4,5;
      !(k:num).
          (nsum:(num->bool)->(num->num)->num)
          {(i:num) | (i:num) <= (k:num)}
          (\(x:num).
               if (x:num) = 0
               then 1
               else (p:num) EXP (x:num) - (p:num) EXP ((x:num) - 1)) =
          (p:num) EXP (k:num)
          ==> (nsum:(num->bool)->(num->num)->num)
              {(i:num) | (i:num) <= (SUC:num->num) (k:num)}
              (\(x:num).
                   if (x:num) = 0
                   then 1
                   else (p:num) EXP (x:num) - (p:num) EXP ((x:num) - 1)) =
              (p:num) EXP (SUC:num->num) (k:num) [7]
      proof
        let k be num;
        assume (nsum:(num->bool)->(num->num)->num)
               {(i:num) | (i:num) <= (k:num)}
               (\(x:num).
                    if (x:num) = 0
                    then 1
                    else (p:num) EXP (x:num) -
                         (p:num) EXP ((x:num) - 1)) =
               (p:num) EXP (k:num) [8];
        (p:num) = 1 \/ (k:num) <= (SUC:num->num) (k:num) [9]
          by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),4,8;
        (p:num) EXP (k:num) <= (p:num) EXP (SUC:num->num) (k:num) [10]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [LE_EXP; PRIME_IMP_NZ]),4,8,9;
        (p:num) EXP (SUC:num->num) (k:num) - (p:num) EXP (k:num) +
        (p:num) EXP (k:num) =
        (p:num) EXP (SUC:num->num) (k:num) [11]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "a:num <= b ==> b - a + a = b"))),4,8,10;
        (if (SUC:num->num) (k:num) IN {(i:num) | (i:num) <= (k:num)}
         then (p:num) EXP (k:num)
         else (p:num) EXP (SUC:num->num) (k:num) -
              (p:num) EXP ((SUC:num->num) (k:num) - 1) +
              (p:num) EXP (k:num)) =
        (p:num) EXP (SUC:num->num) (k:num) [12]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; SUC_SUB1; ARITH_RULE (parse_term "~(SUC k <= k)")]),4,8,11;
        (nsum:(num->bool)->(num->num)->num)
        ((SUC:num->num) (k:num) INSERT {(i:num) | (i:num) <= (k:num)})
        (\(x:num).
             if (x:num) = 0
             then 1
             else (p:num) EXP (x:num) - (p:num) EXP ((x:num) - 1)) =
        (p:num) EXP (SUC:num->num) (k:num) [13]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [NSUM_CLAUSES; FINITE_NUMSEG_LE; NOT_SUC]),4,8,12;
        (nsum:(num->bool)->(num->num)->num)
        {(i:num) | (i:num) = (SUC:num->num) (k:num) \/
                   (i:num) <= (k:num)}
        (\(x:num).
             if (x:num) = 0
             then 1
             else (p:num) EXP (x:num) - (p:num) EXP ((x:num) - 1)) =
        (p:num) EXP (SUC:num->num) (k:num) [14]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [SET_RULE (parse_term "{i:num | i = a \\/ i <= b} = a INSERT {i | i <= b}")]),4,8,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LE; NOT_SUC]),4,8,14;
    qed by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),4,6,7;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
  !(p:num) (k:num).
      (prime:num->bool) (p:num)
      ==> (nsum:(num->bool)->(num->num)->num)
          {(i:num) | (i:num) <= (k:num)}
          (\(x:num).
               if (x:num) = 0
               then 1
               else (p:num) EXP (x:num) - (p:num) EXP ((x:num) - 1)) =
          (p:num) EXP (k:num) [15]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),2;
  !(p:num) (k:num).
      (prime:num->bool) (p:num)
      ==> (nsum:(num->bool)->(num->num)->num)
          ((IMAGE:(num->num)->(num->bool)->num->bool)
           (\(i:num). (p:num) EXP (i:num))
          {(i:num) | (i:num) <= (k:num)})
          (phi:num->num) =
          (p:num) EXP (k:num) [16]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [NSUM_IMAGE; EQ_PRIMEPOW; o_DEF; PHI_PRIMEPOW]),15;
  !(p:num) (k:num).
      (prime:num->bool) (p:num)
      ==> (nsum:(num->bool)->(num->num)->num)
          {(d:num) | (num_divides:num->num->bool) (d:num)
                     ((p:num) EXP (k:num))}
          (phi:num->num) =
          (p:num) EXP (k:num) [17]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [DIVIDES_PRIMEPOW;
  SET_RULE
    (parse_term
       "{d | ?i. i <= k /\\ d = p EXP i} = IMAGE (\\i. p EXP i) {i | i <= k}")]),16;
  (multiplicative:(num->num)->bool)
  (\(n:num).
       (nsum:(num->bool)->(num->num)->num)
       {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
       (\(d:num). (phi:num->num) (d:num))) /\
  (!(p:num) (k:num).
       (prime:num->bool) (p:num)
       ==> (nsum:(num->bool)->(num->num)->num)
           {(d:num) | (num_divides:num->num->bool) (d:num)
                      ((p:num) EXP (k:num))}
           (\(d:num). (phi:num->num) (d:num)) =
           (p:num) EXP (k:num)) [18]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [MULTIPLICATIVE_DIVISORSUM; ETA_AX; MULTIPLICATIVE_PHI]),17;
  (multiplicative:(num->num)->bool)
  (\(n:num).
       (nsum:(num->bool)->(num->num)->num)
       {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
       (\(d:num). (phi:num->num) (d:num))) /\
  (multiplicative:(num->num)->bool) (\(n:num). (n:num)) /\
  (!(p:num) (k:num).
       (prime:num->bool) (p:num)
       ==> (nsum:(num->bool)->(num->num)->num)
           {(d:num) | (num_divides:num->num->bool) (d:num)
                      ((p:num) EXP (k:num))}
           (\(d:num). (phi:num->num) (d:num)) =
           (p:num) EXP (k:num)) [19]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MULTIPLICATIVE_ID]),18;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MULTIPLICATIVE_UNIQUE),19;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now the real analog.                                                      *)
(* ------------------------------------------------------------------------- *)

let real_multiplicative = new_definition
 `real_multiplicative (f:num->real) <=>
     f(1) = &1 /\ !m n. coprime(m,n) ==> f(m * n) = f(m) * f(n)`;;

let REAL_MULTIPLICATIVE = Miz3_inline.prove
 (`real_multiplicative f <=>
        f(1) = &1 /\
        !m n. ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) ==> f(m * n) = f(m) * f(n)`,
  ("@binding:Library/multiplicative.ml:244:4:REAL_MULTIPLICATIVE:0", {miz|parameter f be num->real;
(real_multiplicative:(num->real)->bool) (f:num->real) =
((f:num->real) 1 = (real_of_num:num->real)1 /\
 (!(m:num) (n:num).
      ~((m:num) = 0) /\
      ~((n:num) = 0) /\
      (num_coprime:num#num->bool) ((m:num),(n:num))
      ==> (f:num->real) ((m:num) * (n:num)) =
          (real_mul:real->real->real) ((f:num->real) (m:num))
          ((f:num->real) (n:num)))) [1]
proof
  (!(m:num) (n:num).
       (num_coprime:num#num->bool) ((m:num),(n:num))
       ==> (f:num->real) ((m:num) * (n:num)) =
           (real_mul:real->real->real) ((f:num->real) (m:num))
           ((f:num->real) (n:num)))
  ==> (f:num->real) 1 = (real_of_num:num->real)1
  ==> (f:num->real) 1 = (real_of_num:num->real)1 /\
      (!(m:num) (n:num).
           ~((m:num) = 0) /\
           ~((n:num) = 0) /\
           (num_coprime:num#num->bool) ((m:num),(n:num))
           ==> (f:num->real) ((m:num) * (n:num)) =
               (real_mul:real->real->real) ((f:num->real) (m:num))
               ((f:num->real) (n:num))) [2]
  proof
    assume !(m:num) (n:num).
               (num_coprime:num#num->bool) ((m:num),(n:num))
               ==> (f:num->real) ((m:num) * (n:num)) =
                   (real_mul:real->real->real) ((f:num->real) (m:num))
                   ((f:num->real) (n:num)) [3];
    assume (f:num->real) 1 = (real_of_num:num->real)1 [4];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC []),4,3;
  (f:num->real) 1 = (real_of_num:num->real)1 /\
  (!(m:num) (n:num).
       (num_coprime:num#num->bool) ((m:num),(n:num))
       ==> (f:num->real) ((m:num) * (n:num)) =
           (real_mul:real->real->real) ((f:num->real) (m:num))
           ((f:num->real) (n:num)))
  ==> (f:num->real) 1 = (real_of_num:num->real)1 /\
      (!(m:num) (n:num).
           ~((m:num) = 0) /\
           ~((n:num) = 0) /\
           (num_coprime:num#num->bool) ((m:num),(n:num))
           ==> (f:num->real) ((m:num) * (n:num)) =
               (real_mul:real->real->real) ((f:num->real) (m:num))
               ((f:num->real) (n:num))) [5]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
  (!(m:num) (n:num).
       ~((m:num) = 0) /\
       ~((n:num) = 0) /\
       (num_coprime:num#num->bool) ((m:num),(n:num))
       ==> (f:num->real) ((m:num) * (n:num)) =
           (real_mul:real->real->real) ((f:num->real) (m:num))
           ((f:num->real) (n:num)))
  ==> (f:num->real) 1 = (real_of_num:num->real)1
  ==> (f:num->real) 1 = (real_of_num:num->real)1 /\
      (!(m:num) (n:num).
           (num_coprime:num#num->bool) ((m:num),(n:num))
           ==> (f:num->real) ((m:num) * (n:num)) =
               (real_mul:real->real->real) ((f:num->real) (m:num))
               ((f:num->real) (n:num))) [6]
  proof
    assume !(m:num) (n:num).
               ~((m:num) = 0) /\
               ~((n:num) = 0) /\
               (num_coprime:num#num->bool) ((m:num),(n:num))
               ==> (f:num->real) ((m:num) * (n:num)) =
                   (real_mul:real->real->real) ((f:num->real) (m:num))
                   ((f:num->real) (n:num)) [7];
    assume (f:num->real) 1 = (real_of_num:num->real)1 [8];
    !(m:num) (n:num).
        (num_coprime:num#num->bool) ((m:num),(n:num))
        ==> (f:num->real) ((m:num) * (n:num)) =
            (real_mul:real->real->real) ((f:num->real) (m:num))
            ((f:num->real) (n:num)) [9]
    proof
      let m n be num;
      (n:num) = 0
      ==> (num_coprime:num#num->bool) ((m:num),(n:num))
      ==> (f:num->real) ((m:num) * (n:num)) =
          (real_mul:real->real->real) ((f:num->real) (m:num))
          ((f:num->real) (n:num)) [10]
      proof
        assume (n:num) = 0 [11];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [COPRIME_0; MULT_CLAUSES; REAL_MUL_LID]),8,7,11;
      ~((n:num) = 0)
      ==> (num_coprime:num#num->bool) ((m:num),(n:num))
      ==> (f:num->real) ((m:num) * (n:num)) =
          (real_mul:real->real->real) ((f:num->real) (m:num))
          ((f:num->real) (n:num)) [12]
      proof
        assume ~((n:num) = 0) [13];
        (m:num) = 0
        ==> (num_coprime:num#num->bool) ((n:num),(m:num))
        ==> (f:num->real) ((m:num) * (n:num)) =
            (real_mul:real->real->real) ((f:num->real) (m:num))
            ((f:num->real) (n:num)) [14]
        proof
          assume (m:num) = 0 [15];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [COPRIME_0; MULT_CLAUSES; REAL_MUL_RID]),8,7,13,15;
        ~((m:num) = 0)
        ==> (num_coprime:num#num->bool) ((n:num),(m:num))
        ==> (f:num->real) ((m:num) * (n:num)) =
            (real_mul:real->real->real) ((f:num->real) (m:num))
            ((f:num->real) (n:num)) [16]
        proof
          assume ~((m:num) = 0) [17];
          (num_coprime:num#num->bool) ((n:num),(m:num))
          ==> (f:num->real) ((m:num) * (n:num)) =
              (real_mul:real->real->real) ((f:num->real) (m:num))
              ((f:num->real) (n:num)) [18]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [COPRIME_SYM; COPRIME_0; DIVIDES_ONE; MULT_CLAUSES]),8,7,13,17;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [COPRIME_0; MULT_CLAUSES; REAL_MUL_RID]),8,7,13,17,18;
        (num_coprime:num#num->bool) ((n:num),(m:num))
        ==> (f:num->real) ((m:num) * (n:num)) =
            (real_mul:real->real->real) ((f:num->real) (m:num))
            ((f:num->real) (n:num)) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "m = 0")),8,7,13,14,16;
        (num_coprime:num#num->bool) ((m:num),(n:num))
        ==> (f:num->real) ((m:num) * (n:num)) =
            (real_mul:real->real->real) ((f:num->real) (m:num))
            ((f:num->real) (n:num)) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [COPRIME_SYM]),8,7,13,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [COPRIME_0; MULT_CLAUSES; REAL_MUL_LID]),8,7,13,20;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "n = 0")),8,7,10,12;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC []),8,7,9;
  (f:num->real) 1 = (real_of_num:num->real)1 /\
  (!(m:num) (n:num).
       ~((m:num) = 0) /\
       ~((n:num) = 0) /\
       (num_coprime:num#num->bool) ((m:num),(n:num))
       ==> (f:num->real) ((m:num) * (n:num)) =
           (real_mul:real->real->real) ((f:num->real) (m:num))
           ((f:num->real) (n:num)))
  ==> (f:num->real) 1 = (real_of_num:num->real)1 /\
      (!(m:num) (n:num).
           (num_coprime:num#num->bool) ((m:num),(n:num))
           ==> (f:num->real) ((m:num) * (n:num)) =
               (real_mul:real->real->real) ((f:num->real) (m:num))
               ((f:num->real) (n:num))) [21]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),6;
  ((f:num->real) 1 = (real_of_num:num->real)1 /\
   (!(m:num) (n:num).
        (num_coprime:num#num->bool) ((m:num),(n:num))
        ==> (f:num->real) ((m:num) * (n:num)) =
            (real_mul:real->real->real) ((f:num->real) (m:num))
            ((f:num->real) (n:num)))) =
  ((f:num->real) 1 = (real_of_num:num->real)1 /\
   (!(m:num) (n:num).
        ~((m:num) = 0) /\
        ~((n:num) = 0) /\
        (num_coprime:num#num->bool) ((m:num),(n:num))
        ==> (f:num->real) ((m:num) * (n:num)) =
            (real_mul:real->real->real) ((f:num->real) (m:num))
            ((f:num->real) (n:num)))) [22]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),5,21;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_multiplicative]),22;
|miz}));;

let REAL_MULTIPLICATIVE_CONST = Miz3_inline.prove
 (`!c. real_multiplicative(\n. c) <=> c = &1`,
  ("@binding:Library/multiplicative.ml:258:4:REAL_MULTIPLICATIVE_CONST:0", {miz|!(c:real).
    (real_multiplicative:(num->real)->bool) (\(n:num). (c:real)) =
    (c:real) =
    (real_of_num:num->real)1 [1]
proof
  let c be real;
  (c:real) = (real_of_num:num->real)1
  ==> ((c:real) = (real_of_num:num->real)1 /\
       (!(m:num) (n:num).
            (num_coprime:num#num->bool) ((m:num),(n:num))
            ==> (c:real) =
                (real_mul:real->real->real) (c:real) (c:real))) =
      (c:real) =
      (real_of_num:num->real)1 [2]
  proof
    assume (c:real) = (real_of_num:num->real)1 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [REAL_MUL_LID]),3;
  ~((c:real) = (real_of_num:num->real)1)
  ==> ((c:real) = (real_of_num:num->real)1 /\
       (!(m:num) (n:num).
            (num_coprime:num#num->bool) ((m:num),(n:num))
            ==> (c:real) =
                (real_mul:real->real->real) (c:real) (c:real))) =
      (c:real) =
      (real_of_num:num->real)1 [4]
  proof
    assume ~((c:real) = (real_of_num:num->real)1) [5];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [REAL_MUL_LID]),5;
  ((c:real) = (real_of_num:num->real)1 /\
   (!(m:num) (n:num).
        (num_coprime:num#num->bool) ((m:num),(n:num))
        ==> (c:real) = (real_mul:real->real->real) (c:real) (c:real))) =
  (c:real) =
  (real_of_num:num->real)1 [6]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "c:real = &1")),2,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_multiplicative]),6;
|miz}));;

let REAL_MULTIPLICATIVE_DELTA = Miz3_inline.prove
 (`real_multiplicative(\n. if n = 1 then &1 else &0)`,
  ("@binding:Library/multiplicative.ml:263:4:REAL_MULTIPLICATIVE_DELTA:0", {miz|(real_multiplicative:(num->real)->bool)
(\(n:num).
     if (n:num) = 1
     then (real_of_num:num->real)1
     else (real_of_num:num->real)0) [1]
proof
  !(m:num) (n:num).
      ~((m:num) = 0) /\
      ~((n:num) = 0) /\
      (num_coprime:num#num->bool) ((m:num),(n:num))
      ==> (if (m:num) = 1 /\ (n:num) = 1
           then (real_of_num:num->real)1
           else (real_of_num:num->real)0) =
          (real_mul:real->real->real)
          (if (m:num) = 1
           then (real_of_num:num->real)1
           else (real_of_num:num->real)0)
          (if (n:num) = 1
           then (real_of_num:num->real)1
           else (real_of_num:num->real)0) [2] by REAL_ARITH_TAC;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_MULTIPLICATIVE; MULT_EQ_1]),2;
|miz}));;

let REAL_MULTIPLICATIVE_IGNOREZERO = Miz3_inline.prove
 (`!f g. (!n. ~(n = 0) ==> g(n) = f(n)) /\ real_multiplicative f
         ==> real_multiplicative g`,
  ("@binding:Library/multiplicative.ml:267:4:REAL_MULTIPLICATIVE_IGNOREZERO:0", {miz|!(f:num->real) (g:num->real).
    (!(n:num).
         ~((n:num) = 0)
         ==> (g:num->real) (n:num) = (f:num->real) (n:num)) /\
    (real_multiplicative:(num->real)->bool) (f:num->real)
    ==> (real_multiplicative:(num->real)->bool) (g:num->real) [1]
proof
  let f g be num->real;
  (f:num->real) 1 = (real_of_num:num->real)1
  ==> (!(n:num).
           ~((n:num) = 0)
           ==> (g:num->real) (n:num) = (f:num->real) (n:num))
  ==> (!(m:num) (n:num).
           ~((m:num) = 0) /\
           ~((n:num) = 0) /\
           (num_coprime:num#num->bool) ((m:num),(n:num))
           ==> (f:num->real) ((m:num) * (n:num)) =
               (real_mul:real->real->real) ((f:num->real) (m:num))
               ((f:num->real) (n:num)))
  ==> (!(m:num) (n:num).
           ~((m:num) = 0) /\
           ~((n:num) = 0) /\
           (num_coprime:num#num->bool) ((m:num),(n:num))
           ==> (g:num->real) ((m:num) * (n:num)) =
               (real_mul:real->real->real) ((f:num->real) (m:num))
               ((f:num->real) (n:num))) [2]
  proof
    assume (f:num->real) 1 = (real_of_num:num->real)1 [3];
    assume !(n:num).
               ~((n:num) = 0)
               ==> (g:num->real) (n:num) = (f:num->real) (n:num) [4];
    !(m:num) (n:num).
        (~((m:num) = 0) /\
         ~((n:num) = 0) /\
         (num_coprime:num#num->bool) ((m:num),(n:num))
         ==> (f:num->real) ((m:num) * (n:num)) =
             (real_mul:real->real->real) ((f:num->real) (m:num))
             ((f:num->real) (n:num)))
        ==> ~((m:num) = 0) /\
            ~((n:num) = 0) /\
            (num_coprime:num#num->bool) ((m:num),(n:num))
        ==> (g:num->real) ((m:num) * (n:num)) =
            (real_mul:real->real->real) ((f:num->real) (m:num))
            ((f:num->real) (n:num)) [5]
    proof
      let m n be num;
      (num_coprime:num#num->bool) ((m:num),(n:num))
      ==> ~((n:num) = 0)
      ==> ~((m:num) = 0)
      ==> (~((m:num) = 0) /\
           ~((n:num) = 0) /\
           (num_coprime:num#num->bool) ((m:num),(n:num))
           ==> (f:num->real) ((m:num) * (n:num)) =
               (real_mul:real->real->real) ((f:num->real) (m:num))
               ((f:num->real) (n:num)))
      ==> (g:num->real) ((m:num) * (n:num)) =
          (real_mul:real->real->real) ((f:num->real) (m:num))
          ((f:num->real) (n:num)) [6]
      proof
        assume (num_coprime:num#num->bool) ((m:num),(n:num)) [7];
        assume ~((n:num) = 0) [8];
        assume ~((m:num) = 0) [9];
        (f:num->real) ((m:num) * (n:num)) =
        (real_mul:real->real->real) ((f:num->real) (m:num))
        ((f:num->real) (n:num))
        ==> (g:num->real) ((m:num) * (n:num)) =
            (real_mul:real->real->real) ((f:num->real) (m:num))
            ((f:num->real) (n:num)) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [MULT_EQ_0]),4,3,9,8,7;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,9,8,7,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th))),4,3,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (then_ (MATCH_MP_TAC MONO_FORALL) GEN_TAC)),4,3,5;
  (!(n:num).
       ~((n:num) = 0) ==> (g:num->real) (n:num) = (f:num->real) (n:num)) /\
  (f:num->real) 1 = (real_of_num:num->real)1 /\
  (!(m:num) (n:num).
       ~((m:num) = 0) /\
       ~((n:num) = 0) /\
       (num_coprime:num#num->bool) ((m:num),(n:num))
       ==> (f:num->real) ((m:num) * (n:num)) =
           (real_mul:real->real->real) ((f:num->real) (m:num))
           ((f:num->real) (n:num)))
  ==> (!(m:num) (n:num).
           ~((m:num) = 0) /\
           ~((n:num) = 0) /\
           (num_coprime:num#num->bool) ((m:num),(n:num))
           ==> (g:num->real) ((m:num) * (n:num)) =
               (real_mul:real->real->real) ((f:num->real) (m:num))
               ((f:num->real) (n:num))) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [REAL_MULTIPLICATIVE; ARITH_EQ]),11;
|miz}));;

let REAL_MULTIPLICATIVE_CONVOLUTION = Miz3_inline.prove
 (`!f g. real_multiplicative f /\ real_multiplicative g
         ==> real_multiplicative (\n. sum {d | d divides n}
                                          (\d. f(d) * g(n DIV d)))`,
  ("@binding:Library/multiplicative.ml:276:4:REAL_MULTIPLICATIVE_CONVOLUTION:0", {miz|!(f:num->real) (g:num->real).
    (real_multiplicative:(num->real)->bool) (f:num->real) /\
    (real_multiplicative:(num->real)->bool) (g:num->real)
    ==> (real_multiplicative:(num->real)->bool)
        (\(n:num).
             (sum:(num->bool)->(num->real)->real)
             {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
             (\(d:num).
                  (real_mul:real->real->real) ((f:num->real) (d:num))
                  ((g:num->real) ((n:num) DIV (d:num))))) [1]
proof
  let f g be num->real;
  (!(m:num) (n:num).
       (num_coprime:num#num->bool) ((m:num),(n:num))
       ==> (g:num->real) ((m:num) * (n:num)) =
           (real_mul:real->real->real) ((g:num->real) (m:num))
           ((g:num->real) (n:num)))
  ==> (g:num->real) 1 = (real_of_num:num->real)1
  ==> (!(m:num) (n:num).
           (num_coprime:num#num->bool) ((m:num),(n:num))
           ==> (f:num->real) ((m:num) * (n:num)) =
               (real_mul:real->real->real) ((f:num->real) (m:num))
               ((f:num->real) (n:num)))
  ==> (f:num->real) 1 = (real_of_num:num->real)1
  ==> (sum:(num->bool)->(num->real)->real)
      {(d:num) | (num_divides:num->num->bool) (d:num) 1}
      (\(d:num).
           (real_mul:real->real->real) ((f:num->real) (d:num))
           ((g:num->real) (1 DIV (d:num)))) =
      (real_of_num:num->real)1 /\
      (!(m:num) (n:num).
           ~((m:num) = 0) /\
           ~((n:num) = 0) /\
           (num_coprime:num#num->bool) ((m:num),(n:num))
           ==> (sum:(num->bool)->(num->real)->real)
               {(d:num) | (num_divides:num->num->bool) (d:num)
                          ((m:num) * (n:num))}
               (\(d:num).
                    (real_mul:real->real->real) ((f:num->real) (d:num))
                    ((g:num->real) (((m:num) * (n:num)) DIV (d:num)))) =
               (sum:(num->bool)->(num->real)->real)
               {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
               (\(x:num).
                    (real_mul:real->real->real)
                    ((sum:(num->bool)->(num->real)->real)
                     {(d:num) | (num_divides:num->num->bool) (d:num)
                                (m:num)}
                    (\(d:num).
                         (real_mul:real->real->real)
                         ((f:num->real) (d:num))
                         ((g:num->real) ((m:num) DIV (d:num)))))
                    ((real_mul:real->real->real)
                     ((f:num->real) (x:num))
                    ((g:num->real) ((n:num) DIV (x:num)))))) [2]
  proof
    assume !(m:num) (n:num).
               (num_coprime:num#num->bool) ((m:num),(n:num))
               ==> (g:num->real) ((m:num) * (n:num)) =
                   (real_mul:real->real->real) ((g:num->real) (m:num))
                   ((g:num->real) (n:num)) [3];
    assume (g:num->real) 1 = (real_of_num:num->real)1 [4];
    assume !(m:num) (n:num).
               (num_coprime:num#num->bool) ((m:num),(n:num))
               ==> (f:num->real) ((m:num) * (n:num)) =
                   (real_mul:real->real->real) ((f:num->real) (m:num))
                   ((f:num->real) (n:num)) [5];
    assume (f:num->real) 1 = (real_of_num:num->real)1 [6];
    !(m:num) (n:num).
        ~((m:num) = 0) /\
        ~((n:num) = 0) /\
        (num_coprime:num#num->bool) ((m:num),(n:num))
        ==> (sum:(num->bool)->(num->real)->real)
            {(d:num) | (num_divides:num->num->bool) (d:num)
                       ((m:num) * (n:num))}
            (\(d:num).
                 (real_mul:real->real->real) ((f:num->real) (d:num))
                 ((g:num->real) (((m:num) * (n:num)) DIV (d:num)))) =
            (sum:(num->bool)->(num->real)->real)
            {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
            (\(x:num).
                 (real_mul:real->real->real)
                 ((sum:(num->bool)->(num->real)->real)
                  {(d:num) | (num_divides:num->num->bool) (d:num)
                             (m:num)}
                 (\(d:num).
                      (real_mul:real->real->real)
                      ((f:num->real) (d:num))
                      ((g:num->real) ((m:num) DIV (d:num)))))
                 ((real_mul:real->real->real) ((f:num->real) (x:num))
                 ((g:num->real) ((n:num) DIV (x:num))))) [7]
    proof
      let m n be num;
      (num_coprime:num#num->bool) ((m:num),(n:num))
      ==> ~((n:num) = 0)
      ==> ~((m:num) = 0)
      ==> (sum:(num->bool)->(num->real)->real)
          {(d:num) | (num_divides:num->num->bool) (d:num)
                     ((m:num) * (n:num))}
          (\(d:num).
               (real_mul:real->real->real) ((f:num->real) (d:num))
               ((g:num->real) (((m:num) * (n:num)) DIV (d:num)))) =
          (sum:(num->bool)->(num->real)->real)
          {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
          (\(x:num).
               (real_mul:real->real->real)
               ((sum:(num->bool)->(num->real)->real)
                {(d:num) | (num_divides:num->num->bool) (d:num) (m:num)}
               (\(d:num).
                    (real_mul:real->real->real) ((f:num->real) (d:num))
                    ((g:num->real) ((m:num) DIV (d:num)))))
               ((real_mul:real->real->real) ((f:num->real) (x:num))
               ((g:num->real) ((n:num) DIV (x:num))))) [8]
      proof
        assume (num_coprime:num#num->bool) ((m:num),(n:num)) [9];
        assume ~((n:num) = 0) [10];
        assume ~((m:num) = 0) [11];
        !(b1:num) (a2:num) (a1:num) (b2:num).
            (num_divides:num->num->bool) (b2:num) (m:num)
            ==> (num_divides:num->num->bool) (a2:num) (n:num)
            ==> (a1:num) * (b1:num) = (a2:num) * (b2:num)
            ==> (num_divides:num->num->bool) (b1:num) (m:num)
            ==> (num_divides:num->num->bool) (a1:num) (n:num)
            ==> (?(b':num) (c':num).
                     (a2:num) * (b2:num) = (b':num) * (c':num) /\
                     (num_divides:num->num->bool) (b':num) (m:num) /\
                     (num_divides:num->num->bool) (c':num) (n:num))
            ==> (num_divides:num->num->bool) (a1:num)
                ((b2:num) * (a2:num)) /\
                (num_coprime:num#num->bool) ((a1:num),(b2:num)) [12]
        proof
          let b1 a2 a1 b2 be num;
          assume (num_divides:num->num->bool) (b2:num) (m:num) [13];
          assume (num_divides:num->num->bool) (a2:num) (n:num) [14];
          assume (a1:num) * (b1:num) = (a2:num) * (b2:num) [15];
          assume (num_divides:num->num->bool) (b1:num) (m:num) [16];
          assume (num_divides:num->num->bool) (a1:num) (n:num) [17];
          assume ?(b':num) (c':num).
                     (a2:num) * (b2:num) = (b':num) * (c':num) /\
                     (num_divides:num->num->bool) (b':num) (m:num) /\
                     (num_divides:num->num->bool) (c':num) (n:num) [18];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [COPRIME_DIVISORS; DIVIDES_REFL; DIVIDES_RMUL; COPRIME_SYM; MULT_SYM]),6,5,4,3,11,10,9,18,17,16,15,14,13;
        !(b2:num) (a1:num) (a2:num) (b1:num).
            (num_divides:num->num->bool) (b2:num) (m:num)
            ==> (num_divides:num->num->bool) (a2:num) (n:num)
            ==> (a1:num) * (b1:num) = (a2:num) * (b2:num)
            ==> (num_divides:num->num->bool) (b1:num) (m:num)
            ==> (num_divides:num->num->bool) (a1:num) (n:num)
            ==> (?(b':num) (c':num).
                     (a2:num) * (b2:num) = (b':num) * (c':num) /\
                     (num_divides:num->num->bool) (b':num) (m:num) /\
                     (num_divides:num->num->bool) (c':num) (n:num))
            ==> (num_divides:num->num->bool) (a2:num)
                ((b1:num) * (a1:num)) /\
                (num_coprime:num#num->bool) ((a2:num),(b1:num)) [19]
        proof
          let b2 a1 a2 b1 be num;
          assume (num_divides:num->num->bool) (b2:num) (m:num) [20];
          assume (num_divides:num->num->bool) (a2:num) (n:num) [21];
          assume (a1:num) * (b1:num) = (a2:num) * (b2:num) [22];
          assume (num_divides:num->num->bool) (b1:num) (m:num) [23];
          assume (num_divides:num->num->bool) (a1:num) (n:num) [24];
          assume ?(b':num) (c':num).
                     (a2:num) * (b2:num) = (b':num) * (c':num) /\
                     (num_divides:num->num->bool) (b':num) (m:num) /\
                     (num_divides:num->num->bool) (c':num) (n:num) [25];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [COPRIME_DIVISORS; DIVIDES_REFL; DIVIDES_RMUL; COPRIME_SYM; MULT_SYM]),6,5,4,3,11,10,9,25,24,23,22,21,20;
        !(a1:num) (b2:num) (b1:num) (a2:num).
            (num_divides:num->num->bool) (b2:num) (m:num)
            ==> (num_divides:num->num->bool) (a2:num) (n:num)
            ==> (a1:num) * (b1:num) = (a2:num) * (b2:num)
            ==> (num_divides:num->num->bool) (b1:num) (m:num)
            ==> (num_divides:num->num->bool) (a1:num) (n:num)
            ==> (?(b':num) (c':num).
                     (a2:num) * (b2:num) = (b':num) * (c':num) /\
                     (num_divides:num->num->bool) (b':num) (m:num) /\
                     (num_divides:num->num->bool) (c':num) (n:num))
            ==> (num_divides:num->num->bool) (b1:num)
                ((a2:num) * (b2:num)) /\
                (num_coprime:num#num->bool) ((b1:num),(a2:num)) [26]
        proof
          let a1 b2 b1 a2 be num;
          assume (num_divides:num->num->bool) (b2:num) (m:num) [27];
          assume (num_divides:num->num->bool) (a2:num) (n:num) [28];
          assume (a1:num) * (b1:num) = (a2:num) * (b2:num) [29];
          assume (num_divides:num->num->bool) (b1:num) (m:num) [30];
          assume (num_divides:num->num->bool) (a1:num) (n:num) [31];
          assume ?(b':num) (c':num).
                     (a2:num) * (b2:num) = (b':num) * (c':num) /\
                     (num_divides:num->num->bool) (b':num) (m:num) /\
                     (num_divides:num->num->bool) (c':num) (n:num) [32];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [COPRIME_DIVISORS; DIVIDES_REFL; DIVIDES_RMUL; COPRIME_SYM; MULT_SYM]),6,5,4,3,11,10,9,32,31,30,29,28,27;
        !(a2:num) (b1:num) (b2:num) (a1:num).
            (num_divides:num->num->bool) (b2:num) (m:num)
            ==> (num_divides:num->num->bool) (a2:num) (n:num)
            ==> (a1:num) * (b1:num) = (a2:num) * (b2:num)
            ==> (num_divides:num->num->bool) (b1:num) (m:num)
            ==> (num_divides:num->num->bool) (a1:num) (n:num)
            ==> (?(b':num) (c':num).
                     (a2:num) * (b2:num) = (b':num) * (c':num) /\
                     (num_divides:num->num->bool) (b':num) (m:num) /\
                     (num_divides:num->num->bool) (c':num) (n:num))
            ==> (num_divides:num->num->bool) (b2:num)
                ((a1:num) * (b1:num)) /\
                (num_coprime:num#num->bool) ((b2:num),(a1:num)) [33]
        proof
          let a2 b1 b2 a1 be num;
          assume (num_divides:num->num->bool) (b2:num) (m:num) [34];
          assume (num_divides:num->num->bool) (a2:num) (n:num) [35];
          assume (a1:num) * (b1:num) = (a2:num) * (b2:num) [36];
          assume (num_divides:num->num->bool) (b1:num) (m:num) [37];
          assume (num_divides:num->num->bool) (a1:num) (n:num) [38];
          assume ?(b':num) (c':num).
                     (a2:num) * (b2:num) = (b':num) * (c':num) /\
                     (num_divides:num->num->bool) (b':num) (m:num) /\
                     (num_divides:num->num->bool) (c':num) (n:num) [39];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [COPRIME_DIVISORS; DIVIDES_REFL; DIVIDES_RMUL; COPRIME_SYM; MULT_SYM]),6,5,4,3,11,10,9,39,38,37,36,35,34;
        !(y:num).
            (num_divides:num->num->bool) (y:num) ((m:num) * (n:num))
            ==> (?(p1:num) (p2:num).
                     ((num_divides:num->num->bool) (p1:num) (n:num) /\
                      (num_divides:num->num->bool) (p2:num) (m:num)) /\
                     (p1:num) * (p2:num) = (y:num)) /\
                (!(p1:num) (p2:num) (p1':num) (p2':num).
                     (((num_divides:num->num->bool) (p1:num) (n:num) /\
                       (num_divides:num->num->bool) (p2:num) (m:num)) /\
                      (p1:num) * (p2:num) = (y:num)) /\
                     ((num_divides:num->num->bool) (p1':num) (n:num) /\
                      (num_divides:num->num->bool) (p2':num) (m:num)) /\
                     (p1':num) * (p2':num) = (y:num)
                     ==> (p1:num) = (p1':num) /\ (p2:num) = (p2':num)) [40] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 4 (thenl_
  (then_
     (then_
        (then_
           (then_
              (then_
                 (then_
                    (thenl_
                       (then_
                          (then_ GEN_TAC
                             (DISCH_THEN
                                ((o) ASSUME_TAC (MATCH_MP DIVISION_DECOMP))))
                          CONJ_TAC) [ASM_MESON_TAC [MULT_SYM]; ALL_TAC])
                    (MAP_EVERY X_GEN_TAC
                       [parse_term "a1:num";
                       parse_term "b1:num";
                       parse_term "a2:num";
                       parse_term "b2:num"])) STRIP_TAC)
              (FIRST_X_ASSUM ((o) SUBST_ALL_TAC SYM)))
           (REWRITE_TAC [GSYM DIVIDES_ANTISYM])) (REPEAT CONJ_TAC))
     (MATCH_MP_TAC COPRIME_DIVPROD))
  (map EXISTS_TAC
     [parse_term "b2:num";
     parse_term "b1:num";
     parse_term "a2:num";
     parse_term "a1:num"])),6,5,4,3,11,10,9,12,19,26,33;
        !(d:num) (e:num).
            (num_divides:num->num->bool) (d:num) (n:num) /\
            (num_divides:num->num->bool) (e:num) (m:num)
            ==> (num_divides:num->num->bool) ((d:num) * (e:num))
                ((m:num) * (n:num)) /\
                (real_mul:real->real->real)
                ((f:num->real) ((d:num) * (e:num)))
                ((g:num->real)
                (((m:num) * (n:num)) DIV ((d:num) * (e:num)))) =
                (real_mul:real->real->real)
                ((real_mul:real->real->real) ((f:num->real) (d:num))
                ((g:num->real) ((n:num) DIV (d:num))))
                ((real_mul:real->real->real) ((f:num->real) (e:num))
                ((g:num->real) ((m:num) DIV (e:num)))) [41]
        proof
          let d e be num;
          (num_divides:num->num->bool) (e:num) (m:num)
          ==> (num_divides:num->num->bool) (d:num) (n:num)
          ==> (num_divides:num->num->bool) ((d:num) * (e:num))
              ((m:num) * (n:num)) /\
              (real_mul:real->real->real)
              ((f:num->real) ((d:num) * (e:num)))
              ((g:num->real)
              (((m:num) * (n:num)) DIV ((d:num) * (e:num)))) =
              (real_mul:real->real->real)
              ((real_mul:real->real->real) ((f:num->real) (d:num))
              ((g:num->real) ((n:num) DIV (d:num))))
              ((real_mul:real->real->real) ((f:num->real) (e:num))
              ((g:num->real) ((m:num) DIV (e:num)))) [42]
          proof
            assume (num_divides:num->num->bool) (e:num) (m:num) [43];
            assume (num_divides:num->num->bool) (d:num) (n:num) [44];
            (num_divides:num->num->bool) ((d:num) * (e:num))
            ((m:num) * (n:num)) [45]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIVIDES_MUL2; MULT_SYM]),6,5,4,3,11,10,9,44,43;
            !(d':num).
                (num_divides:num->num->bool) (e:num) (m:num)
                ==> (num_divides:num->num->bool) (d:num)
                    ((d:num) * (d':num))
                ==> (num_coprime:num#num->bool)
                    ((m:num),(d:num) * (d':num))
                ==> ~((d:num) * (d':num) = 0)
                ==> (real_mul:real->real->real)
                    ((f:num->real) ((d:num) * (e:num)))
                    ((g:num->real)
                    (((m:num) * (d:num) * (d':num)) DIV
                     ((d:num) * (e:num)))) =
                    (real_mul:real->real->real)
                    ((real_mul:real->real->real)
                     ((f:num->real) (d:num))
                    ((g:num->real) (((d:num) * (d':num)) DIV (d:num))))
                    ((real_mul:real->real->real)
                     ((f:num->real) (e:num))
                    ((g:num->real) ((m:num) DIV (e:num)))) [46]
            proof
              let d' be num;
              assume (num_divides:num->num->bool) (e:num) (m:num) [47];
              assume (num_divides:num->num->bool) (d:num)
                     ((d:num) * (d':num)) [48];
              assume (num_coprime:num#num->bool)
                     ((m:num),(d:num) * (d':num)) [49];
              assume ~((d:num) * (d':num) = 0) [50];
              !(e':num).
                  (num_divides:num->num->bool) (e:num)
                  ((e:num) * (e':num))
                  ==> (num_divides:num->num->bool) (d:num)
                      ((d:num) * (d':num))
                  ==> (num_coprime:num#num->bool)
                      ((e:num) * (e':num),(d:num) * (d':num))
                  ==> ~((d:num) * (d':num) = 0)
                  ==> ~((e:num) * (e':num) = 0)
                  ==> (real_mul:real->real->real)
                      ((f:num->real) ((d:num) * (e:num)))
                      ((g:num->real)
                      ((((e:num) * (e':num)) * (d:num) * (d':num)) DIV
                       ((d:num) * (e:num)))) =
                      (real_mul:real->real->real)
                      ((real_mul:real->real->real)
                       ((f:num->real) (d:num))
                      ((g:num->real)
                      (((d:num) * (d':num)) DIV (d:num))))
                      ((real_mul:real->real->real)
                       ((f:num->real) (e:num))
                      ((g:num->real)
                      (((e:num) * (e':num)) DIV (e:num)))) [51]
              proof
                let e' be num;
                assume (num_divides:num->num->bool) (e:num)
                       ((e:num) * (e':num)) [52];
                assume (num_divides:num->num->bool) (d:num)
                       ((d:num) * (d':num)) [53];
                assume (num_coprime:num#num->bool)
                       ((e:num) * (e':num),(d:num) * (d':num)) [54];
                assume ~((d:num) * (d':num) = 0) [55];
                assume ~((e:num) * (e':num) = 0) [56];
                (num_divides:num->num->bool) (e:num)
                ((e:num) * (e':num))
                ==> (num_divides:num->num->bool) (d:num)
                    ((d:num) * (d':num))
                ==> (num_coprime:num#num->bool)
                    ((e:num) * (e':num),(d:num) * (d':num))
                ==> ~((d:num) = 0) /\ ~((d':num) = 0)
                ==> ~((e:num) = 0) /\ ~((e':num) = 0)
                ==> (real_mul:real->real->real)
                    ((f:num->real) ((d:num) * (e:num)))
                    ((g:num->real)
                    ((((e:num) * (e':num)) * (d:num) * (d':num)) DIV
                     ((d:num) * (e:num)))) =
                    (real_mul:real->real->real)
                    ((real_mul:real->real->real)
                     ((f:num->real) (d:num))
                    ((g:num->real) (((d:num) * (d':num)) DIV (d:num))))
                    ((real_mul:real->real->real)
                     ((f:num->real) (e:num))
                    ((g:num->real) (((e:num) * (e':num)) DIV (e:num)))) [57]
                proof
                  assume (num_divides:num->num->bool) (e:num)
                         ((e:num) * (e':num)) [58];
                  assume (num_divides:num->num->bool) (d:num)
                         ((d:num) * (d':num)) [59];
                  assume (num_coprime:num#num->bool)
                         ((e:num) * (e':num),(d:num) * (d':num)) [60];
                  assume ~((d:num) = 0) /\ ~((d':num) = 0) [61];
                  assume ~((e:num) = 0) /\ ~((e':num) = 0) [62];
                  (num_coprime:num#num->bool) ((d:num),(e:num)) /\
                  (num_coprime:num#num->bool) ((d':num),(e':num))
                  ==> (real_mul:real->real->real)
                      ((f:num->real) ((d:num) * (e:num)))
                      ((g:num->real) ((d':num) * (e':num))) =
                      (real_mul:real->real->real)
                      ((real_mul:real->real->real)
                       ((f:num->real) (d:num))
                      ((g:num->real) (d':num)))
                      ((real_mul:real->real->real)
                       ((f:num->real) (e:num))
                      ((g:num->real) (e':num))) [63]
                  proof
                    assume (num_coprime:num#num->bool)
                           ((d:num),(e:num)) /\
                           (num_coprime:num#num->bool)
                           ((d':num),(e':num)) [64];
                    (real_mul:real->real->real)
                    ((real_mul:real->real->real)
                     ((f:num->real) (d:num))
                    ((f:num->real) (e:num)))
                    ((real_mul:real->real->real)
                     ((g:num->real) (d':num))
                    ((g:num->real) (e':num))) =
                    (real_mul:real->real->real)
                    ((real_mul:real->real->real)
                     ((f:num->real) (d:num))
                    ((g:num->real) (d':num)))
                    ((real_mul:real->real->real)
                     ((f:num->real) (e:num))
                    ((g:num->real) (e':num))) [65]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),6,5,4,3,62,61,60,59,58,64;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),6,5,4,3,62,61,60,59,58,64,65;
                  (real_mul:real->real->real)
                  ((f:num->real) ((d:num) * (e:num)))
                  ((g:num->real) ((d':num) * (e':num))) =
                  (real_mul:real->real->real)
                  ((real_mul:real->real->real) ((f:num->real) (d:num))
                  ((g:num->real) (d':num)))
                  ((real_mul:real->real->real) ((f:num->real) (e:num))
                  ((g:num->real) (e':num))) [66]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ASSUME_TAC
     (MATCH_MP
        (NUMBER_RULE
           (parse_term
              "coprime(a * b:num,c * d) ==> coprime(c,a) /\\ coprime(d,b)"))))),6,5,4,3,62,61,60,59,58,63;
                  (real_mul:real->real->real)
                  ((f:num->real) ((d:num) * (e:num)))
                  ((g:num->real)
                  ((((d:num) * (e:num)) * (d':num) * (e':num)) DIV
                   ((d:num) * (e:num)))) =
                  (real_mul:real->real->real)
                  ((real_mul:real->real->real) ((f:num->real) (d:num))
                  ((g:num->real) (((d:num) * (d':num)) DIV (d:num))))
                  ((real_mul:real->real->real) ((f:num->real) (e:num))
                  ((g:num->real) (((e:num) * (e':num)) DIV (e:num)))) [67]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [DIV_MULT; MULT_EQ_0]),6,5,4,3,62,61,60,59,58,66;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [AC MULT_AC (parse_term "(e * e') * d * d':num = (d * e) * (d' * e')")]),6,5,4,3,62,61,60,59,58,67;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [MULT_EQ_0; DE_MORGAN_THM])),6,5,4,3,56,55,54,53,52,57;
              (?(x:num). (m:num) = (e:num) * (x:num))
              ==> (real_mul:real->real->real)
                  ((f:num->real) ((d:num) * (e:num)))
                  ((g:num->real)
                  (((m:num) * (d:num) * (d':num)) DIV
                   ((d:num) * (e:num)))) =
                  (real_mul:real->real->real)
                  ((real_mul:real->real->real) ((f:num->real) (d:num))
                  ((g:num->real) (((d:num) * (d':num)) DIV (d:num))))
                  ((real_mul:real->real->real) ((f:num->real) (e:num))
                  ((g:num->real) ((m:num) DIV (e:num)))) [68]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "e':num") SUBST_ALL_TAC)),6,5,4,3,11,50,49,48,47,51;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (REWRITE_RULE [divides] (ASSUME (parse_term "(e:num) divides m")))),6,5,4,3,11,50,49,48,47,68;
            (?(x:num). (n:num) = (d:num) * (x:num))
            ==> (real_mul:real->real->real)
                ((f:num->real) ((d:num) * (e:num)))
                ((g:num->real)
                (((m:num) * (n:num)) DIV ((d:num) * (e:num)))) =
                (real_mul:real->real->real)
                ((real_mul:real->real->real) ((f:num->real) (d:num))
                ((g:num->real) ((n:num) DIV (d:num))))
                ((real_mul:real->real->real) ((f:num->real) (e:num))
                ((g:num->real) ((m:num) DIV (e:num)))) [69]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d':num") SUBST_ALL_TAC)),6,5,4,3,11,10,9,44,43,46;
            (real_mul:real->real->real)
            ((f:num->real) ((d:num) * (e:num)))
            ((g:num->real)
            (((m:num) * (n:num)) DIV ((d:num) * (e:num)))) =
            (real_mul:real->real->real)
            ((real_mul:real->real->real) ((f:num->real) (d:num))
            ((g:num->real) ((n:num) DIV (d:num))))
            ((real_mul:real->real->real) ((f:num->real) (e:num))
            ((g:num->real) ((m:num) DIV (e:num)))) [70]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (REWRITE_RULE [divides] (ASSUME (parse_term "(d:num) divides n")))),6,5,4,3,11,10,9,44,43,69;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,11,10,9,44,43,45,70;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,11,10,9,42;
        !(p1:num) (p2:num).
            (num_divides:num->num->bool) (p1:num) (n:num) /\
            (num_divides:num->num->bool) (p2:num) (m:num)
            ==> (num_divides:num->num->bool) ((p1:num) * (p2:num))
                ((m:num) * (n:num)) /\
                (real_mul:real->real->real)
                ((f:num->real) ((p1:num) * (p2:num)))
                ((g:num->real)
                (((m:num) * (n:num)) DIV ((p1:num) * (p2:num)))) =
                (real_mul:real->real->real)
                ((real_mul:real->real->real) ((f:num->real) (p1:num))
                ((g:num->real) ((n:num) DIV (p1:num))))
                ((real_mul:real->real->real) ((f:num->real) (p2:num))
                ((g:num->real) ((m:num) DIV (p2:num)))) [71]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "d:num"; parse_term "e:num"]),6,5,4,3,11,10,9,41;
        (!(y:num).
             (num_divides:num->num->bool) (y:num) ((m:num) * (n:num))
             ==> (?(p1:num) (p2:num).
                      ((num_divides:num->num->bool) (p1:num) (n:num) /\
                       (num_divides:num->num->bool) (p2:num) (m:num)) /\
                      (p1:num) * (p2:num) = (y:num)) /\
                 (!(p1:num) (p2:num) (p1':num) (p2':num).
                      (((num_divides:num->num->bool) (p1:num) (n:num) /\
                        (num_divides:num->num->bool) (p2:num) (m:num)) /\
                       (p1:num) * (p2:num) = (y:num)) /\
                      ((num_divides:num->num->bool) (p1':num) (n:num) /\
                       (num_divides:num->num->bool) (p2':num) (m:num)) /\
                      (p1':num) * (p2':num) = (y:num)
                      ==> (p1:num) = (p1':num) /\ (p2:num) = (p2':num))) /\
        (!(p1:num) (p2:num).
             (num_divides:num->num->bool) (p1:num) (n:num) /\
             (num_divides:num->num->bool) (p2:num) (m:num)
             ==> (num_divides:num->num->bool) ((p1:num) * (p2:num))
                 ((m:num) * (n:num)) /\
                 (real_mul:real->real->real)
                 ((f:num->real) ((p1:num) * (p2:num)))
                 ((g:num->real)
                 (((m:num) * (n:num)) DIV ((p1:num) * (p2:num)))) =
                 (real_mul:real->real->real)
                 ((real_mul:real->real->real) ((f:num->real) (p1:num))
                 ((g:num->real) ((n:num) DIV (p1:num))))
                 ((real_mul:real->real->real) ((f:num->real) (p2:num))
                 ((g:num->real) ((m:num) DIV (p2:num))))) [72]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,11,10,9,40,71;
        ((((/\) :bool->bool->bool)
          (((!) :(num->bool)->bool)
           (\(y :num).
            ((((==>) :bool->bool->bool)
              ((((IN) :num->(num->bool)->bool) (y :num))
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(d :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     (((num_divides :num->num->bool) (d :num))
                      ((((*) :num->num->num) (m :num)) (n :num))))
                    (d :num))))))))
             ((((/\) :bool->bool->bool)
               (((?) :(num->bool)->bool)
                (\(p1 :num).
                 (((?) :(num->bool)->bool)
                  (\(p2 :num).
                   ((((/\) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (p1 :num))
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(d :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              (((num_divides :num->num->bool) (d :num))
                               (n :num))) (d :num))))))))
                      ((((IN) :num->(num->bool)->bool) (p2 :num))
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(d :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             (((num_divides :num->num->bool) (d :num))
                              (m :num))) (d :num)))))))))
                    ((((=) :num->num->bool)
                      ((((*) :num->num->num) (p1 :num)) (p2 :num)))
                     (y :num))))))))
              (((!) :(num->bool)->bool)
               (\(p1 :num).
                (((!) :(num->bool)->bool)
                 (\(p2 :num).
                  (((!) :(num->bool)->bool)
                   (\(p1' :num).
                    (((!) :(num->bool)->bool)
                     (\(p2' :num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((/\) :bool->bool->bool)
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (p1 :num))
                               ((GSPEC :(num->bool)->num->bool)
                                (\(v :num).
                                 (((?) :(num->bool)->bool)
                                  (\(d :num).
                                   ((((SETSPEC :num->bool->num->bool)
                                      (v :num))
                                     (((num_divides :num->num->bool)
                                       (d :num)) (n :num))) (d :num))))))))
                             ((((IN) :num->(num->bool)->bool)
                               (p2 :num))
                              ((GSPEC :(num->bool)->num->bool)
                               (\(v :num).
                                (((?) :(num->bool)->bool)
                                 (\(d :num).
                                  ((((SETSPEC :num->bool->num->bool)
                                     (v :num))
                                    (((num_divides :num->num->bool)
                                      (d :num)) (m :num))) (d :num)))))))))
                           ((((=) :num->num->bool)
                             ((((*) :num->num->num) (p1 :num))
                              (p2 :num))) (y :num))))
                         ((((/\) :bool->bool->bool)
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool)
                               (p1' :num))
                              ((GSPEC :(num->bool)->num->bool)
                               (\(v :num).
                                (((?) :(num->bool)->bool)
                                 (\(d :num).
                                  ((((SETSPEC :num->bool->num->bool)
                                     (v :num))
                                    (((num_divides :num->num->bool)
                                      (d :num)) (n :num))) (d :num))))))))
                            ((((IN) :num->(num->bool)->bool)
                              (p2' :num))
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(d :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   (((num_divides :num->num->bool)
                                     (d :num)) (m :num))) (d :num)))))))))
                          ((((=) :num->num->bool)
                            ((((*) :num->num->num) (p1' :num))
                             (p2' :num))) (y :num)))))
                       ((((=) :num#num->num#num->bool)
                         ((((,) :num->num->num#num) (p1 :num))
                          (p2 :num)))
                        ((((,) :num->num->num#num) (p1' :num))
                         (p2' :num)))))))))))))))))
         (((!) :(num->bool)->bool)
          (\(p1 :num).
           (((!) :(num->bool)->bool)
            (\(p2 :num).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((((IN) :num->(num->bool)->bool) (p1 :num))
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(num->bool)->bool)
                     (\(d :num).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        (((num_divides :num->num->bool) (d :num))
                         (n :num))) (d :num))))))))
                ((((IN) :num->(num->bool)->bool) (p2 :num))
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(d :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       (((num_divides :num->num->bool) (d :num))
                        (m :num))) (d :num)))))))))
              ((((/\) :bool->bool->bool)
                ((((IN) :num->(num->bool)->bool)
                  ((((*) :num->num->num) (p1 :num)) (p2 :num)))
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(d :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       (((num_divides :num->num->bool) (d :num))
                        ((((*) :num->num->num) (m :num)) (n :num))))
                      (d :num))))))))
               ((((=) :real->real->bool)
                 (((real_mul :real->real->real)
                   ((f :num->real)
                    ((((*) :num->num->num) (p1 :num)) (p2 :num))))
                  ((g :num->real)
                   ((((DIV) :num->num->num)
                     ((((*) :num->num->num) (m :num)) (n :num)))
                    ((((*) :num->num->num) (p1 :num)) (p2 :num))))))
                (((real_mul :real->real->real)
                  (((real_mul :real->real->real)
                    ((f :num->real) (p1 :num)))
                   ((g :num->real)
                    ((((DIV) :num->num->num) (n :num)) (p1 :num)))))
                 (((real_mul :real->real->real)
                   ((f :num->real) (p2 :num)))
                  ((g :num->real)
                   ((((DIV) :num->num->num) (m :num)) (p2 :num))))))))))))) [73]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; PAIR_EQ]),6,5,4,3,11,10,9,72;
        ((((/\) :bool->bool->bool)
          (((!) :(num->bool)->bool)
           (\(y :num).
            ((((==>) :bool->bool->bool)
              ((((IN) :num->(num->bool)->bool) (y :num))
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(d :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     (((num_divides :num->num->bool) (d :num))
                      ((((*) :num->num->num) (m :num)) (n :num))))
                    (d :num))))))))
             ((((/\) :bool->bool->bool)
               (((?) :(num#num->bool)->bool)
                (\(x :num#num).
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num#num->(num#num->bool)->bool)
                     (x :num#num))
                    ((GSPEC :(num#num->bool)->num#num->bool)
                     (\(v :num#num).
                      (((?) :(num->bool)->bool)
                       (\(x :num).
                        (((?) :(num->bool)->bool)
                         (\(j :num).
                          ((((SETSPEC :num#num->bool->num#num->bool)
                             (v :num#num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (x :num))
                               ((GSPEC :(num->bool)->num->bool)
                                (\(v :num).
                                 (((?) :(num->bool)->bool)
                                  (\(d :num).
                                   ((((SETSPEC :num->bool->num->bool)
                                      (v :num))
                                     (((num_divides :num->num->bool)
                                       (d :num)) (n :num))) (d :num))))))))
                             ((((IN) :num->(num->bool)->bool) (j :num))
                              ((GSPEC :(num->bool)->num->bool)
                               (\(v :num).
                                (((?) :(num->bool)->bool)
                                 (\(d :num).
                                  ((((SETSPEC :num->bool->num->bool)
                                     (v :num))
                                    (((num_divides :num->num->bool)
                                      (d :num)) (m :num))) (d :num)))))))))
                           ((((,) :num->num->num#num) (x :num))
                            (j :num)))))))))))
                  ((((=) :num->num->bool)
                    (((GABS :((num#num->num)->bool)->num#num->num)
                      (\(f :num#num->num).
                       (((!) :(num->bool)->bool)
                        (\(a :num).
                         (((!) :(num->bool)->bool)
                          (\(b :num).
                           (((GEQ :num->num->bool)
                             ((f :num#num->num)
                              ((((,) :num->num->num#num) (a :num))
                               (b :num))))
                            ((((*) :num->num->num) (a :num)) (b :num)))))))))
                     (x :num#num))) (y :num))))))
              (((!) :(num#num->bool)->bool)
               (\(x :num#num).
                (((!) :(num#num->bool)->bool)
                 (\(y' :num#num).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((IN) :num#num->(num#num->bool)->bool)
                          (x :num#num))
                         ((GSPEC :(num#num->bool)->num#num->bool)
                          (\(v :num#num).
                           (((?) :(num->bool)->bool)
                            (\(x :num).
                             (((?) :(num->bool)->bool)
                              (\(j :num).
                               ((((SETSPEC :num#num->bool->num#num->bool)
                                  (v :num#num))
                                 ((((/\) :bool->bool->bool)
                                   ((((IN) :num->(num->bool)->bool)
                                     (x :num))
                                    ((GSPEC :(num->bool)->num->bool)
                                     (\(v :num).
                                      (((?) :(num->bool)->bool)
                                       (\(d :num).
                                        ((((SETSPEC :num->bool->num->bool)
                                           (v :num))
                                          (((num_divides :num->num->bool)
                                            (d :num)) (n :num)))
                                         (d :num))))))))
                                  ((((IN) :num->(num->bool)->bool)
                                    (j :num))
                                   ((GSPEC :(num->bool)->num->bool)
                                    (\(v :num).
                                     (((?) :(num->bool)->bool)
                                      (\(d :num).
                                       ((((SETSPEC :num->bool->num->bool)
                                          (v :num))
                                         (((num_divides :num->num->bool)
                                           (d :num)) (m :num)))
                                        (d :num)))))))))
                                ((((,) :num->num->num#num) (x :num))
                                 (j :num)))))))))))
                       ((((=) :num->num->bool)
                         (((GABS :((num#num->num)->bool)->num#num->num)
                           (\(f :num#num->num).
                            (((!) :(num->bool)->bool)
                             (\(a :num).
                              (((!) :(num->bool)->bool)
                               (\(b :num).
                                (((GEQ :num->num->bool)
                                  ((f :num#num->num)
                                   ((((,) :num->num->num#num) (a :num))
                                    (b :num))))
                                 ((((*) :num->num->num) (a :num))
                                  (b :num))))))))) (x :num#num)))
                        (y :num))))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :num#num->(num#num->bool)->bool)
                         (y' :num#num))
                        ((GSPEC :(num#num->bool)->num#num->bool)
                         (\(v :num#num).
                          (((?) :(num->bool)->bool)
                           (\(x :num).
                            (((?) :(num->bool)->bool)
                             (\(j :num).
                              ((((SETSPEC :num#num->bool->num#num->bool)
                                 (v :num#num))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (x :num))
                                   ((GSPEC :(num->bool)->num->bool)
                                    (\(v :num).
                                     (((?) :(num->bool)->bool)
                                      (\(d :num).
                                       ((((SETSPEC :num->bool->num->bool)
                                          (v :num))
                                         (((num_divides :num->num->bool)
                                           (d :num)) (n :num)))
                                        (d :num))))))))
                                 ((((IN) :num->(num->bool)->bool)
                                   (j :num))
                                  ((GSPEC :(num->bool)->num->bool)
                                   (\(v :num).
                                    (((?) :(num->bool)->bool)
                                     (\(d :num).
                                      ((((SETSPEC :num->bool->num->bool)
                                         (v :num))
                                        (((num_divides :num->num->bool)
                                          (d :num)) (m :num)))
                                       (d :num)))))))))
                               ((((,) :num->num->num#num) (x :num))
                                (j :num)))))))))))
                      ((((=) :num->num->bool)
                        (((GABS :((num#num->num)->bool)->num#num->num)
                          (\(f :num#num->num).
                           (((!) :(num->bool)->bool)
                            (\(a :num).
                             (((!) :(num->bool)->bool)
                              (\(b :num).
                               (((GEQ :num->num->bool)
                                 ((f :num#num->num)
                                  ((((,) :num->num->num#num) (a :num))
                                   (b :num))))
                                ((((*) :num->num->num) (a :num))
                                 (b :num))))))))) (y' :num#num)))
                       (y :num)))))
                   ((((=) :num#num->num#num->bool) (x :num#num))
                    (y' :num#num))))))))))))
         (((!) :(num#num->bool)->bool)
          (\(x :num#num).
           ((((==>) :bool->bool->bool)
             ((((IN) :num#num->(num#num->bool)->bool) (x :num#num))
              ((GSPEC :(num#num->bool)->num#num->bool)
               (\(v :num#num).
                (((?) :(num->bool)->bool)
                 (\(x :num).
                  (((?) :(num->bool)->bool)
                   (\(j :num).
                    ((((SETSPEC :num#num->bool->num#num->bool)
                       (v :num#num))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (x :num))
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(d :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               (((num_divides :num->num->bool)
                                 (d :num)) (n :num))) (d :num))))))))
                       ((((IN) :num->(num->bool)->bool) (j :num))
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(d :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              (((num_divides :num->num->bool) (d :num))
                               (m :num))) (d :num)))))))))
                     ((((,) :num->num->num#num) (x :num)) (j :num)))))))))))
            ((((/\) :bool->bool->bool)
              ((((IN) :num->(num->bool)->bool)
                (((GABS :((num#num->num)->bool)->num#num->num)
                  (\(f :num#num->num).
                   (((!) :(num->bool)->bool)
                    (\(a :num).
                     (((!) :(num->bool)->bool)
                      (\(b :num).
                       (((GEQ :num->num->bool)
                         ((f :num#num->num)
                          ((((,) :num->num->num#num) (a :num))
                           (b :num))))
                        ((((*) :num->num->num) (a :num)) (b :num)))))))))
                 (x :num#num)))
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(d :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     (((num_divides :num->num->bool) (d :num))
                      ((((*) :num->num->num) (m :num)) (n :num))))
                    (d :num))))))))
             ((((=) :real->real->bool)
               (((real_mul :real->real->real)
                 ((f :num->real)
                  (((GABS :((num#num->num)->bool)->num#num->num)
                    (\(f :num#num->num).
                     (((!) :(num->bool)->bool)
                      (\(a :num).
                       (((!) :(num->bool)->bool)
                        (\(b :num).
                         (((GEQ :num->num->bool)
                           ((f :num#num->num)
                            ((((,) :num->num->num#num) (a :num))
                             (b :num))))
                          ((((*) :num->num->num) (a :num)) (b :num)))))))))
                   (x :num#num))))
                ((g :num->real)
                 ((((DIV) :num->num->num)
                   ((((*) :num->num->num) (m :num)) (n :num)))
                  (((GABS :((num#num->num)->bool)->num#num->num)
                    (\(f :num#num->num).
                     (((!) :(num->bool)->bool)
                      (\(a :num).
                       (((!) :(num->bool)->bool)
                        (\(b :num).
                         (((GEQ :num->num->bool)
                           ((f :num#num->num)
                            ((((,) :num->num->num#num) (a :num))
                             (b :num))))
                          ((((*) :num->num->num) (a :num)) (b :num)))))))))
                   (x :num#num))))))
              (((GABS :((num#num->real)->bool)->num#num->real)
                (\(f' :num#num->real).
                 (((!) :(num->bool)->bool)
                  (\(x :num).
                   (((!) :(num->bool)->bool)
                    (\(j :num).
                     (((GEQ :real->real->bool)
                       ((f' :num#num->real)
                        ((((,) :num->num->num#num) (x :num)) (j :num))))
                      (((real_mul :real->real->real)
                        (((real_mul :real->real->real)
                          ((f :num->real) (x :num)))
                         ((g :num->real)
                          ((((DIV) :num->num->num) (n :num)) (x :num)))))
                       (((real_mul :real->real->real)
                         ((f :num->real) (j :num)))
                        ((g :num->real)
                         ((((DIV) :num->num->num) (m :num)) (j :num))))))))))))
               (x :num#num)))))))) [74]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_PAIR_THM; EXISTS_PAIR_THM; IN_ELIM_PAIR_THM]),6,5,4,3,11,10,9,73;
        ((((/\) :bool->bool->bool)
          (((!) :(num->bool)->bool)
           (\(y :num).
            ((((==>) :bool->bool->bool)
              ((((IN) :num->(num->bool)->bool) (y :num))
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(d :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     (((num_divides :num->num->bool) (d :num))
                      ((((*) :num->num->num) (m :num)) (n :num))))
                    (d :num))))))))
             (((?!) :(num#num->bool)->bool)
              (\(x :num#num).
               ((((/\) :bool->bool->bool)
                 ((((IN) :num#num->(num#num->bool)->bool) (x :num#num))
                  ((GSPEC :(num#num->bool)->num#num->bool)
                   (\(v :num#num).
                    (((?) :(num->bool)->bool)
                     (\(x :num).
                      (((?) :(num->bool)->bool)
                       (\(j :num).
                        ((((SETSPEC :num#num->bool->num#num->bool)
                           (v :num#num))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (x :num))
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(d :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   (((num_divides :num->num->bool)
                                     (d :num)) (n :num))) (d :num))))))))
                           ((((IN) :num->(num->bool)->bool) (j :num))
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(d :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  (((num_divides :num->num->bool)
                                    (d :num)) (m :num))) (d :num)))))))))
                         ((((,) :num->num->num#num) (x :num)) (j :num)))))))))))
                ((((=) :num->num->bool)
                  (((GABS :((num#num->num)->bool)->num#num->num)
                    (\(f :num#num->num).
                     (((!) :(num->bool)->bool)
                      (\(a :num).
                       (((!) :(num->bool)->bool)
                        (\(b :num).
                         (((GEQ :num->num->bool)
                           ((f :num#num->num)
                            ((((,) :num->num->num#num) (a :num))
                             (b :num))))
                          ((((*) :num->num->num) (a :num)) (b :num)))))))))
                   (x :num#num))) (y :num)))))))))
         (((!) :(num#num->bool)->bool)
          (\(x :num#num).
           ((((==>) :bool->bool->bool)
             ((((IN) :num#num->(num#num->bool)->bool) (x :num#num))
              ((GSPEC :(num#num->bool)->num#num->bool)
               (\(v :num#num).
                (((?) :(num->bool)->bool)
                 (\(x :num).
                  (((?) :(num->bool)->bool)
                   (\(j :num).
                    ((((SETSPEC :num#num->bool->num#num->bool)
                       (v :num#num))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (x :num))
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(d :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               (((num_divides :num->num->bool)
                                 (d :num)) (n :num))) (d :num))))))))
                       ((((IN) :num->(num->bool)->bool) (j :num))
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(d :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              (((num_divides :num->num->bool) (d :num))
                               (m :num))) (d :num)))))))))
                     ((((,) :num->num->num#num) (x :num)) (j :num)))))))))))
            ((((/\) :bool->bool->bool)
              ((((IN) :num->(num->bool)->bool)
                (((GABS :((num#num->num)->bool)->num#num->num)
                  (\(f :num#num->num).
                   (((!) :(num->bool)->bool)
                    (\(a :num).
                     (((!) :(num->bool)->bool)
                      (\(b :num).
                       (((GEQ :num->num->bool)
                         ((f :num#num->num)
                          ((((,) :num->num->num#num) (a :num))
                           (b :num))))
                        ((((*) :num->num->num) (a :num)) (b :num)))))))))
                 (x :num#num)))
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(d :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     (((num_divides :num->num->bool) (d :num))
                      ((((*) :num->num->num) (m :num)) (n :num))))
                    (d :num))))))))
             ((((=) :real->real->bool)
               ((\(d :num).
                 (((real_mul :real->real->real)
                   ((f :num->real) (d :num)))
                  ((g :num->real)
                   ((((DIV) :num->num->num)
                     ((((*) :num->num->num) (m :num)) (n :num)))
                    (d :num)))))
                (((GABS :((num#num->num)->bool)->num#num->num)
                  (\(f :num#num->num).
                   (((!) :(num->bool)->bool)
                    (\(a :num).
                     (((!) :(num->bool)->bool)
                      (\(b :num).
                       (((GEQ :num->num->bool)
                         ((f :num#num->num)
                          ((((,) :num->num->num#num) (a :num))
                           (b :num))))
                        ((((*) :num->num->num) (a :num)) (b :num)))))))))
                 (x :num#num))))
              (((GABS :((num#num->real)->bool)->num#num->real)
                (\(f' :num#num->real).
                 (((!) :(num->bool)->bool)
                  (\(x :num).
                   (((!) :(num->bool)->bool)
                    (\(j :num).
                     (((GEQ :real->real->bool)
                       ((f' :num#num->real)
                        ((((,) :num->num->num#num) (x :num)) (j :num))))
                      (((real_mul :real->real->real)
                        (((real_mul :real->real->real)
                          ((f :num->real) (x :num)))
                         ((g :num->real)
                          ((((DIV) :num->num->num) (n :num)) (x :num)))))
                       (((real_mul :real->real->real)
                         ((f :num->real) (j :num)))
                        ((g :num->real)
                         ((((DIV) :num->num->num) (m :num)) (j :num))))))))))))
               (x :num#num)))))))) [75]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXISTS_UNIQUE_DEF])),6,5,4,3,11,10,9,74;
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
                    (\(d :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       (((num_divides :num->num->bool) (d :num))
                        ((((*) :num->num->num) (m :num)) (n :num))))
                      (d :num))))))))
               (((?!) :(num#num->bool)->bool)
                (\(x :num#num).
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num#num->(num#num->bool)->bool)
                     (x :num#num))
                    ((GSPEC :(num#num->bool)->num#num->bool)
                     (\(v :num#num).
                      (((?) :(num->bool)->bool)
                       (\(x :num).
                        (((?) :(num->bool)->bool)
                         (\(j :num).
                          ((((SETSPEC :num#num->bool->num#num->bool)
                             (v :num#num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (x :num))
                               ((GSPEC :(num->bool)->num->bool)
                                (\(v :num).
                                 (((?) :(num->bool)->bool)
                                  (\(d :num).
                                   ((((SETSPEC :num->bool->num->bool)
                                      (v :num))
                                     (((num_divides :num->num->bool)
                                       (d :num)) (n :num))) (d :num))))))))
                             ((((IN) :num->(num->bool)->bool) (j :num))
                              ((GSPEC :(num->bool)->num->bool)
                               (\(v :num).
                                (((?) :(num->bool)->bool)
                                 (\(d :num).
                                  ((((SETSPEC :num->bool->num->bool)
                                     (v :num))
                                    (((num_divides :num->num->bool)
                                      (d :num)) (m :num))) (d :num)))))))))
                           ((((,) :num->num->num#num) (x :num))
                            (j :num)))))))))))
                  ((((=) :num->num->bool)
                    ((h :num#num->num) (x :num#num))) (y :num)))))))))
           (((!) :(num#num->bool)->bool)
            (\(x :num#num).
             ((((==>) :bool->bool->bool)
               ((((IN) :num#num->(num#num->bool)->bool) (x :num#num))
                ((GSPEC :(num#num->bool)->num#num->bool)
                 (\(v :num#num).
                  (((?) :(num->bool)->bool)
                   (\(x :num).
                    (((?) :(num->bool)->bool)
                     (\(j :num).
                      ((((SETSPEC :num#num->bool->num#num->bool)
                         (v :num#num))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (x :num))
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(d :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 (((num_divides :num->num->bool)
                                   (d :num)) (n :num))) (d :num))))))))
                         ((((IN) :num->(num->bool)->bool) (j :num))
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(d :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                (((num_divides :num->num->bool)
                                  (d :num)) (m :num))) (d :num)))))))))
                       ((((,) :num->num->num#num) (x :num)) (j :num)))))))))))
              ((((/\) :bool->bool->bool)
                ((((IN) :num->(num->bool)->bool)
                  ((h :num#num->num) (x :num#num)))
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(d :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       (((num_divides :num->num->bool) (d :num))
                        ((((*) :num->num->num) (m :num)) (n :num))))
                      (d :num))))))))
               ((((=) :real->real->bool)
                 ((\(d :num).
                   (((real_mul :real->real->real)
                     ((f :num->real) (d :num)))
                    ((g :num->real)
                     ((((DIV) :num->num->num)
                       ((((*) :num->num->num) (m :num)) (n :num)))
                      (d :num))))) ((h :num#num->num) (x :num#num))))
                (((GABS :((num#num->real)->bool)->num#num->real)
                  (\(f' :num#num->real).
                   (((!) :(num->bool)->bool)
                    (\(x :num).
                     (((!) :(num->bool)->bool)
                      (\(j :num).
                       (((GEQ :real->real->bool)
                         ((f' :num#num->real)
                          ((((,) :num->num->num#num) (x :num))
                           (j :num))))
                        (((real_mul :real->real->real)
                          (((real_mul :real->real->real)
                            ((f :num->real) (x :num)))
                           ((g :num->real)
                            ((((DIV) :num->num->num) (n :num))
                             (x :num)))))
                         (((real_mul :real->real->real)
                           ((f :num->real) (j :num)))
                          ((g :num->real)
                           ((((DIV) :num->num->num) (m :num)) (j :num))))))))))))
                 (x :num#num)))))))))) [76]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\(a:num,b). a * b"))),6,5,4,3,11,10,9,75;
        (sum:(num#num->bool)->(num#num->real)->real)
        {(x:num),(j:num) | (x:num) IN
                           {(d:num) | (num_divides:num->num->bool)
                                      (d:num)
                                      (n:num)} /\
                           (j:num) IN
                           {(d:num) | (num_divides:num->num->bool)
                                      (d:num)
                                      (m:num)}}
        (\((x:num),(j:num)).
             (real_mul:real->real->real)
             ((real_mul:real->real->real) ((f:num->real) (x:num))
             ((g:num->real) ((n:num) DIV (x:num))))
             ((real_mul:real->real->real) ((f:num->real) (j:num))
             ((g:num->real) ((m:num) DIV (j:num))))) =
        (sum:(num->bool)->(num->real)->real)
        {(d:num) | (num_divides:num->num->bool) (d:num)
                   ((m:num) * (n:num))}
        (\(d:num).
             (real_mul:real->real->real) ((f:num->real) (d:num))
             ((g:num->real) (((m:num) * (n:num)) DIV (d:num)))) [77]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUM_EQ_GENERAL),6,5,4,3,11,10,9,76;
        (sum:(num->bool)->(num->real)->real)
        {(d:num) | (num_divides:num->num->bool) (d:num)
                   ((m:num) * (n:num))}
        (\(d:num).
             (real_mul:real->real->real) ((f:num->real) (d:num))
             ((g:num->real) (((m:num) * (n:num)) DIV (d:num)))) =
        (sum:(num#num->bool)->(num#num->real)->real)
        {(x:num),(j:num) | (x:num) IN
                           {(d:num) | (num_divides:num->num->bool)
                                      (d:num)
                                      (n:num)} /\
                           (j:num) IN
                           {(d:num) | (num_divides:num->num->bool)
                                      (d:num)
                                      (m:num)}}
        (\((x:num),(j:num)).
             (real_mul:real->real->real)
             ((real_mul:real->real->real) ((f:num->real) (x:num))
             ((g:num->real) ((n:num) DIV (x:num))))
             ((real_mul:real->real->real) ((f:num->real) (j:num))
             ((g:num->real) ((m:num) DIV (j:num))))) [78]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),6,5,4,3,11,10,9,77;
        (sum:(num->bool)->(num->real)->real)
        {(d:num) | (num_divides:num->num->bool) (d:num)
                   ((m:num) * (n:num))}
        (\(d:num).
             (real_mul:real->real->real) ((f:num->real) (d:num))
             ((g:num->real) (((m:num) * (n:num)) DIV (d:num)))) =
        (sum:(num->bool)->(num->real)->real)
        {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
        (\(x:num).
             (real_mul:real->real->real)
             ((real_mul:real->real->real) ((f:num->real) (x:num))
             ((g:num->real) ((n:num) DIV (x:num))))
             ((sum:(num->bool)->(num->real)->real)
              {(d:num) | (num_divides:num->num->bool) (d:num) (m:num)}
             (\(d:num).
                  (real_mul:real->real->real) ((f:num->real) (d:num))
                  ((g:num->real) ((m:num) DIV (d:num)))))) [79]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM SUM_LMUL; SUM_SUM_PRODUCT; FINITE_DIVISORS]),6,5,4,3,11,10,9,78;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV ONCE_DEPTH_CONV) [REAL_MUL_SYM]),6,5,4,3,11,10,9,79;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,8;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [DIVIDES_ONE; DIV_1; SING_GSPEC; SUM_SING; REAL_MUL_LID]),6,5,4,3,7;
  ((f:num->real) 1 = (real_of_num:num->real)1 /\
   (!(m:num) (n:num).
        (num_coprime:num#num->bool) ((m:num),(n:num))
        ==> (f:num->real) ((m:num) * (n:num)) =
            (real_mul:real->real->real) ((f:num->real) (m:num))
            ((f:num->real) (n:num)))) /\
  (g:num->real) 1 = (real_of_num:num->real)1 /\
  (!(m:num) (n:num).
       (num_coprime:num#num->bool) ((m:num),(n:num))
       ==> (g:num->real) ((m:num) * (n:num)) =
           (real_mul:real->real->real) ((g:num->real) (m:num))
           ((g:num->real) (n:num)))
  ==> (sum:(num->bool)->(num->real)->real)
      {(d:num) | (num_divides:num->num->bool) (d:num) 1}
      (\(d:num).
           (real_mul:real->real->real) ((f:num->real) (d:num))
           ((g:num->real) (1 DIV (d:num)))) =
      (real_of_num:num->real)1 /\
      (!(m:num) (n:num).
           ~((m:num) = 0) /\
           ~((n:num) = 0) /\
           (num_coprime:num#num->bool) ((m:num),(n:num))
           ==> (sum:(num->bool)->(num->real)->real)
               {(d:num) | (num_divides:num->num->bool) (d:num)
                          ((m:num) * (n:num))}
               (\(d:num).
                    (real_mul:real->real->real) ((f:num->real) (d:num))
                    ((g:num->real) (((m:num) * (n:num)) DIV (d:num)))) =
               (sum:(num->bool)->(num->real)->real)
               {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
               (\(x:num).
                    (real_mul:real->real->real)
                    ((sum:(num->bool)->(num->real)->real)
                     {(d:num) | (num_divides:num->num->bool) (d:num)
                                (m:num)}
                    (\(d:num).
                         (real_mul:real->real->real)
                         ((f:num->real) (d:num))
                         ((g:num->real) ((m:num) DIV (d:num)))))
                    ((real_mul:real->real->real)
                     ((f:num->real) (x:num))
                    ((g:num->real) ((n:num) DIV (x:num)))))) [80]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
  ((f:num->real) 1 = (real_of_num:num->real)1 /\
   (!(m:num) (n:num).
        (num_coprime:num#num->bool) ((m:num),(n:num))
        ==> (f:num->real) ((m:num) * (n:num)) =
            (real_mul:real->real->real) ((f:num->real) (m:num))
            ((f:num->real) (n:num)))) /\
  (g:num->real) 1 = (real_of_num:num->real)1 /\
  (!(m:num) (n:num).
       (num_coprime:num#num->bool) ((m:num),(n:num))
       ==> (g:num->real) ((m:num) * (n:num)) =
           (real_mul:real->real->real) ((g:num->real) (m:num))
           ((g:num->real) (n:num)))
  ==> (real_multiplicative:(num->real)->bool)
      (\(n:num).
           (sum:(num->bool)->(num->real)->real)
           {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
           (\(d:num).
                (real_mul:real->real->real) ((f:num->real) (d:num))
                ((g:num->real) ((n:num) DIV (d:num))))) [81]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_MULTIPLICATIVE; GSYM SUM_LMUL]),80;
qed
  by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) LAND_CONV BINOP_CONV) [real_multiplicative]),81;
|miz}));;

let REAL_MULTIPLICATIVE_DIVISORSUM = Miz3_inline.prove
 (`!f. real_multiplicative f
       ==> real_multiplicative (\n. sum {d | d divides n} f)`,
  ("@binding:Library/multiplicative.ml:314:4:REAL_MULTIPLICATIVE_DIVISORSUM:0", {miz|!(f:num->real).
    (real_multiplicative:(num->real)->bool) (f:num->real)
    ==> (real_multiplicative:(num->real)->bool)
        (\(n:num).
             (sum:(num->bool)->(num->real)->real)
             {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
             (f:num->real)) [1]
proof
  let f be num->real;
  assume (real_multiplicative:(num->real)->bool) (f:num->real) [2];
  ((((==>) :bool->bool->bool)
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        ((real_multiplicative :(num->real)->bool) (f :num->real)))
       ((real_multiplicative :(num->real)->bool)
        (\(n :num).
         ((real_of_num :num->real)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
     ((real_multiplicative :(num->real)->bool)
      (\(n :num).
       (((sum :(num->bool)->(num->real)->real)
         ((GSPEC :(num->bool)->num->bool)
          (\(v :num).
           (((?) :(num->bool)->bool)
            (\(d :num).
             ((((SETSPEC :num->bool->num->bool) (v :num))
               (((num_divides :num->num->bool) (d :num)) (n :num)))
              (d :num)))))))
        (\(d :num).
         (((real_mul :real->real->real) ((f :num->real) (d :num)))
          ((\(n :num).
            ((real_of_num :num->real)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
           ((((DIV) :num->num->num) (n :num)) (d :num))))))))))
   ((real_multiplicative :(num->real)->bool)
    (\(n :num).
     (((sum :(num->bool)->(num->real)->real)
       ((GSPEC :(num->bool)->num->bool)
        (\(v :num).
         (((?) :(num->bool)->bool)
          (\(d :num).
           ((((SETSPEC :num->bool->num->bool) (v :num))
             (((num_divides :num->num->bool) (d :num)) (n :num)))
            (d :num))))))) (f :num->real))))) [3]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [REAL_MUL_RID; REAL_MULTIPLICATIVE_CONST; ETA_AX])),2;
qed by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (ISPECL [parse_term "f:num->real"; parse_term "(\\n. &1):num->real"]
     REAL_MULTIPLICATIVE_CONVOLUTION)),2,3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The Mobius function (into the reals).                                     *)
(* ------------------------------------------------------------------------- *)

prioritize_real();;

let mobius = new_definition
 `mobius(n) = if squarefree n then --(&1) pow CARD {p | prime p /\ p divides n}
              else &0:real`;;

let MOBIUS_ALT = Miz3_inline.prove
 (`!n. mobius(n) = if ?p. prime p /\ (p EXP 2) divides n then &0
                   else --(&1) pow CARD {p | prime p /\ p divides n}`,
  ("@binding:Library/multiplicative.ml:332:4:MOBIUS_ALT:0", {miz|!(n:num).
    (mobius:num->real) (n:num) =
    (if ?(p:num).
            (prime:num->bool) (p:num) /\
            (num_divides:num->num->bool) ((p:num) EXP 2) (n:num)
     then (real_of_num:num->real)0
     else (real_pow:real->num->real)
          ((real_neg:real->real) ((real_of_num:num->real)1))
          ((CARD:(num->bool)->num)
          {(p:num) | (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n:num)})) [1]
proof
  !(n:num).
      (mobius:num->real) (n:num) =
      (if !(p:num).
              (prime:num->bool) (p:num)
              ==> ~(num_divides:num->num->bool) ((p:num) EXP 2) (n:num)
       then (real_pow:real->num->real)
            ((real_neg:real->real) ((real_of_num:num->real)1))
            ((CARD:(num->bool)->num)
            {(p:num) | (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (n:num)})
       else (real_of_num:num->real)0) [2]
    by REWRITE_TAC [GSYM SQUAREFREE_PRIME; GSYM mobius];
  !(n:num).
      (mobius:num->real) (n:num) =
      (if ~(?(p:num).
                (prime:num->bool) (p:num) /\
                (num_divides:num->num->bool) ((p:num) EXP 2) (n:num))
       then (real_pow:real->num->real)
            ((real_neg:real->real) ((real_of_num:num->real)1))
            ((CARD:(num->bool)->num)
            {(p:num) | (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (n:num)})
       else (real_of_num:num->real)0) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MESON [] (parse_term "~(?x. P x /\\ Q x) <=> !x. P x ==> ~Q x")]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM COND_SWAP]),3;
|miz}));;

let MOBIUS_0 = Miz3_inline.prove
 (`mobius 0 = &0`,
  ("@binding:Library/multiplicative.ml:339:4:MOBIUS_0:0", {miz|(mobius:num->real) 0 = (real_of_num:num->real)0 [1] by REWRITE_TAC [mobius; SQUAREFREE_0];
|miz}));;

let MOBIUS_1 = Miz3_inline.prove
 (`mobius 1 = &1`,
  ("@binding:Library/multiplicative.ml:343:4:MOBIUS_1:0", {miz|(mobius:num->real) 1 = (real_of_num:num->real)1 [1]
proof
  {(p:num) | (prime:num->bool) (p:num) /\ (p:num) = 1} = {} [2]
    by SET_TAC [PRIME_1];
  (real_pow:real->num->real)
  ((real_neg:real->real) ((real_of_num:num->real)1))
  ((CARD:(num->bool)->num)
  {(p:num) | (prime:num->bool) (p:num) /\ (p:num) = 1}) =
  (real_of_num:num->real)1 [3] by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term "{p | prime p /\\ p = 1} = {}")
  (fun th -> SIMP_TAC [th; CARD_CLAUSES; real_pow])),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [mobius; SQUAREFREE_1; DIVIDES_ONE]),3;
|miz}));;

let REAL_ABS_MOBIUS = Miz3_inline.prove
 (`!n. abs(mobius n) <= &1`,
  ("@binding:Library/multiplicative.ml:349:4:REAL_ABS_MOBIUS:0", {miz|!(n:num).
    (real_le:real->real->bool)
    ((real_abs:real->real) ((mobius:num->real) (n:num)))
    ((real_of_num:num->real)1) [1]
proof
  let n be num;
  (squarefree:num->bool) (n:num)
  ==> (real_le:real->real->bool)
      ((real_abs:real->real)
      ((real_pow:real->num->real)
       ((real_neg:real->real) ((real_of_num:num->real)1))
      ((CARD:(num->bool)->num)
      {(p:num) | (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) (p:num) (n:num)})))
      ((real_of_num:num->real)1) [2]
  proof
    assume (squarefree:num->bool) (n:num) [3];
    (real_le:real->real->bool) ((real_of_num:num->real)1)
    ((real_of_num:num->real)1) [4]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC REAL_RAT_REDUCE_CONV),3;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_ABS_POW; REAL_ABS_NEG; REAL_POW_ONE; REAL_ABS_NUM]),3,4;
  ~(squarefree:num->bool) (n:num)
  ==> (real_le:real->real->bool)
      ((real_abs:real->real) ((real_of_num:num->real)0))
      ((real_of_num:num->real)1) [5]
  proof
    assume ~(squarefree:num->bool) (n:num) [6];
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_of_num:num->real)1) [7]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC REAL_RAT_REDUCE_CONV),6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_ABS_POW; REAL_ABS_NEG; REAL_POW_ONE; REAL_ABS_NUM]),6,7;
  (real_le:real->real->bool)
  ((real_abs:real->real)
  (if (squarefree:num->bool) (n:num)
   then (real_pow:real->num->real)
        ((real_neg:real->real) ((real_of_num:num->real)1))
        ((CARD:(num->bool)->num)
        {(p:num) | (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (n:num)})
   else (real_of_num:num->real)0))
  ((real_of_num:num->real)1) [8]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [mobius]),8;
|miz}));;

let MOBIUS_MULT = Miz3_inline.prove
 (`!a b. coprime(a,b) ==> mobius(a * b) = mobius a * mobius b`,
  ("@binding:Library/multiplicative.ml:355:4:MOBIUS_MULT:0", {miz|!(a:num) (b:num).
    (num_coprime:num#num->bool) ((a:num),(b:num))
    ==> (mobius:num->real) ((a:num) * (b:num)) =
        (real_mul:real->real->real) ((mobius:num->real) (a:num))
        ((mobius:num->real) (b:num)) [1]
proof
  let a b be num;
  assume (num_coprime:num#num->bool) ((a:num),(b:num)) [2];
  (squarefree:num->bool) (b:num)
  ==> (squarefree:num->bool) (a:num)
  ==> (if (num_coprime:num#num->bool) ((a:num),(b:num)) /\
          (squarefree:num->bool) (a:num) /\
          (squarefree:num->bool) (b:num)
       then (real_pow:real->num->real)
            ((real_neg:real->real) ((real_of_num:num->real)1))
            ((CARD:(num->bool)->num)
            {(p:num) | (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num)
                       ((a:num) * (b:num))})
       else (real_of_num:num->real)0) =
      (real_mul:real->real->real)
      (if (squarefree:num->bool) (a:num)
       then (real_pow:real->num->real)
            ((real_neg:real->real) ((real_of_num:num->real)1))
            ((CARD:(num->bool)->num)
            {(p:num) | (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (a:num)})
       else (real_of_num:num->real)0)
      (if (squarefree:num->bool) (b:num)
       then (real_pow:real->num->real)
            ((real_neg:real->real) ((real_of_num:num->real)1))
            ((CARD:(num->bool)->num)
            {(p:num) | (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (b:num)})
       else (real_of_num:num->real)0) [3]
  proof
    assume (squarefree:num->bool) (b:num) [4];
    assume (squarefree:num->bool) (a:num) [5];
    (a:num) = 0
    ==> (CARD:(num->bool)->num)
        {(p:num) | (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num)
                   ((a:num) * (b:num))} =
        (CARD:(num->bool)->num)
        {(p:num) | (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (a:num)} +
        (CARD:(num->bool)->num)
        {(p:num) | (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (b:num)} [6]
    proof
      assume (a:num) = 0 [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [SQUAREFREE_0]),2,5,4,7;
    ~((a:num) = 0)
    ==> (CARD:(num->bool)->num)
        {(p:num) | (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num)
                   ((a:num) * (b:num))} =
        (CARD:(num->bool)->num)
        {(p:num) | (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (a:num)} +
        (CARD:(num->bool)->num)
        {(p:num) | (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (b:num)} [8]
    proof
      assume ~((a:num) = 0) [9];
      (b:num) = 0
      ==> (CARD:(num->bool)->num)
          {(p:num) | (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num)
                     ((a:num) * (b:num))} =
          (CARD:(num->bool)->num)
          {(p:num) | (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (a:num)} +
          (CARD:(num->bool)->num)
          {(p:num) | (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (b:num)} [10]
      proof
        assume (b:num) = 0 [11];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [SQUAREFREE_0]),2,5,4,9,11;
      ~((b:num) = 0)
      ==> (CARD:(num->bool)->num)
          {(p:num) | (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num)
                     ((a:num) * (b:num))} =
          (CARD:(num->bool)->num)
          {(p:num) | (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (a:num)} +
          (CARD:(num->bool)->num)
          {(p:num) | (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (b:num)} [12]
      proof
        assume ~((b:num) = 0) [13];
        (!(p:num).
             ~((prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (a:num) /\
               (num_divides:num->num->bool) (p:num) (b:num)))
        ==> {(p:num) | (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (a:num)} INTER
            {(p:num) | (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (b:num)} =
            {} [14]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (SET_TAC []),5,4,9,13;
        {(p:num) | (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (a:num)} INTER
        {(p:num) | (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (b:num)} =
        {} [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (MATCH_MP COPRIME_PRIME))),2,5,4,9,13,14;
        (!(p:num) (a:num) (b:num).
             (prime:num->bool) (p:num)
             ==> (num_divides:num->num->bool) (p:num)
                 ((a:num) * (b:num)) =
                 ((num_divides:num->num->bool) (p:num) (a:num) \/
                  (num_divides:num->num->bool) (p:num) (b:num)))
        ==> {(p:num) | (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (a:num)} UNION
            {(p:num) | (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (b:num)} =
            {(p:num) | (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num)
                       ((a:num) * (b:num))} [16]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM SET_TAC []),2,5,4,9,13;
        {(p:num) | (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (a:num)} UNION
        {(p:num) | (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (b:num)} =
        {(p:num) | (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num)
                   ((a:num) * (b:num))} [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC PRIME_DIVPROD_EQ),2,5,4,9,13,16;
        ((((/\) :bool->bool->bool)
          ((((=) :(num->bool)->(num->bool)->bool)
            ((((INTER) :(num->bool)->(num->bool)->num->bool)
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(p :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((((/\) :bool->bool->bool)
                      ((prime :num->bool) (p :num)))
                     (((num_divides :num->num->bool) (p :num))
                      (a :num)))) (p :num)))))))
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(p :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((/\) :bool->bool->bool)
                     ((prime :num->bool) (p :num)))
                    (((num_divides :num->num->bool) (p :num)) (b :num))))
                  (p :num)))))))) (EMPTY :num->bool)))
         ((((=) :(num->bool)->(num->bool)->bool)
           ((((UNION) :(num->bool)->(num->bool)->num->bool)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(p :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((/\) :bool->bool->bool)
                     ((prime :num->bool) (p :num)))
                    (((num_divides :num->num->bool) (p :num)) (a :num))))
                  (p :num)))))))
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(p :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((((/\) :bool->bool->bool)
                    ((prime :num->bool) (p :num)))
                   (((num_divides :num->num->bool) (p :num)) (b :num))))
                 (p :num))))))))
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(p :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((((/\) :bool->bool->bool)
                  ((prime :num->bool) (p :num)))
                 (((num_divides :num->num->bool) (p :num))
                  ((((*) :num->num->num) (a :num)) (b :num)))))
               (p :num)))))))) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),2,5,4,9,13,15,17;
        ((((/\) :bool->bool->bool)
          ((FINITE :(num->bool)->bool)
           ((GSPEC :(num->bool)->num->bool)
            (\(v :num).
             (((?) :(num->bool)->bool)
              (\(p :num).
               ((((SETSPEC :num->bool->num->bool) (v :num))
                 ((((/\) :bool->bool->bool)
                   ((prime :num->bool) (p :num)))
                  (((num_divides :num->num->bool) (p :num))
                   ((((*) :num->num->num) (a :num)) (b :num)))))
                (p :num))))))))
         ((((/\) :bool->bool->bool)
           ((((=) :(num->bool)->(num->bool)->bool)
             ((((INTER) :(num->bool)->(num->bool)->num->bool)
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(p :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     ((((/\) :bool->bool->bool)
                       ((prime :num->bool) (p :num)))
                      (((num_divides :num->num->bool) (p :num))
                       (a :num)))) (p :num)))))))
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(p :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((((/\) :bool->bool->bool)
                      ((prime :num->bool) (p :num)))
                     (((num_divides :num->num->bool) (p :num))
                      (b :num)))) (p :num)))))))) (EMPTY :num->bool)))
          ((((=) :(num->bool)->(num->bool)->bool)
            ((((UNION) :(num->bool)->(num->bool)->num->bool)
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(p :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((((/\) :bool->bool->bool)
                      ((prime :num->bool) (p :num)))
                     (((num_divides :num->num->bool) (p :num))
                      (a :num)))) (p :num)))))))
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(p :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((/\) :bool->bool->bool)
                     ((prime :num->bool) (p :num)))
                    (((num_divides :num->num->bool) (p :num)) (b :num))))
                  (p :num))))))))
           ((GSPEC :(num->bool)->num->bool)
            (\(v :num).
             (((?) :(num->bool)->bool)
              (\(p :num).
               ((((SETSPEC :num->bool->num->bool) (v :num))
                 ((((/\) :bool->bool->bool)
                   ((prime :num->bool) (p :num)))
                  (((num_divides :num->num->bool) (p :num))
                   ((((*) :num->num->num) (a :num)) (b :num)))))
                (p :num))))))))) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_SPECIAL_DIVISORS; MULT_EQ_0]),2,5,4,9,13,18;
        (CARD:(num->bool)->num)
        {(p:num) | (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (a:num)} +
        (CARD:(num->bool)->num)
        {(p:num) | (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (b:num)} =
        (CARD:(num->bool)->num)
        {(p:num) | (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num)
                   ((a:num) * (b:num))} [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_UNION_EQ),2,5,4,9,13,19;
        (CARD:(num->bool)->num)
        {(p:num) | (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num)
                   ((a:num) * (b:num))} =
        (CARD:(num->bool)->num)
        {(p:num) | (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (a:num)} +
        (CARD:(num->bool)->num)
        {(p:num) | (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (b:num)} [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),2,5,4,9,13,20;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC),2,5,4,9,13,21;
      (CARD:(num->bool)->num)
      {(p:num) | (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) (p:num)
                 ((a:num) * (b:num))} =
      (CARD:(num->bool)->num)
      {(p:num) | (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) (p:num) (a:num)} +
      (CARD:(num->bool)->num)
      {(p:num) | (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) (p:num) (b:num)} [22]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "b = 0")),2,5,4,9,10,12;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ALL_TAC),2,5,4,9,22;
    (CARD:(num->bool)->num)
    {(p:num) | (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) ((a:num) * (b:num))} =
    (CARD:(num->bool)->num)
    {(p:num) | (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (a:num)} +
    (CARD:(num->bool)->num)
    {(p:num) | (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (b:num)} [23]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "a = 0")),2,5,4,6,8;
    (real_pow:real->num->real)
    ((real_neg:real->real) ((real_of_num:num->real)1))
    ((CARD:(num->bool)->num)
    {(p:num) | (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) ((a:num) * (b:num))}) =
    (real_pow:real->num->real)
    ((real_neg:real->real) ((real_of_num:num->real)1))
    ((CARD:(num->bool)->num)
     {(p:num) | (prime:num->bool) (p:num) /\
                (num_divides:num->num->bool) (p:num) (a:num)} +
     (CARD:(num->bool)->num)
     {(p:num) | (prime:num->bool) (p:num) /\
                (num_divides:num->num->bool) (p:num) (b:num)}) [24]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),2,5,4,23;
    (real_pow:real->num->real)
    ((real_neg:real->real) ((real_of_num:num->real)1))
    ((CARD:(num->bool)->num)
    {(p:num) | (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) ((a:num) * (b:num))}) =
    (real_mul:real->real->real)
    ((real_pow:real->num->real)
     ((real_neg:real->real) ((real_of_num:num->real)1))
    ((CARD:(num->bool)->num)
    {(p:num) | (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (a:num)}))
    ((real_pow:real->num->real)
     ((real_neg:real->real) ((real_of_num:num->real)1))
    ((CARD:(num->bool)->num)
    {(p:num) | (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (b:num)})) [25]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_POW_ADD]),2,5,4,24;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_MUL_LZERO; REAL_MUL_RZERO]),2,5,4,25;
  ~(squarefree:num->bool) (b:num)
  ==> (squarefree:num->bool) (a:num)
  ==> (if (num_coprime:num#num->bool) ((a:num),(b:num)) /\
          (squarefree:num->bool) (a:num) /\
          (squarefree:num->bool) (b:num)
       then (real_pow:real->num->real)
            ((real_neg:real->real) ((real_of_num:num->real)1))
            ((CARD:(num->bool)->num)
            {(p:num) | (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num)
                       ((a:num) * (b:num))})
       else (real_of_num:num->real)0) =
      (real_mul:real->real->real)
      (if (squarefree:num->bool) (a:num)
       then (real_pow:real->num->real)
            ((real_neg:real->real) ((real_of_num:num->real)1))
            ((CARD:(num->bool)->num)
            {(p:num) | (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (a:num)})
       else (real_of_num:num->real)0)
      (if (squarefree:num->bool) (b:num)
       then (real_pow:real->num->real)
            ((real_neg:real->real) ((real_of_num:num->real)1))
            ((CARD:(num->bool)->num)
            {(p:num) | (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (b:num)})
       else (real_of_num:num->real)0) [26]
  proof
    assume ~(squarefree:num->bool) (b:num) [27];
    assume (squarefree:num->bool) (a:num) [28];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [REAL_MUL_LZERO; REAL_MUL_RZERO]),2,28,27;
  (squarefree:num->bool) (b:num)
  ==> ~(squarefree:num->bool) (a:num)
  ==> (if (num_coprime:num#num->bool) ((a:num),(b:num)) /\
          (squarefree:num->bool) (a:num) /\
          (squarefree:num->bool) (b:num)
       then (real_pow:real->num->real)
            ((real_neg:real->real) ((real_of_num:num->real)1))
            ((CARD:(num->bool)->num)
            {(p:num) | (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num)
                       ((a:num) * (b:num))})
       else (real_of_num:num->real)0) =
      (real_mul:real->real->real)
      (if (squarefree:num->bool) (a:num)
       then (real_pow:real->num->real)
            ((real_neg:real->real) ((real_of_num:num->real)1))
            ((CARD:(num->bool)->num)
            {(p:num) | (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (a:num)})
       else (real_of_num:num->real)0)
      (if (squarefree:num->bool) (b:num)
       then (real_pow:real->num->real)
            ((real_neg:real->real) ((real_of_num:num->real)1))
            ((CARD:(num->bool)->num)
            {(p:num) | (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (b:num)})
       else (real_of_num:num->real)0) [29]
  proof
    assume (squarefree:num->bool) (b:num) [30];
    assume ~(squarefree:num->bool) (a:num) [31];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [REAL_MUL_LZERO; REAL_MUL_RZERO]),2,31,30;
  ~(squarefree:num->bool) (b:num)
  ==> ~(squarefree:num->bool) (a:num)
  ==> (if (num_coprime:num#num->bool) ((a:num),(b:num)) /\
          (squarefree:num->bool) (a:num) /\
          (squarefree:num->bool) (b:num)
       then (real_pow:real->num->real)
            ((real_neg:real->real) ((real_of_num:num->real)1))
            ((CARD:(num->bool)->num)
            {(p:num) | (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num)
                       ((a:num) * (b:num))})
       else (real_of_num:num->real)0) =
      (real_mul:real->real->real)
      (if (squarefree:num->bool) (a:num)
       then (real_pow:real->num->real)
            ((real_neg:real->real) ((real_of_num:num->real)1))
            ((CARD:(num->bool)->num)
            {(p:num) | (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (a:num)})
       else (real_of_num:num->real)0)
      (if (squarefree:num->bool) (b:num)
       then (real_pow:real->num->real)
            ((real_neg:real->real) ((real_of_num:num->real)1))
            ((CARD:(num->bool)->num)
            {(p:num) | (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (b:num)})
       else (real_of_num:num->real)0) [32]
  proof
    assume ~(squarefree:num->bool) (b:num) [33];
    assume ~(squarefree:num->bool) (a:num) [34];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [REAL_MUL_LZERO; REAL_MUL_RZERO]),2,34,33;
  (if (num_coprime:num#num->bool) ((a:num),(b:num)) /\
      (squarefree:num->bool) (a:num) /\
      (squarefree:num->bool) (b:num)
   then (real_pow:real->num->real)
        ((real_neg:real->real) ((real_of_num:num->real)1))
        ((CARD:(num->bool)->num)
        {(p:num) | (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num)
                   ((a:num) * (b:num))})
   else (real_of_num:num->real)0) =
  (real_mul:real->real->real)
  (if (squarefree:num->bool) (a:num)
   then (real_pow:real->num->real)
        ((real_neg:real->real) ((real_of_num:num->real)1))
        ((CARD:(num->bool)->num)
        {(p:num) | (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (a:num)})
   else (real_of_num:num->real)0)
  (if (squarefree:num->bool) (b:num)
   then (real_pow:real->num->real)
        ((real_neg:real->real) ((real_of_num:num->real)1))
        ((CARD:(num->bool)->num)
        {(p:num) | (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (b:num)})
   else (real_of_num:num->real)0) [35] by MIZ3_HOL_BRANCHES [""] 4 (MAP_EVERY ASM_CASES_TAC
  [parse_term "squarefree a"; parse_term "squarefree b"]),2,3,26,29,32;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [mobius; SQUAREFREE_MUL]),2,35;
|miz}));;

let REAL_MULTIPLICATIVE_MOBIUS = Miz3_inline.prove
 (`real_multiplicative mobius`,
  ("@binding:Library/multiplicative.ml:368:4:REAL_MULTIPLICATIVE_MOBIUS:0", {miz|(real_multiplicative:(num->real)->bool) (mobius:num->real) [1] by SIMP_TAC [real_multiplicative; MOBIUS_1; MOBIUS_MULT];
|miz}));;

let MOBIUS_PRIME = Miz3_inline.prove
 (`!p. prime p ==> mobius(p) = -- &1`,
  ("@binding:Library/multiplicative.ml:372:4:MOBIUS_PRIME:0", {miz|!(p:num).
    (prime:num->bool) (p:num)
    ==> (mobius:num->real) (p:num) =
        (real_neg:real->real) ((real_of_num:num->real)1) [1]
proof
  let p be num;
  assume (prime:num->bool) (p:num) [2];
  {(q:num) | (prime:num->bool) (q:num) /\
             (num_divides:num->num->bool) (q:num) (p:num)} =
  {(p:num)} [3]
    by MIZ3_HOL_CONTEXT [""] (ASM SET_TAC [DIVIDES_PRIME_PRIME]),2;
  (real_pow:real->num->real)
  ((real_neg:real->real) ((real_of_num:num->real)1))
  1 =
  (real_neg:real->real) ((real_of_num:num->real)1) [4]
    by MIZ3_HOL_CONTEXT [""] (CONV_TAC REAL_RAT_REDUCE_CONV),2;
  (real_pow:real->num->real)
  ((real_neg:real->real) ((real_of_num:num->real)1))
  ((CARD:(num->bool)->num) {(p:num)}) =
  (real_neg:real->real) ((real_of_num:num->real)1) [5]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [CARD_SING]),2,4;
  (real_pow:real->num->real)
  ((real_neg:real->real) ((real_of_num:num->real)1))
  ((CARD:(num->bool)->num)
  {(p':num) | (prime:num->bool) (p':num) /\
              (num_divides:num->num->bool) (p':num) (p:num)}) =
  (real_neg:real->real) ((real_of_num:num->real)1) [6]
    by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "{q | prime q /\\ q divides p} = {p}") SUBST1_TAC),2,3,5;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [mobius; PRIME_IMP_SQUAREFREE]),2,6;
|miz}));;

let MOBIUS_PRIMEPOW = Miz3_inline.prove
 (`!p k. prime p ==> mobius(p EXP k) = if k = 0 then &1
                                       else if k = 1 then -- &1
                                       else &0`,
  ("@binding:Library/multiplicative.ml:379:4:MOBIUS_PRIMEPOW:0", {miz|!(p:num) (k:num).
    (prime:num->bool) (p:num)
    ==> (mobius:num->real) ((p:num) EXP (k:num)) =
        (if (k:num) = 0
         then (real_of_num:num->real)1
         else if (k:num) = 1
              then (real_neg:real->real) ((real_of_num:num->real)1)
              else (real_of_num:num->real)0) [1]
proof
  let p k be num;
  assume (prime:num->bool) (p:num) [2];
  (k:num) = 0
  ==> (mobius:num->real) ((p:num) EXP (k:num)) =
      (real_of_num:num->real)1 [3]
  proof
    assume (k:num) = 0 [4];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [MOBIUS_1; EXP]),2,4;
  ~((k:num) = 0)
  ==> (mobius:num->real) ((p:num) EXP (k:num)) =
      (if (k:num) = 1
       then (real_neg:real->real) ((real_of_num:num->real)1)
       else (real_of_num:num->real)0) [5]
  proof
    assume ~((k:num) = 0) [6];
    (k:num) = 1
    ==> (mobius:num->real) ((p:num) EXP (k:num)) =
        (real_neg:real->real) ((real_of_num:num->real)1) [7]
    proof
      assume (k:num) = 1 [8];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [MOBIUS_PRIME; EXP_1]),2,6,8;
    ~((k:num) = 1)
    ==> (mobius:num->real) ((p:num) EXP (k:num)) =
        (real_of_num:num->real)0 [9]
    proof
      assume ~((k:num) = 1) [10];
      (if (p:num) = 1
       then (real_pow:real->num->real)
            ((real_neg:real->real) ((real_of_num:num->real)1))
            ((CARD:(num->bool)->num)
            {(p':num) | (prime:num->bool) (p':num) /\
                        (num_divides:num->num->bool) (p':num)
                        ((p:num) EXP (k:num))})
       else (real_of_num:num->real)0) =
      (real_of_num:num->real)0 [11]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [PRIME_1]),2,6,10;
      (mobius:num->real) ((p:num) EXP (k:num)) =
      (real_of_num:num->real)0 [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [mobius; SQUAREFREE_EXP]),2,6,10,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [MOBIUS_PRIME; EXP_1]),2,6,10,12;
    (mobius:num->real) ((p:num) EXP (k:num)) =
    (if (k:num) = 1
     then (real_neg:real->real) ((real_of_num:num->real)1)
     else (real_of_num:num->real)0) [13]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),2,6,7,9;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [MOBIUS_1; EXP]),2,6,13;
qed by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),2,3,5;
|miz}));;

let DIVISORSUM_MOBIUS = Miz3_inline.prove
 (`!n. 1 <= n
       ==> sum {d | d divides n} (\d. mobius d) = if n = 1 then &1 else &0`,
  ("@binding:Library/multiplicative.ml:388:4:DIVISORSUM_MOBIUS:0", {miz|!(n:num).
    1 <= (n:num)
    ==> (sum:(num->bool)->(num->real)->real)
        {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
        (\(d:num). (mobius:num->real) (d:num)) =
        (if (n:num) = 1
         then (real_of_num:num->real)1
         else (real_of_num:num->real)0) [1]
proof
  (real_multiplicative:(num->real)->bool)
  (\(n:num).
       (sum:(num->bool)->(num->real)->real)
       {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
       (mobius:num->real))
  ==> (!(a:num) (b:num).
           1 < (a:num) /\
           1 < (b:num) /\
           (num_coprime:num#num->bool) ((a:num),(b:num)) /\
           (sum:(num->bool)->(num->real)->real)
           {(d:num) | (num_divides:num->num->bool) (d:num) (a:num)}
           (\(d:num). (mobius:num->real) (d:num)) =
           (real_of_num:num->real)0 /\
           (sum:(num->bool)->(num->real)->real)
           {(d:num) | (num_divides:num->num->bool) (d:num) (b:num)}
           (\(d:num). (mobius:num->real) (d:num)) =
           (real_of_num:num->real)0
           ==> (sum:(num->bool)->(num->real)->real)
               {(d:num) | (num_divides:num->num->bool) (d:num)
                          ((a:num) * (b:num))}
               (\(d:num). (mobius:num->real) (d:num)) =
               (real_of_num:num->real)0) [2]
    by SIMP_TAC [real_multiplicative; ETA_AX; REAL_MUL_LZERO];
  !(a:num) (b:num).
      1 < (a:num) /\
      1 < (b:num) /\
      (num_coprime:num#num->bool) ((a:num),(b:num)) /\
      (sum:(num->bool)->(num->real)->real)
      {(d:num) | (num_divides:num->num->bool) (d:num) (a:num)}
      (\(d:num). (mobius:num->real) (d:num)) =
      (real_of_num:num->real)0 /\
      (sum:(num->bool)->(num->real)->real)
      {(d:num) | (num_divides:num->num->bool) (d:num) (b:num)}
      (\(d:num). (mobius:num->real) (d:num)) =
      (real_of_num:num->real)0
      ==> (sum:(num->bool)->(num->real)->real)
          {(d:num) | (num_divides:num->num->bool) (d:num)
                     ((a:num) * (b:num))}
          (\(d:num). (mobius:num->real) (d:num)) =
          (real_of_num:num->real)0 [3]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (MATCH_MP REAL_MULTIPLICATIVE_DIVISORSUM REAL_MULTIPLICATIVE_MOBIUS)),2;
  !(p:num) (k:num).
      (prime:num->bool) (p:num) /\ ~((k:num) = 0)
      ==> (sum:(num->bool)->(num->real)->real)
          {(d:num) | (num_divides:num->num->bool) (d:num)
                     ((p:num) EXP (k:num))}
          (\(d:num). (mobius:num->real) (d:num)) =
          (real_of_num:num->real)0 [4]
  proof
    let p k be num;
    ~((k:num) = 0)
    ==> (prime:num->bool) (p:num)
    ==> (sum:(num->bool)->(num->real)->real)
        {(d:num) | (num_divides:num->num->bool) (d:num)
                   ((p:num) EXP (k:num))}
        (\(d:num). (mobius:num->real) (d:num)) =
        (real_of_num:num->real)0 [5]
    proof
      assume ~((k:num) = 0) [6];
      assume (prime:num->bool) (p:num) [7];
      !(x:num).
          (x:num) = 1
          ==> (?(i:num).
                   (i:num) <= (k:num) /\ (x:num) = (p:num) EXP (i:num)) [8]
      proof
        let x be num;
        assume (x:num) = 1 [9];
        ?(i:num). (i:num) <= (k:num) /\ 1 = (p:num) EXP (i:num) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [EXP; LE_0]),7,6,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,9,10;
      !(x:num).
          (x:num) = (p:num)
          ==> (?(i:num).
                   (i:num) <= (k:num) /\ (x:num) = (p:num) EXP (i:num)) [11]
      proof
        let x be num;
        assume (x:num) = (p:num) [12];
        ?(i:num). (i:num) <= (k:num) /\ (p:num) = (p:num) EXP (i:num) [13]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [EXP_1; LE_1]),7,6,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,12,13;
      !(i:num) (x:num).
          ~((x:num) = (p:num))
          ==> ~((x:num) = 1)
          ==> (x:num) = (p:num) EXP (i:num)
          ==> (i:num) <= (k:num)
          ==> (mobius:num->real) (x:num) = (real_of_num:num->real)0 [14]
      proof
        let i x be num;
        assume ~((x:num) = (p:num)) [15];
        assume ~((x:num) = 1) [16];
        assume (x:num) = (p:num) EXP (i:num) [17];
        assume (i:num) <= (k:num) [18];
        (if (i:num) = 0
         then (real_of_num:num->real)1
         else if (i:num) = 1
              then (real_neg:real->real) ((real_of_num:num->real)1)
              else (real_of_num:num->real)0) =
        (real_of_num:num->real)0 [19]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [EXP; EXP_1]),7,6,18,17,16,15;
        (mobius:num->real) ((p:num) EXP (i:num)) =
        (real_of_num:num->real)0 [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [MOBIUS_PRIMEPOW]),7,6,18,17,16,15,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,18,17,16,15,20;
      (!(x:num).
           (x:num) = 1 \/ (x:num) = (p:num)
           ==> (?(i:num).
                    (i:num) <= (k:num) /\ (x:num) = (p:num) EXP (i:num))) /\
      (!(x:num).
           (?(i:num).
                (i:num) <= (k:num) /\ (x:num) = (p:num) EXP (i:num)) /\
           ~((x:num) = 1) /\
           ~((x:num) = (p:num))
           ==> (mobius:num->real) (x:num) = (real_of_num:num->real)0) [21]
        by MIZ3_HOL_BRANCHES [""; ""] 3 (REPEAT STRIP_TAC),7,6,8,11,14;
      ((((/\) :bool->bool->bool)
        ((((SUBSET) :(num->bool)->(num->bool)->bool)
          ((((INSERT) :num->(num->bool)->num->bool)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
           ((((INSERT) :num->(num->bool)->num->bool) (p :num))
            (EMPTY :num->bool))))
         ((GSPEC :(num->bool)->num->bool)
          (\(v :num).
           (((?) :(num->bool)->bool)
            (\(d :num).
             ((((SETSPEC :num->bool->num->bool) (v :num))
               (((?) :(num->bool)->bool)
                (\(i :num).
                 ((((/\) :bool->bool->bool)
                   ((((<=) :num->num->bool) (i :num)) (k :num)))
                  ((((=) :num->num->bool) (d :num))
                   ((((EXP) :num->num->num) (p :num)) (i :num)))))))
              (d :num))))))))
       (((!) :(num->bool)->bool)
        (\(x :num).
         ((((==>) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             ((((IN) :num->(num->bool)->bool) (x :num))
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(d :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    (((?) :(num->bool)->bool)
                     (\(i :num).
                      ((((/\) :bool->bool->bool)
                        ((((<=) :num->num->bool) (i :num)) (k :num)))
                       ((((=) :num->num->bool) (d :num))
                        ((((EXP) :num->num->num) (p :num)) (i :num)))))))
                   (d :num))))))))
            (((~) :bool->bool)
             ((((IN) :num->(num->bool)->bool) (x :num))
              ((((INSERT) :num->(num->bool)->num->bool)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
               ((((INSERT) :num->(num->bool)->num->bool) (p :num))
                (EMPTY :num->bool)))))))
          ((((=) :real->real->bool) ((mobius :num->real) (x :num)))
           ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))))) [22]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SUBSET; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY; DE_MORGAN_THM]),7,6,21;
      ((((/\) :bool->bool->bool)
        ((((SUBSET) :(num->bool)->(num->bool)->bool)
          ((((INSERT) :num->(num->bool)->num->bool)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
           ((((INSERT) :num->(num->bool)->num->bool) (p :num))
            (EMPTY :num->bool))))
         ((GSPEC :(num->bool)->num->bool)
          (\(v :num).
           (((?) :(num->bool)->bool)
            (\(d :num).
             ((((SETSPEC :num->bool->num->bool) (v :num))
               (((num_divides :num->num->bool) (d :num))
                ((((EXP) :num->num->num) (p :num)) (k :num))))
              (d :num))))))))
       (((!) :(num->bool)->bool)
        (\(x :num).
         ((((==>) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             ((((IN) :num->(num->bool)->bool) (x :num))
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(d :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    (((num_divides :num->num->bool) (d :num))
                     ((((EXP) :num->num->num) (p :num)) (k :num))))
                   (d :num))))))))
            (((~) :bool->bool)
             ((((IN) :num->(num->bool)->bool) (x :num))
              ((((INSERT) :num->(num->bool)->num->bool)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
               ((((INSERT) :num->(num->bool)->num->bool) (p :num))
                (EMPTY :num->bool)))))))
          ((((=) :real->real->bool)
            ((\(d :num). ((mobius :num->real) (d :num))) (x :num)))
           ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))))) [23]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [DIVIDES_PRIMEPOW])),7,6,22;
      (sum:(num->bool)->(num->real)->real)
      {(d:num) | (num_divides:num->num->bool) (d:num)
                 ((p:num) EXP (k:num))}
      (\(d:num). (mobius:num->real) (d:num)) =
      (sum:(num->bool)->(num->real)->real) {1, (p:num)}
      (\(d:num). (mobius:num->real) (d:num)) [24]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SUM_SUPERSET),7,6,23;
      (if 1 = (p:num)
       then (real_neg:real->real) ((real_of_num:num->real)(p:num))
       else (real_of_num:num->real)0) =
      (real_of_num:num->real)0 [25]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [PRIME_1]),7,6;
      (sum:(num->bool)->(num->real)->real) {1, (p:num)}
      (\(d:num). (mobius:num->real) (d:num)) =
      (real_of_num:num->real)0 [26] by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [SUM_CLAUSES;
  FINITE_RULES;
  NOT_IN_EMPTY;
  IN_SING;
  MOBIUS_PRIME;
  MOBIUS_1;
  REAL_ADD_RID;
  REAL_ADD_RINV]),7,6,25;
      (sum:(num->bool)->(num->real)->real)
      {(d:num) | (num_divides:num->num->bool) (d:num)
                 ((p:num) EXP (k:num))}
      (\(d:num). (mobius:num->real) (d:num)) =
      (sum:(num->bool)->(num->real)->real) {1, (p:num)}
      (\(d:num). (mobius:num->real) (d:num)) /\
      (sum:(num->bool)->(num->real)->real) {1, (p:num)}
      (\(d:num). (mobius:num->real) (d:num)) =
      (real_of_num:num->real)0 [27]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),7,6,24,26;
      ?(y:real).
          (sum:(num->bool)->(num->real)->real)
          {(d:num) | (num_divides:num->num->bool) (d:num)
                     ((p:num) EXP (k:num))}
          (\(d:num). (mobius:num->real) (d:num)) =
          (y:real) /\
          (y:real) = (real_of_num:num->real)0 [28]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "sum {1,p} (\\d. mobius d)")),7,6,27;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC EQ_TRANS),7,6,28;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),5;
  (!(a:num) (b:num).
       1 < (a:num) /\
       1 < (b:num) /\
       (num_coprime:num#num->bool) ((a:num),(b:num)) /\
       (sum:(num->bool)->(num->real)->real)
       {(d:num) | (num_divides:num->num->bool) (d:num) (a:num)}
       (\(d:num). (mobius:num->real) (d:num)) =
       (real_of_num:num->real)0 /\
       (sum:(num->bool)->(num->real)->real)
       {(d:num) | (num_divides:num->num->bool) (d:num) (b:num)}
       (\(d:num). (mobius:num->real) (d:num)) =
       (real_of_num:num->real)0
       ==> (sum:(num->bool)->(num->real)->real)
           {(d:num) | (num_divides:num->num->bool) (d:num)
                      ((a:num) * (b:num))}
           (\(d:num). (mobius:num->real) (d:num)) =
           (real_of_num:num->real)0) /\
  (!(p:num) (k:num).
       (prime:num->bool) (p:num) /\ ~((k:num) = 0)
       ==> (sum:(num->bool)->(num->real)->real)
           {(d:num) | (num_divides:num->num->bool) (d:num)
                      ((p:num) EXP (k:num))}
           (\(d:num). (mobius:num->real) (d:num)) =
           (real_of_num:num->real)0) [29]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),3,4;
  !(n:num).
      1 < (n:num)
      ==> (sum:(num->bool)->(num->real)->real)
          {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
          (\(d:num). (mobius:num->real) (d:num)) =
          (real_of_num:num->real)0 [30]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC INDUCT_COPRIME_STRONG),29;
  !(n:num).
      1 < (n:num)
      ==> (sum:(num->bool)->(num->real)->real)
          {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
          (\(d:num). (mobius:num->real) (d:num)) =
          (if (n:num) = 1
           then (real_of_num:num->real)1
           else (real_of_num:num->real)0) [31]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [ARITH_RULE (parse_term "1 < n ==> ~(n = 1)")]),30;
  (((!) :(num->bool)->bool)
   (\(n :num).
    ((((/\) :bool->bool->bool)
      ((((==>) :bool->bool->bool)
        ((((=) :num->num->bool) (n :num))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
       ((((=) :real->real->bool)
         (((sum :(num->bool)->(num->real)->real)
           ((GSPEC :(num->bool)->num->bool)
            (\(v :num).
             (((?) :(num->bool)->bool)
              (\(d :num).
               ((((SETSPEC :num->bool->num->bool) (v :num))
                 (((num_divides :num->num->bool) (d :num)) (n :num)))
                (d :num)))))))
          (\(d :num). ((mobius :num->real) (d :num)))))
        ((((COND :bool->real->real->real)
           ((((=) :num->num->bool) (n :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          ((real_of_num :num->real)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
         ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))))
     ((((==>) :bool->bool->bool)
       ((((<) :num->num->bool)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (n :num)))
      ((((=) :real->real->bool)
        (((sum :(num->bool)->(num->real)->real)
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(d :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                (((num_divides :num->num->bool) (d :num)) (n :num)))
               (d :num)))))))
         (\(d :num). ((mobius :num->real) (d :num)))))
       ((((COND :bool->real->real->real)
          ((((=) :num->num->bool) (n :num))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
         ((real_of_num :num->real)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
        ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))))))) [32] by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [DIVIDES_ONE;
  SET_RULE (parse_term "{x | x = a} = {a}");
  SUM_SING;
  MOBIUS_1]),31;
  !(n:num).
      (n:num) = 1 \/ 1 < (n:num)
      ==> (sum:(num->bool)->(num->real)->real)
          {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
          (\(d:num). (mobius:num->real) (d:num)) =
          (if (n:num) = 1
           then (real_of_num:num->real)1
           else (real_of_num:num->real)0) [33]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [TAUT (parse_term "(a \\/ b ==> c) <=> (a ==> c) /\\ (b ==> c)")]),32;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ARITH_RULE (parse_term "1 <= n <=> n = 1 \\/ 1 < n")]),33;
|miz}));;

let MOBIUS_INVERSION = Miz3_inline.prove
 (`!f g. (!n. 1 <= n ==> g(n) = sum {d | d divides n} f)
         ==> !n. 1 <= n
                 ==> f(n) = sum {d | d divides n} (\d. mobius(d) * g(n DIV d))`,
  ("@binding:Library/multiplicative.ml:414:4:MOBIUS_INVERSION:0", {miz|(((!) :((num->real)->bool)->bool)
 (\(f :num->real).
  (((!) :((num->real)->bool)->bool)
   (\(g :num->real).
    ((((==>) :bool->bool->bool)
      (((!) :(num->bool)->bool)
       (\(n :num).
        ((((==>) :bool->bool->bool)
          ((((<=) :num->num->bool)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
           (n :num)))
         ((((=) :real->real->bool) ((g :num->real) (n :num)))
          (((sum :(num->bool)->(num->real)->real)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(d :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  (((num_divides :num->num->bool) (d :num)) (n :num)))
                 (d :num))))))) (f :num->real)))))))
     (((!) :(num->bool)->bool)
      (\(n :num).
       ((((==>) :bool->bool->bool)
         ((((<=) :num->num->bool)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          (n :num)))
        ((((=) :real->real->bool) ((f :num->real) (n :num)))
         (((sum :(num->bool)->(num->real)->real)
           ((GSPEC :(num->bool)->num->bool)
            (\(v :num).
             (((?) :(num->bool)->bool)
              (\(d :num).
               ((((SETSPEC :num->bool->num->bool) (v :num))
                 (((num_divides :num->num->bool) (d :num)) (n :num)))
                (d :num)))))))
          (\(d :num).
           (((real_mul :real->real->real)
             ((mobius :num->real) (d :num)))
            ((g :num->real)
             ((((DIV) :num->num->num) (n :num)) (d :num))))))))))))))) [1]
proof
  (((!) :((num->real)->bool)->bool)
   (\(f :num->real).
    (((!) :((num->real)->bool)->bool)
     (\(g :num->real).
      (((!) :(num->bool)->bool)
       (\(n :num).
        ((((==>) :bool->bool->bool)
          ((((<=) :num->num->bool)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
           (n :num)))
         ((((==>) :bool->bool->bool)
           (((!) :(num->bool)->bool)
            (\(n :num).
             ((((==>) :bool->bool->bool)
               ((((<=) :num->num->bool)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                (n :num)))
              ((((=) :real->real->bool) ((g :num->real) (n :num)))
               (((sum :(num->bool)->(num->real)->real)
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(d :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       (((num_divides :num->num->bool) (d :num))
                        (n :num))) (d :num))))))) (f :num->real)))))))
          ((((=) :real->real->bool) ((f :num->real) (n :num)))
           (((sum :(num->bool)->(num->real)->real)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(d :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   (((num_divides :num->num->bool) (d :num)) (n :num)))
                  (d :num)))))))
            (\(d :num).
             (((real_mul :real->real->real)
               ((mobius :num->real) (d :num)))
              ((g :num->real)
               ((((DIV) :num->num->num) (n :num)) (d :num))))))))))))))) [2]
  proof
    let f g be num->real;
    let n be num;
    assume 1 <= (n:num) [3];
    assume !(n:num).
               1 <= (n:num)
               ==> (g:num->real) (n:num) =
                   (sum:(num->bool)->(num->real)->real)
                   {(d:num) | (num_divides:num->num->bool) (d:num)
                              (n:num)}
                   (f:num->real) [4];
    !(d:num).
        (num_divides:num->num->bool) (d:num) (n:num)
        ==> ~((n:num) DIV (d:num) = 0) [5]
    proof
      let d be num;
      (d:num) = 0
      ==> (num_divides:num->num->bool) (d:num) (n:num)
      ==> ~((n:num) DIV (d:num) = 0) [6]
      proof
        assume (d:num) = 0 [7];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [DIVIDES_ZERO; LE_1]),4,3,7;
      ~((d:num) = 0)
      ==> (num_divides:num->num->bool) (d:num) (n:num)
      ==> ~((n:num) DIV (d:num) = 0) [8]
      proof
        assume ~((d:num) = 0) [9];
        (d:num) <= (n:num) \/ (n:num) = 0
        ==> ~((n:num) DIV (d:num) = 0) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [LE_1; NOT_LT; DIV_EQ_0]),4,3,9;
        (num_divides:num->num->bool) (d:num) (n:num)
        ==> ~((n:num) DIV (d:num) = 0) [11]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP DIVIDES_LE))),4,3,9,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [DIVIDES_ZERO; LE_1]),4,3,9,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "d = 0")),4,3,6,8;
    (!(d:num).
         (num_divides:num->num->bool) (d:num) (n:num)
         ==> ~((n:num) DIV (d:num) = 0))
    ==> (f:num->real) (n:num) =
        (sum:(num->bool)->(num->real)->real)
        {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
        (\(d:num).
             (real_mul:real->real->real) ((mobius:num->real) (d:num))
             ((g:num->real) ((n:num) DIV (d:num)))) [12]
    proof
      assume !(d:num).
                 (num_divides:num->num->bool) (d:num) (n:num)
                 ==> ~((n:num) DIV (d:num) = 0) [13];
      (f:num->real) (n:num) =
      (sum:(num->bool)->(num->real)->real) {(n:num)}
      (\(d:num).
           (real_mul:real->real->real) ((f:num->real) (d:num))
           (if (n:num) DIV (d:num) = 1
            then (real_of_num:num->real)1
            else (real_of_num:num->real)0)) [14]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [SUM_SING; DIV_REFL; LE_1; REAL_MUL_RID]),4,3,13;
      !(d:num).
          (num_divides:num->num->bool) (d:num) (n:num) /\
          ~((d:num) = (n:num))
          ==> (real_mul:real->real->real) ((f:num->real) (d:num))
              (if (n:num) DIV (d:num) = 1
               then (real_of_num:num->real)1
               else (real_of_num:num->real)0) =
              (real_of_num:num->real)0 [15]
      proof
        let d be num;
        ~((d:num) = (n:num))
        ==> (n:num) DIV (d:num) * (d:num) = (n:num)
        ==> (real_mul:real->real->real) ((f:num->real) (d:num))
            (if (n:num) DIV (d:num) = 1
             then (real_of_num:num->real)1
             else (real_of_num:num->real)0) =
            (real_of_num:num->real)0 [16]
        proof
          assume ~((d:num) = (n:num)) [17];
          (n:num) DIV (d:num) = 1
          ==> (n:num) DIV (d:num) * (d:num) = (n:num)
          ==> (real_mul:real->real->real) ((f:num->real) (d:num))
              ((real_of_num:num->real)1) =
              (real_of_num:num->real)0 [18]
          proof
            assume (n:num) DIV (d:num) = 1 [19];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [MULT_CLAUSES; REAL_MUL_RZERO]),4,3,13,17,19;
          ~((n:num) DIV (d:num) = 1)
          ==> (n:num) DIV (d:num) * (d:num) = (n:num)
          ==> (real_mul:real->real->real) ((f:num->real) (d:num))
              ((real_of_num:num->real)0) =
              (real_of_num:num->real)0 [20]
          proof
            assume ~((n:num) DIV (d:num) = 1) [21];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [MULT_CLAUSES; REAL_MUL_RZERO]),4,3,13,17,21;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (COND_CASES_TAC),4,3,13,17,18,20;
        (n:num) DIV (d:num) * (d:num) = (n:num) /\ ~((d:num) = (n:num))
        ==> (real_mul:real->real->real) ((f:num->real) (d:num))
            (if (n:num) DIV (d:num) = 1
             then (real_of_num:num->real)1
             else (real_of_num:num->real)0) =
            (real_of_num:num->real)0 [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)),4,3,13,16;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [DIVIDES_DIV_MULT]),4,3,13,22;
      !(x:num).
          (num_divides:num->num->bool) (x:num) (n:num) /\
          ~((x:num) = (n:num))
          ==> (real_mul:real->real->real) ((f:num->real) (x:num))
              (if (n:num) DIV (x:num) = 1
               then (real_of_num:num->real)1
               else (real_of_num:num->real)0) =
              (real_of_num:num->real)0 [23]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "d:num")),4,3,13,15;
      ((((/\) :bool->bool->bool)
        ((((SUBSET) :(num->bool)->(num->bool)->bool)
          ((((INSERT) :num->(num->bool)->num->bool) (n :num))
           (EMPTY :num->bool)))
         ((GSPEC :(num->bool)->num->bool)
          (\(v :num).
           (((?) :(num->bool)->bool)
            (\(d :num).
             ((((SETSPEC :num->bool->num->bool) (v :num))
               (((num_divides :num->num->bool) (d :num)) (n :num)))
              (d :num))))))))
       (((!) :(num->bool)->bool)
        (\(x :num).
         ((((==>) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             ((((IN) :num->(num->bool)->bool) (x :num))
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(d :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    (((num_divides :num->num->bool) (d :num)) (n :num)))
                   (d :num))))))))
            (((~) :bool->bool)
             ((((IN) :num->(num->bool)->bool) (x :num))
              ((((INSERT) :num->(num->bool)->num->bool) (n :num))
               (EMPTY :num->bool))))))
          ((((=) :real->real->bool)
            ((\(d :num).
              (((real_mul :real->real->real) ((f :num->real) (d :num)))
               ((((COND :bool->real->real->real)
                  ((((=) :num->num->bool)
                    ((((DIV) :num->num->num) (n :num)) (d :num)))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) (_0 :num)))))) (x :num)))
           ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))))) [24]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [SUBSET; IN_SING; IN_ELIM_THM; DIVIDES_REFL])),4,3,13,23;
      (sum:(num->bool)->(num->real)->real)
      {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
      (\(d:num).
           (real_mul:real->real->real) ((f:num->real) (d:num))
           (if (n:num) DIV (d:num) = 1
            then (real_of_num:num->real)1
            else (real_of_num:num->real)0)) =
      (sum:(num->bool)->(num->real)->real) {(n:num)}
      (\(d:num).
           (real_mul:real->real->real) ((f:num->real) (d:num))
           (if (n:num) DIV (d:num) = 1
            then (real_of_num:num->real)1
            else (real_of_num:num->real)0)) [25]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC SUM_SUPERSET),4,3,13,24;
      (sum:(num->bool)->(num->real)->real) {(n:num)}
      (\(d:num).
           (real_mul:real->real->real) ((f:num->real) (d:num))
           (if (n:num) DIV (d:num) = 1
            then (real_of_num:num->real)1
            else (real_of_num:num->real)0)) =
      (sum:(num->bool)->(num->real)->real)
      {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
      (\(d:num).
           (real_mul:real->real->real) ((f:num->real) (d:num))
           (if (n:num) DIV (d:num) = 1
            then (real_of_num:num->real)1
            else (real_of_num:num->real)0)) [26]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC SYM_CONV),4,3,13,25;
      (f:num->real) (n:num) =
      (sum:(num->bool)->(num->real)->real) {(n:num)}
      (\(d:num).
           (real_mul:real->real->real) ((f:num->real) (d:num))
           (if (n:num) DIV (d:num) = 1
            then (real_of_num:num->real)1
            else (real_of_num:num->real)0)) /\
      (sum:(num->bool)->(num->real)->real) {(n:num)}
      (\(d:num).
           (real_mul:real->real->real) ((f:num->real) (d:num))
           (if (n:num) DIV (d:num) = 1
            then (real_of_num:num->real)1
            else (real_of_num:num->real)0)) =
      (sum:(num->bool)->(num->real)->real)
      {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
      (\(d:num).
           (real_mul:real->real->real) ((f:num->real) (d:num))
           (if (n:num) DIV (d:num) = 1
            then (real_of_num:num->real)1
            else (real_of_num:num->real)0)) [27]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,3,13,14,26;
      ?(y:real).
          (f:num->real) (n:num) = (y:real) /\
          (y:real) =
          (sum:(num->bool)->(num->real)->real)
          {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
          (\(d:num).
               (real_mul:real->real->real) ((f:num->real) (d:num))
               (if (n:num) DIV (d:num) = 1
                then (real_of_num:num->real)1
                else (real_of_num:num->real)0)) [28]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term "sum {n} (\\d. f(d) * (if n DIV d = 1 then &1 else &0))")),4,3,13,27;
      (f:num->real) (n:num) =
      (sum:(num->bool)->(num->real)->real)
      {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
      (\(d:num).
           (real_mul:real->real->real) ((f:num->real) (d:num))
           (if (n:num) DIV (d:num) = 1
            then (real_of_num:num->real)1
            else (real_of_num:num->real)0)) [29]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC EQ_TRANS),4,3,13,28;
      !(p1:num) (p2:num).
          (num_divides:num->num->bool) (p1:num) (n:num) /\
          (num_divides:num->num->bool) (p2:num) ((n:num) DIV (p1:num))
          ==> (num_divides:num->num->bool) (p2:num) (n:num) /\
              (num_divides:num->num->bool) (p1:num)
              ((n:num) DIV (p2:num)) [30]
      proof
        let p1 p2 be num;
        (num_divides:num->num->bool) (p1:num) (n:num)
        ==> (num_divides:num->num->bool) (p2:num)
            ((n:num) DIV (p1:num))
        ==> (num_divides:num->num->bool) (p2:num) (n:num) /\
            (num_divides:num->num->bool) (p1:num)
            ((n:num) DIV (p2:num)) [31]
        proof
          assume (num_divides:num->num->bool) (p1:num) (n:num) [32];
          (num_divides:num->num->bool) (p2:num) ((n:num) DIV (p1:num))
          ==> (num_divides:num->num->bool) (p2:num) (n:num) /\
              (num_divides:num->num->bool) (p1:num)
              ((n:num) DIV (p2:num)) [33]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC
  [DIVIDES_DIVIDES_DIV;
  MULT_SYM;
  NUMBER_RULE (parse_term "(a * b:num) divides c ==> b divides c")]),4,3,13,32;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_SYM]),4,3,13,32,33;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),4,3,13,31;
      !(p1:num) (p2:num).
          (num_divides:num->num->bool) (p1:num) (n:num) /\
          (num_divides:num->num->bool) (p2:num) ((n:num) DIV (p1:num))
          ==> ((num_divides:num->num->bool) (p2:num) (n:num) /\
               (num_divides:num->num->bool) (p1:num)
               ((n:num) DIV (p2:num))) /\
              (real_mul:real->real->real) ((mobius:num->real) (p2:num))
              ((f:num->real) (p1:num)) =
              (real_mul:real->real->real) ((f:num->real) (p1:num))
              ((mobius:num->real) (p2:num)) [34]
      proof
        let p1 p2 be num;
        (num_divides:num->num->bool) (p1:num) (n:num)
        ==> (num_divides:num->num->bool) (p2:num)
            ((n:num) DIV (p1:num))
        ==> ((num_divides:num->num->bool) (p2:num) (n:num) /\
             (num_divides:num->num->bool) (p1:num)
             ((n:num) DIV (p2:num))) /\
            (real_mul:real->real->real) ((mobius:num->real) (p2:num))
            ((f:num->real) (p1:num)) =
            (real_mul:real->real->real) ((f:num->real) (p1:num))
            ((mobius:num->real) (p2:num)) [35]
        proof
          assume (num_divides:num->num->bool) (p1:num) (n:num) [36];
          (num_divides:num->num->bool) (p2:num) ((n:num) DIV (p1:num))
          ==> (num_divides:num->num->bool) (p2:num) (n:num) /\
              (num_divides:num->num->bool) (p1:num)
              ((n:num) DIV (p2:num)) [37]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC
  [DIVIDES_DIVIDES_DIV;
  MULT_SYM;
  NUMBER_RULE (parse_term "(a * b:num) divides c ==> b divides c")]),4,3,13,36;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_SYM]),4,3,13,36,37;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),4,3,13,35;
      (!(p1:num) (p2:num).
           (num_divides:num->num->bool) (p1:num) (n:num) /\
           (num_divides:num->num->bool) (p2:num) ((n:num) DIV (p1:num))
           ==> (num_divides:num->num->bool) (p2:num) (n:num) /\
               (num_divides:num->num->bool) (p1:num)
               ((n:num) DIV (p2:num))) /\
      (!(p1:num) (p2:num).
           (num_divides:num->num->bool) (p1:num) (n:num) /\
           (num_divides:num->num->bool) (p2:num) ((n:num) DIV (p1:num))
           ==> ((num_divides:num->num->bool) (p2:num) (n:num) /\
                (num_divides:num->num->bool) (p1:num)
                ((n:num) DIV (p2:num))) /\
               (real_mul:real->real->real)
               ((mobius:num->real) (p2:num))
               ((f:num->real) (p1:num)) =
               (real_mul:real->real->real) ((f:num->real) (p1:num))
               ((mobius:num->real) (p2:num))) [38]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,3,13,30,34;
      ((((/\) :bool->bool->bool)
        (((!) :(num#num->bool)->bool)
         (\(y :num#num).
          ((((==>) :bool->bool->bool)
            ((((IN) :num#num->(num#num->bool)->bool) (y :num#num))
             ((GSPEC :(num#num->bool)->num#num->bool)
              (\(v :num#num).
               (((?) :(num->bool)->bool)
                (\(x :num).
                 (((?) :(num->bool)->bool)
                  (\(j :num).
                   ((((SETSPEC :num#num->bool->num#num->bool)
                      (v :num#num))
                     ((((/\) :bool->bool->bool)
                       (((num_divides :num->num->bool) (x :num))
                        (n :num)))
                      (((num_divides :num->num->bool) (j :num))
                       ((((DIV) :num->num->num) (n :num)) (x :num)))))
                    ((((,) :num->num->num#num) (x :num)) (j :num)))))))))))
           ((((/\) :bool->bool->bool)
             ((((IN) :num#num->(num#num->bool)->bool)
               (((GABS :((num#num->num#num)->bool)->num#num->num#num)
                 (\(f :num#num->num#num).
                  (((!) :(num->bool)->bool)
                   (\(m :num).
                    (((!) :(num->bool)->bool)
                     (\(n :num).
                      (((GEQ :num#num->num#num->bool)
                        ((f :num#num->num#num)
                         ((((,) :num->num->num#num) (m :num)) (n :num))))
                       ((((,) :num->num->num#num) (n :num)) (m :num)))))))))
                (y :num#num)))
              ((GSPEC :(num#num->bool)->num#num->bool)
               (\(v :num#num).
                (((?) :(num->bool)->bool)
                 (\(x :num).
                  (((?) :(num->bool)->bool)
                   (\(j :num).
                    ((((SETSPEC :num#num->bool->num#num->bool)
                       (v :num#num))
                      ((((/\) :bool->bool->bool)
                        (((num_divides :num->num->bool) (x :num))
                         (n :num)))
                       (((num_divides :num->num->bool) (j :num))
                        ((((DIV) :num->num->num) (n :num)) (x :num)))))
                     ((((,) :num->num->num#num) (x :num)) (j :num)))))))))))
            ((((=) :num#num->num#num->bool)
              (((GABS :((num#num->num#num)->bool)->num#num->num#num)
                (\(f :num#num->num#num).
                 (((!) :(num->bool)->bool)
                  (\(m :num).
                   (((!) :(num->bool)->bool)
                    (\(n :num).
                     (((GEQ :num#num->num#num->bool)
                       ((f :num#num->num#num)
                        ((((,) :num->num->num#num) (m :num)) (n :num))))
                      ((((,) :num->num->num#num) (n :num)) (m :num)))))))))
               (((GABS :((num#num->num#num)->bool)->num#num->num#num)
                 (\(f :num#num->num#num).
                  (((!) :(num->bool)->bool)
                   (\(m :num).
                    (((!) :(num->bool)->bool)
                     (\(n :num).
                      (((GEQ :num#num->num#num->bool)
                        ((f :num#num->num#num)
                         ((((,) :num->num->num#num) (m :num)) (n :num))))
                       ((((,) :num->num->num#num) (n :num)) (m :num)))))))))
                (y :num#num)))) (y :num#num)))))))
       (((!) :(num#num->bool)->bool)
        (\(x :num#num).
         ((((==>) :bool->bool->bool)
           ((((IN) :num#num->(num#num->bool)->bool) (x :num#num))
            ((GSPEC :(num#num->bool)->num#num->bool)
             (\(v :num#num).
              (((?) :(num->bool)->bool)
               (\(x :num).
                (((?) :(num->bool)->bool)
                 (\(j :num).
                  ((((SETSPEC :num#num->bool->num#num->bool)
                     (v :num#num))
                    ((((/\) :bool->bool->bool)
                      (((num_divides :num->num->bool) (x :num))
                       (n :num)))
                     (((num_divides :num->num->bool) (j :num))
                      ((((DIV) :num->num->num) (n :num)) (x :num)))))
                   ((((,) :num->num->num#num) (x :num)) (j :num)))))))))))
          ((((/\) :bool->bool->bool)
            ((((IN) :num#num->(num#num->bool)->bool)
              (((GABS :((num#num->num#num)->bool)->num#num->num#num)
                (\(f :num#num->num#num).
                 (((!) :(num->bool)->bool)
                  (\(m :num).
                   (((!) :(num->bool)->bool)
                    (\(n :num).
                     (((GEQ :num#num->num#num->bool)
                       ((f :num#num->num#num)
                        ((((,) :num->num->num#num) (m :num)) (n :num))))
                      ((((,) :num->num->num#num) (n :num)) (m :num)))))))))
               (x :num#num)))
             ((GSPEC :(num#num->bool)->num#num->bool)
              (\(v :num#num).
               (((?) :(num->bool)->bool)
                (\(x :num).
                 (((?) :(num->bool)->bool)
                  (\(j :num).
                   ((((SETSPEC :num#num->bool->num#num->bool)
                      (v :num#num))
                     ((((/\) :bool->bool->bool)
                       (((num_divides :num->num->bool) (x :num))
                        (n :num)))
                      (((num_divides :num->num->bool) (j :num))
                       ((((DIV) :num->num->num) (n :num)) (x :num)))))
                    ((((,) :num->num->num#num) (x :num)) (j :num)))))))))))
           ((((/\) :bool->bool->bool)
             ((((=) :num#num->num#num->bool)
               (((GABS :((num#num->num#num)->bool)->num#num->num#num)
                 (\(f :num#num->num#num).
                  (((!) :(num->bool)->bool)
                   (\(m :num).
                    (((!) :(num->bool)->bool)
                     (\(n :num).
                      (((GEQ :num#num->num#num->bool)
                        ((f :num#num->num#num)
                         ((((,) :num->num->num#num) (m :num)) (n :num))))
                       ((((,) :num->num->num#num) (n :num)) (m :num)))))))))
                (((GABS :((num#num->num#num)->bool)->num#num->num#num)
                  (\(f :num#num->num#num).
                   (((!) :(num->bool)->bool)
                    (\(m :num).
                     (((!) :(num->bool)->bool)
                      (\(n :num).
                       (((GEQ :num#num->num#num->bool)
                         ((f :num#num->num#num)
                          ((((,) :num->num->num#num) (m :num))
                           (n :num))))
                        ((((,) :num->num->num#num) (n :num)) (m :num)))))))))
                 (x :num#num)))) (x :num#num)))
            ((((=) :real->real->bool)
              (((GABS :((num#num->real)->bool)->num#num->real)
                (\(f' :num#num->real).
                 (((!) :(num->bool)->bool)
                  (\(x :num).
                   (((!) :(num->bool)->bool)
                    (\(j :num).
                     (((GEQ :real->real->bool)
                       ((f' :num#num->real)
                        ((((,) :num->num->num#num) (x :num)) (j :num))))
                      (((real_mul :real->real->real)
                        ((mobius :num->real) (x :num)))
                       ((f :num->real) (j :num))))))))))
               (((GABS :((num#num->num#num)->bool)->num#num->num#num)
                 (\(f :num#num->num#num).
                  (((!) :(num->bool)->bool)
                   (\(m :num).
                    (((!) :(num->bool)->bool)
                     (\(n :num).
                      (((GEQ :num#num->num#num->bool)
                        ((f :num#num->num#num)
                         ((((,) :num->num->num#num) (m :num)) (n :num))))
                       ((((,) :num->num->num#num) (n :num)) (m :num)))))))))
                (x :num#num))))
             (((GABS :((num#num->real)->bool)->num#num->real)
               (\(f' :num#num->real).
                (((!) :(num->bool)->bool)
                 (\(x :num).
                  (((!) :(num->bool)->bool)
                   (\(j :num).
                    (((GEQ :real->real->bool)
                      ((f' :num#num->real)
                       ((((,) :num->num->num#num) (x :num)) (j :num))))
                     (((real_mul :real->real->real)
                       ((f :num->real) (x :num)))
                      ((mobius :num->real) (j :num))))))))))
              (x :num#num))))))))) [39]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FORALL_PAIR_THM; IN_ELIM_PAIR_THM]),4,3,13,38;
      (((?) :((num#num->num#num)->bool)->bool)
       (\(h :num#num->num#num).
        (((?) :((num#num->num#num)->bool)->bool)
         (\(k :num#num->num#num).
          ((((/\) :bool->bool->bool)
            (((!) :(num#num->bool)->bool)
             (\(y :num#num).
              ((((==>) :bool->bool->bool)
                ((((IN) :num#num->(num#num->bool)->bool) (y :num#num))
                 ((GSPEC :(num#num->bool)->num#num->bool)
                  (\(v :num#num).
                   (((?) :(num->bool)->bool)
                    (\(x :num).
                     (((?) :(num->bool)->bool)
                      (\(j :num).
                       ((((SETSPEC :num#num->bool->num#num->bool)
                          (v :num#num))
                         ((((/\) :bool->bool->bool)
                           (((num_divides :num->num->bool) (x :num))
                            (n :num)))
                          (((num_divides :num->num->bool) (j :num))
                           ((((DIV) :num->num->num) (n :num)) (x :num)))))
                        ((((,) :num->num->num#num) (x :num)) (j :num)))))))))))
               ((((/\) :bool->bool->bool)
                 ((((IN) :num#num->(num#num->bool)->bool)
                   ((k :num#num->num#num) (y :num#num)))
                  ((GSPEC :(num#num->bool)->num#num->bool)
                   (\(v :num#num).
                    (((?) :(num->bool)->bool)
                     (\(x :num).
                      (((?) :(num->bool)->bool)
                       (\(j :num).
                        ((((SETSPEC :num#num->bool->num#num->bool)
                           (v :num#num))
                          ((((/\) :bool->bool->bool)
                            (((num_divides :num->num->bool) (x :num))
                             (n :num)))
                           (((num_divides :num->num->bool) (j :num))
                            ((((DIV) :num->num->num) (n :num))
                             (x :num)))))
                         ((((,) :num->num->num#num) (x :num)) (j :num)))))))))))
                ((((=) :num#num->num#num->bool)
                  ((h :num#num->num#num)
                   ((k :num#num->num#num) (y :num#num)))) (y :num#num)))))))
           (((!) :(num#num->bool)->bool)
            (\(x :num#num).
             ((((==>) :bool->bool->bool)
               ((((IN) :num#num->(num#num->bool)->bool) (x :num#num))
                ((GSPEC :(num#num->bool)->num#num->bool)
                 (\(v :num#num).
                  (((?) :(num->bool)->bool)
                   (\(x :num).
                    (((?) :(num->bool)->bool)
                     (\(j :num).
                      ((((SETSPEC :num#num->bool->num#num->bool)
                         (v :num#num))
                        ((((/\) :bool->bool->bool)
                          (((num_divides :num->num->bool) (x :num))
                           (n :num)))
                         (((num_divides :num->num->bool) (j :num))
                          ((((DIV) :num->num->num) (n :num)) (x :num)))))
                       ((((,) :num->num->num#num) (x :num)) (j :num)))))))))))
              ((((/\) :bool->bool->bool)
                ((((IN) :num#num->(num#num->bool)->bool)
                  ((h :num#num->num#num) (x :num#num)))
                 ((GSPEC :(num#num->bool)->num#num->bool)
                  (\(v :num#num).
                   (((?) :(num->bool)->bool)
                    (\(x :num).
                     (((?) :(num->bool)->bool)
                      (\(j :num).
                       ((((SETSPEC :num#num->bool->num#num->bool)
                          (v :num#num))
                         ((((/\) :bool->bool->bool)
                           (((num_divides :num->num->bool) (x :num))
                            (n :num)))
                          (((num_divides :num->num->bool) (j :num))
                           ((((DIV) :num->num->num) (n :num)) (x :num)))))
                        ((((,) :num->num->num#num) (x :num)) (j :num)))))))))))
               ((((/\) :bool->bool->bool)
                 ((((=) :num#num->num#num->bool)
                   ((k :num#num->num#num)
                    ((h :num#num->num#num) (x :num#num))))
                  (x :num#num)))
                ((((=) :real->real->bool)
                  (((GABS :((num#num->real)->bool)->num#num->real)
                    (\(f' :num#num->real).
                     (((!) :(num->bool)->bool)
                      (\(x :num).
                       (((!) :(num->bool)->bool)
                        (\(j :num).
                         (((GEQ :real->real->bool)
                           ((f' :num#num->real)
                            ((((,) :num->num->num#num) (x :num))
                             (j :num))))
                          (((real_mul :real->real->real)
                            ((mobius :num->real) (x :num)))
                           ((f :num->real) (j :num))))))))))
                   ((h :num#num->num#num) (x :num#num))))
                 (((GABS :((num#num->real)->bool)->num#num->real)
                   (\(f' :num#num->real).
                    (((!) :(num->bool)->bool)
                     (\(x :num).
                      (((!) :(num->bool)->bool)
                       (\(j :num).
                        (((GEQ :real->real->bool)
                          ((f' :num#num->real)
                           ((((,) :num->num->num#num) (x :num))
                            (j :num))))
                         (((real_mul :real->real->real)
                           ((f :num->real) (x :num)))
                          ((mobius :num->real) (j :num))))))))))
                  (x :num#num))))))))))))) [40]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (EXISTS_TAC (parse_term "\\(m:num,n:num). (n,m)"))),4,3,13,39;
      ((((=) :real->real->bool)
        (((sum :(num#num->bool)->(num#num->real)->real)
          ((GSPEC :(num#num->bool)->num#num->bool)
           (\(v :num#num).
            (((?) :(num->bool)->bool)
             (\(x :num).
              (((?) :(num->bool)->bool)
               (\(j :num).
                ((((SETSPEC :num#num->bool->num#num->bool)
                   (v :num#num))
                  ((((/\) :bool->bool->bool)
                    (((num_divides :num->num->bool) (x :num)) (n :num)))
                   (((num_divides :num->num->bool) (j :num))
                    ((((DIV) :num->num->num) (n :num)) (x :num)))))
                 ((((,) :num->num->num#num) (x :num)) (j :num))))))))))
         ((GABS :((num#num->real)->bool)->num#num->real)
          (\(f' :num#num->real).
           (((!) :(num->bool)->bool)
            (\(x :num).
             (((!) :(num->bool)->bool)
              (\(j :num).
               (((GEQ :real->real->bool)
                 ((f' :num#num->real)
                  ((((,) :num->num->num#num) (x :num)) (j :num))))
                (((real_mul :real->real->real)
                  ((f :num->real) (x :num)))
                 ((mobius :num->real) (j :num))))))))))))
       (((sum :(num#num->bool)->(num#num->real)->real)
         ((GSPEC :(num#num->bool)->num#num->bool)
          (\(v :num#num).
           (((?) :(num->bool)->bool)
            (\(x :num).
             (((?) :(num->bool)->bool)
              (\(j :num).
               ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                 ((((/\) :bool->bool->bool)
                   (((num_divides :num->num->bool) (x :num)) (n :num)))
                  (((num_divides :num->num->bool) (j :num))
                   ((((DIV) :num->num->num) (n :num)) (x :num)))))
                ((((,) :num->num->num#num) (x :num)) (j :num))))))))))
        ((GABS :((num#num->real)->bool)->num#num->real)
         (\(f' :num#num->real).
          (((!) :(num->bool)->bool)
           (\(x :num).
            (((!) :(num->bool)->bool)
             (\(j :num).
              (((GEQ :real->real->bool)
                ((f' :num#num->real)
                 ((((,) :num->num->num#num) (x :num)) (j :num))))
               (((real_mul :real->real->real)
                 ((mobius :num->real) (x :num)))
                ((f :num->real) (j :num)))))))))))) [41]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC SUM_EQ_GENERAL_INVERSES),4,3,13,40;
      ((((=) :real->real->bool)
        (((sum :(num->bool)->(num->real)->real)
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(d :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                (((num_divides :num->num->bool) (d :num)) (n :num)))
               (d :num)))))))
         (\(x :num).
          (((sum :(num->bool)->(num->real)->real)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(d :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  (((num_divides :num->num->bool) (d :num))
                   ((((DIV) :num->num->num) (n :num)) (x :num))))
                 (d :num)))))))
           (\(x' :num).
            (((real_mul :real->real->real) ((f :num->real) (x :num)))
             ((mobius :num->real) (x' :num))))))))
       (((sum :(num->bool)->(num->real)->real)
         ((GSPEC :(num->bool)->num->bool)
          (\(v :num).
           (((?) :(num->bool)->bool)
            (\(d :num).
             ((((SETSPEC :num->bool->num->bool) (v :num))
               (((num_divides :num->num->bool) (d :num)) (n :num)))
              (d :num)))))))
        (\(x :num).
         (((sum :(num->bool)->(num->real)->real)
           ((GSPEC :(num->bool)->num->bool)
            (\(v :num).
             (((?) :(num->bool)->bool)
              (\(d :num).
               ((((SETSPEC :num->bool->num->bool) (v :num))
                 (((num_divides :num->num->bool) (d :num))
                  ((((DIV) :num->num->num) (n :num)) (x :num))))
                (d :num)))))))
          (\(x' :num).
           (((real_mul :real->real->real)
             ((mobius :num->real) (x :num)))
            ((f :num->real) (x' :num)))))))) [42]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [SUM_SUM_PRODUCT; FINITE_DIVISORS; LE_1; IN_ELIM_THM]),4,3,13,41;
      ((((=) :real->real->bool)
        (((sum :(num->bool)->(num->real)->real)
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(d :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                (((num_divides :num->num->bool) (d :num)) (n :num)))
               (d :num)))))))
         (\(x :num).
          (((real_mul :real->real->real) ((f :num->real) (x :num)))
           (((sum :(num->bool)->(num->real)->real)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(d :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   (((num_divides :num->num->bool) (d :num))
                    ((((DIV) :num->num->num) (n :num)) (x :num))))
                  (d :num)))))))
            (\(d :num). ((mobius :num->real) (d :num))))))))
       (((sum :(num->bool)->(num->real)->real)
         ((GSPEC :(num->bool)->num->bool)
          (\(v :num).
           (((?) :(num->bool)->bool)
            (\(d :num).
             ((((SETSPEC :num->bool->num->bool) (v :num))
               (((num_divides :num->num->bool) (d :num)) (n :num)))
              (d :num)))))))
        (\(x :num).
         (((real_mul :real->real->real) ((mobius :num->real) (x :num)))
          (((sum :(num->bool)->(num->real)->real)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(d :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  (((num_divides :num->num->bool) (d :num))
                   ((((DIV) :num->num->num) (n :num)) (x :num))))
                 (d :num))))))) (f :num->real)))))) [43]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM SUM_LMUL]),4,3,13,42;
      ((((=) :real->real->bool)
        (((sum :(num->bool)->(num->real)->real)
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(d :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                (((num_divides :num->num->bool) (d :num)) (n :num)))
               (d :num)))))))
         (\(d :num).
          (((real_mul :real->real->real) ((f :num->real) (d :num)))
           ((((COND :bool->real->real->real)
              ((((=) :num->num->bool)
                ((((DIV) :num->num->num) (n :num)) (d :num)))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
            ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))))))
       (((sum :(num->bool)->(num->real)->real)
         ((GSPEC :(num->bool)->num->bool)
          (\(v :num).
           (((?) :(num->bool)->bool)
            (\(d :num).
             ((((SETSPEC :num->bool->num->bool) (v :num))
               (((num_divides :num->num->bool) (d :num)) (n :num)))
              (d :num)))))))
        (\(x :num).
         (((real_mul :real->real->real) ((mobius :num->real) (x :num)))
          (((sum :(num->bool)->(num->real)->real)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(d :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  (((num_divides :num->num->bool) (d :num))
                   ((((DIV) :num->num->num) (n :num)) (x :num))))
                 (d :num))))))) (f :num->real)))))) [44]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [GSYM DIVISORSUM_MOBIUS; LE_1]),4,3,13,43;
      ((((/\) :bool->bool->bool)
        ((((=) :real->real->bool) ((f :num->real) (n :num)))
         (((sum :(num->bool)->(num->real)->real)
           ((GSPEC :(num->bool)->num->bool)
            (\(v :num).
             (((?) :(num->bool)->bool)
              (\(d :num).
               ((((SETSPEC :num->bool->num->bool) (v :num))
                 (((num_divides :num->num->bool) (d :num)) (n :num)))
                (d :num)))))))
          (\(d :num).
           (((real_mul :real->real->real) ((f :num->real) (d :num)))
            ((((COND :bool->real->real->real)
               ((((=) :num->num->bool)
                 ((((DIV) :num->num->num) (n :num)) (d :num)))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              ((real_of_num :num->real)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
             ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))))))
       ((((=) :real->real->bool)
         (((sum :(num->bool)->(num->real)->real)
           ((GSPEC :(num->bool)->num->bool)
            (\(v :num).
             (((?) :(num->bool)->bool)
              (\(d :num).
               ((((SETSPEC :num->bool->num->bool) (v :num))
                 (((num_divides :num->num->bool) (d :num)) (n :num)))
                (d :num)))))))
          (\(d :num).
           (((real_mul :real->real->real) ((f :num->real) (d :num)))
            ((((COND :bool->real->real->real)
               ((((=) :num->num->bool)
                 ((((DIV) :num->num->num) (n :num)) (d :num)))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              ((real_of_num :num->real)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
             ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))))))
        (((sum :(num->bool)->(num->real)->real)
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(d :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                (((num_divides :num->num->bool) (d :num)) (n :num)))
               (d :num)))))))
         (\(x :num).
          (((real_mul :real->real->real)
            ((mobius :num->real) (x :num)))
           (((sum :(num->bool)->(num->real)->real)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(d :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   (((num_divides :num->num->bool) (d :num))
                    ((((DIV) :num->num->num) (n :num)) (x :num))))
                  (d :num))))))) (f :num->real))))))) [45]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,3,13,29,44;
      ?(y:real).
          (f:num->real) (n:num) = (y:real) /\
          (y:real) =
          (sum:(num->bool)->(num->real)->real)
          {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
          (\(x:num).
               (real_mul:real->real->real) ((mobius:num->real) (x:num))
               ((sum:(num->bool)->(num->real)->real)
                {(d:num) | (num_divides:num->num->bool) (d:num)
                           ((n:num) DIV (x:num))}
               (f:num->real))) [46]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "sum {d | d divides n} (\\d. f(d) * (if n DIV d = 1 then &1 else &0))")),4,3,13,45;
      (f:num->real) (n:num) =
      (sum:(num->bool)->(num->real)->real)
      {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
      (\(x:num).
           (real_mul:real->real->real) ((mobius:num->real) (x:num))
           ((sum:(num->bool)->(num->real)->real)
            {(d:num) | (num_divides:num->num->bool) (d:num)
                       ((n:num) DIV (x:num))}
           (f:num->real))) [47]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC EQ_TRANS),4,3,13,46;
      (f:num->real) (n:num) =
      (sum:(num->bool)->(num->real)->real)
      {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)}
      (\(d:num).
           (real_mul:real->real->real) ((mobius:num->real) (d:num))
           ((g:num->real) ((n:num) DIV (d:num)))) [48]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [LE_1]),4,3,13,47;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),4,3,13,48;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "!d. d divides n ==> ~(n DIV d = 0)") ASSUME_TAC),4,3,5,12;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

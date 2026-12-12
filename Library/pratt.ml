(* ========================================================================= *)
(* HOL primality proving procedure, based on Pratt certificates.             *)
(* ========================================================================= *)

needs "Library/prime.ml";;

prioritize_num();;

let num_0 = num 0;;
let num_1 = num 1;;
let num_2 = num 2;;

(* ------------------------------------------------------------------------- *)
(* Mostly for compatibility. Should eliminate this eventually.               *)
(* ------------------------------------------------------------------------- *)

let nat_mod_lemma = Miz3_inline.prove
 (`!x y n:num. (x == y) (mod n) /\ y <= x ==> ?q. x = y + n * q`,
  ("@binding:Library/pratt.ml:17:4:nat_mod_lemma:0", {miz|!(x:num) (y:num) (n:num).
    ((x:num) == (y:num)) ((num_mod:num->num->num->bool) (n:num)) /\
    (y:num) <= (x:num)
    ==> (?(q:num). (x:num) = (y:num) + (n:num) * (q:num)) [1]
proof
  let x y n be num;
  (y:num) <= (x:num)
  ==> ((int_of_num:num->int)(x:num) == (int_of_num:num->int)(y:num))
      ((int_mod:int->int->int->bool) ((int_of_num:num->int)(n:num)))
  ==> (?(q:num). (x:num) = (y:num) + (n:num) * (q:num)) [2]
  proof
    assume (y:num) <= (x:num) [3];
    (int_divides:int->int->bool) ((int_of_num:num->int)(n:num))
    ((int_of_num:num->int)((x:num) - (y:num)))
    ==> (?(q:num). (x:num) - (y:num) = (n:num) * (q:num)) [4]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [GSYM num_divides; divides]),3;
    (int_divides:int->int->bool) ((int_of_num:num->int)(n:num))
    ((int_sub:int->int->int) ((int_of_num:num->int)(x:num))
    ((int_of_num:num->int)(y:num)))
    ==> (?(q:num). (x:num) = (y:num) + (n:num) * (q:num)) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC
  [INT_OF_NUM_SUB;
  ARITH_RULE (parse_term "x <= y ==> (y:num = x + d <=> y - x = d)")]),3,4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC
  [INTEGER_RULE (parse_term "(x == y) (mod &n) <=> &n divides (x - y)")]),3,5;
  ((int_of_num:num->int)(x:num) == (int_of_num:num->int)(y:num))
  ((int_mod:int->int->int->bool) ((int_of_num:num->int)(n:num))) /\
  (y:num) <= (x:num)
  ==> (?(q:num). (x:num) = (y:num) + (n:num) * (q:num)) [6]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [num_congruent]),6;
|miz}));;

let nat_mod = Miz3_inline.prove
 (`!x y n:num. (mod n) x y <=> ?q1 q2. x + n * q1 = y + n * q2`,
  ("@binding:Library/pratt.ml:27:4:nat_mod:0", {miz|!(x:num) (y:num) (n:num).
    (num_mod:num->num->num->bool) (n:num) (x:num) (y:num) =
    (?(q1:num) (q2:num).
         (x:num) + (n:num) * (q1:num) = (y:num) + (n:num) * (q2:num)) [1]
proof
  let x y n be num;
  ((x:num) == (y:num)) ((num_mod:num->num->num->bool) (n:num)) /\
  (y:num) <= (x:num)
  ==> (?(q1:num) (q2:num).
           (x:num) + (n:num) * (q1:num) = (y:num) + (n:num) * (q2:num)) [2]
    by MESON_TAC [nat_mod_lemma; ARITH_RULE (parse_term "x + y * 0 = x")];
  ((y:num) == (x:num)) ((num_mod:num->num->num->bool) (n:num)) /\
  (x:num) <= (y:num)
  ==> (?(q1:num) (q2:num).
           (x:num) + (n:num) * (q1:num) = (y:num) + (n:num) * (q2:num)) [3]
    from MESON_TAC [nat_mod_lemma; ARITH_RULE (parse_term "x + y * 0 = x")];
  ((x:num) == (y:num)) ((num_mod:num->num->num->bool) (n:num)) /\
  (x:num) <= (y:num)
  ==> (?(q1:num) (q2:num).
           (x:num) + (n:num) * (q1:num) = (y:num) + (n:num) * (q2:num)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC
  [NUMBER_RULE (parse_term "(x:num == y) (mod n) <=> (y == x) (mod n)")]),3;
  ((x:num) == (y:num)) ((num_mod:num->num->num->bool) (n:num)) /\
  (y:num) <= (x:num) \/
  ((x:num) == (y:num)) ((num_mod:num->num->num->bool) (n:num)) /\
  (x:num) <= (y:num)
  ==> (?(q1:num) (q2:num).
           (x:num) + (n:num) * (q1:num) = (y:num) + (n:num) * (q2:num)) [5]
    by MIZ3_HOL_BRANCHES [] 2 (DISCH_THEN (DISJ_CASES_THEN MP_TAC)),2,4;
  (x:num) <= (y:num) \/ (y:num) <= (x:num)
  ==> ((x:num) == (y:num)) ((num_mod:num->num->num->bool) (n:num))
  ==> (?(q1:num) (q2:num).
           (x:num) + (n:num) * (q1:num) = (y:num) + (n:num) * (q2:num)) [6]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [TAUT (parse_term "a \\/ b ==> c ==> d <=> (c /\\ b) \\/ (c /\\ a) ==> d")]),5;
  ((x:num) == (y:num)) ((num_mod:num->num->num->bool) (n:num))
  ==> (?(q1:num) (q2:num).
           (x:num) + (n:num) * (q1:num) = (y:num) + (n:num) * (q2:num)) [7]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPECL [parse_term "x:num"; parse_term "y:num"] LE_CASES)),6;
  (?(q1:num) (q2:num).
       (x:num) + (n:num) * (q1:num) = (y:num) + (n:num) * (q2:num))
  ==> ((x:num) == (y:num)) ((num_mod:num->num->num->bool) (n:num)) [8]
    from NUMBER_TAC;
  ((x:num) == (y:num)) ((num_mod:num->num->num->bool) (n:num)) =
  (?(q1:num) (q2:num).
       (x:num) + (n:num) * (q1:num) = (y:num) + (n:num) * (q2:num)) [9]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),7,8;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM cong]),9;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Lemmas about previously defined terms.                                    *)
(* ------------------------------------------------------------------------- *)

let PRIME = Miz3_inline.prove
 (`!p. prime p <=>
       ~(p = 0) /\ ~(p = 1) /\ !m. 0 < m /\ m < p ==> coprime(p,m)`,
  ("@binding:Library/pratt.ml:43:4:PRIME:0", {miz|!(p:num).
    (prime:num->bool) (p:num) =
    (~((p:num) = 0) /\
     ~((p:num) = 1) /\
     (!(m:num).
          0 < (m:num) /\ (m:num) < (p:num)
          ==> (num_coprime:num#num->bool) ((p:num),(m:num)))) [1]
proof
  let p be num;
  (p:num) = 0
  ==> (prime:num->bool) (p:num) =
      (~((p:num) = 0) /\
       ~((p:num) = 1) /\
       (!(m:num).
            0 < (m:num) /\ (m:num) < (p:num)
            ==> (num_coprime:num#num->bool) ((p:num),(m:num)))) [2]
  proof
    assume (p:num) = 0 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [PRIME_0]),3;
  ~((p:num) = 0)
  ==> (prime:num->bool) (p:num) =
      (~((p:num) = 0) /\
       ~((p:num) = 1) /\
       (!(m:num).
            0 < (m:num) /\ (m:num) < (p:num)
            ==> (num_coprime:num#num->bool) ((p:num),(m:num)))) [4]
  proof
    assume ~((p:num) = 0) [5];
    (p:num) = 1
    ==> (prime:num->bool) (p:num) =
        (~((p:num) = 1) /\
         (!(m:num).
              0 < (m:num) /\ (m:num) < (p:num)
              ==> (num_coprime:num#num->bool) ((p:num),(m:num)))) [6]
    proof
      assume (p:num) = 1 [7];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [PRIME_1]),5,7;
    ~((p:num) = 1)
    ==> (prime:num->bool) (p:num) =
        (~((p:num) = 1) /\
         (!(m:num).
              0 < (m:num) /\ (m:num) < (p:num)
              ==> (num_coprime:num#num->bool) ((p:num),(m:num)))) [8]
    proof
      assume ~((p:num) = 1) [9];
      (!(n:num).
           (n:num) = 1 \/
           (num_divides:num->num->bool) (p:num) (n:num) \/
           (num_coprime:num#num->bool) ((p:num),(n:num)))
      ==> (!(m:num).
               0 < (m:num) /\ (m:num) < (p:num)
               ==> (num_coprime:num#num->bool) ((p:num),(m:num))) [10]
      proof
        assume !(n:num).
                   (n:num) = 1 \/
                   (num_divides:num->num->bool) (p:num) (n:num) \/
                   (num_coprime:num#num->bool) ((p:num),(n:num)) [11];
        !(m:num).
            0 < (m:num) /\ (m:num) < (p:num)
            ==> (num_coprime:num#num->bool) ((p:num),(m:num)) [12]
        proof
          let m be num;
          (m:num) < (p:num)
          ==> 0 < (m:num)
          ==> (num_coprime:num#num->bool) ((p:num),(m:num)) [13]
          proof
            assume (m:num) < (p:num) [14];
            assume 0 < (m:num) [15];
            (m:num) = 1
            ==> (num_coprime:num#num->bool) ((p:num),(m:num)) [16]
            proof
              assume (m:num) = 1 [17];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [COPRIME_1]),5,9,15,14,17;
            (num_divides:num->num->bool) (p:num) (m:num)
            ==> (num_coprime:num#num->bool) ((p:num),(m:num)) [18]
            proof
              assume (num_divides:num->num->bool) (p:num) (m:num) [19];
              (num_coprime:num#num->bool) ((p:num),(m:num)) [20]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [NOT_LT; LT_REFL; DIVIDES_LE]),5,9,15,14,19;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [COPRIME_1]),5,9,15,14,19,20;
            (m:num) = 1 \/
            (num_divides:num->num->bool) (p:num) (m:num) \/
            (num_coprime:num#num->bool) ((p:num),(m:num))
            ==> (num_coprime:num#num->bool) ((p:num),(m:num)) [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (STRIP_TAC),5,9,15,14,16,18;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "m:num")))),5,9,11,15,14,21;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),5,9,11,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "m:num")),5,9,11,12;
      (prime:num->bool) (p:num)
      ==> (!(m:num).
               0 < (m:num) /\ (m:num) < (p:num)
               ==> (num_coprime:num#num->bool) ((p:num),(m:num))) [22]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP PRIME_COPRIME))),5,9,10;
      !(q:num).
          (prime:num->bool) (q:num) /\
          (num_divides:num->num->bool) (q:num) (p:num)
          ==> (!(m:num).
                   0 < (m:num) /\ (m:num) < (p:num)
                   ==> (num_coprime:num#num->bool) ((p:num),(m:num)))
          ==> (prime:num->bool) (p:num) [23]
      proof
        let q be num;
        (!(m:num).
             0 < (m:num) /\ (m:num) < (p:num)
             ==> (num_coprime:num#num->bool) ((p:num),(m:num)))
        ==> (num_divides:num->num->bool) (q:num) (p:num)
        ==> (prime:num->bool) (q:num)
        ==> (prime:num->bool) (p:num) [24]
        proof
          assume !(m:num).
                     0 < (m:num) /\ (m:num) < (p:num)
                     ==> (num_coprime:num#num->bool) ((p:num),(m:num)) [25];
          assume (num_divides:num->num->bool) (q:num) (p:num) [26];
          assume (prime:num->bool) (q:num) [27];
          ~((q:num) = 1) [28]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [PRIME_1]),5,9,27,26;
          ~((num_divides:num->num->bool) (q:num) (p:num) /\
            (num_divides:num->num->bool) (q:num) (q:num)
            ==> (q:num) = 1) [29]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [DIVIDES_REFL]),5,9,27,26,28;
          ?(d:num).
              ~((num_divides:num->num->bool) (d:num) (p:num) /\
                (num_divides:num->num->bool) (d:num) (q:num)
                ==> (d:num) = 1) [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "q:num")),5,9,27,26,29;
          ~(num_coprime:num#num->bool) ((p:num),(q:num)) [31]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [coprime; NOT_FORALL_THM]),5,9,27,26,30;
          (p:num) = (q:num)
          ==> (q:num) <= (p:num)
          ==> ~(~(0 = (q:num)) /\
                (q:num) <= (p:num) /\
                ~((q:num) = (p:num)))
          ==> (prime:num->bool) (p:num) [32]
          proof
            assume (p:num) = (q:num) [33];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,9,27,26,33;
          ~((p:num) = (q:num))
          ==> (q:num) <= (p:num)
          ==> ~(~(0 = (q:num)) /\
                (q:num) <= (p:num) /\
                ~((q:num) = (p:num)))
          ==> (prime:num->bool) (p:num) [34]
          proof
            assume ~((p:num) = (q:num)) [35];
            (q:num) <= (p:num)
            ==> 0 = (q:num)
            ==> (prime:num->bool) (p:num) [36]
            proof
              assume (q:num) <= (p:num) [37];
              0 <= (p:num)
              ==> ~((p:num) = 0)
              ==> (num_divides:num->num->bool) 0 (p:num)
              ==> (prime:num->bool) 0
              ==> (prime:num->bool) (p:num) [38]
              proof
                assume 0 <= (p:num) [39];
                assume ~((p:num) = 0) [40];
                assume (num_divides:num->num->bool) 0 (p:num) [41];
                assume (prime:num->bool) 0 [42];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIVIDES_ZERO]),40,9,42,41,40,39;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST_ALL_TAC SYM)),5,9,27,26,35,37,38;
            (q:num) <= (p:num)
            ==> ~(~(0 = (q:num)) /\ (q:num) <= (p:num))
            ==> (prime:num->bool) (p:num) [43]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC []),5,9,27,26,35,36;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,9,27,26,35,43;
          (q:num) <= (p:num)
          ==> ~(~(0 = (q:num)) /\
                (q:num) <= (p:num) /\
                ~((q:num) = (p:num)))
          ==> (prime:num->bool) (p:num) [44]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "p:num = q")),5,9,27,26,32,34;
          (q:num) <= (p:num) \/ (p:num) = 0
          ==> ~(0 < (q:num) /\ (q:num) < (p:num))
          ==> (prime:num->bool) (p:num) [45]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LT_LE; LE_0]),5,9,27,26,44;
          ~(0 < (q:num) /\ (q:num) < (p:num))
          ==> (prime:num->bool) (p:num) [46]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP DIVIDES_LE))),5,9,27,26,45;
          (0 < (q:num) /\ (q:num) < (p:num)
           ==> (num_coprime:num#num->bool) ((p:num),(q:num)))
          ==> (prime:num->bool) (p:num) [47]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(coprime(p,q))") (fun th -> REWRITE_TAC [th])),5,9,27,26,31,46;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "q:num")))),5,9,27,26,25,47;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT STRIP_TAC),5,9,24;
      (!(m:num).
           0 < (m:num) /\ (m:num) < (p:num)
           ==> (num_coprime:num#num->bool) ((p:num),(m:num)))
      ==> (prime:num->bool) (p:num) [48]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "q:num") MP_TAC) (MATCH_MP PRIME_FACTOR))),5,9,23;
      (prime:num->bool) (p:num) =
      (!(m:num).
           0 < (m:num) /\ (m:num) < (p:num)
           ==> (num_coprime:num#num->bool) ((p:num),(m:num))) [49]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (EQ_TAC),5,9,22,48;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [PRIME_1]),5,9,49;
    (prime:num->bool) (p:num) =
    (~((p:num) = 1) /\
     (!(m:num).
          0 < (m:num) /\ (m:num) < (p:num)
          ==> (num_coprime:num#num->bool) ((p:num),(m:num)))) [50]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "p = 1")),5,6,8;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [PRIME_0]),5,50;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "p = 0")),2,4;
|miz}));;

let FINITE_NUMBER_SEGMENT = Miz3_inline.prove
 (`!n. { m | 0 < m /\ m < n } HAS_SIZE (n - 1)`,
  ("@binding:Library/pratt.ml:66:4:FINITE_NUMBER_SEGMENT:0", {miz|!(n:num).
    {(m:num) | 0 < (m:num) /\ (m:num) < (n:num)} HAS_SIZE (n:num) - 1 [1]
proof
  {(m:num) | 0 < (m:num) /\ (m:num) < 0} = {} [2]
    by REWRITE_TAC [EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY; LT];
  0 = 0 - 1 [3] from CONV_TAC NUM_REDUCE_CONV;
  ((((HAS_SIZE) :(num->bool)->num->bool) (EMPTY :num->bool))
   ((((-) :num->num->num) ((NUMERAL :num->num) (_0 :num)))
    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [HAS_SIZE; FINITE_RULES; CARD_CLAUSES]),3;
  {(m:num) | 0 < (m:num) /\ (m:num) < 0} HAS_SIZE 0 - 1 [5]
    by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN (parse_term "{m | 0 < m /\\ m < 0} = EMPTY") SUBST1_TAC),2,4;
  !(n:num).
      {(m:num) | 0 < (m:num) /\ (m:num) < (n:num)} HAS_SIZE (n:num) - 1
      ==> {(m:num) | 0 < (m:num) /\ (m:num) < (SUC:num->num) (n:num)} HAS_SIZE
          (SUC:num->num) (n:num) - 1 [6]
  proof
    let n be num;
    assume {(m:num) | 0 < (m:num) /\ (m:num) < (n:num)} HAS_SIZE
           (n:num) - 1 [7];
    (n:num) = 0
    ==> {(m:num) | 0 < (m:num) /\ (m:num) < (SUC:num->num) (n:num)} HAS_SIZE
        (SUC:num->num) (n:num) - 1 [8]
    proof
      assume (n:num) = 0 [9];
      !(x:num). ~(0 < (x:num) /\ (x:num) < (SUC:num->num) 0) [10]
        by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),7,9;
      {(m:num) | 0 < (m:num) /\ (m:num) < (SUC:num->num) (n:num)} = {} [11]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY]),7,9,10;
      ((((HAS_SIZE) :(num->bool)->num->bool) (EMPTY :num->bool))
       ((NUMERAL :num->num) (_0 :num))) [12]
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [HAS_SIZE_0]),7,9;
      ((((HAS_SIZE) :(num->bool)->num->bool) (EMPTY :num->bool))
       ((((-) :num->num->num)
         ((SUC :num->num) ((NUMERAL :num->num) (_0 :num))))
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))) [13]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC NUM_REDUCE_CONV),7,9,12;
      ((((HAS_SIZE) :(num->bool)->num->bool) (EMPTY :num->bool))
       ((((-) :num->num->num) ((SUC :num->num) (n :num)))
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))) [14]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),7,9,13;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "{m | 0 < m /\\ m < SUC n} = EMPTY") SUBST1_TAC),7,9,11,14;
    ~((n:num) = 0)
    ==> {(m:num) | 0 < (m:num) /\ (m:num) < (SUC:num->num) (n:num)} HAS_SIZE
        (SUC:num->num) (n:num) - 1 [15]
    proof
      assume ~((n:num) = 0) [16];
      ~((n:num) = 0)
      ==> (!(x:num).
               (0 < (x:num) /\ (x:num) < (SUC:num->num) (n:num)) =
               ((x:num) = (n:num) \/ 0 < (x:num) /\ (x:num) < (n:num))) [17]
        by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),7;
      !(x:num).
          (0 < (x:num) /\ (x:num) < (SUC:num->num) (n:num)) =
          ((x:num) = (n:num) \/ 0 < (x:num) /\ (x:num) < (n:num)) [18]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "~(n = 0)")),7,16,17;
      {(m:num) | 0 < (m:num) /\ (m:num) < (SUC:num->num) (n:num)} =
      (n:num) INSERT {(m:num) | 0 < (m:num) /\ (m:num) < (n:num)} [19]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_INSERT]),7,16,18;
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((FINITE :(num->bool)->bool)
           ((GSPEC :(num->bool)->num->bool)
            (\(v :num).
             (((?) :(num->bool)->bool)
              (\(m :num).
               ((((SETSPEC :num->bool->num->bool) (v :num))
                 ((((/\) :bool->bool->bool)
                   ((((<) :num->num->bool)
                     ((NUMERAL :num->num) (_0 :num))) (m :num)))
                  ((((<) :num->num->bool) (m :num)) (n :num))))
                (m :num))))))))
         ((((=) :num->num->bool)
           ((CARD :(num->bool)->num)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(m :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((((/\) :bool->bool->bool)
                    ((((<) :num->num->bool)
                      ((NUMERAL :num->num) (_0 :num))) (m :num)))
                   ((((<) :num->num->bool) (m :num)) (n :num))))
                 (m :num))))))))
          ((((-) :num->num->num) (n :num))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
       ((((==>) :bool->bool->bool)
         (((~) :bool->bool)
          ((((=) :num->num->bool) (n :num))
           ((NUMERAL :num->num) (_0 :num)))))
        ((((=) :num->num->bool)
          ((((COND :bool->num->num->num)
             ((((IN) :num->(num->bool)->bool) (n :num))
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(m :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((((/\) :bool->bool->bool)
                      ((((<) :num->num->bool)
                        ((NUMERAL :num->num) (_0 :num))) (m :num)))
                     ((((<) :num->num->bool) (m :num)) (n :num))))
                   (m :num))))))))
            ((((-) :num->num->num) (n :num))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
           ((SUC :num->num)
            ((((-) :num->num->num) (n :num))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
         ((((-) :num->num->num) ((SUC :num->num) (n :num)))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))) [20]
      proof
        assume ((((/\) :bool->bool->bool)
                 ((FINITE :(num->bool)->bool)
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(num->bool)->bool)
                     (\(m :num).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        ((((/\) :bool->bool->bool)
                          ((((<) :num->num->bool)
                            ((NUMERAL :num->num) (_0 :num))) (m :num)))
                         ((((<) :num->num->bool) (m :num)) (n :num))))
                       (m :num))))))))
                ((((=) :num->num->bool)
                  ((CARD :(num->bool)->num)
                   ((GSPEC :(num->bool)->num->bool)
                    (\(v :num).
                     (((?) :(num->bool)->bool)
                      (\(m :num).
                       ((((SETSPEC :num->bool->num->bool) (v :num))
                         ((((/\) :bool->bool->bool)
                           ((((<) :num->num->bool)
                             ((NUMERAL :num->num) (_0 :num))) (m :num)))
                          ((((<) :num->num->bool) (m :num)) (n :num))))
                        (m :num))))))))
                 ((((-) :num->num->num) (n :num))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))) [21];
        ~((n:num) = 0)
        ==> (SUC:num->num) ((n:num) - 1) = (SUC:num->num) (n:num) - 1 [22]
          by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),21;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_ELIM_THM; LT_REFL]),21,22;
      ((((==>) :bool->bool->bool)
        ((((HAS_SIZE) :(num->bool)->num->bool)
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(m :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((((/\) :bool->bool->bool)
                  ((((<) :num->num->bool)
                    ((NUMERAL :num->num) (_0 :num))) (m :num)))
                 ((((<) :num->num->bool) (m :num)) (n :num))))
               (m :num)))))))
         ((((-) :num->num->num) (n :num))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
       ((((==>) :bool->bool->bool)
         (((~) :bool->bool)
          ((((=) :num->num->bool) (n :num))
           ((NUMERAL :num->num) (_0 :num)))))
        ((((HAS_SIZE) :(num->bool)->num->bool)
          ((((INSERT) :num->(num->bool)->num->bool) (n :num))
           ((GSPEC :(num->bool)->num->bool)
            (\(v :num).
             (((?) :(num->bool)->bool)
              (\(m :num).
               ((((SETSPEC :num->bool->num->bool) (v :num))
                 ((((/\) :bool->bool->bool)
                   ((((<) :num->num->bool)
                     ((NUMERAL :num->num) (_0 :num))) (m :num)))
                  ((((<) :num->num->bool) (m :num)) (n :num))))
                (m :num))))))))
         ((((-) :num->num->num) ((SUC :num->num) (n :num)))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))) [23]
        by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [FINITE_RULES; HAS_SIZE; CARD_CLAUSES]),20;
      ~((n:num) = 0)
      ==> (n:num) INSERT {(m:num) | 0 < (m:num) /\ (m:num) < (n:num)} HAS_SIZE
          (SUC:num->num) (n:num) - 1 [24]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),7,23;
      (n:num) INSERT {(m:num) | 0 < (m:num) /\ (m:num) < (n:num)} HAS_SIZE
      (SUC:num->num) (n:num) - 1 [25]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "~(n = 0)")),7,16,24;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term "{m | 0 < m /\\ m < SUC n} = n INSERT {m | 0 < m /\\ m < n}")
  SUBST1_TAC),7,16,19,25;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n = 0")),7,8,15;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),5,6;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Congruences.                                                              *)
(* ------------------------------------------------------------------------- *)

let CONG_MOD_0 = Miz3_inline.prove
 (`!x y. (x == y) (mod 0) <=> (x = y)`,
  ("@binding:Library/pratt.ml:93:4:CONG_MOD_0:0", {miz|!(x:num) (y:num).
    ((x:num) == (y:num)) ((num_mod:num->num->num->bool) 0) =
    (x:num) =
    (y:num) [1] by NUMBER_TAC;
|miz}));;

let CONG_MOD_1 = Miz3_inline.prove
 (`!x y. (x == y) (mod 1)`,
  ("@binding:Library/pratt.ml:97:4:CONG_MOD_1:0", {miz|!(x:num) (y:num).
    ((x:num) == (y:num)) ((num_mod:num->num->num->bool) 1) [1] by NUMBER_TAC;
|miz}));;

let CONG_0 = Miz3_inline.prove
 (`!x n. ((x == 0) (mod n) <=> n divides x)`,
  ("@binding:Library/pratt.ml:101:4:CONG_0:0", {miz|!(x:num) (n:num).
    ((x:num) == 0) ((num_mod:num->num->num->bool) (n:num)) =
    (num_divides:num->num->bool) (n:num) (x:num) [1] by NUMBER_TAC;
|miz}));;

let CONG_SUB_CASES = Miz3_inline.prove
 (`!x y n. (x == y) (mod n) <=>
           if x <= y then (y - x == 0) (mod n)
           else (x - y == 0) (mod n)`,
  ("@binding:Library/pratt.ml:105:4:CONG_SUB_CASES:0", {miz|!(x:num) (y:num) (n:num).
    ((x:num) == (y:num)) ((num_mod:num->num->num->bool) (n:num)) =
    (if (x:num) <= (y:num)
     then ((y:num) - (x:num) == 0)
          ((num_mod:num->num->num->bool) (n:num))
     else ((x:num) - (y:num) == 0)
          ((num_mod:num->num->num->bool) (n:num))) [1]
proof
  let x y n be num;
  (x:num) <= (y:num)
  ==> (?(q1:num) (q2:num).
           (x:num) + (n:num) * (q1:num) = (y:num) + (n:num) * (q2:num)) =
      (?(q1:num) (q2:num).
           (y:num) - (x:num) + (n:num) * (q1:num) =
           0 + (n:num) * (q2:num)) [2]
  proof
    assume (x:num) <= (y:num) [3];
    !(q2:num) (q1:num).
        ((x:num) + (n:num) * (q1:num) = (y:num) + (n:num) * (q2:num)) =
        (y:num) - (x:num) + (n:num) * (q2:num) =
        0 + (n:num) * (q1:num) [4]
    proof
      let q2 q1 be num;
      (x:num) <= (y:num)
      ==> ((x:num) + (n:num) * (q1:num) = (y:num) + (n:num) * (q2:num)) =
          (y:num) - (x:num) + (n:num) * (q2:num) =
          0 + (n:num) * (q1:num) [5] from ARITH_TAC;
    qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),3,5;
    (?(q2:num) (q1:num).
         (x:num) + (n:num) * (q1:num) = (y:num) + (n:num) * (q2:num)) =
    (?(q1:num) (q2:num).
         (y:num) - (x:num) + (n:num) * (q1:num) =
         0 + (n:num) * (q2:num)) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT (then_ AP_TERM_TAC ABS_TAC)),3,4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC LAND_CONV [SWAP_EXISTS_THM]),3,6;
  ~((x:num) <= (y:num))
  ==> (?(q1:num) (q2:num).
           (x:num) + (n:num) * (q1:num) = (y:num) + (n:num) * (q2:num)) =
      (?(q1:num) (q2:num).
           (x:num) - (y:num) + (n:num) * (q1:num) =
           0 + (n:num) * (q2:num)) [7]
  proof
    assume ~((x:num) <= (y:num)) [8];
    !(q1:num) (q2:num).
        ((x:num) + (n:num) * (q1:num) = (y:num) + (n:num) * (q2:num)) =
        (x:num) - (y:num) + (n:num) * (q1:num) =
        0 + (n:num) * (q2:num) [9]
    proof
      let q1 q2 be num;
      ~((x:num) <= (y:num))
      ==> ((x:num) + (n:num) * (q1:num) = (y:num) + (n:num) * (q2:num)) =
          (x:num) - (y:num) + (n:num) * (q1:num) =
          0 + (n:num) * (q2:num) [10] from ARITH_TAC;
    qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),8,10;
    (?(q1:num) (q2:num).
         (x:num) + (n:num) * (q1:num) = (y:num) + (n:num) * (q2:num)) =
    (?(q1:num) (q2:num).
         (x:num) - (y:num) + (n:num) * (q1:num) =
         0 + (n:num) * (q2:num)) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT (then_ AP_TERM_TAC ABS_TAC)),8,9;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),8,11;
  (?(q1:num) (q2:num).
       (x:num) + (n:num) * (q1:num) = (y:num) + (n:num) * (q2:num)) =
  (if (x:num) <= (y:num)
   then ?(q1:num) (q2:num).
            (y:num) - (x:num) + (n:num) * (q1:num) =
            0 + (n:num) * (q2:num)
   else ?(q1:num) (q2:num).
            (x:num) - (y:num) + (n:num) * (q1:num) =
            0 + (n:num) * (q2:num)) [12]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [cong; nat_mod]),12;
|miz}));;

let CONG_MULT_LCANCEL = Miz3_inline.prove
 (`!a n x y. coprime(a,n) /\ (a * x == a * y) (mod n) ==> (x == y) (mod n)`,
  ("@binding:Library/pratt.ml:115:4:CONG_MULT_LCANCEL:0", {miz|!(a:num) (n:num) (x:num) (y:num).
    (num_coprime:num#num->bool) ((a:num),(n:num)) /\
    ((a:num) * (x:num) == (a:num) * (y:num))
    ((num_mod:num->num->num->bool) (n:num))
    ==> ((x:num) == (y:num)) ((num_mod:num->num->num->bool) (n:num)) [1]
proof
  !(a:num) (x:num) (y:num) (n:num).
      (num_coprime:num#num->bool) ((a:num),(n:num)) /\
      ((a:num) * (x:num) == (a:num) * (y:num))
      ((num_mod:num->num->num->bool) (n:num))
      ==> ((x:num) == (y:num)) ((num_mod:num->num->num->bool) (n:num)) [2]
  proof
    let a x y n be num;
    (a:num) = 0
    ==> (num_coprime:num#num->bool) ((a:num),(n:num)) /\
        ((a:num) * (x:num) == (a:num) * (y:num))
        ((num_mod:num->num->num->bool) (n:num))
    ==> ((x:num) == (y:num)) ((num_mod:num->num->num->bool) (n:num)) [3]
    proof
      assume (a:num) = 0 [4];
      (n:num) = 1 /\
      (0 * (x:num) == 0 * (y:num))
      ((num_mod:num->num->num->bool) (n:num))
      ==> ((x:num) == (y:num)) ((num_mod:num->num->num->bool) (n:num)) [5]
        by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [CONG_MOD_1]),4;
      (num_coprime:num#num->bool) ((n:num),(a:num)) /\
      ((a:num) * (x:num) == (a:num) * (y:num))
      ((num_mod:num->num->num->bool) (n:num))
      ==> ((x:num) == (y:num)) ((num_mod:num->num->num->bool) (n:num)) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [COPRIME_0]),4,5;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [COPRIME_SYM]),4,6;
    ~((a:num) = 0)
    ==> (num_coprime:num#num->bool) ((a:num),(n:num)) /\
        ((a:num) * (x:num) == (a:num) * (y:num))
        ((num_mod:num->num->num->bool) (n:num))
    ==> ((x:num) == (y:num)) ((num_mod:num->num->num->bool) (n:num)) [7]
    proof
      assume ~((a:num) = 0) [8];
      (num_coprime:num#num->bool) ((a:num),(n:num))
      ==> ((a:num) * (x:num) == (a:num) * (y:num))
          ((num_mod:num->num->num->bool) (n:num))
      ==> ((x:num) == (y:num)) ((num_mod:num->num->num->bool) (n:num)) [9]
      proof
        assume (num_coprime:num#num->bool) ((a:num),(n:num)) [10];
        (x:num) <= (y:num)
        ==> (num_divides:num->num->bool) (n:num)
            ((a:num) * ((y:num) - (x:num)))
        ==> (if (T:bool)
             then (num_divides:num->num->bool) (n:num)
                  ((y:num) - (x:num))
             else (num_divides:num->num->bool) (n:num)
                  ((x:num) - (y:num))) [11]
        proof
          assume (x:num) <= (y:num) [12];
          (num_divides:num->num->bool) (n:num)
          ((a:num) * ((y:num) - (x:num)))
          ==> (num_divides:num->num->bool) (n:num) ((y:num) - (x:num)) [13]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [COPRIME_DIVPROD; COPRIME_SYM]),8,10,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),8,10,12,13;
        ~((x:num) <= (y:num))
        ==> (num_divides:num->num->bool) (n:num)
            ((a:num) * ((x:num) - (y:num)))
        ==> (if (F:bool)
             then (num_divides:num->num->bool) (n:num)
                  ((y:num) - (x:num))
             else (num_divides:num->num->bool) (n:num)
                  ((x:num) - (y:num))) [14]
        proof
          assume ~((x:num) <= (y:num)) [15];
          (num_divides:num->num->bool) (n:num)
          ((a:num) * ((x:num) - (y:num)))
          ==> (num_divides:num->num->bool) (n:num) ((x:num) - (y:num)) [16]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [COPRIME_DIVPROD; COPRIME_SYM]),8,10,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),8,10,15,16;
        (if (x:num) <= (y:num)
         then (num_divides:num->num->bool) (n:num)
              ((a:num) * ((y:num) - (x:num)))
         else (num_divides:num->num->bool) (n:num)
              ((a:num) * ((x:num) - (y:num))))
        ==> (if (x:num) <= (y:num)
             then (num_divides:num->num->bool) (n:num)
                  ((y:num) - (x:num))
             else (num_divides:num->num->bool) (n:num)
                  ((x:num) - (y:num))) [17]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),8,10,11,14;
        (if (x:num) <= (y:num)
         then ((a:num) * (y:num) - (a:num) * (x:num) == 0)
              ((num_mod:num->num->num->bool) (n:num))
         else ((a:num) * (x:num) - (a:num) * (y:num) == 0)
              ((num_mod:num->num->num->bool) (n:num)))
        ==> (if (x:num) <= (y:num)
             then ((y:num) - (x:num) == 0)
                  ((num_mod:num->num->num->bool) (n:num))
             else ((x:num) - (y:num) == 0)
                  ((num_mod:num->num->num->bool) (n:num))) [18]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM LEFT_SUB_DISTRIB; CONG_0]),8,10,17;
        (if (a:num) * (x:num) <= (a:num) * (y:num)
         then ((a:num) * (y:num) - (a:num) * (x:num) == 0)
              ((num_mod:num->num->num->bool) (n:num))
         else ((a:num) * (x:num) - (a:num) * (y:num) == 0)
              ((num_mod:num->num->num->bool) (n:num)))
        ==> (if (x:num) <= (y:num)
             then ((y:num) - (x:num) == 0)
                  ((num_mod:num->num->num->bool) (n:num))
             else ((x:num) - (y:num) == 0)
                  ((num_mod:num->num->num->bool) (n:num))) [19]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [LE_MULT_LCANCEL]),8,10,18;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [CONG_SUB_CASES]),8,10,19;
      (num_coprime:num#num->bool) ((a:num),(n:num)) /\
      ((a:num) * (x:num) == (a:num) * (y:num))
      ((num_mod:num->num->num->bool) (n:num))
      ==> ((x:num) == (y:num)) ((num_mod:num->num->num->bool) (n:num)) [20]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),8,9;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),8,20;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "a = 0")),3,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let CONG_REFL = Miz3_inline.prove
 (`!x n. (x == x) (mod n)`,
  ("@binding:Library/pratt.ml:127:4:CONG_REFL:0", {miz|!(x:num) (n:num).
    ((x:num) == (x:num)) ((num_mod:num->num->num->bool) (n:num)) [1] by MESON_TAC [cong; nat_mod; ADD_CLAUSES; MULT_CLAUSES];
|miz}));;

let CONG_SYM = Miz3_inline.prove
 (`!x y n. (x == y) (mod n) <=> (y == x) (mod n)`,
  ("@binding:Library/pratt.ml:131:4:CONG_SYM:0", {miz|!(x:num) (y:num) (n:num).
    ((x:num) == (y:num)) ((num_mod:num->num->num->bool) (n:num)) =
    ((y:num) == (x:num)) ((num_mod:num->num->num->bool) (n:num)) [1]
proof
  !(x:num) (y:num) (n:num).
      (?(q1:num) (q2:num).
           (x:num) + (n:num) * (q1:num) = (y:num) + (n:num) * (q2:num)) =
      (?(q1:num) (q2:num).
           (y:num) + (n:num) * (q1:num) = (x:num) + (n:num) * (q2:num)) [2]
    by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [cong; nat_mod]),2;
|miz}));;

let CONG_TRANS = Miz3_inline.prove
 (`!x y z n. (x == y) (mod n) /\ (y == z) (mod n) ==> (x == z) (mod n)`,
  ("@binding:Library/pratt.ml:135:4:CONG_TRANS:0", {miz|!(x:num) (y:num) (z:num) (n:num).
    ((x:num) == (y:num)) ((num_mod:num->num->num->bool) (n:num)) /\
    ((y:num) == (z:num)) ((num_mod:num->num->num->bool) (n:num))
    ==> ((x:num) == (z:num)) ((num_mod:num->num->num->bool) (n:num)) [1]
proof
  !(x:num) (y:num) (z:num) (n:num).
      (?(q1:num) (q2:num).
           (x:num) + (n:num) * (q1:num) = (y:num) + (n:num) * (q2:num)) /\
      (?(q1:num) (q2:num).
           (y:num) + (n:num) * (q1:num) = (z:num) + (n:num) * (q2:num))
      ==> (?(q1:num) (q2:num).
               (x:num) + (n:num) * (q1:num) =
               (z:num) + (n:num) * (q2:num)) [2]
    by MESON_TAC
  [ARITH_RULE
     (parse_term
        "(x + n * q1 = y + n * q2) /\\\n    (y + n * q3 = z + n * q4)\n    ==> (x + n * (q1 + q3) = z + n * (q2 + q4))")];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [cong; nat_mod]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Euler totient function.                                                   *)
(* ------------------------------------------------------------------------- *)

let phi = new_definition
  `phi(n) = CARD { m | 0 < m /\ m <= n /\ coprime(m,n) }`;;

let PHI_ALT = Miz3_inline.prove
 (`phi(n) = CARD { m | coprime(m,n) /\ m < n}`,
  ("@binding:Library/pratt.ml:150:4:PHI_ALT:0", {miz|parameter n be num;
(phi:num->num) (n:num) =
(CARD:(num->bool)->num)
{(m:num) | (num_coprime:num#num->bool) ((m:num),(n:num)) /\
           (m:num) < (n:num)} [1]
proof
  (n:num) = 0
  ==> (CARD:(num->bool)->num)
      {(m:num) | 0 < (m:num) /\
                 (m:num) <= (n:num) /\
                 (num_coprime:num#num->bool) ((m:num),(n:num))} =
      (CARD:(num->bool)->num)
      {(m:num) | (num_coprime:num#num->bool) ((m:num),(n:num)) /\
                 (m:num) < (n:num)} [2]
  proof
    assume (n:num) = 0 [3];
    !(x:num).
        (0 < (x:num) /\
         (x:num) <= 0 /\
         (num_coprime:num#num->bool) ((x:num),0)) =
        ((num_coprime:num#num->bool) ((x:num),0) /\ (x:num) < 0) [4]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC [LT; NOT_LT]),3;
    {(m:num) | 0 < (m:num) /\
               (m:num) <= (n:num) /\
               (num_coprime:num#num->bool) ((m:num),(n:num))} =
    {(m:num) | (num_coprime:num#num->bool) ((m:num),(n:num)) /\
               (m:num) < (n:num)} [5]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [EXTENSION; IN_ELIM_THM]),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),3,5;
  ~((n:num) = 0)
  ==> (CARD:(num->bool)->num)
      {(m:num) | 0 < (m:num) /\
                 (m:num) <= (n:num) /\
                 (num_coprime:num#num->bool) ((m:num),(n:num))} =
      (CARD:(num->bool)->num)
      {(m:num) | (num_coprime:num#num->bool) ((m:num),(n:num)) /\
                 (m:num) < (n:num)} [6]
  proof
    assume ~((n:num) = 0) [7];
    (n:num) = 1
    ==> (CARD:(num->bool)->num)
        {(m:num) | 0 < (m:num) /\
                   (m:num) <= (n:num) /\
                   (num_coprime:num#num->bool) ((m:num),(n:num))} =
        (CARD:(num->bool)->num)
        {(m:num) | (num_coprime:num#num->bool) ((m:num),(n:num)) /\
                   (m:num) < (n:num)} [8]
    proof
      assume (n:num) = 1 [9];
      !(x:num). (0 < (x:num) /\ (x:num) <= 1) = (x:num) = 1 [10]
      proof
        let x be num;
      qed by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),7,9;
      !(x:num). ((x:num) < 1) = (x:num) = 0 [11]
      proof
        let x be num;
      qed by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),7,9;
      (!(x:num). (0 < (x:num) /\ (x:num) <= 1) = (x:num) = 1) /\
      (!(x:num). ((x:num) < 1) = (x:num) = 0) [12]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (REPEAT STRIP_TAC),7,9,10,11;
      (!(x:num).
           (0 < (x:num) /\
            (x:num) <= 1 /\
            (num_coprime:num#num->bool) ((x:num),1)) =
           (x:num) =
           1) /\
      (!(x:num).
           ((num_coprime:num#num->bool) ((x:num),1) /\ (x:num) < 1) =
           (x:num) =
           0) [13]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [COPRIME_1]),7,9,12;
      {(m:num) | 0 < (m:num) /\
                 (m:num) <= (n:num) /\
                 (num_coprime:num#num->bool) ((m:num),(n:num))} =
      {1} /\
      {(m:num) | (num_coprime:num#num->bool) ((m:num),(n:num)) /\
                 (m:num) < (n:num)} =
      {0} [14]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_SING]),7,9,13;
      (CARD:(num->bool)->num) {1} = (CARD:(num->bool)->num) {0} [15]
        by MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC [CARD_CLAUSES; FINITE_RULES; NOT_IN_EMPTY]),7,9;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "({m | 0 < m /\\ m <= n /\\ coprime (m,n)} = {1}) /\\\n      ({m | coprime (m,n) /\\ m < n} = {0})")
  (CONJUNCTS_THEN SUBST1_TAC)),7,9,14,15;
    ~((n:num) = 1)
    ==> (CARD:(num->bool)->num)
        {(m:num) | 0 < (m:num) /\
                   (m:num) <= (n:num) /\
                   (num_coprime:num#num->bool) ((m:num),(n:num))} =
        (CARD:(num->bool)->num)
        {(m:num) | (num_coprime:num#num->bool) ((m:num),(n:num)) /\
                   (m:num) < (n:num)} [16]
    proof
      assume ~((n:num) = 1) [17];
      !(m:num).
          (0 < (m:num) /\
           (m:num) <= (n:num) /\
           (num_coprime:num#num->bool) ((m:num),(n:num))) =
          ((num_coprime:num#num->bool) ((m:num),(n:num)) /\
           (m:num) < (n:num)) [18]
      proof
        let m be num;
        (m:num) = 0
        ==> (0 < (m:num) /\
             (m:num) <= (n:num) /\
             (num_coprime:num#num->bool) ((m:num),(n:num))) =
            ((num_coprime:num#num->bool) ((m:num),(n:num)) /\
             (m:num) < (n:num)) [19]
        proof
          assume (m:num) = 0 [20];
          ~((num_coprime:num#num->bool) (0,(n:num)) /\ 0 < (n:num)) [21]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [COPRIME_0; COPRIME_SYM]),7,17,20;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [LT]),7,17,20,21;
        ~((m:num) = 0)
        ==> (0 < (m:num) /\
             (m:num) <= (n:num) /\
             (num_coprime:num#num->bool) ((m:num),(n:num))) =
            ((num_coprime:num#num->bool) ((m:num),(n:num)) /\
             (m:num) < (n:num)) [22]
        proof
          assume ~((m:num) = 0) [23];
          (0 < (m:num) /\
           (m:num) <= (n:num) /\
           (num_coprime:num#num->bool) ((m:num),(n:num))) =
          ((num_coprime:num#num->bool) ((m:num),(n:num)) /\
           (m:num) < (n:num)) [24]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [LE_LT; COPRIME_REFL; LT_NZ]),7,17,23;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [LT]),7,17,23,24;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "m = 0")),7,17,19,22;
      !(x:num).
          (0 < (x:num) /\
           (x:num) <= (n:num) /\
           (num_coprime:num#num->bool) ((x:num),(n:num))) =
          ((num_coprime:num#num->bool) ((x:num),(n:num)) /\
           (x:num) < (n:num)) [25]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "m:num")),7,17,18;
      {(m:num) | 0 < (m:num) /\
                 (m:num) <= (n:num) /\
                 (num_coprime:num#num->bool) ((m:num),(n:num))} =
      {(m:num) | (num_coprime:num#num->bool) ((m:num),(n:num)) /\
                 (m:num) < (n:num)} [26]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [EXTENSION; IN_ELIM_THM]),7,17,25;
      (CARD:(num->bool)->num)
      {(m:num) | 0 < (m:num) /\
                 (m:num) <= (n:num) /\
                 (num_coprime:num#num->bool) ((m:num),(n:num))} =
      (CARD:(num->bool)->num)
      {(m:num) | (num_coprime:num#num->bool) ((m:num),(n:num)) /\
                 (m:num) < (n:num)} [27]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_TERM_TAC),7,17,26;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),7,17,27;
    (CARD:(num->bool)->num)
    {(m:num) | 0 < (m:num) /\
               (m:num) <= (n:num) /\
               (num_coprime:num#num->bool) ((m:num),(n:num))} =
    (CARD:(num->bool)->num)
    {(m:num) | (num_coprime:num#num->bool) ((m:num),(n:num)) /\
               (m:num) < (n:num)} [28]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n = 1")),7,8,16;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),7,28;
  (CARD:(num->bool)->num)
  {(m:num) | 0 < (m:num) /\
             (m:num) <= (n:num) /\
             (num_coprime:num#num->bool) ((m:num),(n:num))} =
  (CARD:(num->bool)->num)
  {(m:num) | (num_coprime:num#num->bool) ((m:num),(n:num)) /\
             (m:num) < (n:num)} [29]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),2,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [phi]),29;
|miz}));;

let PHI_ANOTHER = Miz3_inline.prove
 (`!n. ~(n = 1) ==> (phi(n) = CARD {m | 0 < m /\ m < n /\ coprime(m,n)})`,
  ("@binding:Library/pratt.ml:173:4:PHI_ANOTHER:0", {miz|!(n:num).
    ~((n:num) = 1)
    ==> (phi:num->num) (n:num) =
        (CARD:(num->bool)->num)
        {(m:num) | 0 < (m:num) /\
                   (m:num) < (n:num) /\
                   (num_coprime:num#num->bool) ((m:num),(n:num))} [1]
proof
  let n be num;
  assume ~((n:num) = 1) [2];
  !(x:num).
      (0 < (x:num) /\
       (x:num) <= (n:num) /\
       (num_coprime:num#num->bool) ((x:num),(n:num))) =
      (0 < (x:num) /\
       (x:num) < (n:num) /\
       (num_coprime:num#num->bool) ((x:num),(n:num))) [3]
    by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [LE_LT; COPRIME_REFL; COPRIME_1; LT_NZ]),2;
  {(m:num) | 0 < (m:num) /\
             (m:num) <= (n:num) /\
             (num_coprime:num#num->bool) ((m:num),(n:num))} =
  {(m:num) | 0 < (m:num) /\
             (m:num) < (n:num) /\
             (num_coprime:num#num->bool) ((m:num),(n:num))} [4]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM]),2,3;
  (CARD:(num->bool)->num)
  {(m:num) | 0 < (m:num) /\
             (m:num) <= (n:num) /\
             (num_coprime:num#num->bool) ((m:num),(n:num))} =
  (CARD:(num->bool)->num)
  {(m:num) | 0 < (m:num) /\
             (m:num) < (n:num) /\
             (num_coprime:num#num->bool) ((m:num),(n:num))} [5]
    by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),2,4;
qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [phi]),2,5;
|miz}));;

let PHI_LIMIT = Miz3_inline.prove
 (`!n. phi(n) <= n`,
  ("@binding:Library/pratt.ml:179:4:PHI_LIMIT:0", {miz|!(n:num). (phi:num->num) (n:num) <= (n:num) [1]
proof
  let n be num;
  {(m:num) | (num_coprime:num#num->bool) ((m:num),(n:num)) /\
             (m:num) < (n:num)} SUBSET
  {(m:num) | (m:num) < (n:num)} [2] by SIMP_TAC [SUBSET; IN_ELIM_THM];
  ((((/\) :bool->bool->bool)
    ((((SUBSET) :(num->bool)->(num->bool)->bool)
      ((GSPEC :(num->bool)->num->bool)
       (\(v :num).
        (((?) :(num->bool)->bool)
         (\(m :num).
          ((((SETSPEC :num->bool->num->bool) (v :num))
            ((((/\) :bool->bool->bool)
              ((num_coprime :num#num->bool)
               ((((,) :num->num->num#num) (m :num)) (n :num))))
             ((((<) :num->num->bool) (m :num)) (n :num)))) (m :num)))))))
     ((GSPEC :(num->bool)->num->bool)
      (\(v :num).
       (((?) :(num->bool)->bool)
        (\(m :num).
         ((((SETSPEC :num->bool->num->bool) (v :num))
           ((((<) :num->num->bool) (m :num)) (n :num))) (m :num))))))))
   ((FINITE :(num->bool)->bool)
    ((GSPEC :(num->bool)->num->bool)
     (\(v :num).
      (((?) :(num->bool)->bool)
       (\(m :num).
        ((((SETSPEC :num->bool->num->bool) (v :num))
          ((((<) :num->num->bool) (m :num)) (n :num))) (m :num)))))))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [FINITE_NUMSEG_LT]),2;
  (CARD:(num->bool)->num)
  {(m:num) | (num_coprime:num#num->bool) ((m:num),(n:num)) /\
             (m:num) < (n:num)} <=
  (CARD:(num->bool)->num) {(m:num) | (m:num) < (n:num)} [4]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC CARD_SUBSET),3;
  (CARD:(num->bool)->num)
  {(m:num) | (num_coprime:num#num->bool) ((m:num),(n:num)) /\
             (m:num) < (n:num)} <=
  (n:num) [5]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM CARD_NUMSEG_LT]),4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [PHI_ALT]),5;
|miz}));;

let PHI_LIMIT_STRONG = Miz3_inline.prove
 (`!n. ~(n = 1) ==> phi(n) <= n - 1`,
  ("@binding:Library/pratt.ml:186:4:PHI_LIMIT_STRONG:0", {miz|!(n:num). ~((n:num) = 1) ==> (phi:num->num) (n:num) <= (n:num) - 1 [1]
proof
  let n be num;
  assume ~((n:num) = 1) [2];
  ((((==>) :bool->bool->bool)
    ((FINITE :(num->bool)->bool)
     ((GSPEC :(num->bool)->num->bool)
      (\(v :num).
       (((?) :(num->bool)->bool)
        (\(m :num).
         ((((SETSPEC :num->bool->num->bool) (v :num))
           ((((/\) :bool->bool->bool)
             ((((<) :num->num->bool) ((NUMERAL :num->num) (_0 :num)))
              (m :num))) ((((<) :num->num->bool) (m :num)) (n :num))))
          (m :num))))))))
   ((((<=) :num->num->bool)
     ((CARD :(num->bool)->num)
      ((GSPEC :(num->bool)->num->bool)
       (\(v :num).
        (((?) :(num->bool)->bool)
         (\(m :num).
          ((((SETSPEC :num->bool->num->bool) (v :num))
            ((((/\) :bool->bool->bool)
              ((((<) :num->num->bool) ((NUMERAL :num->num) (_0 :num)))
               (m :num)))
             ((((/\) :bool->bool->bool)
               ((((<) :num->num->bool) (m :num)) (n :num)))
              ((num_coprime :num#num->bool)
               ((((,) :num->num->num#num) (m :num)) (n :num))))))
           (m :num))))))))
    ((CARD :(num->bool)->num)
     ((GSPEC :(num->bool)->num->bool)
      (\(v :num).
       (((?) :(num->bool)->bool)
        (\(m :num).
         ((((SETSPEC :num->bool->num->bool) (v :num))
           ((((/\) :bool->bool->bool)
             ((((<) :num->num->bool) ((NUMERAL :num->num) (_0 :num)))
              (m :num))) ((((<) :num->num->bool) (m :num)) (n :num))))
          (m :num))))))))) [3]
  proof
    assume (FINITE:(num->bool)->bool)
           {(m:num) | 0 < (m:num) /\ (m:num) < (n:num)} [4];
    {(m:num) | 0 < (m:num) /\
               (m:num) < (n:num) /\
               (num_coprime:num#num->bool) ((m:num),(n:num))} SUBSET
    {(m:num) | 0 < (m:num) /\ (m:num) < (n:num)} [5]
      by MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC [SUBSET; IN_ELIM_THM]),2,4;
    ((((/\) :bool->bool->bool)
    ((((SUBSET) :(num->bool)->(num->bool)->bool)
    ((GSPEC :(num->bool)->num->bool)
    (\(v :num).
    (((?) :(num->bool)->bool)
    (\(m :num).
    ((((SETSPEC :num->bool->num->bool) (v :num))
    ((((/\) :bool->bool->bool)
      ((((<) :num->num->bool) ((NUMERAL :num->num) (_0 :num)))
       (m :num)))
     ((((/\) :bool->bool->bool)
       ((((<) :num->num->bool) (m :num)) (n :num)))
      ((num_coprime :num#num->bool)
       ((((,) :num->num->num#num) (m :num)) (n :num)))))) (m :num)))))))
    ((GSPEC :(num->bool)->num->bool)
    (\(v :num).
    (((?) :(num->bool)->bool)
    (\(m :num).
    ((((SETSPEC :num->bool->num->bool) (v :num))
    ((((/\) :bool->bool->bool)
     ((((<) :num->num->bool) ((NUMERAL :num->num) (_0 :num))) (m :num)))
    ((((<) :num->num->bool) (m :num)) (n :num)))) (m :num))))))))
    ((FINITE :(num->bool)->bool)
    ((GSPEC :(num->bool)->num->bool)
    (\(v :num).
    (((?) :(num->bool)->bool)
    (\(m :num).
    ((((SETSPEC :num->bool->num->bool) (v :num))
    ((((/\) :bool->bool->bool)
    ((((<) :num->num->bool) ((NUMERAL :num->num) (_0 :num))) (m :num)))
    ((((<) :num->num->bool) (m :num)) (n :num)))) (m :num)))))))) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),2,4,5;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC CARD_SUBSET),2,4,6;
  ((((==>) :bool->bool->bool)
    ((((/\) :bool->bool->bool)
      ((FINITE :(num->bool)->bool)
       ((GSPEC :(num->bool)->num->bool)
        (\(v :num).
         (((?) :(num->bool)->bool)
          (\(m :num).
           ((((SETSPEC :num->bool->num->bool) (v :num))
             ((((/\) :bool->bool->bool)
               ((((<) :num->num->bool) ((NUMERAL :num->num) (_0 :num)))
                (m :num))) ((((<) :num->num->bool) (m :num)) (n :num))))
            (m :num))))))))
     ((((=) :num->num->bool)
       ((CARD :(num->bool)->num)
        ((GSPEC :(num->bool)->num->bool)
         (\(v :num).
          (((?) :(num->bool)->bool)
           (\(m :num).
            ((((SETSPEC :num->bool->num->bool) (v :num))
              ((((/\) :bool->bool->bool)
                ((((<) :num->num->bool)
                  ((NUMERAL :num->num) (_0 :num))) (m :num)))
               ((((<) :num->num->bool) (m :num)) (n :num)))) (m :num))))))))
      ((((-) :num->num->num) (n :num))
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
   ((((<=) :num->num->bool)
     ((CARD :(num->bool)->num)
      ((GSPEC :(num->bool)->num->bool)
       (\(v :num).
        (((?) :(num->bool)->bool)
         (\(m :num).
          ((((SETSPEC :num->bool->num->bool) (v :num))
            ((((/\) :bool->bool->bool)
              ((((<) :num->num->bool) ((NUMERAL :num->num) (_0 :num)))
               (m :num)))
             ((((/\) :bool->bool->bool)
               ((((<) :num->num->bool) (m :num)) (n :num)))
              ((num_coprime :num#num->bool)
               ((((,) :num->num->num#num) (m :num)) (n :num))))))
           (m :num))))))))
    ((((-) :num->num->num) (n :num))
     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))) [7]
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ((o) SUBST1_TAC SYM))),2,3;
  {(m:num) | 0 < (m:num) /\ (m:num) < (n:num)} HAS_SIZE (n:num) - 1
  ==> (phi:num->num) (n:num) <= (n:num) - 1 [8]
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [PHI_ANOTHER; HAS_SIZE]),2,7;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC (parse_term "n:num") FINITE_NUMBER_SEGMENT)),2,8;
|miz}));;

let PHI_0 = Miz3_inline.prove
 (`phi 0 = 0`,
  ("@binding:Library/pratt.ml:195:4:PHI_0:0", {miz|(phi:num->num) 0 = 0 [1]
proof
  (phi:num->num) 0 <= 0 ==> (phi:num->num) 0 = 0 [2] by ARITH_TAC;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPEC (parse_term "0") PHI_LIMIT)),2;
|miz}));;

let PHI_1 = Miz3_inline.prove
 (`phi 1 = 1`,
  ("@binding:Library/pratt.ml:199:4:PHI_1:0", {miz|(phi:num->num) 1 = 1 [1] by REWRITE_TAC [PHI_ALT; COPRIME_1; CARD_NUMSEG_LT];
|miz}));;

let PHI_LOWERBOUND_1_STRONG = Miz3_inline.prove
 (`!n. 1 <= n ==> 1 <= phi(n)`,
  ("@binding:Library/pratt.ml:203:4:PHI_LOWERBOUND_1_STRONG:0", {miz|!(n:num). 1 <= (n:num) ==> 1 <= (phi:num->num) (n:num) [1]
proof
  let n be num;
  assume 1 <= (n:num) [2];
  1 = (CARD:(num->bool)->num) {1} [3]
    by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [CARD_CLAUSES; NOT_IN_EMPTY; FINITE_RULES; ARITH]),2;
  !(x:num). (x:num) = 1 ==> 0 < 1 /\ 1 <= (n:num) [4]
  proof
    let x be num;
    1 <= (n:num) ==> (x:num) = 1 ==> 0 < 1 /\ 1 <= (n:num) [5]
      from ARITH_TAC;
  qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),2,5;
  !(x:num).
      (x:num) = 1
      ==> 0 < 1 /\
          1 <= (n:num) /\
          (num_coprime:num#num->bool) (1,(n:num)) [6]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ONCE_REWRITE_RULE [COPRIME_SYM] COPRIME_1]),2,4;
  {1} SUBSET
  {(m:num) | 0 < (m:num) /\
             (m:num) <= (n:num) /\
             (num_coprime:num#num->bool) ((m:num),(n:num))} [7]
    by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [SUBSET; IN_INSERT; NOT_IN_EMPTY; IN_ELIM_THM]),2,6;
  {(m:num) | 0 < (m:num) /\
             (m:num) <= (n:num) /\
             (num_coprime:num#num->bool) ((m:num),(n:num))} SUBSET
  {(b:num) | (b:num) <= (n:num)} [8]
    by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [SUBSET; IN_ELIM_THM]),2;
  ((((/\) :bool->bool->bool)
    ((FINITE :(num->bool)->bool)
     ((GSPEC :(num->bool)->num->bool)
      (\(v :num).
       (((?) :(num->bool)->bool)
        (\(b :num).
         ((((SETSPEC :num->bool->num->bool) (v :num))
           ((((<=) :num->num->bool) (b :num)) (n :num))) (b :num))))))))
   ((((SUBSET) :(num->bool)->(num->bool)->bool)
     ((GSPEC :(num->bool)->num->bool)
      (\(v :num).
       (((?) :(num->bool)->bool)
        (\(m :num).
         ((((SETSPEC :num->bool->num->bool) (v :num))
           ((((/\) :bool->bool->bool)
             ((((<) :num->num->bool) ((NUMERAL :num->num) (_0 :num)))
              (m :num)))
            ((((/\) :bool->bool->bool)
              ((((<=) :num->num->bool) (m :num)) (n :num)))
             ((num_coprime :num#num->bool)
              ((((,) :num->num->num#num) (m :num)) (n :num))))))
          (m :num)))))))
    ((GSPEC :(num->bool)->num->bool)
     (\(v :num).
      (((?) :(num->bool)->bool)
       (\(b :num).
        ((((SETSPEC :num->bool->num->bool) (v :num))
          ((((<=) :num->num->bool) (b :num)) (n :num))) (b :num)))))))) [9]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [CARD_NUMSEG_LE; FINITE_NUMSEG_LE]),2,8;
  ?(t:num->bool).
      (FINITE:(num->bool)->bool) (t:num->bool) /\
      {(m:num) | 0 < (m:num) /\
                 (m:num) <= (n:num) /\
                 (num_coprime:num#num->bool) ((m:num),(n:num))} SUBSET
      (t:num->bool) [10]
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "{b | b <= n}")),2,9;
  (FINITE:(num->bool)->bool)
  {(m:num) | 0 < (m:num) /\
             (m:num) <= (n:num) /\
             (num_coprime:num#num->bool) ((m:num),(n:num))} [11]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC FINITE_SUBSET),2,10;
  ((((/\) :bool->bool->bool)
    ((((SUBSET) :(num->bool)->(num->bool)->bool)
      ((((INSERT) :num->(num->bool)->num->bool)
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
       (EMPTY :num->bool)))
     ((GSPEC :(num->bool)->num->bool)
      (\(v :num).
       (((?) :(num->bool)->bool)
        (\(m :num).
         ((((SETSPEC :num->bool->num->bool) (v :num))
           ((((/\) :bool->bool->bool)
             ((((<) :num->num->bool) ((NUMERAL :num->num) (_0 :num)))
              (m :num)))
            ((((/\) :bool->bool->bool)
              ((((<=) :num->num->bool) (m :num)) (n :num)))
             ((num_coprime :num#num->bool)
              ((((,) :num->num->num#num) (m :num)) (n :num))))))
          (m :num))))))))
   ((FINITE :(num->bool)->bool)
    ((GSPEC :(num->bool)->num->bool)
     (\(v :num).
      (((?) :(num->bool)->bool)
       (\(m :num).
        ((((SETSPEC :num->bool->num->bool) (v :num))
          ((((/\) :bool->bool->bool)
            ((((<) :num->num->bool) ((NUMERAL :num->num) (_0 :num)))
             (m :num)))
           ((((/\) :bool->bool->bool)
             ((((<=) :num->num->bool) (m :num)) (n :num)))
            ((num_coprime :num#num->bool)
             ((((,) :num->num->num#num) (m :num)) (n :num))))))
         (m :num)))))))) [12]
    by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),2,7,11;
  (CARD:(num->bool)->num) {1} <=
  (CARD:(num->bool)->num)
  {(m:num) | 0 < (m:num) /\
             (m:num) <= (n:num) /\
             (num_coprime:num#num->bool) ((m:num),(n:num))} [13]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC CARD_SUBSET),2,12;
  (CARD:(num->bool)->num) {1} <= (phi:num->num) (n:num) [14]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [phi]),2,13;
qed
  by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "1 = CARD {1}") SUBST1_TAC),2,3,14;
|miz}));;

let PHI_LOWERBOUND_1 = Miz3_inline.prove
 (`!n. 2 <= n ==> 1 <= phi(n)`,
  ("@binding:Library/pratt.ml:216:4:PHI_LOWERBOUND_1:0", {miz|!(n:num). 2 <= (n:num) ==> 1 <= (phi:num->num) (n:num) [1] by MESON_TAC
  [PHI_LOWERBOUND_1_STRONG; LE_TRANS; ARITH_RULE (parse_term "1 <= 2")];
|miz}));;

let PHI_LOWERBOUND_2 = Miz3_inline.prove
 (`!n. 3 <= n ==> 2 <= phi(n)`,
  ("@binding:Library/pratt.ml:220:4:PHI_LOWERBOUND_2:0", {miz|!(n:num). 3 <= (n:num) ==> 2 <= (phi:num->num) (n:num) [1]
proof
  let n be num;
  assume 3 <= (n:num) [2];
  2 = (if 1 = (n:num) - 1 then 1 else 2) [3]
    by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [ARITH_RULE (parse_term "3 <= n ==> ~(1 = n - 1)")]),2;
  2 = (CARD:(num->bool)->num) {1, (n:num) - 1} [4]
    by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [CARD_CLAUSES; IN_INSERT; NOT_IN_EMPTY; FINITE_RULES; ARITH]),2,3;
  !(x:num).
      (x:num) = 1 \/ (x:num) = (n:num) - 1
      ==> 0 < (x:num) /\
          (x:num) <= (n:num) /\
          (num_coprime:num#num->bool) ((x:num),(n:num)) [5]
  proof
    let x be num;
    (x:num) = 1
    ==> 0 < (x:num) /\
        (x:num) <= (n:num) /\
        (num_coprime:num#num->bool) ((x:num),(n:num)) [6]
    proof
      assume (x:num) = 1 [7];
      0 < 1 /\ 1 <= (n:num) [8]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC
  [ARITH;
  ARITH_RULE (parse_term "3 <= n ==> 0 < n - 1 /\\ n - 1 <= n /\\ 1 <= n")]),2,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [COPRIME_1]),2,7,8;
    (x:num) = (n:num) - 1
    ==> 0 < (x:num) /\
        (x:num) <= (n:num) /\
        (num_coprime:num#num->bool) ((x:num),(n:num)) [9]
    proof
      assume (x:num) = (n:num) - 1 [10];
      !(d:num).
          (num_divides:num->num->bool) (d:num) ((n:num) - 1) /\
          (num_divides:num->num->bool) (d:num) (n:num)
          ==> (d:num) = 1 [11]
      proof
        let d be num;
        (num_divides:num->num->bool) (d:num) (n:num)
        ==> (num_divides:num->num->bool) (d:num) ((n:num) - 1)
        ==> (d:num) = 1 [12]
        proof
          assume (num_divides:num->num->bool) (d:num) (n:num) [13];
          assume (num_divides:num->num->bool) (d:num) ((n:num) - 1) [14];
          3 <= (n:num) ==> 1 = (n:num) - ((n:num) - 1) [15]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),10,14,13;
          1 = (n:num) - ((n:num) - 1) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "3 <= n")),2,10,14,13,15;
          (num_divides:num->num->bool) (d:num)
          ((n:num) - ((n:num) - 1)) [17]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [DIVIDES_SUB]),2,10,14,13;
          (num_divides:num->num->bool) (d:num) 1 [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "1 = n - (n - 1)") SUBST1_TAC),2,10,14,13,16,17;
          (num_divides:num->num->bool) (d:num) (n:num) /\
          (num_divides:num->num->bool) (d:num) 1 [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,10,14,13,18;
          (!(d:num).
               (num_divides:num->num->bool) (d:num) (n:num) /\
               (num_divides:num->num->bool) (d:num) 1
               ==> (d:num) = 1)
          ==> (d:num) = 1 [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),2,10,14,13,19;
          (num_coprime:num#num->bool) ((n:num),1) ==> (d:num) = 1 [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [coprime]),2,10,14,13,20;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "n:num") (CONJUNCT1 COPRIME_1))),2,10,14,13,21;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),2,10,12;
      (num_coprime:num#num->bool) ((n:num) - 1,(n:num)) [22]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [coprime]),2,10,11;
      0 < (n:num) - 1 /\
      (n:num) - 1 <= (n:num) /\
      (num_coprime:num#num->bool) ((n:num) - 1,(n:num)) [23]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [ARITH;
  ARITH_RULE (parse_term "3 <= n ==> 0 < n - 1 /\\ n - 1 <= n /\\ 1 <= n")]),2,10,22;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [COPRIME_1]),2,10,23;
  qed by MIZ3_HOL_BRANCHES [""] 2 (STRIP_TAC),2,6,9;
  {1, (n:num) - 1} SUBSET
  {(m:num) | 0 < (m:num) /\
             (m:num) <= (n:num) /\
             (num_coprime:num#num->bool) ((m:num),(n:num))} [24]
    by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [SUBSET; IN_INSERT; NOT_IN_EMPTY; IN_ELIM_THM]),2,5;
  {(m:num) | 0 < (m:num) /\
             (m:num) <= (n:num) /\
             (num_coprime:num#num->bool) ((m:num),(n:num))} SUBSET
  {(b:num) | (b:num) <= (n:num)} [25]
    by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [SUBSET; IN_ELIM_THM]),2;
  ((((/\) :bool->bool->bool)
    ((FINITE :(num->bool)->bool)
     ((GSPEC :(num->bool)->num->bool)
      (\(v :num).
       (((?) :(num->bool)->bool)
        (\(b :num).
         ((((SETSPEC :num->bool->num->bool) (v :num))
           ((((<=) :num->num->bool) (b :num)) (n :num))) (b :num))))))))
   ((((SUBSET) :(num->bool)->(num->bool)->bool)
     ((GSPEC :(num->bool)->num->bool)
      (\(v :num).
       (((?) :(num->bool)->bool)
        (\(m :num).
         ((((SETSPEC :num->bool->num->bool) (v :num))
           ((((/\) :bool->bool->bool)
             ((((<) :num->num->bool) ((NUMERAL :num->num) (_0 :num)))
              (m :num)))
            ((((/\) :bool->bool->bool)
              ((((<=) :num->num->bool) (m :num)) (n :num)))
             ((num_coprime :num#num->bool)
              ((((,) :num->num->num#num) (m :num)) (n :num))))))
          (m :num)))))))
    ((GSPEC :(num->bool)->num->bool)
     (\(v :num).
      (((?) :(num->bool)->bool)
       (\(b :num).
        ((((SETSPEC :num->bool->num->bool) (v :num))
          ((((<=) :num->num->bool) (b :num)) (n :num))) (b :num)))))))) [26]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [CARD_NUMSEG_LE; FINITE_NUMSEG_LE]),2,25;
  ?(t:num->bool).
      (FINITE:(num->bool)->bool) (t:num->bool) /\
      {(m:num) | 0 < (m:num) /\
                 (m:num) <= (n:num) /\
                 (num_coprime:num#num->bool) ((m:num),(n:num))} SUBSET
      (t:num->bool) [27]
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "{b | b <= n}")),2,26;
  (FINITE:(num->bool)->bool)
  {(m:num) | 0 < (m:num) /\
             (m:num) <= (n:num) /\
             (num_coprime:num#num->bool) ((m:num),(n:num))} [28]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC FINITE_SUBSET),2,27;
  ((((/\) :bool->bool->bool)
    ((((SUBSET) :(num->bool)->(num->bool)->bool)
      ((((INSERT) :num->(num->bool)->num->bool)
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
       ((((INSERT) :num->(num->bool)->num->bool)
         ((((-) :num->num->num) (n :num))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
        (EMPTY :num->bool))))
     ((GSPEC :(num->bool)->num->bool)
      (\(v :num).
       (((?) :(num->bool)->bool)
        (\(m :num).
         ((((SETSPEC :num->bool->num->bool) (v :num))
           ((((/\) :bool->bool->bool)
             ((((<) :num->num->bool) ((NUMERAL :num->num) (_0 :num)))
              (m :num)))
            ((((/\) :bool->bool->bool)
              ((((<=) :num->num->bool) (m :num)) (n :num)))
             ((num_coprime :num#num->bool)
              ((((,) :num->num->num#num) (m :num)) (n :num))))))
          (m :num))))))))
   ((FINITE :(num->bool)->bool)
    ((GSPEC :(num->bool)->num->bool)
     (\(v :num).
      (((?) :(num->bool)->bool)
       (\(m :num).
        ((((SETSPEC :num->bool->num->bool) (v :num))
          ((((/\) :bool->bool->bool)
            ((((<) :num->num->bool) ((NUMERAL :num->num) (_0 :num)))
             (m :num)))
           ((((/\) :bool->bool->bool)
             ((((<=) :num->num->bool) (m :num)) (n :num)))
            ((num_coprime :num#num->bool)
             ((((,) :num->num->num#num) (m :num)) (n :num))))))
         (m :num)))))))) [29]
    by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),2,24,28;
  (CARD:(num->bool)->num) {1, (n:num) - 1} <=
  (CARD:(num->bool)->num)
  {(m:num) | 0 < (m:num) /\
             (m:num) <= (n:num) /\
             (num_coprime:num#num->bool) ((m:num),(n:num))} [30]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC CARD_SUBSET),2,29;
  (CARD:(num->bool)->num) {1, (n:num) - 1} <= (phi:num->num) (n:num) [31]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [phi]),2,30;
qed
  by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "2 = CARD {1,(n-1)}") SUBST1_TAC),2,4,31;
|miz}));;

let PHI_PRIME_EQ = Miz3_inline.prove
 (`!n. (phi n = n - 1) /\ ~(n = 0) /\ ~(n = 1) <=> prime n`,
  ("@binding:Library/pratt.ml:241:4:PHI_PRIME_EQ:0", {miz|!(n:num).
    ((phi:num->num) (n:num) = (n:num) - 1 /\
     ~((n:num) = 0) /\
     ~((n:num) = 1)) =
    (prime:num->bool) (n:num) [1]
proof
  let n be num;
  (n:num) = 0
  ==> ((phi:num->num) (n:num) = (n:num) - 1 /\
       ~((n:num) = 0) /\
       ~((n:num) = 1)) =
      (~((n:num) = 0) /\
       ~((n:num) = 1) /\
       (!(m:num).
            0 < (m:num) /\ (m:num) < (n:num)
            ==> (num_coprime:num#num->bool) ((n:num),(m:num)))) [2]
  proof
    assume (n:num) = 0 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
  ~((n:num) = 0)
  ==> ((phi:num->num) (n:num) = (n:num) - 1 /\
       ~((n:num) = 0) /\
       ~((n:num) = 1)) =
      (~((n:num) = 0) /\
       ~((n:num) = 1) /\
       (!(m:num).
            0 < (m:num) /\ (m:num) < (n:num)
            ==> (num_coprime:num#num->bool) ((n:num),(m:num)))) [4]
  proof
    assume ~((n:num) = 0) [5];
    (n:num) = 1
    ==> ((phi:num->num) (n:num) = (n:num) - 1 /\ ~((n:num) = 1)) =
        (~((n:num) = 1) /\
         (!(m:num).
              0 < (m:num) /\ (m:num) < (n:num)
              ==> (num_coprime:num#num->bool) ((n:num),(m:num)))) [6]
    proof
      assume (n:num) = 1 [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [PHI_1; ARITH]),5,7;
    ~((n:num) = 1)
    ==> ((phi:num->num) (n:num) = (n:num) - 1 /\ ~((n:num) = 1)) =
        (~((n:num) = 1) /\
         (!(m:num).
              0 < (m:num) /\ (m:num) < (n:num)
              ==> (num_coprime:num#num->bool) ((n:num),(m:num)))) [8]
    proof
      assume ~((n:num) = 1) [9];
      ((((==>) :bool->bool->bool)
        ((FINITE :(num->bool)->bool)
         ((GSPEC :(num->bool)->num->bool)
          (\(v :num).
           (((?) :(num->bool)->bool)
            (\(m :num).
             ((((SETSPEC :num->bool->num->bool) (v :num))
               ((((/\) :bool->bool->bool)
                 ((((<) :num->num->bool)
                   ((NUMERAL :num->num) (_0 :num))) (m :num)))
                ((((<) :num->num->bool) (m :num)) (n :num)))) (m :num))))))))
       ((((=) :bool->bool->bool)
         ((((=) :num->num->bool)
           ((CARD :(num->bool)->num)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(m :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((((/\) :bool->bool->bool)
                    ((((<) :num->num->bool)
                      ((NUMERAL :num->num) (_0 :num))) (m :num)))
                   ((((/\) :bool->bool->bool)
                     ((((<) :num->num->bool) (m :num)) (n :num)))
                    ((num_coprime :num#num->bool)
                     ((((,) :num->num->num#num) (m :num)) (n :num))))))
                 (m :num))))))))
          ((CARD :(num->bool)->num)
           ((GSPEC :(num->bool)->num->bool)
            (\(v :num).
             (((?) :(num->bool)->bool)
              (\(m :num).
               ((((SETSPEC :num->bool->num->bool) (v :num))
                 ((((/\) :bool->bool->bool)
                   ((((<) :num->num->bool)
                     ((NUMERAL :num->num) (_0 :num))) (m :num)))
                  ((((<) :num->num->bool) (m :num)) (n :num))))
                (m :num)))))))))
        (((!) :(num->bool)->bool)
         (\(m :num).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((<) :num->num->bool) ((NUMERAL :num->num) (_0 :num)))
               (m :num))) ((((<) :num->num->bool) (m :num)) (n :num))))
           ((num_coprime :num#num->bool)
            ((((,) :num->num->num#num) (n :num)) (m :num)))))))) [10]
      proof
        assume (FINITE:(num->bool)->bool)
               {(m:num) | 0 < (m:num) /\ (m:num) < (n:num)} [11];
        ((((==>) :bool->bool->bool)
          ((((=) :num->num->bool)
            ((CARD :(num->bool)->num)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(m :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((/\) :bool->bool->bool)
                     ((((<) :num->num->bool)
                       ((NUMERAL :num->num) (_0 :num))) (m :num)))
                    ((((/\) :bool->bool->bool)
                      ((((<) :num->num->bool) (m :num)) (n :num)))
                     ((num_coprime :num#num->bool)
                      ((((,) :num->num->num#num) (m :num)) (n :num))))))
                  (m :num))))))))
           ((CARD :(num->bool)->num)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(m :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((((/\) :bool->bool->bool)
                    ((((<) :num->num->bool)
                      ((NUMERAL :num->num) (_0 :num))) (m :num)))
                   ((((<) :num->num->bool) (m :num)) (n :num))))
                 (m :num)))))))))
         ((((=) :(num->bool)->(num->bool)->bool)
           ((GSPEC :(num->bool)->num->bool)
            (\(v :num).
             (((?) :(num->bool)->bool)
              (\(m :num).
               ((((SETSPEC :num->bool->num->bool) (v :num))
                 ((((/\) :bool->bool->bool)
                   ((((<) :num->num->bool)
                     ((NUMERAL :num->num) (_0 :num))) (m :num)))
                  ((((/\) :bool->bool->bool)
                    ((((<) :num->num->bool) (m :num)) (n :num)))
                   ((num_coprime :num#num->bool)
                    ((((,) :num->num->num#num) (m :num)) (n :num))))))
                (m :num)))))))
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(m :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((((/\) :bool->bool->bool)
                  ((((<) :num->num->bool)
                    ((NUMERAL :num->num) (_0 :num))) (m :num)))
                 ((((<) :num->num->bool) (m :num)) (n :num))))
               (m :num)))))))) [12]
        proof
          assume (CARD:(num->bool)->num)
                 {(m:num) | 0 < (m:num) /\
                            (m:num) < (n:num) /\
                            (num_coprime:num#num->bool)
                            ((m:num),(n:num))} =
                 (CARD:(num->bool)->num)
                 {(m:num) | 0 < (m:num) /\ (m:num) < (n:num)} [13];
          {(m:num) | 0 < (m:num) /\
                     (m:num) < (n:num) /\
                     (num_coprime:num#num->bool) ((m:num),(n:num))} SUBSET
          {(m:num) | 0 < (m:num) /\ (m:num) < (n:num)} [14]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (SIMP_TAC [SUBSET; IN_ELIM_THM]),5,9,11,13;
          ((((/\) :bool->bool->bool)
            ((FINITE :(num->bool)->bool)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(m :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((/\) :bool->bool->bool)
                     ((((<) :num->num->bool)
                       ((NUMERAL :num->num) (_0 :num))) (m :num)))
                    ((((<) :num->num->bool) (m :num)) (n :num))))
                  (m :num))))))))
           ((((/\) :bool->bool->bool)
             ((((SUBSET) :(num->bool)->(num->bool)->bool)
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(m :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     ((((/\) :bool->bool->bool)
                       ((((<) :num->num->bool)
                         ((NUMERAL :num->num) (_0 :num))) (m :num)))
                      ((((/\) :bool->bool->bool)
                        ((((<) :num->num->bool) (m :num)) (n :num)))
                       ((num_coprime :num#num->bool)
                        ((((,) :num->num->num#num) (m :num)) (n :num))))))
                    (m :num)))))))
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(m :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((((/\) :bool->bool->bool)
                      ((((<) :num->num->bool)
                        ((NUMERAL :num->num) (_0 :num))) (m :num)))
                     ((((<) :num->num->bool) (m :num)) (n :num))))
                   (m :num))))))))
            ((((=) :num->num->bool)
              ((CARD :(num->bool)->num)
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(m :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     ((((/\) :bool->bool->bool)
                       ((((<) :num->num->bool)
                         ((NUMERAL :num->num) (_0 :num))) (m :num)))
                      ((((/\) :bool->bool->bool)
                        ((((<) :num->num->bool) (m :num)) (n :num)))
                       ((num_coprime :num#num->bool)
                        ((((,) :num->num->num#num) (m :num)) (n :num))))))
                    (m :num))))))))
             ((CARD :(num->bool)->num)
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(m :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((((/\) :bool->bool->bool)
                      ((((<) :num->num->bool)
                        ((NUMERAL :num->num) (_0 :num))) (m :num)))
                     ((((<) :num->num->bool) (m :num)) (n :num))))
                   (m :num)))))))))) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,9,11,13,14;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_SUBSET_EQ),5,9,11,13,15;
        ((((==>) :bool->bool->bool)
          ((((=) :(num->bool)->(num->bool)->bool)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(m :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((((/\) :bool->bool->bool)
                    ((((<) :num->num->bool)
                      ((NUMERAL :num->num) (_0 :num))) (m :num)))
                   ((((/\) :bool->bool->bool)
                     ((((<) :num->num->bool) (m :num)) (n :num)))
                    ((num_coprime :num#num->bool)
                     ((((,) :num->num->num#num) (m :num)) (n :num))))))
                 (m :num)))))))
           ((GSPEC :(num->bool)->num->bool)
            (\(v :num).
             (((?) :(num->bool)->bool)
              (\(m :num).
               ((((SETSPEC :num->bool->num->bool) (v :num))
                 ((((/\) :bool->bool->bool)
                   ((((<) :num->num->bool)
                     ((NUMERAL :num->num) (_0 :num))) (m :num)))
                  ((((<) :num->num->bool) (m :num)) (n :num))))
                (m :num))))))))
         ((((=) :num->num->bool)
           ((CARD :(num->bool)->num)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(m :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((((/\) :bool->bool->bool)
                    ((((<) :num->num->bool)
                      ((NUMERAL :num->num) (_0 :num))) (m :num)))
                   ((((/\) :bool->bool->bool)
                     ((((<) :num->num->bool) (m :num)) (n :num)))
                    ((num_coprime :num#num->bool)
                     ((((,) :num->num->num#num) (m :num)) (n :num))))))
                 (m :num))))))))
          ((CARD :(num->bool)->num)
           ((GSPEC :(num->bool)->num->bool)
            (\(v :num).
             (((?) :(num->bool)->bool)
              (\(m :num).
               ((((SETSPEC :num->bool->num->bool) (v :num))
                 ((((/\) :bool->bool->bool)
                   ((((<) :num->num->bool)
                     ((NUMERAL :num->num) (_0 :num))) (m :num)))
                  ((((<) :num->num->bool) (m :num)) (n :num))))
                (m :num))))))))) [16]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (SIMP_TAC []),5,9,11;
        ((((=) :bool->bool->bool)
          ((((=) :num->num->bool)
            ((CARD :(num->bool)->num)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(m :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((/\) :bool->bool->bool)
                     ((((<) :num->num->bool)
                       ((NUMERAL :num->num) (_0 :num))) (m :num)))
                    ((((/\) :bool->bool->bool)
                      ((((<) :num->num->bool) (m :num)) (n :num)))
                     ((num_coprime :num#num->bool)
                      ((((,) :num->num->num#num) (m :num)) (n :num))))))
                  (m :num))))))))
           ((CARD :(num->bool)->num)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(m :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((((/\) :bool->bool->bool)
                    ((((<) :num->num->bool)
                      ((NUMERAL :num->num) (_0 :num))) (m :num)))
                   ((((<) :num->num->bool) (m :num)) (n :num))))
                 (m :num)))))))))
         ((((=) :(num->bool)->(num->bool)->bool)
           ((GSPEC :(num->bool)->num->bool)
            (\(v :num).
             (((?) :(num->bool)->bool)
              (\(m :num).
               ((((SETSPEC :num->bool->num->bool) (v :num))
                 ((((/\) :bool->bool->bool)
                   ((((<) :num->num->bool)
                     ((NUMERAL :num->num) (_0 :num))) (m :num)))
                  ((((/\) :bool->bool->bool)
                    ((((<) :num->num->bool) (m :num)) (n :num)))
                   ((num_coprime :num#num->bool)
                    ((((,) :num->num->num#num) (m :num)) (n :num))))))
                (m :num)))))))
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(m :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((((/\) :bool->bool->bool)
                  ((((<) :num->num->bool)
                    ((NUMERAL :num->num) (_0 :num))) (m :num)))
                 ((((<) :num->num->bool) (m :num)) (n :num))))
               (m :num)))))))) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (EQ_TAC),5,9,11,12,16;
        !(x:num).
            ((0 < (x:num) /\
              (x:num) < (n:num) /\
              (num_coprime:num#num->bool) ((x:num),(n:num))) =
             (0 < (x:num) /\ (x:num) < (n:num))) =
            (0 < (x:num) /\ (x:num) < (n:num)
             ==> (num_coprime:num#num->bool) ((n:num),(x:num))) [18]
        proof
          let x be num;
          ((0 < (x:num) /\
            (x:num) < (n:num) /\
            (num_coprime:num#num->bool) ((n:num),(x:num))) =
           (0 < (x:num) /\ (x:num) < (n:num))) =
          (0 < (x:num) /\ (x:num) < (n:num)
           ==> (num_coprime:num#num->bool) ((n:num),(x:num))) [19]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC TAUT),5,9,11;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [COPRIME_SYM]),5,9,11,19;
        (\(x:num).
             (0 < (x:num) /\
              (x:num) < (n:num) /\
              (num_coprime:num#num->bool) ((x:num),(n:num))) =
             (0 < (x:num) /\ (x:num) < (n:num))) =
        (\(m:num).
             0 < (m:num) /\ (m:num) < (n:num)
             ==> (num_coprime:num#num->bool) ((n:num),(m:num))) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ABS_TAC),5,9,11,18;
        (!(x:num).
             (0 < (x:num) /\
              (x:num) < (n:num) /\
              (num_coprime:num#num->bool) ((x:num),(n:num))) =
             (0 < (x:num) /\ (x:num) < (n:num))) =
        (!(m:num).
             0 < (m:num) /\ (m:num) < (n:num)
             ==> (num_coprime:num#num->bool) ((n:num),(m:num))) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),5,9,11,20;
        ({(m:num) | 0 < (m:num) /\
                    (m:num) < (n:num) /\
                    (num_coprime:num#num->bool) ((m:num),(n:num))} =
         {(m:num) | 0 < (m:num) /\ (m:num) < (n:num)}) =
        (!(m:num).
             0 < (m:num) /\ (m:num) < (n:num)
             ==> (num_coprime:num#num->bool) ((n:num),(m:num))) [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM]),5,9,11,21;
        ((((/\) :bool->bool->bool)
          ((((=) :bool->bool->bool)
            ((((=) :num->num->bool)
              ((CARD :(num->bool)->num)
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(m :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     ((((/\) :bool->bool->bool)
                       ((((<) :num->num->bool)
                         ((NUMERAL :num->num) (_0 :num))) (m :num)))
                      ((((/\) :bool->bool->bool)
                        ((((<) :num->num->bool) (m :num)) (n :num)))
                       ((num_coprime :num#num->bool)
                        ((((,) :num->num->num#num) (m :num)) (n :num))))))
                    (m :num))))))))
             ((CARD :(num->bool)->num)
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(m :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((((/\) :bool->bool->bool)
                      ((((<) :num->num->bool)
                        ((NUMERAL :num->num) (_0 :num))) (m :num)))
                     ((((<) :num->num->bool) (m :num)) (n :num))))
                   (m :num)))))))))
           ((((=) :(num->bool)->(num->bool)->bool)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(m :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((/\) :bool->bool->bool)
                     ((((<) :num->num->bool)
                       ((NUMERAL :num->num) (_0 :num))) (m :num)))
                    ((((/\) :bool->bool->bool)
                      ((((<) :num->num->bool) (m :num)) (n :num)))
                     ((num_coprime :num#num->bool)
                      ((((,) :num->num->num#num) (m :num)) (n :num))))))
                  (m :num)))))))
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(m :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((((/\) :bool->bool->bool)
                    ((((<) :num->num->bool)
                      ((NUMERAL :num->num) (_0 :num))) (m :num)))
                   ((((<) :num->num->bool) (m :num)) (n :num))))
                 (m :num)))))))))
         ((((=) :bool->bool->bool)
           ((((=) :(num->bool)->(num->bool)->bool)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(m :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((/\) :bool->bool->bool)
                     ((((<) :num->num->bool)
                       ((NUMERAL :num->num) (_0 :num))) (m :num)))
                    ((((/\) :bool->bool->bool)
                      ((((<) :num->num->bool) (m :num)) (n :num)))
                     ((num_coprime :num#num->bool)
                      ((((,) :num->num->num#num) (m :num)) (n :num))))))
                  (m :num)))))))
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(m :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((((/\) :bool->bool->bool)
                    ((((<) :num->num->bool)
                      ((NUMERAL :num->num) (_0 :num))) (m :num)))
                   ((((<) :num->num->bool) (m :num)) (n :num))))
                 (m :num))))))))
          (((!) :(num->bool)->bool)
           (\(m :num).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((<) :num->num->bool)
                  ((NUMERAL :num->num) (_0 :num))) (m :num)))
               ((((<) :num->num->bool) (m :num)) (n :num))))
             ((num_coprime :num#num->bool)
              ((((,) :num->num->num#num) (n :num)) (m :num)))))))) [23]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),5,9,11,17,22;
        ?(y:bool).
            ((CARD:(num->bool)->num)
             {(m:num) | 0 < (m:num) /\
                        (m:num) < (n:num) /\
                        (num_coprime:num#num->bool) ((m:num),(n:num))} =
             (CARD:(num->bool)->num)
             {(m:num) | 0 < (m:num) /\ (m:num) < (n:num)}) =
            (y:bool) /\
            (y:bool) =
            (!(m:num).
                 0 < (m:num) /\ (m:num) < (n:num)
                 ==> (num_coprime:num#num->bool) ((n:num),(m:num))) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "{m | 0 < m /\\ m < n /\\ coprime (m,n)} = {m | 0 < m /\\ m < n}")),5,9,11,23;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC EQ_TRANS),5,9,11,24;
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((FINITE :(num->bool)->bool)
           ((GSPEC :(num->bool)->num->bool)
            (\(v :num).
             (((?) :(num->bool)->bool)
              (\(m :num).
               ((((SETSPEC :num->bool->num->bool) (v :num))
                 ((((/\) :bool->bool->bool)
                   ((((<) :num->num->bool)
                     ((NUMERAL :num->num) (_0 :num))) (m :num)))
                  ((((<) :num->num->bool) (m :num)) (n :num))))
                (m :num))))))))
         ((((=) :num->num->bool)
           ((CARD :(num->bool)->num)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(m :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((((/\) :bool->bool->bool)
                    ((((<) :num->num->bool)
                      ((NUMERAL :num->num) (_0 :num))) (m :num)))
                   ((((<) :num->num->bool) (m :num)) (n :num))))
                 (m :num))))))))
          ((((-) :num->num->num) (n :num))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
       ((((=) :bool->bool->bool)
         ((((=) :num->num->bool)
           ((CARD :(num->bool)->num)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(m :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((((/\) :bool->bool->bool)
                    ((((<) :num->num->bool)
                      ((NUMERAL :num->num) (_0 :num))) (m :num)))
                   ((((/\) :bool->bool->bool)
                     ((((<) :num->num->bool) (m :num)) (n :num)))
                    ((num_coprime :num#num->bool)
                     ((((,) :num->num->num#num) (m :num)) (n :num))))))
                 (m :num))))))))
          ((((-) :num->num->num) (n :num))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
        (((!) :(num->bool)->bool)
         (\(m :num).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((<) :num->num->bool) ((NUMERAL :num->num) (_0 :num)))
               (m :num))) ((((<) :num->num->bool) (m :num)) (n :num))))
           ((num_coprime :num#num->bool)
            ((((,) :num->num->num#num) (n :num)) (m :num)))))))) [25]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ((o) SUBST1_TAC SYM))),5,9,10;
      {(m:num) | 0 < (m:num) /\ (m:num) < (n:num)} HAS_SIZE (n:num) - 1
      ==> ((phi:num->num) (n:num) = (n:num) - 1) =
          (!(m:num).
               0 < (m:num) /\ (m:num) < (n:num)
               ==> (num_coprime:num#num->bool) ((n:num),(m:num))) [26]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [PHI_ANOTHER; HAS_SIZE]),5,9,25;
      ((phi:num->num) (n:num) = (n:num) - 1) =
      (!(m:num).
           0 < (m:num) /\ (m:num) < (n:num)
           ==> (num_coprime:num#num->bool) ((n:num),(m:num))) [27]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPEC (parse_term "n:num") FINITE_NUMBER_SEGMENT)),5,9,26;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [PHI_1; ARITH]),5,9,27;
    ((phi:num->num) (n:num) = (n:num) - 1 /\ ~((n:num) = 1)) =
    (~((n:num) = 1) /\
     (!(m:num).
          0 < (m:num) /\ (m:num) < (n:num)
          ==> (num_coprime:num#num->bool) ((n:num),(m:num)))) [28]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n = 1")),5,6,8;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),5,28;
  ((phi:num->num) (n:num) = (n:num) - 1 /\
   ~((n:num) = 0) /\
   ~((n:num) = 1)) =
  (~((n:num) = 0) /\
   ~((n:num) = 1) /\
   (!(m:num).
        0 < (m:num) /\ (m:num) < (n:num)
        ==> (num_coprime:num#num->bool) ((n:num),(m:num)))) [29]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),2,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [PRIME]),29;
|miz}));;

let PHI_PRIME = Miz3_inline.prove
 (`!p. prime p ==> phi p = p - 1`,
  ("@binding:Library/pratt.ml:260:4:PHI_PRIME:0", {miz|!(p:num).
    (prime:num->bool) (p:num) ==> (phi:num->num) (p:num) = (p:num) - 1 [1] by MESON_TAC [PHI_PRIME_EQ];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Fermat's Little theorem.                                                  *)
(* ------------------------------------------------------------------------- *)

let DIFFERENCE_POS_LEMMA = Miz3_inline.prove
 (`b <= a /\
   (?x1 x2. x1 * n + a = x2 * n + b)
   ==> ?x. a = x * n + b`,
  ("@binding:Library/pratt.ml:268:4:DIFFERENCE_POS_LEMMA:0", {miz|parameter a n b be num;
(b:num) <= (a:num) /\
(?(x1:num) (x2:num).
     (x1:num) * (n:num) + (a:num) = (x2:num) * (n:num) + (b:num))
==> (?(x:num). (a:num) = (x:num) * (n:num) + (b:num)) [1]
proof
  !(x1:num) (x2:num).
      (x1:num) * (n:num) + (a:num) = (x2:num) * (n:num) + (b:num)
      ==> (b:num) <= (a:num)
      ==> (?(x:num). (a:num) = (x:num) * (n:num) + (b:num)) [2]
  proof
    let x1 x2 be num;
    assume (x1:num) * (n:num) + (a:num) = (x2:num) * (n:num) + (b:num) [3];
    assume (b:num) <= (a:num) [4];
    (x1:num) * (n:num) + (a:num) = (x2:num) * (n:num) + (b:num) /\
    (b:num) <= (a:num)
    ==> (a:num) = (x2:num) * (n:num) - (x1:num) * (n:num) + (b:num) [5]
      from ARITH_TAC;
    (x1:num) * (n:num) + (a:num) = (x2:num) * (n:num) + (b:num) /\
    (b:num) <= (a:num)
    ==> (a:num) = ((x2:num) - (x1:num)) * (n:num) + (b:num) [6]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_SUB_DISTRIB]),5;
    (a:num) = ((x2:num) - (x1:num)) * (n:num) + (b:num) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),4,3,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "x2 - x1")),4,3,7;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

let ITSET_MODMULT = Miz3_inline.prove
 (`!n s. FINITE s /\ ~(n = 0) /\ ~(n = 1) /\ coprime(a,n)
       ==> (!b. b IN s ==> b < n)
           ==> (ITSET (\x y. (x * y) MOD n) (IMAGE (\b. (a * b) MOD n) s) 1 =
                (a EXP (CARD s) * ITSET (\x y. (x * y) MOD n) s 1) MOD n)`,
  ("@binding:Library/pratt.ml:276:4:ITSET_MODMULT:0", {miz|parameter a be num;
!(n:num) (s:num->bool).
    (FINITE:(num->bool)->bool) (s:num->bool) /\
    ~((n:num) = 0) /\
    ~((n:num) = 1) /\
    (num_coprime:num#num->bool) ((a:num),(n:num))
    ==> (!(b:num). (b:num) IN (s:num->bool) ==> (b:num) < (n:num))
    ==> (ITSET:(num->num->num)->(num->bool)->num->num)
        (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
        ((IMAGE:(num->num)->(num->bool)->num->bool)
         (\(b:num). ((a:num) * (b:num)) MOD (n:num))
        (s:num->bool))
        1 =
        ((a:num) EXP (CARD:(num->bool)->num) (s:num->bool) *
         (ITSET:(num->num->num)->(num->bool)->num->num)
         (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
         (s:num->bool)
         1) MOD
        (n:num) [1]
proof
  let n be num;
  (n:num) = 0
  ==> (!(s:num->bool).
           (FINITE:(num->bool)->bool) (s:num->bool) /\
           ~((n:num) = 0) /\
           ~((n:num) = 1) /\
           (num_coprime:num#num->bool) ((a:num),(n:num))
           ==> (!(b:num).
                    (b:num) IN (s:num->bool) ==> (b:num) < (n:num))
           ==> (ITSET:(num->num->num)->(num->bool)->num->num)
               (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
               ((IMAGE:(num->num)->(num->bool)->num->bool)
                (\(b:num). ((a:num) * (b:num)) MOD (n:num))
               (s:num->bool))
               1 =
               ((a:num) EXP (CARD:(num->bool)->num) (s:num->bool) *
                (ITSET:(num->num->num)->(num->bool)->num->num)
                (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                (s:num->bool)
                1) MOD
               (n:num)) [2]
  proof
    assume (n:num) = 0 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
  ~((n:num) = 0)
  ==> (!(s:num->bool).
           (FINITE:(num->bool)->bool) (s:num->bool) /\
           ~((n:num) = 0) /\
           ~((n:num) = 1) /\
           (num_coprime:num#num->bool) ((a:num),(n:num))
           ==> (!(b:num).
                    (b:num) IN (s:num->bool) ==> (b:num) < (n:num))
           ==> (ITSET:(num->num->num)->(num->bool)->num->num)
               (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
               ((IMAGE:(num->num)->(num->bool)->num->bool)
                (\(b:num). ((a:num) * (b:num)) MOD (n:num))
               (s:num->bool))
               1 =
               ((a:num) EXP (CARD:(num->bool)->num) (s:num->bool) *
                (ITSET:(num->num->num)->(num->bool)->num->num)
                (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                (s:num->bool)
                1) MOD
               (n:num)) [4]
  proof
    assume ~((n:num) = 0) [5];
    (n:num) = 1
    ==> (!(s:num->bool).
             (FINITE:(num->bool)->bool) (s:num->bool) /\
             ~((n:num) = 1) /\
             (num_coprime:num#num->bool) ((a:num),(n:num))
             ==> (!(b:num).
                      (b:num) IN (s:num->bool) ==> (b:num) < (n:num))
             ==> (ITSET:(num->num->num)->(num->bool)->num->num)
                 (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                 ((IMAGE:(num->num)->(num->bool)->num->bool)
                  (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                 (s:num->bool))
                 1 =
                 ((a:num) EXP (CARD:(num->bool)->num) (s:num->bool) *
                  (ITSET:(num->num->num)->(num->bool)->num->num)
                  (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                  (s:num->bool)
                  1) MOD
                 (n:num)) [6]
    proof
      assume (n:num) = 1 [7];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),5,7;
    ~((n:num) = 1)
    ==> (!(s:num->bool).
             (FINITE:(num->bool)->bool) (s:num->bool) /\
             ~((n:num) = 1) /\
             (num_coprime:num#num->bool) ((a:num),(n:num))
             ==> (!(b:num).
                      (b:num) IN (s:num->bool) ==> (b:num) < (n:num))
             ==> (ITSET:(num->num->num)->(num->bool)->num->num)
                 (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                 ((IMAGE:(num->num)->(num->bool)->num->bool)
                  (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                 (s:num->bool))
                 1 =
                 ((a:num) EXP (CARD:(num->bool)->num) (s:num->bool) *
                  (ITSET:(num->num->num)->(num->bool)->num->num)
                  (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                  (s:num->bool)
                  1) MOD
                 (n:num)) [8]
    proof
      assume ~((n:num) = 1) [9];
      (num_coprime:num#num->bool) ((a:num),(n:num))
      ==> (!(s:num->bool).
               (FINITE:(num->bool)->bool) (s:num->bool) /\
               (num_coprime:num#num->bool) ((a:num),(n:num))
               ==> (!(b:num).
                        (b:num) IN (s:num->bool) ==> (b:num) < (n:num))
               ==> (ITSET:(num->num->num)->(num->bool)->num->num)
                   (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                   ((IMAGE:(num->num)->(num->bool)->num->bool)
                    (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                   (s:num->bool))
                   1 =
                   ((a:num) EXP (CARD:(num->bool)->num) (s:num->bool) *
                    (ITSET:(num->num->num)->(num->bool)->num->num)
                    (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                    (s:num->bool)
                    1) MOD
                   (n:num)) [10]
      proof
        assume (num_coprime:num#num->bool) ((a:num),(n:num)) [11];
        !(x:num) (y:num) (s:num).
            ~((x:num) = (y:num))
            ==> ((x:num) * (y:num) * (s:num)) MOD (n:num) =
                ((y:num) * (x:num) * (s:num)) MOD (n:num) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [MULT_AC]),5,9,11;
        !(x:num) (y:num) (s:num).
            ~((x:num) = (y:num))
            ==> (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                (x:num)
                ((\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                 (y:num)
                (s:num)) =
                (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                (y:num)
                ((\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                 (x:num)
                (s:num)) [13]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [MOD_MULT_RMOD])),5,9,11,12;
        (!(x:num) (s:num->bool).
             (FINITE:(num->bool)->bool) (s:num->bool)
             ==> (ITSET:(num->num->num)->(num->bool)->num->num)
                 (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                 ((x:num) INSERT (s:num->bool))
                 1 =
                 (if (x:num) IN (s:num->bool)
                  then (ITSET:(num->num->num)->(num->bool)->num->num)
                       (\(x:num) (y:num).
                            ((x:num) * (y:num)) MOD (n:num))
                       (s:num->bool)
                       1
                  else ((x:num) *
                        (ITSET:(num->num->num)->(num->bool)->num->num)
                        (\(x:num) (y:num).
                             ((x:num) * (y:num)) MOD (n:num))
                        (s:num->bool)
                        1) MOD
                       (n:num)))
        ==> (ITSET:(num->num->num)->(num->bool)->num->num)
            (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
            {}
            1 =
            1
        ==> ((!(b:num). (b:num) IN {} ==> (b:num) < (n:num))
             ==> (ITSET:(num->num->num)->(num->bool)->num->num)
                 (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                 ((IMAGE:(num->num)->(num->bool)->num->bool)
                  (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                 {})
                 1 =
                 ((a:num) EXP (CARD:(num->bool)->num) {} *
                  (ITSET:(num->num->num)->(num->bool)->num->num)
                  (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                  {}
                  1) MOD
                 (n:num)) /\
            (!(x:num) (s:num->bool).
                 ((!(b:num).
                       (b:num) IN (s:num->bool) ==> (b:num) < (n:num))
                  ==> (ITSET:(num->num->num)->(num->bool)->num->num)
                      (\(x:num) (y:num).
                           ((x:num) * (y:num)) MOD (n:num))
                      ((IMAGE:(num->num)->(num->bool)->num->bool)
                       (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                      (s:num->bool))
                      1 =
                      ((a:num) EXP
                       (CARD:(num->bool)->num) (s:num->bool) *
                       (ITSET:(num->num->num)->(num->bool)->num->num)
                       (\(x:num) (y:num).
                            ((x:num) * (y:num)) MOD (n:num))
                       (s:num->bool)
                       1) MOD
                      (n:num)) /\
                 ~((x:num) IN (s:num->bool)) /\
                 (FINITE:(num->bool)->bool) (s:num->bool)
                 ==> (!(b:num).
                          (b:num) IN (x:num) INSERT (s:num->bool)
                          ==> (b:num) < (n:num))
                 ==> (ITSET:(num->num->num)->(num->bool)->num->num)
                     (\(x:num) (y:num).
                          ((x:num) * (y:num)) MOD (n:num))
                     ((IMAGE:(num->num)->(num->bool)->num->bool)
                      (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                     ((x:num) INSERT (s:num->bool)))
                     1 =
                     ((a:num) EXP
                      (CARD:(num->bool)->num)
                      ((x:num) INSERT (s:num->bool)) *
                      (ITSET:(num->num->num)->(num->bool)->num->num)
                      (\(x:num) (y:num).
                           ((x:num) * (y:num)) MOD (n:num))
                      ((x:num) INSERT (s:num->bool))
                      1) MOD
                     (n:num)) [14]
        proof
          assume !(x:num) (s:num->bool).
                     (FINITE:(num->bool)->bool) (s:num->bool)
                     ==> (ITSET:(num->num->num)->(num->bool)->num->num)
                         (\(x:num) (y:num).
                              ((x:num) * (y:num)) MOD (n:num))
                         ((x:num) INSERT (s:num->bool))
                         1 =
                         (if (x:num) IN (s:num->bool)
                          then (ITSET:(num->num->num)->(num->bool)->num->num)
                               (\(x:num) (y:num).
                                    ((x:num) * (y:num)) MOD (n:num))
                               (s:num->bool)
                               1
                          else ((x:num) *
                                (ITSET:(num->num->num)->(num->bool)->num->num)
                                (\(x:num) (y:num).
                                     ((x:num) * (y:num)) MOD (n:num))
                                (s:num->bool)
                                1) MOD
                               (n:num)) [15];
          assume (ITSET:(num->num->num)->(num->bool)->num->num)
                 (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                 {}
                 1 =
                 1 [16];
          (!(b:num). (b:num) IN {} ==> (b:num) < (n:num))
          ==> 1 = 1 MOD (n:num) [17]
          proof
            assume !(b:num). (b:num) IN {} ==> (b:num) < (n:num) [18];
            ~((n:num) = 1) ==> ~((n:num) = 0) ==> 1 < (n:num) [19]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ARITH_TAC),11,16,15,18;
            1 < (n:num) [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC [parse_term "~(n = 0)"; parse_term "~(n = 1)"]),5,9,11,16,15,18,19;
            1 = 0 * (n:num) + 1 /\ 1 < (n:num) [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES; MULT_CLAUSES]),5,9,11,16,15,18,20;
            ?(q:num). 1 = (q:num) * (n:num) + 1 /\ 1 < (n:num) [22]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "0")),5,9,11,16,15,18,21;
            1 MOD (n:num) = 1 [23]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MOD_UNIQ),5,9,11,16,15,18,22;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),5,9,11,16,15,18,23;
          (!(b:num). (b:num) IN {} ==> (b:num) < (n:num))
          ==> 1 = ((a:num) EXP 0 * 1) MOD (n:num) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXP; MULT_CLAUSES]),5,9,11,16,15,17;
          !(b:num) (s:num->bool).
              ((!(b:num).
                    (b:num) IN (s:num->bool) ==> (b:num) < (n:num))
               ==> (ITSET:(num->num->num)->(num->bool)->num->num)
                   (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                   ((IMAGE:(num->num)->(num->bool)->num->bool)
                    (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                   (s:num->bool))
                   1 =
                   ((a:num) EXP (CARD:(num->bool)->num) (s:num->bool) *
                    (ITSET:(num->num->num)->(num->bool)->num->num)
                    (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                    (s:num->bool)
                    1) MOD
                   (n:num)) /\
              ~((b:num) IN (s:num->bool)) /\
              (FINITE:(num->bool)->bool) (s:num->bool)
              ==> (!(b':num).
                       (b':num) IN (b:num) INSERT (s:num->bool)
                       ==> (b':num) < (n:num))
              ==> (if ((a:num) * (b:num)) MOD (n:num) IN
                      (IMAGE:(num->num)->(num->bool)->num->bool)
                      (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                      (s:num->bool)
                   then (ITSET:(num->num->num)->(num->bool)->num->num)
                        (\(x:num) (y:num).
                             ((x:num) * (y:num)) MOD (n:num))
                        ((IMAGE:(num->num)->(num->bool)->num->bool)
                         (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                        (s:num->bool))
                        1
                   else (((a:num) * (b:num)) MOD (n:num) *
                         (ITSET:(num->num->num)->(num->bool)->num->num)
                         (\(x:num) (y:num).
                              ((x:num) * (y:num)) MOD (n:num))
                         ((IMAGE:(num->num)->(num->bool)->num->bool)
                          (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                         (s:num->bool))
                         1) MOD
                        (n:num)) =
                  ((a:num) EXP
                   (SUC:num->num)
                   ((CARD:(num->bool)->num) (s:num->bool)) *
                   ((b:num) *
                    (ITSET:(num->num->num)->(num->bool)->num->num)
                    (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                    (s:num->bool)
                    1) MOD
                   (n:num)) MOD
                  (n:num) [25]
          proof
            let b be num;
            !(s:num->bool).
                ((!(b:num).
                      (b:num) IN (s:num->bool) ==> (b:num) < (n:num))
                 ==> (ITSET:(num->num->num)->(num->bool)->num->num)
                     (\(x:num) (y:num).
                          ((x:num) * (y:num)) MOD (n:num))
                     ((IMAGE:(num->num)->(num->bool)->num->bool)
                      (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                     (s:num->bool))
                     1 =
                     ((a:num) EXP (CARD:(num->bool)->num) (s:num->bool) *
                      (ITSET:(num->num->num)->(num->bool)->num->num)
                      (\(x:num) (y:num).
                           ((x:num) * (y:num)) MOD (n:num))
                      (s:num->bool)
                      1) MOD
                     (n:num)) /\
                ~((b:num) IN (s:num->bool)) /\
                (FINITE:(num->bool)->bool) (s:num->bool)
                ==> (!(b':num).
                         (b':num) IN (b:num) INSERT (s:num->bool)
                         ==> (b':num) < (n:num))
                ==> (if ((a:num) * (b:num)) MOD (n:num) IN
                        (IMAGE:(num->num)->(num->bool)->num->bool)
                        (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                        (s:num->bool)
                     then (ITSET:(num->num->num)->(num->bool)->num->num)
                          (\(x:num) (y:num).
                               ((x:num) * (y:num)) MOD (n:num))
                          ((IMAGE:(num->num)->(num->bool)->num->bool)
                           (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                          (s:num->bool))
                          1
                     else (((a:num) * (b:num)) MOD (n:num) *
                           (ITSET:(num->num->num)->(num->bool)->num->num)
                           (\(x:num) (y:num).
                                ((x:num) * (y:num)) MOD (n:num))
                           ((IMAGE:(num->num)->(num->bool)->num->bool)
                            (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                           (s:num->bool))
                           1) MOD
                          (n:num)) =
                    ((a:num) EXP
                     (SUC:num->num)
                     ((CARD:(num->bool)->num) (s:num->bool)) *
                     ((b:num) *
                      (ITSET:(num->num->num)->(num->bool)->num->num)
                      (\(x:num) (y:num).
                           ((x:num) * (y:num)) MOD (n:num))
                      (s:num->bool)
                      1) MOD
                     (n:num)) MOD
                    (n:num) [26]
            proof
              let s be num->bool;
              (FINITE:(num->bool)->bool) (s:num->bool)
              ==> ~((b:num) IN (s:num->bool))
              ==> ((!(b:num).
                        (b:num) IN (s:num->bool) ==> (b:num) < (n:num))
                   ==> (ITSET:(num->num->num)->(num->bool)->num->num)
                       (\(x:num) (y:num).
                            ((x:num) * (y:num)) MOD (n:num))
                       ((IMAGE:(num->num)->(num->bool)->num->bool)
                        (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                       (s:num->bool))
                       1 =
                       ((a:num) EXP
                        (CARD:(num->bool)->num) (s:num->bool) *
                        (ITSET:(num->num->num)->(num->bool)->num->num)
                        (\(x:num) (y:num).
                             ((x:num) * (y:num)) MOD (n:num))
                        (s:num->bool)
                        1) MOD
                       (n:num))
              ==> (!(b':num).
                       (b':num) IN (b:num) INSERT (s:num->bool)
                       ==> (b':num) < (n:num))
              ==> (if ((a:num) * (b:num)) MOD (n:num) IN
                      (IMAGE:(num->num)->(num->bool)->num->bool)
                      (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                      (s:num->bool)
                   then (ITSET:(num->num->num)->(num->bool)->num->num)
                        (\(x:num) (y:num).
                             ((x:num) * (y:num)) MOD (n:num))
                        ((IMAGE:(num->num)->(num->bool)->num->bool)
                         (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                        (s:num->bool))
                        1
                   else (((a:num) * (b:num)) MOD (n:num) *
                         (ITSET:(num->num->num)->(num->bool)->num->num)
                         (\(x:num) (y:num).
                              ((x:num) * (y:num)) MOD (n:num))
                         ((IMAGE:(num->num)->(num->bool)->num->bool)
                          (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                         (s:num->bool))
                         1) MOD
                        (n:num)) =
                  ((a:num) EXP
                   (SUC:num->num)
                   ((CARD:(num->bool)->num) (s:num->bool)) *
                   ((b:num) *
                    (ITSET:(num->num->num)->(num->bool)->num->num)
                    (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                    (s:num->bool)
                    1) MOD
                   (n:num)) MOD
                  (n:num) [27]
              proof
                assume (FINITE:(num->bool)->bool) (s:num->bool) [28];
                assume ~((b:num) IN (s:num->bool)) [29];
                (!(b:num).
                     (b:num) IN (s:num->bool) ==> (b:num) < (n:num))
                ==> ((!(b:num).
                          (b:num) IN (s:num->bool)
                          ==> (b:num) < (n:num))
                     ==> (ITSET:(num->num->num)->(num->bool)->num->num)
                         (\(x:num) (y:num).
                              ((x:num) * (y:num)) MOD (n:num))
                         ((IMAGE:(num->num)->(num->bool)->num->bool)
                          (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                         (s:num->bool))
                         1 =
                         ((a:num) EXP
                          (CARD:(num->bool)->num) (s:num->bool) *
                          (ITSET:(num->num->num)->(num->bool)->num->num)
                          (\(x:num) (y:num).
                               ((x:num) * (y:num)) MOD (n:num))
                          (s:num->bool)
                          1) MOD
                         (n:num))
                ==> (!(b':num).
                         (b':num) = (b:num) ==> (b':num) < (n:num)) /\
                    (!(b':num).
                         (b':num) IN (s:num->bool)
                         ==> (b':num) < (n:num))
                ==> (if ((a:num) * (b:num)) MOD (n:num) IN
                        (IMAGE:(num->num)->(num->bool)->num->bool)
                        (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                        (s:num->bool)
                     then (ITSET:(num->num->num)->(num->bool)->num->num)
                          (\(x:num) (y:num).
                               ((x:num) * (y:num)) MOD (n:num))
                          ((IMAGE:(num->num)->(num->bool)->num->bool)
                           (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                          (s:num->bool))
                          1
                     else (((a:num) * (b:num)) MOD (n:num) *
                           (ITSET:(num->num->num)->(num->bool)->num->num)
                           (\(x:num) (y:num).
                                ((x:num) * (y:num)) MOD (n:num))
                           ((IMAGE:(num->num)->(num->bool)->num->bool)
                            (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                           (s:num->bool))
                           1) MOD
                          (n:num)) =
                    ((a:num) EXP
                     (SUC:num->num)
                     ((CARD:(num->bool)->num) (s:num->bool)) *
                     ((b:num) *
                      (ITSET:(num->num->num)->(num->bool)->num->num)
                      (\(x:num) (y:num).
                           ((x:num) * (y:num)) MOD (n:num))
                      (s:num->bool)
                      1) MOD
                     (n:num)) MOD
                    (n:num) [30]
                proof
                  assume !(b:num).
                             (b:num) IN (s:num->bool)
                             ==> (b:num) < (n:num) [31];
                  (ITSET:(num->num->num)->(num->bool)->num->num)
                  (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                  ((IMAGE:(num->num)->(num->bool)->num->bool)
                   (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                  (s:num->bool))
                  1 =
                  ((a:num) EXP (CARD:(num->bool)->num) (s:num->bool) *
                   (ITSET:(num->num->num)->(num->bool)->num->num)
                   (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                   (s:num->bool)
                   1) MOD
                  (n:num)
                  ==> (!(b':num).
                           (b':num) = (b:num) ==> (b':num) < (n:num))
                  ==> (if ((a:num) * (b:num)) MOD (n:num) IN
                          (IMAGE:(num->num)->(num->bool)->num->bool)
                          (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                          (s:num->bool)
                       then (ITSET:(num->num->num)->(num->bool)->num->num)
                            (\(x:num) (y:num).
                                 ((x:num) * (y:num)) MOD (n:num))
                            ((IMAGE:(num->num)->(num->bool)->num->bool)
                             (\(b:num).
                                  ((a:num) * (b:num)) MOD (n:num))
                            (s:num->bool))
                            1
                       else (((a:num) * (b:num)) MOD (n:num) *
                             (ITSET:(num->num->num)->(num->bool)->num->num)
                             (\(x:num) (y:num).
                                  ((x:num) * (y:num)) MOD (n:num))
                             ((IMAGE:(num->num)->(num->bool)->num->bool)
                              (\(b:num).
                                   ((a:num) * (b:num)) MOD (n:num))
                             (s:num->bool))
                             1) MOD
                            (n:num)) =
                      ((a:num) EXP
                       (SUC:num->num)
                       ((CARD:(num->bool)->num) (s:num->bool)) *
                       ((b:num) *
                        (ITSET:(num->num->num)->(num->bool)->num->num)
                        (\(x:num) (y:num).
                             ((x:num) * (y:num)) MOD (n:num))
                        (s:num->bool)
                        1) MOD
                       (n:num)) MOD
                      (n:num) [32]
                  proof
                    assume (ITSET:(num->num->num)->(num->bool)->num->num)
                           (\(x:num) (y:num).
                                ((x:num) * (y:num)) MOD (n:num))
                           ((IMAGE:(num->num)->(num->bool)->num->bool)
                            (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                           (s:num->bool))
                           1 =
                           ((a:num) EXP
                            (CARD:(num->bool)->num) (s:num->bool) *
                            (ITSET:(num->num->num)->(num->bool)->num->num)
                            (\(x:num) (y:num).
                                 ((x:num) * (y:num)) MOD (n:num))
                            (s:num->bool)
                            1) MOD
                           (n:num) [33];
                    (b:num) < (n:num)
                    ==> (if ((a:num) * (b:num)) MOD (n:num) IN
                            (IMAGE:(num->num)->(num->bool)->num->bool)
                            (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                            (s:num->bool)
                         then (ITSET:(num->num->num)->(num->bool)->num->num)
                              (\(x:num) (y:num).
                                   ((x:num) * (y:num)) MOD (n:num))
                              ((IMAGE:(num->num)->(num->bool)->num->bool)
                               (\(b:num).
                                    ((a:num) * (b:num)) MOD (n:num))
                              (s:num->bool))
                              1
                         else (((a:num) * (b:num)) MOD (n:num) *
                               (ITSET:(num->num->num)->(num->bool)->num->num)
                               (\(x:num) (y:num).
                                    ((x:num) * (y:num)) MOD (n:num))
                               ((IMAGE:(num->num)->(num->bool)->num->bool)
                                (\(b:num).
                                     ((a:num) * (b:num)) MOD (n:num))
                               (s:num->bool))
                               1) MOD
                              (n:num)) =
                        ((a:num) EXP
                         (SUC:num->num)
                         ((CARD:(num->bool)->num) (s:num->bool)) *
                         ((b:num) *
                          (ITSET:(num->num->num)->(num->bool)->num->num)
                          (\(x:num) (y:num).
                               ((x:num) * (y:num)) MOD (n:num))
                          (s:num->bool)
                          1) MOD
                         (n:num)) MOD
                        (n:num) [34]
                    proof
                      assume (b:num) < (n:num) [35];
                      !(c:num).
                          ((a:num) * (b:num)) MOD (n:num) =
                          ((a:num) * (c:num)) MOD (n:num) /\
                          (c:num) IN (s:num->bool)
                          ==> (F:bool) [36]
                      proof
                        let c be num;
                        (c:num) IN (s:num->bool)
                        ==> ((a:num) * (b:num)) MOD (n:num) =
                            ((a:num) * (c:num)) MOD (n:num)
                        ==> (F:bool) [37]
                        proof
                          assume (c:num) IN (s:num->bool) [38];
                          ((a:num) * (b:num) == (a:num) * (c:num))
                          ((num_mod:num->num->num->bool) (n:num))
                          ==> (F:bool) [39]
                          proof
                            assume ((a:num) * (b:num) ==
                                    (a:num) * (c:num))
                                   ((num_mod:num->num->num->bool)
                                   (n:num)) [40];
                            (num_coprime:num#num->bool)
                            ((a:num),(n:num)) /\
                            ((a:num) * (b:num) == (a:num) * (c:num))
                            ((num_mod:num->num->num->bool) (n:num)) [41]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,9,11,16,15,28,31,33,35,38,40;
                            ?(a:num).
                                (num_coprime:num#num->bool)
                                ((a:num),(n:num)) /\
                                ((a:num) * (b:num) ==
                                 (a:num) * (c:num))
                                ((num_mod:num->num->num->bool) (n:num)) [42]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "a:num")),5,9,11,16,15,28,31,33,35,38,40,41;
                            ((b:num) == (c:num))
                            ((num_mod:num->num->num->bool) (n:num)) [43]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONG_MULT_LCANCEL),5,9,11,16,15,28,31,33,35,38,40,42;
                            (b:num) MOD (n:num) = (c:num) MOD (n:num) [44]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM CONG]),5,9,11,16,15,28,31,33,35,38,40,43;
                            (b:num) MOD (n:num) = (c:num) MOD (n:num)
                            ==> (b:num) = (c:num) [45]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [MOD_LT]),5,9,11,16,15,28,31,33,35,38,40;
                            (b:num) = (c:num) [46]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "b MOD n = c MOD n") MP_TAC),5,9,11,16,15,28,31,33,35,38,40,44,45;
                            (b:num) IN (s:num->bool) [47]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "b:num = c") (fun th -> ASM_REWRITE_TAC [th])),5,9,11,16,15,28,31,33,35,38,40,46;
                            ~((b:num) IN (s:num->bool)) ==> (F:bool) [48]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),5,9,11,16,15,28,31,33,35,38,40,47;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(b:num IN s)")),5,9,11,16,15,29,28,31,33,35,38,40,48;
                          ~((a:num) * (b:num) == (a:num) * (c:num))
                           ((num_mod:num->num->num->bool) (n:num)) [49]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),5,9,11,16,15,29,28,31,33,35,38,39;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM CONG]),5,9,11,16,15,29,28,31,33,35,38,49;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)),5,9,11,16,15,29,28,31,33,35,37;
                      ~(?(x:num).
                            ((a:num) * (b:num)) MOD (n:num) =
                            ((a:num) * (x:num)) MOD (n:num) /\
                            (x:num) IN (s:num->bool)) [50]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "c:num") MP_TAC)),5,9,11,16,15,29,28,31,33,35,36;
                      ~(((a:num) * (b:num)) MOD (n:num) IN
                        (IMAGE:(num->num)->(num->bool)->num->bool)
                        (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                        (s:num->bool)) [51]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_IMAGE]),5,9,11,16,15,29,28,31,33,35,50;
                      (((a:num) * (b:num)) *
                       (a:num) EXP
                       (CARD:(num->bool)->num) (s:num->bool) *
                       (ITSET:(num->num->num)->(num->bool)->num->num)
                       (\(x:num) (y:num).
                            ((x:num) * (y:num)) MOD (n:num))
                       (s:num->bool)
                       1) MOD
                      (n:num) =
                      (((a:num) *
                        (a:num) EXP
                        (CARD:(num->bool)->num) (s:num->bool)) *
                       (b:num) *
                       (ITSET:(num->num->num)->(num->bool)->num->num)
                       (\(x:num) (y:num).
                            ((x:num) * (y:num)) MOD (n:num))
                       (s:num->bool)
                       1) MOD
                      (n:num) [52]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [MULT_AC]),5,9,11,16,15,29,28,31,33,35;
                      (((a:num) * (b:num)) MOD (n:num) *
                       (ITSET:(num->num->num)->(num->bool)->num->num)
                       (\(x:num) (y:num).
                            ((x:num) * (y:num)) MOD (n:num))
                       ((IMAGE:(num->num)->(num->bool)->num->bool)
                        (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                       (s:num->bool))
                       1) MOD
                      (n:num) =
                      (((a:num) *
                        (a:num) EXP
                        (CARD:(num->bool)->num) (s:num->bool)) *
                       ((b:num) *
                        (ITSET:(num->num->num)->(num->bool)->num->num)
                        (\(x:num) (y:num).
                             ((x:num) * (y:num)) MOD (n:num))
                        (s:num->bool)
                        1) MOD
                       (n:num)) MOD
                      (n:num) [53]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [MOD_MULT_LMOD; MOD_MULT_RMOD]),5,9,11,16,15,29,28,31,33,35,52;
                      (((a:num) * (b:num)) MOD (n:num) *
                       (ITSET:(num->num->num)->(num->bool)->num->num)
                       (\(x:num) (y:num).
                            ((x:num) * (y:num)) MOD (n:num))
                       ((IMAGE:(num->num)->(num->bool)->num->bool)
                        (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                       (s:num->bool))
                       1) MOD
                      (n:num) =
                      ((a:num) EXP
                       (SUC:num->num)
                       ((CARD:(num->bool)->num) (s:num->bool)) *
                       ((b:num) *
                        (ITSET:(num->num->num)->(num->bool)->num->num)
                        (\(x:num) (y:num).
                             ((x:num) * (y:num)) MOD (n:num))
                        (s:num->bool)
                        1) MOD
                       (n:num)) MOD
                      (n:num) [54]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXP]),5,9,11,16,15,29,28,31,33,35,53;
                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~((a * b) MOD n IN IMAGE (\\b. (a * b) MOD n) s)")
  (fun th -> REWRITE_TAC [th])),5,9,11,16,15,29,28,31,33,35,51,54;
                    ((b:num) = (b:num) ==> (b:num) < (n:num))
                    ==> (if ((a:num) * (b:num)) MOD (n:num) IN
                            (IMAGE:(num->num)->(num->bool)->num->bool)
                            (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                            (s:num->bool)
                         then (ITSET:(num->num->num)->(num->bool)->num->num)
                              (\(x:num) (y:num).
                                   ((x:num) * (y:num)) MOD (n:num))
                              ((IMAGE:(num->num)->(num->bool)->num->bool)
                               (\(b:num).
                                    ((a:num) * (b:num)) MOD (n:num))
                              (s:num->bool))
                              1
                         else (((a:num) * (b:num)) MOD (n:num) *
                               (ITSET:(num->num->num)->(num->bool)->num->num)
                               (\(x:num) (y:num).
                                    ((x:num) * (y:num)) MOD (n:num))
                               ((IMAGE:(num->num)->(num->bool)->num->bool)
                                (\(b:num).
                                     ((a:num) * (b:num)) MOD (n:num))
                               (s:num->bool))
                               1) MOD
                              (n:num)) =
                        ((a:num) EXP
                         (SUC:num->num)
                         ((CARD:(num->bool)->num) (s:num->bool)) *
                         ((b:num) *
                          (ITSET:(num->num->num)->(num->bool)->num->num)
                          (\(x:num) (y:num).
                               ((x:num) * (y:num)) MOD (n:num))
                          (s:num->bool)
                          1) MOD
                         (n:num)) MOD
                        (n:num) [55]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),5,9,11,16,15,29,28,31,33,34;
                    (!(b':num).
                         (b':num) = (b:num) ==> (b:num) < (n:num))
                    ==> (if ((a:num) * (b:num)) MOD (n:num) IN
                            (IMAGE:(num->num)->(num->bool)->num->bool)
                            (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                            (s:num->bool)
                         then (ITSET:(num->num->num)->(num->bool)->num->num)
                              (\(x:num) (y:num).
                                   ((x:num) * (y:num)) MOD (n:num))
                              ((IMAGE:(num->num)->(num->bool)->num->bool)
                               (\(b:num).
                                    ((a:num) * (b:num)) MOD (n:num))
                              (s:num->bool))
                              1
                         else (((a:num) * (b:num)) MOD (n:num) *
                               (ITSET:(num->num->num)->(num->bool)->num->num)
                               (\(x:num) (y:num).
                                    ((x:num) * (y:num)) MOD (n:num))
                               ((IMAGE:(num->num)->(num->bool)->num->bool)
                                (\(b:num).
                                     ((a:num) * (b:num)) MOD (n:num))
                               (s:num->bool))
                               1) MOD
                              (n:num)) =
                        ((a:num) EXP
                         (SUC:num->num)
                         ((CARD:(num->bool)->num) (s:num->bool)) *
                         ((b:num) *
                          (ITSET:(num->num->num)->(num->bool)->num->num)
                          (\(x:num) (y:num).
                               ((x:num) * (y:num)) MOD (n:num))
                          (s:num->bool)
                          1) MOD
                         (n:num)) MOD
                        (n:num) [56]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "b:num")))),5,9,11,16,15,29,28,31,33,55;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC []),5,9,11,16,15,29,28,31,33,56;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,9,11,16,15,29,28,31,32;
                ~(!(b:num).
                      (b:num) IN (s:num->bool) ==> (b:num) < (n:num))
                ==> ((!(b:num).
                          (b:num) IN (s:num->bool)
                          ==> (b:num) < (n:num))
                     ==> (ITSET:(num->num->num)->(num->bool)->num->num)
                         (\(x:num) (y:num).
                              ((x:num) * (y:num)) MOD (n:num))
                         ((IMAGE:(num->num)->(num->bool)->num->bool)
                          (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                         (s:num->bool))
                         1 =
                         ((a:num) EXP
                          (CARD:(num->bool)->num) (s:num->bool) *
                          (ITSET:(num->num->num)->(num->bool)->num->num)
                          (\(x:num) (y:num).
                               ((x:num) * (y:num)) MOD (n:num))
                          (s:num->bool)
                          1) MOD
                         (n:num))
                ==> (!(b':num).
                         (b':num) = (b:num) ==> (b':num) < (n:num)) /\
                    (!(b':num).
                         (b':num) IN (s:num->bool)
                         ==> (b':num) < (n:num))
                ==> (if ((a:num) * (b:num)) MOD (n:num) IN
                        (IMAGE:(num->num)->(num->bool)->num->bool)
                        (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                        (s:num->bool)
                     then (ITSET:(num->num->num)->(num->bool)->num->num)
                          (\(x:num) (y:num).
                               ((x:num) * (y:num)) MOD (n:num))
                          ((IMAGE:(num->num)->(num->bool)->num->bool)
                           (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                          (s:num->bool))
                          1
                     else (((a:num) * (b:num)) MOD (n:num) *
                           (ITSET:(num->num->num)->(num->bool)->num->num)
                           (\(x:num) (y:num).
                                ((x:num) * (y:num)) MOD (n:num))
                           ((IMAGE:(num->num)->(num->bool)->num->bool)
                            (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                           (s:num->bool))
                           1) MOD
                          (n:num)) =
                    ((a:num) EXP
                     (SUC:num->num)
                     ((CARD:(num->bool)->num) (s:num->bool)) *
                     ((b:num) *
                      (ITSET:(num->num->num)->(num->bool)->num->num)
                      (\(x:num) (y:num).
                           ((x:num) * (y:num)) MOD (n:num))
                      (s:num->bool)
                      1) MOD
                     (n:num)) MOD
                    (n:num) [57]
                proof
                  assume ~(!(b:num).
                               (b:num) IN (s:num->bool)
                               ==> (b:num) < (n:num)) [58];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,9,11,16,15,29,28,58;
                ((!(b:num).
                      (b:num) IN (s:num->bool) ==> (b:num) < (n:num))
                 ==> (ITSET:(num->num->num)->(num->bool)->num->num)
                     (\(x:num) (y:num).
                          ((x:num) * (y:num)) MOD (n:num))
                     ((IMAGE:(num->num)->(num->bool)->num->bool)
                      (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                     (s:num->bool))
                     1 =
                     ((a:num) EXP (CARD:(num->bool)->num) (s:num->bool) *
                      (ITSET:(num->num->num)->(num->bool)->num->num)
                      (\(x:num) (y:num).
                           ((x:num) * (y:num)) MOD (n:num))
                      (s:num->bool)
                      1) MOD
                     (n:num))
                ==> (!(b':num).
                         (b':num) = (b:num) ==> (b':num) < (n:num)) /\
                    (!(b':num).
                         (b':num) IN (s:num->bool)
                         ==> (b':num) < (n:num))
                ==> (if ((a:num) * (b:num)) MOD (n:num) IN
                        (IMAGE:(num->num)->(num->bool)->num->bool)
                        (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                        (s:num->bool)
                     then (ITSET:(num->num->num)->(num->bool)->num->num)
                          (\(x:num) (y:num).
                               ((x:num) * (y:num)) MOD (n:num))
                          ((IMAGE:(num->num)->(num->bool)->num->bool)
                           (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                          (s:num->bool))
                          1
                     else (((a:num) * (b:num)) MOD (n:num) *
                           (ITSET:(num->num->num)->(num->bool)->num->num)
                           (\(x:num) (y:num).
                                ((x:num) * (y:num)) MOD (n:num))
                           ((IMAGE:(num->num)->(num->bool)->num->bool)
                            (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                           (s:num->bool))
                           1) MOD
                          (n:num)) =
                    ((a:num) EXP
                     (SUC:num->num)
                     ((CARD:(num->bool)->num) (s:num->bool)) *
                     ((b:num) *
                      (ITSET:(num->num->num)->(num->bool)->num->num)
                      (\(x:num) (y:num).
                           ((x:num) * (y:num)) MOD (n:num))
                      (s:num->bool)
                      1) MOD
                     (n:num)) MOD
                    (n:num) [59]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "!b. b IN s ==> b < n")),5,9,11,16,15,29,28,30,57;
                ((!(b:num).
                      (b:num) IN (s:num->bool) ==> (b:num) < (n:num))
                 ==> (ITSET:(num->num->num)->(num->bool)->num->num)
                     (\(x:num) (y:num).
                          ((x:num) * (y:num)) MOD (n:num))
                     ((IMAGE:(num->num)->(num->bool)->num->bool)
                      (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                     (s:num->bool))
                     1 =
                     ((a:num) EXP (CARD:(num->bool)->num) (s:num->bool) *
                      (ITSET:(num->num->num)->(num->bool)->num->num)
                      (\(x:num) (y:num).
                           ((x:num) * (y:num)) MOD (n:num))
                      (s:num->bool)
                      1) MOD
                     (n:num))
                ==> (!(b':num).
                         ((b':num) = (b:num) ==> (b':num) < (n:num)) /\
                         ((b':num) IN (s:num->bool)
                          ==> (b':num) < (n:num)))
                ==> (if ((a:num) * (b:num)) MOD (n:num) IN
                        (IMAGE:(num->num)->(num->bool)->num->bool)
                        (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                        (s:num->bool)
                     then (ITSET:(num->num->num)->(num->bool)->num->num)
                          (\(x:num) (y:num).
                               ((x:num) * (y:num)) MOD (n:num))
                          ((IMAGE:(num->num)->(num->bool)->num->bool)
                           (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                          (s:num->bool))
                          1
                     else (((a:num) * (b:num)) MOD (n:num) *
                           (ITSET:(num->num->num)->(num->bool)->num->num)
                           (\(x:num) (y:num).
                                ((x:num) * (y:num)) MOD (n:num))
                           ((IMAGE:(num->num)->(num->bool)->num->bool)
                            (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                           (s:num->bool))
                           1) MOD
                          (n:num)) =
                    ((a:num) EXP
                     (SUC:num->num)
                     ((CARD:(num->bool)->num) (s:num->bool)) *
                     ((b:num) *
                      (ITSET:(num->num->num)->(num->bool)->num->num)
                      (\(x:num) (y:num).
                           ((x:num) * (y:num)) MOD (n:num))
                      (s:num->bool)
                      1) MOD
                     (n:num)) MOD
                    (n:num) [60]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_AND_THM]),5,9,11,16,15,29,28,59;
                ((!(b:num).
                      (b:num) IN (s:num->bool) ==> (b:num) < (n:num))
                 ==> (ITSET:(num->num->num)->(num->bool)->num->num)
                     (\(x:num) (y:num).
                          ((x:num) * (y:num)) MOD (n:num))
                     ((IMAGE:(num->num)->(num->bool)->num->bool)
                      (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                     (s:num->bool))
                     1 =
                     ((a:num) EXP (CARD:(num->bool)->num) (s:num->bool) *
                      (ITSET:(num->num->num)->(num->bool)->num->num)
                      (\(x:num) (y:num).
                           ((x:num) * (y:num)) MOD (n:num))
                      (s:num->bool)
                      1) MOD
                     (n:num))
                ==> (!(b':num).
                         (b':num) = (b:num) \/
                         (b':num) IN (s:num->bool)
                         ==> (b':num) < (n:num))
                ==> (if ((a:num) * (b:num)) MOD (n:num) IN
                        (IMAGE:(num->num)->(num->bool)->num->bool)
                        (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                        (s:num->bool)
                     then (ITSET:(num->num->num)->(num->bool)->num->num)
                          (\(x:num) (y:num).
                               ((x:num) * (y:num)) MOD (n:num))
                          ((IMAGE:(num->num)->(num->bool)->num->bool)
                           (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                          (s:num->bool))
                          1
                     else (((a:num) * (b:num)) MOD (n:num) *
                           (ITSET:(num->num->num)->(num->bool)->num->num)
                           (\(x:num) (y:num).
                                ((x:num) * (y:num)) MOD (n:num))
                           ((IMAGE:(num->num)->(num->bool)->num->bool)
                            (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                           (s:num->bool))
                           1) MOD
                          (n:num)) =
                    ((a:num) EXP
                     (SUC:num->num)
                     ((CARD:(num->bool)->num) (s:num->bool)) *
                     ((b:num) *
                      (ITSET:(num->num->num)->(num->bool)->num->num)
                      (\(x:num) (y:num).
                           ((x:num) * (y:num)) MOD (n:num))
                      (s:num->bool)
                      1) MOD
                     (n:num)) MOD
                    (n:num) [61]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "(a \\/ b ==> c) <=> (a ==> c) /\\ (b ==> c)")]),5,9,11,16,15,29,28,60;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_INSERT]),5,9,11,16,15,29,28,61;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)),5,9,11,16,15,27;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "s:num->bool")),5,9,11,16,15,26;
          !(x:num) (s:num->bool).
              ((!(b:num).
                    (b:num) IN (s:num->bool) ==> (b:num) < (n:num))
               ==> (ITSET:(num->num->num)->(num->bool)->num->num)
                   (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                   ((IMAGE:(num->num)->(num->bool)->num->bool)
                    (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                   (s:num->bool))
                   1 =
                   ((a:num) EXP (CARD:(num->bool)->num) (s:num->bool) *
                    (ITSET:(num->num->num)->(num->bool)->num->num)
                    (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                    (s:num->bool)
                    1) MOD
                   (n:num)) /\
              ~((x:num) IN (s:num->bool)) /\
              (FINITE:(num->bool)->bool) (s:num->bool)
              ==> (!(b:num).
                       (b:num) IN (x:num) INSERT (s:num->bool)
                       ==> (b:num) < (n:num))
              ==> (if ((a:num) * (x:num)) MOD (n:num) IN
                      (IMAGE:(num->num)->(num->bool)->num->bool)
                      (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                      (s:num->bool)
                   then (ITSET:(num->num->num)->(num->bool)->num->num)
                        (\(x:num) (y:num).
                             ((x:num) * (y:num)) MOD (n:num))
                        ((IMAGE:(num->num)->(num->bool)->num->bool)
                         (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                        (s:num->bool))
                        1
                   else (((a:num) * (x:num)) MOD (n:num) *
                         (ITSET:(num->num->num)->(num->bool)->num->num)
                         (\(x:num) (y:num).
                              ((x:num) * (y:num)) MOD (n:num))
                         ((IMAGE:(num->num)->(num->bool)->num->bool)
                          (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                         (s:num->bool))
                         1) MOD
                        (n:num)) =
                  ((a:num) EXP
                   (SUC:num->num)
                   ((CARD:(num->bool)->num) (s:num->bool)) *
                   ((x:num) *
                    (ITSET:(num->num->num)->(num->bool)->num->num)
                    (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                    (s:num->bool)
                    1) MOD
                   (n:num)) MOD
                  (n:num) [62]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "b:num")),5,9,11,16,15,25;
          ((!(b:num). (b:num) IN {} ==> (b:num) < (n:num))
           ==> 1 = ((a:num) EXP 0 * 1) MOD (n:num)) /\
          (!(x:num) (s:num->bool).
               ((!(b:num).
                     (b:num) IN (s:num->bool) ==> (b:num) < (n:num))
                ==> (ITSET:(num->num->num)->(num->bool)->num->num)
                    (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                    ((IMAGE:(num->num)->(num->bool)->num->bool)
                     (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                    (s:num->bool))
                    1 =
                    ((a:num) EXP (CARD:(num->bool)->num) (s:num->bool) *
                     (ITSET:(num->num->num)->(num->bool)->num->num)
                     (\(x:num) (y:num).
                          ((x:num) * (y:num)) MOD (n:num))
                     (s:num->bool)
                     1) MOD
                    (n:num)) /\
               ~((x:num) IN (s:num->bool)) /\
               (FINITE:(num->bool)->bool) (s:num->bool)
               ==> (!(b:num).
                        (b:num) IN (x:num) INSERT (s:num->bool)
                        ==> (b:num) < (n:num))
               ==> (if ((a:num) * (x:num)) MOD (n:num) IN
                       (IMAGE:(num->num)->(num->bool)->num->bool)
                       (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                       (s:num->bool)
                    then (ITSET:(num->num->num)->(num->bool)->num->num)
                         (\(x:num) (y:num).
                              ((x:num) * (y:num)) MOD (n:num))
                         ((IMAGE:(num->num)->(num->bool)->num->bool)
                          (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                         (s:num->bool))
                         1
                    else (((a:num) * (x:num)) MOD (n:num) *
                          (ITSET:(num->num->num)->(num->bool)->num->num)
                          (\(x:num) (y:num).
                               ((x:num) * (y:num)) MOD (n:num))
                          ((IMAGE:(num->num)->(num->bool)->num->bool)
                           (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                          (s:num->bool))
                          1) MOD
                         (n:num)) =
                   ((a:num) EXP
                    (SUC:num->num)
                    ((CARD:(num->bool)->num) (s:num->bool)) *
                    ((x:num) *
                     (ITSET:(num->num->num)->(num->bool)->num->num)
                     (\(x:num) (y:num).
                          ((x:num) * (y:num)) MOD (n:num))
                     (s:num->bool)
                     1) MOD
                    (n:num)) MOD
                   (n:num)) [63]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),5,9,11,16,15,24,62;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [IMAGE_CLAUSES; CARD_CLAUSES; FINITE_IMAGE]),5,9,11,16,15,63;
        (ITSET:(num->num->num)->(num->bool)->num->num)
        (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
        {}
        1 =
        1 /\
        (!(x:num) (s:num->bool).
             (FINITE:(num->bool)->bool) (s:num->bool)
             ==> (ITSET:(num->num->num)->(num->bool)->num->num)
                 (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                 ((x:num) INSERT (s:num->bool))
                 1 =
                 (if (x:num) IN (s:num->bool)
                  then (ITSET:(num->num->num)->(num->bool)->num->num)
                       (\(x:num) (y:num).
                            ((x:num) * (y:num)) MOD (n:num))
                       (s:num->bool)
                       1
                  else ((x:num) *
                        (ITSET:(num->num->num)->(num->bool)->num->num)
                        (\(x:num) (y:num).
                             ((x:num) * (y:num)) MOD (n:num))
                        (s:num->bool)
                        1) MOD
                       (n:num)))
        ==> ((!(b:num). (b:num) IN {} ==> (b:num) < (n:num))
             ==> (ITSET:(num->num->num)->(num->bool)->num->num)
                 (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                 ((IMAGE:(num->num)->(num->bool)->num->bool)
                  (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                 {})
                 1 =
                 ((a:num) EXP (CARD:(num->bool)->num) {} *
                  (ITSET:(num->num->num)->(num->bool)->num->num)
                  (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                  {}
                  1) MOD
                 (n:num)) /\
            (!(x:num) (s:num->bool).
                 ((!(b:num).
                       (b:num) IN (s:num->bool) ==> (b:num) < (n:num))
                  ==> (ITSET:(num->num->num)->(num->bool)->num->num)
                      (\(x:num) (y:num).
                           ((x:num) * (y:num)) MOD (n:num))
                      ((IMAGE:(num->num)->(num->bool)->num->bool)
                       (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                      (s:num->bool))
                      1 =
                      ((a:num) EXP
                       (CARD:(num->bool)->num) (s:num->bool) *
                       (ITSET:(num->num->num)->(num->bool)->num->num)
                       (\(x:num) (y:num).
                            ((x:num) * (y:num)) MOD (n:num))
                       (s:num->bool)
                       1) MOD
                      (n:num)) /\
                 ~((x:num) IN (s:num->bool)) /\
                 (FINITE:(num->bool)->bool) (s:num->bool)
                 ==> (!(b:num).
                          (b:num) IN (x:num) INSERT (s:num->bool)
                          ==> (b:num) < (n:num))
                 ==> (ITSET:(num->num->num)->(num->bool)->num->num)
                     (\(x:num) (y:num).
                          ((x:num) * (y:num)) MOD (n:num))
                     ((IMAGE:(num->num)->(num->bool)->num->bool)
                      (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                     ((x:num) INSERT (s:num->bool)))
                     1 =
                     ((a:num) EXP
                      (CARD:(num->bool)->num)
                      ((x:num) INSERT (s:num->bool)) *
                      (ITSET:(num->num->num)->(num->bool)->num->num)
                      (\(x:num) (y:num).
                           ((x:num) * (y:num)) MOD (n:num))
                      ((x:num) INSERT (s:num->bool))
                      1) MOD
                     (n:num)) [64]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),5,9,11,14;
        ((!(x:num) (y:num) (s:num).
              ~((x:num) = (y:num))
              ==> (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                  (x:num)
                  ((\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                   (y:num)
                  (s:num)) =
                  (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                  (y:num)
                  ((\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                   (x:num)
                  (s:num)))
         ==> (ITSET:(num->num->num)->(num->bool)->num->num)
             (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
             {}
             1 =
             1 /\
             (!(x:num) (s:num->bool).
                  (FINITE:(num->bool)->bool) (s:num->bool)
                  ==> (ITSET:(num->num->num)->(num->bool)->num->num)
                      (\(x:num) (y:num).
                           ((x:num) * (y:num)) MOD (n:num))
                      ((x:num) INSERT (s:num->bool))
                      1 =
                      (if (x:num) IN (s:num->bool)
                       then (ITSET:(num->num->num)->(num->bool)->num->num)
                            (\(x:num) (y:num).
                                 ((x:num) * (y:num)) MOD (n:num))
                            (s:num->bool)
                            1
                       else (\(x:num) (y:num).
                                 ((x:num) * (y:num)) MOD (n:num))
                            (x:num)
                            ((ITSET:(num->num->num)->(num->bool)->num->num)
                             (\(x:num) (y:num).
                                  ((x:num) * (y:num)) MOD (n:num))
                             (s:num->bool)
                            1))))
        ==> ((!(b:num). (b:num) IN {} ==> (b:num) < (n:num))
             ==> (ITSET:(num->num->num)->(num->bool)->num->num)
                 (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                 ((IMAGE:(num->num)->(num->bool)->num->bool)
                  (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                 {})
                 1 =
                 ((a:num) EXP (CARD:(num->bool)->num) {} *
                  (ITSET:(num->num->num)->(num->bool)->num->num)
                  (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                  {}
                  1) MOD
                 (n:num)) /\
            (!(x:num) (s:num->bool).
                 ((!(b:num).
                       (b:num) IN (s:num->bool) ==> (b:num) < (n:num))
                  ==> (ITSET:(num->num->num)->(num->bool)->num->num)
                      (\(x:num) (y:num).
                           ((x:num) * (y:num)) MOD (n:num))
                      ((IMAGE:(num->num)->(num->bool)->num->bool)
                       (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                      (s:num->bool))
                      1 =
                      ((a:num) EXP
                       (CARD:(num->bool)->num) (s:num->bool) *
                       (ITSET:(num->num->num)->(num->bool)->num->num)
                       (\(x:num) (y:num).
                            ((x:num) * (y:num)) MOD (n:num))
                       (s:num->bool)
                       1) MOD
                      (n:num)) /\
                 ~((x:num) IN (s:num->bool)) /\
                 (FINITE:(num->bool)->bool) (s:num->bool)
                 ==> (!(b:num).
                          (b:num) IN (x:num) INSERT (s:num->bool)
                          ==> (b:num) < (n:num))
                 ==> (ITSET:(num->num->num)->(num->bool)->num->num)
                     (\(x:num) (y:num).
                          ((x:num) * (y:num)) MOD (n:num))
                     ((IMAGE:(num->num)->(num->bool)->num->bool)
                      (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                     ((x:num) INSERT (s:num->bool)))
                     1 =
                     ((a:num) EXP
                      (CARD:(num->bool)->num)
                      ((x:num) INSERT (s:num->bool)) *
                      (ITSET:(num->num->num)->(num->bool)->num->num)
                      (\(x:num) (y:num).
                           ((x:num) * (y:num)) MOD (n:num))
                      ((x:num) INSERT (s:num->bool))
                      1) MOD
                     (n:num)) [65] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 2 (W
  ((o) ((o) (C SUBGOAL_THEN (fun th -> REWRITE_TAC [th])) (funpow 2 lhand))
     snd))),5,9,11,13,64;
        ((!(b:num). (b:num) IN {} ==> (b:num) < (n:num))
         ==> (ITSET:(num->num->num)->(num->bool)->num->num)
             (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
             ((IMAGE:(num->num)->(num->bool)->num->bool)
              (\(b:num). ((a:num) * (b:num)) MOD (n:num))
             {})
             1 =
             ((a:num) EXP (CARD:(num->bool)->num) {} *
              (ITSET:(num->num->num)->(num->bool)->num->num)
              (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
              {}
              1) MOD
             (n:num)) /\
        (!(x:num) (s:num->bool).
             ((!(b:num).
                   (b:num) IN (s:num->bool) ==> (b:num) < (n:num))
              ==> (ITSET:(num->num->num)->(num->bool)->num->num)
                  (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                  ((IMAGE:(num->num)->(num->bool)->num->bool)
                   (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                  (s:num->bool))
                  1 =
                  ((a:num) EXP (CARD:(num->bool)->num) (s:num->bool) *
                   (ITSET:(num->num->num)->(num->bool)->num->num)
                   (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                   (s:num->bool)
                   1) MOD
                  (n:num)) /\
             ~((x:num) IN (s:num->bool)) /\
             (FINITE:(num->bool)->bool) (s:num->bool)
             ==> (!(b:num).
                      (b:num) IN (x:num) INSERT (s:num->bool)
                      ==> (b:num) < (n:num))
             ==> (ITSET:(num->num->num)->(num->bool)->num->num)
                 (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                 ((IMAGE:(num->num)->(num->bool)->num->bool)
                  (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                 ((x:num) INSERT (s:num->bool)))
                 1 =
                 ((a:num) EXP
                  (CARD:(num->bool)->num)
                  ((x:num) INSERT (s:num->bool)) *
                  (ITSET:(num->num->num)->(num->bool)->num->num)
                  (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                  ((x:num) INSERT (s:num->bool))
                  1) MOD
                 (n:num)) [66] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "\\x y. (x * y) MOD n"; parse_term "1"]
     FINITE_RECURSION)),5,9,11,65;
        !(s:num->bool).
            (FINITE:(num->bool)->bool) (s:num->bool)
            ==> (!(b:num).
                     (b:num) IN (s:num->bool) ==> (b:num) < (n:num))
            ==> (ITSET:(num->num->num)->(num->bool)->num->num)
                (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                ((IMAGE:(num->num)->(num->bool)->num->bool)
                 (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                (s:num->bool))
                1 =
                ((a:num) EXP (CARD:(num->bool)->num) (s:num->bool) *
                 (ITSET:(num->num->num)->(num->bool)->num->num)
                 (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                 (s:num->bool)
                 1) MOD
                (n:num) [67]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),5,9,11,66;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),5,9,11,67;
      ~(num_coprime:num#num->bool) ((a:num),(n:num))
      ==> (!(s:num->bool).
               (FINITE:(num->bool)->bool) (s:num->bool) /\
               (num_coprime:num#num->bool) ((a:num),(n:num))
               ==> (!(b:num).
                        (b:num) IN (s:num->bool) ==> (b:num) < (n:num))
               ==> (ITSET:(num->num->num)->(num->bool)->num->num)
                   (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                   ((IMAGE:(num->num)->(num->bool)->num->bool)
                    (\(b:num). ((a:num) * (b:num)) MOD (n:num))
                   (s:num->bool))
                   1 =
                   ((a:num) EXP (CARD:(num->bool)->num) (s:num->bool) *
                    (ITSET:(num->num->num)->(num->bool)->num->num)
                    (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                    (s:num->bool)
                    1) MOD
                   (n:num)) [68]
      proof
        assume ~(num_coprime:num#num->bool) ((a:num),(n:num)) [69];
      qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),5,9,69;
      !(s:num->bool).
          (FINITE:(num->bool)->bool) (s:num->bool) /\
          (num_coprime:num#num->bool) ((a:num),(n:num))
          ==> (!(b:num).
                   (b:num) IN (s:num->bool) ==> (b:num) < (n:num))
          ==> (ITSET:(num->num->num)->(num->bool)->num->num)
              (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
              ((IMAGE:(num->num)->(num->bool)->num->bool)
               (\(b:num). ((a:num) * (b:num)) MOD (n:num))
              (s:num->bool))
              1 =
              ((a:num) EXP (CARD:(num->bool)->num) (s:num->bool) *
               (ITSET:(num->num->num)->(num->bool)->num->num)
               (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
               (s:num->bool)
               1) MOD
              (n:num) [70]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "coprime(a,n)")),5,9,10,68;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),5,9,70;
    !(s:num->bool).
        (FINITE:(num->bool)->bool) (s:num->bool) /\
        ~((n:num) = 1) /\
        (num_coprime:num#num->bool) ((a:num),(n:num))
        ==> (!(b:num). (b:num) IN (s:num->bool) ==> (b:num) < (n:num))
        ==> (ITSET:(num->num->num)->(num->bool)->num->num)
            (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
            ((IMAGE:(num->num)->(num->bool)->num->bool)
             (\(b:num). ((a:num) * (b:num)) MOD (n:num))
            (s:num->bool))
            1 =
            ((a:num) EXP (CARD:(num->bool)->num) (s:num->bool) *
             (ITSET:(num->num->num)->(num->bool)->num->num)
             (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
             (s:num->bool)
             1) MOD
            (n:num) [71]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n = 1")),5,6,8;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),5,71;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),2,4;
|miz}));;

let ITSET_MODMULT_COPRIME = Miz3_inline.prove
 (`!n s. FINITE s /\ (!b. b IN s ==> coprime(b,n)) /\ ~(n = 0)
         ==> coprime(ITSET (\x y. (x * y) MOD n) s 1,n)`,
  ("@binding:Library/pratt.ml:321:4:ITSET_MODMULT_COPRIME:0", {miz|!(n:num) (s:num->bool).
    (FINITE:(num->bool)->bool) (s:num->bool) /\
    (!(b:num).
         (b:num) IN (s:num->bool)
         ==> (num_coprime:num#num->bool) ((b:num),(n:num))) /\
    ~((n:num) = 0)
    ==> (num_coprime:num#num->bool)
        ((ITSET:(num->num->num)->(num->bool)->num->num)
         (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
         (s:num->bool)
         1,
         (n:num)) [1]
proof
  let n be num;
  (n:num) = 0
  ==> (!(s:num->bool).
           (FINITE:(num->bool)->bool) (s:num->bool) /\
           (!(b:num).
                (b:num) IN (s:num->bool)
                ==> (num_coprime:num#num->bool) ((b:num),(n:num))) /\
           ~((n:num) = 0)
           ==> (num_coprime:num#num->bool)
               ((ITSET:(num->num->num)->(num->bool)->num->num)
                (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                (s:num->bool)
                1,
                (n:num))) [2]
  proof
    assume (n:num) = 0 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
  ~((n:num) = 0)
  ==> (!(s:num->bool).
           (FINITE:(num->bool)->bool) (s:num->bool) /\
           (!(b:num).
                (b:num) IN (s:num->bool)
                ==> (num_coprime:num#num->bool) ((b:num),(n:num))) /\
           ~((n:num) = 0)
           ==> (num_coprime:num#num->bool)
               ((ITSET:(num->num->num)->(num->bool)->num->num)
                (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                (s:num->bool)
                1,
                (n:num))) [4]
  proof
    assume ~((n:num) = 0) [5];
    !(x:num) (y:num) (s:num).
        ~((x:num) = (y:num))
        ==> ((x:num) * (y:num) * (s:num)) MOD (n:num) =
            ((y:num) * (x:num) * (s:num)) MOD (n:num) [6]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [MULT_AC]),5;
    !(x:num) (y:num) (s:num).
        ~((x:num) = (y:num))
        ==> (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num)) (x:num)
            ((\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
             (y:num)
            (s:num)) =
            (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num)) (y:num)
            ((\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
             (x:num)
            (s:num)) [7]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [MOD_MULT_RMOD])),5,6;
    (!(x:num) (s:num->bool).
         (FINITE:(num->bool)->bool) (s:num->bool)
         ==> (ITSET:(num->num->num)->(num->bool)->num->num)
             (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
             ((x:num) INSERT (s:num->bool))
             1 =
             (if (x:num) IN (s:num->bool)
              then (ITSET:(num->num->num)->(num->bool)->num->num)
                   (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                   (s:num->bool)
                   1
              else ((x:num) *
                    (ITSET:(num->num->num)->(num->bool)->num->num)
                    (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                    (s:num->bool)
                    1) MOD
                   (n:num)))
    ==> (ITSET:(num->num->num)->(num->bool)->num->num)
        (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
        {}
        1 =
        1
    ==> ((!(b:num).
              (b:num) IN {}
              ==> (num_coprime:num#num->bool) ((b:num),(n:num)))
         ==> (num_coprime:num#num->bool)
             ((ITSET:(num->num->num)->(num->bool)->num->num)
              (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
              {}
              1,
              (n:num))) /\
        (!(x:num) (s:num->bool).
             ((!(b:num).
                   (b:num) IN (s:num->bool)
                   ==> (num_coprime:num#num->bool) ((b:num),(n:num)))
              ==> (num_coprime:num#num->bool)
                  ((ITSET:(num->num->num)->(num->bool)->num->num)
                   (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                   (s:num->bool)
                   1,
                   (n:num))) /\
             ~((x:num) IN (s:num->bool)) /\
             (FINITE:(num->bool)->bool) (s:num->bool)
             ==> (!(b:num).
                      (b:num) IN (x:num) INSERT (s:num->bool)
                      ==> (num_coprime:num#num->bool) ((b:num),(n:num)))
             ==> (num_coprime:num#num->bool)
                 ((ITSET:(num->num->num)->(num->bool)->num->num)
                  (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                  ((x:num) INSERT (s:num->bool))
                  1,
                  (n:num))) [8]
    proof
      assume !(x:num) (s:num->bool).
                 (FINITE:(num->bool)->bool) (s:num->bool)
                 ==> (ITSET:(num->num->num)->(num->bool)->num->num)
                     (\(x:num) (y:num).
                          ((x:num) * (y:num)) MOD (n:num))
                     ((x:num) INSERT (s:num->bool))
                     1 =
                     (if (x:num) IN (s:num->bool)
                      then (ITSET:(num->num->num)->(num->bool)->num->num)
                           (\(x:num) (y:num).
                                ((x:num) * (y:num)) MOD (n:num))
                           (s:num->bool)
                           1
                      else ((x:num) *
                            (ITSET:(num->num->num)->(num->bool)->num->num)
                            (\(x:num) (y:num).
                                 ((x:num) * (y:num)) MOD (n:num))
                            (s:num->bool)
                            1) MOD
                           (n:num)) [9];
      assume (ITSET:(num->num->num)->(num->bool)->num->num)
             (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
             {}
             1 =
             1 [10];
      !(x:num) (s:num->bool).
          ((!(b:num).
                (b:num) IN (s:num->bool)
                ==> (num_coprime:num#num->bool) ((b:num),(n:num)))
           ==> (num_coprime:num#num->bool)
               ((ITSET:(num->num->num)->(num->bool)->num->num)
                (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                (s:num->bool)
                1,
                (n:num))) /\
          ~((x:num) IN (s:num->bool)) /\
          (FINITE:(num->bool)->bool) (s:num->bool)
          ==> (!(b:num).
                   (b:num) = (x:num)
                   ==> (num_coprime:num#num->bool) ((b:num),(n:num))) /\
              (!(b:num).
                   (b:num) IN (s:num->bool)
                   ==> (num_coprime:num#num->bool) ((b:num),(n:num)))
          ==> (num_coprime:num#num->bool)
              (((x:num) *
                (ITSET:(num->num->num)->(num->bool)->num->num)
                (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                (s:num->bool)
                1) MOD
               (n:num),
               (n:num)) [11]
      proof
        let x be num;
        let s be num->bool;
        (!(b:num).
             (b:num) IN (s:num->bool)
             ==> (num_coprime:num#num->bool) ((b:num),(n:num)))
        ==> ((!(b:num).
                  (b:num) IN (s:num->bool)
                  ==> (num_coprime:num#num->bool) ((b:num),(n:num)))
             ==> (num_coprime:num#num->bool)
                 ((ITSET:(num->num->num)->(num->bool)->num->num)
                  (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                  (s:num->bool)
                  1,
                  (n:num))) /\
            ~((x:num) IN (s:num->bool)) /\
            (FINITE:(num->bool)->bool) (s:num->bool)
        ==> (!(b:num).
                 (b:num) = (x:num)
                 ==> (num_coprime:num#num->bool) ((b:num),(n:num))) /\
            (!(b:num).
                 (b:num) IN (s:num->bool)
                 ==> (num_coprime:num#num->bool) ((b:num),(n:num)))
        ==> (num_coprime:num#num->bool)
            (((x:num) *
              (ITSET:(num->num->num)->(num->bool)->num->num)
              (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
              (s:num->bool)
              1) MOD
             (n:num),
             (n:num)) [12]
        proof
          assume !(b:num).
                     (b:num) IN (s:num->bool)
                     ==> (num_coprime:num#num->bool) ((b:num),(n:num)) [13];
          (FINITE:(num->bool)->bool) (s:num->bool)
          ==> ~((x:num) IN (s:num->bool))
          ==> (num_coprime:num#num->bool)
              ((ITSET:(num->num->num)->(num->bool)->num->num)
               (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
               (s:num->bool)
               1,
               (n:num))
          ==> (!(b:num).
                   (b:num) = (x:num)
                   ==> (num_coprime:num#num->bool) ((b:num),(n:num)))
          ==> (num_coprime:num#num->bool)
              (((x:num) *
                (ITSET:(num->num->num)->(num->bool)->num->num)
                (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                (s:num->bool)
                1) MOD
               (n:num),
               (n:num)) [14]
          proof
            assume (FINITE:(num->bool)->bool) (s:num->bool) [15];
            assume ~((x:num) IN (s:num->bool)) [16];
            assume (num_coprime:num#num->bool)
                   ((ITSET:(num->num->num)->(num->bool)->num->num)
                    (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                    (s:num->bool)
                    1,
                    (n:num)) [17];
            ((x:num) = (x:num)
             ==> (num_coprime:num#num->bool) ((x:num),(n:num)))
            ==> (num_coprime:num#num->bool)
                (((x:num) *
                  (ITSET:(num->num->num)->(num->bool)->num->num)
                  (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                  (s:num->bool)
                  1) MOD
                 (n:num),
                 (n:num)) [18]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [COPRIME_LMOD; ONCE_REWRITE_RULE [COPRIME_SYM] COPRIME_MUL]),5,10,9,13,17,16,15;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "x:num")))),5,10,9,13,17,16,15,18;
          (num_coprime:num#num->bool)
          ((ITSET:(num->num->num)->(num->bool)->num->num)
           (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
           (s:num->bool)
           1,
           (n:num)) /\
          ~((x:num) IN (s:num->bool)) /\
          (FINITE:(num->bool)->bool) (s:num->bool)
          ==> (!(b:num).
                   (b:num) = (x:num)
                   ==> (num_coprime:num#num->bool) ((b:num),(n:num)))
          ==> (num_coprime:num#num->bool)
              (((x:num) *
                (ITSET:(num->num->num)->(num->bool)->num->num)
                (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                (s:num->bool)
                1) MOD
               (n:num),
               (n:num)) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),5,10,9,13,14;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,10,9,13,19;
        ~(!(b:num).
              (b:num) IN (s:num->bool)
              ==> (num_coprime:num#num->bool) ((b:num),(n:num)))
        ==> ((!(b:num).
                  (b:num) IN (s:num->bool)
                  ==> (num_coprime:num#num->bool) ((b:num),(n:num)))
             ==> (num_coprime:num#num->bool)
                 ((ITSET:(num->num->num)->(num->bool)->num->num)
                  (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                  (s:num->bool)
                  1,
                  (n:num))) /\
            ~((x:num) IN (s:num->bool)) /\
            (FINITE:(num->bool)->bool) (s:num->bool)
        ==> (!(b:num).
                 (b:num) = (x:num)
                 ==> (num_coprime:num#num->bool) ((b:num),(n:num))) /\
            (!(b:num).
                 (b:num) IN (s:num->bool)
                 ==> (num_coprime:num#num->bool) ((b:num),(n:num)))
        ==> (num_coprime:num#num->bool)
            (((x:num) *
              (ITSET:(num->num->num)->(num->bool)->num->num)
              (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
              (s:num->bool)
              1) MOD
             (n:num),
             (n:num)) [20]
        proof
          assume ~(!(b:num).
                       (b:num) IN (s:num->bool)
                       ==> (num_coprime:num#num->bool)
                           ((b:num),(n:num))) [21];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),5,10,9,21;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "!b. b IN s ==> coprime(b,n)")),5,10,9,12,20;
      !(x:num) (s:num->bool).
          ((!(b:num).
                (b:num) IN (s:num->bool)
                ==> (num_coprime:num#num->bool) ((b:num),(n:num)))
           ==> (num_coprime:num#num->bool)
               ((ITSET:(num->num->num)->(num->bool)->num->num)
                (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                (s:num->bool)
                1,
                (n:num))) /\
          ~((x:num) IN (s:num->bool)) /\
          (FINITE:(num->bool)->bool) (s:num->bool)
          ==> (!(b:num).
                   ((b:num) = (x:num)
                    ==> (num_coprime:num#num->bool) ((b:num),(n:num))) /\
                   ((b:num) IN (s:num->bool)
                    ==> (num_coprime:num#num->bool) ((b:num),(n:num))))
          ==> (num_coprime:num#num->bool)
              (((x:num) *
                (ITSET:(num->num->num)->(num->bool)->num->num)
                (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                (s:num->bool)
                1) MOD
               (n:num),
               (n:num)) [22]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FORALL_AND_THM]),5,10,9,11;
      !(x:num) (s:num->bool).
          ((!(b:num).
                (b:num) IN (s:num->bool)
                ==> (num_coprime:num#num->bool) ((b:num),(n:num)))
           ==> (num_coprime:num#num->bool)
               ((ITSET:(num->num->num)->(num->bool)->num->num)
                (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                (s:num->bool)
                1,
                (n:num))) /\
          ~((x:num) IN (s:num->bool)) /\
          (FINITE:(num->bool)->bool) (s:num->bool)
          ==> (!(b:num).
                   (b:num) = (x:num) \/ (b:num) IN (s:num->bool)
                   ==> (num_coprime:num#num->bool) ((b:num),(n:num)))
          ==> (num_coprime:num#num->bool)
              (((x:num) *
                (ITSET:(num->num->num)->(num->bool)->num->num)
                (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                (s:num->bool)
                1) MOD
               (n:num),
               (n:num)) [23]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "(a \\/ b ==> c) <=> (a ==> c) /\\ (b ==> c)")]),5,10,9,22;
      !(x:num) (s:num->bool).
          ((!(b:num).
                (b:num) IN (s:num->bool)
                ==> (num_coprime:num#num->bool) ((b:num),(n:num)))
           ==> (num_coprime:num#num->bool)
               ((ITSET:(num->num->num)->(num->bool)->num->num)
                (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                (s:num->bool)
                1,
                (n:num))) /\
          ~((x:num) IN (s:num->bool)) /\
          (FINITE:(num->bool)->bool) (s:num->bool)
          ==> (!(b:num).
                   (b:num) IN (x:num) INSERT (s:num->bool)
                   ==> (num_coprime:num#num->bool) ((b:num),(n:num)))
          ==> (num_coprime:num#num->bool)
              (((x:num) *
                (ITSET:(num->num->num)->(num->bool)->num->num)
                (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                (s:num->bool)
                1) MOD
               (n:num),
               (n:num)) [24]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_INSERT]),5,10,9,23;
      ((!(b:num).
            (b:num) IN {}
            ==> (num_coprime:num#num->bool) ((b:num),(n:num)))
       ==> (num_coprime:num#num->bool) (1,(n:num))) /\
      (!(x:num) (s:num->bool).
           ((!(b:num).
                 (b:num) IN (s:num->bool)
                 ==> (num_coprime:num#num->bool) ((b:num),(n:num)))
            ==> (num_coprime:num#num->bool)
                ((ITSET:(num->num->num)->(num->bool)->num->num)
                 (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                 (s:num->bool)
                 1,
                 (n:num))) /\
           ~((x:num) IN (s:num->bool)) /\
           (FINITE:(num->bool)->bool) (s:num->bool)
           ==> (!(b:num).
                    (b:num) IN (x:num) INSERT (s:num->bool)
                    ==> (num_coprime:num#num->bool) ((b:num),(n:num)))
           ==> (num_coprime:num#num->bool)
               (((x:num) *
                 (ITSET:(num->num->num)->(num->bool)->num->num)
                 (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                 (s:num->bool)
                 1) MOD
                (n:num),
                (n:num))) [25]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ONCE_REWRITE_RULE [COPRIME_SYM] COPRIME_1]),5,10,9,24;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [IMAGE_CLAUSES; CARD_CLAUSES; FINITE_IMAGE]),5,10,9,25;
    (ITSET:(num->num->num)->(num->bool)->num->num)
    (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
    {}
    1 =
    1 /\
    (!(x:num) (s:num->bool).
         (FINITE:(num->bool)->bool) (s:num->bool)
         ==> (ITSET:(num->num->num)->(num->bool)->num->num)
             (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
             ((x:num) INSERT (s:num->bool))
             1 =
             (if (x:num) IN (s:num->bool)
              then (ITSET:(num->num->num)->(num->bool)->num->num)
                   (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                   (s:num->bool)
                   1
              else ((x:num) *
                    (ITSET:(num->num->num)->(num->bool)->num->num)
                    (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                    (s:num->bool)
                    1) MOD
                   (n:num)))
    ==> ((!(b:num).
              (b:num) IN {}
              ==> (num_coprime:num#num->bool) ((b:num),(n:num)))
         ==> (num_coprime:num#num->bool)
             ((ITSET:(num->num->num)->(num->bool)->num->num)
              (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
              {}
              1,
              (n:num))) /\
        (!(x:num) (s:num->bool).
             ((!(b:num).
                   (b:num) IN (s:num->bool)
                   ==> (num_coprime:num#num->bool) ((b:num),(n:num)))
              ==> (num_coprime:num#num->bool)
                  ((ITSET:(num->num->num)->(num->bool)->num->num)
                   (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                   (s:num->bool)
                   1,
                   (n:num))) /\
             ~((x:num) IN (s:num->bool)) /\
             (FINITE:(num->bool)->bool) (s:num->bool)
             ==> (!(b:num).
                      (b:num) IN (x:num) INSERT (s:num->bool)
                      ==> (num_coprime:num#num->bool) ((b:num),(n:num)))
             ==> (num_coprime:num#num->bool)
                 ((ITSET:(num->num->num)->(num->bool)->num->num)
                  (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                  ((x:num) INSERT (s:num->bool))
                  1,
                  (n:num))) [26]
      by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),5,8;
    ((!(x:num) (y:num) (s:num).
          ~((x:num) = (y:num))
          ==> (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
              (x:num)
              ((\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
               (y:num)
              (s:num)) =
              (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
              (y:num)
              ((\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
               (x:num)
              (s:num)))
     ==> (ITSET:(num->num->num)->(num->bool)->num->num)
         (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
         {}
         1 =
         1 /\
         (!(x:num) (s:num->bool).
              (FINITE:(num->bool)->bool) (s:num->bool)
              ==> (ITSET:(num->num->num)->(num->bool)->num->num)
                  (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                  ((x:num) INSERT (s:num->bool))
                  1 =
                  (if (x:num) IN (s:num->bool)
                   then (ITSET:(num->num->num)->(num->bool)->num->num)
                        (\(x:num) (y:num).
                             ((x:num) * (y:num)) MOD (n:num))
                        (s:num->bool)
                        1
                   else (\(x:num) (y:num).
                             ((x:num) * (y:num)) MOD (n:num))
                        (x:num)
                        ((ITSET:(num->num->num)->(num->bool)->num->num)
                         (\(x:num) (y:num).
                              ((x:num) * (y:num)) MOD (n:num))
                         (s:num->bool)
                        1))))
    ==> ((!(b:num).
              (b:num) IN {}
              ==> (num_coprime:num#num->bool) ((b:num),(n:num)))
         ==> (num_coprime:num#num->bool)
             ((ITSET:(num->num->num)->(num->bool)->num->num)
              (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
              {}
              1,
              (n:num))) /\
        (!(x:num) (s:num->bool).
             ((!(b:num).
                   (b:num) IN (s:num->bool)
                   ==> (num_coprime:num#num->bool) ((b:num),(n:num)))
              ==> (num_coprime:num#num->bool)
                  ((ITSET:(num->num->num)->(num->bool)->num->num)
                   (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                   (s:num->bool)
                   1,
                   (n:num))) /\
             ~((x:num) IN (s:num->bool)) /\
             (FINITE:(num->bool)->bool) (s:num->bool)
             ==> (!(b:num).
                      (b:num) IN (x:num) INSERT (s:num->bool)
                      ==> (num_coprime:num#num->bool) ((b:num),(n:num)))
             ==> (num_coprime:num#num->bool)
                 ((ITSET:(num->num->num)->(num->bool)->num->num)
                  (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
                  ((x:num) INSERT (s:num->bool))
                  1,
                  (n:num))) [27] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 2 (W
  ((o) ((o) (C SUBGOAL_THEN (fun th -> REWRITE_TAC [th])) (funpow 2 lhand))
     snd))),5,7,26;
    ((!(b:num).
          (b:num) IN {}
          ==> (num_coprime:num#num->bool) ((b:num),(n:num)))
     ==> (num_coprime:num#num->bool)
         ((ITSET:(num->num->num)->(num->bool)->num->num)
          (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
          {}
          1,
          (n:num))) /\
    (!(x:num) (s:num->bool).
         ((!(b:num).
               (b:num) IN (s:num->bool)
               ==> (num_coprime:num#num->bool) ((b:num),(n:num)))
          ==> (num_coprime:num#num->bool)
              ((ITSET:(num->num->num)->(num->bool)->num->num)
               (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
               (s:num->bool)
               1,
               (n:num))) /\
         ~((x:num) IN (s:num->bool)) /\
         (FINITE:(num->bool)->bool) (s:num->bool)
         ==> (!(b:num).
                  (b:num) IN (x:num) INSERT (s:num->bool)
                  ==> (num_coprime:num#num->bool) ((b:num),(n:num)))
         ==> (num_coprime:num#num->bool)
             ((ITSET:(num->num->num)->(num->bool)->num->num)
              (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
              ((x:num) INSERT (s:num->bool))
              1,
              (n:num))) [28] by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (ISPECL [parse_term "\\x y. (x * y) MOD n"; parse_term "1"]
     FINITE_RECURSION)),5,27;
    !(s:num->bool).
        (FINITE:(num->bool)->bool) (s:num->bool)
        ==> (!(b:num).
                 (b:num) IN (s:num->bool)
                 ==> (num_coprime:num#num->bool) ((b:num),(n:num)))
        ==> (num_coprime:num#num->bool)
            ((ITSET:(num->num->num)->(num->bool)->num->num)
             (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
             (s:num->bool)
             1,
             (n:num)) [29]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),5,28;
    !(s:num->bool).
        (FINITE:(num->bool)->bool) (s:num->bool) /\
        (!(b:num).
             (b:num) IN (s:num->bool)
             ==> (num_coprime:num#num->bool) ((b:num),(n:num)))
        ==> (num_coprime:num#num->bool)
            ((ITSET:(num->num->num)->(num->bool)->num->num)
             (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
             (s:num->bool)
             1,
             (n:num)) [30]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IMP_CONJ]),5,29;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),5,30;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),2,4;
|miz}));;

let FERMAT_LITTLE = Miz3_inline.prove
 (`!a n. coprime(a,n) ==> (a EXP (phi n) == 1) (mod n)`,
  ("@binding:Library/pratt.ml:341:4:FERMAT_LITTLE:0", {miz|!(a:num) (n:num).
    (num_coprime:num#num->bool) ((a:num),(n:num))
    ==> ((a:num) EXP (phi:num->num) (n:num) == 1)
        ((num_mod:num->num->num->bool) (n:num)) [1]
proof
  let a n be num;
  (n:num) = 0
  ==> (num_coprime:num#num->bool) ((a:num),(n:num))
  ==> ((a:num) EXP (phi:num->num) (n:num) == 1)
      ((num_mod:num->num->num->bool) (n:num)) [2]
  proof
    assume (n:num) = 0 [3];
    (a:num) = 1 ==> 1 EXP 0 = 1 [4]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC NUM_REDUCE_CONV),3;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [COPRIME_0; PHI_0; CONG_MOD_0]),3,4;
  ~((n:num) = 0)
  ==> (num_coprime:num#num->bool) ((a:num),(n:num))
  ==> ((a:num) EXP (phi:num->num) (n:num) == 1)
      ((num_mod:num->num->num->bool) (n:num)) [5]
  proof
    assume ~((n:num) = 0) [6];
    (n:num) = 1
    ==> (num_coprime:num#num->bool) ((a:num),(n:num))
    ==> ((a:num) EXP (phi:num->num) (n:num) == 1)
        ((num_mod:num->num->num->bool) (n:num)) [7]
    proof
      assume (n:num) = 1 [8];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [CONG_MOD_1]),6,8;
    ~((n:num) = 1)
    ==> (num_coprime:num#num->bool) ((a:num),(n:num))
    ==> ((a:num) EXP (phi:num->num) (n:num) == 1)
        ((num_mod:num->num->num->bool) (n:num)) [9]
    proof
      assume ~((n:num) = 1) [10];
      (num_coprime:num#num->bool) ((a:num),(n:num))
      ==> ((a:num) EXP (phi:num->num) (n:num) == 1)
          ((num_mod:num->num->num->bool) (n:num)) [11]
      proof
        assume (num_coprime:num#num->bool) ((a:num),(n:num)) [12];
        !(c:num).
            (?(b:num).
                 0 < (b:num) /\
                 (b:num) < (n:num) /\
                 (num_coprime:num#num->bool) ((b:num),(n:num)) /\
                 (c:num) = ((a:num) * (b:num)) MOD (n:num)) =
            (0 < (c:num) /\
             (c:num) < (n:num) /\
             (num_coprime:num#num->bool) ((c:num),(n:num))) [13]
        proof
          let c be num;
          !(b:num).
              0 < (b:num) /\
              (b:num) < (n:num) /\
              (num_coprime:num#num->bool) ((b:num),(n:num)) /\
              (c:num) = ((a:num) * (b:num)) MOD (n:num)
              ==> 0 < (c:num) /\
                  (c:num) < (n:num) /\
                  (num_coprime:num#num->bool) ((c:num),(n:num)) [14]
          proof
            let b be num;
            (num_coprime:num#num->bool) ((b:num),(n:num))
            ==> (b:num) < (n:num)
            ==> 0 < (b:num)
            ==> (c:num) = ((a:num) * (b:num)) MOD (n:num)
            ==> 0 < (c:num) /\
                (c:num) < (n:num) /\
                (num_coprime:num#num->bool) ((c:num),(n:num)) [15]
            proof
              assume (num_coprime:num#num->bool) ((b:num),(n:num)) [16];
              assume (b:num) < (n:num) [17];
              assume 0 < (b:num) [18];
              (num_coprime:num#num->bool) ((a:num),(n:num)) /\
              (num_coprime:num#num->bool) ((b:num),(n:num)) [19]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,10,12,18,17,16;
              (num_coprime:num#num->bool) ((n:num),(a:num)) /\
              (num_coprime:num#num->bool) ((n:num),(b:num)) [20]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COPRIME_SYM]),6,10,12,18,17,16,19;
              (num_coprime:num#num->bool) ((n:num),(a:num) * (b:num)) [21]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COPRIME_MUL),6,10,12,18,17,16,20;
              (a:num) * (b:num) =
              ((a:num) * (b:num)) DIV (n:num) * (n:num) +
              ((a:num) * (b:num)) MOD (n:num) [22]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [DIVISION]),6,10,12,18,17,16;
              !(d:num).
                  (num_divides:num->num->bool) (d:num)
                  (((a:num) * (b:num)) MOD (n:num))
                  ==> (num_divides:num->num->bool) (d:num) (n:num)
                  ==> (!(d:num).
                           (num_divides:num->num->bool) (d:num) (n:num) /\
                           (num_divides:num->num->bool) (d:num)
                           (((a:num) * (b:num)) DIV (n:num) * (n:num) +
                            ((a:num) * (b:num)) MOD (n:num))
                           ==> (d:num) = 1)
                  ==> (d:num) = 1 [23]
              proof
                let d be num;
                assume (num_divides:num->num->bool) (d:num)
                       (((a:num) * (b:num)) MOD (n:num)) [24];
                assume (num_divides:num->num->bool) (d:num) (n:num) [25];
                assume !(d:num).
                           (num_divides:num->num->bool) (d:num) (n:num) /\
                           (num_divides:num->num->bool) (d:num)
                           (((a:num) * (b:num)) DIV (n:num) * (n:num) +
                            ((a:num) * (b:num)) MOD (n:num))
                           ==> (d:num) = 1 [26];
                (num_divides:num->num->bool) (d:num) (n:num) /\
                (num_divides:num->num->bool) (d:num)
                (((a:num) * (b:num)) DIV (n:num) * (n:num) +
                 ((a:num) * (b:num)) MOD (n:num)) [27]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [DIVIDES_ADD; DIVIDES_LMUL; DIVIDES_REFL]),6,10,12,18,17,16,25,24;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),6,10,12,18,17,16,26,25,24,27;
              (!(d:num).
                   (num_divides:num->num->bool) (d:num) (n:num) /\
                   (num_divides:num->num->bool) (d:num)
                   (((a:num) * (b:num)) DIV (n:num) * (n:num) +
                    ((a:num) * (b:num)) MOD (n:num))
                   ==> (d:num) = 1)
              ==> (!(d:num).
                       (num_divides:num->num->bool) (d:num) (n:num) /\
                       (num_divides:num->num->bool) (d:num)
                       (((a:num) * (b:num)) MOD (n:num))
                       ==> (d:num) = 1) [28]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,10,12,18,17,16,23;
              (num_coprime:num#num->bool)
              ((n:num),
               ((a:num) * (b:num)) DIV (n:num) * (n:num) +
               ((a:num) * (b:num)) MOD (n:num))
              ==> (num_coprime:num#num->bool)
                  ((n:num),((a:num) * (b:num)) MOD (n:num)) [29]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [coprime]),6,10,12,18,17,16,28;
              (num_coprime:num#num->bool) ((n:num),(a:num) * (b:num))
              ==> (num_coprime:num#num->bool)
                  ((n:num),((a:num) * (b:num)) MOD (n:num)) [30]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "a * b = (a * b) DIV n * n + (a * b) MOD n")
  (fun th -> GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [th])),6,10,12,18,17,16,22,29;
              (num_coprime:num#num->bool)
              ((n:num),((a:num) * (b:num)) MOD (n:num)) [31]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "coprime(n,a * b)") MP_TAC),6,10,12,18,17,16,21,30;
              (num_coprime:num#num->bool)
              ((n:num),((a:num) * (b:num)) MOD (n:num)) /\
              (((a:num) * (b:num)) MOD (n:num) = 0
               ==> ~(num_coprime:num#num->bool) ((n:num),0)) [32]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [COPRIME_0]),6,10,12,18,17,16,31;
              (num_coprime:num#num->bool)
              (((a:num) * (b:num)) MOD (n:num),(n:num)) /\
              (((a:num) * (b:num)) MOD (n:num) = 0
               ==> ~(num_coprime:num#num->bool) (0,(n:num))) [33]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COPRIME_SYM]),6,10,12,18,17,16,32;
              (num_coprime:num#num->bool)
              (((a:num) * (b:num)) MOD (n:num),(n:num)) /\
              (~(0 < ((a:num) * (b:num)) MOD (n:num))
               ==> ~(num_coprime:num#num->bool)
                    (((a:num) * (b:num)) MOD (n:num),(n:num))) [34]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [ARITH_RULE (parse_term "~(0 < n) <=> (n = 0)")]),6,10,12,18,17,16,33;
              0 < ((a:num) * (b:num)) MOD (n:num) /\
              (num_coprime:num#num->bool)
              (((a:num) * (b:num)) MOD (n:num),(n:num)) [35]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "b /\\ (~a ==> ~b) ==> a /\\ b"))),6,10,12,18,17,16,34;
              0 < ((a:num) * (b:num)) MOD (n:num) /\
              ((a:num) * (b:num)) MOD (n:num) < (n:num) /\
              (num_coprime:num#num->bool)
              (((a:num) * (b:num)) MOD (n:num),(n:num)) [36]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [DIVISION]),6,10,12,18,17,16,35;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),6,10,12,18,17,16,36;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),6,10,12,15;
          (?(b:num).
               0 < (b:num) /\
               (b:num) < (n:num) /\
               (num_coprime:num#num->bool) ((b:num),(n:num)) /\
               (c:num) = ((a:num) * (b:num)) MOD (n:num))
          ==> 0 < (c:num) /\
              (c:num) < (n:num) /\
              (num_coprime:num#num->bool) ((c:num),(n:num)) [37]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "b:num") MP_TAC)),6,10,12,14;
          (num_coprime:num#num->bool) ((c:num),(n:num))
          ==> (c:num) < (n:num)
          ==> 0 < (c:num)
          ==> (?(b:num).
                   0 < (b:num) /\
                   (b:num) < (n:num) /\
                   (num_coprime:num#num->bool) ((b:num),(n:num)) /\
                   (c:num) = ((a:num) * (b:num)) MOD (n:num)) [38]
          proof
            assume (num_coprime:num#num->bool) ((c:num),(n:num)) [39];
            assume (c:num) < (n:num) [40];
            assume 0 < (c:num) [41];
            !(x:num) (y:num) (d:num).
                (num_divides:num->num->bool) (d:num) (n:num)
                ==> (num_divides:num->num->bool) (d:num) (a:num)
                ==> (a:num) * (x:num) - (n:num) * (y:num) = (d:num) \/
                    (n:num) * (x:num) - (a:num) * (y:num) = (d:num)
                ==> (?(b:num).
                         0 < (b:num) /\
                         (b:num) < (n:num) /\
                         (num_coprime:num#num->bool) ((b:num),(n:num)) /\
                         (c:num) = ((a:num) * (b:num)) MOD (n:num)) [42]
            proof
              let x y d be num;
              assume (num_divides:num->num->bool) (d:num) (n:num) [43];
              assume (num_divides:num->num->bool) (d:num) (a:num) [44];
              (d:num) = 1 [45]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [coprime]),6,10,12,41,40,39,44,43;
              (num_divides:num->num->bool) 1 (n:num)
              ==> (num_divides:num->num->bool) 1 (a:num)
              ==> (a:num) * (x:num) - (n:num) * (y:num) = 1 \/
                  (n:num) * (x:num) - (a:num) * (y:num) = 1
              ==> (?(b:num).
                       0 < (b:num) /\
                       (b:num) < (n:num) /\
                       (num_coprime:num#num->bool) ((b:num),(n:num)) /\
                       (c:num) = ((a:num) * (b:num)) MOD (n:num)) [46]
              proof
                assume (num_divides:num->num->bool) 1 (n:num) [47];
                assume (num_divides:num->num->bool) 1 (a:num) [48];
                (a:num) * (x:num) - (n:num) * (y:num) = 1
                ==> (?(b:num).
                         0 < (b:num) /\
                         (b:num) < (n:num) /\
                         (num_coprime:num#num->bool) ((b:num),(n:num)) /\
                         (c:num) = ((a:num) * (b:num)) MOD (n:num)) [49]
                proof
                  assume (a:num) * (x:num) - (n:num) * (y:num) = 1 [50];
                  ((c:num) * (x:num)) MOD (n:num) = 0
                  ==> ~(num_coprime:num#num->bool) ((n:num),0) [51]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [COPRIME_0]),6,10,12,41,40,39,48,47,50;
                  ((c:num) * (x:num)) MOD (n:num) = 0
                  ==> ~(num_coprime:num#num->bool) (0,(n:num)) [52]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COPRIME_SYM]),6,10,12,41,40,39,48,47,50,51;
                  ~(0 < ((c:num) * (x:num)) MOD (n:num))
                  ==> ~(num_coprime:num#num->bool)
                       (((c:num) * (x:num)) MOD (n:num),(n:num)) [53]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [ARITH_RULE (parse_term "~(0 < n) <=> (n = 0)")]),6,10,12,41,40,39,48,47,50,52;
                  !(d:num).
                      (num_divides:num->num->bool) (d:num) (x:num) /\
                      (num_divides:num->num->bool) (d:num) (n:num)
                      ==> (num_divides:num->num->bool) (d:num)
                          ((a:num) * (x:num) - (n:num) * (y:num)) [54]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [DIVIDES_SUB; DIVIDES_LMUL; DIVIDES_RMUL; DIVIDES_REFL]),6,10,12,41,40,39,48,47;
                  !(d:num).
                      (num_divides:num->num->bool) (d:num) (x:num) /\
                      (num_divides:num->num->bool) (d:num) (n:num)
                      ==> (num_divides:num->num->bool) (d:num) 1 [55]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) SUBST1_TAC SYM)),6,10,12,41,40,39,48,47,50,54;
                  (num_coprime:num#num->bool) ((x:num),(n:num)) [56]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [coprime; GSYM DIVIDES_ONE]),6,10,12,41,40,39,48,47,50,55;
                  (num_coprime:num#num->bool) ((c:num),(n:num)) /\
                  (num_coprime:num#num->bool) ((x:num),(n:num)) [57]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,10,12,41,40,39,48,47,50,56;
                  (num_coprime:num#num->bool) ((n:num),(c:num)) /\
                  (num_coprime:num#num->bool) ((n:num),(x:num)) [58]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COPRIME_SYM]),6,10,12,41,40,39,48,47,50,57;
                  (num_coprime:num#num->bool)
                  ((n:num),(c:num) * (x:num)) [59]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COPRIME_MUL),6,10,12,41,40,39,48,47,50,58;
                  (c:num) * (x:num) =
                  ((c:num) * (x:num)) DIV (n:num) * (n:num) +
                  ((c:num) * (x:num)) MOD (n:num) [60]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [DIVISION]),6,10,12,41,40,39,48,47,50;
                  !(d':num).
                      (num_divides:num->num->bool) (d':num) (n:num)
                      ==> (num_divides:num->num->bool) (d':num)
                          (((c:num) * (x:num)) MOD (n:num))
                      ==> (!(d:num).
                               (num_divides:num->num->bool) (d:num)
                               (n:num) /\
                               (num_divides:num->num->bool) (d:num)
                               (((c:num) * (x:num)) DIV (n:num) *
                                (n:num) +
                                ((c:num) * (x:num)) MOD (n:num))
                               ==> (d:num) = 1)
                      ==> (d':num) = 1 [61]
                  proof
                    let d' be num;
                    assume (num_divides:num->num->bool) (d':num)
                           (n:num) [62];
                    assume (num_divides:num->num->bool) (d':num)
                           (((c:num) * (x:num)) MOD (n:num)) [63];
                    assume !(d:num).
                               (num_divides:num->num->bool) (d:num)
                               (n:num) /\
                               (num_divides:num->num->bool) (d:num)
                               (((c:num) * (x:num)) DIV (n:num) *
                                (n:num) +
                                ((c:num) * (x:num)) MOD (n:num))
                               ==> (d:num) = 1 [64];
                    (num_divides:num->num->bool) (d':num) (n:num) /\
                    (num_divides:num->num->bool) (d':num)
                    (((c:num) * (x:num)) DIV (n:num) * (n:num) +
                     ((c:num) * (x:num)) MOD (n:num)) [65]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [DIVIDES_ADD; DIVIDES_LMUL; DIVIDES_REFL]),6,10,12,41,40,39,48,47,50,63,62;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),6,10,12,41,40,39,48,47,50,64,63,62,65;
                  (!(d:num).
                       (num_divides:num->num->bool) (d:num) (n:num) /\
                       (num_divides:num->num->bool) (d:num)
                       (((c:num) * (x:num)) DIV (n:num) * (n:num) +
                        ((c:num) * (x:num)) MOD (n:num))
                       ==> (d:num) = 1)
                  ==> (!(d:num).
                           (num_divides:num->num->bool) (d:num)
                           (((c:num) * (x:num)) MOD (n:num)) /\
                           (num_divides:num->num->bool) (d:num) (n:num)
                           ==> (d:num) = 1) [66]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,10,12,41,40,39,48,47,50,61;
                  (num_coprime:num#num->bool)
                  ((n:num),
                   ((c:num) * (x:num)) DIV (n:num) * (n:num) +
                   ((c:num) * (x:num)) MOD (n:num))
                  ==> (num_coprime:num#num->bool)
                      (((c:num) * (x:num)) MOD (n:num),(n:num)) [67]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [coprime]),6,10,12,41,40,39,48,47,50,66;
                  (num_coprime:num#num->bool)
                  ((n:num),(c:num) * (x:num))
                  ==> (num_coprime:num#num->bool)
                      (((c:num) * (x:num)) MOD (n:num),(n:num)) [68]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "c * x = (c * x) DIV n * n + (c * x) MOD n")
  (fun th -> GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [th])),6,10,12,41,40,39,48,47,50,60,67;
                  (num_coprime:num#num->bool)
                  (((c:num) * (x:num)) MOD (n:num),(n:num)) [69]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "coprime(n,c * x)") MP_TAC),6,10,12,41,40,39,48,47,50,59,68;
                  (c:num) * ((n:num) * (y:num) + 1) =
                  (c:num) * (y:num) * (n:num) + (c:num) [70]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [LEFT_ADD_DISTRIB; MULT_CLAUSES; MULT_AC]),6,10,12,41,40,39,48,47,50;
                  (c:num) * (a:num) * (x:num) =
                  (c:num) * (y:num) * (n:num) + (c:num) [71]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) SUBST1_TAC
     (MATCH_MP (ARITH_RULE (parse_term "(a - b = 1) ==> (a = b + 1)"))))),6,10,12,41,40,39,48,47,50,70;
                  (a:num) * (c:num) * (x:num) =
                  (c:num) * (y:num) * (n:num) + (c:num) [72]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [ARITH_RULE (parse_term "(a * c * x = b:num) <=> (c * a * x = b)")]),6,10,12,41,40,39,48,47,50,71;
                  (a:num) * (c:num) * (x:num) =
                  ((c:num) * (y:num)) * (n:num) + (c:num) /\
                  (c:num) < (n:num) [73]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM MULT_ASSOC]),6,10,12,41,40,39,48,47,50,72;
                  ?(q:num).
                      (a:num) * (c:num) * (x:num) =
                      (q:num) * (n:num) + (c:num) /\
                      (c:num) < (n:num) [74]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "c * y:num")),6,10,12,41,40,39,48,47,50,73;
                  ((a:num) * (c:num) * (x:num)) MOD (n:num) = (c:num) [75]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MOD_UNIQ),6,10,12,41,40,39,48,47,50,74;
                  (c:num) = ((a:num) * (c:num) * (x:num)) MOD (n:num) [76]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),6,10,12,41,40,39,48,47,50,75;
                  (c:num) =
                  ((a:num) * ((c:num) * (x:num)) MOD (n:num)) MOD
                  (n:num) [77]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [MOD_MULT_RMOD]),6,10,12,41,40,39,48,47,50,76;
                  (num_coprime:num#num->bool)
                  (((c:num) * (x:num)) MOD (n:num),(n:num)) /\
                  (c:num) =
                  ((a:num) * ((c:num) * (x:num)) MOD (n:num)) MOD
                  (n:num) [78]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,10,12,41,40,39,48,47,50,69,77;
                  ((c:num) * (x:num)) MOD (n:num) < (n:num) /\
                  (num_coprime:num#num->bool)
                  (((c:num) * (x:num)) MOD (n:num),(n:num)) /\
                  (c:num) =
                  ((a:num) * ((c:num) * (x:num)) MOD (n:num)) MOD
                  (n:num) [79]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [DIVISION]),6,10,12,41,40,39,48,47,50,78;
                  (~(0 < ((c:num) * (x:num)) MOD (n:num))
                   ==> ~(num_coprime:num#num->bool)
                        (((c:num) * (x:num)) MOD (n:num),(n:num))) /\
                  ((c:num) * (x:num)) MOD (n:num) < (n:num) /\
                  (num_coprime:num#num->bool)
                  (((c:num) * (x:num)) MOD (n:num),(n:num)) /\
                  (c:num) =
                  ((a:num) * ((c:num) * (x:num)) MOD (n:num)) MOD
                  (n:num) [80]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,10,12,41,40,39,48,47,50,53,79;
                  0 < ((c:num) * (x:num)) MOD (n:num) /\
                  ((c:num) * (x:num)) MOD (n:num) < (n:num) /\
                  (num_coprime:num#num->bool)
                  (((c:num) * (x:num)) MOD (n:num),(n:num)) /\
                  (c:num) =
                  ((a:num) * ((c:num) * (x:num)) MOD (n:num)) MOD
                  (n:num) [81]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(~a ==> ~c) /\\ b /\\ c /\\ d ==> a /\\ b /\\ c /\\ d"))),6,10,12,41,40,39,48,47,50,80;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(c * x) MOD n")),6,10,12,41,40,39,48,47,50,81;
                (n:num) * (x:num) - (a:num) * (y:num) = 1
                ==> (?(b:num).
                         0 < (b:num) /\
                         (b:num) < (n:num) /\
                         (num_coprime:num#num->bool) ((b:num),(n:num)) /\
                         (c:num) = ((a:num) * (b:num)) MOD (n:num)) [82]
                proof
                  assume (n:num) * (x:num) - (a:num) * (y:num) = 1 [83];
                  ((c:num) * ((n:num) - (y:num) MOD (n:num))) MOD
                  (n:num) =
                  0
                  ==> ~(num_coprime:num#num->bool) ((n:num),0) [84]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [COPRIME_0]),6,10,12,41,40,39,48,47,83;
                  ((c:num) * ((n:num) - (y:num) MOD (n:num))) MOD
                  (n:num) =
                  0
                  ==> ~(num_coprime:num#num->bool) (0,(n:num)) [85]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COPRIME_SYM]),6,10,12,41,40,39,48,47,83,84;
                  ~(0 <
                    ((c:num) * ((n:num) - (y:num) MOD (n:num))) MOD
                    (n:num))
                  ==> ~(num_coprime:num#num->bool)
                       (((c:num) * ((n:num) - (y:num) MOD (n:num))) MOD
                        (n:num),
                        (n:num)) [86]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [ARITH_RULE (parse_term "~(0 < n) <=> (n = 0)")]),6,10,12,41,40,39,48,47,83,85;
                  !(e:num).
                      (num_divides:num->num->bool) (e:num)
                      ((n:num) - (y:num) MOD (n:num)) /\
                      (num_divides:num->num->bool) (e:num) (n:num)
                      ==> (num_divides:num->num->bool) (e:num)
                          ((n:num) * (x:num) - (a:num) * (y:num)) [87]
                  proof
                    let e be num;
                    (num_divides:num->num->bool) (e:num) (n:num)
                    ==> (num_divides:num->num->bool) (e:num)
                        ((n:num) - (y:num) MOD (n:num))
                    ==> (num_divides:num->num->bool) (e:num)
                        ((n:num) * (x:num) - (a:num) * (y:num)) [88]
                    proof
                      assume (num_divides:num->num->bool) (e:num)
                             (n:num) [89];
                      assume (num_divides:num->num->bool) (e:num)
                             ((n:num) - (y:num) MOD (n:num)) [90];
                      (y:num) =
                      (y:num) DIV (n:num) * (n:num) +
                      (y:num) MOD (n:num) [91]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [DIVISION]),6,10,12,41,40,39,48,47,90,89;
                      (num_divides:num->num->bool) (e:num)
                      ((n:num) - (y:num) MOD (n:num) +
                       (y:num) MOD (n:num)) [92]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [ARITH_RULE (parse_term "m < n ==> ((n - m) + m = n:num)"); DIVISION]),6,10,12,41,40,39,48,47,90,89;
                      (num_divides:num->num->bool) (e:num)
                      ((n:num) - (y:num) MOD (n:num)) /\
                      (num_divides:num->num->bool) (e:num)
                      ((n:num) - (y:num) MOD (n:num) +
                       (y:num) MOD (n:num)) [93]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,10,12,41,40,39,48,47,90,89,92;
                      ?(a:num).
                          (num_divides:num->num->bool) (e:num) (a:num) /\
                          (num_divides:num->num->bool) (e:num)
                          ((a:num) + (y:num) MOD (n:num)) [94]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "n - y MOD n")),6,10,12,41,40,39,48,47,90,89,93;
                      (num_divides:num->num->bool) (e:num)
                      ((y:num) MOD (n:num)) [95]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_ADD_REVR),6,10,12,41,40,39,48,47,90,89,94;
                      (num_divides:num->num->bool) (e:num)
                      ((y:num) DIV (n:num) * (n:num)) /\
                      (num_divides:num->num->bool) (e:num)
                      ((y:num) MOD (n:num)) [96]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [DIVIDES_LMUL; DIVIDES_REFL]),6,10,12,41,40,39,48,47,90,89,95;
                      (num_divides:num->num->bool) (e:num)
                      ((y:num) DIV (n:num) * (n:num) +
                       (y:num) MOD (n:num)) [97]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_ADD),6,10,12,41,40,39,48,47,90,89,96;
                      (num_divides:num->num->bool) (e:num) (y:num) [98]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "y = (y DIV n) * n + y MOD n") SUBST1_TAC),6,10,12,41,40,39,48,47,90,89,91,97;
                      (num_divides:num->num->bool) (e:num)
                      ((a:num) * (y:num)) [99]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_LMUL),6,10,12,41,40,39,48,47,90,89,98;
                      (num_divides:num->num->bool) (e:num)
                      ((n:num) * (x:num)) /\
                      (num_divides:num->num->bool) (e:num)
                      ((a:num) * (y:num)) [100]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [DIVIDES_RMUL; DIVIDES_REFL]),6,10,12,41,40,39,48,47,90,89,99;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_SUB),6,10,12,41,40,39,48,47,90,89,100;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,10,12,41,40,39,48,47,88;
                  !(d:num).
                      (num_divides:num->num->bool) (d:num)
                      ((n:num) - (y:num) MOD (n:num)) /\
                      (num_divides:num->num->bool) (d:num) (n:num)
                      ==> (num_divides:num->num->bool) (d:num)
                          ((n:num) * (x:num) - (a:num) * (y:num)) [101]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "e:num")),6,10,12,41,40,39,48,47,87;
                  !(d:num).
                      (num_divides:num->num->bool) (d:num)
                      ((n:num) - (y:num) MOD (n:num)) /\
                      (num_divides:num->num->bool) (d:num) (n:num)
                      ==> (num_divides:num->num->bool) (d:num) 1 [102]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) SUBST1_TAC SYM)),6,10,12,41,40,39,48,47,83,101;
                  (num_coprime:num#num->bool)
                  ((n:num) - (y:num) MOD (n:num),(n:num)) [103]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [coprime; GSYM DIVIDES_ONE]),6,10,12,41,40,39,48,47,83,102;
                  (num_coprime:num#num->bool) ((c:num),(n:num)) /\
                  (num_coprime:num#num->bool)
                  ((n:num) - (y:num) MOD (n:num),(n:num)) [104]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,10,12,41,40,39,48,47,83,103;
                  (num_coprime:num#num->bool) ((n:num),(c:num)) /\
                  (num_coprime:num#num->bool)
                  ((n:num),(n:num) - (y:num) MOD (n:num)) [105]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COPRIME_SYM]),6,10,12,41,40,39,48,47,83,104;
                  (num_coprime:num#num->bool)
                  ((n:num),(c:num) * ((n:num) - (y:num) MOD (n:num))) [106]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COPRIME_MUL),6,10,12,41,40,39,48,47,83,105;
                  !(x:num).
                      (c:num) * (x:num) =
                      ((c:num) * (x:num)) DIV (n:num) * (n:num) +
                      ((c:num) * (x:num)) MOD (n:num) [107]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [DIVISION]),6,10,12,41,40,39,48,47,83;
                  !(d':num).
                      (num_divides:num->num->bool) (d':num) (n:num)
                      ==> (num_divides:num->num->bool) (d':num)
                          (((c:num) * ((n:num) - (y:num) MOD (n:num))) MOD
                           (n:num))
                      ==> (!(d:num).
                               (num_divides:num->num->bool) (d:num)
                               (n:num) /\
                               (num_divides:num->num->bool) (d:num)
                               (((c:num) *
                                 ((n:num) - (y:num) MOD (n:num))) DIV
                                (n:num) *
                                (n:num) +
                                ((c:num) *
                                 ((n:num) - (y:num) MOD (n:num))) MOD
                                (n:num))
                               ==> (d:num) = 1)
                      ==> (d':num) = 1 [108]
                  proof
                    let d' be num;
                    assume (num_divides:num->num->bool) (d':num)
                           (n:num) [109];
                    assume (num_divides:num->num->bool) (d':num)
                           (((c:num) * ((n:num) - (y:num) MOD (n:num))) MOD
                            (n:num)) [110];
                    assume !(d:num).
                               (num_divides:num->num->bool) (d:num)
                               (n:num) /\
                               (num_divides:num->num->bool) (d:num)
                               (((c:num) *
                                 ((n:num) - (y:num) MOD (n:num))) DIV
                                (n:num) *
                                (n:num) +
                                ((c:num) *
                                 ((n:num) - (y:num) MOD (n:num))) MOD
                                (n:num))
                               ==> (d:num) = 1 [111];
                    (num_divides:num->num->bool) (d':num) (n:num) /\
                    (num_divides:num->num->bool) (d':num)
                    (((c:num) * ((n:num) - (y:num) MOD (n:num))) DIV
                     (n:num) *
                     (n:num) +
                     ((c:num) * ((n:num) - (y:num) MOD (n:num))) MOD
                     (n:num)) [112]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [DIVIDES_ADD; DIVIDES_LMUL; DIVIDES_REFL]),6,10,12,41,40,39,48,47,83,110,109;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),6,10,12,41,40,39,48,47,83,111,110,109,112;
                  (!(d:num).
                       (num_divides:num->num->bool) (d:num) (n:num) /\
                       (num_divides:num->num->bool) (d:num)
                       (((c:num) * ((n:num) - (y:num) MOD (n:num))) DIV
                        (n:num) *
                        (n:num) +
                        ((c:num) * ((n:num) - (y:num) MOD (n:num))) MOD
                        (n:num))
                       ==> (d:num) = 1)
                  ==> (!(d:num).
                           (num_divides:num->num->bool) (d:num)
                           (((c:num) * ((n:num) - (y:num) MOD (n:num))) MOD
                            (n:num)) /\
                           (num_divides:num->num->bool) (d:num) (n:num)
                           ==> (d:num) = 1) [113]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,10,12,41,40,39,48,47,83,108;
                  (num_coprime:num#num->bool)
                  ((n:num),
                   ((c:num) * ((n:num) - (y:num) MOD (n:num))) DIV
                   (n:num) *
                   (n:num) +
                   ((c:num) * ((n:num) - (y:num) MOD (n:num))) MOD
                   (n:num))
                  ==> (num_coprime:num#num->bool)
                      (((c:num) * ((n:num) - (y:num) MOD (n:num))) MOD
                       (n:num),
                       (n:num)) [114]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [coprime]),6,10,12,41,40,39,48,47,83,113;
                  (num_coprime:num#num->bool)
                  ((n:num),(c:num) * ((n:num) - (y:num) MOD (n:num)))
                  ==> (num_coprime:num#num->bool)
                      (((c:num) * ((n:num) - (y:num) MOD (n:num))) MOD
                       (n:num),
                       (n:num)) [115]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!x. c * x = (c * x) DIV n * n + (c * x) MOD n")
  (fun th -> GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [th])),6,10,12,41,40,39,48,47,83,107,114;
                  (num_coprime:num#num->bool)
                  (((c:num) * ((n:num) - (y:num) MOD (n:num))) MOD
                   (n:num),
                   (n:num)) [116]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "coprime(n,c * (n - y MOD n))") MP_TAC),6,10,12,41,40,39,48,47,83,106,115;
                  (a:num) = 0
                  ==> (num_coprime:num#num->bool) ((n:num),(a:num))
                  ==> ~((a:num) = 0) /\
                      ~((n:num) <= (y:num) MOD (n:num)) [117]
                  proof
                    assume (a:num) = 0 [118];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [COPRIME_0]),6,10,41,40,39,48,47,83,118;
                  ~((a:num) = 0)
                  ==> (num_coprime:num#num->bool) ((n:num),(a:num))
                  ==> ~((a:num) = 0) /\
                      ~((n:num) <= (y:num) MOD (n:num)) [119]
                  proof
                    assume ~((a:num) = 0) [120];
                    (num_coprime:num#num->bool) ((n:num),(a:num))
                    ==> ~((n:num) <= (y:num) MOD (n:num)) [121]
                    proof
                      assume (num_coprime:num#num->bool)
                             ((n:num),(a:num)) [122];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [DIVISION; NOT_LE]),6,10,41,40,39,48,47,83,120,122;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [COPRIME_0]),6,10,41,40,39,48,47,83,120,121;
                  (num_coprime:num#num->bool) ((n:num),(a:num))
                  ==> ~((a:num) = 0) /\
                      ~((n:num) <= (y:num) MOD (n:num)) [123]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "a = 0")),6,10,41,40,39,48,47,83,117,119;
                  (num_coprime:num#num->bool) ((a:num),(n:num))
                  ==> ~((a:num) = 0) /\
                      ~((n:num) <= (y:num) MOD (n:num)) [124]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COPRIME_SYM]),6,10,41,40,39,48,47,83,123;
                  ~((a:num) = 0) /\ ~((n:num) <= (y:num) MOD (n:num)) [125]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "coprime(a,n)")),6,10,12,41,40,39,48,47,83,124;
                  1 <= (a:num) * ((n:num) - (y:num) MOD (n:num)) [126] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [ARITH_RULE (parse_term "1 <= n <=> ~(n = 0)");
  MULT_EQ_0;
  SUB_EQ_0;
  DE_MORGAN_THM]),6,10,12,41,40,39,48,47,83,125;
                  (c:num) = 0 \/
                  1 <= (a:num) * ((n:num) - (y:num) MOD (n:num)) [127]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC),6,10,12,41,40,39,48,47,83,126;
                  (c:num) * 1 <=
                  (c:num) * (a:num) * ((n:num) - (y:num) MOD (n:num)) [128]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LE_MULT_LCANCEL]),6,10,12,41,40,39,48,47,83,127;
                  (c:num) <=
                  (a:num) * (c:num) * ((n:num) - (y:num) MOD (n:num)) [129]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [ARITH_RULE (parse_term "c <= a * c * x <=> c * 1 <= c * a * x")]),6,10,12,41,40,39,48,47,83,128;
                  (a:num) * (c:num) = 0 \/
                  (y:num) MOD (n:num) <= (n:num) [130]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [LT_IMP_LE; DIVISION]),6,10,12,41,40,39,48,47,83;
                  ((a:num) * (c:num)) * (y:num) MOD (n:num) <=
                  ((a:num) * (c:num)) * (n:num) [131]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LE_MULT_LCANCEL]),6,10,12,41,40,39,48,47,83,130;
                  (a:num) * (c:num) * (y:num) MOD (n:num) <=
                  (a:num) * (c:num) * (n:num) [132]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MULT_ASSOC]),6,10,12,41,40,39,48,47,83,131;
                  (y:num) =
                  (y:num) DIV (n:num) * (n:num) + (y:num) MOD (n:num) [133]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [DIVISION]),6,10,12,41,40,39,48,47,83;
                  ((c:num) * (a:num) * (y:num) DIV (n:num) * (n:num) +
                   (c:num) * (a:num) * (y:num) MOD (n:num)) +
                  (c:num) =
                  (c:num) * (a:num) * (y:num) DIV (n:num) * (n:num) +
                  (c:num) +
                  (a:num) * (c:num) * (y:num) MOD (n:num) [134]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [MULT_AC; ADD_AC]),6,10,12,41,40,39,48,47,83;
                  (c:num) *
                  ((a:num) *
                   ((y:num) DIV (n:num) * (n:num) +
                    (y:num) MOD (n:num)) +
                   1) =
                  (c:num) * (a:num) * (y:num) DIV (n:num) * (n:num) +
                  (c:num) +
                  (a:num) * (c:num) * (y:num) MOD (n:num) [135]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_ADD_DISTRIB; RIGHT_ADD_DISTRIB; MULT_CLAUSES]),6,10,12,41,40,39,48,47,83,134;
                  (c:num) * ((a:num) * (y:num) + 1) =
                  (c:num) * (a:num) * (y:num) DIV (n:num) * (n:num) +
                  (c:num) +
                  (a:num) * (c:num) * (y:num) MOD (n:num) [136]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "y = (y DIV n) * n + y MOD n")
  (fun th -> GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [th])),6,10,12,41,40,39,48,47,83,133,135;
                  (c:num) * (x:num) * (n:num) =
                  (c:num) * (a:num) * (y:num) DIV (n:num) * (n:num) +
                  (c:num) +
                  (a:num) * (c:num) * (y:num) MOD (n:num) [137]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) SUBST1_TAC
     (MATCH_MP
        (ARITH_RULE
           (parse_term "(n * x - a * y = 1) ==> (x * n = a * y + 1)"))))),6,10,12,41,40,39,48,47,83,136;
                  (c:num) * (x:num) * (n:num) +
                  (a:num) * (c:num) * (n:num) =
                  (c:num) * (a:num) * (n:num) +
                  (c:num) * (a:num) * (y:num) DIV (n:num) * (n:num) +
                  (c:num) +
                  (a:num) * (c:num) * (y:num) MOD (n:num) [138]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [ARITH_RULE (parse_term "(x + a * c * n = c * a * n + y) <=> (x = y)")]),6,10,12,41,40,39,48,47,83,137;
                  ((c:num) * (x:num)) * (n:num) +
                  (a:num) * (c:num) * (n:num) =
                  ((((c:num) * (a:num)) * (n:num) +
                    ((c:num) * (a:num) * (y:num) DIV (n:num)) * (n:num)) +
                   (c:num)) +
                  (a:num) * (c:num) * (y:num) MOD (n:num) [139]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM ADD_ASSOC; GSYM MULT_ASSOC]),6,10,12,41,40,39,48,47,83,138;
                  ((c:num) * (x:num)) * (n:num) +
                  (a:num) * (c:num) * (n:num) =
                  (((c:num) * (a:num) * 1 +
                    (c:num) * (a:num) * (y:num) DIV (n:num)) *
                   (n:num) +
                   (c:num)) +
                  (a:num) * (c:num) * (y:num) MOD (n:num) [140]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_ADD_DISTRIB; RIGHT_ADD_DISTRIB; MULT_CLAUSES]),6,10,12,41,40,39,48,47,83,139;
                  (a:num) * (c:num) * (y:num) MOD (n:num) <=
                  (a:num) * (c:num) * (n:num) /\
                  ((c:num) * (x:num)) * (n:num) +
                  (a:num) * (c:num) * (n:num) =
                  (((c:num) * (a:num) * 1 +
                    (c:num) * (a:num) * (y:num) DIV (n:num)) *
                   (n:num) +
                   (c:num)) +
                  (a:num) * (c:num) * (y:num) MOD (n:num) [141]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,10,12,41,40,39,48,47,83,132,140;
                  ((c:num) * (x:num)) * (n:num) +
                  (a:num) * (c:num) * (n:num) -
                  (a:num) * (c:num) * (y:num) MOD (n:num) =
                  ((c:num) * (a:num) * 1 +
                   (c:num) * (a:num) * (y:num) DIV (n:num)) *
                  (n:num) +
                  (c:num) [142]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE (parse_term "y <= n /\\ (a + n = x + y) ==> (a + (n - y) = x)"))),6,10,12,41,40,39,48,47,83,141;
                  ((c:num) * (x:num)) * (n:num) +
                  (a:num) * (c:num) * ((n:num) - (y:num) MOD (n:num)) =
                  ((c:num) * (a:num) * (1 + (y:num) DIV (n:num))) *
                  (n:num) +
                  (c:num) [143]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_ADD_DISTRIB; LEFT_SUB_DISTRIB]),6,10,12,41,40,39,48,47,83,142;
                  ?(x1:num) (x2:num).
                      (x1:num) * (n:num) +
                      (a:num) *
                      (c:num) *
                      ((n:num) - (y:num) MOD (n:num)) =
                      (x2:num) * (n:num) + (c:num) [144]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "c * x"; parse_term "c * a * (1 + y DIV n)"]),6,10,12,41,40,39,48,47,83,143;
                  (c:num) <=
                  (a:num) * (c:num) * ((n:num) - (y:num) MOD (n:num)) /\
                  (?(x1:num) (x2:num).
                       (x1:num) * (n:num) +
                       (a:num) *
                       (c:num) *
                       ((n:num) - (y:num) MOD (n:num)) =
                       (x2:num) * (n:num) + (c:num)) [145]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,10,12,41,40,39,48,47,83,129,144;
                  ?(q:num).
                      (a:num) *
                      (c:num) *
                      ((n:num) - (y:num) MOD (n:num)) =
                      (q:num) * (n:num) + (c:num) [146]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIFFERENCE_POS_LEMMA),6,10,12,41,40,39,48,47,83,145;
                  ?(q:num).
                      (a:num) *
                      (c:num) *
                      ((n:num) - (y:num) MOD (n:num)) =
                      (q:num) * (n:num) + (c:num) /\
                      (c:num) < (n:num) [147]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,10,12,41,40,39,48,47,83,146;
                  ((a:num) * (c:num) * ((n:num) - (y:num) MOD (n:num))) MOD
                  (n:num) =
                  (c:num) [148]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MOD_UNIQ),6,10,12,41,40,39,48,47,83,147;
                  (c:num) =
                  ((a:num) * (c:num) * ((n:num) - (y:num) MOD (n:num))) MOD
                  (n:num) [149]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),6,10,12,41,40,39,48,47,83,148;
                  (c:num) =
                  ((a:num) *
                   ((c:num) * ((n:num) - (y:num) MOD (n:num))) MOD
                   (n:num)) MOD
                  (n:num) [150]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [MOD_MULT_RMOD]),6,10,12,41,40,39,48,47,83,149;
                  (num_coprime:num#num->bool)
                  (((c:num) * ((n:num) - (y:num) MOD (n:num))) MOD
                   (n:num),
                   (n:num)) /\
                  (c:num) =
                  ((a:num) *
                   ((c:num) * ((n:num) - (y:num) MOD (n:num))) MOD
                   (n:num)) MOD
                  (n:num) [151]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,10,12,41,40,39,48,47,83,116,150;
                  ((c:num) * ((n:num) - (y:num) MOD (n:num))) MOD
                  (n:num) <
                  (n:num) /\
                  (num_coprime:num#num->bool)
                  (((c:num) * ((n:num) - (y:num) MOD (n:num))) MOD
                   (n:num),
                   (n:num)) /\
                  (c:num) =
                  ((a:num) *
                   ((c:num) * ((n:num) - (y:num) MOD (n:num))) MOD
                   (n:num)) MOD
                  (n:num) [152]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [DIVISION]),6,10,12,41,40,39,48,47,83,151;
                  (~(0 <
                     ((c:num) * ((n:num) - (y:num) MOD (n:num))) MOD
                     (n:num))
                   ==> ~(num_coprime:num#num->bool)
                        (((c:num) * ((n:num) - (y:num) MOD (n:num))) MOD
                         (n:num),
                         (n:num))) /\
                  ((c:num) * ((n:num) - (y:num) MOD (n:num))) MOD
                  (n:num) <
                  (n:num) /\
                  (num_coprime:num#num->bool)
                  (((c:num) * ((n:num) - (y:num) MOD (n:num))) MOD
                   (n:num),
                   (n:num)) /\
                  (c:num) =
                  ((a:num) *
                   ((c:num) * ((n:num) - (y:num) MOD (n:num))) MOD
                   (n:num)) MOD
                  (n:num) [153]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,10,12,41,40,39,48,47,83,86,152;
                  0 <
                  ((c:num) * ((n:num) - (y:num) MOD (n:num))) MOD
                  (n:num) /\
                  ((c:num) * ((n:num) - (y:num) MOD (n:num))) MOD
                  (n:num) <
                  (n:num) /\
                  (num_coprime:num#num->bool)
                  (((c:num) * ((n:num) - (y:num) MOD (n:num))) MOD
                   (n:num),
                   (n:num)) /\
                  (c:num) =
                  ((a:num) *
                   ((c:num) * ((n:num) - (y:num) MOD (n:num))) MOD
                   (n:num)) MOD
                  (n:num) [154]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(~a ==> ~c) /\\ b /\\ c /\\ d ==> a /\\ b /\\ c /\\ d"))),6,10,12,41,40,39,48,47,83,153;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(c * (n - y MOD n)) MOD n")),6,10,12,41,40,39,48,47,83,154;
                (a:num) * (x:num) - (n:num) * (y:num) = 1 \/
                (n:num) * (x:num) - (a:num) * (y:num) = 1
                ==> (?(b:num).
                         0 < (b:num) /\
                         (b:num) < (n:num) /\
                         (num_coprime:num#num->bool) ((b:num),(n:num)) /\
                         (c:num) = ((a:num) * (b:num)) MOD (n:num)) [155]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),6,10,12,41,40,39,48,47,49,82;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),6,10,12,41,40,39,48,47,155;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "d = 1") SUBST_ALL_TAC),6,10,12,41,40,39,44,43,45,46;
            (?(d:num) (x:num) (y:num).
                 ((num_divides:num->num->bool) (d:num) (a:num) /\
                  (num_divides:num->num->bool) (d:num) (n:num)) /\
                 ((a:num) * (x:num) - (n:num) * (y:num) = (d:num) \/
                  (n:num) * (x:num) - (a:num) * (y:num) = (d:num)))
            ==> (?(b:num).
                     0 < (b:num) /\
                     (b:num) < (n:num) /\
                     (num_coprime:num#num->bool) ((b:num),(n:num)) /\
                     (c:num) = ((a:num) * (b:num)) MOD (n:num)) [156]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "d:num")
     (X_CHOOSE_THEN (parse_term "x:num")
        (X_CHOOSE_THEN (parse_term "y:num")
           (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC))))),6,10,12,41,40,39,42;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPECL [parse_term "a:num"; parse_term "n:num"] BEZOUT)),6,10,12,41,40,39,156;
          0 < (c:num) /\
          (c:num) < (n:num) /\
          (num_coprime:num#num->bool) ((c:num),(n:num))
          ==> (?(b:num).
                   0 < (b:num) /\
                   (b:num) < (n:num) /\
                   (num_coprime:num#num->bool) ((b:num),(n:num)) /\
                   (c:num) = ((a:num) * (b:num)) MOD (n:num)) [157]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),6,10,12,38;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (EQ_TAC),6,10,12,37,157;
        !(x:num).
            (?(b:num).
                 0 < (b:num) /\
                 (b:num) < (n:num) /\
                 (num_coprime:num#num->bool) ((b:num),(n:num)) /\
                 (x:num) = ((a:num) * (b:num)) MOD (n:num)) =
            (0 < (x:num) /\
             (x:num) < (n:num) /\
             (num_coprime:num#num->bool) ((x:num),(n:num))) [158]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "c:num")),6,10,12,13;
        {(c:num) | ?(b:num).
                       0 < (b:num) /\
                       (b:num) < (n:num) /\
                       (num_coprime:num#num->bool) ((b:num),(n:num)) /\
                       (c:num) = ((a:num) * (b:num)) MOD (n:num)} =
        {(b:num) | 0 < (b:num) /\
                   (b:num) < (n:num) /\
                   (num_coprime:num#num->bool) ((b:num),(n:num))} [159]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM]),6,10,12,158;
        {(c:num) | ?(b:num).
                       0 < (b:num) /\
                       (b:num) < (n:num) /\
                       (num_coprime:num#num->bool) ((b:num),(n:num)) /\
                       (c:num) = ((a:num) * (b:num)) MOD (n:num)} =
        (IMAGE:(num->num)->(num->bool)->num->bool)
        (\(b:num). ((a:num) * (b:num)) MOD (n:num))
        {(b:num) | 0 < (b:num) /\
                   (b:num) < (n:num) /\
                   (num_coprime:num#num->bool) ((b:num),(n:num))} [160]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [IMAGE; EXTENSION; IN_ELIM_THM; CONJ_ASSOC]),6,10,12;
        {(b:num) | 0 < (b:num) /\
                   (b:num) < (n:num) /\
                   (num_coprime:num#num->bool) ((b:num),(n:num))} SUBSET
        {(b:num) | 0 < (b:num) /\ (b:num) < (n:num)} [161]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (SIMP_TAC [SUBSET; IN_ELIM_THM]),6,10,12;
        ((((/\) :bool->bool->bool)
          ((FINITE :(num->bool)->bool)
           ((GSPEC :(num->bool)->num->bool)
            (\(v :num).
             (((?) :(num->bool)->bool)
              (\(b :num).
               ((((SETSPEC :num->bool->num->bool) (v :num))
                 ((((/\) :bool->bool->bool)
                   ((((<) :num->num->bool)
                     ((NUMERAL :num->num) (_0 :num))) (b :num)))
                  ((((<) :num->num->bool) (b :num)) (n :num))))
                (b :num))))))))
         ((((SUBSET) :(num->bool)->(num->bool)->bool)
           ((GSPEC :(num->bool)->num->bool)
            (\(v :num).
             (((?) :(num->bool)->bool)
              (\(b :num).
               ((((SETSPEC :num->bool->num->bool) (v :num))
                 ((((/\) :bool->bool->bool)
                   ((((<) :num->num->bool)
                     ((NUMERAL :num->num) (_0 :num))) (b :num)))
                  ((((/\) :bool->bool->bool)
                    ((((<) :num->num->bool) (b :num)) (n :num)))
                   ((num_coprime :num#num->bool)
                    ((((,) :num->num->num#num) (b :num)) (n :num))))))
                (b :num)))))))
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(b :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((((/\) :bool->bool->bool)
                  ((((<) :num->num->bool)
                    ((NUMERAL :num->num) (_0 :num))) (b :num)))
                 ((((<) :num->num->bool) (b :num)) (n :num))))
               (b :num)))))))) [162]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REWRITE_RULE [HAS_SIZE] FINITE_NUMBER_SEGMENT]),6,10,12,161;
        ?(t:num->bool).
            (FINITE:(num->bool)->bool) (t:num->bool) /\
            {(b:num) | 0 < (b:num) /\
                       (b:num) < (n:num) /\
                       (num_coprime:num#num->bool) ((b:num),(n:num))} SUBSET
            (t:num->bool) [163]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "{b | 0 < b /\\ b < n}")),6,10,12,162;
        (FINITE:(num->bool)->bool)
        {(b:num) | 0 < (b:num) /\
                   (b:num) < (n:num) /\
                   (num_coprime:num#num->bool) ((b:num),(n:num))} [164]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),6,10,12,163;
        !(b:num).
            (b:num) IN
            {(b:num) | 0 < (b:num) /\
                       (b:num) < (n:num) /\
                       (num_coprime:num#num->bool) ((b:num),(n:num))}
            ==> (b:num) < (n:num) [165]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (SIMP_TAC [IN_ELIM_THM]),6,10,12;
        ((((/\) :bool->bool->bool)
          ((FINITE :(num->bool)->bool)
           ((GSPEC :(num->bool)->num->bool)
            (\(v :num).
             (((?) :(num->bool)->bool)
              (\(b :num).
               ((((SETSPEC :num->bool->num->bool) (v :num))
                 ((((/\) :bool->bool->bool)
                   ((((<) :num->num->bool)
                     ((NUMERAL :num->num) (_0 :num))) (b :num)))
                  ((((/\) :bool->bool->bool)
                    ((((<) :num->num->bool) (b :num)) (n :num)))
                   ((num_coprime :num#num->bool)
                    ((((,) :num->num->num#num) (b :num)) (n :num))))))
                (b :num))))))))
         (((!) :(num->bool)->bool)
          (\(b :num).
           ((((==>) :bool->bool->bool)
             ((((IN) :num->(num->bool)->bool) (b :num))
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(b :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((((/\) :bool->bool->bool)
                      ((((<) :num->num->bool)
                        ((NUMERAL :num->num) (_0 :num))) (b :num)))
                     ((((/\) :bool->bool->bool)
                       ((((<) :num->num->bool) (b :num)) (n :num)))
                      ((num_coprime :num#num->bool)
                       ((((,) :num->num->num#num) (b :num)) (n :num))))))
                   (b :num))))))))
            ((((<) :num->num->bool) (b :num)) (n :num)))))) [166]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),6,10,12,164,165;
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((FINITE :(num->bool)->bool)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(b :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((/\) :bool->bool->bool)
                     ((((<) :num->num->bool)
                       ((NUMERAL :num->num) (_0 :num))) (b :num)))
                    ((((/\) :bool->bool->bool)
                      ((((<) :num->num->bool) (b :num)) (n :num)))
                     ((num_coprime :num#num->bool)
                      ((((,) :num->num->num#num) (b :num)) (n :num))))))
                  (b :num))))))))
           (((!) :(num->bool)->bool)
            (\(b :num).
             ((((==>) :bool->bool->bool)
               ((((IN) :num->(num->bool)->bool) (b :num))
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(b :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      ((((/\) :bool->bool->bool)
                        ((((<) :num->num->bool)
                          ((NUMERAL :num->num) (_0 :num))) (b :num)))
                       ((((/\) :bool->bool->bool)
                         ((((<) :num->num->bool) (b :num)) (n :num)))
                        ((num_coprime :num#num->bool)
                         ((((,) :num->num->num#num) (b :num)) (n :num))))))
                     (b :num))))))))
              ((((<) :num->num->bool) (b :num)) (n :num)))))))
         ((((==>) :bool->bool->bool)
           ((((=) :num->num->bool)
             ((((ITSET :(num->num->num)->(num->bool)->num->num)
                (\(x :num).
                 (\(y :num).
                  ((((MOD) :num->num->num)
                    ((((*) :num->num->num) (x :num)) (y :num)))
                   (n :num)))))
               (((IMAGE :(num->num)->(num->bool)->num->bool)
                 (\(b :num).
                  ((((MOD) :num->num->num)
                    ((((*) :num->num->num) (a :num)) (b :num)))
                   (n :num))))
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(b :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      ((((/\) :bool->bool->bool)
                        ((((<) :num->num->bool)
                          ((NUMERAL :num->num) (_0 :num))) (b :num)))
                       ((((/\) :bool->bool->bool)
                         ((((<) :num->num->bool) (b :num)) (n :num)))
                        ((num_coprime :num#num->bool)
                         ((((,) :num->num->num#num) (b :num)) (n :num))))))
                     (b :num))))))))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
            ((((ITSET :(num->num->num)->(num->bool)->num->num)
               (\(x :num).
                (\(y :num).
                 ((((MOD) :num->num->num)
                   ((((*) :num->num->num) (x :num)) (y :num)))
                  (n :num)))))
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(b :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((((/\) :bool->bool->bool)
                      ((((<) :num->num->bool)
                        ((NUMERAL :num->num) (_0 :num))) (b :num)))
                     ((((/\) :bool->bool->bool)
                       ((((<) :num->num->bool) (b :num)) (n :num)))
                      ((num_coprime :num#num->bool)
                       ((((,) :num->num->num#num) (b :num)) (n :num))))))
                   (b :num)))))))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          (((((==) :num->num->(num->num->bool)->bool)
             ((((EXP) :num->num->num) (a :num))
              ((phi :num->num) (n :num))))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
           ((num_mod :num->num->num->bool) (n :num))))) [167]
        proof
          assume ((((/\) :bool->bool->bool)
                   ((FINITE :(num->bool)->bool)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v :num).
                      (((?) :(num->bool)->bool)
                       (\(b :num).
                        ((((SETSPEC :num->bool->num->bool) (v :num))
                          ((((/\) :bool->bool->bool)
                            ((((<) :num->num->bool)
                              ((NUMERAL :num->num) (_0 :num)))
                             (b :num)))
                           ((((/\) :bool->bool->bool)
                             ((((<) :num->num->bool) (b :num))
                              (n :num)))
                            ((num_coprime :num#num->bool)
                             ((((,) :num->num->num#num) (b :num))
                              (n :num)))))) (b :num))))))))
                  (((!) :(num->bool)->bool)
                   (\(b :num).
                    ((((==>) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (b :num))
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(b :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((<) :num->num->bool)
                                 ((NUMERAL :num->num) (_0 :num)))
                                (b :num)))
                              ((((/\) :bool->bool->bool)
                                ((((<) :num->num->bool) (b :num))
                                 (n :num)))
                               ((num_coprime :num#num->bool)
                                ((((,) :num->num->num#num) (b :num))
                                 (n :num)))))) (b :num))))))))
                     ((((<) :num->num->bool) (b :num)) (n :num)))))) [168];
          ((((==>) :bool->bool->bool)
            (((((==) :num->num->(num->num->bool)->bool)
               ((((*) :num->num->num)
                 ((((ITSET :(num->num->num)->(num->bool)->num->num)
                    (\(x :num).
                     (\(y :num).
                      ((((MOD) :num->num->num)
                        ((((*) :num->num->num) (x :num)) (y :num)))
                       (n :num)))))
                   ((GSPEC :(num->bool)->num->bool)
                    (\(v :num).
                     (((?) :(num->bool)->bool)
                      (\(b :num).
                       ((((SETSPEC :num->bool->num->bool) (v :num))
                         ((((/\) :bool->bool->bool)
                           ((((<) :num->num->bool)
                             ((NUMERAL :num->num) (_0 :num))) (b :num)))
                          ((((/\) :bool->bool->bool)
                            ((((<) :num->num->bool) (b :num)) (n :num)))
                           ((num_coprime :num#num->bool)
                            ((((,) :num->num->num#num) (b :num))
                             (n :num)))))) (b :num)))))))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                ((((EXP) :num->num->num) (a :num))
                 ((phi :num->num) (n :num)))))
              ((((*) :num->num->num)
                ((((ITSET :(num->num->num)->(num->bool)->num->num)
                   (\(x :num).
                    (\(y :num).
                     ((((MOD) :num->num->num)
                       ((((*) :num->num->num) (x :num)) (y :num)))
                      (n :num)))))
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(num->bool)->bool)
                     (\(b :num).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        ((((/\) :bool->bool->bool)
                          ((((<) :num->num->bool)
                            ((NUMERAL :num->num) (_0 :num))) (b :num)))
                         ((((/\) :bool->bool->bool)
                           ((((<) :num->num->bool) (b :num)) (n :num)))
                          ((num_coprime :num#num->bool)
                           ((((,) :num->num->num#num) (b :num))
                            (n :num)))))) (b :num)))))))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
             ((num_mod :num->num->num->bool) (n :num))))
           (((((==) :num->num->(num->num->bool)->bool)
              ((((EXP) :num->num->num) (a :num))
               ((phi :num->num) (n :num))))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
            ((num_mod :num->num->num->bool) (n :num)))) [169]
          proof
            assume (((((==) :num->num->(num->num->bool)->bool)
                      ((((*) :num->num->num)
                        ((((ITSET :(num->num->num)->(num->bool)->num->num)
                           (\(x :num).
                            (\(y :num).
                             ((((MOD) :num->num->num)
                               ((((*) :num->num->num) (x :num))
                                (y :num))) (n :num)))))
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(b :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                ((((/\) :bool->bool->bool)
                                  ((((<) :num->num->bool)
                                    ((NUMERAL :num->num) (_0 :num)))
                                   (b :num)))
                                 ((((/\) :bool->bool->bool)
                                   ((((<) :num->num->bool) (b :num))
                                    (n :num)))
                                  ((num_coprime :num#num->bool)
                                   ((((,) :num->num->num#num) (b :num))
                                    (n :num)))))) (b :num)))))))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))
                       ((((EXP) :num->num->num) (a :num))
                        ((phi :num->num) (n :num)))))
                     ((((*) :num->num->num)
                       ((((ITSET :(num->num->num)->(num->bool)->num->num)
                          (\(x :num).
                           (\(y :num).
                            ((((MOD) :num->num->num)
                              ((((*) :num->num->num) (x :num))
                               (y :num))) (n :num)))))
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(b :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((<) :num->num->bool)
                                   ((NUMERAL :num->num) (_0 :num)))
                                  (b :num)))
                                ((((/\) :bool->bool->bool)
                                  ((((<) :num->num->bool) (b :num))
                                   (n :num)))
                                 ((num_coprime :num#num->bool)
                                  ((((,) :num->num->num#num) (b :num))
                                   (n :num)))))) (b :num)))))))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))))
                    ((num_mod :num->num->num->bool) (n :num))) [170];
            (num_coprime:num#num->bool)
            ((ITSET:(num->num->num)->(num->bool)->num->num)
             (\(x:num) (y:num). ((x:num) * (y:num)) MOD (n:num))
             {(b:num) | 0 < (b:num) /\
                        (b:num) < (n:num) /\
                        (num_coprime:num#num->bool) ((b:num),(n:num))}
             1,
             (n:num)) [171]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [ITSET_MODMULT_COPRIME; IN_ELIM_THM]),6,10,12,168,170;
            ((((/\) :bool->bool->bool)
              ((num_coprime :num#num->bool)
               ((((,) :num->num->num#num)
                 ((((ITSET :(num->num->num)->(num->bool)->num->num)
                    (\(x :num).
                     (\(y :num).
                      ((((MOD) :num->num->num)
                        ((((*) :num->num->num) (x :num)) (y :num)))
                       (n :num)))))
                   ((GSPEC :(num->bool)->num->bool)
                    (\(v :num).
                     (((?) :(num->bool)->bool)
                      (\(b :num).
                       ((((SETSPEC :num->bool->num->bool) (v :num))
                         ((((/\) :bool->bool->bool)
                           ((((<) :num->num->bool)
                             ((NUMERAL :num->num) (_0 :num))) (b :num)))
                          ((((/\) :bool->bool->bool)
                            ((((<) :num->num->bool) (b :num)) (n :num)))
                           ((num_coprime :num#num->bool)
                            ((((,) :num->num->num#num) (b :num))
                             (n :num)))))) (b :num)))))))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                (n :num))))
             (((((==) :num->num->(num->num->bool)->bool)
                ((((*) :num->num->num)
                  ((((ITSET :(num->num->num)->(num->bool)->num->num)
                     (\(x :num).
                      (\(y :num).
                       ((((MOD) :num->num->num)
                         ((((*) :num->num->num) (x :num)) (y :num)))
                        (n :num)))))
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v :num).
                      (((?) :(num->bool)->bool)
                       (\(b :num).
                        ((((SETSPEC :num->bool->num->bool) (v :num))
                          ((((/\) :bool->bool->bool)
                            ((((<) :num->num->bool)
                              ((NUMERAL :num->num) (_0 :num)))
                             (b :num)))
                           ((((/\) :bool->bool->bool)
                             ((((<) :num->num->bool) (b :num))
                              (n :num)))
                            ((num_coprime :num#num->bool)
                             ((((,) :num->num->num#num) (b :num))
                              (n :num)))))) (b :num)))))))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                 ((((EXP) :num->num->num) (a :num))
                  ((phi :num->num) (n :num)))))
               ((((*) :num->num->num)
                 ((((ITSET :(num->num->num)->(num->bool)->num->num)
                    (\(x :num).
                     (\(y :num).
                      ((((MOD) :num->num->num)
                        ((((*) :num->num->num) (x :num)) (y :num)))
                       (n :num)))))
                   ((GSPEC :(num->bool)->num->bool)
                    (\(v :num).
                     (((?) :(num->bool)->bool)
                      (\(b :num).
                       ((((SETSPEC :num->bool->num->bool) (v :num))
                         ((((/\) :bool->bool->bool)
                           ((((<) :num->num->bool)
                             ((NUMERAL :num->num) (_0 :num))) (b :num)))
                          ((((/\) :bool->bool->bool)
                            ((((<) :num->num->bool) (b :num)) (n :num)))
                           ((num_coprime :num#num->bool)
                            ((((,) :num->num->num#num) (b :num))
                             (n :num)))))) (b :num)))))))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              ((num_mod :num->num->num->bool) (n :num)))) [172]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,10,12,168,170,171;
            ?(a':num).
                (num_coprime:num#num->bool) ((a':num),(n:num)) /\
                ((a':num) * (a:num) EXP (phi:num->num) (n:num) ==
                 (a':num) * 1)
                ((num_mod:num->num->num->bool) (n:num)) [173]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "ITSET (\\x y. (x * y) MOD n)\n                    {b | 0 < b /\\ b < n /\\ coprime (b,n)} 1")),6,10,12,168,170,172;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONG_MULT_LCANCEL),6,10,12,168,170,173;
          ((((==>) :bool->bool->bool)
            (((((==) :num->num->(num->num->bool)->bool)
               ((((*) :num->num->num)
                 ((((EXP) :num->num->num) (a :num))
                  ((phi :num->num) (n :num))))
                ((((ITSET :(num->num->num)->(num->bool)->num->num)
                   (\(x :num).
                    (\(y :num).
                     ((((MOD) :num->num->num)
                       ((((*) :num->num->num) (x :num)) (y :num)))
                      (n :num)))))
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(num->bool)->bool)
                     (\(b :num).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        ((((/\) :bool->bool->bool)
                          ((((<) :num->num->bool)
                            ((NUMERAL :num->num) (_0 :num))) (b :num)))
                         ((((/\) :bool->bool->bool)
                           ((((<) :num->num->bool) (b :num)) (n :num)))
                          ((num_coprime :num#num->bool)
                           ((((,) :num->num->num#num) (b :num))
                            (n :num)))))) (b :num)))))))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((((*) :num->num->num)
                ((((ITSET :(num->num->num)->(num->bool)->num->num)
                   (\(x :num).
                    (\(y :num).
                     ((((MOD) :num->num->num)
                       ((((*) :num->num->num) (x :num)) (y :num)))
                      (n :num)))))
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(num->bool)->bool)
                     (\(b :num).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        ((((/\) :bool->bool->bool)
                          ((((<) :num->num->bool)
                            ((NUMERAL :num->num) (_0 :num))) (b :num)))
                         ((((/\) :bool->bool->bool)
                           ((((<) :num->num->bool) (b :num)) (n :num)))
                          ((num_coprime :num#num->bool)
                           ((((,) :num->num->num#num) (b :num))
                            (n :num)))))) (b :num)))))))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
             ((num_mod :num->num->num->bool) (n :num))))
           (((((==) :num->num->(num->num->bool)->bool)
              ((((EXP) :num->num->num) (a :num))
               ((phi :num->num) (n :num))))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
            ((num_mod :num->num->num->bool) (n :num)))) [174]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) ((o) LAND_CONV RATOR_CONV) LAND_CONV) [MULT_SYM]),6,10,12,168,169;
          ((((==>) :bool->bool->bool)
            (((((==) :num->num->(num->num->bool)->bool)
               ((((*) :num->num->num)
                 ((((EXP) :num->num->num) (a :num))
                  ((phi :num->num) (n :num))))
                ((((ITSET :(num->num->num)->(num->bool)->num->num)
                   (\(x :num).
                    (\(y :num).
                     ((((MOD) :num->num->num)
                       ((((*) :num->num->num) (x :num)) (y :num)))
                      (n :num)))))
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(num->bool)->bool)
                     (\(b :num).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        ((((/\) :bool->bool->bool)
                          ((((<) :num->num->bool)
                            ((NUMERAL :num->num) (_0 :num))) (b :num)))
                         ((((/\) :bool->bool->bool)
                           ((((<) :num->num->bool) (b :num)) (n :num)))
                          ((num_coprime :num#num->bool)
                           ((((,) :num->num->num#num) (b :num))
                            (n :num)))))) (b :num)))))))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((((ITSET :(num->num->num)->(num->bool)->num->num)
                 (\(x :num).
                  (\(y :num).
                   ((((MOD) :num->num->num)
                     ((((*) :num->num->num) (x :num)) (y :num)))
                    (n :num)))))
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(b :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      ((((/\) :bool->bool->bool)
                        ((((<) :num->num->bool)
                          ((NUMERAL :num->num) (_0 :num))) (b :num)))
                       ((((/\) :bool->bool->bool)
                         ((((<) :num->num->bool) (b :num)) (n :num)))
                        ((num_coprime :num#num->bool)
                         ((((,) :num->num->num#num) (b :num)) (n :num))))))
                     (b :num)))))))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
             ((num_mod :num->num->num->bool) (n :num))))
           (((((==) :num->num->(num->num->bool)->bool)
              ((((EXP) :num->num->num) (a :num))
               ((phi :num->num) (n :num))))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
            ((num_mod :num->num->num->bool) (n :num)))) [175] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) ((o) LAND_CONV RATOR_CONV) RAND_CONV)
  [ARITH_RULE (parse_term "x = x * 1")]),6,10,12,168,174;
          ((((==>) :bool->bool->bool)
            ((((=) :num->num->bool)
              ((((MOD) :num->num->num)
                ((((*) :num->num->num)
                  ((((EXP) :num->num->num) (a :num))
                   ((phi :num->num) (n :num))))
                 ((((ITSET :(num->num->num)->(num->bool)->num->num)
                    (\(x :num).
                     (\(y :num).
                      ((((MOD) :num->num->num)
                        ((((*) :num->num->num) (x :num)) (y :num)))
                       (n :num)))))
                   ((GSPEC :(num->bool)->num->bool)
                    (\(v :num).
                     (((?) :(num->bool)->bool)
                      (\(b :num).
                       ((((SETSPEC :num->bool->num->bool) (v :num))
                         ((((/\) :bool->bool->bool)
                           ((((<) :num->num->bool)
                             ((NUMERAL :num->num) (_0 :num))) (b :num)))
                          ((((/\) :bool->bool->bool)
                            ((((<) :num->num->bool) (b :num)) (n :num)))
                           ((num_coprime :num#num->bool)
                            ((((,) :num->num->num#num) (b :num))
                             (n :num)))))) (b :num)))))))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               (n :num)))
             ((((MOD) :num->num->num)
               ((((ITSET :(num->num->num)->(num->bool)->num->num)
                  (\(x :num).
                   (\(y :num).
                    ((((MOD) :num->num->num)
                      ((((*) :num->num->num) (x :num)) (y :num)))
                     (n :num)))))
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(b :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       ((((/\) :bool->bool->bool)
                         ((((<) :num->num->bool)
                           ((NUMERAL :num->num) (_0 :num))) (b :num)))
                        ((((/\) :bool->bool->bool)
                          ((((<) :num->num->bool) (b :num)) (n :num)))
                         ((num_coprime :num#num->bool)
                          ((((,) :num->num->num#num) (b :num))
                           (n :num)))))) (b :num)))))))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              (n :num))))
           (((((==) :num->num->(num->num->bool)->bool)
              ((((EXP) :num->num->num) (a :num))
               ((phi :num->num) (n :num))))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
            ((num_mod :num->num->num->bool) (n :num)))) [176]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM CONG]),6,10,12,168,175;
          ((((==>) :bool->bool->bool)
            ((((=) :num->num->bool)
              ((((MOD) :num->num->num)
                ((((MOD) :num->num->num)
                  ((((*) :num->num->num)
                    ((((EXP) :num->num->num) (a :num))
                     ((phi :num->num) (n :num))))
                   ((((ITSET :(num->num->num)->(num->bool)->num->num)
                      (\(x :num).
                       (\(y :num).
                        ((((MOD) :num->num->num)
                          ((((*) :num->num->num) (x :num)) (y :num)))
                         (n :num)))))
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(b :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           ((((/\) :bool->bool->bool)
                             ((((<) :num->num->bool)
                               ((NUMERAL :num->num) (_0 :num)))
                              (b :num)))
                            ((((/\) :bool->bool->bool)
                              ((((<) :num->num->bool) (b :num))
                               (n :num)))
                             ((num_coprime :num#num->bool)
                              ((((,) :num->num->num#num) (b :num))
                               (n :num)))))) (b :num)))))))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (n :num))) (n :num)))
             ((((MOD) :num->num->num)
               ((((ITSET :(num->num->num)->(num->bool)->num->num)
                  (\(x :num).
                   (\(y :num).
                    ((((MOD) :num->num->num)
                      ((((*) :num->num->num) (x :num)) (y :num)))
                     (n :num)))))
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(b :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       ((((/\) :bool->bool->bool)
                         ((((<) :num->num->bool)
                           ((NUMERAL :num->num) (_0 :num))) (b :num)))
                        ((((/\) :bool->bool->bool)
                          ((((<) :num->num->bool) (b :num)) (n :num)))
                         ((num_coprime :num#num->bool)
                          ((((,) :num->num->num#num) (b :num))
                           (n :num)))))) (b :num)))))))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              (n :num))))
           (((((==) :num->num->(num->num->bool)->bool)
              ((((EXP) :num->num->num) (a :num))
               ((phi :num->num) (n :num))))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
            ((num_mod :num->num->num->bool) (n :num)))) [177]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [MOD_MOD_REFL]),6,10,12,168,176;
          ((((==>) :bool->bool->bool)
            ((((=) :(num->num)->(num->num)->bool)
              (((MOD) :num->num->num)
               ((((MOD) :num->num->num)
                 ((((*) :num->num->num)
                   ((((EXP) :num->num->num) (a :num))
                    ((phi :num->num) (n :num))))
                  ((((ITSET :(num->num->num)->(num->bool)->num->num)
                     (\(x :num).
                      (\(y :num).
                       ((((MOD) :num->num->num)
                         ((((*) :num->num->num) (x :num)) (y :num)))
                        (n :num)))))
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v :num).
                      (((?) :(num->bool)->bool)
                       (\(b :num).
                        ((((SETSPEC :num->bool->num->bool) (v :num))
                          ((((/\) :bool->bool->bool)
                            ((((<) :num->num->bool)
                              ((NUMERAL :num->num) (_0 :num)))
                             (b :num)))
                           ((((/\) :bool->bool->bool)
                             ((((<) :num->num->bool) (b :num))
                              (n :num)))
                            ((num_coprime :num#num->bool)
                             ((((,) :num->num->num#num) (b :num))
                              (n :num)))))) (b :num)))))))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                (n :num))))
             (((MOD) :num->num->num)
              ((((ITSET :(num->num->num)->(num->bool)->num->num)
                 (\(x :num).
                  (\(y :num).
                   ((((MOD) :num->num->num)
                     ((((*) :num->num->num) (x :num)) (y :num)))
                    (n :num)))))
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(b :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      ((((/\) :bool->bool->bool)
                        ((((<) :num->num->bool)
                          ((NUMERAL :num->num) (_0 :num))) (b :num)))
                       ((((/\) :bool->bool->bool)
                         ((((<) :num->num->bool) (b :num)) (n :num)))
                        ((num_coprime :num#num->bool)
                         ((((,) :num->num->num#num) (b :num)) (n :num))))))
                     (b :num)))))))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
           (((((==) :num->num->(num->num->bool)->bool)
              ((((EXP) :num->num->num) (a :num))
               ((phi :num->num) (n :num))))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
            ((num_mod :num->num->num->bool) (n :num)))) [178]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (C AP_THM (parse_term "n:num")))),6,10,12,168,177;
          ((((==>) :bool->bool->bool)
            ((((=) :num->num->bool)
              ((((MOD) :num->num->num)
                ((((*) :num->num->num)
                  ((((EXP) :num->num->num) (a :num))
                   ((phi :num->num) (n :num))))
                 ((((ITSET :(num->num->num)->(num->bool)->num->num)
                    (\(x :num).
                     (\(y :num).
                      ((((MOD) :num->num->num)
                        ((((*) :num->num->num) (x :num)) (y :num)))
                       (n :num)))))
                   ((GSPEC :(num->bool)->num->bool)
                    (\(v :num).
                     (((?) :(num->bool)->bool)
                      (\(b :num).
                       ((((SETSPEC :num->bool->num->bool) (v :num))
                         ((((/\) :bool->bool->bool)
                           ((((<) :num->num->bool)
                             ((NUMERAL :num->num) (_0 :num))) (b :num)))
                          ((((/\) :bool->bool->bool)
                            ((((<) :num->num->bool) (b :num)) (n :num)))
                           ((num_coprime :num#num->bool)
                            ((((,) :num->num->num#num) (b :num))
                             (n :num)))))) (b :num)))))))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               (n :num)))
             ((((ITSET :(num->num->num)->(num->bool)->num->num)
                (\(x :num).
                 (\(y :num).
                  ((((MOD) :num->num->num)
                    ((((*) :num->num->num) (x :num)) (y :num)))
                   (n :num)))))
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(b :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     ((((/\) :bool->bool->bool)
                       ((((<) :num->num->bool)
                         ((NUMERAL :num->num) (_0 :num))) (b :num)))
                      ((((/\) :bool->bool->bool)
                        ((((<) :num->num->bool) (b :num)) (n :num)))
                       ((num_coprime :num#num->bool)
                        ((((,) :num->num->num#num) (b :num)) (n :num))))))
                    (b :num)))))))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           (((((==) :num->num->(num->num->bool)->bool)
              ((((EXP) :num->num->num) (a :num))
               ((phi :num->num) (n :num))))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
            ((num_mod :num->num->num->bool) (n :num)))) [179]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (AP_TERM (parse_term "(MOD)")))),6,10,12,168,178;
          ((((==>) :bool->bool->bool)
            ((((=) :num->num->bool)
              ((((MOD) :num->num->num)
                ((((*) :num->num->num)
                  ((((EXP) :num->num->num) (a :num))
                   ((CARD :(num->bool)->num)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v :num).
                      (((?) :(num->bool)->bool)
                       (\(b :num).
                        ((((SETSPEC :num->bool->num->bool) (v :num))
                          ((((/\) :bool->bool->bool)
                            ((((<) :num->num->bool)
                              ((NUMERAL :num->num) (_0 :num)))
                             (b :num)))
                           ((((/\) :bool->bool->bool)
                             ((((<) :num->num->bool) (b :num))
                              (n :num)))
                            ((num_coprime :num#num->bool)
                             ((((,) :num->num->num#num) (b :num))
                              (n :num)))))) (b :num)))))))))
                 ((((ITSET :(num->num->num)->(num->bool)->num->num)
                    (\(x :num).
                     (\(y :num).
                      ((((MOD) :num->num->num)
                        ((((*) :num->num->num) (x :num)) (y :num)))
                       (n :num)))))
                   ((GSPEC :(num->bool)->num->bool)
                    (\(v :num).
                     (((?) :(num->bool)->bool)
                      (\(b :num).
                       ((((SETSPEC :num->bool->num->bool) (v :num))
                         ((((/\) :bool->bool->bool)
                           ((((<) :num->num->bool)
                             ((NUMERAL :num->num) (_0 :num))) (b :num)))
                          ((((/\) :bool->bool->bool)
                            ((((<) :num->num->bool) (b :num)) (n :num)))
                           ((num_coprime :num#num->bool)
                            ((((,) :num->num->num#num) (b :num))
                             (n :num)))))) (b :num)))))))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               (n :num)))
             ((((ITSET :(num->num->num)->(num->bool)->num->num)
                (\(x :num).
                 (\(y :num).
                  ((((MOD) :num->num->num)
                    ((((*) :num->num->num) (x :num)) (y :num)))
                   (n :num)))))
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(b :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     ((((/\) :bool->bool->bool)
                       ((((<) :num->num->bool)
                         ((NUMERAL :num->num) (_0 :num))) (b :num)))
                      ((((/\) :bool->bool->bool)
                        ((((<) :num->num->bool) (b :num)) (n :num)))
                       ((num_coprime :num#num->bool)
                        ((((,) :num->num->num#num) (b :num)) (n :num))))))
                    (b :num)))))))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           (((((==) :num->num->(num->num->bool)->bool)
              ((((EXP) :num->num->num) (a :num))
               ((phi :num->num) (n :num))))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
            ((num_mod :num->num->num->bool) (n :num)))) [180]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM PHI_ANOTHER]),6,10,12,168,179;
          ((((==>) :bool->bool->bool)
            ((((=) :num->num->bool)
              ((((ITSET :(num->num->num)->(num->bool)->num->num)
                 (\(x :num).
                  (\(y :num).
                   ((((MOD) :num->num->num)
                     ((((*) :num->num->num) (x :num)) (y :num)))
                    (n :num)))))
                (((IMAGE :(num->num)->(num->bool)->num->bool)
                  (\(b :num).
                   ((((MOD) :num->num->num)
                     ((((*) :num->num->num) (a :num)) (b :num)))
                    (n :num))))
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(b :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       ((((/\) :bool->bool->bool)
                         ((((<) :num->num->bool)
                           ((NUMERAL :num->num) (_0 :num))) (b :num)))
                        ((((/\) :bool->bool->bool)
                          ((((<) :num->num->bool) (b :num)) (n :num)))
                         ((num_coprime :num#num->bool)
                          ((((,) :num->num->num#num) (b :num))
                           (n :num)))))) (b :num))))))))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
             ((((ITSET :(num->num->num)->(num->bool)->num->num)
                (\(x :num).
                 (\(y :num).
                  ((((MOD) :num->num->num)
                    ((((*) :num->num->num) (x :num)) (y :num)))
                   (n :num)))))
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(b :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     ((((/\) :bool->bool->bool)
                       ((((<) :num->num->bool)
                         ((NUMERAL :num->num) (_0 :num))) (b :num)))
                      ((((/\) :bool->bool->bool)
                        ((((<) :num->num->bool) (b :num)) (n :num)))
                       ((num_coprime :num#num->bool)
                        ((((,) :num->num->num#num) (b :num)) (n :num))))))
                    (b :num)))))))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           (((((==) :num->num->(num->num->bool)->bool)
              ((((EXP) :num->num->num) (a :num))
               ((phi :num->num) (n :num))))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
            ((num_mod :num->num->num->bool) (n :num)))) [181]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [REWRITE_RULE [IMP_IMP] ITSET_MODMULT]),6,10,12,168,180;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ALL_TAC),6,10,12,168,181;
        ((((==>) :bool->bool->bool)
          ((((=) :num->num->bool)
            ((((ITSET :(num->num->num)->(num->bool)->num->num)
               (\(x :num).
                (\(y :num).
                 ((((MOD) :num->num->num)
                   ((((*) :num->num->num) (x :num)) (y :num)))
                  (n :num)))))
              (((IMAGE :(num->num)->(num->bool)->num->bool)
                (\(b :num).
                 ((((MOD) :num->num->num)
                   ((((*) :num->num->num) (a :num)) (b :num)))
                  (n :num))))
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(b :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     ((((/\) :bool->bool->bool)
                       ((((<) :num->num->bool)
                         ((NUMERAL :num->num) (_0 :num))) (b :num)))
                      ((((/\) :bool->bool->bool)
                        ((((<) :num->num->bool) (b :num)) (n :num)))
                       ((num_coprime :num#num->bool)
                        ((((,) :num->num->num#num) (b :num)) (n :num))))))
                    (b :num))))))))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
           ((((ITSET :(num->num->num)->(num->bool)->num->num)
              (\(x :num).
               (\(y :num).
                ((((MOD) :num->num->num)
                  ((((*) :num->num->num) (x :num)) (y :num))) (n :num)))))
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(b :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((/\) :bool->bool->bool)
                     ((((<) :num->num->bool)
                       ((NUMERAL :num->num) (_0 :num))) (b :num)))
                    ((((/\) :bool->bool->bool)
                      ((((<) :num->num->bool) (b :num)) (n :num)))
                     ((num_coprime :num#num->bool)
                      ((((,) :num->num->num#num) (b :num)) (n :num))))))
                  (b :num)))))))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
         (((((==) :num->num->(num->num->bool)->bool)
            ((((EXP) :num->num->num) (a :num))
             ((phi :num->num) (n :num))))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          ((num_mod :num->num->num->bool) (n :num)))) [182] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "FINITE {b | 0 < b /\\ b < n /\\ coprime (b,n)} /\\\n                !b. b IN {b | 0 < b /\\ b < n /\\ coprime (b,n)} ==> b < n")
  ASSUME_TAC),6,10,12,166,167;
        ((((==>) :bool->bool->bool)
          ((((=) :(num->num)->(num->num)->bool)
            (((ITSET :(num->num->num)->(num->bool)->num->num)
              (\(x :num).
               (\(y :num).
                ((((MOD) :num->num->num)
                  ((((*) :num->num->num) (x :num)) (y :num))) (n :num)))))
             (((IMAGE :(num->num)->(num->bool)->num->bool)
               (\(b :num).
                ((((MOD) :num->num->num)
                  ((((*) :num->num->num) (a :num)) (b :num))) (n :num))))
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(b :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((((/\) :bool->bool->bool)
                      ((((<) :num->num->bool)
                        ((NUMERAL :num->num) (_0 :num))) (b :num)))
                     ((((/\) :bool->bool->bool)
                       ((((<) :num->num->bool) (b :num)) (n :num)))
                      ((num_coprime :num#num->bool)
                       ((((,) :num->num->num#num) (b :num)) (n :num))))))
                   (b :num)))))))))
           (((ITSET :(num->num->num)->(num->bool)->num->num)
             (\(x :num).
              (\(y :num).
               ((((MOD) :num->num->num)
                 ((((*) :num->num->num) (x :num)) (y :num))) (n :num)))))
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(b :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((((/\) :bool->bool->bool)
                    ((((<) :num->num->bool)
                      ((NUMERAL :num->num) (_0 :num))) (b :num)))
                   ((((/\) :bool->bool->bool)
                     ((((<) :num->num->bool) (b :num)) (n :num)))
                    ((num_coprime :num#num->bool)
                     ((((,) :num->num->num#num) (b :num)) (n :num))))))
                 (b :num)))))))))
         (((((==) :num->num->(num->num->bool)->bool)
            ((((EXP) :num->num->num) (a :num))
             ((phi :num->num) (n :num))))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          ((num_mod :num->num->num->bool) (n :num)))) [183]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (C AP_THM (parse_term "1")))),6,10,12,182;
        ((((==>) :bool->bool->bool)
          ((((=) :(num->bool)->(num->bool)->bool)
            (((IMAGE :(num->num)->(num->bool)->num->bool)
              (\(b :num).
               ((((MOD) :num->num->num)
                 ((((*) :num->num->num) (a :num)) (b :num))) (n :num))))
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(b :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((/\) :bool->bool->bool)
                     ((((<) :num->num->bool)
                       ((NUMERAL :num->num) (_0 :num))) (b :num)))
                    ((((/\) :bool->bool->bool)
                      ((((<) :num->num->bool) (b :num)) (n :num)))
                     ((num_coprime :num#num->bool)
                      ((((,) :num->num->num#num) (b :num)) (n :num))))))
                  (b :num))))))))
           ((GSPEC :(num->bool)->num->bool)
            (\(v :num).
             (((?) :(num->bool)->bool)
              (\(b :num).
               ((((SETSPEC :num->bool->num->bool) (v :num))
                 ((((/\) :bool->bool->bool)
                   ((((<) :num->num->bool)
                     ((NUMERAL :num->num) (_0 :num))) (b :num)))
                  ((((/\) :bool->bool->bool)
                    ((((<) :num->num->bool) (b :num)) (n :num)))
                   ((num_coprime :num#num->bool)
                    ((((,) :num->num->num#num) (b :num)) (n :num))))))
                (b :num))))))))
         (((((==) :num->num->(num->num->bool)->bool)
            ((((EXP) :num->num->num) (a :num))
             ((phi :num->num) (n :num))))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          ((num_mod :num->num->num->bool) (n :num)))) [184]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (AP_TERM (parse_term "ITSET (\\x y. (x * y) MOD n)")))),6,10,12,183;
        {(c:num) | ?(b:num).
                       0 < (b:num) /\
                       (b:num) < (n:num) /\
                       (num_coprime:num#num->bool) ((b:num),(n:num)) /\
                       (c:num) = ((a:num) * (b:num)) MOD (n:num)} =
        {(b:num) | 0 < (b:num) /\
                   (b:num) < (n:num) /\
                   (num_coprime:num#num->bool) ((b:num),(n:num))}
        ==> ((a:num) EXP (phi:num->num) (n:num) == 1)
            ((num_mod:num->num->num->bool) (n:num)) [185] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "{c | ?b. 0 < b /\\ b < n /\\ coprime (b,n) /\\ (c = (a * b) MOD n)} =\n    IMAGE (\\b. (a * b) MOD n) {b | 0 < b /\\ b < n /\\ coprime (b,n)}")
  SUBST1_TAC),6,10,12,160,184;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "{ c | ?b. 0 < b /\\ b < n /\\ coprime(b,n) /\\ (c = (a * b) MOD n) } =\n    { b | 0 < b /\\ b < n /\\ coprime(b,n) }")
  MP_TAC),6,10,12,159,185;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [CONG_MOD_1]),6,10,11;
    (num_coprime:num#num->bool) ((a:num),(n:num))
    ==> ((a:num) EXP (phi:num->num) (n:num) == 1)
        ((num_mod:num->num->num->bool) (n:num)) [186]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n = 1")),6,7,9;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [COPRIME_0; PHI_0; CONG_MOD_0]),6,186;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),2,5;
|miz}));;

let FERMAT_LITTLE_PRIME = Miz3_inline.prove
 (`!p a. prime p ==> (a EXP p == a) (mod p)`,
  ("@binding:Library/pratt.ml:494:4:FERMAT_LITTLE_PRIME:0", {miz|!(p:num) (a:num).
    (prime:num->bool) (p:num)
    ==> ((a:num) EXP (p:num) == (a:num))
        ((num_mod:num->num->num->bool) (p:num)) [1]
proof
  !(a:num) (p:num).
      (prime:num->bool) (p:num)
      ==> ((a:num) EXP (p:num) == (a:num))
          ((num_mod:num->num->num->bool) (p:num)) [2]
  proof
    let a p be num;
    assume (prime:num->bool) (p:num) [3];
    (a:num) = 1
    ==> ((a:num) EXP (p:num) == (a:num))
        ((num_mod:num->num->num->bool) (p:num)) [4]
    proof
      assume (a:num) = 1 [5];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [EXP_ONE; CONG_REFL]),3,5;
    (num_divides:num->num->bool) (p:num) (a:num)
    ==> ((a:num) EXP (p:num) == (a:num))
        ((num_mod:num->num->num->bool) (p:num)) [6]
    proof
      assume (num_divides:num->num->bool) (p:num) (a:num) [7];
      (num_divides:num->num->bool) (p:num) ((a:num) EXP (p:num)) [8]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [DIVIDES_EXP; DIVIDES_EXP2; PRIME_0]),3,7;
      ((a:num) EXP (p:num) == 0)
      ((num_mod:num->num->num->bool) (p:num)) /\
      ((a:num) == 0) ((num_mod:num->num->num->bool) (p:num)) [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [CONG_0]),3,7,8;
      ((a:num) EXP (p:num) == 0)
      ((num_mod:num->num->num->bool) (p:num)) /\
      (0 == (a:num)) ((num_mod:num->num->num->bool) (p:num)) [10]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [CONG_SYM]),3,7,9;
      ?(y:num).
          ((a:num) EXP (p:num) == (y:num))
          ((num_mod:num->num->num->bool) (p:num)) /\
          ((y:num) == (a:num)) ((num_mod:num->num->num->bool) (p:num)) [11]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "0")),3,7,10;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC CONG_TRANS),3,7,11;
    (num_coprime:num#num->bool) ((a:num),(p:num))
    ==> ((a:num) EXP (p:num) == (a:num))
        ((num_mod:num->num->num->bool) (p:num)) [12]
    proof
      assume (num_coprime:num#num->bool) ((a:num),(p:num)) [13];
      !(q1:num) (q2:num).
          (a:num) EXP ((p:num) - 1) + (p:num) * (q1:num) =
          1 + (p:num) * (q2:num)
          ==> (?(q1:num) (q2:num).
                   (a:num) EXP (p:num) + (p:num) * (q1:num) =
                   (a:num) + (p:num) * (q2:num)) [14]
      proof
        let q1 q2 be num;
        (a:num) EXP (SUC:num->num) ((p:num) - 1) +
        (p:num) * (q1:num) * (a:num) =
        (a:num) + (p:num) * (q2:num) * (a:num)
        ==> (?(q1:num) (q2:num).
                 (a:num) EXP (p:num) + (p:num) * (q1:num) =
                 (a:num) + (p:num) * (q2:num)) [15]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC
  [ARITH_RULE (parse_term "~(p = 0) ==> (SUC(p - 1) = p)"); PRIME_0]),3,13;
        (a:num) EXP (SUC:num->num) ((p:num) - 1) +
        ((p:num) * (q1:num)) * (a:num) =
        1 * (a:num) + ((p:num) * (q2:num)) * (a:num)
        ==> (?(q1:num) (q2:num).
                 (a:num) EXP (p:num) + (p:num) * (q1:num) =
                 (a:num) + (p:num) * (q2:num)) [16]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [MULT_CLAUSES; GSYM MULT_ASSOC]),3,13,15;
        (a:num) EXP (SUC:num->num) ((p:num) - 1) +
        (a:num) * (p:num) * (q1:num) =
        (a:num) * 1 + (a:num) * (p:num) * (q2:num)
        ==> (?(q1:num) (q2:num).
                 (a:num) EXP (p:num) + (p:num) * (q1:num) =
                 (a:num) + (p:num) * (q2:num)) [17]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [MULT_SYM]),3,13,16;
        (a:num) * ((a:num) EXP ((p:num) - 1) + (p:num) * (q1:num)) =
        (a:num) * (1 + (p:num) * (q2:num))
        ==> (?(q1:num) (q2:num).
                 (a:num) EXP (p:num) + (p:num) * (q1:num) =
                 (a:num) + (p:num) * (q2:num)) [18]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LEFT_ADD_DISTRIB; GSYM (CONJUNCT2 EXP)]),3,13,17;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (AP_TERM (parse_term "( * ) a")))),3,13,18;
      (?(q1:num) (q2:num).
           (a:num) EXP ((p:num) - 1) + (p:num) * (q1:num) =
           1 + (p:num) * (q2:num))
      ==> (?(q1:num) (q2:num).
               (a:num) EXP (p:num) + (p:num) * (q1:num) =
               (a:num) + (p:num) * (q2:num)) [19] by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "q1:num")
     (X_CHOOSE_THEN (parse_term "q2:num") MP_TAC))),3,13,14;
      ((a:num) EXP ((p:num) - 1) == 1)
      ((num_mod:num->num->num->bool) (p:num))
      ==> ((a:num) EXP (p:num) == (a:num))
          ((num_mod:num->num->num->bool) (p:num)) [20]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [cong; nat_mod]),3,13,19;
      ((a:num) EXP (phi:num->num) (p:num) == 1)
      ((num_mod:num->num->num->bool) (p:num))
      ==> ((a:num) EXP (p:num) == (a:num))
          ((num_mod:num->num->num->bool) (p:num)) [21]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [snd (EQ_IMP_RULE (SPEC_ALL PHI_PRIME_EQ))]),3,13,20;
      ((a:num) EXP (p:num) == (a:num))
      ((num_mod:num->num->num->bool) (p:num)) [22]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP FERMAT_LITTLE))),3,13,21;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),3,13,22;
    (a:num) = 1 \/
    (num_divides:num->num->bool) (p:num) (a:num) \/
    (num_coprime:num#num->bool) ((a:num),(p:num))
    ==> ((a:num) EXP (p:num) == (a:num))
        ((num_mod:num->num->num->bool) (p:num)) [23]
      by MIZ3_HOL_BRANCHES [""] 3 (STRIP_TAC),3,4,6,12;
    (a:num) = 1 \/
    (num_divides:num->num->bool) (p:num) (a:num) \/
    (num_coprime:num#num->bool) ((p:num),(a:num))
    ==> ((a:num) EXP (p:num) == (a:num))
        ((num_mod:num->num->num->bool) (p:num)) [24]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [COPRIME_SYM]),3,23;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "a:num"))) (MATCH_MP PRIME_COPRIME))),3,24;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Lucas's theorem.                                                          *)
(* ------------------------------------------------------------------------- *)

let LUCAS_COPRIME_LEMMA = Miz3_inline.prove
 (`!m n a. ~(m = 0) /\ (a EXP m == 1) (mod n) ==> coprime(a,n)`,
  ("@binding:Library/pratt.ml:518:4:LUCAS_COPRIME_LEMMA:0", {miz|!(m:num) (n:num) (a:num).
    ~((m:num) = 0) /\
    ((a:num) EXP (m:num) == 1) ((num_mod:num->num->num->bool) (n:num))
    ==> (num_coprime:num#num->bool) ((a:num),(n:num)) [1]
proof
  !(m:num) (a:num) (n:num).
      ~((m:num) = 0) /\
      ((a:num) EXP (m:num) == 1)
      ((num_mod:num->num->num->bool) (n:num))
      ==> (num_coprime:num#num->bool) ((a:num),(n:num)) [2]
  proof
    let m a n be num;
    (n:num) = 0
    ==> ~((m:num) = 0) /\
        ((a:num) EXP (m:num) == 1)
        ((num_mod:num->num->num->bool) (n:num))
    ==> (num_coprime:num#num->bool) ((a:num),(n:num)) [3]
    proof
      assume (n:num) = 0 [4];
      (m:num) = 0
      ==> ~((m:num) = 0) /\ ((a:num) = 1 \/ (m:num) = 0)
      ==> (num_coprime:num#num->bool) ((a:num),0) [5]
      proof
        assume (m:num) = 0 [6];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,6;
      ~((m:num) = 0)
      ==> ~((m:num) = 0) /\ ((a:num) = 1 \/ (m:num) = 0)
      ==> (num_coprime:num#num->bool) ((a:num),0) [7]
      proof
        assume ~((m:num) = 0) [8];
        (a:num) = 1 ==> (num_coprime:num#num->bool) (0,(a:num)) [9]
          by MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC [COPRIME_1]),4,8;
        (a:num) = 1 ==> (num_coprime:num#num->bool) ((a:num),0) [10]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [COPRIME_SYM]),4,8,9;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,8,10;
      ~((m:num) = 0) /\ ((a:num) = 1 \/ (m:num) = 0)
      ==> (num_coprime:num#num->bool) ((a:num),0) [11]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "m = 0")),4,5,7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [CONG_MOD_0; EXP_EQ_1]),4,11;
    ~((n:num) = 0)
    ==> ~((m:num) = 0) /\
        ((a:num) EXP (m:num) == 1)
        ((num_mod:num->num->num->bool) (n:num))
    ==> (num_coprime:num#num->bool) ((a:num),(n:num)) [12]
    proof
      assume ~((n:num) = 0) [13];
      (n:num) = 1
      ==> ~((m:num) = 0) /\
          ((a:num) EXP (m:num) == 1)
          ((num_mod:num->num->num->bool) (n:num))
      ==> (num_coprime:num#num->bool) ((a:num),(n:num)) [14]
      proof
        assume (n:num) = 1 [15];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [COPRIME_1]),13,15;
      ~((n:num) = 1)
      ==> ~((m:num) = 0) /\
          ((a:num) EXP (m:num) == 1)
          ((num_mod:num->num->num->bool) (n:num))
      ==> (num_coprime:num#num->bool) ((a:num),(n:num)) [16]
      proof
        assume ~((n:num) = 1) [17];
        ((a:num) EXP (m:num) == 1)
        ((num_mod:num->num->num->bool) (n:num))
        ==> ~((m:num) = 0)
        ==> (num_coprime:num#num->bool) ((a:num),(n:num)) [18]
        proof
          assume ((a:num) EXP (m:num) == 1)
                 ((num_mod:num->num->num->bool) (n:num)) [19];
          assume ~((m:num) = 0) [20];
          !(d:num).
              (num_divides:num->num->bool) (d:num) (a:num) /\
              (num_divides:num->num->bool) (d:num) (n:num)
              ==> (d:num) = 1 [21]
          proof
            let d be num;
            (num_divides:num->num->bool) (d:num) (n:num)
            ==> (num_divides:num->num->bool) (d:num) (a:num)
            ==> (d:num) = 1 [22]
            proof
              assume (num_divides:num->num->bool) (d:num) (n:num) [23];
              assume (num_divides:num->num->bool) (d:num) (a:num) [24];
              ~((n:num) = 1) ==> ~((n:num) = 0) ==> 1 < (n:num) [25]
                by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),20,24,23;
              1 < (n:num) [26]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC [parse_term "~(n = 0)"; parse_term "~(n = 1)"]),13,17,20,24,23,25;
              1 = 0 * (n:num) + 1 /\ 1 < (n:num) [27]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES]),13,17,20,24,23,26;
              ?(q:num). 1 = (q:num) * (n:num) + 1 /\ 1 < (n:num) [28]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "0")),13,17,20,24,23,27;
              1 MOD (n:num) = 1 [29]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MOD_UNIQ),13,17,20,24,23,28;
              (a:num) EXP (m:num) MOD (n:num) = 1 ==> (d:num) = 1 [30]
              proof
                assume (a:num) EXP (m:num) MOD (n:num) = 1 [31];
                ~((m:num) = 0)
                ==> (m:num) = (SUC:num->num) ((m:num) - 1) [32]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ARITH_TAC),13,17,24,23,31;
                (m:num) = (SUC:num->num) ((m:num) - 1) [33]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(m = 0)")),13,17,20,24,23,31,32;
                (num_divides:num->num->bool) (d:num)
                ((a:num) EXP (SUC:num->num) ((m:num) - 1)) [34]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [EXP; DIVIDES_RMUL]),13,17,20,24,23,31;
                (num_divides:num->num->bool) (d:num)
                ((a:num) EXP (m:num)) [35]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "m = SUC(m - 1)") SUBST1_TAC),13,17,20,24,23,31,33,34;
                (num_divides:num->num->bool) (d:num)
                ((a:num) EXP (m:num) DIV (n:num) * (n:num)) /\
                (num_divides:num->num->bool) (d:num)
                ((a:num) EXP (m:num) DIV (n:num) * (n:num) +
                 (a:num) EXP (m:num) MOD (n:num)) [36]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM DIVISION; DIVIDES_LMUL]),13,17,20,24,23,31,35;
                ?(a':num).
                    (num_divides:num->num->bool) (d:num) (a':num) /\
                    (num_divides:num->num->bool) (d:num)
                    ((a':num) + (a:num) EXP (m:num) MOD (n:num)) [37]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "a EXP m DIV n * n")),13,17,20,24,23,31,36;
                (num_divides:num->num->bool) (d:num)
                ((a:num) EXP (m:num) MOD (n:num)) [38]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_ADD_REVR),13,17,20,24,23,31,37;
                (num_divides:num->num->bool) (d:num)
                ((a:num) EXP (m:num) MOD (n:num))
                ==> (d:num) = 1 [39]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [DIVIDES_ONE]),13,17,20,24,23,31;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "d divides (a EXP m) MOD n") MP_TAC),13,17,20,24,23,31,38,39;
              (a:num) EXP (m:num) MOD (n:num) = 1 MOD (n:num)
              ==> (d:num) = 1 [40]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "1 MOD n = 1") SUBST1_TAC),13,17,20,24,23,29,30;
              ((a:num) EXP (m:num) == 1)
              ((num_mod:num->num->num->bool) (n:num))
              ==> (d:num) = 1 [41]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CONG]),13,17,20,24,23,40;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(a EXP m == 1) (mod n)")),13,17,20,19,24,23,41;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),13,17,20,19,22;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [coprime]),13,17,20,19,21;
        ~((m:num) = 0) /\
        ((a:num) EXP (m:num) == 1)
        ((num_mod:num->num->num->bool) (n:num))
        ==> (num_coprime:num#num->bool) ((a:num),(n:num)) [42]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT STRIP_TAC),13,17,18;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [COPRIME_1]),13,17,42;
      ~((m:num) = 0) /\
      ((a:num) EXP (m:num) == 1)
      ((num_mod:num->num->num->bool) (n:num))
      ==> (num_coprime:num#num->bool) ((a:num),(n:num)) [43]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n = 1")),13,14,16;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),13,43;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),3,12;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let LUCAS_WEAK = Miz3_inline.prove
 (`!a n. 2 <= n /\
         (a EXP (n - 1) == 1) (mod n) /\
         (!m. 0 < m /\ m < n - 1 ==> ~(a EXP m == 1) (mod n))
         ==> prime(n)`,
  ("@binding:Library/pratt.ml:545:4:LUCAS_WEAK:0", {miz|!(a:num) (n:num).
    2 <= (n:num) /\
    ((a:num) EXP ((n:num) - 1) == 1)
    ((num_mod:num->num->num->bool) (n:num)) /\
    (!(m:num).
         0 < (m:num) /\ (m:num) < (n:num) - 1
         ==> ~((a:num) EXP (m:num) == 1)
              ((num_mod:num->num->num->bool) (n:num)))
    ==> (prime:num->bool) (n:num) [1]
proof
  !(a:num) (n:num).
      (!(m:num).
           0 < (m:num) /\ (m:num) < (n:num) - 1
           ==> ~((a:num) EXP (m:num) == 1)
                ((num_mod:num->num->num->bool) (n:num)))
      ==> ((a:num) EXP ((n:num) - 1) == 1)
          ((num_mod:num->num->num->bool) (n:num))
      ==> 2 <= (n:num)
      ==> (prime:num->bool) (n:num) [2]
  proof
    let a n be num;
    assume !(m:num).
               0 < (m:num) /\ (m:num) < (n:num) - 1
               ==> ~((a:num) EXP (m:num) == 1)
                    ((num_mod:num->num->num->bool) (n:num)) [3];
    assume ((a:num) EXP ((n:num) - 1) == 1)
           ((num_mod:num->num->num->bool) (n:num)) [4];
    assume 2 <= (n:num) [5];
    ~((n:num) - 1 = 0) /\
    ((a:num) EXP ((n:num) - 1) == 1)
    ((num_mod:num->num->num->bool) (n:num)) [6]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [ARITH_RULE (parse_term "2 <= n ==> ~(n - 1 = 0)")]),5,4;
    ?(m:num).
        ~((m:num) = 0) /\
        ((a:num) EXP (m:num) == 1)
        ((num_mod:num->num->num->bool) (n:num)) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "n - 1")),5,4,6;
    (num_coprime:num#num->bool) ((a:num),(n:num)) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC LUCAS_COPRIME_LEMMA),5,4,7;
    0 < (phi:num->num) (n:num) [9]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [PHI_LOWERBOUND_1; ARITH_RULE (parse_term "1 <= n ==> 0 < n")]),5,4;
    ~(0 < (phi:num->num) (n:num) /\
      (phi:num->num) (n:num) < (n:num) - 1)
    ==> ~((phi:num->num) (n:num) < (n:num) - 1) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "a ==> ~(a /\\ b) ==> ~b"))),5,4,9;
    ~(0 < (phi:num->num) (n:num) /\
      (phi:num->num) (n:num) < (n:num) - 1)
    ==> (n:num) - 1 <= (phi:num->num) (n:num) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM NOT_LT]),5,4,10;
    (0 < (phi:num->num) (n:num) /\ (phi:num->num) (n:num) < (n:num) - 1
     ==> ~((a:num) EXP (phi:num->num) (n:num) == 1)
          ((num_mod:num->num->num->bool) (n:num)))
    ==> (n:num) - 1 <= (phi:num->num) (n:num) [12] by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "coprime(a,n)")
  (fun th -> SIMP_TAC [FERMAT_LITTLE; th])),5,4,8,11;
    (n:num) - 1 <= (phi:num->num) (n:num) [13]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "phi n")))),5,4,3,12;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC
  [GSYM PHI_PRIME_EQ;
  PHI_LIMIT_STRONG;
  GSYM LE_ANTISYM;
  ARITH_RULE (parse_term "2 <= n ==> ~(n = 0) /\\ ~(n = 1)")]),5,4,3,13;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let LUCAS = Miz3_inline.prove
 (`!a n. 2 <= n /\
         (a EXP (n - 1) == 1) (mod n) /\
         (!p. prime(p) /\ p divides (n - 1)
              ==> ~(a EXP ((n - 1) DIV p) == 1) (mod n))
         ==> prime(n)`,
  ("@binding:Library/pratt.ml:561:4:LUCAS:0", {miz|!(a:num) (n:num).
    2 <= (n:num) /\
    ((a:num) EXP ((n:num) - 1) == 1)
    ((num_mod:num->num->num->bool) (n:num)) /\
    (!(p:num).
         (prime:num->bool) (p:num) /\
         (num_divides:num->num->bool) (p:num) ((n:num) - 1)
         ==> ~((a:num) EXP (((n:num) - 1) DIV (p:num)) == 1)
              ((num_mod:num->num->num->bool) (n:num)))
    ==> (prime:num->bool) (n:num) [1]
proof
  !(a:num) (n:num).
      (!(p:num).
           (prime:num->bool) (p:num) /\
           (num_divides:num->num->bool) (p:num) ((n:num) - 1)
           ==> ~((a:num) EXP (((n:num) - 1) DIV (p:num)) == 1)
                ((num_mod:num->num->num->bool) (n:num)))
      ==> ((a:num) EXP ((n:num) - 1) == 1)
          ((num_mod:num->num->num->bool) (n:num))
      ==> 2 <= (n:num)
      ==> (prime:num->bool) (n:num) [2]
  proof
    let a n be num;
    assume !(p:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) ((n:num) - 1)
               ==> ~((a:num) EXP (((n:num) - 1) DIV (p:num)) == 1)
                    ((num_mod:num->num->num->bool) (n:num)) [3];
    assume ((a:num) EXP ((n:num) - 1) == 1)
           ((num_mod:num->num->num->bool) (n:num)) [4];
    assume 2 <= (n:num) [5];
    ~((n:num) = 0) ==> (prime:num->bool) (n:num) [6]
    proof
      assume ~((n:num) = 0) [7];
      !(m:num).
          (!(m':num).
               (m':num) < (m:num)
               ==> ~((0 < (m':num) /\ (m':num) < (n:num) - 1) /\
                     ((a:num) EXP (m':num) == 1)
                     ((num_mod:num->num->num->bool) (n:num))))
          ==> ((a:num) EXP (m:num) == 1)
              ((num_mod:num->num->num->bool) (n:num))
          ==> (m:num) < (n:num) - 1
          ==> 0 < (m:num)
          ==> (F:bool) [8]
      proof
        let m be num;
        assume !(m':num).
                   (m':num) < (m:num)
                   ==> ~((0 < (m':num) /\ (m':num) < (n:num) - 1) /\
                         ((a:num) EXP (m':num) == 1)
                         ((num_mod:num->num->num->bool) (n:num))) [9];
        assume ((a:num) EXP (m:num) == 1)
               ((num_mod:num->num->num->bool) (n:num)) [10];
        assume (m:num) < (n:num) - 1 [11];
        assume 0 < (m:num) [12];
        ~((m:num) = 0) ==> (F:bool) [13]
        proof
          assume ~((m:num) = 0) [14];
          0 < ((n:num) - 1) MOD (m:num) ==> (F:bool) [15]
          proof
            assume 0 < ((n:num) - 1) MOD (m:num) [16];
            ((n:num) - 1) MOD (m:num) < (m:num) /\
            (m:num) < (n:num) - 1 [17]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [DIVISION]),5,4,3,7,12,11,10,14,16;
            ?(n':num).
                ((n:num) - 1) MOD (m:num) < (n':num) /\
                (n':num) < (n:num) - 1 [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "m:num")),5,4,3,7,12,11,10,14,16,17;
            ((n:num) - 1) MOD (m:num) < (n:num) - 1 [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LT_TRANS),5,4,3,7,12,11,10,14,16,18;
            ~((m:num) = 0) /\
            ((a:num) EXP (m:num) == 1)
            ((num_mod:num->num->num->bool) (n:num)) [20]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),5,4,3,7,12,11,10,14,16;
            ?(m:num).
                ~((m:num) = 0) /\
                ((a:num) EXP (m:num) == 1)
                ((num_mod:num->num->num->bool) (n:num)) [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "m:num")),5,4,3,7,12,11,10,14,16,20;
            (num_coprime:num#num->bool) ((a:num),(n:num)) [22]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LUCAS_COPRIME_LEMMA),5,4,3,7,12,11,10,14,16,21;
            (num_coprime:num#num->bool) ((n:num),(a:num)) [23]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COPRIME_SYM]),5,4,3,7,12,11,10,14,16,22;
            (num_coprime:num#num->bool)
            ((n:num),(a:num) EXP (((n:num) - 1) DIV (m:num) * (m:num))) [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COPRIME_EXP),5,4,3,7,12,11,10,14,16,23;
            (num_coprime:num#num->bool)
            ((a:num) EXP (((n:num) - 1) DIV (m:num) * (m:num)),(n:num)) [25]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COPRIME_SYM]),5,4,3,7,12,11,10,14,16,24;
            (a:num) EXP ((n:num) - 1) MOD (n:num) = 1 MOD (n:num)
            ==> (a:num) EXP (m:num) MOD (n:num) = 1 MOD (n:num)
            ==> 1 MOD (n:num) =
                (a:num) EXP (m:num) EXP (((n:num) - 1) DIV (m:num)) MOD
                (n:num) [26]
            proof
              assume (a:num) EXP ((n:num) - 1) MOD (n:num) =
                     1 MOD (n:num) [27];
              assume (a:num) EXP (m:num) MOD (n:num) = 1 MOD (n:num) [28];
              1 MOD (n:num) =
              1 EXP (((n:num) - 1) DIV (m:num)) MOD (n:num) [29]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [EXP_ONE]),5,3,7,12,11,14,16,28,27;
              1 MOD (n:num) =
              (1 MOD (n:num)) EXP (((n:num) - 1) DIV (m:num)) MOD
              (n:num) [30]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [MOD_EXP_MOD]),5,3,7,12,11,14,16,28,27,29;
              1 MOD (n:num) =
              ((a:num) EXP (m:num) MOD (n:num)) EXP
              (((n:num) - 1) DIV (m:num)) MOD
              (n:num) [31]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,3,7,12,11,14,16,28,27,30;
              ((a:num) EXP (m:num) MOD (n:num)) EXP
              (((n:num) - 1) DIV (m:num)) MOD
              (n:num) =
              (a:num) EXP (m:num) EXP (((n:num) - 1) DIV (m:num)) MOD
              (n:num) [32]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [MOD_EXP_MOD]),5,3,7,12,11,14,16,28,27;
              1 MOD (n:num) =
              ((a:num) EXP (m:num) MOD (n:num)) EXP
              (((n:num) - 1) DIV (m:num)) MOD
              (n:num) /\
              ((a:num) EXP (m:num) MOD (n:num)) EXP
              (((n:num) - 1) DIV (m:num)) MOD
              (n:num) =
              (a:num) EXP (m:num) EXP (((n:num) - 1) DIV (m:num)) MOD
              (n:num) [33]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,3,7,12,11,14,16,28,27,31,32;
              ?(y:num).
                  1 MOD (n:num) = (y:num) /\
                  (y:num) =
                  (a:num) EXP (m:num) EXP (((n:num) - 1) DIV (m:num)) MOD
                  (n:num) [34]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "((a EXP m) MOD n) EXP ((n - 1) DIV m) MOD n")),5,3,7,12,11,14,16,28,27,33;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_TRANS),5,3,7,12,11,14,16,28,27,34;
            (a:num) EXP (m:num) MOD (n:num) = 1 MOD (n:num)
            ==> (a:num) EXP ((n:num) - 1) MOD (n:num) = 1 MOD (n:num)
            ==> 1 MOD (n:num) =
                (a:num) EXP (m:num) EXP (((n:num) - 1) DIV (m:num)) MOD
                (n:num) [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT DISCH_TAC),5,3,7,12,11,14,16,26;
            ((a:num) EXP (m:num) == 1)
            ((num_mod:num->num->num->bool) (n:num))
            ==> ((a:num) EXP ((n:num) - 1) == 1)
                ((num_mod:num->num->num->bool) (n:num))
            ==> ((a:num) EXP ((n:num) - 1) ==
                 (a:num) EXP (m:num) EXP (((n:num) - 1) DIV (m:num)))
                ((num_mod:num->num->num->bool) (n:num)) [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CONG]),5,3,7,12,11,14,16,35;
            ((a:num) EXP ((n:num) - 1) == 1)
            ((num_mod:num->num->num->bool) (n:num))
            ==> ((a:num) EXP ((n:num) - 1) ==
                 (a:num) EXP (m:num) EXP (((n:num) - 1) DIV (m:num)))
                ((num_mod:num->num->num->bool) (n:num)) [37]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(a EXP m == 1) (mod n)")),5,3,7,12,11,10,14,16,36;
            ((a:num) EXP ((n:num) - 1) ==
             (a:num) EXP (m:num) EXP (((n:num) - 1) DIV (m:num)))
            ((num_mod:num->num->num->bool) (n:num)) [38]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(a EXP (n - 1) == 1) (mod n)")),5,4,3,7,12,11,10,14,16,37;
            ((a:num) EXP ((n:num) - 1) ==
             (a:num) EXP ((m:num) * ((n:num) - 1) DIV (m:num)))
            ((num_mod:num->num->num->bool) (n:num)) [39]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM EXP_EXP]),5,4,3,7,12,11,10,14,16,38;
            ((a:num) EXP ((n:num) - 1) ==
             (a:num) EXP (((n:num) - 1) DIV (m:num) * (m:num)))
            ((num_mod:num->num->num->bool) (n:num)) [40]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [MULT_SYM]),5,4,3,7,12,11,10,14,16,39;
            ((a:num) EXP ((n:num) - 1) ==
             (a:num) EXP (((n:num) - 1) DIV (m:num) * (m:num)) * 1)
            ((num_mod:num->num->num->bool) (n:num)) [41]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MULT_CLAUSES]),5,4,3,7,12,11,10,14,16,40;
            ((a:num) EXP
             (((n:num) - 1) DIV (m:num) * (m:num) +
              ((n:num) - 1) MOD (m:num)) ==
             (a:num) EXP (((n:num) - 1) DIV (m:num) * (m:num)) * 1)
            ((num_mod:num->num->num->bool) (n:num)) [42]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM DIVISION]),5,4,3,7,12,11,10,14,16,41;
            ((a:num) EXP (((n:num) - 1) DIV (m:num) * (m:num)) *
             (a:num) EXP (((n:num) - 1) MOD (m:num)) ==
             (a:num) EXP (((n:num) - 1) DIV (m:num) * (m:num)) * 1)
            ((num_mod:num->num->num->bool) (n:num)) [43]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM EXP_ADD]),5,4,3,7,12,11,10,14,16,42;
            (num_coprime:num#num->bool)
            ((a:num) EXP (((n:num) - 1) DIV (m:num) * (m:num)),(n:num)) /\
            ((a:num) EXP (((n:num) - 1) DIV (m:num) * (m:num)) *
             (a:num) EXP (((n:num) - 1) MOD (m:num)) ==
             (a:num) EXP (((n:num) - 1) DIV (m:num) * (m:num)) * 1)
            ((num_mod:num->num->num->bool) (n:num)) [44]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,7,12,11,10,14,16,25,43;
            ?(a':num).
                (num_coprime:num#num->bool) ((a':num),(n:num)) /\
                ((a':num) * (a:num) EXP (((n:num) - 1) MOD (m:num)) ==
                 (a':num) * 1)
                ((num_mod:num->num->num->bool) (n:num)) [45]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "a EXP ((n - 1) DIV m * m)")),5,4,3,7,12,11,10,14,16,44;
            ((a:num) EXP (((n:num) - 1) MOD (m:num)) == 1)
            ((num_mod:num->num->num->bool) (n:num)) [46]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONG_MULT_LCANCEL),5,4,3,7,12,11,10,14,16,45;
            ((n:num) - 1) MOD (m:num) < (n:num) - 1 /\
            ((a:num) EXP (((n:num) - 1) MOD (m:num)) == 1)
            ((num_mod:num->num->num->bool) (n:num)) [47]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,7,12,11,10,14,16,19,46;
            (((n:num) - 1) MOD (m:num) < (m:num)
             ==> ~((0 < ((n:num) - 1) MOD (m:num) /\
                    ((n:num) - 1) MOD (m:num) < (n:num) - 1) /\
                   ((a:num) EXP (((n:num) - 1) MOD (m:num)) == 1)
                   ((num_mod:num->num->num->bool) (n:num))))
            ==> (F:bool) [48]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [DIVISION]),5,4,3,7,12,11,10,14,16,47;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "(n - 1) MOD m")))),5,4,3,7,12,11,10,9,14,16,48;
          ~(0 < ((n:num) - 1) MOD (m:num)) [49]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),5,4,3,7,12,11,10,9,14,15;
          ((n:num) - 1) MOD (m:num) = 0 [50]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "~(0 < n) ==> (n = 0)"))),5,4,3,7,12,11,10,9,14,49;
          ?(x:num). (n:num) - 1 = (x:num) * (m:num) [51]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM MOD_EQ_0]),5,4,3,7,12,11,10,9,14,50;
          ?(x:num). (n:num) - 1 = (m:num) * (x:num) [52]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [MULT_SYM]),5,4,3,7,12,11,10,9,14,51;
          (num_divides:num->num->bool) (m:num) ((n:num) - 1) [53]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [divides]),5,4,3,7,12,11,10,9,14,52;
          !(r:num).
              ~((m:num) = 0)
              ==> (!(m':num).
                       (m':num) < (m:num)
                       ==> ~((0 < (m':num) /\
                              (m':num) < (m:num) * (r:num)) /\
                             ((a:num) EXP (m':num) == 1)
                             ((num_mod:num->num->num->bool) (n:num))))
              ==> ((a:num) EXP (m:num) == 1)
                  ((num_mod:num->num->num->bool) (n:num))
              ==> (m:num) < (m:num) * (r:num)
              ==> 0 < (m:num)
              ==> ~((n:num) = 0)
              ==> (!(p:num).
                       (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num)
                       ((m:num) * (r:num))
                       ==> ~((a:num) EXP
                             (((m:num) * (r:num)) DIV (p:num)) ==
                             1)
                            ((num_mod:num->num->num->bool) (n:num)))
              ==> ((a:num) EXP ((m:num) * (r:num)) == 1)
                  ((num_mod:num->num->num->bool) (n:num))
              ==> (F:bool) [54]
          proof
            let r be num;
            assume ~((m:num) = 0) [55];
            assume !(m':num).
                       (m':num) < (m:num)
                       ==> ~((0 < (m':num) /\
                              (m':num) < (m:num) * (r:num)) /\
                             ((a:num) EXP (m':num) == 1)
                             ((num_mod:num->num->num->bool) (n:num))) [56];
            assume ((a:num) EXP (m:num) == 1)
                   ((num_mod:num->num->num->bool) (n:num)) [57];
            assume (m:num) < (m:num) * (r:num) [58];
            assume 0 < (m:num) [59];
            assume ~((n:num) = 0) [60];
            assume !(p:num).
                       (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num)
                       ((m:num) * (r:num))
                       ==> ~((a:num) EXP
                             (((m:num) * (r:num)) DIV (p:num)) ==
                             1)
                            ((num_mod:num->num->num->bool) (n:num)) [61];
            assume ((a:num) EXP ((m:num) * (r:num)) == 1)
                   ((num_mod:num->num->num->bool) (n:num)) [62];
            ~ ~((r:num) = 1) ==> ~((m:num) < (m:num) * (r:num)) [63]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [MULT_CLAUSES; LT_REFL]),5,62,61,60,59,57,56,55;
            (m:num) < (m:num) * (r:num) ==> ~((r:num) = 1) [64]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC CONTRAPOS_CONV),5,62,61,60,59,57,56,55,63;
            ~((r:num) = 1) [65]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "m < m * r")),5,62,61,60,59,58,57,56,55,64;
            !(p:num).
                (prime:num->bool) (p:num) /\
                (num_divides:num->num->bool) (p:num) (r:num)
                ==> (F:bool) [66]
            proof
              let p be num;
              (num_divides:num->num->bool) (p:num) (r:num)
              ==> (prime:num->bool) (p:num)
              ==> (F:bool) [67]
              proof
                assume (num_divides:num->num->bool) (p:num) (r:num) [68];
                assume (prime:num->bool) (p:num) [69];
                (p:num) = 0
                ==> (prime:num->bool) (p:num)
                ==> (m:num) * (r:num) =
                    ((m:num) * (r:num) DIV (p:num)) * (p:num) + 0 /\
                    0 < (p:num) [70]
                proof
                  assume (p:num) = 0 [71];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [PRIME_0]),5,62,60,59,58,57,56,55,68,71;
                ~((p:num) = 0)
                ==> (prime:num->bool) (p:num)
                ==> (m:num) * (r:num) =
                    ((m:num) * (r:num) DIV (p:num)) * (p:num) + 0 /\
                    0 < (p:num) [72]
                proof
                  assume ~((p:num) = 0) [73];
                  (prime:num->bool) (p:num)
                  ==> (m:num) * (r:num) =
                      ((m:num) * (r:num) DIV (p:num)) * (p:num) + 0 [74]
                  proof
                    assume (prime:num->bool) (p:num) [75];
                    !(x:num).
                        (r:num) = (p:num) * (x:num)
                        ==> (r:num) = (r:num) DIV (p:num) * (p:num) [76]
                    proof
                      let x be num;
                      assume (r:num) = (p:num) * (x:num) [77];
                      (p:num) * (x:num) = (x:num) * (p:num) [78]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [MULT_AC]),5,62,60,59,58,57,56,55,73,75,77;
                      (p:num) * (x:num) =
                      ((p:num) * (x:num)) DIV (p:num) * (p:num) [79]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [DIV_MULT]),5,62,60,59,58,57,56,55,73,75,77,78;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,62,60,59,58,57,56,55,73,75,77,79;
                    (?(x:num). (r:num) = (p:num) * (x:num))
                    ==> (r:num) = (r:num) DIV (p:num) * (p:num) [80]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),5,62,60,59,58,57,56,55,73,75,76;
                    (num_divides:num->num->bool) (p:num) (r:num)
                    ==> (r:num) = (r:num) DIV (p:num) * (p:num) [81]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [divides]),5,62,60,59,58,57,56,55,73,75,80;
                    (r:num) = (r:num) DIV (p:num) * (p:num) [82]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "p divides r")),5,62,60,59,58,57,56,55,68,73,75,81;
                    (m:num) * (r:num) =
                    (m:num) * (r:num) DIV (p:num) * (p:num) [83]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),5,62,60,59,58,57,56,55,68,73,75,82;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES; GSYM MULT_ASSOC]),5,62,60,59,58,57,56,55,68,73,75,83;
                  (prime:num->bool) (p:num)
                  ==> (m:num) * (r:num) =
                      ((m:num) * (r:num) DIV (p:num)) * (p:num) + 0 /\
                      0 < (p:num) [84]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "~(p = 0) ==> 0 < p")]),5,62,60,59,58,57,56,55,68,73,74;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [PRIME_0]),5,62,60,59,58,57,56,55,68,73,84;
                (prime:num->bool) (p:num)
                ==> (m:num) * (r:num) =
                    ((m:num) * (r:num) DIV (p:num)) * (p:num) + 0 /\
                    0 < (p:num) [85]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "p = 0")),5,62,60,59,58,57,56,55,68,70,72;
                (m:num) * (r:num) =
                ((m:num) * (r:num) DIV (p:num)) * (p:num) + 0 /\
                0 < (p:num) [86]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "prime p")),5,62,60,59,58,57,56,55,69,68,85;
                ?(r':num).
                    (m:num) * (r:num) =
                    ((m:num) * (r:num) DIV (p:num)) * (p:num) +
                    (r':num) /\
                    (r':num) < (p:num) [87]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "0")),5,62,60,59,58,57,56,55,69,68,86;
                ((m:num) * (r:num)) DIV (p:num) =
                (m:num) * (r:num) DIV (p:num) [88]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIV_UNIQ),5,62,60,59,58,57,56,55,69,68,87;
                (a:num) EXP (m:num) EXP ((r:num) DIV (p:num)) MOD
                (n:num) =
                1 EXP ((r:num) DIV (p:num)) MOD (n:num)
                ==> (a:num) EXP ((m:num) * (r:num) DIV (p:num)) MOD
                    (n:num) =
                    1 MOD (n:num) [89]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [EXP_EXP; EXP_ONE]),5,62,60,59,58,56,55,69,68;
                ((a:num) EXP (m:num) MOD (n:num)) EXP
                ((r:num) DIV (p:num)) MOD
                (n:num) =
                (1 MOD (n:num)) EXP ((r:num) DIV (p:num)) MOD (n:num)
                ==> (a:num) EXP ((m:num) * (r:num) DIV (p:num)) MOD
                    (n:num) =
                    1 MOD (n:num) [90]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [MOD_EXP_MOD]),5,62,60,59,58,56,55,69,68,89;
                ((a:num) EXP (m:num) MOD (n:num)) EXP
                ((r:num) DIV (p:num)) =
                (1 MOD (n:num)) EXP ((r:num) DIV (p:num))
                ==> (a:num) EXP ((m:num) * (r:num) DIV (p:num)) MOD
                    (n:num) =
                    1 MOD (n:num) [91] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (C AP_THM (parse_term "n:num")))
     (AP_TERM (parse_term "(MOD)")))),5,62,60,59,58,56,55,69,68,90;
                (a:num) EXP (m:num) MOD (n:num) = 1 MOD (n:num)
                ==> (a:num) EXP ((m:num) * (r:num) DIV (p:num)) MOD
                    (n:num) =
                    1 MOD (n:num) [92] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (C AP_THM (parse_term "r DIV p")))
     (AP_TERM (parse_term "(EXP)")))),5,62,60,59,58,56,55,69,68,91;
                ((a:num) EXP (m:num) == 1)
                ((num_mod:num->num->num->bool) (n:num))
                ==> ((a:num) EXP ((m:num) * (r:num) DIV (p:num)) == 1)
                    ((num_mod:num->num->num->bool) (n:num)) [93]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CONG]),5,62,60,59,58,56,55,69,68,92;
                ((a:num) EXP ((m:num) * (r:num) DIV (p:num)) == 1)
                ((num_mod:num->num->num->bool) (n:num)) [94]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(a EXP m == 1) (mod n)")),5,62,60,59,58,57,56,55,69,68,93;
                ((a:num) EXP (((m:num) * (r:num)) DIV (p:num)) == 1)
                ((num_mod:num->num->num->bool) (n:num)) [95]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(m * r) DIV p = m * (r DIV p)") SUBST1_TAC),5,62,60,59,58,57,56,55,69,68,88,94;
                ((prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) (p:num)
                 ((m:num) * (r:num))
                 ==> ~((a:num) EXP (((m:num) * (r:num)) DIV (p:num)) ==
                       1)
                      ((num_mod:num->num->num->bool) (n:num)))
                ==> (F:bool) [96]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [DIVIDES_LMUL]),5,62,60,59,58,57,56,55,69,68,95;
                (!(p:num).
                     (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num)
                     ((m:num) * (r:num))
                     ==> ~((a:num) EXP
                           (((m:num) * (r:num)) DIV (p:num)) ==
                           1)
                          ((num_mod:num->num->num->bool) (n:num)))
                ==> (F:bool) [97]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "p:num")))),5,62,60,59,58,57,56,55,69,68,96;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "!p. prime p /\\ p divides m * r\n                   ==> ~(a EXP ((m * r) DIV p) == 1) (mod n)")),5,62,61,60,59,58,57,56,55,69,68,97;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),5,62,61,60,59,58,57,56,55,67;
            (?(p:num).
                 (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) (p:num) (r:num))
            ==> (F:bool) [98]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "p:num") MP_TAC)),5,62,61,60,59,58,57,56,55,66;
            ~((r:num) = 1) ==> (F:bool) [99]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP PRIME_FACTOR))),5,62,61,60,59,58,57,56,55,98;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(r = 1)") MP_TAC),5,62,61,60,59,58,57,56,55,65,99;
          ~(?(x:num). (n:num) - 1 = (m:num) * (x:num)) [100]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "r:num") SUBST_ALL_TAC)),5,4,3,7,12,11,10,9,14,54;
          (num_divides:num->num->bool) (m:num) ((n:num) - 1)
          ==> (F:bool) [101]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [divides]),5,4,3,7,12,11,10,9,14,100;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "m divides (n - 1)") MP_TAC),5,4,3,7,12,11,10,9,14,53,101;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ASSUME_TAC (MATCH_MP (ARITH_RULE (parse_term "0 < n ==> ~(n = 0)"))))),5,4,3,7,12,11,10,9,13;
      ~(?(m:num).
            ((0 < (m:num) /\ (m:num) < (n:num) - 1) /\
             ((a:num) EXP (m:num) == 1)
             ((num_mod:num->num->num->bool) (n:num))) /\
            (!(m':num).
                 (m':num) < (m:num)
                 ==> ~((0 < (m':num) /\ (m':num) < (n:num) - 1) /\
                       ((a:num) EXP (m':num) == 1)
                       ((num_mod:num->num->num->bool) (n:num))))) [102]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "m:num") STRIP_ASSUME_TAC)),5,4,3,7,8;
      ~(?(m:num).
            (0 < (m:num) /\ (m:num) < (n:num) - 1) /\
            ((a:num) EXP (m:num) == 1)
            ((num_mod:num->num->num->bool) (n:num))) [103]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [num_WOP]),5,4,3,7,102;
      !(m:num).
          0 < (m:num) /\ (m:num) < (n:num) - 1
          ==> ~((a:num) EXP (m:num) == 1)
               ((num_mod:num->num->num->bool) (n:num)) [104]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC
  [TAUT (parse_term "a ==> ~b <=> ~(a /\\ b)"); GSYM NOT_EXISTS_THM]),5,4,3,7,103;
      2 <= (n:num) /\
      ((a:num) EXP ((n:num) - 1) == 1)
      ((num_mod:num->num->num->bool) (n:num)) /\
      (!(m:num).
           0 < (m:num) /\ (m:num) < (n:num) - 1
           ==> ~((a:num) EXP (m:num) == 1)
                ((num_mod:num->num->num->bool) (n:num))) [105]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,7,104;
      ?(a:num).
          2 <= (n:num) /\
          ((a:num) EXP ((n:num) - 1) == 1)
          ((num_mod:num->num->num->bool) (n:num)) /\
          (!(m:num).
               0 < (m:num) /\ (m:num) < (n:num) - 1
               ==> ~((a:num) EXP (m:num) == 1)
                    ((num_mod:num->num->num->bool) (n:num))) [106]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "a:num")),5,4,3,7,105;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC LUCAS_WEAK),5,4,3,7,106;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM
  ((o) ASSUME_TAC (MATCH_MP (ARITH_RULE (parse_term "2 <= n ==> ~(n = 0)"))))),5,4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Prime factorizations.                                                     *)
(* ------------------------------------------------------------------------- *)

let primefact = new_definition
  `primefact ps n <=> (ITLIST (*) ps 1 = n) /\ !p. MEM p ps ==> prime(p)`;;

let PRIMEFACT = Miz3_inline.prove
 (`!n. ~(n = 0) ==> ?ps. primefact ps n`,
  ("@binding:Library/pratt.ml:630:4:PRIMEFACT:0", {miz|!(n:num).
    ~((n:num) = 0)
    ==> (?(ps:(num)list).
             (primefact:(num)list->num->bool) (ps:(num)list) (n:num)) [1]
proof
  !(n:num).
      (!(m:num).
           (m:num) < (n:num)
           ==> ~((m:num) = 0)
           ==> (?(ps:(num)list).
                    (primefact:(num)list->num->bool) (ps:(num)list)
                    (m:num)))
      ==> ~((n:num) = 0)
      ==> (?(ps:(num)list).
               (primefact:(num)list->num->bool) (ps:(num)list) (n:num)) [2]
  proof
    let n be num;
    (n:num) = 1
    ==> (!(m:num).
             (m:num) < (n:num)
             ==> ~((m:num) = 0)
             ==> (?(ps:(num)list).
                      (primefact:(num)list->num->bool) (ps:(num)list)
                      (m:num)))
    ==> ~((n:num) = 0)
    ==> (?(ps:(num)list).
             (primefact:(num)list->num->bool) (ps:(num)list) (n:num)) [3]
    proof
      assume (n:num) = 1 [4];
      ~(1 = 0)
      ==> (!(m:num).
               (m:num) < 1
               ==> ~((m:num) = 0)
               ==> (?(ps:(num)list).
                        (primefact:(num)list->num->bool) (ps:(num)list)
                        (m:num)))
      ==> (?(ps:(num)list).
               (primefact:(num)list->num->bool) (ps:(num)list) 1) [5]
      proof
        assume ~(1 = 0) [6];
        assume !(m:num).
                   (m:num) < 1
                   ==> ~((m:num) = 0)
                   ==> (?(ps:(num)list).
                            (primefact:(num)list->num->bool)
                            (ps:(num)list)
                            (m:num)) [7];
        (primefact:(num)list->num->bool) [] 1 [8]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [primefact; ITLIST; MEM]),4,7,6;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "[]:num list")),4,7,6,8;
      (!(m:num).
           (m:num) < 1
           ==> ~((m:num) = 0)
           ==> (?(ps:(num)list).
                    (primefact:(num)list->num->bool) (ps:(num)list)
                    (m:num)))
      ==> ~(1 = 0)
      ==> (?(ps:(num)list).
               (primefact:(num)list->num->bool) (ps:(num)list) 1) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (REPEAT DISCH_TAC),4,5;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,9;
    ~((n:num) = 1)
    ==> (!(m:num).
             (m:num) < (n:num)
             ==> ~((m:num) = 0)
             ==> (?(ps:(num)list).
                      (primefact:(num)list->num->bool) (ps:(num)list)
                      (m:num)))
    ==> ~((n:num) = 0)
    ==> (?(ps:(num)list).
             (primefact:(num)list->num->bool) (ps:(num)list) (n:num)) [10]
    proof
      assume ~((n:num) = 1) [11];
      (!(m:num).
           (m:num) < (n:num)
           ==> ~((m:num) = 0)
           ==> (?(ps:(num)list).
                    (primefact:(num)list->num->bool) (ps:(num)list)
                    (m:num)))
      ==> ~((n:num) = 0)
      ==> (?(ps:(num)list).
               (primefact:(num)list->num->bool) (ps:(num)list) (n:num)) [12]
      proof
        assume !(m:num).
                   (m:num) < (n:num)
                   ==> ~((m:num) = 0)
                   ==> (?(ps:(num)list).
                            (primefact:(num)list->num->bool)
                            (ps:(num)list)
                            (m:num)) [13];
        ~((n:num) = 0)
        ==> (?(ps:(num)list).
                 (primefact:(num)list->num->bool) (ps:(num)list)
                 (n:num)) [14]
        proof
          assume ~((n:num) = 0) [15];
          !(p:num).
              (num_divides:num->num->bool) (p:num) (n:num)
              ==> (prime:num->bool) (p:num)
              ==> (?(ps:(num)list).
                       (primefact:(num)list->num->bool) (ps:(num)list)
                       (n:num)) [16]
          proof
            let p be num;
            assume (num_divides:num->num->bool) (p:num) (n:num) [17];
            assume (prime:num->bool) (p:num) [18];
            !(m:num).
                (prime:num->bool) (p:num)
                ==> ~((p:num) * (m:num) = 0)
                ==> (!(m':num).
                         (m':num) < (p:num) * (m:num)
                         ==> ~((m':num) = 0)
                         ==> (?(ps:(num)list).
                                  (primefact:(num)list->num->bool)
                                  (ps:(num)list)
                                  (m':num)))
                ==> ~((p:num) * (m:num) = 1)
                ==> (?(ps:(num)list).
                         (primefact:(num)list->num->bool)
                         (ps:(num)list)
                         ((p:num) * (m:num))) [19]
            proof
              let m be num;
              assume (prime:num->bool) (p:num) [20];
              assume ~((p:num) * (m:num) = 0) [21];
              assume !(m':num).
                         (m':num) < (p:num) * (m:num)
                         ==> ~((m':num) = 0)
                         ==> (?(ps:(num)list).
                                  (primefact:(num)list->num->bool)
                                  (ps:(num)list)
                                  (m':num)) [22];
              assume ~((p:num) * (m:num) = 1) [23];
              (m:num) = 0
              ==> ~((p:num) * (m:num) = 0)
              ==> ((m:num) < (p:num) * (m:num)
                   ==> ~((m:num) = 0)
                   ==> (?(ps:(num)list).
                            (primefact:(num)list->num->bool)
                            (ps:(num)list)
                            (m:num)))
              ==> (?(ps:(num)list).
                       (primefact:(num)list->num->bool) (ps:(num)list)
                       ((p:num) * (m:num))) [24]
              proof
                assume (m:num) = 0 [25];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [MULT_CLAUSES]),23,20,25;
              ~((m:num) = 0)
              ==> ~((p:num) * (m:num) = 0)
              ==> ((m:num) < (p:num) * (m:num)
                   ==> ~((m:num) = 0)
                   ==> (?(ps:(num)list).
                            (primefact:(num)list->num->bool)
                            (ps:(num)list)
                            (m:num)))
              ==> (?(ps:(num)list).
                       (primefact:(num)list->num->bool) (ps:(num)list)
                       ((p:num) * (m:num))) [26]
              proof
                assume ~((m:num) = 0) [27];
                ~((p:num) * (m:num) = 0)
                ==> ((m:num) < (p:num) * (m:num)
                     ==> (?(ps:(num)list).
                              (primefact:(num)list->num->bool)
                              (ps:(num)list)
                              (m:num)))
                ==> (?(ps:(num)list).
                         (primefact:(num)list->num->bool)
                         (ps:(num)list)
                         ((p:num) * (m:num))) [28]
                proof
                  assume ~((p:num) * (m:num) = 0) [29];
                  (p:num) = 0 ==> (F:bool) [30]
                  proof
                    assume (p:num) = 0 [31];
                    (prime:num->bool) (p:num) ==> (F:bool) [32]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [PRIME_0; PRIME_1]),23,27,29,31;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "prime p")),23,20,27,29,31,32;
                  (p:num) = 1 ==> (F:bool) [33]
                  proof
                    assume (p:num) = 1 [34];
                    (prime:num->bool) (p:num) ==> (F:bool) [35]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [PRIME_0; PRIME_1]),23,27,29,34;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "prime p")),23,20,27,29,34,35;
                  ~((p:num) = 0) /\ ~((p:num) = 1) [36]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (REPEAT STRIP_TAC),23,20,27,29,30,33;
                  1 < (p:num) [37]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "~(p = 0) /\\ ~(p = 1) ==> 1 < p"))),23,20,27,29,36;
                  !(ps:(num)list).
                      (ITLIST:(num->num->num)->(num)list->num->num)
                      ((*):num->num->num)
                      (ps:(num)list)
                      1 =
                      (m:num) /\
                      (!(p:num).
                           (MEM:num->(num)list->bool) (p:num)
                           (ps:(num)list)
                           ==> (prime:num->bool) (p:num))
                      ==> (?(ps:(num)list).
                               (ITLIST:(num->num->num)->(num)list->num->num)
                               ((*):num->num->num)
                               (ps:(num)list)
                               1 =
                               (p:num) * (m:num) /\
                               (!(p:num).
                                    (MEM:num->(num)list->bool) (p:num)
                                    (ps:(num)list)
                                    ==> (prime:num->bool) (p:num))) [38]
                  proof
                    let ps be (num)list;
                    assume (ITLIST:(num->num->num)->(num)list->num->num)
                           ((*):num->num->num)
                           (ps:(num)list)
                           1 =
                           (m:num) /\
                           (!(p:num).
                                (MEM:num->(num)list->bool) (p:num)
                                (ps:(num)list)
                                ==> (prime:num->bool) (p:num)) [39];
                    !(p':num).
                        (p':num) = (p:num) \/
                        (MEM:num->(num)list->bool) (p':num)
                        (ps:(num)list)
                        ==> (prime:num->bool) (p':num) [40]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),23,20,27,29,39;
                    (ITLIST:(num->num->num)->(num)list->num->num)
                    ((*):num->num->num)
                    ((CONS:num->(num)list->(num)list) (p:num)
                    (ps:(num)list))
                    1 =
                    (p:num) * (m:num) /\
                    (!(p':num).
                         (MEM:num->(num)list->bool) (p':num)
                         ((CONS:num->(num)list->(num)list) (p:num)
                         (ps:(num)list))
                         ==> (prime:num->bool) (p':num)) [41]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MEM; ITLIST]),23,20,27,29,39,40;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "CONS (p:num) ps")),23,20,27,29,39,41;
                  (?(ps:(num)list).
                       (ITLIST:(num->num->num)->(num)list->num->num)
                       ((*):num->num->num)
                       (ps:(num)list)
                       1 =
                       (m:num) /\
                       (!(p:num).
                            (MEM:num->(num)list->bool) (p:num)
                            (ps:(num)list)
                            ==> (prime:num->bool) (p:num)))
                  ==> (?(ps:(num)list).
                           (ITLIST:(num->num->num)->(num)list->num->num)
                           ((*):num->num->num)
                           (ps:(num)list)
                           1 =
                           (p:num) * (m:num) /\
                           (!(p:num).
                                (MEM:num->(num)list->bool) (p:num)
                                (ps:(num)list)
                                ==> (prime:num->bool) (p:num))) [42]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "ps:num list") ASSUME_TAC)),23,20,27,29,38;
                  (?(ps:(num)list).
                       (primefact:(num)list->num->bool) (ps:(num)list)
                       (m:num))
                  ==> (?(ps:(num)list).
                           (primefact:(num)list->num->bool)
                           (ps:(num)list)
                           ((p:num) * (m:num))) [43]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [primefact]),23,20,27,29,42;
                  (1 < (p:num)
                   ==> (?(ps:(num)list).
                            (primefact:(num)list->num->bool)
                            (ps:(num)list)
                            (m:num)))
                  ==> (?(ps:(num)list).
                           (primefact:(num)list->num->bool)
                           (ps:(num)list)
                           ((p:num) * (m:num))) [44]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "1 < p") (fun th -> REWRITE_TAC [th])),23,20,27,29,37,43;
                  (1 * (m:num) < (p:num) * (m:num)
                   ==> (?(ps:(num)list).
                            (primefact:(num)list->num->bool)
                            (ps:(num)list)
                            (m:num)))
                  ==> (?(ps:(num)list).
                           (primefact:(num)list->num->bool)
                           (ps:(num)list)
                           ((p:num) * (m:num))) [45]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LT_MULT_RCANCEL]),23,20,27,29,44;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC (funpow 3 LAND_CONV) [ARITH_RULE (parse_term "n = 1 * n")]),23,20,27,29,45;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES]),23,20,27,28;
              ~((p:num) * (m:num) = 0)
              ==> ((m:num) < (p:num) * (m:num)
                   ==> ~((m:num) = 0)
                   ==> (?(ps:(num)list).
                            (primefact:(num)list->num->bool)
                            (ps:(num)list)
                            (m:num)))
              ==> (?(ps:(num)list).
                       (primefact:(num)list->num->bool) (ps:(num)list)
                       ((p:num) * (m:num))) [46]
                by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "m = 0")),23,20,24,26;
              ((m:num) < (p:num) * (m:num)
               ==> ~((m:num) = 0)
               ==> (?(ps:(num)list).
                        (primefact:(num)list->num->bool) (ps:(num)list)
                        (m:num)))
              ==> (?(ps:(num)list).
                       (primefact:(num)list->num->bool) (ps:(num)list)
                       ((p:num) * (m:num))) [47]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(p * m = 0)")),23,21,20,46;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "m:num")))),23,22,21,20,47;
            (?(x:num). (n:num) = (p:num) * (x:num))
            ==> (?(ps:(num)list).
                     (primefact:(num)list->num->bool) (ps:(num)list)
                     (n:num)) [48]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "m:num") SUBST_ALL_TAC)),11,13,15,18,19;
            (num_divides:num->num->bool) (p:num) (n:num)
            ==> (?(ps:(num)list).
                     (primefact:(num)list->num->bool) (ps:(num)list)
                     (n:num)) [49]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [divides]),11,13,15,18,48;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "p divides n")),11,13,15,18,17,49;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "p:num") STRIP_ASSUME_TAC)
     (MATCH_MP PRIME_FACTOR))),11,13,15,16;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),11,13,14;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),11,12;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 1")),3,10;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC num_WF),2;
|miz}));;

let PRIMAFACT_CONTAINS = Miz3_inline.prove
 (`!ps n. primefact ps n ==> !p. prime p /\ p divides n ==> MEM p ps`,
  ("@binding:Library/pratt.ml:655:4:PRIMAFACT_CONTAINS:0", {miz|!(ps:(num)list) (n:num).
    (primefact:(num)list->num->bool) (ps:(num)list) (n:num)
    ==> (!(p:num).
             (prime:num->bool) (p:num) /\
             (num_divides:num->num->bool) (p:num) (n:num)
             ==> (MEM:num->(num)list->bool) (p:num) (ps:(num)list)) [1]
proof
  !(n:num) (ps:(num)list).
      (primefact:(num)list->num->bool) (ps:(num)list) (n:num)
      ==> (!(p:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n:num)
               ==> (MEM:num->(num)list->bool) (p:num) (ps:(num)list)) [2]
  proof
    let n be num;
    let ps be (num)list;
    (ITLIST:(num->num->num)->(num)list->num->num) ((*):num->num->num)
    (ps:(num)list)
    1 =
    (n:num)
    ==> (!(p:num).
             (MEM:num->(num)list->bool) (p:num) (ps:(num)list)
             ==> (prime:num->bool) (p:num))
    ==> (!(p:num).
             (prime:num->bool) (p:num) /\
             (num_divides:num->num->bool) (p:num) (n:num)
             ==> (MEM:num->(num)list->bool) (p:num) (ps:(num)list)) [3]
    proof
      assume (ITLIST:(num->num->num)->(num)list->num->num)
             ((*):num->num->num)
             (ps:(num)list)
             1 =
             (n:num) [4];
      !(p:num).
          ~((prime:num->bool) (p:num) /\
            (num_divides:num->num->bool) (p:num) 1) [5]
        from ASM_MESON_TAC [DIVIDES_ONE; PRIME_1];
      (!(p:num).
           (MEM:num->(num)list->bool) (p:num) []
           ==> (prime:num->bool) (p:num))
      ==> (!(p:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num)
               ((ITLIST:(num->num->num)->(num)list->num->num)
                ((*):num->num->num)
                []
               1)
               ==> (MEM:num->(num)list->bool) (p:num) []) [6]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ITLIST; MEM]),5;
      !(h:num) (t:(num)list).
          ((!(p:num).
                (MEM:num->(num)list->bool) (p:num) (t:(num)list)
                ==> (prime:num->bool) (p:num))
           ==> (!(p:num).
                    (prime:num->bool) (p:num) /\
                    (num_divides:num->num->bool) (p:num)
                    ((ITLIST:(num->num->num)->(num)list->num->num)
                     ((*):num->num->num)
                     (t:(num)list)
                    1)
                    ==> (MEM:num->(num)list->bool) (p:num)
                        (t:(num)list)))
          ==> (!(p:num).
                   (MEM:num->(num)list->bool) (p:num)
                   ((CONS:num->(num)list->(num)list) (h:num)
                   (t:(num)list))
                   ==> (prime:num->bool) (p:num))
          ==> (!(p:num).
                   (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num)
                   ((ITLIST:(num->num->num)->(num)list->num->num)
                    ((*):num->num->num)
                    ((CONS:num->(num)list->(num)list) (h:num)
                    (t:(num)list))
                   1)
                   ==> (MEM:num->(num)list->bool) (p:num)
                       ((CONS:num->(num)list->(num)list) (h:num)
                       (t:(num)list))) [7]
      proof
        let h be num;
        let t be (num)list;
        assume (!(p:num).
                    (MEM:num->(num)list->bool) (p:num) (t:(num)list)
                    ==> (prime:num->bool) (p:num))
               ==> (!(p:num).
                        (prime:num->bool) (p:num) /\
                        (num_divides:num->num->bool) (p:num)
                        ((ITLIST:(num->num->num)->(num)list->num->num)
                         ((*):num->num->num)
                         (t:(num)list)
                        1)
                        ==> (MEM:num->(num)list->bool) (p:num)
                            (t:(num)list)) [8];
        (!(p:num).
             (p:num) = (h:num) \/
             (MEM:num->(num)list->bool) (p:num) (t:(num)list)
             ==> (prime:num->bool) (p:num))
        ==> (!(p:num).
                 (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) (p:num)
                 ((h:num) *
                  (ITLIST:(num->num->num)->(num)list->num->num)
                  ((*):num->num->num)
                  (t:(num)list)
                  1)
                 ==> (p:num) = (h:num) \/
                     (MEM:num->(num)list->bool) (p:num) (t:(num)list)) [9]
        proof
          assume !(p:num).
                     (p:num) = (h:num) \/
                     (MEM:num->(num)list->bool) (p:num) (t:(num)list)
                     ==> (prime:num->bool) (p:num) [10];
          !(p:num).
              (prime:num->bool) (p:num) /\
              (num_divides:num->num->bool) (p:num)
              ((h:num) *
               (ITLIST:(num->num->num)->(num)list->num->num)
               ((*):num->num->num)
               (t:(num)list)
               1)
              ==> (p:num) = (h:num) \/
                  (MEM:num->(num)list->bool) (p:num) (t:(num)list) [11]
          proof
            let p be num;
            (prime:num->bool) (p:num)
            ==> (prime:num->bool) (p:num) /\
                (num_divides:num->num->bool) (p:num)
                ((h:num) *
                 (ITLIST:(num->num->num)->(num)list->num->num)
                 ((*):num->num->num)
                 (t:(num)list)
                 1)
            ==> (p:num) = (h:num) \/
                (MEM:num->(num)list->bool) (p:num) (t:(num)list) [12]
            proof
              assume (prime:num->bool) (p:num) [13];
              (num_divides:num->num->bool) (p:num) (h:num)
              ==> (p:num) = (h:num) \/
                  (MEM:num->(num)list->bool) (p:num) (t:(num)list) [14]
              proof
                assume (num_divides:num->num->bool) (p:num) (h:num) [15];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [prime; PRIME_1]),8,10,13,15;
              (num_divides:num->num->bool) (p:num)
              ((ITLIST:(num->num->num)->(num)list->num->num)
               ((*):num->num->num)
               (t:(num)list)
              1)
              ==> (p:num) = (h:num) \/
                  (MEM:num->(num)list->bool) (p:num) (t:(num)list) [16]
              proof
                assume (num_divides:num->num->bool) (p:num)
                       ((ITLIST:(num->num->num)->(num)list->num->num)
                        ((*):num->num->num)
                        (t:(num)list)
                       1) [17];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [prime; PRIME_1]),8,10,13,17;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (DISCH_THEN ((o) DISJ_CASES_TAC (MATCH_MP PRIME_DIVPROD))),8,10,13,14,16;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (fun th -> then_ (ASSUME_TAC (CONJUNCT1 th)) (MP_TAC th))),8,10,12;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_TAC),8,10,11;
      qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ITLIST; MEM]),8,9;
      !(ps:(num)list).
          (!(p:num).
               (MEM:num->(num)list->bool) (p:num) (ps:(num)list)
               ==> (prime:num->bool) (p:num))
          ==> (!(p:num).
                   (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num)
                   ((ITLIST:(num->num->num)->(num)list->num->num)
                    ((*):num->num->num)
                    (ps:(num)list)
                   1)
                   ==> (MEM:num->(num)list->bool) (p:num)
                       (ps:(num)list)) [18]
        by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),6,7;
      (!(p:num).
           (MEM:num->(num)list->bool) (p:num) (ps:(num)list)
           ==> (prime:num->bool) (p:num))
      ==> (!(p:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num)
               ((ITLIST:(num->num->num)->(num)list->num->num)
                ((*):num->num->num)
                (ps:(num)list)
               1)
               ==> (MEM:num->(num)list->bool) (p:num) (ps:(num)list)) [19]
        by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "ps:num list"), (parse_term "ps:num list"))),18;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) SUBST1_TAC SYM)),4,19;
    (ITLIST:(num->num->num)->(num)list->num->num) ((*):num->num->num)
    (ps:(num)list)
    1 =
    (n:num) /\
    (!(p:num).
         (MEM:num->(num)list->bool) (p:num) (ps:(num)list)
         ==> (prime:num->bool) (p:num))
    ==> (!(p:num).
             (prime:num->bool) (p:num) /\
             (num_divides:num->num->bool) (p:num) (n:num)
             ==> (MEM:num->(num)list->bool) (p:num) (ps:(num)list)) [20]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [primefact]),20;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let PRIMEFACT_VARIANT = Miz3_inline.prove
 (`!ps n. primefact ps n <=> (ITLIST (*) ps 1 = n) /\ ALL prime ps`,
  ("@binding:Library/pratt.ml:668:4:PRIMEFACT_VARIANT:0", {miz|!(ps:(num)list) (n:num).
    (primefact:(num)list->num->bool) (ps:(num)list) (n:num) =
    ((ITLIST:(num->num->num)->(num)list->num->num) ((*):num->num->num)
     (ps:(num)list)
     1 =
     (n:num) /\
     (ALL:(num->bool)->(num)list->bool) (prime:num->bool)
     (ps:(num)list)) [1]
proof
  !(n:num) (ps:(num)list).
      (primefact:(num)list->num->bool) (ps:(num)list) (n:num) =
      ((ITLIST:(num->num->num)->(num)list->num->num)
       ((*):num->num->num)
       (ps:(num)list)
       1 =
       (n:num) /\
       (ALL:(num->bool)->(num)list->bool) (prime:num->bool)
       (ps:(num)list)) [2]
  proof
    let n be num;
    let ps be (num)list;
    (!(p:num).
         (MEM:num->(num)list->bool) (p:num) []
         ==> (prime:num->bool) (p:num)) =
    (ALL:(num->bool)->(num)list->bool) (prime:num->bool) [] [3]
      by ASM_REWRITE_TAC [MEM; ALL];
    !(h:num) (t:(num)list).
        (!(p:num).
             (MEM:num->(num)list->bool) (p:num) (t:(num)list)
             ==> (prime:num->bool) (p:num)) =
        (ALL:(num->bool)->(num)list->bool) (prime:num->bool)
        (t:(num)list)
        ==> (!(p:num).
                 (MEM:num->(num)list->bool) (p:num)
                 ((CONS:num->(num)list->(num)list) (h:num)
                 (t:(num)list))
                 ==> (prime:num->bool) (p:num)) =
            (ALL:(num->bool)->(num)list->bool) (prime:num->bool)
            ((CONS:num->(num)list->(num)list) (h:num) (t:(num)list)) [4]
    proof
      let h be num;
      let t be (num)list;
      assume (!(p:num).
                  (MEM:num->(num)list->bool) (p:num) (t:(num)list)
                  ==> (prime:num->bool) (p:num)) =
             (ALL:(num->bool)->(num)list->bool) (prime:num->bool)
             (t:(num)list) [5];
      (!(p:num).
           (p:num) = (h:num) \/
           (MEM:num->(num)list->bool) (p:num) (t:(num)list)
           ==> (prime:num->bool) (p:num)) =
      ((prime:num->bool) (h:num) /\
       (ALL:(num->bool)->(num)list->bool) (prime:num->bool)
       (t:(num)list)) [6] by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),5;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MEM; ALL]),5,6;
    !(ps:(num)list).
        (!(p:num).
             (MEM:num->(num)list->bool) (p:num) (ps:(num)list)
             ==> (prime:num->bool) (p:num)) =
        (ALL:(num->bool)->(num)list->bool) (prime:num->bool)
        (ps:(num)list) [7]
      by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
    (!(p:num).
         (MEM:num->(num)list->bool) (p:num) (ps:(num)list)
         ==> (prime:num->bool) (p:num)) =
    (ALL:(num->bool)->(num)list->bool) (prime:num->bool) (ps:(num)list) [8]
      by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "ps:num list"), (parse_term "ps:num list"))),7;
    ((ITLIST:(num->num->num)->(num)list->num->num) ((*):num->num->num)
     (ps:(num)list)
     1 =
     (n:num) /\
     (!(p:num).
          (MEM:num->(num)list->bool) (p:num) (ps:(num)list)
          ==> (prime:num->bool) (p:num))) =
    ((ITLIST:(num->num->num)->(num)list->num->num) ((*):num->num->num)
     (ps:(num)list)
     1 =
     (n:num) /\
     (ALL:(num->bool)->(num)list->bool) (prime:num->bool)
     (ps:(num)list)) [9] by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),8;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [primefact]),9;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Variant of Lucas theorem.                                                 *)
(* ------------------------------------------------------------------------- *)

let LUCAS_PRIMEFACT = Miz3_inline.prove
 (`2 <= n /\
   (a EXP (n - 1) == 1) (mod n) /\
   (ITLIST (*) ps 1 = n - 1) /\
   ALL (\p. prime p /\ ~(a EXP ((n - 1) DIV p) == 1) (mod n)) ps
   ==> prime n`,
  ("@binding:Library/pratt.ml:678:4:LUCAS_PRIMEFACT:0", {miz|parameter a n be num;
parameter ps be (num)list;
2 <= (n:num) /\
((a:num) EXP ((n:num) - 1) == 1)
((num_mod:num->num->num->bool) (n:num)) /\
(ITLIST:(num->num->num)->(num)list->num->num) ((*):num->num->num)
(ps:(num)list)
1 =
(n:num) - 1 /\
(ALL:(num->bool)->(num)list->bool)
(\(p:num).
     (prime:num->bool) (p:num) /\
     ~((a:num) EXP (((n:num) - 1) DIV (p:num)) == 1)
      ((num_mod:num->num->num->bool) (n:num)))
(ps:(num)list)
==> (prime:num->bool) (n:num) [1]
proof
  (ALL:(num->bool)->(num)list->bool)
  (\(p:num).
       (prime:num->bool) (p:num) /\
       ~((a:num) EXP (((n:num) - 1) DIV (p:num)) == 1)
        ((num_mod:num->num->num->bool) (n:num)))
  (ps:(num)list)
  ==> (ITLIST:(num->num->num)->(num)list->num->num) ((*):num->num->num)
      (ps:(num)list)
      1 =
      (n:num) - 1
  ==> ((a:num) EXP ((n:num) - 1) == 1)
      ((num_mod:num->num->num->bool) (n:num))
  ==> 2 <= (n:num)
  ==> (prime:num->bool) (n:num) [2]
  proof
    assume (ALL:(num->bool)->(num)list->bool)
           (\(p:num).
                (prime:num->bool) (p:num) /\
                ~((a:num) EXP (((n:num) - 1) DIV (p:num)) == 1)
                 ((num_mod:num->num->num->bool) (n:num)))
           (ps:(num)list) [3];
    assume (ITLIST:(num->num->num)->(num)list->num->num)
           ((*):num->num->num)
           (ps:(num)list)
           1 =
           (n:num) - 1 [4];
    assume ((a:num) EXP ((n:num) - 1) == 1)
           ((num_mod:num->num->num->bool) (n:num)) [5];
    assume 2 <= (n:num) [6];
    (!(x:num).
         (MEM:num->(num)list->bool) (x:num) (ps:(num)list) /\
         (\(p:num).
              (prime:num->bool) (p:num) /\
              ~((a:num) EXP (((n:num) - 1) DIV (p:num)) == 1)
               ((num_mod:num->num->num->bool) (n:num)))
         (x:num)
         ==> (prime:num->bool) (x:num)) /\
    (ALL:(num->bool)->(num)list->bool)
    (\(p:num).
         (prime:num->bool) (p:num) /\
         ~((a:num) EXP (((n:num) - 1) DIV (p:num)) == 1)
          ((num_mod:num->num->num->bool) (n:num)))
    (ps:(num)list) [7]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [])),6,5,4,3;
    ?(P:num->bool).
        (!(x:num).
             (MEM:num->(num)list->bool) (x:num) (ps:(num)list) /\
             (P:num->bool) (x:num)
             ==> (prime:num->bool) (x:num)) /\
        (ALL:(num->bool)->(num)list->bool) (P:num->bool) (ps:(num)list) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term "\\p. prime p /\\ ~(a EXP ((n - 1) DIV p) == 1) (mod n)")),6,5,4,3,7;
    (ALL:(num->bool)->(num)list->bool) (prime:num->bool) (ps:(num)list) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC ALL_IMP),6,5,4,3,8;
    (primefact:(num)list->num->bool) (ps:(num)list) ((n:num) - 1) [10]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [PRIMEFACT_VARIANT]),6,5,4,3,9;
    (!(p:num).
         (prime:num->bool) (p:num) /\
         (num_divides:num->num->bool) (p:num) ((n:num) - 1)
         ==> (MEM:num->(num)list->bool) (p:num) (ps:(num)list))
    ==> (!(p:num).
             (prime:num->bool) (p:num) /\
             (num_divides:num->num->bool) (p:num) ((n:num) - 1)
             ==> ~((a:num) EXP (((n:num) - 1) DIV (p:num)) == 1)
                  ((num_mod:num->num->num->bool) (n:num))) [11]
    proof
      assume !(p:num).
                 (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) (p:num) ((n:num) - 1)
                 ==> (MEM:num->(num)list->bool) (p:num) (ps:(num)list) [12];
      !(p:num).
          (prime:num->bool) (p:num) /\
          (num_divides:num->num->bool) (p:num) ((n:num) - 1)
          ==> ~((a:num) EXP (((n:num) - 1) DIV (p:num)) == 1)
               ((num_mod:num->num->num->bool) (n:num)) [13]
      proof
        let p be num;
        (ALL:(num->bool)->(num)list->bool)
        (\(p:num).
             (prime:num->bool) (p:num) /\
             ~((a:num) EXP (((n:num) - 1) DIV (p:num)) == 1)
              ((num_mod:num->num->num->bool) (n:num)))
        []
        ==> (MEM:num->(num)list->bool) (p:num) []
        ==> ~((a:num) EXP (((n:num) - 1) DIV (p:num)) == 1)
             ((num_mod:num->num->num->bool) (n:num)) [14]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (SIMP_TAC [ALL; MEM]),6,5,4,12;
        !(h:num) (t:(num)list).
            ((ALL:(num->bool)->(num)list->bool)
             (\(p:num).
                  (prime:num->bool) (p:num) /\
                  ~((a:num) EXP (((n:num) - 1) DIV (p:num)) == 1)
                   ((num_mod:num->num->num->bool) (n:num)))
             (t:(num)list)
             ==> (MEM:num->(num)list->bool) (p:num) (t:(num)list)
             ==> ~((a:num) EXP (((n:num) - 1) DIV (p:num)) == 1)
                  ((num_mod:num->num->num->bool) (n:num)))
            ==> (ALL:(num->bool)->(num)list->bool)
                (\(p:num).
                     (prime:num->bool) (p:num) /\
                     ~((a:num) EXP (((n:num) - 1) DIV (p:num)) == 1)
                      ((num_mod:num->num->num->bool) (n:num)))
                ((CONS:num->(num)list->(num)list) (h:num)
                (t:(num)list))
            ==> (MEM:num->(num)list->bool) (p:num)
                ((CONS:num->(num)list->(num)list) (h:num)
                (t:(num)list))
            ==> ~((a:num) EXP (((n:num) - 1) DIV (p:num)) == 1)
                 ((num_mod:num->num->num->bool) (n:num)) [15]
        proof
          let h be num;
          let t be (num)list;
          assume (ALL:(num->bool)->(num)list->bool)
                 (\(p:num).
                      (prime:num->bool) (p:num) /\
                      ~((a:num) EXP (((n:num) - 1) DIV (p:num)) == 1)
                       ((num_mod:num->num->num->bool) (n:num)))
                 (t:(num)list)
                 ==> (MEM:num->(num)list->bool) (p:num) (t:(num)list)
                 ==> ~((a:num) EXP (((n:num) - 1) DIV (p:num)) == 1)
                      ((num_mod:num->num->num->bool) (n:num)) [16];
          ((prime:num->bool) (h:num) /\
           ~((a:num) EXP (((n:num) - 1) DIV (h:num)) == 1)
            ((num_mod:num->num->num->bool) (n:num))) /\
          (ALL:(num->bool)->(num)list->bool)
          (\(p:num).
               (prime:num->bool) (p:num) /\
               ~((a:num) EXP (((n:num) - 1) DIV (p:num)) == 1)
                ((num_mod:num->num->num->bool) (n:num)))
          (t:(num)list)
          ==> (p:num) = (h:num) \/
              (MEM:num->(num)list->bool) (p:num) (t:(num)list)
          ==> ~((a:num) EXP (((n:num) - 1) DIV (p:num)) == 1)
               ((num_mod:num->num->num->bool) (n:num)) [17]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,12,16;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC [ALL; MEM]),6,5,4,12,16,17;
        !(ps:(num)list).
            (ALL:(num->bool)->(num)list->bool)
            (\(p:num).
                 (prime:num->bool) (p:num) /\
                 ~((a:num) EXP (((n:num) - 1) DIV (p:num)) == 1)
                  ((num_mod:num->num->num->bool) (n:num)))
            (ps:(num)list)
            ==> (MEM:num->(num)list->bool) (p:num) (ps:(num)list)
            ==> ~((a:num) EXP (((n:num) - 1) DIV (p:num)) == 1)
                 ((num_mod:num->num->num->bool) (n:num)) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (LIST_INDUCT_TAC),6,5,4,12,14,15;
        (ALL:(num->bool)->(num)list->bool)
        (\(p:num).
             (prime:num->bool) (p:num) /\
             ~((a:num) EXP (((n:num) - 1) DIV (p:num)) == 1)
              ((num_mod:num->num->num->bool) (n:num)))
        (ps:(num)list)
        ==> (MEM:num->(num)list->bool) (p:num) (ps:(num)list)
        ==> ~((a:num) EXP (((n:num) - 1) DIV (p:num)) == 1)
             ((num_mod:num->num->num->bool) (n:num)) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "ps:num list"), (parse_term "ps:num list"))),6,5,4,12,18;
        (MEM:num->(num)list->bool) (p:num) (ps:(num)list)
        ==> ~((a:num) EXP (((n:num) - 1) DIV (p:num)) == 1)
             ((num_mod:num->num->num->bool) (n:num)) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "ALL (\\p. prime p /\\ ~(a EXP ((n - 1) DIV p) == 1) (mod n)) ps")),6,5,4,3,12,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (ANTE_RES_THEN MP_TAC)),6,5,4,3,12,20;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "p:num")),6,5,4,3,12,13;
    (primefact:(num)list->num->bool) (ps:(num)list) ((n:num) - 1)
    ==> (!(p:num).
             (prime:num->bool) (p:num) /\
             (num_divides:num->num->bool) (p:num) ((n:num) - 1)
             ==> ~((a:num) EXP (((n:num) - 1) DIV (p:num)) == 1)
                  ((num_mod:num->num->num->bool) (n:num))) [21]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) ASSUME_TAC (MATCH_MP PRIMAFACT_CONTAINS))),6,5,4,3,11;
    !(p:num).
        (prime:num->bool) (p:num) /\
        (num_divides:num->num->bool) (p:num) ((n:num) - 1)
        ==> ~((a:num) EXP (((n:num) - 1) DIV (p:num)) == 1)
             ((num_mod:num->num->num->bool) (n:num)) [22]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "primefact ps (n - 1)") MP_TAC),6,5,4,3,10,21;
    2 <= (n:num) /\
    ((a:num) EXP ((n:num) - 1) == 1)
    ((num_mod:num->num->num->bool) (n:num)) /\
    (!(p:num).
         (prime:num->bool) (p:num) /\
         (num_divides:num->num->bool) (p:num) ((n:num) - 1)
         ==> ~((a:num) EXP (((n:num) - 1) DIV (p:num)) == 1)
              ((num_mod:num->num->num->bool) (n:num))) [23]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,22;
    ?(a:num).
        2 <= (n:num) /\
        ((a:num) EXP ((n:num) - 1) == 1)
        ((num_mod:num->num->num->bool) (n:num)) /\
        (!(p:num).
             (prime:num->bool) (p:num) /\
             (num_divides:num->num->bool) (p:num) ((n:num) - 1)
             ==> ~((a:num) EXP (((n:num) - 1) DIV (p:num)) == 1)
                  ((num_mod:num->num->num->bool) (n:num))) [24]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "a:num")),6,5,4,3,23;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC LUCAS),6,5,4,3,24;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Utility functions.                                                        *)
(* ------------------------------------------------------------------------- *)

let even_num n =
  mod_num n num_2 =/ num_0;;

let odd_num = not o even_num;;

(* ------------------------------------------------------------------------- *)
(* Least p >= 0 with x <= 2^p.                                               *)
(* ------------------------------------------------------------------------- *)

let log2 =
  let rec log2 x y =
    if x </ num_1 then y
    else log2 (quo_num x num_2) (y +/ num_1) in
  fun x -> log2 (x -/ num_1) num_0;;

(* ------------------------------------------------------------------------- *)
(* Raise number to power (x^m) modulo n.                                     *)
(* ------------------------------------------------------------------------- *)

let rec powermod x m n =
  if m =/ num_0 then num_1 else
  let y = powermod x (quo_num m num_2) n in
  let z = mod_num (y */ y) n in
  if even_num m then z else
  mod_num (x */ z) n;;

(* ------------------------------------------------------------------------- *)
(* Make a call to PARI/GP to factor a number into (probable) primes.         *)
(* ------------------------------------------------------------------------- *)

let factor =
  let suck_file s = let data = string_of_file s in Sys.remove s; data in
  let extract_output s =
    let l0 = explode s in
    let l0' = rev l0 in
    let l1 = snd(chop_list(index "]" l0') l0') in
    let l2 = "["::rev(fst(chop_list(index "[" l1) l1)) in
    let tm = parse_term (implode l2) in
    map ((dest_numeral F_F dest_numeral) o dest_pair) (dest_list tm) in
  fun n ->
    if n =/ num_1 then [] else
    let filename = Filename.temp_file "pocklington" ".out" in
    let s = "echo 'print(factorint(" ^
            (string_of_num n) ^
            "))  \n quit' | gp >" ^ filename ^ " 2>/dev/null" in
    if Sys.command s = 0 then
      let output = suck_file filename in
      extract_output output
    else
       failwith "factor: Call to GP/PARI failed";;

(* ------------------------------------------------------------------------- *)
(* Alternative giving multiset instead of set plus indices.                  *)
(* ------------------------------------------------------------------------- *)

let multifactor =
  let rec multilist l =
    if l = [] then [] else
    let (x,n) = hd l in
    replicate x (Num.int_of_num n) @ multilist (tl l) in
  fun n -> multilist (factor n);;

(* ------------------------------------------------------------------------- *)
(* Recursive creation of Pratt primality certificates.                       *)
(* ------------------------------------------------------------------------- *)

type certificate =
    Prime_2
  | Primroot_and_factors of
      ((num * num list) * num * (num * certificate) list);;

let find_primitive_root =
  let rec find_primitive_root a m ms n =
    if gcd_num a n =/ num_1 &&
       powermod a m n =/ num_1 &&
       forall (fun k -> powermod a k n <>/ num_1) ms
    then a
    else find_primitive_root (a +/ num_1) m ms n in
  let find_primitive_root_from_2 = find_primitive_root num_2 in
  fun m ms n ->
    if n </ num_2 then failwith "find_primitive_root: input too small"
    else find_primitive_root_from_2 m ms n;;

let uniq_num =
  let rec uniq x l =
    match l with
      [] -> raise Unchanged
    | (h::t) -> if x =/ h then
                  try uniq x t
                  with Unchanged -> l
                else x::(uniq h t) in
  fun l -> if l = [] then [] else uniq (hd l) (tl l);;

let setify_num s =
  let s' = sort (<=/) s in
  try uniq_num s' with Unchanged -> s';;

let certify_prime =
  let rec cert_prime n =
    if n <=/ num_2 then
       if n =/ num_2 then Prime_2
       else failwith "certify_prime: not a prime!"
    else
      let m = n -/ num_1 in
      let pfact = multifactor m in
      let primes = setify_num pfact in
      let ms = map (fun d -> div_num m d) primes in
      let a = find_primitive_root m ms n in
      Primroot_and_factors((n,pfact),a,map (fun n -> n,cert_prime n) primes) in
  fun n -> if length(multifactor n) = 1 then cert_prime n
           else failwith "certify_prime: input is not a prime";;

(* ------------------------------------------------------------------------- *)
(* Relatively efficient evaluation of "(a EXP m == 1) (mod n)".              *)
(* ------------------------------------------------------------------------- *)

let EXP_EQ_MOD_CONV =
  let pth = Miz3_inline.prove
   (`~(n = 0)
     ==> ((a EXP 0) MOD n = 1 MOD n) /\
         ((a EXP (NUMERAL (BIT0 m))) MOD n =
                let b = (a EXP (NUMERAL m)) MOD n in
                (b * b) MOD n) /\
         ((a EXP (NUMERAL (BIT1 m))) MOD n =
                let b = (a EXP (NUMERAL m)) MOD n in
                (a * ((b * b) MOD n)) MOD n)`,
    ("@binding:Library/pratt.ml:817:12:__miz3_local_36869:0", {miz|parameter a m n be num;
~(n = 0)
==> a EXP 0 MOD n = 1 MOD n /\
    a EXP NUMERAL (BIT0 m) MOD n =
    (let b = a EXP NUMERAL m MOD n in (b * b) MOD n) /\
    a EXP NUMERAL (BIT1 m) MOD n =
    (let b = a EXP NUMERAL m MOD n in (a * (b * b) MOD n) MOD n)
proof
  assume ~(n = 0) [hyp];
  (a EXP m * a * a EXP m) MOD n = (a EXP m * a * a EXP m MOD n) MOD n [sufficient8] by (REWRITE_TAC [MULT_ASSOC] THEN ASM_SIMP_TAC [MOD_MULT_LMOD; MOD_MULT_RMOD]), hyp;
  ((a * a EXP m) * a EXP m) MOD n = ((a * a EXP m MOD n) * a EXP m) MOD n [sufficient7] by ONCE_REWRITE_TAC [MULT_SYM], sufficient8;
  ((a * a EXP m) * a EXP m) MOD n =
  ((a * a EXP m MOD n) * a EXP m MOD n) MOD n [sufficient6] by ASM_SIMP_TAC [MOD_MULT_LMOD; MOD_MULT_RMOD], hyp, sufficient7;
  (a * a EXP m * a EXP m) MOD n =
  (a * a EXP m MOD n * a EXP m MOD n) MOD n [sufficient5] by REWRITE_TAC [MULT_ASSOC], sufficient6;
  (a EXP m * a EXP m) MOD n = (a EXP m MOD n * a EXP m MOD n) MOD n /\
  (a * a EXP m * a EXP m) MOD n =
  (a * (a EXP m MOD n * a EXP m MOD n) MOD n) MOD n [sufficient4] by ASM_SIMP_TAC [MOD_MULT_LMOD; MOD_MULT_RMOD], hyp, sufficient5;
  (a EXP m * a EXP m) MOD n = (let b = a EXP m MOD n in (b * b) MOD n) /\
  (a * a EXP m * a EXP m) MOD n =
  (let b = a EXP m MOD n in (a * (b * b) MOD n) MOD n) [sufficient3] by CONV_TAC (ONCE_DEPTH_CONV let_CONV), hyp, sufficient4;
  a EXP (m + m) MOD n = (let b = a EXP m MOD n in (b * b) MOD n) /\
  a EXP SUC (m + m) MOD n =
  (let b = a EXP m MOD n in (a * (b * b) MOD n) MOD n) [sufficient2] by REWRITE_TAC [EXP; EXP_ADD], sufficient3;
  a EXP NUMERAL (BIT0 m) MOD n =
  (let b = a EXP NUMERAL m MOD n in (b * b) MOD n) /\
  a EXP NUMERAL (BIT1 m) MOD n =
  (let b = a EXP NUMERAL m MOD n in (a * (b * b) MOD n) MOD n) [sufficient] by REWRITE_TAC [NUMERAL; BIT0; BIT1], sufficient2;
qed by REWRITE_TAC [EXP], sufficient;
|miz}))
  and pth_cong = Miz3_inline.prove
   (`~(n = 0) ==> ((x == y) (mod n) <=> x MOD n = y MOD n)`,
    ("@binding:Library/pratt.ml:836:17:__miz3_local_37639:0", {miz|parameter x y n be num;
~(n = 0) ==> ((x == y) (mod n) <=> x MOD n = y MOD n) by REWRITE_TAC [CONG];
|miz}))
  and n_tm = `n:num` in
  let raw_conv tm =
    let ntm = rand(rand tm) in
    let th1 = INST [ntm,n_tm] pth_cong in
    let th2 = EQF_ELIM(NUM_EQ_CONV(rand(lhand(concl th1)))) in
    let th3 = REWR_CONV (MP th1 th2) tm in
    let th4 = MP (INST [ntm,n_tm] pth) th2 in
    let th4a,th4b = CONJ_PAIR th4 in
    let conv_base = GEN_REWRITE_CONV I [th4a]
    and conv_step = GEN_REWRITE_CONV I [th4b] in
    let rec conv tm =
      try conv_base tm with Failure _ ->
      (conv_step THENC
       RAND_CONV conv THENC
       let_CONV THENC
       NUM_REDUCE_CONV) tm in
    let th5 = (LAND_CONV conv THENC NUM_REDUCE_CONV) (rand(concl th3)) in
    TRANS th3 th5 in
  let gconv_net = itlist (uncurry net_of_conv)
   [`(a EXP m == 1) (mod n)`,raw_conv] empty_net in
  REWRITES_CONV gconv_net;;

(* ------------------------------------------------------------------------- *)
(* HOL checking of such a certificate. We retain a cache for efficiency.     *)
(* ------------------------------------------------------------------------- *)

let prime_theorem_cache = ref [];;

let rec lookup_under_num n l =
  if l = [] then failwith "lookup_under_num" else
  let h = hd l in
  if fst h =/ n then snd h
  else lookup_under_num n (tl l);;

let check_certificate =
  let n_tm = `n:num`
  and a_tm = `a:num`
  and ps_tm = `ps:num list`
  and SIMPLE_REWRITE_CONV = REWRITE_CONV[]
  and CONJ_AC_SORTED = TAUT `(a /\ a /\ b <=> a /\ b) /\ (a /\ a <=> a)` in
  let CLEAN_RULE = CONV_RULE
    (REWRITE_CONV[ITLIST; ALL; CONJ_AC_SORTED] THENC
     ONCE_DEPTH_CONV NUM_SUB_CONV THENC
     DEPTH_CONV NUM_MULT_CONV THENC
     ONCE_DEPTH_CONV NUM_DIV_CONV THENC
     ONCE_DEPTH_CONV(NUM_EQ_CONV ORELSEC NUM_LE_CONV) THENC
     SIMPLE_REWRITE_CONV) in
  let rec check_certificate cert =
    match cert with
      Prime_2 ->
          PRIME_2
    | Primroot_and_factors((n,ps),a,ncerts) ->
          try lookup_under_num n (!prime_theorem_cache) with Failure _ ->
          let th1 = INST [mk_numeral n,n_tm;
                          mk_flist (map mk_numeral ps),ps_tm;
                          mk_numeral a,a_tm]
                         LUCAS_PRIMEFACT in
          let th2 = CLEAN_RULE th1 in
          let th3 = ONCE_DEPTH_CONV EXP_EQ_MOD_CONV (concl th2) in
          let th4 = CONV_RULE SIMPLE_REWRITE_CONV (EQ_MP th3 th2) in
          let ants = conjuncts(lhand(concl th4)) in
          let certs =
            map (fun t -> lookup_under_num (dest_numeral(rand t)) ncerts)
                ants in
          let ths = map check_certificate certs in
          let fth = MP th4 (end_itlist CONJ ths) in
          prime_theorem_cache := (n,fth)::(!prime_theorem_cache); fth in
  check_certificate;;

(* ------------------------------------------------------------------------- *)
(* Hence a primality-proving rule.                                           *)
(* ------------------------------------------------------------------------- *)

let PROVE_PRIME = check_certificate o certify_prime;;

(* ------------------------------------------------------------------------- *)
(* Rule to generate prime factorization theorems.                            *)
(* ------------------------------------------------------------------------- *)

let PROVE_PRIMEFACT =
  let pth = SPEC_ALL PRIMEFACT_VARIANT
  and start_CONV = PURE_REWRITE_CONV[ITLIST; ALL] THENC NUM_REDUCE_CONV
  and ps_tm = `ps:num list`
  and n_tm = `n:num` in
  fun n ->
     let pfact = multifactor n in
     let th1 = INST [mk_flist(map mk_numeral pfact),ps_tm;
                     mk_numeral n,n_tm] pth in
     let th2 = TRANS th1 (start_CONV(rand(concl th1))) in
     let ths = map PROVE_PRIME pfact in
     EQ_MP (SYM th2) (end_itlist CONJ ths);;

(* ------------------------------------------------------------------------- *)
(* Conversion for truth or falsity of primality assertion.                   *)
(* ------------------------------------------------------------------------- *)

let PRIME_TEST =
  let NOT_PRIME_THM = Miz3_inline.prove
   (`((m = 1) <=> F) ==> ((m = p) <=> F) ==> (m * n = p) ==> (prime(p) <=> F)`,
    ("@binding:Library/pratt.ml:936:22:__miz3_local_41707:0", {miz|parameter m n p be num;
((m:num) = 1) = (F:bool)
==> ((m:num) = (p:num)) = (F:bool)
==> (m:num) * (n:num) = (p:num)
==> (prime:num->bool) (p:num) = (F:bool) [1] by MESON_TAC [prime; divides];
|miz}))
  and m_tm = `m:num` and n_tm = `n:num` and p_tm = `p:num` in
  fun tm ->
    let p = dest_numeral tm in
    if p =/ num 0 then EQF_INTRO PRIME_0
    else if p =/ num 1 then EQF_INTRO PRIME_1 else
    let pfact = multifactor p in
    if length pfact = 1 then
     (remark ("proving that " ^ string_of_num p ^ " is prime");
      EQT_INTRO(PROVE_PRIME p))
    else
     (remark ("proving that " ^ string_of_num p ^ " is composite");
      let m = hd pfact and n = end_itlist ( */ ) (tl pfact) in
      let th0 = INST [mk_numeral m,m_tm; mk_numeral n,n_tm; mk_numeral p,p_tm]
                     NOT_PRIME_THM in
      let th1 = MP th0 (NUM_EQ_CONV (lhand(lhand(concl th0)))) in
      let th2 = MP th1 (NUM_EQ_CONV (lhand(lhand(concl th1)))) in
      MP th2 (NUM_MULT_CONV(lhand(lhand(concl th2)))));;

let PRIME_CONV =
  let prime_tm = `prime` in
  fun tm0 ->
    let ptm,tm = dest_comb tm0 in
    if ptm <> prime_tm then failwith "expected term of form prime(n)"
    else PRIME_TEST tm;;

(* ------------------------------------------------------------------------- *)
(* Example.                                                                  *)
(* ------------------------------------------------------------------------- *)

map (time PRIME_TEST o mk_small_numeral) (0--50);;

(Miz3_inline.theorem "@binding:Library/pratt.ml:970:0:__miz3_expression_970_0:0" {miz|(prime:num->bool) 65535 = (F:bool) [1] by ACCEPT_TAC (time PRIME_TEST (parse_term "65535"));
|miz});;

(Miz3_inline.theorem "@binding:Library/pratt.ml:972:0:__miz3_expression_972_0:0" {miz|(prime:num->bool) 65536 = (F:bool) [1] by ACCEPT_TAC (time PRIME_TEST (parse_term "65536"));
|miz});;

(Miz3_inline.theorem "@binding:Library/pratt.ml:974:0:__miz3_expression_974_0:0" {miz|(prime:num->bool) 65537 = (T:bool) [1] by ACCEPT_TAC (time PRIME_TEST (parse_term "65537"));
|miz});;

(Miz3_inline.theorem "@binding:Library/pratt.ml:976:0:__miz3_expression_976_0:0" {miz|(primefact:(num)list->num->bool) [2; 3; 37] 222 [1] by ACCEPT_TAC (time PROVE_PRIMEFACT (num 222));
|miz});;

(Miz3_inline.theorem "@binding:Library/pratt.ml:978:0:__miz3_expression_978_0:0" {miz|(primefact:(num)list->num->bool) [151] 151 [1] by ACCEPT_TAC (time PROVE_PRIMEFACT (num 151));
|miz});;

(* ------------------------------------------------------------------------- *)
(* The "Landau trick" in Erdos's proof of Chebyshev-Bertrand theorem.        *)
(* ------------------------------------------------------------------------- *)

map (time PRIME_TEST o mk_small_numeral)
  [3; 5; 7; 13; 23; 43; 83; 163; 317; 631; 1259; 2503; 4001];;

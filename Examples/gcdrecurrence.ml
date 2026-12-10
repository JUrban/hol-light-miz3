(* ========================================================================= *)
(* Some divisibility properties of certain linear integer recurrences.       *)
(* ========================================================================= *)

needs "Library/prime.ml";;
needs "Library/integer.ml";;

prioritize_int();;

(* ------------------------------------------------------------------------- *)
(* A customized induction principle.                                         *)
(* ------------------------------------------------------------------------- *)

let INDUCT_SPECIAL = Miz3_inline.prove
 (`!P. (!n. P 0 n) /\
       (!m n. P m n <=> P n m) /\
       (!m n. P m n ==> P n (m + n))
       ==> !m n. P m n`,
  ("@binding:Examples/gcdrecurrence.ml:14:4:INDUCT_SPECIAL:0", {miz|!(P:num->num->bool).
    (!(n:num). (P:num->num->bool) 0 (n:num)) /\
    (!(m:num) (n:num).
         (P:num->num->bool) (m:num) (n:num) =
         (P:num->num->bool) (n:num) (m:num)) /\
    (!(m:num) (n:num).
         (P:num->num->bool) (m:num) (n:num)
         ==> (P:num->num->bool) (n:num) ((m:num) + (n:num)))
    ==> (!(m:num) (n:num). (P:num->num->bool) (m:num) (n:num)) [1]
proof
  let P be num->num->bool;
  (!(m:num) (n:num).
       (P:num->num->bool) (m:num) (n:num)
       ==> (P:num->num->bool) (n:num) ((m:num) + (n:num)))
  ==> (!(m:num) (n:num).
           (P:num->num->bool) (m:num) (n:num) =
           (P:num->num->bool) (n:num) (m:num))
  ==> (!(n:num). (P:num->num->bool) 0 (n:num))
  ==> (!(m:num) (n:num). (P:num->num->bool) (m:num) (n:num)) [2]
  proof
    assume !(m:num) (n:num).
               (P:num->num->bool) (m:num) (n:num)
               ==> (P:num->num->bool) (n:num) ((m:num) + (n:num)) [3];
    assume !(m:num) (n:num).
               (P:num->num->bool) (m:num) (n:num) =
               (P:num->num->bool) (n:num) (m:num) [4];
    assume !(n:num). (P:num->num->bool) 0 (n:num) [5];
    !(m:num) (n:num). (P:num->num->bool) (m:num) (n:num) [6]
    proof
      let m n be num;
      (!(m'':num) (n':num).
           (m'':num) + (n':num) < (m:num) + (n:num)
           ==> (P:num->num->bool) (m'':num) (n':num))
      ==> (P:num->num->bool) (m:num) (n:num) [7]
      proof
        assume !(m'':num) (n':num).
                   (m'':num) + (n':num) < (m:num) + (n:num)
                   ==> (P:num->num->bool) (m'':num) (n':num) [8];
        (m:num) = 0 ==> (P:num->num->bool) (m:num) (n:num) [9]
        proof
          assume (m:num) = 0 [10];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,4,3,8,10;
        ~((m:num) = 0) ==> (P:num->num->bool) (m:num) (n:num) [11]
        proof
          assume ~((m:num) = 0) [12];
          (n:num) = 0 ==> (P:num->num->bool) (m:num) (n:num) [13]
          proof
            assume (n:num) = 0 [14];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,4,3,8,12,14;
          ~((n:num) = 0) ==> (P:num->num->bool) (m:num) (n:num) [15]
          proof
            assume ~((n:num) = 0) [16];
            !(p:num).
                ~((p:num) + (m:num) = 0)
                ==> ~((m:num) = 0)
                ==> (!(m'':num) (n':num).
                         (m'':num) + (n':num) <
                         (m:num) + (p:num) + (m:num)
                         ==> (P:num->num->bool) (m'':num) (n':num))
                ==> (P:num->num->bool) (m:num) ((p:num) + (m:num)) [17]
            proof
              let p be num;
              assume ~((p:num) + (m:num) = 0) [18];
              assume ~((m:num) = 0) [19];
              assume !(m'':num) (n':num).
                       (m'':num) + (n':num) <
                       (m:num) + (p:num) + (m:num)
                       ==> (P:num->num->bool) (m'':num) (n':num) [20];
              (p:num) + (m:num) < (m:num) + (p:num) + (m:num) [21]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_ARITH_TAC),5,4,3,19,18;
              (P:num->num->bool) (p:num) (m:num) [22]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),5,4,3,20,19,18,21;
              (P:num->num->bool) (m:num) ((p:num) + (m:num)) [23]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (ASSUME (parse_term "!m n:num. P m n ==> P n (m + n)"))),5,4,3,20,19,18,22;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ALL_TAC),5,4,3,20,19,18,23;
            (?(d:num). (n:num) = (d:num) + (m:num))
            ==> (P:num->num->bool) (m:num) (n:num) [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "p:num") SUBST_ALL_TAC)),5,4,3,8,12,16,17;
            (?(d:num). (n:num) = (m:num) + (d:num))
            ==> (P:num->num->bool) (m:num) (n:num) [25]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),5,4,3,8,12,16,24;
            (m:num) <= (n:num) ==> (P:num->num->bool) (m:num) (n:num) [26]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LE_EXISTS]),5,4,3,8,12,16,25;
            !(p:num).
                ~((n:num) = 0)
                ==> ~((p:num) + (n:num) = 0)
                ==> (!(m'':num) (n':num).
                         (m'':num) + (n':num) <
                         ((p:num) + (n:num)) + (n:num)
                         ==> (P:num->num->bool) (m'':num) (n':num))
                ==> (P:num->num->bool) ((p:num) + (n:num)) (n:num) [27]
            proof
              let p be num;
              assume ~((n:num) = 0) [28];
              assume ~((p:num) + (n:num) = 0) [29];
              assume !(m'':num) (n':num).
                     (m'':num) + (n':num) < ((p:num) + (n:num)) + (n:num)
                     ==> (P:num->num->bool) (m'':num) (n':num) [30];
              (p:num) + (n:num) < ((p:num) + (n:num)) + (n:num) [31]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_ARITH_TAC),5,4,3,29,28;
              (P:num->num->bool) (p:num) (n:num) [32]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),5,4,3,30,29,28,31;
              (P:num->num->bool) (n:num) ((p:num) + (n:num)) [33]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (ASSUME (parse_term "!m n:num. P m n ==> P n (m + n)"))),5,4,3,30,29,28,32;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM (GEN_REWRITE_TAC I) []),5,4,3,30,29,28,33;
            (?(d:num). (m:num) = (d:num) + (n:num))
            ==> (P:num->num->bool) (m:num) (n:num) [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "p:num") SUBST_ALL_TAC)),5,4,3,8,12,16,27;
            (?(d:num). (m:num) = (n:num) + (d:num))
            ==> (P:num->num->bool) (m:num) (n:num) [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),5,4,3,8,12,16,34;
            (n:num) <= (m:num) ==> (P:num->num->bool) (m:num) (n:num) [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LE_EXISTS]),5,4,3,8,12,16,35;
            (P:num->num->bool) (m:num) (n:num) [37]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (DISJ_CASES_THEN MP_TAC (ARITH_RULE (parse_term "m <= n:num \\/ n <= m"))),5,4,3,8,12,16,26,36;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ALL_TAC),5,4,3,8,12,16,37;
          (P:num->num->bool) (m:num) (n:num) [38]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "n = 0")),5,4,3,8,12,13,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC),5,4,3,8,12,38;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "m = 0")),5,4,3,8,9,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (WF_INDUCT_TAC (parse_term "m + n:num")),5,4,3,7;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT GEN_TAC),5,4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The main results; to literally apply integer gcd we need nonnegativity.   *)
(* ------------------------------------------------------------------------- *)

let INT_DIVISORS_RECURRENCE = Miz3_inline.prove
 (`!G a b. G(0) = &0 /\ G(1) = &1 /\
           coprime(a,b) /\ (!n. G(n + 2) = a * G(n + 1) + b * G(n))
           ==> !d m n. d divides (G m) /\ d divides (G n) <=>
                       d divides G(gcd(m,n))`,
  ("@binding:Examples/gcdrecurrence.ml:34:4:INT_DIVISORS_RECURRENCE:0", {miz|!(G:num->int) (a:int) (b:int).
    (G:num->int) 0 = (int_of_num:num->int)0 /\
    (G:num->int) 1 = (int_of_num:num->int)1 /\
    (int_coprime:int#int->bool) ((a:int),(b:int)) /\
    (!(n:num).
         (G:num->int) ((n:num) + 2) =
         (int_add:int->int->int)
         ((int_mul:int->int->int) (a:int) ((G:num->int) ((n:num) + 1)))
         ((int_mul:int->int->int) (b:int) ((G:num->int) (n:num))))
    ==> (!(d:int) (m:num) (n:num).
             ((int_divides:int->int->bool) (d:int)
              ((G:num->int) (m:num)) /\
              (int_divides:int->int->bool) (d:int)
              ((G:num->int) (n:num))) =
             (int_divides:int->int->bool) (d:int)
             ((G:num->int) ((num_gcd:num#num->num) ((m:num),(n:num))))) [1]
proof
  !(a:int) (b:int) (G:num->int).
      (G:num->int) 0 = (int_of_num:num->int)0 /\
      (G:num->int) 1 = (int_of_num:num->int)1 /\
      (int_coprime:int#int->bool) ((a:int),(b:int)) /\
      (!(n:num).
           (G:num->int) ((n:num) + 2) =
           (int_add:int->int->int)
           ((int_mul:int->int->int) (a:int)
           ((G:num->int) ((n:num) + 1)))
           ((int_mul:int->int->int) (b:int) ((G:num->int) (n:num))))
      ==> (!(d:int) (m:num) (n:num).
               ((int_divides:int->int->bool) (d:int)
                ((G:num->int) (m:num)) /\
                (int_divides:int->int->bool) (d:int)
                ((G:num->int) (n:num))) =
               (int_divides:int->int->bool) (d:int)
               ((G:num->int)
               ((num_gcd:num#num->num) ((m:num),(n:num))))) [2]
  proof
    let a b be int;
    let G be num->int;
    (!(n:num).
         (G:num->int) ((n:num) + 2) =
         (int_add:int->int->int)
         ((int_mul:int->int->int) (a:int) ((G:num->int) ((n:num) + 1)))
         ((int_mul:int->int->int) (b:int) ((G:num->int) (n:num))))
    ==> (int_coprime:int#int->bool) ((a:int),(b:int))
    ==> (G:num->int) 1 = (int_of_num:num->int)1
    ==> (G:num->int) 0 = (int_of_num:num->int)0
    ==> (!(d:int) (m:num) (n:num).
             ((int_divides:int->int->bool) (d:int)
              ((G:num->int) (m:num)) /\
              (int_divides:int->int->bool) (d:int)
              ((G:num->int) (n:num))) =
             (int_divides:int->int->bool) (d:int)
             ((G:num->int) ((num_gcd:num#num->num) ((m:num),(n:num))))) [3]
    proof
      assume !(n:num).
                 (G:num->int) ((n:num) + 2) =
                 (int_add:int->int->int)
                 ((int_mul:int->int->int) (a:int)
                 ((G:num->int) ((n:num) + 1)))
                 ((int_mul:int->int->int) (b:int)
                 ((G:num->int) (n:num))) [4];
      assume (int_coprime:int#int->bool) ((a:int),(b:int)) [5];
      assume (G:num->int) 1 = (int_of_num:num->int)1 [6];
      assume (G:num->int) 0 = (int_of_num:num->int)0 [7];
      (G:num->int) 0 = (int_of_num:num->int)0
      ==> (G:num->int) 1 = (int_of_num:num->int)1
      ==> (int_coprime:int#int->bool) ((a:int),(b:int))
      ==> (!(n:num).
               (G:num->int) ((n:num) + 2) =
               (int_add:int->int->int)
               ((int_mul:int->int->int) (a:int)
               ((G:num->int) ((n:num) + 1)))
               ((int_mul:int->int->int) (b:int) ((G:num->int) (n:num))))
      ==> (int_coprime:int#int->bool) ((int_of_num:num->int)1,(b:int)) [8]
        from NUMBER_TAC;
      (int_coprime:int#int->bool) ((int_of_num:num->int)1,(b:int)) [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),7,6,5,4,8;
      (int_coprime:int#int->bool) ((G:num->int) (0 + 1),(b:int)) [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ARITH; ARITH_RULE (parse_term "SUC n + 1 = n + 2")]),7,6,5,4,9;
      !(n:num).
          (int_coprime:int#int->bool)
          ((G:num->int) ((n:num) + 1),(b:int))
          ==> (int_coprime:int#int->bool)
              ((G:num->int) ((SUC:num->num) (n:num) + 1),(b:int)) [11]
      proof
        let n be num;
        assume (int_coprime:int#int->bool)
               ((G:num->int) ((n:num) + 1),(b:int)) [12];
        (G:num->int) 0 = (int_of_num:num->int)0
        ==> (G:num->int) 1 = (int_of_num:num->int)1
        ==> (int_coprime:int#int->bool) ((a:int),(b:int))
        ==> (!(n:num).
                 (G:num->int) ((n:num) + 2) =
                 (int_add:int->int->int)
                 ((int_mul:int->int->int) (a:int)
                 ((G:num->int) ((n:num) + 1)))
                 ((int_mul:int->int->int) (b:int)
                 ((G:num->int) (n:num))))
        ==> (int_coprime:int#int->bool)
            ((G:num->int) ((n:num) + 1),(b:int))
        ==> (int_coprime:int#int->bool)
            ((int_add:int->int->int)
             ((int_mul:int->int->int) (a:int)
             ((G:num->int) ((n:num) + 1)))
             ((int_mul:int->int->int) (b:int) ((G:num->int) (n:num))),
             (b:int)) [13] from NUMBER_TAC;
        (int_coprime:int#int->bool)
        ((int_add:int->int->int)
         ((int_mul:int->int->int) (a:int) ((G:num->int) ((n:num) + 1)))
         ((int_mul:int->int->int) (b:int) ((G:num->int) (n:num))),
         (b:int)) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),7,6,5,4,12,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ARITH; ARITH_RULE (parse_term "SUC n + 1 = n + 2")]),7,6,5,4,12,14;
      !(n:num).
          (int_coprime:int#int->bool)
          ((G:num->int) ((n:num) + 1),(b:int)) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (INDUCT_TAC),7,6,5,4,10,11;
      (!(n:num).
           (int_coprime:int#int->bool)
           ((G:num->int) ((n:num) + 1),(b:int)))
      ==> (!(d:int) (m:num) (n:num).
               ((int_divides:int->int->bool) (d:int)
                ((G:num->int) (m:num)) /\
                (int_divides:int->int->bool) (d:int)
                ((G:num->int) (n:num))) =
               (int_divides:int->int->bool) (d:int)
               ((G:num->int)
               ((num_gcd:num#num->num) ((m:num),(n:num))))) [16]
      proof
        assume !(n:num).
                   (int_coprime:int#int->bool)
                   ((G:num->int) ((n:num) + 1),(b:int)) [17];
        (int_coprime:int#int->bool)
        ((int_of_num:num->int)1,(int_of_num:num->int)0) [18]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (NUMBER_TAC),7,6,5,4,17;
        (int_coprime:int#int->bool)
        ((G:num->int) (0 + 1),(G:num->int) 0) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ARITH]),7,6,5,4,17,18;
        !(n:num).
            (int_coprime:int#int->bool)
            ((G:num->int) ((n:num) + 1),(G:num->int) (n:num))
            ==> (int_coprime:int#int->bool)
                ((G:num->int) ((SUC:num->num) (n:num) + 1),
                 (G:num->int) ((SUC:num->num) (n:num))) [20]
        proof
          let n be num;
          assume (int_coprime:int#int->bool)
                 ((G:num->int) ((n:num) + 1),(G:num->int) (n:num)) [21];
          (G:num->int) ((n:num) + 2) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) (a:int)
          ((G:num->int) ((n:num) + 1)))
          ((int_mul:int->int->int) (b:int) ((G:num->int) (n:num)))
          ==> (int_coprime:int#int->bool)
              ((G:num->int) ((n:num) + 1),(b:int))
          ==> (int_coprime:int#int->bool)
              ((G:num->int) ((SUC:num->num) (n:num) + 1),
               (G:num->int) ((SUC:num->num) (n:num))) [22]
          proof
            assume (G:num->int) ((n:num) + 2) =
                   (int_add:int->int->int)
                   ((int_mul:int->int->int) (a:int)
                   ((G:num->int) ((n:num) + 1)))
                   ((int_mul:int->int->int) (b:int)
                   ((G:num->int) (n:num))) [23];
            assume (int_coprime:int#int->bool)
                   ((G:num->int) ((n:num) + 1),(b:int)) [24];
            (G:num->int) 0 = (int_of_num:num->int)0
            ==> (G:num->int) 1 = (int_of_num:num->int)1
            ==> (int_coprime:int#int->bool) ((a:int),(b:int))
            ==> (int_coprime:int#int->bool)
                ((G:num->int) ((n:num) + 1),(G:num->int) (n:num))
            ==> (int_coprime:int#int->bool)
                ((G:num->int) ((n:num) + 1),(b:int))
            ==> (G:num->int) ((n:num) + 2) =
                (int_add:int->int->int)
                ((int_mul:int->int->int) (a:int)
                ((G:num->int) ((n:num) + 1)))
                ((int_mul:int->int->int) (b:int)
                ((G:num->int) (n:num)))
            ==> (int_coprime:int#int->bool)
                ((int_add:int->int->int)
                 ((int_mul:int->int->int) (a:int)
                 ((G:num->int) ((n:num) + 1)))
                 ((int_mul:int->int->int) (b:int)
                 ((G:num->int) (n:num))),
                 (G:num->int) ((n:num) + 1)) [25] from INTEGER_TAC;
            (int_coprime:int#int->bool)
            ((int_add:int->int->int)
             ((int_mul:int->int->int) (a:int)
             ((G:num->int) ((n:num) + 1)))
             ((int_mul:int->int->int) (b:int) ((G:num->int) (n:num))),
             (G:num->int) ((n:num) + 1)) [26]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),7,6,5,21,24,23,25;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ADD1; ARITH_RULE (parse_term "(n + 1) + 1 = n + 2")]),7,6,5,21,24,23,26;
          (int_coprime:int#int->bool)
          ((G:num->int) ((SUC:num->num) (n:num) + 1),
           (G:num->int) ((SUC:num->num) (n:num))) [27]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM ((o) ASSUME_TAC (SPEC (parse_term "n:num"))))),7,6,5,4,17,21,22;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ALL_TAC),7,6,5,4,17,21,27;
        !(n:num).
            (int_coprime:int#int->bool)
            ((G:num->int) ((n:num) + 1),(G:num->int) (n:num)) [28]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (INDUCT_TAC),7,6,5,4,17,19,20;
        (!(n:num).
             (int_coprime:int#int->bool)
             ((G:num->int) ((n:num) + 1),(G:num->int) (n:num)))
        ==> (!(d:int) (m:num) (n:num).
                 ((int_divides:int->int->bool) (d:int)
                  ((G:num->int) (m:num)) /\
                  (int_divides:int->int->bool) (d:int)
                  ((G:num->int) (n:num))) =
                 (int_divides:int->int->bool) (d:int)
                 ((G:num->int)
                 ((num_gcd:num#num->num) ((m:num),(n:num))))) [29]
        proof
          assume !(n:num).
                     (int_coprime:int#int->bool)
                     ((G:num->int) ((n:num) + 1),(G:num->int) (n:num)) [30];
          !(p:num).
              (G:num->int) ((p:num) + 1) =
              (int_add:int->int->int)
              ((int_mul:int->int->int) ((int_of_num:num->int)1)
              ((G:num->int) ((p:num) + 1)))
              ((int_mul:int->int->int) (b:int)
              ((int_mul:int->int->int) ((int_of_num:num->int)0)
              ((G:num->int) (p:num)))) [31]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (INTEGER_TAC),7,6,5,4,17,30;
          !(p:num).
              (G:num->int) (0 + 1 + (p:num)) =
              (int_add:int->int->int)
              ((int_mul:int->int->int) ((G:num->int) (0 + 1))
              ((G:num->int) ((p:num) + 1)))
              ((int_mul:int->int->int) (b:int)
              ((int_mul:int->int->int) ((G:num->int) 0)
              ((G:num->int) (p:num)))) [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ADD_CLAUSES; ADD_AC]),7,6,5,4,17,30,31;
          !(m:num).
              (!(p:num).
                   (G:num->int) ((m:num) + 1 + (p:num)) =
                   (int_add:int->int->int)
                   ((int_mul:int->int->int)
                    ((G:num->int) ((m:num) + 1))
                   ((G:num->int) ((p:num) + 1)))
                   ((int_mul:int->int->int) (b:int)
                   ((int_mul:int->int->int) ((G:num->int) (m:num))
                   ((G:num->int) (p:num)))))
              ==> (!(p:num).
                       (G:num->int)
                       ((SUC:num->num) (m:num) + 1 + (p:num)) =
                       (int_add:int->int->int)
                       ((int_mul:int->int->int)
                        ((G:num->int) ((SUC:num->num) (m:num) + 1))
                       ((G:num->int) ((p:num) + 1)))
                       ((int_mul:int->int->int) (b:int)
                       ((int_mul:int->int->int)
                        ((G:num->int) ((SUC:num->num) (m:num)))
                       ((G:num->int) (p:num))))) [33]
          proof
            let m be num;
            assume !(p:num).
                       (G:num->int) ((m:num) + 1 + (p:num)) =
                       (int_add:int->int->int)
                       ((int_mul:int->int->int)
                        ((G:num->int) ((m:num) + 1))
                       ((G:num->int) ((p:num) + 1)))
                       ((int_mul:int->int->int) (b:int)
                       ((int_mul:int->int->int) ((G:num->int) (m:num))
                       ((G:num->int) (p:num)))) [34];
            (int_add:int->int->int)
            ((int_mul:int->int->int) (a:int)
            ((int_add:int->int->int)
             ((int_mul:int->int->int) ((G:num->int) ((m:num) + 1))
             ((int_of_num:num->int)1))
            ((int_mul:int->int->int) (b:int)
            ((int_mul:int->int->int) ((G:num->int) (m:num))
            ((int_of_num:num->int)0)))))
            ((int_mul:int->int->int) (b:int) ((G:num->int) (m:num))) =
            (int_add:int->int->int)
            ((int_mul:int->int->int)
             ((int_add:int->int->int)
              ((int_mul:int->int->int) (a:int)
              ((G:num->int) ((m:num) + 1)))
             ((int_mul:int->int->int) (b:int) ((G:num->int) (m:num))))
            ((int_of_num:num->int)1))
            ((int_mul:int->int->int) (b:int)
            ((int_mul:int->int->int) ((G:num->int) ((m:num) + 1))
            ((int_of_num:num->int)0))) [35]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),7,6,5,4,17,30,34;
            (int_add:int->int->int)
            ((int_mul:int->int->int) (a:int)
            ((int_add:int->int->int)
             ((int_mul:int->int->int) ((G:num->int) ((m:num) + 1))
             ((int_of_num:num->int)1))
            ((int_mul:int->int->int) (b:int)
            ((int_mul:int->int->int) ((G:num->int) (m:num))
            ((int_of_num:num->int)0)))))
            ((int_mul:int->int->int) (b:int) ((G:num->int) (m:num))) =
            (int_add:int->int->int)
            ((int_mul:int->int->int)
             ((int_add:int->int->int)
              ((int_mul:int->int->int) (a:int)
              ((G:num->int) ((m:num) + 1)))
             ((int_mul:int->int->int) (b:int) ((G:num->int) (m:num))))
            ((int_of_num:num->int)1))
            ((int_mul:int->int->int) (b:int)
            ((int_mul:int->int->int)
             ((G:num->int) ((SUC:num->num) (m:num)))
            ((int_of_num:num->int)0))) [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD1]),7,6,5,4,17,30,34,35;
            (int_add:int->int->int)
            ((int_mul:int->int->int) (a:int)
            ((int_add:int->int->int)
             ((int_mul:int->int->int) ((G:num->int) ((m:num) + 1))
             ((G:num->int) (0 + 1)))
            ((int_mul:int->int->int) (b:int)
            ((int_mul:int->int->int) ((G:num->int) (m:num))
            ((G:num->int) 0)))))
            ((int_mul:int->int->int) (b:int)
            ((G:num->int) ((m:num) + 0))) =
            (int_add:int->int->int)
            ((int_mul:int->int->int)
             ((int_add:int->int->int)
              ((int_mul:int->int->int) (a:int)
              ((G:num->int) ((m:num) + 1)))
             ((int_mul:int->int->int) (b:int) ((G:num->int) (m:num))))
            ((G:num->int) (0 + 1)))
            ((int_mul:int->int->int) (b:int)
            ((int_mul:int->int->int)
             ((G:num->int) ((SUC:num->num) (m:num)))
            ((G:num->int) 0))) [37]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ARITH; ADD_CLAUSES]),7,6,5,4,17,30,34,36;
            !(p:num).
                (int_add:int->int->int)
                ((int_mul:int->int->int) (a:int)
                ((int_add:int->int->int)
                 ((int_mul:int->int->int) ((G:num->int) ((m:num) + 1))
                 ((G:num->int) ((p:num) + 1)))
                ((int_mul:int->int->int) (b:int)
                ((int_mul:int->int->int) ((G:num->int) (m:num))
                ((G:num->int) (p:num))))))
                ((int_mul:int->int->int) (b:int)
                ((G:num->int) ((m:num) + (p:num)))) =
                (int_add:int->int->int)
                ((int_mul:int->int->int)
                 ((int_add:int->int->int)
                  ((int_mul:int->int->int) (a:int)
                  ((G:num->int) ((m:num) + 1)))
                 ((int_mul:int->int->int) (b:int)
                 ((G:num->int) (m:num))))
                ((G:num->int) ((p:num) + 1)))
                ((int_mul:int->int->int) (b:int)
                ((int_mul:int->int->int)
                 ((G:num->int) ((SUC:num->num) (m:num)))
                ((G:num->int) (p:num))))
                ==> (int_add:int->int->int)
                    ((int_mul:int->int->int) (a:int)
                    ((int_add:int->int->int)
                     ((int_mul:int->int->int)
                      ((G:num->int) ((m:num) + 1))
                     ((G:num->int) ((SUC:num->num) (p:num) + 1)))
                    ((int_mul:int->int->int) (b:int)
                    ((int_mul:int->int->int) ((G:num->int) (m:num))
                    ((G:num->int) ((SUC:num->num) (p:num)))))))
                    ((int_mul:int->int->int) (b:int)
                    ((G:num->int) ((m:num) + (SUC:num->num) (p:num)))) =
                    (int_add:int->int->int)
                    ((int_mul:int->int->int)
                     ((int_add:int->int->int)
                      ((int_mul:int->int->int) (a:int)
                      ((G:num->int) ((m:num) + 1)))
                     ((int_mul:int->int->int) (b:int)
                     ((G:num->int) (m:num))))
                    ((G:num->int) ((SUC:num->num) (p:num) + 1)))
                    ((int_mul:int->int->int) (b:int)
                    ((int_mul:int->int->int)
                     ((G:num->int) ((SUC:num->num) (m:num)))
                    ((G:num->int) ((SUC:num->num) (p:num))))) [38]
            proof
              let p be num;
              assume (int_add:int->int->int)
                     ((int_mul:int->int->int) (a:int)
                     ((int_add:int->int->int)
                     ((int_mul:int->int->int) ((G:num->int) ((m:num) + 1))
                     ((G:num->int) ((p:num) + 1)))
                     ((int_mul:int->int->int) (b:int)
                     ((int_mul:int->int->int) ((G:num->int) (m:num))
                     ((G:num->int) (p:num))))))
                     ((int_mul:int->int->int) (b:int)
                     ((G:num->int) ((m:num) + (p:num)))) =
                     (int_add:int->int->int)
                     ((int_mul:int->int->int)
                     ((int_add:int->int->int)
                     ((int_mul:int->int->int) (a:int)
                     ((G:num->int) ((m:num) + 1)))
                     ((int_mul:int->int->int) (b:int) ((G:num->int) (m:num))))
                     ((G:num->int) ((p:num) + 1)))
                     ((int_mul:int->int->int) (b:int)
                     ((int_mul:int->int->int)
                     ((G:num->int) ((SUC:num->num) (m:num)))
                     ((G:num->int) (p:num)))) [39];
              (int_add:int->int->int)
              ((int_mul:int->int->int) (a:int)
              ((int_add:int->int->int)
               ((int_mul:int->int->int) ((G:num->int) ((m:num) + 1))
               ((int_add:int->int->int)
                ((int_mul:int->int->int) (a:int)
                ((G:num->int) ((p:num) + 1)))
               ((int_mul:int->int->int) (b:int) ((G:num->int) (p:num)))))
              ((int_mul:int->int->int) (b:int)
              ((int_mul:int->int->int) ((G:num->int) (m:num))
              ((G:num->int) ((p:num) + 1))))))
              ((int_mul:int->int->int) (b:int)
              ((int_add:int->int->int)
               ((int_mul:int->int->int) ((G:num->int) ((m:num) + 1))
               ((G:num->int) ((p:num) + 1)))
              ((int_mul:int->int->int) (b:int)
              ((int_mul:int->int->int) ((G:num->int) (m:num))
              ((G:num->int) (p:num)))))) =
              (int_add:int->int->int)
              ((int_mul:int->int->int)
               ((int_add:int->int->int)
                ((int_mul:int->int->int) (a:int)
                ((G:num->int) ((m:num) + 1)))
               ((int_mul:int->int->int) (b:int) ((G:num->int) (m:num))))
              ((int_add:int->int->int)
               ((int_mul:int->int->int) (a:int)
               ((G:num->int) ((p:num) + 1)))
              ((int_mul:int->int->int) (b:int) ((G:num->int) (p:num)))))
              ((int_mul:int->int->int) (b:int)
              ((int_mul:int->int->int) ((G:num->int) ((m:num) + 1))
              ((G:num->int) ((p:num) + 1)))) [40]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),7,6,5,4,17,30,34,39;
              (int_add:int->int->int)
              ((int_mul:int->int->int) (a:int)
              ((int_add:int->int->int)
               ((int_mul:int->int->int) ((G:num->int) ((m:num) + 1))
               ((int_add:int->int->int)
                ((int_mul:int->int->int) (a:int)
                ((G:num->int) ((p:num) + 1)))
               ((int_mul:int->int->int) (b:int) ((G:num->int) (p:num)))))
              ((int_mul:int->int->int) (b:int)
              ((int_mul:int->int->int) ((G:num->int) (m:num))
              ((G:num->int) ((SUC:num->num) (p:num)))))))
              ((int_mul:int->int->int) (b:int)
              ((int_add:int->int->int)
               ((int_mul:int->int->int) ((G:num->int) ((m:num) + 1))
               ((G:num->int) ((p:num) + 1)))
              ((int_mul:int->int->int) (b:int)
              ((int_mul:int->int->int) ((G:num->int) (m:num))
              ((G:num->int) (p:num)))))) =
              (int_add:int->int->int)
              ((int_mul:int->int->int)
               ((int_add:int->int->int)
                ((int_mul:int->int->int) (a:int)
                ((G:num->int) ((m:num) + 1)))
               ((int_mul:int->int->int) (b:int) ((G:num->int) (m:num))))
              ((int_add:int->int->int)
               ((int_mul:int->int->int) (a:int)
               ((G:num->int) ((p:num) + 1)))
              ((int_mul:int->int->int) (b:int) ((G:num->int) (p:num)))))
              ((int_mul:int->int->int) (b:int)
              ((int_mul:int->int->int)
               ((G:num->int) ((SUC:num->num) (m:num)))
              ((G:num->int) ((SUC:num->num) (p:num))))) [41]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD1]),7,6,5,4,17,30,34,39,40;
              (int_add:int->int->int)
              ((int_mul:int->int->int) (a:int)
              ((int_add:int->int->int)
               ((int_mul:int->int->int) ((G:num->int) ((m:num) + 1))
               ((G:num->int) ((p:num) + 1 + 1)))
              ((int_mul:int->int->int) (b:int)
              ((int_mul:int->int->int) ((G:num->int) (m:num))
              ((G:num->int) ((SUC:num->num) (p:num)))))))
              ((int_mul:int->int->int) (b:int)
              ((int_add:int->int->int)
               ((int_mul:int->int->int) ((G:num->int) ((m:num) + 1))
               ((G:num->int) ((p:num) + 1)))
              ((int_mul:int->int->int) (b:int)
              ((int_mul:int->int->int) ((G:num->int) (m:num))
              ((G:num->int) (p:num)))))) =
              (int_add:int->int->int)
              ((int_mul:int->int->int)
               ((int_add:int->int->int)
                ((int_mul:int->int->int) (a:int)
                ((G:num->int) ((m:num) + 1)))
               ((int_mul:int->int->int) (b:int) ((G:num->int) (m:num))))
              ((G:num->int) ((p:num) + 1 + 1)))
              ((int_mul:int->int->int) (b:int)
              ((int_mul:int->int->int)
               ((G:num->int) ((SUC:num->num) (m:num)))
              ((G:num->int) ((SUC:num->num) (p:num))))) [42]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ARITH_RULE (parse_term "SUC(m + 1) = m + 2"); ARITH]),7,6,5,4,17,30,34,39,41;
              (int_add:int->int->int)
              ((int_mul:int->int->int) (a:int)
              ((int_add:int->int->int)
               ((int_mul:int->int->int) ((G:num->int) ((m:num) + 1))
               ((G:num->int) ((SUC:num->num) ((p:num) + 1))))
              ((int_mul:int->int->int) (b:int)
              ((int_mul:int->int->int) ((G:num->int) (m:num))
              ((G:num->int) ((SUC:num->num) (p:num)))))))
              ((int_mul:int->int->int) (b:int)
              ((G:num->int) ((SUC:num->num) ((m:num) + (p:num))))) =
              (int_add:int->int->int)
              ((int_mul:int->int->int)
               ((int_add:int->int->int)
                ((int_mul:int->int->int) (a:int)
                ((G:num->int) ((m:num) + 1)))
               ((int_mul:int->int->int) (b:int) ((G:num->int) (m:num))))
              ((G:num->int) ((SUC:num->num) ((p:num) + 1))))
              ((int_mul:int->int->int) (b:int)
              ((int_mul:int->int->int)
               ((G:num->int) ((SUC:num->num) (m:num)))
              ((G:num->int) ((SUC:num->num) (p:num))))) [43]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ARITH_RULE (parse_term "SUC(m + p) = m + 1 + p")]),7,6,5,4,17,30,34,39,42;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ARITH; ADD_CLAUSES]),7,6,5,4,17,30,34,39,43;
            !(p:num).
                (int_add:int->int->int)
                ((int_mul:int->int->int) (a:int)
                ((int_add:int->int->int)
                 ((int_mul:int->int->int) ((G:num->int) ((m:num) + 1))
                 ((G:num->int) ((p:num) + 1)))
                ((int_mul:int->int->int) (b:int)
                ((int_mul:int->int->int) ((G:num->int) (m:num))
                ((G:num->int) (p:num))))))
                ((int_mul:int->int->int) (b:int)
                ((G:num->int) ((m:num) + (p:num)))) =
                (int_add:int->int->int)
                ((int_mul:int->int->int)
                 ((int_add:int->int->int)
                  ((int_mul:int->int->int) (a:int)
                  ((G:num->int) ((m:num) + 1)))
                 ((int_mul:int->int->int) (b:int)
                 ((G:num->int) (m:num))))
                ((G:num->int) ((p:num) + 1)))
                ((int_mul:int->int->int) (b:int)
                ((int_mul:int->int->int)
                 ((G:num->int) ((SUC:num->num) (m:num)))
                ((G:num->int) (p:num)))) [44]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),7,6,5,4,17,30,34,37,38;
            !(p:num).
                (int_add:int->int->int)
                ((int_mul:int->int->int) (a:int)
                ((G:num->int) (((m:num) + (p:num)) + 1)))
                ((int_mul:int->int->int) (b:int)
                ((G:num->int) ((m:num) + (p:num)))) =
                (int_add:int->int->int)
                ((int_mul:int->int->int)
                 ((int_add:int->int->int)
                  ((int_mul:int->int->int) (a:int)
                  ((G:num->int) ((m:num) + 1)))
                 ((int_mul:int->int->int) (b:int)
                 ((G:num->int) (m:num))))
                ((G:num->int) ((p:num) + 1)))
                ((int_mul:int->int->int) (b:int)
                ((int_mul:int->int->int)
                 ((G:num->int) ((SUC:num->num) (m:num)))
                ((G:num->int) (p:num)))) [45]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ARITH_RULE (parse_term "(m + p) + 1 = m + 1 + p")]),7,6,5,4,17,30,34,44;
            !(p:num).
                (int_add:int->int->int)
                ((int_mul:int->int->int) (a:int)
                ((G:num->int) (((m:num) + (p:num)) + 1)))
                ((int_mul:int->int->int) (b:int)
                ((G:num->int) ((m:num) + (p:num)))) =
                (int_add:int->int->int)
                ((int_mul:int->int->int)
                 ((G:num->int) ((SUC:num->num) (m:num) + 1))
                ((G:num->int) ((p:num) + 1)))
                ((int_mul:int->int->int) (b:int)
                ((int_mul:int->int->int)
                 ((G:num->int) ((SUC:num->num) (m:num)))
                ((G:num->int) (p:num)))) [46]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ARITH_RULE (parse_term "SUC m + 1 = m + 2")]),7,6,5,4,17,30,34,45;
            !(p:num).
                (G:num->int) ((SUC:num->num) (m:num) + 1 + (p:num)) =
                (int_add:int->int->int)
                ((int_mul:int->int->int)
                 ((G:num->int) ((SUC:num->num) (m:num) + 1))
                ((G:num->int) ((p:num) + 1)))
                ((int_mul:int->int->int) (b:int)
                ((int_mul:int->int->int)
                 ((G:num->int) ((SUC:num->num) (m:num)))
                ((G:num->int) (p:num)))) [47]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ARITH_RULE (parse_term "SUC m + 1 + p = (m + p) + 2")]),7,6,5,4,17,30,34,46;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),7,6,5,4,17,30,34,47;
          !(m:num) (p:num).
              (G:num->int) ((m:num) + 1 + (p:num)) =
              (int_add:int->int->int)
              ((int_mul:int->int->int) ((G:num->int) ((m:num) + 1))
              ((G:num->int) ((p:num) + 1)))
              ((int_mul:int->int->int) (b:int)
              ((int_mul:int->int->int) ((G:num->int) (m:num))
              ((G:num->int) (p:num)))) [48]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),7,6,5,4,17,30,32,33;
          (!(m:num) (p:num).
               (G:num->int) ((m:num) + 1 + (p:num)) =
               (int_add:int->int->int)
               ((int_mul:int->int->int) ((G:num->int) ((m:num) + 1))
               ((G:num->int) ((p:num) + 1)))
               ((int_mul:int->int->int) (b:int)
               ((int_mul:int->int->int) ((G:num->int) (m:num))
               ((G:num->int) (p:num)))))
          ==> (!(d:int) (m:num) (n:num).
                   ((int_divides:int->int->bool) (d:int)
                    ((G:num->int) (m:num)) /\
                    (int_divides:int->int->bool) (d:int)
                    ((G:num->int) (n:num))) =
                   (int_divides:int->int->bool) (d:int)
                   ((G:num->int)
                   ((num_gcd:num#num->num) ((m:num),(n:num))))) [49]
          proof
            assume !(m:num) (p:num).
                       (G:num->int) ((m:num) + 1 + (p:num)) =
                       (int_add:int->int->int)
                       ((int_mul:int->int->int)
                        ((G:num->int) ((m:num) + 1))
                       ((G:num->int) ((p:num) + 1)))
                       ((int_mul:int->int->int) (b:int)
                       ((int_mul:int->int->int) ((G:num->int) (m:num))
                       ((G:num->int) (p:num)))) [50];
            !(p:num).
                (int_gcd:int#int->int)
                ((G:num->int) (0 + (p:num)),(G:num->int) 0) =
                (int_gcd:int#int->int)
                ((G:num->int) 0,(G:num->int) (p:num)) [51]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [ADD_CLAUSES; EQT_INTRO (SPEC_ALL INT_GCD_SYM)]),7,6,5,4,17,30,50;
            !(m:num).
                (!(p:num).
                     (int_gcd:int#int->int)
                     ((G:num->int) ((m:num) + (p:num)),
                      (G:num->int) (m:num)) =
                     (int_gcd:int#int->int)
                     ((G:num->int) (m:num),(G:num->int) (p:num)))
                ==> (!(p:num).
                         (int_gcd:int#int->int)
                         ((G:num->int)
                          ((SUC:num->num) (m:num) + (p:num)),
                          (G:num->int) ((SUC:num->num) (m:num))) =
                         (int_gcd:int#int->int)
                         ((G:num->int) ((SUC:num->num) (m:num)),
                          (G:num->int) (p:num))) [52]
            proof
              let m be num;
              assume !(p:num).
                       (int_gcd:int#int->int)
                       ((G:num->int) ((m:num) + (p:num)),
                        (G:num->int) (m:num)) =
                       (int_gcd:int#int->int)
                       ((G:num->int) (m:num),(G:num->int) (p:num)) [53];
              !(p:num).
                  (int_gcd:int#int->int)
                  ((int_add:int->int->int)
                   ((int_mul:int->int->int)
                    ((G:num->int) ((m:num) + 1))
                   ((G:num->int) ((p:num) + 1)))
                   ((int_mul:int->int->int) (b:int)
                   ((int_mul:int->int->int) ((G:num->int) (m:num))
                   ((G:num->int) (p:num)))),
                   (G:num->int) ((m:num) + 1)) =
                  (int_gcd:int#int->int)
                  ((G:num->int) ((m:num) + 1),(G:num->int) (p:num)) [54]
              proof
                let p be num;
                (int_coprime:int#int->bool)
                ((G:num->int) ((m:num) + 1),(G:num->int) (m:num))
                ==> (int_coprime:int#int->bool)
                    ((G:num->int) ((m:num) + 1),(b:int))
                ==> (int_divides:int->int->bool)
                    ((int_gcd:int#int->int)
                    ((int_add:int->int->int)
                     ((int_mul:int->int->int)
                      ((G:num->int) ((m:num) + 1))
                     ((G:num->int) ((p:num) + 1)))
                     ((int_mul:int->int->int) (b:int)
                     ((int_mul:int->int->int) ((G:num->int) (m:num))
                     ((G:num->int) (p:num)))),
                     (G:num->int) ((m:num) + 1)))
                    ((int_gcd:int#int->int)
                    ((G:num->int) ((m:num) + 1),(G:num->int) (p:num))) /\
                    (int_divides:int->int->bool)
                    ((int_gcd:int#int->int)
                    ((G:num->int) ((m:num) + 1),(G:num->int) (p:num)))
                    ((int_gcd:int#int->int)
                    ((int_add:int->int->int)
                     ((int_mul:int->int->int)
                      ((G:num->int) ((m:num) + 1))
                     ((G:num->int) ((p:num) + 1)))
                     ((int_mul:int->int->int) (b:int)
                     ((int_mul:int->int->int) ((G:num->int) (m:num))
                     ((G:num->int) (p:num)))),
                     (G:num->int) ((m:num) + 1))) [55]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (INTEGER_TAC),7,6,5,4,17,30,50,53;
                (int_coprime:int#int->bool)
                ((G:num->int) ((m:num) + 1),(b:int))
                ==> (int_divides:int->int->bool)
                    ((int_gcd:int#int->int)
                    ((int_add:int->int->int)
                     ((int_mul:int->int->int)
                      ((G:num->int) ((m:num) + 1))
                     ((G:num->int) ((p:num) + 1)))
                     ((int_mul:int->int->int) (b:int)
                     ((int_mul:int->int->int) ((G:num->int) (m:num))
                     ((G:num->int) (p:num)))),
                     (G:num->int) ((m:num) + 1)))
                    ((int_gcd:int#int->int)
                    ((G:num->int) ((m:num) + 1),(G:num->int) (p:num))) /\
                    (int_divides:int->int->bool)
                    ((int_gcd:int#int->int)
                    ((G:num->int) ((m:num) + 1),(G:num->int) (p:num)))
                    ((int_gcd:int#int->int)
                    ((int_add:int->int->int)
                     ((int_mul:int->int->int)
                      ((G:num->int) ((m:num) + 1))
                     ((G:num->int) ((p:num) + 1)))
                     ((int_mul:int->int->int) (b:int)
                     ((int_mul:int->int->int) ((G:num->int) (m:num))
                     ((G:num->int) (p:num)))),
                     (G:num->int) ((m:num) + 1))) [56]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPEC (parse_term "m:num")
     (ASSUME (parse_term "!n. coprime(G(n + 1),G n)")))),7,6,5,4,17,30,50,53,55;
                (int_divides:int->int->bool)
                ((int_gcd:int#int->int)
                ((int_add:int->int->int)
                 ((int_mul:int->int->int) ((G:num->int) ((m:num) + 1))
                 ((G:num->int) ((p:num) + 1)))
                 ((int_mul:int->int->int) (b:int)
                 ((int_mul:int->int->int) ((G:num->int) (m:num))
                 ((G:num->int) (p:num)))),
                 (G:num->int) ((m:num) + 1)))
                ((int_gcd:int#int->int)
                ((G:num->int) ((m:num) + 1),(G:num->int) (p:num))) /\
                (int_divides:int->int->bool)
                ((int_gcd:int#int->int)
                ((G:num->int) ((m:num) + 1),(G:num->int) (p:num)))
                ((int_gcd:int#int->int)
                ((int_add:int->int->int)
                 ((int_mul:int->int->int) ((G:num->int) ((m:num) + 1))
                 ((G:num->int) ((p:num) + 1)))
                 ((int_mul:int->int->int) (b:int)
                 ((int_mul:int->int->int) ((G:num->int) (m:num))
                 ((G:num->int) (p:num)))),
                 (G:num->int) ((m:num) + 1))) [57]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPEC (parse_term "m:num") (ASSUME (parse_term "!n. coprime(G(n + 1),b)")))),7,6,5,4,17,30,50,53,56;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [INT_GCD_POS; GSYM INT_DIVIDES_ANTISYM_POS]),7,6,5,4,17,30,50,53,57;
              !(p:num).
                  (int_gcd:int#int->int)
                  ((G:num->int) ((SUC:num->num) ((m:num) + (p:num))),
                   (G:num->int) ((SUC:num->num) (m:num))) =
                  (int_gcd:int#int->int)
                  ((G:num->int) ((SUC:num->num) (m:num)),
                   (G:num->int) (p:num)) [58]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ADD1; ARITH_RULE (parse_term "(m + p) + 1 = m + 1 + p")]),7,6,5,4,17,30,50,53,54;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES; EQT_INTRO (SPEC_ALL INT_GCD_SYM)]),7,6,5,4,17,30,50,53,58;
            !(m:num) (p:num).
                (int_gcd:int#int->int)
                ((G:num->int) ((m:num) + (p:num)),(G:num->int) (m:num)) =
                (int_gcd:int#int->int)
                ((G:num->int) (m:num),(G:num->int) (p:num)) [59]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),7,6,5,4,17,30,50,51,52;
            (!(m:num) (p:num).
                 (int_gcd:int#int->int)
                 ((G:num->int) ((m:num) + (p:num)),
                  (G:num->int) (m:num)) =
                 (int_gcd:int#int->int)
                 ((G:num->int) (m:num),(G:num->int) (p:num)))
            ==> (!(d:int) (m:num) (n:num).
                     ((int_divides:int->int->bool) (d:int)
                      ((G:num->int) (m:num)) /\
                      (int_divides:int->int->bool) (d:int)
                      ((G:num->int) (n:num))) =
                     (int_divides:int->int->bool) (d:int)
                     ((G:num->int)
                     ((num_gcd:num#num->num) ((m:num),(n:num))))) [60]
            proof
              assume !(m:num) (p:num).
                     (int_gcd:int#int->int)
                     ((G:num->int) ((m:num) + (p:num)),(G:num->int) (m:num)) =
                     (int_gcd:int#int->int)
                     ((G:num->int) (m:num),(G:num->int) (p:num)) [61];
              !(d:int) (m:num) (n:num).
                  ((int_divides:int->int->bool) (d:int)
                   ((G:num->int) (m:num)) /\
                   (int_divides:int->int->bool) (d:int)
                   ((G:num->int) (n:num))) =
                  (int_divides:int->int->bool) (d:int)
                  ((G:num->int)
                  ((num_gcd:num#num->num) ((m:num),(n:num)))) [62]
              proof
                let d be int;
                !(n:num).
                    ((int_divides:int->int->bool) (d:int)
                     ((G:num->int) 0) /\
                     (int_divides:int->int->bool) (d:int)
                     ((G:num->int) (n:num))) =
                    (int_divides:int->int->bool) (d:int)
                    ((G:num->int) ((num_gcd:num#num->num) (0,(n:num)))) [63]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [GCD_0; INT_DIVIDES_0]),7,6,5,4,17,30,50,61;
                !(m:num) (n:num).
                    (((int_divides:int->int->bool) (d:int)
                      ((G:num->int) (m:num)) /\
                      (int_divides:int->int->bool) (d:int)
                      ((G:num->int) (n:num))) =
                     (int_divides:int->int->bool) (d:int)
                     ((G:num->int)
                     ((num_gcd:num#num->num) ((m:num),(n:num))))) =
                    ((int_divides:int->int->bool) (d:int)
                     ((G:num->int) (n:num)) /\
                     (int_divides:int->int->bool) (d:int)
                     ((G:num->int) (m:num))) =
                    (int_divides:int->int->bool) (d:int)
                    ((G:num->int)
                    ((num_gcd:num#num->num) ((n:num),(m:num)))) [64]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [GCD_SYM]),7,6,5,4,17,30,50,61;
                !(m:num) (n:num).
                    ((int_divides:int->int->bool) (d:int)
                     ((G:num->int) (m:num)) /\
                     (int_divides:int->int->bool) (d:int)
                     ((G:num->int) (n:num))) =
                    (int_divides:int->int->bool) (d:int)
                    ((G:num->int)
                    ((num_gcd:num#num->num) ((m:num),(n:num))))
                    ==> ((int_divides:int->int->bool) (d:int)
                         ((G:num->int) (n:num)) /\
                         (int_divides:int->int->bool) (d:int)
                         ((G:num->int) ((m:num) + (n:num)))) =
                        (int_divides:int->int->bool) (d:int)
                        ((G:num->int)
                        ((num_gcd:num#num->num)
                        ((n:num),(m:num) + (n:num)))) [65]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [GCD_ADD; INT_DIVIDES_GCD; INT_GCD_SYM; ADD_SYM; GCD_SYM]),7,6,5,4,17,30,50,61;
                (!(n:num).
                     ((int_divides:int->int->bool) (d:int)
                      ((G:num->int) 0) /\
                      (int_divides:int->int->bool) (d:int)
                      ((G:num->int) (n:num))) =
                     (int_divides:int->int->bool) (d:int)
                     ((G:num->int)
                     ((num_gcd:num#num->num) (0,(n:num))))) /\
                (!(m:num) (n:num).
                     (((int_divides:int->int->bool) (d:int)
                       ((G:num->int) (m:num)) /\
                       (int_divides:int->int->bool) (d:int)
                       ((G:num->int) (n:num))) =
                      (int_divides:int->int->bool) (d:int)
                      ((G:num->int)
                      ((num_gcd:num#num->num) ((m:num),(n:num))))) =
                     ((int_divides:int->int->bool) (d:int)
                      ((G:num->int) (n:num)) /\
                      (int_divides:int->int->bool) (d:int)
                      ((G:num->int) (m:num))) =
                     (int_divides:int->int->bool) (d:int)
                     ((G:num->int)
                     ((num_gcd:num#num->num) ((n:num),(m:num))))) /\
                (!(m:num) (n:num).
                     ((int_divides:int->int->bool) (d:int)
                      ((G:num->int) (m:num)) /\
                      (int_divides:int->int->bool) (d:int)
                      ((G:num->int) (n:num))) =
                     (int_divides:int->int->bool) (d:int)
                     ((G:num->int)
                     ((num_gcd:num#num->num) ((m:num),(n:num))))
                     ==> ((int_divides:int->int->bool) (d:int)
                          ((G:num->int) (n:num)) /\
                          (int_divides:int->int->bool) (d:int)
                          ((G:num->int) ((m:num) + (n:num)))) =
                         (int_divides:int->int->bool) (d:int)
                         ((G:num->int)
                         ((num_gcd:num#num->num)
                         ((n:num),(m:num) + (n:num))))) [66]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),7,6,5,4,17,30,50,61,63,64,65;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INDUCT_SPECIAL),7,6,5,4,17,30,50,61,66;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),7,6,5,4,17,30,50,61,62;
            !(d:int) (m:num) (n:num).
                ((int_divides:int->int->bool) (d:int)
                 ((G:num->int) (m:num)) /\
                 (int_divides:int->int->bool) (d:int)
                 ((G:num->int) (n:num))) =
                (int_divides:int->int->bool) (d:int)
                ((G:num->int)
                ((num_gcd:num#num->num) ((m:num),(n:num)))) [67] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!m p:num. gcd(G(m + p),G m) = gcd(G m,G p)")
  ASSUME_TAC),7,6,5,4,17,30,50,59,60;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),7,6,5,4,17,30,50,67;
          !(d:int) (m:num) (n:num).
              ((int_divides:int->int->bool) (d:int)
               ((G:num->int) (m:num)) /\
               (int_divides:int->int->bool) (d:int)
               ((G:num->int) (n:num))) =
              (int_divides:int->int->bool) (d:int)
              ((G:num->int) ((num_gcd:num#num->num) ((m:num),(n:num)))) [68] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!m p. G(m + 1 + p) = G(m + 1) * G(p + 1) + b * G(m) * G(p)")
  ASSUME_TAC),7,6,5,4,17,30,48,49;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ALL_TAC),7,6,5,4,17,30,68;
        !(d:int) (m:num) (n:num).
            ((int_divides:int->int->bool) (d:int)
             ((G:num->int) (m:num)) /\
             (int_divides:int->int->bool) (d:int)
             ((G:num->int) (n:num))) =
            (int_divides:int->int->bool) (d:int)
            ((G:num->int) ((num_gcd:num#num->num) ((m:num),(n:num)))) [69]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!n. coprime(G(n + 1),G n)") ASSUME_TAC),7,6,5,4,17,28,29;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC),7,6,5,4,17,69;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!n. coprime(G(n + 1),b)") ASSUME_TAC),7,6,5,4,15,16;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let INT_GCD_RECURRENCE = Miz3_inline.prove
 (`!G a b. G(0) = &0 /\ G(1) = &1 /\
           coprime(a,b) /\ (!n. G(n + 2) = a * G(n + 1) + b * G(n)) /\
           (!n. &0 <= G n)
           ==> !m n. gcd(G m,G n) = G(gcd(m,n))`,
  ("@binding:Examples/gcdrecurrence.ml:75:4:INT_GCD_RECURRENCE:0", {miz|!(G:num->int) (a:int) (b:int).
    (G:num->int) 0 = (int_of_num:num->int)0 /\
    (G:num->int) 1 = (int_of_num:num->int)1 /\
    (int_coprime:int#int->bool) ((a:int),(b:int)) /\
    (!(n:num).
         (G:num->int) ((n:num) + 2) =
         (int_add:int->int->int)
         ((int_mul:int->int->int) (a:int) ((G:num->int) ((n:num) + 1)))
         ((int_mul:int->int->int) (b:int) ((G:num->int) (n:num)))) /\
    (!(n:num).
         (int_le:int->int->bool) ((int_of_num:num->int)0)
         ((G:num->int) (n:num)))
    ==> (!(m:num) (n:num).
             (int_gcd:int#int->int)
             ((G:num->int) (m:num),(G:num->int) (n:num)) =
             (G:num->int) ((num_gcd:num#num->num) ((m:num),(n:num)))) [1]
proof
  !(a:int) (b:int) (G:num->int).
      (G:num->int) 0 = (int_of_num:num->int)0 /\
      (G:num->int) 1 = (int_of_num:num->int)1 /\
      (int_coprime:int#int->bool) ((a:int),(b:int)) /\
      (!(n:num).
           (G:num->int) ((n:num) + 2) =
           (int_add:int->int->int)
           ((int_mul:int->int->int) (a:int)
           ((G:num->int) ((n:num) + 1)))
           ((int_mul:int->int->int) (b:int) ((G:num->int) (n:num)))) /\
      (!(n:num).
           (int_le:int->int->bool) ((int_of_num:num->int)0)
           ((G:num->int) (n:num)))
      ==> (!(m:num) (n:num).
               (int_gcd:int#int->int)
               ((G:num->int) (m:num),(G:num->int) (n:num)) =
               (G:num->int) ((num_gcd:num#num->num) ((m:num),(n:num)))) [2]
  proof
    let a b be int;
    let G be num->int;
    (G:num->int) 0 = (int_of_num:num->int)0 /\
    (G:num->int) 1 = (int_of_num:num->int)1 /\
    (int_coprime:int#int->bool) ((a:int),(b:int)) /\
    (!(n:num).
         (G:num->int) ((n:num) + 2) =
         (int_add:int->int->int)
         ((int_mul:int->int->int) (a:int) ((G:num->int) ((n:num) + 1)))
         ((int_mul:int->int->int) (b:int) ((G:num->int) (n:num)))) /\
    (!(n:num).
         (int_le:int->int->bool) ((int_of_num:num->int)0)
         ((G:num->int) (n:num)))
    ==> (!(m:num) (n:num).
             (int_gcd:int#int->int)
             ((G:num->int) (m:num),(G:num->int) (n:num)) =
             (G:num->int) ((num_gcd:num#num->num) ((m:num),(n:num)))) [3]
    proof
      assume (G:num->int) 0 = (int_of_num:num->int)0 /\
             (G:num->int) 1 = (int_of_num:num->int)1 /\
             (int_coprime:int#int->bool) ((a:int),(b:int)) /\
             (!(n:num).
                  (G:num->int) ((n:num) + 2) =
                  (int_add:int->int->int)
                  ((int_mul:int->int->int) (a:int)
                  ((G:num->int) ((n:num) + 1)))
                  ((int_mul:int->int->int) (b:int)
                  ((G:num->int) (n:num)))) /\
             (!(n:num).
                  (int_le:int->int->bool) ((int_of_num:num->int)0)
                  ((G:num->int) (n:num))) [4];
      !(m:num) (n:num) (d:int).
          ((int_divides:int->int->bool) (d:int) ((G:num->int) (m:num)) /\
           (int_divides:int->int->bool) (d:int) ((G:num->int) (n:num))) =
          (int_divides:int->int->bool) (d:int)
          ((G:num->int) ((num_gcd:num#num->num) ((m:num),(n:num)))) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [INT_DIVISORS_RECURRENCE]),4;
      !(m:num) (n:num).
          (int_divides:int->int->bool)
          ((int_gcd:int#int->int)
          ((G:num->int) (m:num),(G:num->int) (n:num)))
          ((G:num->int) ((num_gcd:num#num->num) ((m:num),(n:num)))) /\
          (int_divides:int->int->bool)
          ((G:num->int) ((num_gcd:num#num->num) ((m:num),(n:num))))
          ((int_gcd:int#int->int)
          ((G:num->int) (m:num),(G:num->int) (n:num))) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_DIVIDES_ANTISYM_DIVISORS; INT_DIVIDES_GCD]),4,5;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [GSYM INT_DIVIDES_ANTISYM_POS; INT_GCD_POS]),4,6;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Natural number variants of the same results.                              *)
(* ------------------------------------------------------------------------- *)

let GCD_RECURRENCE = Miz3_inline.prove
 (`!G a b. G(0) = 0 /\ G(1) = 1 /\
           coprime(a,b) /\ (!n. G(n + 2) = a * G(n + 1) + b * G(n))
           ==> !m n. gcd(G m,G n) = G(gcd(m,n))`,
  ("@binding:Examples/gcdrecurrence.ml:89:4:GCD_RECURRENCE:0", {miz|!(G:num->num) (a:num) (b:num).
    (G:num->num) 0 = 0 /\
    (G:num->num) 1 = 1 /\
    (num_coprime:num#num->bool) ((a:num),(b:num)) /\
    (!(n:num).
         (G:num->num) ((n:num) + 2) =
         (a:num) * (G:num->num) ((n:num) + 1) +
         (b:num) * (G:num->num) (n:num))
    ==> (!(m:num) (n:num).
             (num_gcd:num#num->num)
             ((G:num->num) (m:num),(G:num->num) (n:num)) =
             (G:num->num) ((num_gcd:num#num->num) ((m:num),(n:num)))) [1]
proof
  !(a:num) (b:num) (m:num) (n:num) (G:num->num).
      (!(n:num).
           (G:num->num) ((n:num) + 2) =
           (a:num) * (G:num->num) ((n:num) + 1) +
           (b:num) * (G:num->num) (n:num))
      ==> (num_coprime:num#num->bool) ((a:num),(b:num))
      ==> (G:num->num) 1 = 1
      ==> (G:num->num) 0 = 0
      ==> (num_gcd:num#num->num)
          ((G:num->num) (m:num),(G:num->num) (n:num)) =
          (G:num->num) ((num_gcd:num#num->num) ((m:num),(n:num))) [2]
  proof
    let a b m n be num;
    let G be num->num;
    assume !(n:num).
               (G:num->num) ((n:num) + 2) =
               (a:num) * (G:num->num) ((n:num) + 1) +
               (b:num) * (G:num->num) (n:num) [3];
    assume (num_coprime:num#num->bool) ((a:num),(b:num)) [4];
    assume (G:num->num) 1 = 1 [5];
    assume (G:num->num) 0 = 0 [6];
    ((int_coprime:int#int->bool)
     ((int_of_num:num->int)(a:num),(int_of_num:num->int)(b:num)) /\
     (!(n:num).
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          ((int_of_num:num->int)((G:num->num) (n:num))))
     ==> (!(m:num) (n:num).
              (int_gcd:int#int->int)
              ((int_of_num:num->int)((G:num->num) (m:num)),
               (int_of_num:num->int)((G:num->num) (n:num))) =
              (int_of_num:num->int)((G:num->num)
                                   ((num_gcd:num#num->num)
                                   ((m:num),(n:num))))))
    ==> (num_gcd:num#num->num)
        ((G:num->num) (m:num),(G:num->num) (n:num)) =
        (G:num->num) ((num_gcd:num#num->num) ((m:num),(n:num))) [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [GSYM num_coprime; INT_POS; GSYM NUM_GCD; INT_OF_NUM_EQ]),6,5,4,3;
    (((int_of_num:num->int) o (G:num->num)) 0 = (int_of_num:num->int)0 /\
     ((int_of_num:num->int) o (G:num->num)) 1 = (int_of_num:num->int)1 /\
     (int_coprime:int#int->bool)
     ((int_of_num:num->int)(a:num),(int_of_num:num->int)(b:num)) /\
     (!(n:num).
          ((int_of_num:num->int) o (G:num->num)) ((n:num) + 2) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) ((int_of_num:num->int)(a:num))
          (((int_of_num:num->int) o (G:num->num)) ((n:num) + 1)))
          ((int_mul:int->int->int) ((int_of_num:num->int)(b:num))
          (((int_of_num:num->int) o (G:num->num)) (n:num)))) /\
     (!(n:num).
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          (((int_of_num:num->int) o (G:num->num)) (n:num)))
     ==> (!(m:num) (n:num).
              (int_gcd:int#int->int)
              (((int_of_num:num->int) o (G:num->num)) (m:num),
               ((int_of_num:num->int) o (G:num->num)) (n:num)) =
              ((int_of_num:num->int) o (G:num->num))
              ((num_gcd:num#num->num) ((m:num),(n:num)))))
    ==> (num_gcd:num#num->num)
        ((G:num->num) (m:num),(G:num->num) (n:num)) =
        (G:num->num) ((num_gcd:num#num->num) ((m:num),(n:num))) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [o_THM; GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL]),6,5,4,3,7;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "& o (G:num->num)";
     parse_term "&a:int";
     parse_term "&b:int"] INT_GCD_RECURRENCE)),6,5,4,3,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let DIVISORS_RECURRENCE = Miz3_inline.prove
 (`!G a b. G(0) = 0 /\ G(1) = 1 /\
           coprime(a,b) /\ (!n. G(n + 2) = a * G(n + 1) + b * G(n))
           ==> !d m n. d divides (G m) /\ d divides (G n) <=>
                       d divides G(gcd(m,n))`,
  ("@binding:Examples/gcdrecurrence.ml:99:4:DIVISORS_RECURRENCE:0", {miz|!(G:num->num) (a:num) (b:num).
    (G:num->num) 0 = 0 /\
    (G:num->num) 1 = 1 /\
    (num_coprime:num#num->bool) ((a:num),(b:num)) /\
    (!(n:num).
         (G:num->num) ((n:num) + 2) =
         (a:num) * (G:num->num) ((n:num) + 1) +
         (b:num) * (G:num->num) (n:num))
    ==> (!(d:num) (m:num) (n:num).
             ((num_divides:num->num->bool) (d:num)
              ((G:num->num) (m:num)) /\
              (num_divides:num->num->bool) (d:num)
              ((G:num->num) (n:num))) =
             (num_divides:num->num->bool) (d:num)
             ((G:num->num) ((num_gcd:num#num->num) ((m:num),(n:num))))) [1]
proof
  !(G:num->num) (a:num) (b:num).
      (G:num->num) 0 = 0 /\
      (G:num->num) 1 = 1 /\
      (num_coprime:num#num->bool) ((a:num),(b:num)) /\
      (!(n:num).
           (G:num->num) ((n:num) + 2) =
           (a:num) * (G:num->num) ((n:num) + 1) +
           (b:num) * (G:num->num) (n:num))
      ==> (!(d:num) (m:num) (n:num).
               (num_divides:num->num->bool) (d:num)
               ((num_gcd:num#num->num)
               ((G:num->num) (m:num),(G:num->num) (n:num))) =
               (num_divides:num->num->bool) (d:num)
               ((G:num->num)
               ((num_gcd:num#num->num) ((m:num),(n:num))))) [2]
    by MESON_TAC [DIVISORS_EQ; GCD_RECURRENCE];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM DIVIDES_GCD]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Application 1: Mersenne numbers.                                          *)
(* ------------------------------------------------------------------------- *)

let GCD_MERSENNE = Miz3_inline.prove
 (`!m n. gcd(2 EXP m - 1,2 EXP n - 1) = 2 EXP (gcd(m,n)) - 1`,
  ("@binding:Examples/gcdrecurrence.ml:110:4:GCD_MERSENNE:0", {miz|!(m:num) (n:num).
    (num_gcd:num#num->num) (2 EXP (m:num) - 1,2 EXP (n:num) - 1) =
    2 EXP (num_gcd:num#num->num) ((m:num),(n:num)) - 1 [1]
proof
  !(t:int).
      (int_coprime:int#int->bool)
      ((int_sub:int->int->int)
       ((int_mul:int->int->int) (t:int) (t:int))
       ((int_of_num:num->int)1),
       (int_neg:int->int) (t:int)) [2] by INTEGER_TAC;
  (int_coprime:int#int->bool)
  ((int_sub:int->int->int)
   ((int_mul:int->int->int) ((int_of_num:num->int)2)
   ((int_of_num:num->int)2))
   ((int_of_num:num->int)1),
   (int_neg:int->int) ((int_of_num:num->int)2)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "&2"), (parse_term "t:int"))),2;
  (int_coprime:int#int->bool)
  ((int_of_num:num->int)3,(int_neg:int->int) ((int_of_num:num->int)2)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM (INT_REDUCE_CONV (parse_term "&2 * &2 - &1"))]),3;
  !(n:num).
      (int_sub:int->int->int)
      ((int_mul:int->int->int)
       ((int_pow:int->num->int) ((int_of_num:num->int)2) (n:num))
      ((int_of_num:num->int)4))
      ((int_of_num:num->int)1) =
      (int_add:int->int->int)
      ((int_mul:int->int->int) ((int_of_num:num->int)3)
      ((int_sub:int->int->int)
       ((int_mul:int->int->int)
        ((int_pow:int->num->int) ((int_of_num:num->int)2) (n:num))
       ((int_of_num:num->int)2))
      ((int_of_num:num->int)1)))
      ((int_mul:int->int->int)
       ((int_neg:int->int) ((int_of_num:num->int)2))
      ((int_sub:int->int->int)
       ((int_pow:int->num->int) ((int_of_num:num->int)2) (n:num))
      ((int_of_num:num->int)1))) [5] from INT_ARITH_TAC;
  !(n:num).
      (int_le:int->int->bool) ((int_of_num:num->int)1)
      ((int_pow:int->num->int) ((int_of_num:num->int)2) (n:num)) [6]
  proof
    let n be num;
    (int_le:int->int->bool) ((int_of_num:num->int)1)
    ((int_of_num:num->int)2) [7] from INT_ARITH_TAC;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC INT_POW_LE_1),7;
  (int_coprime:int#int->bool)
  ((int_of_num:num->int)3,(int_neg:int->int) ((int_of_num:num->int)2)) /\
  (!(n:num).
       (int_sub:int->int->int)
       ((int_mul:int->int->int)
        ((int_pow:int->num->int) ((int_of_num:num->int)2) (n:num))
       ((int_of_num:num->int)4))
       ((int_of_num:num->int)1) =
       (int_add:int->int->int)
       ((int_mul:int->int->int) ((int_of_num:num->int)3)
       ((int_sub:int->int->int)
        ((int_mul:int->int->int)
         ((int_pow:int->num->int) ((int_of_num:num->int)2) (n:num))
        ((int_of_num:num->int)2))
       ((int_of_num:num->int)1)))
       ((int_mul:int->int->int)
        ((int_neg:int->int) ((int_of_num:num->int)2))
       ((int_sub:int->int->int)
        ((int_pow:int->num->int) ((int_of_num:num->int)2) (n:num))
       ((int_of_num:num->int)1)))) /\
  (!(n:num).
       (int_le:int->int->bool) ((int_of_num:num->int)1)
       ((int_pow:int->num->int) ((int_of_num:num->int)2) (n:num))) [8]
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT CONJ_TAC),4,5,6;
  (int_sub:int->int->int)
  ((int_pow:int->num->int) ((int_of_num:num->int)2) 0)
  ((int_of_num:num->int)1) =
  (int_of_num:num->int)0 /\
  (int_sub:int->int->int)
  ((int_pow:int->num->int) ((int_of_num:num->int)2) 1)
  ((int_of_num:num->int)1) =
  (int_of_num:num->int)1 /\
  (int_coprime:int#int->bool)
  ((int_of_num:num->int)3,(int_neg:int->int) ((int_of_num:num->int)2)) /\
  (!(n:num).
       (int_sub:int->int->int)
       ((int_mul:int->int->int)
        ((int_pow:int->num->int) ((int_of_num:num->int)2) (n:num))
       ((int_pow:int->num->int) ((int_of_num:num->int)2) 2))
       ((int_of_num:num->int)1) =
       (int_add:int->int->int)
       ((int_mul:int->int->int) ((int_of_num:num->int)3)
       ((int_sub:int->int->int)
        ((int_mul:int->int->int)
         ((int_pow:int->num->int) ((int_of_num:num->int)2) (n:num))
        ((int_pow:int->num->int) ((int_of_num:num->int)2) 1))
       ((int_of_num:num->int)1)))
       ((int_mul:int->int->int)
        ((int_neg:int->int) ((int_of_num:num->int)2))
       ((int_sub:int->int->int)
        ((int_pow:int->num->int) ((int_of_num:num->int)2) (n:num))
       ((int_of_num:num->int)1)))) /\
  (!(n:num).
       (int_le:int->int->bool)
       ((int_add:int->int->int) ((int_of_num:num->int)0)
       ((int_of_num:num->int)1))
       ((int_pow:int->num->int) ((int_of_num:num->int)2) (n:num))) [9]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC INT_REDUCE_CONV),8;
  (int_sub:int->int->int)
  ((int_pow:int->num->int) ((int_of_num:num->int)2) 0)
  ((int_of_num:num->int)1) =
  (int_of_num:num->int)0 /\
  (int_sub:int->int->int)
  ((int_pow:int->num->int) ((int_of_num:num->int)2) 1)
  ((int_of_num:num->int)1) =
  (int_of_num:num->int)1 /\
  (int_coprime:int#int->bool)
  ((int_of_num:num->int)3,(int_neg:int->int) ((int_of_num:num->int)2)) /\
  (!(n:num).
       (int_sub:int->int->int)
       ((int_pow:int->num->int) ((int_of_num:num->int)2) ((n:num) + 2))
       ((int_of_num:num->int)1) =
       (int_add:int->int->int)
       ((int_mul:int->int->int) ((int_of_num:num->int)3)
       ((int_sub:int->int->int)
        ((int_pow:int->num->int) ((int_of_num:num->int)2)
        ((n:num) + 1))
       ((int_of_num:num->int)1)))
       ((int_mul:int->int->int)
        ((int_neg:int->int) ((int_of_num:num->int)2))
       ((int_sub:int->int->int)
        ((int_pow:int->num->int) ((int_of_num:num->int)2) (n:num))
       ((int_of_num:num->int)1)))) /\
  (!(n:num).
       (int_le:int->int->bool) ((int_of_num:num->int)0)
       ((int_sub:int->int->int)
        ((int_pow:int->num->int) ((int_of_num:num->int)2) (n:num))
       ((int_of_num:num->int)1))) [10]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_POW_ADD; INT_LE_SUB_LADD]),9;
  ?(a:int) (b:int).
      (int_sub:int->int->int)
      ((int_pow:int->num->int) ((int_of_num:num->int)2) 0)
      ((int_of_num:num->int)1) =
      (int_of_num:num->int)0 /\
      (int_sub:int->int->int)
      ((int_pow:int->num->int) ((int_of_num:num->int)2) 1)
      ((int_of_num:num->int)1) =
      (int_of_num:num->int)1 /\
      (int_coprime:int#int->bool) ((a:int),(b:int)) /\
      (!(n:num).
           (int_sub:int->int->int)
           ((int_pow:int->num->int) ((int_of_num:num->int)2)
           ((n:num) + 2))
           ((int_of_num:num->int)1) =
           (int_add:int->int->int)
           ((int_mul:int->int->int) (a:int)
           ((int_sub:int->int->int)
            ((int_pow:int->num->int) ((int_of_num:num->int)2)
            ((n:num) + 1))
           ((int_of_num:num->int)1)))
           ((int_mul:int->int->int) (b:int)
           ((int_sub:int->int->int)
            ((int_pow:int->num->int) ((int_of_num:num->int)2) (n:num))
           ((int_of_num:num->int)1)))) /\
      (!(n:num).
           (int_le:int->int->bool) ((int_of_num:num->int)0)
           ((int_sub:int->int->int)
            ((int_pow:int->num->int) ((int_of_num:num->int)2) (n:num))
           ((int_of_num:num->int)1))) [11]
    by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY EXISTS_TAC [parse_term "&3"; parse_term "-- &2"]),10;
  !(m:num) (n:num).
      (int_gcd:int#int->int)
      ((int_sub:int->int->int)
       ((int_pow:int->num->int) ((int_of_num:num->int)2) (m:num))
       ((int_of_num:num->int)1),
       (int_sub:int->int->int)
       ((int_pow:int->num->int) ((int_of_num:num->int)2) (n:num))
       ((int_of_num:num->int)1)) =
      (int_sub:int->int->int)
      ((int_pow:int->num->int) ((int_of_num:num->int)2)
      ((num_gcd:num#num->num) ((m:num),(n:num))))
      ((int_of_num:num->int)1) [12]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC INT_GCD_RECURRENCE),11;
qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [GSYM INT_OF_NUM_EQ;
  NUM_GCD;
  GSYM INT_OF_NUM_SUB;
  GSYM INT_OF_NUM_POW;
  EXP_LT_0;
  ARITH;
  ARITH_RULE (parse_term "1 <= n <=> 0 < n")]),12;
|miz}));;

let DIVIDES_MERSENNE = Miz3_inline.prove
 (`!m n. (2 EXP m - 1) divides (2 EXP n - 1) <=> m divides n`,
  ("@binding:Examples/gcdrecurrence.ml:124:4:DIVIDES_MERSENNE:0", {miz|!(m:num) (n:num).
    (num_divides:num->num->bool) (2 EXP (m:num) - 1)
    (2 EXP (n:num) - 1) =
    (num_divides:num->num->bool) (m:num) (n:num) [1]
proof
  let m n be num;
  (2 EXP (num_gcd:num#num->num) ((m:num),(n:num)) - 1 =
   2 EXP (m:num) - 1) =
  (num_gcd:num#num->num) ((m:num),(n:num)) =
  (m:num) [2] by SIMP_TAC
  [EXP_EQ_0;
  EQ_EXP;
  ARITH_EQ;
  ARITH_RULE
    (parse_term "~(x = 0) /\\ ~(y = 0) ==> (x - 1 = y - 1 <=> x = y)")];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [DIVIDES_GCD_LEFT; GCD_MERSENNE]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Application 2: the Fibonacci series.                                      *)
(* ------------------------------------------------------------------------- *)

let fib = define
 `fib 0 = 0 /\ fib 1 = 1 /\ !n. fib(n + 2) = fib(n + 1) + fib(n)`;;

let GCD_FIB = Miz3_inline.prove
 (`!m n. gcd(fib m,fib n) = fib(gcd(m,n))`,
  ("@binding:Examples/gcdrecurrence.ml:138:4:GCD_FIB:0", {miz|!(m:num) (n:num).
    (num_gcd:num#num->num)
    ((fib:num->num) (m:num),(fib:num->num) (n:num)) =
    (fib:num->num) ((num_gcd:num#num->num) ((m:num),(n:num))) [1]
proof
  !(n:num).
      (fib:num->num) ((n:num) + 1) + (fib:num->num) (n:num) =
      1 * (fib:num->num) ((n:num) + 1) + 1 * (fib:num->num) (n:num) [2]
    by ARITH_TAC;
  (fib:num->num) 0 = 0 /\
  (fib:num->num) 1 = 1 /\
  (num_coprime:num#num->bool) (1,1) /\
  (!(n:num).
       (fib:num->num) ((n:num) + 2) =
       1 * (fib:num->num) ((n:num) + 1) + 1 * (fib:num->num) (n:num)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [fib; COPRIME_1]),2;
  ?(a:num) (b:num).
      (fib:num->num) 0 = 0 /\
      (fib:num->num) 1 = 1 /\
      (num_coprime:num#num->bool) ((a:num),(b:num)) /\
      (!(n:num).
           (fib:num->num) ((n:num) + 2) =
           (a:num) * (fib:num->num) ((n:num) + 1) +
           (b:num) * (fib:num->num) (n:num)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT (EXISTS_TAC (parse_term "1"))),3;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GCD_RECURRENCE),4;
|miz}));;

let FIB_EQ_0 = Miz3_inline.prove
 (`!n. fib n = 0 <=> n = 0`,
  ("@binding:Examples/gcdrecurrence.ml:143:4:FIB_EQ_0:0", {miz|!(n:num). ((fib:num->num) (n:num) = 0) = (n:num) = 0 [1]
proof
  ~((fib:num->num) 1 = 0) [2] by REWRITE_TAC [fib; ARITH_EQ];
  ~((fib:num->num) (0 + 1) = 0) [3]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC NUM_REDUCE_CONV),2;
  ((fib:num->num) ((SUC:num->num) 0) = 0) = (SUC:num->num) 0 = 0 /\
  (!(n:num).
       (((fib:num->num) (n:num) = 0) = (n:num) = 0
        ==> ((fib:num->num) ((SUC:num->num) (n:num)) = 0) =
            (SUC:num->num) (n:num) =
            0)
       ==> ((fib:num->num) ((SUC:num->num) (n:num)) = 0) =
           (SUC:num->num) (n:num) =
           0
       ==> ((fib:num->num) ((n:num) + 1) = 0 /\
            (fib:num->num) (n:num) = 0) =
           ((n:num) = 0 /\ 2 = 0)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [ADD1; ADD_EQ_0; ARITH_EQ]),3;
  (((fib:num->num) 0 = 0) = 0 = 0
   ==> ((fib:num->num) ((SUC:num->num) 0) = 0) = (SUC:num->num) 0 = 0) /\
  (!(n:num).
       (((fib:num->num) (n:num) = 0) = (n:num) = 0
        ==> ((fib:num->num) ((SUC:num->num) (n:num)) = 0) =
            (SUC:num->num) (n:num) =
            0)
       ==> ((fib:num->num) ((SUC:num->num) (n:num)) = 0) =
           (SUC:num->num) (n:num) =
           0
       ==> ((fib:num->num) ((SUC:num->num) ((SUC:num->num) (n:num))) =
            0) =
           (SUC:num->num) ((SUC:num->num) (n:num)) =
           0) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [fib; ARITH_RULE (parse_term "SUC(SUC n) = n + 2"); ADD_EQ_0]),4;
  !(n:num).
      ((fib:num->num) (n:num) = 0) = (n:num) = 0
      ==> ((fib:num->num) ((SUC:num->num) (n:num)) = 0) =
          (SUC:num->num) (n:num) =
          0 [6] by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC num_INDUCTION),5;
  ((fib:num->num) 0 = 0) = 0 = 0 /\
  (!(n:num).
       ((fib:num->num) (n:num) = 0) = (n:num) = 0
       ==> ((fib:num->num) ((SUC:num->num) (n:num)) = 0) =
           (SUC:num->num) (n:num) =
           0) [7] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [fib]),6;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC num_INDUCTION),7;
|miz}));;

let FIB_INCREASES_LE = Miz3_inline.prove
 (`!m n. m <= n ==> fib m <= fib n`,
  ("@binding:Examples/gcdrecurrence.ml:151:4:FIB_INCREASES_LE:0", {miz|!(m:num) (n:num).
    (m:num) <= (n:num)
    ==> (fib:num->num) (m:num) <= (fib:num->num) (n:num) [1]
proof
  !(n:num).
      (fib:num->num) (n:num) <= (fib:num->num) ((n:num) + 1)
      ==> (fib:num->num) ((n:num) + 1) <=
          (fib:num->num) ((n:num) + 1) + (fib:num->num) (n:num) [2]
    by ARITH_TAC;
  !(n:num).
      (fib:num->num) (n:num) <= (fib:num->num) ((SUC:num->num) (n:num))
      ==> (fib:num->num) ((SUC:num->num) (n:num)) <=
          (fib:num->num) ((SUC:num->num) ((SUC:num->num) (n:num))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ADD1; fib; ARITH_RULE (parse_term "(n + 1) + 1 = n + 2")]),2;
  (fib:num->num) 0 <= (fib:num->num) ((SUC:num->num) 0) /\
  (!(n:num).
       (fib:num->num) (n:num) <=
       (fib:num->num) ((SUC:num->num) (n:num))
       ==> (fib:num->num) ((SUC:num->num) (n:num)) <=
           (fib:num->num) ((SUC:num->num) ((SUC:num->num) (n:num)))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [fib; ARITH]),3;
  !(n:num).
      (fib:num->num) (n:num) <= (fib:num->num) ((SUC:num->num) (n:num)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC num_INDUCTION),4;
  (!(x:num). (fib:num->num) (x:num) <= (fib:num->num) (x:num)) /\
  (!(x:num) (y:num) (z:num).
       (fib:num->num) (x:num) <= (fib:num->num) (y:num) /\
       (fib:num->num) (y:num) <= (fib:num->num) (z:num)
       ==> (fib:num->num) (x:num) <= (fib:num->num) (z:num)) /\
  (!(n:num).
       (fib:num->num) (n:num) <=
       (fib:num->num) ((SUC:num->num) (n:num))) [6]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LE_REFL; LE_TRANS]),5;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC TRANSITIVE_STEPWISE_LE),6;
|miz}));;

let FIB_INCREASES_LT = Miz3_inline.prove
 (`!m n. 2 <= m /\ m < n ==> fib m < fib n`,
  ("@binding:Examples/gcdrecurrence.ml:159:4:FIB_INCREASES_LT:0", {miz|!(m:num) (n:num).
    2 <= (m:num) /\ (m:num) < (n:num)
    ==> (fib:num->num) (m:num) < (fib:num->num) (n:num) [1]
proof
  !(n:num).
      2 <= 0 /\ 0 < (n:num)
      ==> (fib:num->num) 0 < (fib:num->num) (n:num) [2]
    by REWRITE_TAC [ARITH];
  !(m:num).
      (!(n:num).
           2 <= (m:num) /\ (m:num) < (n:num)
           ==> (fib:num->num) (m:num) < (fib:num->num) (n:num))
      ==> (!(n:num).
               2 <= (SUC:num->num) (m:num) /\
               (SUC:num->num) (m:num) < (n:num)
               ==> (fib:num->num) ((SUC:num->num) (m:num)) <
                   (fib:num->num) (n:num)) [3]
  proof
    let m be num;
    assume !(n:num).
               2 <= (m:num) /\ (m:num) < (n:num)
               ==> (fib:num->num) (m:num) < (fib:num->num) (n:num) [4];
    !(n:num).
        (SUC:num->num) (m:num) < (n:num)
        ==> 2 <= (SUC:num->num) (m:num)
        ==> (fib:num->num) ((SUC:num->num) (m:num)) <
            (fib:num->num) (n:num) [5]
    proof
      let n be num;
      assume (SUC:num->num) (m:num) < (n:num) [6];
      assume 2 <= (SUC:num->num) (m:num) [7];
      ~((m:num) = 0) [8]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_ARITH_TAC),4,7,6;
      (fib:num->num) ((SUC:num->num) (m:num)) <
      (fib:num->num) ((m:num) + 2) [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC
  [fib; ADD1; ARITH_RULE (parse_term "m < m + n <=> ~(n = 0)"); FIB_EQ_0]),4,7,6,8;
      (fib:num->num) ((SUC:num->num) (m:num)) <
      (fib:num->num) ((m:num) + 2) /\
      (fib:num->num) ((m:num) + 2) <= (fib:num->num) (n:num) [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC
  [FIB_INCREASES_LE; ARITH_RULE (parse_term "m + 2 <= n <=> SUC m < n")]),4,7,6,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRANS_TAC LTE_TRANS (parse_term "fib(m + 2)")),4,7,6,10;
    !(n:num).
        2 <= (SUC:num->num) (m:num) /\ (SUC:num->num) (m:num) < (n:num)
        ==> (fib:num->num) ((SUC:num->num) (m:num)) <
            (fib:num->num) (n:num) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),4,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ARITH]),4,11;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let FIB_EQ_1 = Miz3_inline.prove
 (`!n. fib n = 1 <=> n = 1 \/ n = 2`,
  ("@binding:Examples/gcdrecurrence.ml:167:4:FIB_EQ_1:0", {miz|!(n:num). ((fib:num->num) (n:num) = 1) = ((n:num) = 1 \/ (n:num) = 2) [1]
proof
  !(n:num).
      (((fib:num->num) (n:num) = 1) = ((n:num) = 1 \/ (n:num) = 2)
       ==> ((fib:num->num) ((SUC:num->num) (n:num)) = 1) =
           ((SUC:num->num) (n:num) = 1 \/ (SUC:num->num) (n:num) = 2))
      ==> ((fib:num->num) ((SUC:num->num) (n:num)) = 1) =
          ((SUC:num->num) (n:num) = 1 \/ (SUC:num->num) (n:num) = 2)
      ==> ((fib:num->num) ((n:num) + 1) = 1 /\ (n:num) = 0) =
          (n:num) + 2 =
          2 [2] by ARITH_TAC;
  !(n:num).
      (((fib:num->num) (n:num) = 1) = ((n:num) = 1 \/ (n:num) = 2)
       ==> ((fib:num->num) ((SUC:num->num) (n:num)) = 1) =
           ((SUC:num->num) (n:num) = 1 \/ (SUC:num->num) (n:num) = 2))
      ==> ((fib:num->num) ((SUC:num->num) (n:num)) = 1) =
          ((SUC:num->num) (n:num) = 1 \/ (SUC:num->num) (n:num) = 2)
      ==> ((fib:num->num) ((n:num) + 1) + (fib:num->num) (n:num) = 1) =
          ((n:num) + 2 = 1 \/ (n:num) + 2 = 2) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [FIB_EQ_0;
  ADD_EQ_0;
  ARITH;
  ARITH_RULE (parse_term "m + n = 1 <=> m = 0 /\\ n = 1 \\/ m = 1 /\\ n = 0")]),2;
  !(n:num).
      (((fib:num->num) (n:num) = 1) = ((n:num) = 1 \/ (n:num) = 2)
       ==> ((fib:num->num) ((SUC:num->num) (n:num)) = 1) =
           ((SUC:num->num) (n:num) = 1 \/ (SUC:num->num) (n:num) = 2))
      ==> ((fib:num->num) ((SUC:num->num) (n:num)) = 1) =
          ((SUC:num->num) (n:num) = 1 \/ (SUC:num->num) (n:num) = 2)
      ==> ((fib:num->num) ((SUC:num->num) ((SUC:num->num) (n:num))) =
           1) =
          ((SUC:num->num) ((SUC:num->num) (n:num)) = 1 \/
           (SUC:num->num) ((SUC:num->num) (n:num)) = 2) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [fib; ARITH_RULE (parse_term "SUC(SUC n) = n + 2")]),3;
  (((fib:num->num) 0 = 1) = (0 = 1 \/ 0 = 2)
   ==> ((fib:num->num) ((SUC:num->num) 0) = 1) =
       ((SUC:num->num) 0 = 1 \/ (SUC:num->num) 0 = 2)) /\
  (!(n:num).
       (((fib:num->num) (n:num) = 1) = ((n:num) = 1 \/ (n:num) = 2)
        ==> ((fib:num->num) ((SUC:num->num) (n:num)) = 1) =
            ((SUC:num->num) (n:num) = 1 \/ (SUC:num->num) (n:num) = 2))
       ==> ((fib:num->num) ((SUC:num->num) (n:num)) = 1) =
           ((SUC:num->num) (n:num) = 1 \/ (SUC:num->num) (n:num) = 2)
       ==> ((fib:num->num) ((SUC:num->num) ((SUC:num->num) (n:num))) =
            1) =
           ((SUC:num->num) ((SUC:num->num) (n:num)) = 1 \/
            (SUC:num->num) ((SUC:num->num) (n:num)) = 2)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [fib; ARITH]),4;
  !(n:num).
      ((fib:num->num) (n:num) = 1) = ((n:num) = 1 \/ (n:num) = 2)
      ==> ((fib:num->num) ((SUC:num->num) (n:num)) = 1) =
          ((SUC:num->num) (n:num) = 1 \/ (SUC:num->num) (n:num) = 2) [6]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC num_INDUCTION),5;
  ((fib:num->num) 0 = 1) = (0 = 1 \/ 0 = 2) /\
  (!(n:num).
       ((fib:num->num) (n:num) = 1) = ((n:num) = 1 \/ (n:num) = 2)
       ==> ((fib:num->num) ((SUC:num->num) (n:num)) = 1) =
           ((SUC:num->num) (n:num) = 1 \/ (SUC:num->num) (n:num) = 2)) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [fib; ARITH]),6;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC num_INDUCTION),7;
|miz}));;

let DIVIDES_FIB = Miz3_inline.prove
 (`!m n. (fib m) divides (fib n) <=> m divides n \/ n = 0 \/ m = 2`,
  ("@binding:Examples/gcdrecurrence.ml:176:4:DIVIDES_FIB:0", {miz|!(m:num) (n:num).
    (num_divides:num->num->bool) ((fib:num->num) (m:num))
    ((fib:num->num) (n:num)) =
    ((num_divides:num->num->bool) (m:num) (n:num) \/
     (n:num) = 0 \/
     (m:num) = 2) [1]
proof
  !(n:num) (m:num).
      (num_divides:num->num->bool) ((fib:num->num) (m:num))
      ((fib:num->num) (n:num)) =
      ((num_divides:num->num->bool) (m:num) (n:num) \/
       (n:num) = 0 \/
       (m:num) = 2) [2]
  proof
    let n m be num;
    (m:num) = 0
    ==> (num_gcd:num#num->num) ((m:num),(n:num)) <= (m:num) \/
        (m:num) = 0
    ==> ((fib:num->num) ((num_gcd:num#num->num) ((m:num),(n:num))) =
         (fib:num->num) (m:num)) =
        ((num_gcd:num#num->num) ((m:num),(n:num)) = (m:num) \/
         (n:num) = 0 \/
         (m:num) = 2) [3]
    proof
      assume (m:num) = 0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [GCD_0; fib; FIB_EQ_0; ARITH]),4;
    ~((m:num) = 0)
    ==> (num_gcd:num#num->num) ((m:num),(n:num)) <= (m:num) \/
        (m:num) = 0
    ==> ((fib:num->num) ((num_gcd:num#num->num) ((m:num),(n:num))) =
         (fib:num->num) (m:num)) =
        ((num_gcd:num#num->num) ((m:num),(n:num)) = (m:num) \/
         (n:num) = 0 \/
         (m:num) = 2) [5]
    proof
      assume ~((m:num) = 0) [6];
      (n:num) = 0
      ==> (num_gcd:num#num->num) ((m:num),(n:num)) <= (m:num)
      ==> ((fib:num->num) ((num_gcd:num#num->num) ((m:num),(n:num))) =
           (fib:num->num) (m:num)) =
          ((num_gcd:num#num->num) ((m:num),(n:num)) = (m:num) \/
           (n:num) = 0 \/
           (m:num) = 2) [7]
      proof
        assume (n:num) = 0 [8];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [GCD_0]),6,8;
      ~((n:num) = 0)
      ==> (num_gcd:num#num->num) ((m:num),(n:num)) <= (m:num)
      ==> ((fib:num->num) ((num_gcd:num#num->num) ((m:num),(n:num))) =
           (fib:num->num) (m:num)) =
          ((num_gcd:num#num->num) ((m:num),(n:num)) = (m:num) \/
           (n:num) = 0 \/
           (m:num) = 2) [9]
      proof
        assume ~((n:num) = 0) [10];
        (num_gcd:num#num->num) ((m:num),(n:num)) = (m:num)
        ==> (num_gcd:num#num->num) ((m:num),(n:num)) <= (m:num)
        ==> ((fib:num->num) ((num_gcd:num#num->num) ((m:num),(n:num))) =
             (fib:num->num) (m:num)) =
            ((num_gcd:num#num->num) ((m:num),(n:num)) = (m:num) \/
             (m:num) = 2) [11]
        proof
          assume (num_gcd:num#num->num) ((m:num),(n:num)) = (m:num) [12];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [LE_LT]),6,10,12;
        ~((num_gcd:num#num->num) ((m:num),(n:num)) = (m:num))
        ==> (num_gcd:num#num->num) ((m:num),(n:num)) <= (m:num)
        ==> ((fib:num->num) ((num_gcd:num#num->num) ((m:num),(n:num))) =
             (fib:num->num) (m:num)) =
            ((num_gcd:num#num->num) ((m:num),(n:num)) = (m:num) \/
             (m:num) = 2) [13]
        proof
          assume ~((num_gcd:num#num->num) ((m:num),(n:num)) = (m:num)) [14];
          (num_gcd:num#num->num) ((m:num),(n:num)) = 0
          ==> (num_gcd:num#num->num) ((m:num),(n:num)) < (m:num)
          ==> ((fib:num->num)
               ((num_gcd:num#num->num) ((m:num),(n:num))) =
               (fib:num->num) (m:num)) =
              (m:num) =
              2 [15]
          proof
            assume (num_gcd:num#num->num) ((m:num),(n:num)) = 0 [16];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [GCD_ZERO]),6,10,14,16;
          ~((num_gcd:num#num->num) ((m:num),(n:num)) = 0)
          ==> (num_gcd:num#num->num) ((m:num),(n:num)) < (m:num)
          ==> ((fib:num->num)
               ((num_gcd:num#num->num) ((m:num),(n:num))) =
               (fib:num->num) (m:num)) =
              (m:num) =
              2 [17]
          proof
            assume ~((num_gcd:num#num->num) ((m:num),(n:num)) = 0) [18];
            (m:num) = (n:num)
            ==> (num_gcd:num#num->num) ((m:num),(n:num)) < (m:num)
            ==> ((fib:num->num)
                 ((num_gcd:num#num->num) ((m:num),(n:num))) =
                 (fib:num->num) (m:num)) =
                (m:num) =
                2 [19]
            proof
              assume (m:num) = (n:num) [20];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [GCD_REFL; LT_REFL]),6,10,14,18,20;
            ~((m:num) = (n:num))
            ==> (num_gcd:num#num->num) ((m:num),(n:num)) < (m:num)
            ==> ((fib:num->num)
                 ((num_gcd:num#num->num) ((m:num),(n:num))) =
                 (fib:num->num) (m:num)) =
                (m:num) =
                2 [21]
            proof
              assume ~((m:num) = (n:num)) [22];
              2 <= (num_gcd:num#num->num) ((m:num),(n:num))
              ==> (num_gcd:num#num->num) ((m:num),(n:num)) < (m:num)
              ==> ((fib:num->num)
                   ((num_gcd:num#num->num) ((m:num),(n:num))) =
                   (fib:num->num) (m:num)) =
                  (m:num) =
                  2 [23]
              proof
                assume 2 <= (num_gcd:num#num->num) ((m:num),(n:num)) [24];
                (2 <= (num_gcd:num#num->num) ((m:num),(n:num)) /\
                 (num_gcd:num#num->num) ((m:num),(n:num)) < (m:num)
                 ==> (fib:num->num)
                     ((num_gcd:num#num->num) ((m:num),(n:num))) <
                     (fib:num->num) (m:num))
                ==> (num_gcd:num#num->num) ((m:num),(n:num)) < (m:num)
                ==> ((fib:num->num)
                     ((num_gcd:num#num->num) ((m:num),(n:num))) =
                     (fib:num->num) (m:num)) =
                    (m:num) =
                    2 [25]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),6,10,14,18,22,24;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "gcd(m:num,n)"; parse_term "m:num"] FIB_INCREASES_LT)),6,10,14,18,22,24,25;
              ~(2 <= (num_gcd:num#num->num) ((m:num),(n:num)))
              ==> (num_gcd:num#num->num) ((m:num),(n:num)) < (m:num)
              ==> ((fib:num->num)
                   ((num_gcd:num#num->num) ((m:num),(n:num))) =
                   (fib:num->num) (m:num)) =
                  (m:num) =
                  2 [26]
              proof
                assume ~(2 <= (num_gcd:num#num->num) ((m:num),(n:num))) [27];
                (num_gcd:num#num->num) ((m:num),(n:num)) = 1
                ==> (num_gcd:num#num->num) ((m:num),(n:num)) < (m:num)
                ==> ((fib:num->num)
                     ((num_gcd:num#num->num) ((m:num),(n:num))) =
                     (fib:num->num) (m:num)) =
                    (m:num) =
                    2 [28]
                proof
                  assume (num_gcd:num#num->num) ((m:num),(n:num)) = 1 [29];
                  1 < (m:num)
                  ==> ((fib:num->num) 1 = (fib:num->num) (m:num)) =
                      (m:num) =
                      2 [30]
                  proof
                    assume 1 < (m:num) [31];
                    ((m:num) = 1 \/ (m:num) = 2) = (m:num) = 2 [32]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),6,10,14,18,22,27,29,31;
                    ((fib:num->num) (m:num) = (fib:num->num) 1) =
                    (m:num) =
                    2 [33]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FIB_EQ_1; fib]),6,10,14,18,22,27,29,31,32;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (LAND_CONV SYM_CONV)),6,10,14,18,22,27,29,31,33;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,10,14,18,22,27,29,30;
                ~((num_gcd:num#num->num) ((m:num),(n:num)) = 1)
                ==> (num_gcd:num#num->num) ((m:num),(n:num)) < (m:num)
                ==> ((fib:num->num)
                     ((num_gcd:num#num->num) ((m:num),(n:num))) =
                     (fib:num->num) (m:num)) =
                    (m:num) =
                    2 [34]
                proof
                  assume ~((num_gcd:num#num->num) ((m:num),(n:num)) =
                           1) [35];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),6,10,14,18,22,27,35;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "gcd(m,n) = 1")),6,10,14,18,22,27,28,34;
              (num_gcd:num#num->num) ((m:num),(n:num)) < (m:num)
              ==> ((fib:num->num)
                   ((num_gcd:num#num->num) ((m:num),(n:num))) =
                   (fib:num->num) (m:num)) =
                  (m:num) =
                  2 [36]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "2 <= gcd(m,n)")),6,10,14,18,22,23,26;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GCD_REFL; LT_REFL]),6,10,14,18,22,36;
            (num_gcd:num#num->num) ((m:num),(n:num)) < (m:num)
            ==> ((fib:num->num)
                 ((num_gcd:num#num->num) ((m:num),(n:num))) =
                 (fib:num->num) (m:num)) =
                (m:num) =
                2 [37]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "m:num = n")),6,10,14,18,19,21;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ALL_TAC),6,10,14,18,37;
          (num_gcd:num#num->num) ((m:num),(n:num)) < (m:num)
          ==> ((fib:num->num)
               ((num_gcd:num#num->num) ((m:num),(n:num))) =
               (fib:num->num) (m:num)) =
              (m:num) =
              2 [38]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "gcd(m:num,n) = 0")),6,10,14,15,17;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [LE_LT]),6,10,14,38;
        (num_gcd:num#num->num) ((m:num),(n:num)) <= (m:num)
        ==> ((fib:num->num) ((num_gcd:num#num->num) ((m:num),(n:num))) =
             (fib:num->num) (m:num)) =
            ((num_gcd:num#num->num) ((m:num),(n:num)) = (m:num) \/
             (m:num) = 2) [39]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "gcd(m:num,n) = m")),6,10,11,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [GCD_0]),6,10,39;
      (num_gcd:num#num->num) ((m:num),(n:num)) <= (m:num)
      ==> ((fib:num->num) ((num_gcd:num#num->num) ((m:num),(n:num))) =
           (fib:num->num) (m:num)) =
          ((num_gcd:num#num->num) ((m:num),(n:num)) = (m:num) \/
           (n:num) = 0 \/
           (m:num) = 2) [40]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n = 0")),6,7,9;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [GCD_0; fib; FIB_EQ_0; ARITH]),6,40;
    (num_gcd:num#num->num) ((m:num),(n:num)) <= (m:num) \/ (m:num) = 0
    ==> ((fib:num->num) ((num_gcd:num#num->num) ((m:num),(n:num))) =
         (fib:num->num) (m:num)) =
        ((num_gcd:num#num->num) ((m:num),(n:num)) = (m:num) \/
         (n:num) = 0 \/
         (m:num) = 2) [41]
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "m = 0")),3,5;
    ((num_divides:num->num->bool)
     ((num_gcd:num#num->num) ((m:num),(n:num)))
     (m:num)
     ==> (num_gcd:num#num->num) ((m:num),(n:num)) <= (m:num) \/
         (m:num) = 0)
    ==> ((fib:num->num) ((num_gcd:num#num->num) ((m:num),(n:num))) =
         (fib:num->num) (m:num)) =
        ((num_gcd:num#num->num) ((m:num),(n:num)) = (m:num) \/
         (n:num) = 0 \/
         (m:num) = 2) [42]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GCD]),41;
    ((fib:num->num) ((num_gcd:num#num->num) ((m:num),(n:num))) =
     (fib:num->num) (m:num)) =
    ((num_gcd:num#num->num) ((m:num),(n:num)) = (m:num) \/
     (n:num) = 0 \/
     (m:num) = 2) [43]
      by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPECL [parse_term "gcd(m:num,n)"; parse_term "m:num"] DIVIDES_LE)),42;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [DIVIDES_GCD_LEFT; GCD_FIB]),43;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Application 3: solutions of the Pell equation x^2 = (a^2 - 1) y^2 + 1.    *)
(* All solutions are of the form (pellx a n,pelly a n); see Examples/pell.ml *)
(* ------------------------------------------------------------------------- *)

let pellx = define
  `(!a. pellx a 0 = 1) /\
   (!a. pellx a 1 = a) /\
   (!a n. pellx a (n + 2) = 2 * a * pellx a (n + 1) - pellx a n)`;;

let pelly = define
  `(!a. pelly a 0 = 0) /\
   (!a. pelly a 1 = 1) /\
   (!a n. pelly a (n + 2) = 2 * a * pelly a (n + 1) - pelly a (n))`;;

let PELLY_INCREASES = Miz3_inline.prove
 (`!a n. ~(a = 0) ==> pelly a n <= pelly a (n + 1)`,
  ("@binding:Examples/gcdrecurrence.ml:208:4:PELLY_INCREASES:0", {miz|!(a:num) (n:num).
    ~((a:num) = 0)
    ==> (pelly:num->num->num) (a:num) (n:num) <=
        (pelly:num->num->num) (a:num) ((n:num) + 1) [1]
proof
  let a be num;
  ~((a:num) = 0)
  ==> (!(n:num).
           (pelly:num->num->num) (a:num) (n:num) <=
           (pelly:num->num->num) (a:num) ((n:num) + 1)) [2]
  proof
    assume ~((a:num) = 0) [3];
    (pelly:num->num->num) (a:num) 0 <=
    (pelly:num->num->num) (a:num) (0 + 1) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC
  [pelly; ARITH; LE_1; ADD1; ARITH_RULE (parse_term "(n + 1) + 1 = n + 2")]),3;
    !(n:num).
        (pelly:num->num->num) (a:num) (n:num) <=
        (pelly:num->num->num) (a:num) ((n:num) + 1)
        ==> (pelly:num->num->num) (a:num) ((SUC:num->num) (n:num)) <=
            (pelly:num->num->num) (a:num) ((SUC:num->num) (n:num) + 1) [5]
    proof
      let n be num;
      assume (pelly:num->num->num) (a:num) (n:num) <=
             (pelly:num->num->num) (a:num) ((n:num) + 1) [6];
      (pelly:num->num->num) (a:num) ((n:num) + 1) <=
      2 * (pelly:num->num->num) (a:num) ((n:num) + 1) -
      (pelly:num->num->num) (a:num) (n:num) [7]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_ARITH_TAC),3,6;
      2 <= 2 * (a:num) \/
      (pelly:num->num->num) (a:num) ((n:num) + 1) = 0 [8]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_ARITH_TAC),3,6;
      2 * (pelly:num->num->num) (a:num) ((n:num) + 1) <=
      2 * (a:num) * (pelly:num->num->num) (a:num) ((n:num) + 1) [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [MULT_ASSOC; LE_MULT_RCANCEL]),3,6,8;
      2 * (pelly:num->num->num) (a:num) ((n:num) + 1) -
      (pelly:num->num->num) (a:num) (n:num) <=
      2 * (a:num) * (pelly:num->num->num) (a:num) ((n:num) + 1) -
      (pelly:num->num->num) (a:num) (n:num) [10]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "a:num <= b ==> a - c <= b - c"))),3,6,9;
      (pelly:num->num->num) (a:num) ((n:num) + 1) <=
      2 * (pelly:num->num->num) (a:num) ((n:num) + 1) -
      (pelly:num->num->num) (a:num) (n:num) /\
      2 * (pelly:num->num->num) (a:num) ((n:num) + 1) -
      (pelly:num->num->num) (a:num) (n:num) <=
      2 * (a:num) * (pelly:num->num->num) (a:num) ((n:num) + 1) -
      (pelly:num->num->num) (a:num) (n:num) [11]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),3,6,7,10;
      (pelly:num->num->num) (a:num) ((n:num) + 1) <=
      2 * (a:num) * (pelly:num->num->num) (a:num) ((n:num) + 1) -
      (pelly:num->num->num) (a:num) (n:num) [12]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (TRANS_TAC LE_TRANS (parse_term "2 * pelly a (n + 1) - pelly a n")),3,6,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [pelly; ARITH; LE_1; ADD1; ARITH_RULE (parse_term "(n + 1) + 1 = n + 2")]),3,6,12;
  qed by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),3,4,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),2;
|miz}));;

let GCD_PELLY = Miz3_inline.prove
 (`!a m n. ~(a = 0) ==> gcd(pelly a m,pelly a n) = pelly a (gcd(m,n))`,
  ("@binding:Examples/gcdrecurrence.ml:218:4:GCD_PELLY:0", {miz|!(a:num) (m:num) (n:num).
    ~((a:num) = 0)
    ==> (num_gcd:num#num->num)
        ((pelly:num->num->num) (a:num) (m:num),
         (pelly:num->num->num) (a:num) (n:num)) =
        (pelly:num->num->num) (a:num)
        ((num_gcd:num#num->num) ((m:num),(n:num))) [1]
proof
  let a be num;
  ~((a:num) = 0)
  ==> (!(m:num) (n:num).
           (num_gcd:num#num->num)
           ((pelly:num->num->num) (a:num) (m:num),
            (pelly:num->num->num) (a:num) (n:num)) =
           (pelly:num->num->num) (a:num)
           ((num_gcd:num#num->num) ((m:num),(n:num)))) [2]
  proof
    assume ~((a:num) = 0) [3];
    !(n:num).
        (int_of_num:num->int)(2 *
                              (a:num) *
                              (pelly:num->num->num) (a:num)
                              ((n:num) + 1) -
                              (pelly:num->num->num) (a:num) (n:num)) =
        (int_add:int->int->int)
        ((int_mul:int->int->int)
         ((int_mul:int->int->int) ((int_of_num:num->int)2)
         ((int_of_num:num->int)(a:num)))
        ((int_of_num:num->int)((pelly:num->num->num) (a:num)
                              ((n:num) + 1))))
        ((int_mul:int->int->int)
         ((int_neg:int->int) ((int_of_num:num->int)1))
        ((int_of_num:num->int)((pelly:num->num->num) (a:num) (n:num)))) [4]
    proof
      let n be num;
      1 <= 2 * (a:num) \/
      (pelly:num->num->num) (a:num) ((n:num) + 1) = 0 [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_ARITH_TAC),3;
      (pelly:num->num->num) (a:num) (n:num) <=
      1 * (pelly:num->num->num) (a:num) ((n:num) + 1) /\
      (1 <= 2 * (a:num) \/
       (pelly:num->num->num) (a:num) ((n:num) + 1) = 0) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [MULT_CLAUSES; PELLY_INCREASES]),3,5;
      (pelly:num->num->num) (a:num) (n:num) <=
      1 * (pelly:num->num->num) (a:num) ((n:num) + 1) /\
      1 * (pelly:num->num->num) (a:num) ((n:num) + 1) <=
      (2 * (a:num)) * (pelly:num->num->num) (a:num) ((n:num) + 1) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LE_MULT_RCANCEL]),3,6;
      (pelly:num->num->num) (a:num) (n:num) <=
      (2 * (a:num)) * (pelly:num->num->num) (a:num) ((n:num) + 1) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (TRANS_TAC LE_TRANS (parse_term "1 * pelly a (n + 1)")),3,7;
      (int_of_num:num->int)((2 * (a:num)) *
                            (pelly:num->num->num) (a:num) ((n:num) + 1) -
                            (pelly:num->num->num) (a:num) (n:num)) =
      (int_sub:int->int->int)
      ((int_of_num:num->int)((2 * (a:num)) *
                             (pelly:num->num->num) (a:num)
                             ((n:num) + 1)))
      ((int_of_num:num->int)((pelly:num->num->num) (a:num) (n:num))) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (GSYM INT_OF_NUM_SUB)),3,8;
      (int_of_num:num->int)((2 * (a:num)) *
                            (pelly:num->num->num) (a:num) ((n:num) + 1) -
                            (pelly:num->num->num) (a:num) (n:num)) =
      (int_add:int->int->int)
      ((int_of_num:num->int)((2 * (a:num)) *
                             (pelly:num->num->num) (a:num)
                             ((n:num) + 1)))
      ((int_mul:int->int->int)
       ((int_neg:int->int) ((int_of_num:num->int)1))
      ((int_of_num:num->int)((pelly:num->num->num) (a:num) (n:num)))) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_ARITH (parse_term "a + -- &1 * b:int = a - b")]),3,9;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_OF_NUM_MUL; MULT_ASSOC]),3,10;
    (int_of_num:num->int)((pelly:num->num->num) (a:num) 0) =
    (int_of_num:num->int)0 /\
    (int_of_num:num->int)((pelly:num->num->num) (a:num) 1) =
    (int_of_num:num->int)1 /\
    (int_coprime:int#int->bool)
    ((int_mul:int->int->int) ((int_of_num:num->int)2)
     ((int_of_num:num->int)(a:num)),
     (int_neg:int->int) ((int_of_num:num->int)1)) /\
    (!(n:num).
         (int_of_num:num->int)((pelly:num->num->num) (a:num)
                              ((n:num) + 2)) =
         (int_add:int->int->int)
         ((int_mul:int->int->int)
          ((int_mul:int->int->int) ((int_of_num:num->int)2)
          ((int_of_num:num->int)(a:num)))
         ((int_of_num:num->int)((pelly:num->num->num) (a:num)
                               ((n:num) + 1))))
         ((int_mul:int->int->int)
          ((int_neg:int->int) ((int_of_num:num->int)1))
         ((int_of_num:num->int)((pelly:num->num->num) (a:num) (n:num))))) /\
    (!(n:num).
         (int_le:int->int->bool) ((int_of_num:num->int)0)
         ((int_of_num:num->int)((pelly:num->num->num) (a:num) (n:num)))) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [pelly; INT_POS; INT_COPRIME_NEG; INT_COPRIME_1]),3,4;
    ?(a':int) (b:int).
        (int_of_num:num->int)((pelly:num->num->num) (a:num) 0) =
        (int_of_num:num->int)0 /\
        (int_of_num:num->int)((pelly:num->num->num) (a:num) 1) =
        (int_of_num:num->int)1 /\
        (int_coprime:int#int->bool) ((a':int),(b:int)) /\
        (!(n:num).
             (int_of_num:num->int)((pelly:num->num->num) (a:num)
                                  ((n:num) + 2)) =
             (int_add:int->int->int)
             ((int_mul:int->int->int) (a':int)
             ((int_of_num:num->int)((pelly:num->num->num) (a:num)
                                   ((n:num) + 1))))
             ((int_mul:int->int->int) (b:int)
             ((int_of_num:num->int)((pelly:num->num->num) (a:num)
                                   (n:num))))) /\
        (!(n:num).
             (int_le:int->int->bool) ((int_of_num:num->int)0)
             ((int_of_num:num->int)((pelly:num->num->num) (a:num)
                                   (n:num)))) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY EXISTS_TAC [parse_term "&2 * &a:int"; parse_term "-- &1:int"]),3,11;
    !(m:num) (n:num).
        (int_gcd:int#int->int)
        ((int_of_num:num->int)((pelly:num->num->num) (a:num) (m:num)),
         (int_of_num:num->int)((pelly:num->num->num) (a:num) (n:num))) =
        (int_of_num:num->int)((pelly:num->num->num) (a:num)
                             ((num_gcd:num#num->num) ((m:num),(n:num)))) [13]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INT_GCD_RECURRENCE),3,12;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM INT_OF_NUM_EQ; NUM_GCD]),3,13;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),2;
|miz}));;

(* ========================================================================= *)
(* The friendship theorem.                                                   *)
(*                                                                           *)
(* Proof from "Combinatorics Tutorial 2: Friendship Theorem", copyright      *)
(* MathOlymp.com, 2001. Apparently due to J. Q. Longyear and T. D. Parsons.  *)
(* ========================================================================= *)

needs "Library/prime.ml";;
needs "Library/pocklington.ml";;

(* ------------------------------------------------------------------------- *)
(* Useful inductive breakdown principle ending at gcd.                       *)
(* ------------------------------------------------------------------------- *)

let GCD_INDUCT = Miz3_inline.prove
 (`!P. (!m n. P m /\ P (m + n) ==> P n)
       ==> !m n. P m /\ P n ==> P (gcd(m,n))`,
  ("@binding:100/friendship.ml:15:4:GCD_INDUCT:0", {miz|!(P:num->bool).
    (!(m:num) (n:num).
         (P:num->bool) (m:num) /\ (P:num->bool) ((m:num) + (n:num))
         ==> (P:num->bool) (n:num))
    ==> (!(m:num) (n:num).
             (P:num->bool) (m:num) /\ (P:num->bool) (n:num)
             ==> (P:num->bool)
                 ((num_gcd:num#num->num) ((m:num),(n:num)))) [1]
proof
  let P be num->bool;
  (!(m:num) (n:num).
       (P:num->bool) (m:num) /\ (P:num->bool) ((m:num) + (n:num))
       ==> (P:num->bool) (n:num))
  ==> (!(m:num) (n:num).
           (P:num->bool) (m:num) /\ (P:num->bool) (n:num)
           ==> (P:num->bool) ((num_gcd:num#num->num) ((m:num),(n:num)))) [2]
  proof
    assume !(m:num) (n:num).
               (P:num->bool) (m:num) /\
               (P:num->bool) ((m:num) + (n:num))
               ==> (P:num->bool) (n:num) [3];
    !(m:num) (n:num).
        (P:num->bool) (m:num) /\ (P:num->bool) (n:num)
        ==> (P:num->bool) ((num_gcd:num#num->num) ((m:num),(n:num))) [4]
    proof
      let m n be num;
      (!(m'':num) (n':num).
           (m'':num) + (n':num) < (m:num) + (n:num)
           ==> (P:num->bool) (m'':num) /\ (P:num->bool) (n':num)
           ==> (P:num->bool)
               ((num_gcd:num#num->num) ((m'':num),(n':num))))
      ==> (P:num->bool) (m:num) /\ (P:num->bool) (n:num)
      ==> (P:num->bool) ((num_gcd:num#num->num) ((m:num),(n:num))) [5]
      proof
        assume !(m'':num) (n':num).
                   (m'':num) + (n':num) < (m:num) + (n:num)
                   ==> (P:num->bool) (m'':num) /\
                       (P:num->bool) (n':num)
                   ==> (P:num->bool)
                       ((num_gcd:num#num->num) ((m'':num),(n':num))) [6];
        !(m:num) (n:num).
            ((!(m:num) (n:num).
                  (P:num->bool) (m:num) /\
                  (P:num->bool) ((m:num) + (n:num))
                  ==> (P:num->bool) (n:num))
             ==> (!(m'':num) (n':num).
                      (m'':num) + (n':num) < (m:num) + (n:num)
                      ==> (P:num->bool) (m'':num) /\
                          (P:num->bool) (n':num)
                      ==> (P:num->bool)
                          ((num_gcd:num#num->num) ((m'':num),(n':num))))
             ==> (P:num->bool) (m:num) /\ (P:num->bool) (n:num)
             ==> (P:num->bool)
                 ((num_gcd:num#num->num) ((m:num),(n:num)))) =
            ((!(m:num) (n:num).
                  (P:num->bool) (m:num) /\
                  (P:num->bool) ((m:num) + (n:num))
                  ==> (P:num->bool) (n:num))
             ==> (!(m'':num) (n'':num).
                      (m'':num) + (n'':num) < (n:num) + (m:num)
                      ==> (P:num->bool) (m'':num) /\
                          (P:num->bool) (n'':num)
                      ==> (P:num->bool)
                          ((num_gcd:num#num->num)
                          ((m'':num),(n'':num))))
             ==> (P:num->bool) (n:num) /\ (P:num->bool) (m:num)
             ==> (P:num->bool)
                 ((num_gcd:num#num->num) ((n:num),(m:num)))) [7]
          from REWRITE_TAC [CONJ_ACI; GCD_SYM; ADD_SYM];
        !(m:num) (n:num).
            (P:num->bool) (n:num)
            ==> (P:num->bool) (m:num)
            ==> (!(m'':num) (n':num).
                     (m'':num) + (n':num) < (m:num) + (n:num)
                     ==> (P:num->bool) (m'':num) /\
                         (P:num->bool) (n':num)
                     ==> (P:num->bool)
                         ((num_gcd:num#num->num) ((m'':num),(n':num))))
            ==> (!(m:num) (n:num).
                     (P:num->bool) (m:num) /\
                     (P:num->bool) ((m:num) + (n:num))
                     ==> (P:num->bool) (n:num))
            ==> (m:num) <= (n:num)
            ==> (P:num->bool)
                ((num_gcd:num#num->num) ((m:num),(n:num))) [8]
        proof
          let m n be num;
          assume (P:num->bool) (n:num) [9];
          assume (P:num->bool) (m:num) [10];
          assume !(m'':num) (n':num).
                     (m'':num) + (n':num) < (m:num) + (n:num)
                     ==> (P:num->bool) (m'':num) /\
                         (P:num->bool) (n':num)
                     ==> (P:num->bool)
                         ((num_gcd:num#num->num) ((m'':num),(n':num))) [11];
          assume !(m:num) (n:num).
                     (P:num->bool) (m:num) /\
                     (P:num->bool) ((m:num) + (n:num))
                     ==> (P:num->bool) (n:num) [12];
          assume (m:num) <= (n:num) [13];
          (m:num) = 0
          ==> (P:num->bool) ((num_gcd:num#num->num) ((m:num),(n:num))) [14]
          proof
            assume (m:num) = 0 [15];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [GCD_0]),13,12,11,10,9,15;
          ~((m:num) = 0)
          ==> (P:num->bool) ((num_gcd:num#num->num) ((m:num),(n:num))) [16]
          proof
            assume ~((m:num) = 0) [17];
            (P:num->bool) ((n:num) - (m:num))
            ==> (P:num->bool)
                ((num_gcd:num#num->num) ((m:num),(n:num))) [18]
            proof
              assume (P:num->bool) ((n:num) - (m:num)) [19];
              (m:num) + (n:num) - (m:num) < (m:num) + (n:num) [20]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_ARITH_TAC),13,10,9,17,19;
              (m:num) + (n:num) - (m:num) < (m:num) + (n:num) /\
              (P:num->bool) (m:num) /\
              (P:num->bool) ((n:num) - (m:num)) [21]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),13,10,9,17,19,20;
              !(d:num).
                  (P:num->bool) (((m:num) + (d:num)) - (m:num))
                  ==> ~((m:num) = 0)
                  ==> (P:num->bool) ((m:num) + (d:num))
                  ==> (P:num->bool)
                      ((num_gcd:num#num->num)
                      ((m:num),((m:num) + (d:num)) - (m:num)))
                  ==> (P:num->bool)
                      ((num_gcd:num#num->num)
                      ((m:num),(m:num) + (d:num))) [22]
              proof
                let d be num;
                assume (P:num->bool) (((m:num) + (d:num)) - (m:num)) [23];
                assume ~((m:num) = 0) [24];
                assume (P:num->bool) ((m:num) + (d:num)) [25];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [ADD_SUB2; GCD_ADD]),10,25,24,23;
              (?(d:num). (n:num) = (m:num) + (d:num))
              ==> (P:num->bool)
                  ((num_gcd:num#num->num) ((m:num),(n:num) - (m:num)))
              ==> (P:num->bool)
                  ((num_gcd:num#num->num) ((m:num),(n:num))) [26]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:num") SUBST_ALL_TAC)),10,9,17,19,22;
              (P:num->bool)
              ((num_gcd:num#num->num) ((m:num),(n:num) - (m:num)))
              ==> (P:num->bool)
                  ((num_gcd:num#num->num) ((m:num),(n:num))) [27]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [LE_EXISTS]))),13,10,9,17,19,26;
              ((m:num) + (n:num) - (m:num) < (m:num) + (n:num) /\
               (P:num->bool) (m:num) /\
               (P:num->bool) ((n:num) - (m:num))
               ==> (P:num->bool)
                   ((num_gcd:num#num->num) ((m:num),(n:num) - (m:num))))
              ==> (P:num->bool)
                  ((num_gcd:num#num->num) ((m:num),(n:num))) [28]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ANTS_TAC),13,10,9,17,19,21,27;
              ((m:num) + (n:num) - (m:num) < (m:num) + (n:num)
               ==> (P:num->bool) (m:num) /\
                   (P:num->bool) ((n:num) - (m:num))
               ==> (P:num->bool)
                   ((num_gcd:num#num->num) ((m:num),(n:num) - (m:num))))
              ==> (P:num->bool)
                  ((num_gcd:num#num->num) ((m:num),(n:num))) [29]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMP_IMP]),13,10,9,17,19,28;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (SPECL [parse_term "m:num"; parse_term "n - m:num"]))),13,11,10,9,17,19,29;
            ((P:num->bool) (m:num) /\
             (P:num->bool) ((n:num) - (m:num) + (m:num))
             ==> (P:num->bool) ((n:num) - (m:num)))
            ==> (P:num->bool)
                ((num_gcd:num#num->num) ((m:num),(n:num))) [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [SUB_ADD; LT_IMP_LE]),13,11,10,9,17,18;
            ((P:num->bool) (m:num) /\
             (P:num->bool) ((m:num) + (n:num) - (m:num))
             ==> (P:num->bool) ((n:num) - (m:num)))
            ==> (P:num->bool)
                ((num_gcd:num#num->num) ((m:num),(n:num))) [31]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),13,11,10,9,17,30;
            (!(m:num) (n:num).
                 (P:num->bool) (m:num) /\
                 (P:num->bool) ((m:num) + (n:num))
                 ==> (P:num->bool) (n:num))
            ==> (P:num->bool)
                ((num_gcd:num#num->num) ((m:num),(n:num))) [32]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPECL [parse_term "m:num"; parse_term "n - m:num"]))),13,11,10,9,17,31;
            (P:num->bool) ((num_gcd:num#num->num) ((m:num),(n:num))) [33]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!m n:num. P m /\\ P (m + n) ==> P n")),13,12,11,10,9,17,32;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ALL_TAC),13,12,11,10,9,17,33;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "m = 0")),13,12,11,10,9,14,16;
        !(m:num) (n:num).
            (m:num) <= (n:num)
            ==> (!(m:num) (n:num).
                     (P:num->bool) (m:num) /\
                     (P:num->bool) ((m:num) + (n:num))
                     ==> (P:num->bool) (n:num))
            ==> (!(m'':num) (n':num).
                     (m'':num) + (n':num) < (m:num) + (n:num)
                     ==> (P:num->bool) (m'':num) /\
                         (P:num->bool) (n':num)
                     ==> (P:num->bool)
                         ((num_gcd:num#num->num) ((m'':num),(n':num))))
            ==> (P:num->bool) (m:num) /\ (P:num->bool) (n:num)
            ==> (P:num->bool)
                ((num_gcd:num#num->num) ((m:num),(n:num))) [34]
          by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),8;
        (!(m:num) (n:num).
             ((!(m:num) (n:num).
                   (P:num->bool) (m:num) /\
                   (P:num->bool) ((m:num) + (n:num))
                   ==> (P:num->bool) (n:num))
              ==> (!(m'':num) (n':num).
                       (m'':num) + (n':num) < (m:num) + (n:num)
                       ==> (P:num->bool) (m'':num) /\
                           (P:num->bool) (n':num)
                       ==> (P:num->bool)
                           ((num_gcd:num#num->num)
                           ((m'':num),(n':num))))
              ==> (P:num->bool) (m:num) /\ (P:num->bool) (n:num)
              ==> (P:num->bool)
                  ((num_gcd:num#num->num) ((m:num),(n:num)))) =
             ((!(m:num) (n:num).
                   (P:num->bool) (m:num) /\
                   (P:num->bool) ((m:num) + (n:num))
                   ==> (P:num->bool) (n:num))
              ==> (!(m'':num) (n'':num).
                       (m'':num) + (n'':num) < (n:num) + (m:num)
                       ==> (P:num->bool) (m'':num) /\
                           (P:num->bool) (n'':num)
                       ==> (P:num->bool)
                           ((num_gcd:num#num->num)
                           ((m'':num),(n'':num))))
              ==> (P:num->bool) (n:num) /\ (P:num->bool) (m:num)
              ==> (P:num->bool)
                  ((num_gcd:num#num->num) ((n:num),(m:num))))) /\
        (!(m:num) (n:num).
             (m:num) <= (n:num)
             ==> (!(m:num) (n:num).
                      (P:num->bool) (m:num) /\
                      (P:num->bool) ((m:num) + (n:num))
                      ==> (P:num->bool) (n:num))
             ==> (!(m'':num) (n':num).
                      (m'':num) + (n':num) < (m:num) + (n:num)
                      ==> (P:num->bool) (m'':num) /\
                          (P:num->bool) (n':num)
                      ==> (P:num->bool)
                          ((num_gcd:num#num->num) ((m'':num),(n':num))))
             ==> (P:num->bool) (m:num) /\ (P:num->bool) (n:num)
             ==> (P:num->bool)
                 ((num_gcd:num#num->num) ((m:num),(n:num)))) [35]
          by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),7,34;
        !(m:num) (n:num).
            (!(m:num) (n:num).
                 (P:num->bool) (m:num) /\
                 (P:num->bool) ((m:num) + (n:num))
                 ==> (P:num->bool) (n:num))
            ==> (!(m'':num) (n':num).
                     (m'':num) + (n':num) < (m:num) + (n:num)
                     ==> (P:num->bool) (m'':num) /\
                         (P:num->bool) (n':num)
                     ==> (P:num->bool)
                         ((num_gcd:num#num->num) ((m'':num),(n':num))))
            ==> (P:num->bool) (m:num) /\ (P:num->bool) (n:num)
            ==> (P:num->bool)
                ((num_gcd:num#num->num) ((m:num),(n:num))) [36]
          by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC WLOG_LE),35;
        (!(m:num) (n:num).
             (P:num->bool) (m:num) /\ (P:num->bool) ((m:num) + (n:num))
             ==> (P:num->bool) (n:num))
        ==> (!(m'':num) (n':num).
                 (m'':num) + (n':num) < (m:num) + (n:num)
                 ==> (P:num->bool) (m'':num) /\ (P:num->bool) (n':num)
                 ==> (P:num->bool)
                     ((num_gcd:num#num->num) ((m'':num),(n':num))))
        ==> (P:num->bool) (m:num) /\ (P:num->bool) (n:num)
        ==> (P:num->bool) ((num_gcd:num#num->num) ((m:num),(n:num))) [37]
          by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY (fun t -> SPEC_TAC (t, t)) [parse_term "n:num"; parse_term "m:num"]),36;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),3,6,37;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (WF_INDUCT_TAC (parse_term "m + n:num")),3,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT GEN_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* General theorems about loops in a sequence.                               *)
(* ------------------------------------------------------------------------- *)

let LOOP_GCD = Miz3_inline.prove
 (`!x m n. (!i. x(i + m) = x(i)) /\ (!i. x(i + n) = x(i))
           ==> !i. x(i + gcd(m,n)) = x(i)`,
  ("@binding:100/friendship.ml:39:4:LOOP_GCD:0", {miz|!(x:num->?170372) (m:num) (n:num).
    (!(i:num).
         (x:num->?170372) ((i:num) + (m:num)) =
         (x:num->?170372) (i:num)) /\
    (!(i:num).
         (x:num->?170372) ((i:num) + (n:num)) =
         (x:num->?170372) (i:num))
    ==> (!(i:num).
             (x:num->?170372)
             ((i:num) + (num_gcd:num#num->num) ((m:num),(n:num))) =
             (x:num->?170372) (i:num)) [1]
proof
  let x be num->?170372;
  !(m:num) (n:num).
      (!(i:num).
           (x:num->?170372) ((i:num) + (m:num)) =
           (x:num->?170372) (i:num)) /\
      (!(i:num).
           (x:num->?170372) ((i:num) + (m:num) + (n:num)) =
           (x:num->?170372) (i:num))
      ==> (!(i:num).
               (x:num->?170372) ((i:num) + (n:num)) =
               (x:num->?170372) (i:num)) [2] by MESON_TAC [ADD_AC];
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GCD_INDUCT),2;
|miz}));;

let LOOP_COPRIME = Miz3_inline.prove
 (`!x m n. (!i. x(i + m) = x(i)) /\ (!i. x(i + n) = x(i)) /\ coprime(m,n)
           ==> !i. x i = x 0`,
  ("@binding:100/friendship.ml:44:4:LOOP_COPRIME:0", {miz|!(x:num->?170439) (m:num) (n:num).
    (!(i:num).
         (x:num->?170439) ((i:num) + (m:num)) =
         (x:num->?170439) (i:num)) /\
    (!(i:num).
         (x:num->?170439) ((i:num) + (n:num)) =
         (x:num->?170439) (i:num)) /\
    (num_coprime:num#num->bool) ((m:num),(n:num))
    ==> (!(i:num). (x:num->?170439) (i:num) = (x:num->?170439) 0) [1]
proof
  !(m:num) (n:num) (x:num->?170439).
      (!(i:num).
           (x:num->?170439) ((i:num) + (m:num)) =
           (x:num->?170439) (i:num)) /\
      (!(i:num).
           (x:num->?170439) ((i:num) + (n:num)) =
           (x:num->?170439) (i:num)) /\
      (num_coprime:num#num->bool) ((m:num),(n:num))
      ==> (!(i:num). (x:num->?170439) (i:num) = (x:num->?170439) 0) [2]
  proof
    let m n be num;
    let x be num->?170439;
    (num_coprime:num#num->bool) ((m:num),(n:num))
    ==> (!(i:num).
             (x:num->?170439) ((i:num) + (n:num)) =
             (x:num->?170439) (i:num))
    ==> (!(i:num).
             (x:num->?170439) ((i:num) + (m:num)) =
             (x:num->?170439) (i:num))
    ==> (!(i:num). (x:num->?170439) (i:num) = (x:num->?170439) 0) [3]
    proof
      assume (num_coprime:num#num->bool) ((m:num),(n:num)) [4];
      assume !(i:num).
                 (x:num->?170439) ((i:num) + (n:num)) =
                 (x:num->?170439) (i:num) [5];
      assume !(i:num).
                 (x:num->?170439) ((i:num) + (m:num)) =
                 (x:num->?170439) (i:num) [6];
      (x:num->?170439) 0 = (x:num->?170439) 0 [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [ADD1]),6,5,4;
      !(i:num).
          (x:num->?170439) (i:num) = (x:num->?170439) 0
          ==> (x:num->?170439) ((SUC:num->num) (i:num)) =
              (x:num->?170439) 0 [8]
      proof
        let i be num;
        assume (x:num->?170439) (i:num) = (x:num->?170439) 0 [9];
        (x:num->?170439) ((i:num) + 1) = (x:num->?170439) 0 [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LOOP_GCD; COPRIME_GCD]),6,5,4,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [ADD1]),6,5,4,9,10;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (INDUCT_TAC),6,5,4,7,8;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* General theorem about partition into equally-sized eqv classes.           *)
(* ------------------------------------------------------------------------- *)

let EQUIVALENCE_UNIFORM_PARTITION = Miz3_inline.prove
 (`!R s k. FINITE s /\
           (!x. x IN s ==> R x x) /\
           (!x y. R x y ==> R y x) /\
           (!x y z. R x y /\ R y z ==> R x z) /\
           (!x:A. x IN s ==> CARD {y | y IN s /\ R x y} = k)
           ==> k divides (CARD s)`,
  ("@binding:100/friendship.ml:54:4:EQUIVALENCE_UNIFORM_PARTITION:0", {miz|!(R:A->A->bool) (s:A->bool) (k:num).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (!(x:A). (x:A) IN (s:A->bool) ==> (R:A->A->bool) (x:A) (x:A)) /\
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) ==> (R:A->A->bool) (y:A) (x:A)) /\
    (!(x:A) (y:A) (z:A).
         (R:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
         ==> (R:A->A->bool) (x:A) (z:A)) /\
    (!(x:A).
         (x:A) IN (s:A->bool)
         ==> (CARD:(A->bool)->num)
             {(y:A) | (y:A) IN (s:A->bool) /\
                      (R:A->A->bool) (x:A) (y:A)} =
             (k:num))
    ==> (num_divides:num->num->bool) (k:num)
        ((CARD:(A->bool)->num) (s:A->bool)) [1]
proof
  !(R:A->A->bool) (k:num) (s:A->bool).
      (FINITE:(A->bool)->bool) (s:A->bool) /\
      (!(x:A). (x:A) IN (s:A->bool) ==> (R:A->A->bool) (x:A) (x:A)) /\
      (!(x:A) (y:A).
           (R:A->A->bool) (x:A) (y:A) ==> (R:A->A->bool) (y:A) (x:A)) /\
      (!(x:A) (y:A) (z:A).
           (R:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
           ==> (R:A->A->bool) (x:A) (z:A)) /\
      (!(x:A).
           (x:A) IN (s:A->bool)
           ==> (CARD:(A->bool)->num)
               {(y:A) | (y:A) IN (s:A->bool) /\
                        (R:A->A->bool) (x:A) (y:A)} =
               (k:num))
      ==> (num_divides:num->num->bool) (k:num)
          ((CARD:(A->bool)->num) (s:A->bool)) [2]
  proof
    let R be A->A->bool;
    let k be num;
    let s be A->bool;
    (!(s':A->bool).
         (CARD:(A->bool)->num) (s':A->bool) <
         (CARD:(A->bool)->num) (s:A->bool)
         ==> (FINITE:(A->bool)->bool) (s':A->bool) /\
             (!(x:A).
                  (x:A) IN (s':A->bool) ==> (R:A->A->bool) (x:A) (x:A)) /\
             (!(x:A) (y:A).
                  (R:A->A->bool) (x:A) (y:A)
                  ==> (R:A->A->bool) (y:A) (x:A)) /\
             (!(x:A) (y:A) (z:A).
                  (R:A->A->bool) (x:A) (y:A) /\
                  (R:A->A->bool) (y:A) (z:A)
                  ==> (R:A->A->bool) (x:A) (z:A)) /\
             (!(x:A).
                  (x:A) IN (s':A->bool)
                  ==> (CARD:(A->bool)->num)
                      {(y:A) | (y:A) IN (s':A->bool) /\
                               (R:A->A->bool) (x:A) (y:A)} =
                      (k:num))
         ==> (num_divides:num->num->bool) (k:num)
             ((CARD:(A->bool)->num) (s':A->bool)))
    ==> (FINITE:(A->bool)->bool) (s:A->bool) /\
        (!(x:A). (x:A) IN (s:A->bool) ==> (R:A->A->bool) (x:A) (x:A)) /\
        (!(x:A) (y:A).
             (R:A->A->bool) (x:A) (y:A) ==> (R:A->A->bool) (y:A) (x:A)) /\
        (!(x:A) (y:A) (z:A).
             (R:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
             ==> (R:A->A->bool) (x:A) (z:A)) /\
        (!(x:A).
             (x:A) IN (s:A->bool)
             ==> (CARD:(A->bool)->num)
                 {(y:A) | (y:A) IN (s:A->bool) /\
                          (R:A->A->bool) (x:A) (y:A)} =
                 (k:num))
    ==> (num_divides:num->num->bool) (k:num)
        ((CARD:(A->bool)->num) (s:A->bool)) [3]
    proof
      assume !(s':A->bool).
                 (CARD:(A->bool)->num) (s':A->bool) <
                 (CARD:(A->bool)->num) (s:A->bool)
                 ==> (FINITE:(A->bool)->bool) (s':A->bool) /\
                     (!(x:A).
                          (x:A) IN (s':A->bool)
                          ==> (R:A->A->bool) (x:A) (x:A)) /\
                     (!(x:A) (y:A).
                          (R:A->A->bool) (x:A) (y:A)
                          ==> (R:A->A->bool) (y:A) (x:A)) /\
                     (!(x:A) (y:A) (z:A).
                          (R:A->A->bool) (x:A) (y:A) /\
                          (R:A->A->bool) (y:A) (z:A)
                          ==> (R:A->A->bool) (x:A) (z:A)) /\
                     (!(x:A).
                          (x:A) IN (s':A->bool)
                          ==> (CARD:(A->bool)->num)
                              {(y:A) | (y:A) IN (s':A->bool) /\
                                       (R:A->A->bool) (x:A) (y:A)} =
                              (k:num))
                 ==> (num_divides:num->num->bool) (k:num)
                     ((CARD:(A->bool)->num) (s':A->bool)) [4];
      (s:A->bool) = {}
      ==> (FINITE:(A->bool)->bool) (s:A->bool) /\
          (!(x:A). (x:A) IN (s:A->bool) ==> (R:A->A->bool) (x:A) (x:A)) /\
          (!(x:A) (y:A).
               (R:A->A->bool) (x:A) (y:A)
               ==> (R:A->A->bool) (y:A) (x:A)) /\
          (!(x:A) (y:A) (z:A).
               (R:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
               ==> (R:A->A->bool) (x:A) (z:A)) /\
          (!(x:A).
               (x:A) IN (s:A->bool)
               ==> (CARD:(A->bool)->num)
                   {(y:A) | (y:A) IN (s:A->bool) /\
                            (R:A->A->bool) (x:A) (y:A)} =
                   (k:num))
      ==> (num_divides:num->num->bool) (k:num)
          ((CARD:(A->bool)->num) (s:A->bool)) [5]
      proof
        assume (s:A->bool) = {} [6];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [CARD_CLAUSES; DIVIDES_0]),4,6;
      ~((s:A->bool) = {})
      ==> (FINITE:(A->bool)->bool) (s:A->bool) /\
          (!(x:A). (x:A) IN (s:A->bool) ==> (R:A->A->bool) (x:A) (x:A)) /\
          (!(x:A) (y:A).
               (R:A->A->bool) (x:A) (y:A)
               ==> (R:A->A->bool) (y:A) (x:A)) /\
          (!(x:A) (y:A) (z:A).
               (R:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
               ==> (R:A->A->bool) (x:A) (z:A)) /\
          (!(x:A).
               (x:A) IN (s:A->bool)
               ==> (CARD:(A->bool)->num)
                   {(y:A) | (y:A) IN (s:A->bool) /\
                            (R:A->A->bool) (x:A) (y:A)} =
                   (k:num))
      ==> (num_divides:num->num->bool) (k:num)
          ((CARD:(A->bool)->num) (s:A->bool)) [7]
      proof
        assume ~((s:A->bool) = {}) [8];
        (!(x:A).
             (x:A) IN (s:A->bool)
             ==> (CARD:(A->bool)->num)
                 {(y:A) | (y:A) IN (s:A->bool) /\
                          (R:A->A->bool) (x:A) (y:A)} =
                 (k:num))
        ==> (!(x:A) (y:A) (z:A).
                 (R:A->A->bool) (x:A) (y:A) /\
                 (R:A->A->bool) (y:A) (z:A)
                 ==> (R:A->A->bool) (x:A) (z:A))
        ==> (!(x:A) (y:A).
                 (R:A->A->bool) (x:A) (y:A)
                 ==> (R:A->A->bool) (y:A) (x:A))
        ==> (!(x:A).
                 (x:A) IN (s:A->bool) ==> (R:A->A->bool) (x:A) (x:A))
        ==> (FINITE:(A->bool)->bool) (s:A->bool)
        ==> (num_divides:num->num->bool) (k:num)
            ((CARD:(A->bool)->num) (s:A->bool)) [9]
        proof
          assume !(x:A).
                     (x:A) IN (s:A->bool)
                     ==> (CARD:(A->bool)->num)
                         {(y:A) | (y:A) IN (s:A->bool) /\
                                  (R:A->A->bool) (x:A) (y:A)} =
                         (k:num) [10];
          assume !(x:A) (y:A) (z:A).
                     (R:A->A->bool) (x:A) (y:A) /\
                     (R:A->A->bool) (y:A) (z:A)
                     ==> (R:A->A->bool) (x:A) (z:A) [11];
          assume !(x:A) (y:A).
                     (R:A->A->bool) (x:A) (y:A)
                     ==> (R:A->A->bool) (y:A) (x:A) [12];
          assume !(x:A).
                     (x:A) IN (s:A->bool)
                     ==> (R:A->A->bool) (x:A) (x:A) [13];
          assume (FINITE:(A->bool)->bool) (s:A->bool) [14];
          !(a:A).
              (a:A) IN (s:A->bool)
              ==> (num_divides:num->num->bool) (k:num)
                  ((CARD:(A->bool)->num) (s:A->bool)) [15]
          proof
            let a be A;
            assume (a:A) IN (s:A->bool) [16];
            ~(!(x:A).
                  ((x:A) IN (s:A->bool) /\ ~(R:A->A->bool) (a:A) (x:A)) =
                  ((x:A) IN (s:A->bool))) [17]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),8,14,13,12,11,10,16;
            {(y:A) | (y:A) IN (s:A->bool) /\
                     ~(R:A->A->bool) (a:A) (y:A)} PSUBSET
            (s:A->bool) /\
            (FINITE:(A->bool)->bool) (s:A->bool) [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [PSUBSET; SUBSET; EXTENSION; IN_ELIM_THM]),8,14,13,12,11,10,16,17;
            (CARD:(A->bool)->num)
            {(y:A) | (y:A) IN (s:A->bool) /\
                     ~(R:A->A->bool) (a:A) (y:A)} <
            (CARD:(A->bool)->num) (s:A->bool) [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_PSUBSET),8,14,13,12,11,10,16,18;
            !(x:A).
                (x:A) IN (s:A->bool) /\ ~(R:A->A->bool) (a:A) (x:A)
                ==> (CARD:(A->bool)->num)
                    {(y:A) | ((y:A) IN (s:A->bool) /\
                              ~(R:A->A->bool) (a:A) (y:A)) /\
                             (R:A->A->bool) (x:A) (y:A)} =
                    (k:num) [20]
            proof
              let x be A;
              ~(R:A->A->bool) (a:A) (x:A)
              ==> (R:A->A->bool) (x:A) (x:A)
              ==> (CARD:(A->bool)->num)
                  {(y:A) | (y:A) IN (s:A->bool) /\
                           (R:A->A->bool) (x:A) (y:A)} =
                  (k:num)
              ==> (CARD:(A->bool)->num)
                  {(y:A) | ((y:A) IN (s:A->bool) /\
                            ~(R:A->A->bool) (a:A) (y:A)) /\
                           (R:A->A->bool) (x:A) (y:A)} =
                  (k:num) [21]
              proof
                assume ~(R:A->A->bool) (a:A) (x:A) [22];
                (R:A->A->bool) (x:A) (x:A)
                ==> (CARD:(A->bool)->num)
                    {(y:A) | (y:A) IN (s:A->bool) /\
                             (R:A->A->bool) (x:A) (y:A)} =
                    (k:num)
                ==> (CARD:(A->bool)->num)
                    {(y:A) | ((y:A) IN (s:A->bool) /\
                              ~(R:A->A->bool) (a:A) (y:A)) /\
                             (R:A->A->bool) (x:A) (y:A)} =
                    (k:num) [23]
                proof
                  assume (R:A->A->bool) (x:A) (x:A) [24];
                  {(y:A) | (y:A) IN (s:A->bool) /\
                           (R:A->A->bool) (x:A) (y:A)} =
                  {(y:A) | ((y:A) IN (s:A->bool) /\
                            ~(R:A->A->bool) (a:A) (y:A)) /\
                           (R:A->A->bool) (x:A) (y:A)} [25]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),8,14,13,12,11,10,16,22,24;
                  (CARD:(A->bool)->num)
                  {(y:A) | (y:A) IN (s:A->bool) /\
                           (R:A->A->bool) (x:A) (y:A)} =
                  (CARD:(A->bool)->num)
                  {(y:A) | ((y:A) IN (s:A->bool) /\
                            ~(R:A->A->bool) (a:A) (y:A)) /\
                           (R:A->A->bool) (x:A) (y:A)} [26]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),8,14,13,12,11,10,16,22,24,25;
                  ((=):num->num->bool)
                  ((CARD:(A->bool)->num)
                  {(y:A) | (y:A) IN (s:A->bool) /\
                           (R:A->A->bool) (x:A) (y:A)}) =
                  ((=):num->num->bool)
                  ((CARD:(A->bool)->num)
                  {(y:A) | ((y:A) IN (s:A->bool) /\
                            ~(R:A->A->bool) (a:A) (y:A)) /\
                           (R:A->A->bool) (x:A) (y:A)}) [27]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),8,14,13,12,11,10,16,22,24,26;
                  ((CARD:(A->bool)->num)
                   {(y:A) | (y:A) IN (s:A->bool) /\
                            (R:A->A->bool) (x:A) (y:A)} =
                   (k:num)) =
                  (CARD:(A->bool)->num)
                  {(y:A) | ((y:A) IN (s:A->bool) /\
                            ~(R:A->A->bool) (a:A) (y:A)) /\
                           (R:A->A->bool) (x:A) (y:A)} =
                  (k:num) [28]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_THM_TAC),8,14,13,12,11,10,16,22,24,27;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP),8,14,13,12,11,10,16,22,24,28;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),8,14,13,12,11,10,16,22,23;
              (x:A) IN (s:A->bool) /\ ~(R:A->A->bool) (a:A) (x:A)
              ==> (CARD:(A->bool)->num)
                  {(y:A) | ((y:A) IN (s:A->bool) /\
                            ~(R:A->A->bool) (a:A) (y:A)) /\
                           (R:A->A->bool) (x:A) (y:A)} =
                  (k:num) [29]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 (ANTE_RES_THEN MP_TAC) ASSUME_TAC)),8,14,13,12,11,10,16,21;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),8,14,13,12,11,10,16,29;
            (CARD:(A->bool)->num)
            {(y:A) | (y:A) IN (s:A->bool) /\
                     ~(R:A->A->bool) (a:A) (y:A)} <
            (CARD:(A->bool)->num) (s:A->bool) /\
            (!(x:A).
                 (x:A) IN (s:A->bool) /\ ~(R:A->A->bool) (a:A) (x:A)
                 ==> (CARD:(A->bool)->num)
                     {(y:A) | ((y:A) IN (s:A->bool) /\
                               ~(R:A->A->bool) (a:A) (y:A)) /\
                              (R:A->A->bool) (x:A) (y:A)} =
                     (k:num)) [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),8,14,13,12,11,10,16,19,20;
            (CARD:(A->bool)->num)
            {(y:A) | (y:A) IN (s:A->bool) /\
                     ~(R:A->A->bool) (a:A) (y:A)} <
            (CARD:(A->bool)->num) (s:A->bool) /\
            (!(x:A) (y:A) (z:A).
                 (R:A->A->bool) (x:A) (y:A) /\
                 (R:A->A->bool) (y:A) (z:A)
                 ==> (R:A->A->bool) (x:A) (z:A)) /\
            (!(x:A).
                 (x:A) IN (s:A->bool) /\ ~(R:A->A->bool) (a:A) (x:A)
                 ==> (CARD:(A->bool)->num)
                     {(y:A) | ((y:A) IN (s:A->bool) /\
                               ~(R:A->A->bool) (a:A) (y:A)) /\
                              (R:A->A->bool) (x:A) (y:A)} =
                     (k:num)) [31]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,14,13,12,11,10,16,30;
            ((((/\) :bool->bool->bool)
              ((((<) :num->num->bool)
                ((CARD :(A->bool)->num)
                 ((GSPEC :(A->bool)->A->bool)
                  (\(v :A).
                   (((?) :(A->bool)->bool)
                    (\(y :A).
                     ((((SETSPEC :A->bool->A->bool) (v :A))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :A->(A->bool)->bool) (y :A))
                          (s :A->bool)))
                        (((~) :bool->bool)
                         (((R :A->A->bool) (a :A)) (y :A))))) (y :A))))))))
               ((CARD :(A->bool)->num) (s :A->bool))))
             ((((/\) :bool->bool->bool)
               ((FINITE :(A->bool)->bool)
                ((GSPEC :(A->bool)->A->bool)
                 (\(v :A).
                  (((?) :(A->bool)->bool)
                   (\(y :A).
                    ((((SETSPEC :A->bool->A->bool) (v :A))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :A->(A->bool)->bool) (y :A))
                         (s :A->bool)))
                       (((~) :bool->bool)
                        (((R :A->A->bool) (a :A)) (y :A))))) (y :A))))))))
              ((((/\) :bool->bool->bool)
                (((!) :(A->bool)->bool)
                 (\(x :A).
                  ((((==>) :bool->bool->bool)
                    ((((IN) :A->(A->bool)->bool) (x :A))
                     ((GSPEC :(A->bool)->A->bool)
                      (\(v :A).
                       (((?) :(A->bool)->bool)
                        (\(y :A).
                         ((((SETSPEC :A->bool->A->bool) (v :A))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :A->(A->bool)->bool) (y :A))
                              (s :A->bool)))
                            (((~) :bool->bool)
                             (((R :A->A->bool) (a :A)) (y :A)))))
                          (y :A))))))))
                   (((R :A->A->bool) (x :A)) (x :A))))))
               ((((/\) :bool->bool->bool)
                 (((!) :(A->bool)->bool)
                  (\(x :A).
                   (((!) :(A->bool)->bool)
                    (\(y :A).
                     ((((==>) :bool->bool->bool)
                       (((R :A->A->bool) (x :A)) (y :A)))
                      (((R :A->A->bool) (y :A)) (x :A))))))))
                ((((/\) :bool->bool->bool)
                  (((!) :(A->bool)->bool)
                   (\(x :A).
                    (((!) :(A->bool)->bool)
                     (\(y :A).
                      (((!) :(A->bool)->bool)
                       (\(z :A).
                        ((((==>) :bool->bool->bool)
                          ((((/\) :bool->bool->bool)
                            (((R :A->A->bool) (x :A)) (y :A)))
                           (((R :A->A->bool) (y :A)) (z :A))))
                         (((R :A->A->bool) (x :A)) (z :A))))))))))
                 (((!) :(A->bool)->bool)
                  (\(x :A).
                   ((((==>) :bool->bool->bool)
                     ((((IN) :A->(A->bool)->bool) (x :A))
                      ((GSPEC :(A->bool)->A->bool)
                       (\(v :A).
                        (((?) :(A->bool)->bool)
                         (\(y :A).
                          ((((SETSPEC :A->bool->A->bool) (v :A))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :A->(A->bool)->bool) (y :A))
                               (s :A->bool)))
                             (((~) :bool->bool)
                              (((R :A->A->bool) (a :A)) (y :A)))))
                           (y :A))))))))
                    ((((=) :num->num->bool)
                      ((CARD :(A->bool)->num)
                       ((GSPEC :(A->bool)->A->bool)
                        (\(v :A).
                         (((?) :(A->bool)->bool)
                          (\(y :A).
                           ((((SETSPEC :A->bool->A->bool) (v :A))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :A->(A->bool)->bool) (y :A))
                                ((GSPEC :(A->bool)->A->bool)
                                 (\(v :A).
                                  (((?) :(A->bool)->bool)
                                   (\(y :A).
                                    ((((SETSPEC :A->bool->A->bool)
                                       (v :A))
                                      ((((/\) :bool->bool->bool)
                                        ((((IN) :A->(A->bool)->bool)
                                          (y :A)) (s :A->bool)))
                                       (((~) :bool->bool)
                                        (((R :A->A->bool) (a :A))
                                         (y :A))))) (y :A))))))))
                              (((R :A->A->bool) (x :A)) (y :A))))
                            (y :A)))))))) (k :num)))))))))) [32]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [IN_ELIM_THM; FINITE_RESTRICT]),8,14,13,12,11,10,16,31;
            (num_divides:num->num->bool) (k:num)
            ((CARD:(A->bool)->num)
            {(y:A) | (y:A) IN (s:A->bool) /\
                     ~(R:A->A->bool) (a:A) (y:A)})
            ==> (num_divides:num->num->bool) (k:num)
                ((CARD:(A->bool)->num) (s:A->bool)) [33]
            proof
              assume (num_divides:num->num->bool) (k:num)
                     ((CARD:(A->bool)->num)
                     {(y:A) | (y:A) IN (s:A->bool) /\
                              ~(R:A->A->bool) (a:A) (y:A)}) [34];
              ((((/\) :bool->bool->bool)
                ((FINITE :(A->bool)->bool) (s :A->bool)))
               ((((/\) :bool->bool->bool)
                 ((((=) :(A->bool)->(A->bool)->bool)
                   ((((INTER) :(A->bool)->(A->bool)->A->bool)
                     ((GSPEC :(A->bool)->A->bool)
                      (\(v :A).
                       (((?) :(A->bool)->bool)
                        (\(y :A).
                         ((((SETSPEC :A->bool->A->bool) (v :A))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :A->(A->bool)->bool) (y :A))
                              (s :A->bool)))
                            (((R :A->A->bool) (a :A)) (y :A)))) (y :A)))))))
                    ((GSPEC :(A->bool)->A->bool)
                     (\(v :A).
                      (((?) :(A->bool)->bool)
                       (\(y :A).
                        ((((SETSPEC :A->bool->A->bool) (v :A))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :A->(A->bool)->bool) (y :A))
                             (s :A->bool)))
                           (((~) :bool->bool)
                            (((R :A->A->bool) (a :A)) (y :A)))))
                         (y :A)))))))) (EMPTY :A->bool)))
                ((((=) :(A->bool)->(A->bool)->bool)
                  ((((UNION) :(A->bool)->(A->bool)->A->bool)
                    ((GSPEC :(A->bool)->A->bool)
                     (\(v :A).
                      (((?) :(A->bool)->bool)
                       (\(y :A).
                        ((((SETSPEC :A->bool->A->bool) (v :A))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :A->(A->bool)->bool) (y :A))
                             (s :A->bool)))
                           (((R :A->A->bool) (a :A)) (y :A)))) (y :A)))))))
                   ((GSPEC :(A->bool)->A->bool)
                    (\(v :A).
                     (((?) :(A->bool)->bool)
                      (\(y :A).
                       ((((SETSPEC :A->bool->A->bool) (v :A))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :A->(A->bool)->bool) (y :A))
                            (s :A->bool)))
                          (((~) :bool->bool)
                           (((R :A->A->bool) (a :A)) (y :A))))) (y :A))))))))
                 (s :A->bool)))) [35]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),8,14,13,12,11,10,16,34;
              (CARD:(A->bool)->num)
              {(y:A) | (y:A) IN (s:A->bool) /\
                       (R:A->A->bool) (a:A) (y:A)} +
              (CARD:(A->bool)->num)
              {(y:A) | (y:A) IN (s:A->bool) /\
                       ~(R:A->A->bool) (a:A) (y:A)} =
              (CARD:(A->bool)->num) (s:A->bool) [36]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_UNION_EQ),8,14,13,12,11,10,16,34,35;
              (CARD:(A->bool)->num) (s:A->bool) =
              (CARD:(A->bool)->num)
              {(y:A) | (y:A) IN (s:A->bool) /\
                       (R:A->A->bool) (a:A) (y:A)} +
              (CARD:(A->bool)->num)
              {(y:A) | (y:A) IN (s:A->bool) /\
                       ~(R:A->A->bool) (a:A) (y:A)} [37]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),8,14,13,12,11,10,16,34,36;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "CARD(s) = CARD {y | y IN s /\\ (R:A->A->bool) a y} +\n                          CARD {y | y IN s /\\ ~(R a y)}")
  (fun th -> ASM_SIMP_TAC [th; DIVIDES_ADD; DIVIDES_REFL])),8,14,13,12,11,10,16,34,37;
            ((((==>) :bool->bool->bool)
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((<) :num->num->bool)
                    ((CARD :(A->bool)->num)
                     ((GSPEC :(A->bool)->A->bool)
                      (\(v :A).
                       (((?) :(A->bool)->bool)
                        (\(y :A).
                         ((((SETSPEC :A->bool->A->bool) (v :A))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :A->(A->bool)->bool) (y :A))
                              (s :A->bool)))
                            (((~) :bool->bool)
                             (((R :A->A->bool) (a :A)) (y :A)))))
                          (y :A))))))))
                   ((CARD :(A->bool)->num) (s :A->bool))))
                 ((((/\) :bool->bool->bool)
                   ((FINITE :(A->bool)->bool)
                    ((GSPEC :(A->bool)->A->bool)
                     (\(v :A).
                      (((?) :(A->bool)->bool)
                       (\(y :A).
                        ((((SETSPEC :A->bool->A->bool) (v :A))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :A->(A->bool)->bool) (y :A))
                             (s :A->bool)))
                           (((~) :bool->bool)
                            (((R :A->A->bool) (a :A)) (y :A)))))
                         (y :A))))))))
                  ((((/\) :bool->bool->bool)
                    (((!) :(A->bool)->bool)
                     (\(x :A).
                      ((((==>) :bool->bool->bool)
                        ((((IN) :A->(A->bool)->bool) (x :A))
                         ((GSPEC :(A->bool)->A->bool)
                          (\(v :A).
                           (((?) :(A->bool)->bool)
                            (\(y :A).
                             ((((SETSPEC :A->bool->A->bool) (v :A))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :A->(A->bool)->bool) (y :A))
                                  (s :A->bool)))
                                (((~) :bool->bool)
                                 (((R :A->A->bool) (a :A)) (y :A)))))
                              (y :A))))))))
                       (((R :A->A->bool) (x :A)) (x :A))))))
                   ((((/\) :bool->bool->bool)
                     (((!) :(A->bool)->bool)
                      (\(x :A).
                       (((!) :(A->bool)->bool)
                        (\(y :A).
                         ((((==>) :bool->bool->bool)
                           (((R :A->A->bool) (x :A)) (y :A)))
                          (((R :A->A->bool) (y :A)) (x :A))))))))
                    ((((/\) :bool->bool->bool)
                      (((!) :(A->bool)->bool)
                       (\(x :A).
                        (((!) :(A->bool)->bool)
                         (\(y :A).
                          (((!) :(A->bool)->bool)
                           (\(z :A).
                            ((((==>) :bool->bool->bool)
                              ((((/\) :bool->bool->bool)
                                (((R :A->A->bool) (x :A)) (y :A)))
                               (((R :A->A->bool) (y :A)) (z :A))))
                             (((R :A->A->bool) (x :A)) (z :A))))))))))
                     (((!) :(A->bool)->bool)
                      (\(x :A).
                       ((((==>) :bool->bool->bool)
                         ((((IN) :A->(A->bool)->bool) (x :A))
                          ((GSPEC :(A->bool)->A->bool)
                           (\(v :A).
                            (((?) :(A->bool)->bool)
                             (\(y :A).
                              ((((SETSPEC :A->bool->A->bool) (v :A))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :A->(A->bool)->bool) (y :A))
                                   (s :A->bool)))
                                 (((~) :bool->bool)
                                  (((R :A->A->bool) (a :A)) (y :A)))))
                               (y :A))))))))
                        ((((=) :num->num->bool)
                          ((CARD :(A->bool)->num)
                           ((GSPEC :(A->bool)->A->bool)
                            (\(v :A).
                             (((?) :(A->bool)->bool)
                              (\(y :A).
                               ((((SETSPEC :A->bool->A->bool) (v :A))
                                 ((((/\) :bool->bool->bool)
                                   ((((IN) :A->(A->bool)->bool) (y :A))
                                    ((GSPEC :(A->bool)->A->bool)
                                     (\(v :A).
                                      (((?) :(A->bool)->bool)
                                       (\(y :A).
                                        ((((SETSPEC :A->bool->A->bool)
                                           (v :A))
                                          ((((/\) :bool->bool->bool)
                                            ((((IN) :A->(A->bool)->bool)
                                              (y :A)) (s :A->bool)))
                                           (((~) :bool->bool)
                                            (((R :A->A->bool) (a :A))
                                             (y :A))))) (y :A))))))))
                                  (((R :A->A->bool) (x :A)) (y :A))))
                                (y :A)))))))) (k :num)))))))))))
               (((num_divides :num->num->bool) (k :num))
                ((CARD :(A->bool)->num)
                 ((GSPEC :(A->bool)->A->bool)
                  (\(v :A).
                   (((?) :(A->bool)->bool)
                    (\(y :A).
                     ((((SETSPEC :A->bool->A->bool) (v :A))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :A->(A->bool)->bool) (y :A))
                          (s :A->bool)))
                        (((~) :bool->bool)
                         (((R :A->A->bool) (a :A)) (y :A))))) (y :A))))))))))
             (((num_divides :num->num->bool) (k :num))
              ((CARD :(A->bool)->num) (s :A->bool)))) [38]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),8,14,13,12,11,10,16,32,33;
            ((((==>) :bool->bool->bool)
              ((((==>) :bool->bool->bool)
                ((((<) :num->num->bool)
                  ((CARD :(A->bool)->num)
                   ((GSPEC :(A->bool)->A->bool)
                    (\(v :A).
                     (((?) :(A->bool)->bool)
                      (\(y :A).
                       ((((SETSPEC :A->bool->A->bool) (v :A))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :A->(A->bool)->bool) (y :A))
                            (s :A->bool)))
                          (((~) :bool->bool)
                           (((R :A->A->bool) (a :A)) (y :A))))) (y :A))))))))
                 ((CARD :(A->bool)->num) (s :A->bool))))
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((FINITE :(A->bool)->bool)
                    ((GSPEC :(A->bool)->A->bool)
                     (\(v :A).
                      (((?) :(A->bool)->bool)
                       (\(y :A).
                        ((((SETSPEC :A->bool->A->bool) (v :A))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :A->(A->bool)->bool) (y :A))
                             (s :A->bool)))
                           (((~) :bool->bool)
                            (((R :A->A->bool) (a :A)) (y :A)))))
                         (y :A))))))))
                  ((((/\) :bool->bool->bool)
                    (((!) :(A->bool)->bool)
                     (\(x :A).
                      ((((==>) :bool->bool->bool)
                        ((((IN) :A->(A->bool)->bool) (x :A))
                         ((GSPEC :(A->bool)->A->bool)
                          (\(v :A).
                           (((?) :(A->bool)->bool)
                            (\(y :A).
                             ((((SETSPEC :A->bool->A->bool) (v :A))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :A->(A->bool)->bool) (y :A))
                                  (s :A->bool)))
                                (((~) :bool->bool)
                                 (((R :A->A->bool) (a :A)) (y :A)))))
                              (y :A))))))))
                       (((R :A->A->bool) (x :A)) (x :A))))))
                   ((((/\) :bool->bool->bool)
                     (((!) :(A->bool)->bool)
                      (\(x :A).
                       (((!) :(A->bool)->bool)
                        (\(y :A).
                         ((((==>) :bool->bool->bool)
                           (((R :A->A->bool) (x :A)) (y :A)))
                          (((R :A->A->bool) (y :A)) (x :A))))))))
                    ((((/\) :bool->bool->bool)
                      (((!) :(A->bool)->bool)
                       (\(x :A).
                        (((!) :(A->bool)->bool)
                         (\(y :A).
                          (((!) :(A->bool)->bool)
                           (\(z :A).
                            ((((==>) :bool->bool->bool)
                              ((((/\) :bool->bool->bool)
                                (((R :A->A->bool) (x :A)) (y :A)))
                               (((R :A->A->bool) (y :A)) (z :A))))
                             (((R :A->A->bool) (x :A)) (z :A))))))))))
                     (((!) :(A->bool)->bool)
                      (\(x :A).
                       ((((==>) :bool->bool->bool)
                         ((((IN) :A->(A->bool)->bool) (x :A))
                          ((GSPEC :(A->bool)->A->bool)
                           (\(v :A).
                            (((?) :(A->bool)->bool)
                             (\(y :A).
                              ((((SETSPEC :A->bool->A->bool) (v :A))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :A->(A->bool)->bool) (y :A))
                                   (s :A->bool)))
                                 (((~) :bool->bool)
                                  (((R :A->A->bool) (a :A)) (y :A)))))
                               (y :A))))))))
                        ((((=) :num->num->bool)
                          ((CARD :(A->bool)->num)
                           ((GSPEC :(A->bool)->A->bool)
                            (\(v :A).
                             (((?) :(A->bool)->bool)
                              (\(y :A).
                               ((((SETSPEC :A->bool->A->bool) (v :A))
                                 ((((/\) :bool->bool->bool)
                                   ((((IN) :A->(A->bool)->bool) (y :A))
                                    ((GSPEC :(A->bool)->A->bool)
                                     (\(v :A).
                                      (((?) :(A->bool)->bool)
                                       (\(y :A).
                                        ((((SETSPEC :A->bool->A->bool)
                                           (v :A))
                                          ((((/\) :bool->bool->bool)
                                            ((((IN) :A->(A->bool)->bool)
                                              (y :A)) (s :A->bool)))
                                           (((~) :bool->bool)
                                            (((R :A->A->bool) (a :A))
                                             (y :A))))) (y :A))))))))
                                  (((R :A->A->bool) (x :A)) (y :A))))
                                (y :A)))))))) (k :num))))))))))
                (((num_divides :num->num->bool) (k :num))
                 ((CARD :(A->bool)->num)
                  ((GSPEC :(A->bool)->A->bool)
                   (\(v :A).
                    (((?) :(A->bool)->bool)
                     (\(y :A).
                      ((((SETSPEC :A->bool->A->bool) (v :A))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :A->(A->bool)->bool) (y :A))
                           (s :A->bool)))
                         (((~) :bool->bool)
                          (((R :A->A->bool) (a :A)) (y :A))))) (y :A)))))))))))
             (((num_divides :num->num->bool) (k :num))
              ((CARD :(A->bool)->num) (s :A->bool)))) [39]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMP_IMP]),8,14,13,12,11,10,16,38;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (SPEC (parse_term "{y:A | y IN s /\\ ~(R (a:A) y)}")))),4,8,14,13,12,11,10,16,39;
          (?(x:A). (x:A) IN (s:A->bool))
          ==> (num_divides:num->num->bool) (k:num)
              ((CARD:(A->bool)->num) (s:A->bool)) [40]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "a:A"))),4,8,14,13,12,11,10,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]))),4,8,14,13,12,11,10,40;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT STRIP_TAC),4,8,9;
    qed
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "s:A->bool = {}")),4,5,7;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (WF_INDUCT_TAC (parse_term "CARD(s:A->bool)")),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* With explicit restricted quantification.                                  *)
(* ------------------------------------------------------------------------- *)

let EQUIVALENCE_UNIFORM_PARTITION_RESTRICT = Miz3_inline.prove
 (`!R s k. FINITE s /\
           (!x. x IN s ==> R x x) /\
           (!x y. x IN s /\ y IN s /\ R x y ==> R y x) /\
           (!x y z. x IN s /\ y IN s /\ z IN s /\ R x y /\ R y z ==> R x z) /\
           (!x:A. x IN s ==> CARD {y | y IN s /\ R x y} = k)
           ==> k divides (CARD s)`,
  ("@binding:100/friendship.ml:89:4:EQUIVALENCE_UNIFORM_PARTITION_RESTRICT:0", {miz|!(R:A->A->bool) (s:A->bool) (k:num).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (!(x:A). (x:A) IN (s:A->bool) ==> (R:A->A->bool) (x:A) (x:A)) /\
    (!(x:A) (y:A).
         (x:A) IN (s:A->bool) /\
         (y:A) IN (s:A->bool) /\
         (R:A->A->bool) (x:A) (y:A)
         ==> (R:A->A->bool) (y:A) (x:A)) /\
    (!(x:A) (y:A) (z:A).
         (x:A) IN (s:A->bool) /\
         (y:A) IN (s:A->bool) /\
         (z:A) IN (s:A->bool) /\
         (R:A->A->bool) (x:A) (y:A) /\
         (R:A->A->bool) (y:A) (z:A)
         ==> (R:A->A->bool) (x:A) (z:A)) /\
    (!(x:A).
         (x:A) IN (s:A->bool)
         ==> (CARD:(A->bool)->num)
             {(y:A) | (y:A) IN (s:A->bool) /\
                      (R:A->A->bool) (x:A) (y:A)} =
             (k:num))
    ==> (num_divides:num->num->bool) (k:num)
        ((CARD:(A->bool)->num) (s:A->bool)) [1]
proof
  !(R:A->A->bool) (k:num) (s:A->bool).
      (!(x:A).
           (x:A) IN (s:A->bool)
           ==> (CARD:(A->bool)->num)
               {(y:A) | (y:A) IN (s:A->bool) /\
                        (R:A->A->bool) (x:A) (y:A)} =
               (k:num))
      ==> (!(x:A) (y:A) (z:A).
               (x:A) IN (s:A->bool) /\
               (y:A) IN (s:A->bool) /\
               (z:A) IN (s:A->bool) /\
               (R:A->A->bool) (x:A) (y:A) /\
               (R:A->A->bool) (y:A) (z:A)
               ==> (R:A->A->bool) (x:A) (z:A))
      ==> (!(x:A) (y:A).
               (x:A) IN (s:A->bool) /\
               (y:A) IN (s:A->bool) /\
               (R:A->A->bool) (x:A) (y:A)
               ==> (R:A->A->bool) (y:A) (x:A))
      ==> (!(x:A). (x:A) IN (s:A->bool) ==> (R:A->A->bool) (x:A) (x:A))
      ==> (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (num_divides:num->num->bool) (k:num)
          ((CARD:(A->bool)->num) (s:A->bool)) [2]
  proof
    let R be A->A->bool;
    let k be num;
    let s be A->bool;
    assume !(x:A).
               (x:A) IN (s:A->bool)
               ==> (CARD:(A->bool)->num)
                   {(y:A) | (y:A) IN (s:A->bool) /\
                            (R:A->A->bool) (x:A) (y:A)} =
                   (k:num) [3];
    assume !(x:A) (y:A) (z:A).
               (x:A) IN (s:A->bool) /\
               (y:A) IN (s:A->bool) /\
               (z:A) IN (s:A->bool) /\
               (R:A->A->bool) (x:A) (y:A) /\
               (R:A->A->bool) (y:A) (z:A)
               ==> (R:A->A->bool) (x:A) (z:A) [4];
    assume !(x:A) (y:A).
               (x:A) IN (s:A->bool) /\
               (y:A) IN (s:A->bool) /\
               (R:A->A->bool) (x:A) (y:A)
               ==> (R:A->A->bool) (y:A) (x:A) [5];
    assume !(x:A). (x:A) IN (s:A->bool) ==> (R:A->A->bool) (x:A) (x:A) [6];
    assume (FINITE:(A->bool)->bool) (s:A->bool) [7];
    !(x:A) (y:A) (z:A).
        (((((x:A) IN (s:A->bool) /\ (y:A) IN (s:A->bool)) /\
           (R:A->A->bool) (x:A) (y:A)) /\
          (y:A) IN (s:A->bool)) /\
         (z:A) IN (s:A->bool)) /\
        (R:A->A->bool) (y:A) (z:A)
        ==> (R:A->A->bool) (x:A) (z:A) [8]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),7,6,5,4,3;
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (!(x:A). (x:A) IN (s:A->bool) ==> (R:A->A->bool) (x:A) (x:A)) /\
    (!(x:A) (y:A).
         (x:A) IN (s:A->bool) /\
         (y:A) IN (s:A->bool) /\
         (R:A->A->bool) (x:A) (y:A)
         ==> (R:A->A->bool) (y:A) (x:A)) /\
    (!(x:A) (y:A) (z:A).
         ((x:A) IN (s:A->bool) /\
          (y:A) IN (s:A->bool) /\
          (R:A->A->bool) (x:A) (y:A)) /\
         (y:A) IN (s:A->bool) /\
         (z:A) IN (s:A->bool) /\
         (R:A->A->bool) (y:A) (z:A)
         ==> (R:A->A->bool) (x:A) (z:A)) /\
    (!(x:A).
         (x:A) IN (s:A->bool)
         ==> (CARD:(A->bool)->num)
             {(y:A) | (y:A) IN (s:A->bool) /\
                      (y:A) IN (s:A->bool) /\
                      (R:A->A->bool) (x:A) (y:A)} =
             (k:num)) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [CONJ_ASSOC]),7,6,5,4,3,8;
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (!(x:A).
         (x:A) IN (s:A->bool)
         ==> (\(x:A) (y:A).
                  (x:A) IN (s:A->bool) /\
                  (y:A) IN (s:A->bool) /\
                  (R:A->A->bool) (x:A) (y:A))
             (x:A)
             (x:A)) /\
    (!(x:A) (y:A).
         (\(x:A) (y:A).
              (x:A) IN (s:A->bool) /\
              (y:A) IN (s:A->bool) /\
              (R:A->A->bool) (x:A) (y:A))
         (x:A)
         (y:A)
         ==> (\(x:A) (y:A).
                  (x:A) IN (s:A->bool) /\
                  (y:A) IN (s:A->bool) /\
                  (R:A->A->bool) (x:A) (y:A))
             (y:A)
             (x:A)) /\
    (!(x:A) (y:A) (z:A).
         (\(x:A) (y:A).
              (x:A) IN (s:A->bool) /\
              (y:A) IN (s:A->bool) /\
              (R:A->A->bool) (x:A) (y:A))
         (x:A)
         (y:A) /\
         (\(x:A) (y:A).
              (x:A) IN (s:A->bool) /\
              (y:A) IN (s:A->bool) /\
              (R:A->A->bool) (x:A) (y:A))
         (y:A)
         (z:A)
         ==> (\(x:A) (y:A).
                  (x:A) IN (s:A->bool) /\
                  (y:A) IN (s:A->bool) /\
                  (R:A->A->bool) (x:A) (y:A))
             (x:A)
             (z:A)) /\
    (!(x:A).
         (x:A) IN (s:A->bool)
         ==> (CARD:(A->bool)->num)
             {(y:A) | (y:A) IN (s:A->bool) /\
                      (\(x:A) (y:A).
                           (x:A) IN (s:A->bool) /\
                           (y:A) IN (s:A->bool) /\
                           (R:A->A->bool) (x:A) (y:A))
                      (x:A)
                      (y:A)} =
             (k:num)) [10]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC [])),7,6,5,4,3,9;
    ?(R:A->A->bool).
        (FINITE:(A->bool)->bool) (s:A->bool) /\
        (!(x:A). (x:A) IN (s:A->bool) ==> (R:A->A->bool) (x:A) (x:A)) /\
        (!(x:A) (y:A).
             (R:A->A->bool) (x:A) (y:A) ==> (R:A->A->bool) (y:A) (x:A)) /\
        (!(x:A) (y:A) (z:A).
             (R:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
             ==> (R:A->A->bool) (x:A) (z:A)) /\
        (!(x:A).
             (x:A) IN (s:A->bool)
             ==> (CARD:(A->bool)->num)
                 {(y:A) | (y:A) IN (s:A->bool) /\
                          (R:A->A->bool) (x:A) (y:A)} =
                 (k:num)) [11]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\x y:A. x IN s /\\ y IN s /\\ R x y")),7,6,5,4,3,10;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQUIVALENCE_UNIFORM_PARTITION),7,6,5,4,3,11;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* General theorem about pairing up elements of a set.                       *)
(* ------------------------------------------------------------------------- *)

let ELEMENTS_PAIR_UP = Miz3_inline.prove
 (`!s r. FINITE s /\
         (!x. x IN s ==> ~(r x x)) /\
         (!x y. x IN s /\ y IN s /\ r x y ==> r y x) /\
         (!x:A. x IN s ==> ?!y. y IN s /\ r x y)
         ==> EVEN(CARD s)`,
  ("@binding:100/friendship.ml:104:4:ELEMENTS_PAIR_UP:0", {miz|!(s:A->bool) (r:A->A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (!(x:A). (x:A) IN (s:A->bool) ==> ~(r:A->A->bool) (x:A) (x:A)) /\
    (!(x:A) (y:A).
         (x:A) IN (s:A->bool) /\
         (y:A) IN (s:A->bool) /\
         (r:A->A->bool) (x:A) (y:A)
         ==> (r:A->A->bool) (y:A) (x:A)) /\
    (!(x:A).
         (x:A) IN (s:A->bool)
         ==> (?!(y:A).
                  (y:A) IN (s:A->bool) /\ (r:A->A->bool) (x:A) (y:A)))
    ==> (EVEN:num->bool) ((CARD:(A->bool)->num) (s:A->bool)) [1]
proof
  !(r:A->A->bool) (s:A->bool).
      (FINITE:(A->bool)->bool) (s:A->bool) /\
      (!(x:A). (x:A) IN (s:A->bool) ==> ~(r:A->A->bool) (x:A) (x:A)) /\
      (!(x:A) (y:A).
           (x:A) IN (s:A->bool) /\
           (y:A) IN (s:A->bool) /\
           (r:A->A->bool) (x:A) (y:A)
           ==> (r:A->A->bool) (y:A) (x:A)) /\
      (!(x:A).
           (x:A) IN (s:A->bool)
           ==> (?!(y:A).
                    (y:A) IN (s:A->bool) /\ (r:A->A->bool) (x:A) (y:A)))
      ==> (EVEN:num->bool) ((CARD:(A->bool)->num) (s:A->bool)) [2]
  proof
    let r be A->A->bool;
    let s be A->bool;
    (!(s':A->bool).
         (CARD:(A->bool)->num) (s':A->bool) <
         (CARD:(A->bool)->num) (s:A->bool)
         ==> (FINITE:(A->bool)->bool) (s':A->bool) /\
             (!(x:A).
                  (x:A) IN (s':A->bool) ==> ~(r:A->A->bool) (x:A) (x:A)) /\
             (!(x:A) (y:A).
                  (x:A) IN (s':A->bool) /\
                  (y:A) IN (s':A->bool) /\
                  (r:A->A->bool) (x:A) (y:A)
                  ==> (r:A->A->bool) (y:A) (x:A)) /\
             (!(x:A).
                  (x:A) IN (s':A->bool)
                  ==> (?!(y:A).
                           (y:A) IN (s':A->bool) /\
                           (r:A->A->bool) (x:A) (y:A)))
         ==> (EVEN:num->bool) ((CARD:(A->bool)->num) (s':A->bool)))
    ==> (FINITE:(A->bool)->bool) (s:A->bool) /\
        (!(x:A). (x:A) IN (s:A->bool) ==> ~(r:A->A->bool) (x:A) (x:A)) /\
        (!(x:A) (y:A).
             (x:A) IN (s:A->bool) /\
             (y:A) IN (s:A->bool) /\
             (r:A->A->bool) (x:A) (y:A)
             ==> (r:A->A->bool) (y:A) (x:A)) /\
        (!(x:A).
             (x:A) IN (s:A->bool)
             ==> (?!(y:A).
                      (y:A) IN (s:A->bool) /\
                      (r:A->A->bool) (x:A) (y:A)))
    ==> (EVEN:num->bool) ((CARD:(A->bool)->num) (s:A->bool)) [3]
    proof
      assume !(s':A->bool).
                 (CARD:(A->bool)->num) (s':A->bool) <
                 (CARD:(A->bool)->num) (s:A->bool)
                 ==> (FINITE:(A->bool)->bool) (s':A->bool) /\
                     (!(x:A).
                          (x:A) IN (s':A->bool)
                          ==> ~(r:A->A->bool) (x:A) (x:A)) /\
                     (!(x:A) (y:A).
                          (x:A) IN (s':A->bool) /\
                          (y:A) IN (s':A->bool) /\
                          (r:A->A->bool) (x:A) (y:A)
                          ==> (r:A->A->bool) (y:A) (x:A)) /\
                     (!(x:A).
                          (x:A) IN (s':A->bool)
                          ==> (?!(y:A).
                                   (y:A) IN (s':A->bool) /\
                                   (r:A->A->bool) (x:A) (y:A)))
                 ==> (EVEN:num->bool)
                     ((CARD:(A->bool)->num) (s':A->bool)) [4];
      (!(x:A).
           (x:A) IN (s:A->bool)
           ==> (?!(y:A).
                    (y:A) IN (s:A->bool) /\ (r:A->A->bool) (x:A) (y:A)))
      ==> (!(x:A) (y:A).
               (x:A) IN (s:A->bool) /\
               (y:A) IN (s:A->bool) /\
               (r:A->A->bool) (x:A) (y:A)
               ==> (r:A->A->bool) (y:A) (x:A))
      ==> (!(x:A).
               (x:A) IN (s:A->bool) ==> ~(r:A->A->bool) (x:A) (x:A))
      ==> (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (EVEN:num->bool) ((CARD:(A->bool)->num) (s:A->bool)) [5]
      proof
        assume !(x:A).
                   (x:A) IN (s:A->bool)
                   ==> (?!(y:A).
                            (y:A) IN (s:A->bool) /\
                            (r:A->A->bool) (x:A) (y:A)) [6];
        assume !(x:A) (y:A).
                   (x:A) IN (s:A->bool) /\
                   (y:A) IN (s:A->bool) /\
                   (r:A->A->bool) (x:A) (y:A)
                   ==> (r:A->A->bool) (y:A) (x:A) [7];
        assume !(x:A).
                   (x:A) IN (s:A->bool) ==> ~(r:A->A->bool) (x:A) (x:A) [8];
        assume (FINITE:(A->bool)->bool) (s:A->bool) [9];
        (s:A->bool) = {}
        ==> (EVEN:num->bool) ((CARD:(A->bool)->num) (s:A->bool)) [10]
        proof
          assume (s:A->bool) = {} [11];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [CARD_CLAUSES; ARITH]),4,9,8,7,6,11;
        ~((s:A->bool) = {})
        ==> (EVEN:num->bool) ((CARD:(A->bool)->num) (s:A->bool)) [12]
        proof
          assume ~((s:A->bool) = {}) [13];
          !(a:A).
              (a:A) IN (s:A->bool)
              ==> (EVEN:num->bool) ((CARD:(A->bool)->num) (s:A->bool)) [14]
          proof
            let a be A;
            assume (a:A) IN (s:A->bool) [15];
            !(b:A).
                (r:A->A->bool) (a:A) (b:A)
                ==> (b:A) IN (s:A->bool)
                ==> (EVEN:num->bool)
                    ((CARD:(A->bool)->num) (s:A->bool)) [16]
            proof
              let b be A;
              assume (r:A->A->bool) (a:A) (b:A) [17];
              assume (b:A) IN (s:A->bool) [18];
              (s:A->bool) DELETE (a:A) DELETE (b:A) PSUBSET (s:A->bool) /\
              (FINITE:(A->bool)->bool) (s:A->bool) [19]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),9,8,7,6,15,18,17;
              (CARD:(A->bool)->num)
              ((s:A->bool) DELETE (a:A) DELETE (b:A)) <
              (CARD:(A->bool)->num) (s:A->bool) [20]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_PSUBSET),9,8,7,6,15,18,17,19;
              !(x:A).
                  ((x:A) IN (s:A->bool) /\ ~((x:A) = (a:A))) /\
                  ~((x:A) = (b:A))
                  ==> (?!(y:A).
                           (((y:A) IN (s:A->bool) /\ ~((y:A) = (a:A))) /\
                            ~((y:A) = (b:A))) /\
                           (r:A->A->bool) (x:A) (y:A)) [21]
              proof
                let x be A;
                ~((x:A) = (b:A))
                ==> ~((x:A) = (a:A))
                ==> (x:A) IN (s:A->bool)
                ==> (?!(y:A).
                         (((y:A) IN (s:A->bool) /\ ~((y:A) = (a:A))) /\
                          ~((y:A) = (b:A))) /\
                         (r:A->A->bool) (x:A) (y:A)) [22]
                proof
                  assume ~((x:A) = (b:A)) [23];
                  assume ~((x:A) = (a:A)) [24];
                  assume (x:A) IN (s:A->bool) [25];
                  !(y:A).
                      ((y:A) IN (s:A->bool) /\
                       (r:A->A->bool) (x:A) (y:A)) =
                      ((((y:A) IN (s:A->bool) /\ ~((y:A) = (a:A))) /\
                        ~((y:A) = (b:A))) /\
                       (r:A->A->bool) (x:A) (y:A)) [26]
                  proof
                    let y be A;
                    (y:A) IN (s:A->bool) /\ (r:A->A->bool) (x:A) (y:A)
                    ==> ~((y:A) = (a:A)) /\ ~((y:A) = (b:A)) [27]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),9,8,7,6,15,18,17,25,24,23;
                    (y:A) IN (s:A->bool) /\ (r:A->A->bool) (x:A) (y:A)
                    ==> (((y:A) IN (s:A->bool) /\ ~((y:A) = (a:A))) /\
                         ~((y:A) = (b:A))) /\
                        (r:A->A->bool) (x:A) (y:A) [28]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC []),9,8,7,6,15,18,17,25,24,23,27;
                    (((y:A) IN (s:A->bool) /\ ~((y:A) = (a:A))) /\
                     ~((y:A) = (b:A))) /\
                    (r:A->A->bool) (x:A) (y:A)
                    ==> (y:A) IN (s:A->bool) /\
                        (r:A->A->bool) (x:A) (y:A) [29]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC []),9,8,7,6,15,18,17,25,24,23;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (EQ_TAC),9,8,7,6,15,18,17,25,24,23,28,29;
                  !(x':A).
                      ((x':A) IN (s:A->bool) /\
                       (r:A->A->bool) (x:A) (x':A)) =
                      ((((x':A) IN (s:A->bool) /\ ~((x':A) = (a:A))) /\
                        ~((x':A) = (b:A))) /\
                       (r:A->A->bool) (x:A) (x':A)) [30]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "y:A")),9,8,7,6,15,18,17,25,24,23,26;
                  (\(y:A).
                       (y:A) IN (s:A->bool) /\
                       (r:A->A->bool) (x:A) (y:A)) =
                  (\(y:A).
                       (((y:A) IN (s:A->bool) /\ ~((y:A) = (a:A))) /\
                        ~((y:A) = (b:A))) /\
                       (r:A->A->bool) (x:A) (y:A)) [31]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),9,8,7,6,15,18,17,25,24,23,30;
                  (?!(y:A).
                       (y:A) IN (s:A->bool) /\
                       (r:A->A->bool) (x:A) (y:A)) =
                  (?!(y:A).
                       (((y:A) IN (s:A->bool) /\ ~((y:A) = (a:A))) /\
                        ~((y:A) = (b:A))) /\
                       (r:A->A->bool) (x:A) (y:A)) [32]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),9,8,7,6,15,18,17,25,24,23,31;
                  (?!(y:A).
                       (y:A) IN (s:A->bool) /\
                       (r:A->A->bool) (x:A) (y:A))
                  ==> (?!(y:A).
                           (((y:A) IN (s:A->bool) /\ ~((y:A) = (a:A))) /\
                            ~((y:A) = (b:A))) /\
                           (r:A->A->bool) (x:A) (y:A)) [33]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP),9,8,7,6,15,18,17,25,24,23,32;
                  ((x:A) IN (s:A->bool)
                   ==> (?!(y:A).
                            (y:A) IN (s:A->bool) /\
                            (r:A->A->bool) (x:A) (y:A)))
                  ==> (?!(y:A).
                           (((y:A) IN (s:A->bool) /\ ~((y:A) = (a:A))) /\
                            ~((y:A) = (b:A))) /\
                           (r:A->A->bool) (x:A) (y:A)) [34]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ASSUME (parse_term "x:A IN s")]),9,8,7,6,15,18,17,25,24,23,33;
                  (!(x:A).
                       (x:A) IN (s:A->bool)
                       ==> (?!(y:A).
                                (y:A) IN (s:A->bool) /\
                                (r:A->A->bool) (x:A) (y:A)))
                  ==> (?!(y:A).
                           (((y:A) IN (s:A->bool) /\ ~((y:A) = (a:A))) /\
                            ~((y:A) = (b:A))) /\
                           (r:A->A->bool) (x:A) (y:A)) [35]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "x:A")))),9,8,7,6,15,18,17,25,24,23,34;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (ASSUME (parse_term "!x:A. x IN s ==> (?!y. y IN s /\\ r x y)"))),9,8,7,6,15,18,17,25,24,23,35;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),9,8,7,6,15,18,17,22;
              (CARD:(A->bool)->num)
              ((s:A->bool) DELETE (a:A) DELETE (b:A)) <
              (CARD:(A->bool)->num) (s:A->bool) /\
              (!(x:A).
                   ((x:A) IN (s:A->bool) /\ ~((x:A) = (a:A))) /\
                   ~((x:A) = (b:A))
                   ==> (?!(y:A).
                            (((y:A) IN (s:A->bool) /\ ~((y:A) = (a:A))) /\
                             ~((y:A) = (b:A))) /\
                            (r:A->A->bool) (x:A) (y:A))) [36]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),9,8,7,6,15,18,17,20,21;
              (CARD:(A->bool)->num)
              ((s:A->bool) DELETE (a:A) DELETE (b:A)) <
              (CARD:(A->bool)->num) (s:A->bool) /\
              (FINITE:(A->bool)->bool)
              ((s:A->bool) DELETE (a:A) DELETE (b:A)) /\
              (!(x:A).
                   (x:A) IN (s:A->bool) DELETE (a:A) DELETE (b:A)
                   ==> ~(r:A->A->bool) (x:A) (x:A)) /\
              (!(x:A) (y:A).
                   (x:A) IN (s:A->bool) DELETE (a:A) DELETE (b:A) /\
                   (y:A) IN (s:A->bool) DELETE (a:A) DELETE (b:A) /\
                   (r:A->A->bool) (x:A) (y:A)
                   ==> (r:A->A->bool) (y:A) (x:A)) /\
              (!(x:A).
                   (x:A) IN (s:A->bool) DELETE (a:A) DELETE (b:A)
                   ==> (?!(y:A).
                            (y:A) IN
                            (s:A->bool) DELETE (a:A) DELETE (b:A) /\
                            (r:A->A->bool) (x:A) (y:A))) [37]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_DELETE; IN_DELETE]),9,8,7,6,15,18,17,36;
              (EVEN:num->bool)
              ((CARD:(A->bool)->num)
              ((s:A->bool) DELETE (a:A) DELETE (b:A)))
              ==> (EVEN:num->bool) ((CARD:(A->bool)->num) (s:A->bool)) [38]
              proof
                assume (EVEN:num->bool)
                       ((CARD:(A->bool)->num)
                       ((s:A->bool) DELETE (a:A) DELETE (b:A))) [39];
                (s:A->bool) =
                (a:A) INSERT
                (b:A) INSERT
                ((s:A->bool) DELETE (a:A) DELETE (b:A)) [40]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),9,8,7,6,15,18,17,39;
                (EVEN:num->bool)
                (if (a:A) = (b:A)
                 then (SUC:num->num)
                      ((CARD:(A->bool)->num)
                      ((s:A->bool) DELETE (a:A) DELETE (b:A)))
                 else (SUC:num->num)
                      ((SUC:num->num)
                      ((CARD:(A->bool)->num)
                      ((s:A->bool) DELETE (a:A) DELETE (b:A))))) [41]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [EVEN]),9,8,7,6,15,18,17,39;
                (EVEN:num->bool)
                (if (a:A) IN
                    (b:A) INSERT
                    ((s:A->bool) DELETE (a:A) DELETE (b:A))
                 then if (b:A) IN (s:A->bool) DELETE (a:A) DELETE (b:A)
                      then (CARD:(A->bool)->num)
                           ((s:A->bool) DELETE (a:A) DELETE (b:A))
                      else (SUC:num->num)
                           ((CARD:(A->bool)->num)
                           ((s:A->bool) DELETE (a:A) DELETE (b:A)))
                 else (SUC:num->num)
                      (if (b:A) IN
                          (s:A->bool) DELETE (a:A) DELETE (b:A)
                       then (CARD:(A->bool)->num)
                            ((s:A->bool) DELETE (a:A) DELETE (b:A))
                       else (SUC:num->num)
                            ((CARD:(A->bool)->num)
                            ((s:A->bool) DELETE (a:A) DELETE (b:A))))) [42]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_INSERT; IN_DELETE]),9,8,7,6,15,18,17,39,41;
                (EVEN:num->bool)
                ((CARD:(A->bool)->num)
                ((a:A) INSERT
                 (b:A) INSERT
                 ((s:A->bool) DELETE (a:A) DELETE (b:A)))) [43]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CARD_CLAUSES; FINITE_DELETE; FINITE_INSERT]),9,8,7,6,15,18,17,39,42;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "s = (a:A) INSERT b INSERT (s DELETE a DELETE b)")
  SUBST1_TAC),9,8,7,6,15,18,17,39,40,43;
              ((CARD:(A->bool)->num)
               ((s:A->bool) DELETE (a:A) DELETE (b:A)) <
               (CARD:(A->bool)->num) (s:A->bool) /\
               (FINITE:(A->bool)->bool)
               ((s:A->bool) DELETE (a:A) DELETE (b:A)) /\
               (!(x:A).
                    (x:A) IN (s:A->bool) DELETE (a:A) DELETE (b:A)
                    ==> ~(r:A->A->bool) (x:A) (x:A)) /\
               (!(x:A) (y:A).
                    (x:A) IN (s:A->bool) DELETE (a:A) DELETE (b:A) /\
                    (y:A) IN (s:A->bool) DELETE (a:A) DELETE (b:A) /\
                    (r:A->A->bool) (x:A) (y:A)
                    ==> (r:A->A->bool) (y:A) (x:A)) /\
               (!(x:A).
                    (x:A) IN (s:A->bool) DELETE (a:A) DELETE (b:A)
                    ==> (?!(y:A).
                             (y:A) IN
                             (s:A->bool) DELETE (a:A) DELETE (b:A) /\
                             (r:A->A->bool) (x:A) (y:A)))
               ==> (EVEN:num->bool)
                   ((CARD:(A->bool)->num)
                   ((s:A->bool) DELETE (a:A) DELETE (b:A))))
              ==> (EVEN:num->bool) ((CARD:(A->bool)->num) (s:A->bool)) [44]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),9,8,7,6,15,18,17,37,38;
              ((CARD:(A->bool)->num)
               ((s:A->bool) DELETE (a:A) DELETE (b:A)) <
               (CARD:(A->bool)->num) (s:A->bool)
               ==> (FINITE:(A->bool)->bool)
                   ((s:A->bool) DELETE (a:A) DELETE (b:A)) /\
                   (!(x:A).
                        (x:A) IN (s:A->bool) DELETE (a:A) DELETE (b:A)
                        ==> ~(r:A->A->bool) (x:A) (x:A)) /\
                   (!(x:A) (y:A).
                        (x:A) IN (s:A->bool) DELETE (a:A) DELETE (b:A) /\
                        (y:A) IN (s:A->bool) DELETE (a:A) DELETE (b:A) /\
                        (r:A->A->bool) (x:A) (y:A)
                        ==> (r:A->A->bool) (y:A) (x:A)) /\
                   (!(x:A).
                        (x:A) IN (s:A->bool) DELETE (a:A) DELETE (b:A)
                        ==> (?!(y:A).
                                 (y:A) IN
                                 (s:A->bool) DELETE (a:A) DELETE (b:A) /\
                                 (r:A->A->bool) (x:A) (y:A)))
               ==> (EVEN:num->bool)
                   ((CARD:(A->bool)->num)
                   ((s:A->bool) DELETE (a:A) DELETE (b:A))))
              ==> (EVEN:num->bool) ((CARD:(A->bool)->num) (s:A->bool)) [45]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMP_IMP]),9,8,7,6,15,18,17,44;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "s DELETE (a:A) DELETE b")))),4,9,8,7,6,15,18,17,45;
            (?(y:A).
                 (y:A) IN (s:A->bool) /\ (r:A->A->bool) (a:A) (y:A))
            ==> (EVEN:num->bool) ((CARD:(A->bool)->num) (s:A->bool)) [46]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "b:A") STRIP_ASSUME_TAC)),4,9,8,7,6,15,16;
            (?!(y:A).
                 (y:A) IN (s:A->bool) /\ (r:A->A->bool) (a:A) (y:A))
            ==> (EVEN:num->bool) ((CARD:(A->bool)->num) (s:A->bool)) [47]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC EXISTENCE)),4,9,8,7,6,15,46;
            ((a:A) IN (s:A->bool)
             ==> (?!(y:A).
                      (y:A) IN (s:A->bool) /\
                      (r:A->A->bool) (a:A) (y:A)))
            ==> (EVEN:num->bool) ((CARD:(A->bool)->num) (s:A->bool)) [48]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ASSUME (parse_term "a:A IN s")]),4,9,8,7,6,15,47;
            (!(x:A).
                 (x:A) IN (s:A->bool)
                 ==> (?!(y:A).
                          (y:A) IN (s:A->bool) /\
                          (r:A->A->bool) (x:A) (y:A)))
            ==> (EVEN:num->bool) ((CARD:(A->bool)->num) (s:A->bool)) [49]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "a:A")))),4,9,8,7,6,15,48;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC (ASSUME (parse_term "!x:A. x IN s ==> (?!y:A. y IN s /\\ r x y)"))),4,9,8,7,6,15,49;
          (?(x:A). (x:A) IN (s:A->bool))
          ==> (EVEN:num->bool) ((CARD:(A->bool)->num) (s:A->bool)) [50]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "a:A"))),4,9,8,7,6,14;
          (EVEN:num->bool) ((CARD:(A->bool)->num) (s:A->bool)) [51]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]))),4,9,8,7,6,13,50;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [CARD_CLAUSES; ARITH]),4,9,8,7,6,13,51;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "s:A->bool = {}")),4,9,8,7,6,10,12;
    qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),4,5;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (WF_INDUCT_TAC (parse_term "CARD(s:A->bool)")),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Cycles and paths.                                                         *)
(* ------------------------------------------------------------------------- *)

let cycle = new_definition
 `cycle r k x <=> (!i. r (x i) (x(i + 1))) /\ (!i. x(i + k) = x(i))`;;

let path = new_definition
 `path r k x <=> (!i. i < k ==> r (x i) (x(i + 1))) /\
                 (!i. k < i ==> x(i) = @x. T)`;;

(* ------------------------------------------------------------------------- *)
(* Lemmas about these concepts.                                              *)
(* ------------------------------------------------------------------------- *)

let CYCLE_OFFSET = Miz3_inline.prove
 (`!r k x:num->A. cycle r k x ==> !i m. x(m * k + i) = x(i)`,
  ("@binding:100/friendship.ml:150:4:CYCLE_OFFSET:0", {miz|!(r:A->A->bool) (k:num) (x:num->A).
    (cycle:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool) (k:num)
    (x:num->A)
    ==> (!(i:num) (m:num).
             (x:num->A) ((m:num) * (k:num) + (i:num)) =
             (x:num->A) (i:num)) [1]
proof
  let r be A->A->bool;
  let k be num;
  let x be num->A;
  (!(i:num). (x:num->A) ((i:num) + (k:num)) = (x:num->A) (i:num))
  ==> (!(i:num).
           (r:A->A->bool) ((x:num->A) (i:num))
           ((x:num->A) ((i:num) + 1)))
  ==> (!(i:num) (m:num).
           (x:num->A) ((m:num) * (k:num) + (i:num)) =
           (x:num->A) (i:num)) [2]
  proof
    assume !(i:num).
               (x:num->A) ((i:num) + (k:num)) = (x:num->A) (i:num) [3];
    assume !(i:num).
               (r:A->A->bool) ((x:num->A) (i:num))
               ((x:num->A) ((i:num) + 1)) [4];
    !(i:num) (m:num).
        (x:num->A) ((m:num) * (k:num) + (i:num)) = (x:num->A) (i:num) [5]
    proof
      let i be num;
      (x:num->A) (0 * (k:num) + (i:num)) = (x:num->A) (i:num) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [ADD_CLAUSES; MULT_CLAUSES]),4,3;
      !(m:num).
          (x:num->A) ((m:num) * (k:num) + (i:num)) = (x:num->A) (i:num)
          ==> (x:num->A) ((SUC:num->num) (m:num) * (k:num) + (i:num)) =
              (x:num->A) (i:num) [7]
      proof
        let m be num;
        assume (x:num->A) ((m:num) * (k:num) + (i:num)) =
               (x:num->A) (i:num) [8];
        (x:num->A) (((m:num) * (k:num) + (k:num)) + (i:num)) =
        (x:num->A) (i:num) [9]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [ADD_AC]),4,3,8;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES; MULT_CLAUSES]),4,3,8,9;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (INDUCT_TAC),4,3,6,7;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_TAC),4,3,5;
  (!(i:num).
       (r:A->A->bool) ((x:num->A) (i:num)) ((x:num->A) ((i:num) + 1))) /\
  (!(i:num). (x:num->A) ((i:num) + (k:num)) = (x:num->A) (i:num))
  ==> (!(i:num) (m:num).
           (x:num->A) ((m:num) * (k:num) + (i:num)) =
           (x:num->A) (i:num)) [10]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [cycle]),10;
|miz}));;

let CYCLE_MOD = Miz3_inline.prove
 (`!r k x:num->A. cycle r k x /\ ~(k = 0) ==> !i. x(i MOD k) = x(i)`,
  ("@binding:100/friendship.ml:156:4:CYCLE_MOD:0", {miz|!(r:A->A->bool) (k:num) (x:num->A).
    (cycle:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool) (k:num)
    (x:num->A) /\
    ~((k:num) = 0)
    ==> (!(i:num).
             (x:num->A) ((i:num) MOD (k:num)) = (x:num->A) (i:num)) [1] by MESON_TAC [CYCLE_OFFSET; DIVISION];
|miz}));;

let PATHS_MONO = Miz3_inline.prove
 (`(!x y. r x y ==> s x y) ==> {x | path r k x} SUBSET {x | path s k x}`,
  ("@binding:100/friendship.ml:160:4:PATHS_MONO:0", {miz|parameter r s be ?171114->?171114->bool;
parameter k be num;
(!(x:?171114) (y:?171114).
     (r:?171114->?171114->bool) (x:?171114) (y:?171114)
     ==> (s:?171114->?171114->bool) (x:?171114) (y:?171114))
==> {(x:num->?171114) | (path:(?171114->?171114->bool)->num->(num->?171114)->bool)
                        (r:?171114->?171114->bool)
                        (k:num)
                        (x:num->?171114)} SUBSET
    {(x:num->?171114) | (path:(?171114->?171114->bool)->num->(num->?171114)->bool)
                        (s:?171114->?171114->bool)
                        (k:num)
                        (x:num->?171114)} [1]
proof
  (!(x:?171114) (y:?171114).
       (r:?171114->?171114->bool) (x:?171114) (y:?171114)
       ==> (s:?171114->?171114->bool) (x:?171114) (y:?171114))
  ==> (!(x:num->?171114).
           (!(i:num).
                (i:num) < (k:num)
                ==> (r:?171114->?171114->bool)
                    ((x:num->?171114) (i:num))
                    ((x:num->?171114) ((i:num) + 1))) /\
           (!(i:num).
                (k:num) < (i:num)
                ==> (x:num->?171114) (i:num) = (@(x:?171114). (T:bool)))
           ==> (!(i:num).
                    (i:num) < (k:num)
                    ==> (s:?171114->?171114->bool)
                        ((x:num->?171114) (i:num))
                        ((x:num->?171114) ((i:num) + 1))) /\
               (!(i:num).
                    (k:num) < (i:num)
                    ==> (x:num->?171114) (i:num) =
                        (@(x:?171114). (T:bool)))) [2] by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [path; IN_ELIM_THM; SUBSET]),2;
|miz}));;

let HAS_SIZE_PATHS = Miz3_inline.prove
 (`!N m r k. (:A) HAS_SIZE N /\ (!x. {y | r x y} HAS_SIZE m)
             ==> {x:num->A | path r k x} HAS_SIZE (N * m EXP k)`,
  ("@binding:100/friendship.ml:164:4:HAS_SIZE_PATHS:0", {miz|!(N:num) (m:num) (r:A->A->bool) (k:num).
    (:A) HAS_SIZE (N:num) /\
    (!(x:A). {(y:A) | (r:A->A->bool) (x:A) (y:A)} HAS_SIZE (m:num))
    ==> {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                      (r:A->A->bool)
                      (k:num)
                      (x:num->A)} HAS_SIZE
        (N:num) * (m:num) EXP (k:num) [1]
proof
  !(r:A->A->bool) (N:num) (m:num).
      (:A) HAS_SIZE (N:num) /\
      (!(x:A). {(y:A) | (r:A->A->bool) (x:A) (y:A)} HAS_SIZE (m:num))
      ==> (!(k:num).
               {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                             (r:A->A->bool)
                             (k:num)
                             (x:num->A)} HAS_SIZE
               (N:num) * (m:num) EXP (k:num)) [2]
  proof
    let r be A->A->bool;
    let N m be num;
    (!(x:A). {(y:A) | (r:A->A->bool) (x:A) (y:A)} HAS_SIZE (m:num))
    ==> (:A) HAS_SIZE (N:num)
    ==> (!(k:num).
             {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                           (r:A->A->bool)
                           (k:num)
                           (x:num->A)} HAS_SIZE
             (N:num) * (m:num) EXP (k:num)) [3]
    proof
      assume !(x:A).
                 {(y:A) | (r:A->A->bool) (x:A) (y:A)} HAS_SIZE (m:num) [4];
      assume (:A) HAS_SIZE (N:num) [5];
      !(x:num->A).
          (!(i:num).
               ~((i:num) = 0)
               ==> (x:num->A) (i:num) = (@(x:A). (T:bool))) =
          (?(x':A).
               !(x'':num).
                   (x:num->A) (x'':num) =
                   (if (x'':num) = 0 then (x':A) else @(x:A). (T:bool))) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),5,4;
      !(x:num->A).
          (!(i:num).
               0 < (i:num) ==> (x:num->A) (i:num) = (@(x:A). (T:bool))) =
          (?(x':A).
               (x:num->A) =
               (\(i:num).
                    if (i:num) = 0 then (x':A) else @(x:A). (T:bool))) [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FUN_EQ_THM; LT_NZ]),5,4,6;
      {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                    (r:A->A->bool)
                    0
                    (x:num->A)} =
      (IMAGE:(A->num->A)->(A->bool)->(num->A)->bool)
      (\(a:A) (i:num). if (i:num) = 0 then (a:A) else @(x:A). (T:bool))
      (:A) [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_UNIV; path; LT]),5,4,7;
      !(x:A) (y:A).
          (!(x':num).
               (if (x':num) = 0 then (x:A) else @(x:A). (T:bool)) =
               (if (x':num) = 0 then (y:A) else @(x:A). (T:bool)))
          ==> (x:A) = (y:A) [9]
        by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),5,4;
      !(x:A) (y:A).
          (\(i:num). if (i:num) = 0 then (x:A) else @(x:A). (T:bool)) =
          (\(i:num). if (i:num) = 0 then (y:A) else @(x:A). (T:bool))
          ==> (x:A) = (y:A) [10]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),5,4,9;
      (!(x:A) (y:A).
           (x:A) IN (:A) /\
           (y:A) IN (:A) /\
           (\(a:A) (i:num).
                if (i:num) = 0 then (a:A) else @(x:A). (T:bool))
           (x:A) =
           (\(a:A) (i:num).
                if (i:num) = 0 then (a:A) else @(x:A). (T:bool))
           (y:A)
           ==> (x:A) = (y:A)) /\
      (:A) HAS_SIZE (N:num) [11]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [IN_UNIV])),5,4,10;
      (IMAGE:(A->num->A)->(A->bool)->(num->A)->bool)
      (\(a:A) (i:num). if (i:num) = 0 then (a:A) else @(x:A). (T:bool))
      (:A) HAS_SIZE
      (N:num) [12]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC HAS_SIZE_IMAGE_INJ),5,4,11;
      {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                    (r:A->A->bool)
                    0
                    (x:num->A)} HAS_SIZE
      (N:num) [13] by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "{x:num->A | path r 0 x} =\n                  IMAGE (\\a i. if i = 0 then a else @x. T) (:A)")
  SUBST1_TAC),5,4,8,12;
      {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                    (r:A->A->bool)
                    0
                    (x:num->A)} HAS_SIZE
      (N:num) * (m:num) EXP 0 [14]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXP; MULT_CLAUSES]),5,4,13;
      !(k:num).
          {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                        (r:A->A->bool)
                        (k:num)
                        (x:num->A)} HAS_SIZE
          (N:num) * (m:num) EXP (k:num)
          ==> {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                            (r:A->A->bool)
                            ((SUC:num->num) (k:num))
                            (x:num->A)} HAS_SIZE
              (N:num) * (m:num) EXP (SUC:num->num) (k:num) [15]
      proof
        let k be num;
        assume {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                             (r:A->A->bool)
                             (k:num)
                             (x:num->A)} HAS_SIZE
               (N:num) * (m:num) EXP (k:num) [16];
        !(x:num->A).
            (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
            ((SUC:num->num) (k:num))
            (x:num->A) =
            (?(p1:num->A) (p2:A).
                 (x:num->A) =
                 (\(i:num).
                      if (i:num) = (SUC:num->num) (k:num)
                      then (p2:A)
                      else (p1:num->A) (i:num)) /\
                 (?(x:num->A) (a:A).
                      ((path:(A->A->bool)->num->(num->A)->bool)
                       (r:A->A->bool)
                       (k:num)
                       (x:num->A) /\
                       (r:A->A->bool) ((x:num->A) (k:num)) (a:A)) /\
                      (p1:num->A),(p2:A) = (x:num->A),(a:A))) [17]
        proof
          let x be num->A;
          (!(i:num).
               (SUC:num->num) (k:num) < (i:num)
               ==> (x:num->A) (i:num) = (@(x:A). (T:bool)))
          ==> (!(i:num).
                   (i:num) = (k:num) \/ (i:num) < (k:num)
                   ==> (r:A->A->bool) ((x:num->A) (i:num))
                       ((x:num->A) ((i:num) + 1)))
          ==> (?(p1:num->A) (p2:A).
                   (!(x':num).
                        (x:num->A) (x':num) =
                        (if (x':num) = (SUC:num->num) (k:num)
                         then (p2:A)
                         else (p1:num->A) (x':num))) /\
                   ((!(i:num).
                         (i:num) < (k:num)
                         ==> (r:A->A->bool) ((p1:num->A) (i:num))
                             ((p1:num->A) ((i:num) + 1))) /\
                    (!(i:num).
                         (k:num) < (i:num)
                         ==> (p1:num->A) (i:num) = (@(x:A). (T:bool)))) /\
                   (r:A->A->bool) ((p1:num->A) (k:num)) (p2:A)) [18]
          proof
            assume !(i:num).
                       (SUC:num->num) (k:num) < (i:num)
                       ==> (x:num->A) (i:num) = (@(x:A). (T:bool)) [19];
            assume !(i:num).
                       (i:num) = (k:num) \/ (i:num) < (k:num)
                       ==> (r:A->A->bool) ((x:num->A) (i:num))
                           ((x:num->A) ((i:num) + 1)) [20];
            !(x':num).
                (x:num->A) (x':num) =
                (if (x':num) = (SUC:num->num) (k:num)
                 then (x:num->A) ((SUC:num->num) (k:num))
                 else (x:num->A) (x':num)) [21]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (MESON_TAC []),5,4,16,20,19;
            !(i:num).
                (k:num) < (i:num)
                ==> (if (i:num) = (k:num) + 1
                     then @(x:A). (T:bool)
                     else (x:num->A) (i:num)) =
                    (@(x:A). (T:bool)) [22]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC
  [ARITH_RULE (parse_term "k < i /\\ ~(i = k + 1) ==> SUC k < i")]),5,4,16,20,19;
            ((!(i:num).
                  (i:num) < (k:num)
                  ==> (r:A->A->bool) ((x:num->A) (i:num))
                      (if (i:num) + 1 = (SUC:num->num) (k:num)
                       then @(x:A). (T:bool)
                       else (x:num->A) ((i:num) + 1))) /\
             (!(i:num).
                  (k:num) < (i:num)
                  ==> (if (i:num) = (SUC:num->num) (k:num)
                       then @(x:A). (T:bool)
                       else (x:num->A) (i:num)) =
                      (@(x:A). (T:bool)))) /\
            (r:A->A->bool) ((x:num->A) (k:num))
            ((x:num->A) ((SUC:num->num) (k:num))) [23]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ADD1; ARITH_RULE (parse_term "i < k ==> ~(i + 1 = SUC k)")]),5,4,16,20,19,22;
            ((!(i:num).
                  (i:num) < (k:num)
                  ==> (r:A->A->bool)
                      (if (i:num) = (SUC:num->num) (k:num)
                       then @(x:A). (T:bool)
                       else (x:num->A) (i:num))
                      (if (i:num) + 1 = (SUC:num->num) (k:num)
                       then @(x:A). (T:bool)
                       else (x:num->A) ((i:num) + 1))) /\
             (!(i:num).
                  (k:num) < (i:num)
                  ==> (if (i:num) = (SUC:num->num) (k:num)
                       then @(x:A). (T:bool)
                       else (x:num->A) (i:num)) =
                      (@(x:A). (T:bool)))) /\
            (r:A->A->bool)
            (if (k:num) = (SUC:num->num) (k:num)
             then @(x:A). (T:bool)
             else (x:num->A) (k:num))
            ((x:num->A) ((SUC:num->num) (k:num))) [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC
  [ARITH_RULE (parse_term "~(k = SUC k) /\\ (i < k ==> ~(i = SUC k))")]),5,4,16,20,19,23;
            (!(x':num).
                 (x:num->A) (x':num) =
                 (if (x':num) = (SUC:num->num) (k:num)
                  then (x:num->A) ((SUC:num->num) (k:num))
                  else (x:num->A) (x':num))) /\
            ((!(i:num).
                  (i:num) < (k:num)
                  ==> (r:A->A->bool)
                      (if (i:num) = (SUC:num->num) (k:num)
                       then @(x:A). (T:bool)
                       else (x:num->A) (i:num))
                      (if (i:num) + 1 = (SUC:num->num) (k:num)
                       then @(x:A). (T:bool)
                       else (x:num->A) ((i:num) + 1))) /\
             (!(i:num).
                  (k:num) < (i:num)
                  ==> (if (i:num) = (SUC:num->num) (k:num)
                       then @(x:A). (T:bool)
                       else (x:num->A) (i:num)) =
                      (@(x:A). (T:bool)))) /\
            (r:A->A->bool)
            (if (k:num) = (SUC:num->num) (k:num)
             then @(x:A). (T:bool)
             else (x:num->A) (k:num))
            ((x:num->A) ((SUC:num->num) (k:num))) [25]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,16,20,19,21,24;
            (!(x':num).
                 (x:num->A) (x':num) =
                 (if (x':num) = (SUC:num->num) (k:num)
                  then (x:num->A) ((SUC:num->num) (k:num))
                  else (\(i:num).
                            if (i:num) = (SUC:num->num) (k:num)
                            then @(x:A). (T:bool)
                            else (x:num->A) (i:num))
                       (x':num))) /\
            ((!(i:num).
                  (i:num) < (k:num)
                  ==> (r:A->A->bool)
                      ((\(i:num).
                            if (i:num) = (SUC:num->num) (k:num)
                            then @(x:A). (T:bool)
                            else (x:num->A) (i:num))
                      (i:num))
                      ((\(i:num).
                            if (i:num) = (SUC:num->num) (k:num)
                            then @(x:A). (T:bool)
                            else (x:num->A) (i:num))
                      ((i:num) + 1))) /\
             (!(i:num).
                  (k:num) < (i:num)
                  ==> (\(i:num).
                           if (i:num) = (SUC:num->num) (k:num)
                           then @(x:A). (T:bool)
                           else (x:num->A) (i:num))
                      (i:num) =
                      (@(x:A). (T:bool)))) /\
            (r:A->A->bool)
            ((\(i:num).
                  if (i:num) = (SUC:num->num) (k:num)
                  then @(x:A). (T:bool)
                  else (x:num->A) (i:num))
            (k:num))
            ((x:num->A) ((SUC:num->num) (k:num))) [26]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC [])),5,4,16,20,19,25;
            ?(p2:A).
                (!(x':num).
                     (x:num->A) (x':num) =
                     (if (x':num) = (SUC:num->num) (k:num)
                      then (p2:A)
                      else (\(i:num).
                                if (i:num) = (SUC:num->num) (k:num)
                                then @(x:A). (T:bool)
                                else (x:num->A) (i:num))
                           (x':num))) /\
                ((!(i:num).
                      (i:num) < (k:num)
                      ==> (r:A->A->bool)
                          ((\(i:num).
                                if (i:num) = (SUC:num->num) (k:num)
                                then @(x:A). (T:bool)
                                else (x:num->A) (i:num))
                          (i:num))
                          ((\(i:num).
                                if (i:num) = (SUC:num->num) (k:num)
                                then @(x:A). (T:bool)
                                else (x:num->A) (i:num))
                          ((i:num) + 1))) /\
                 (!(i:num).
                      (k:num) < (i:num)
                      ==> (\(i:num).
                               if (i:num) = (SUC:num->num) (k:num)
                               then @(x:A). (T:bool)
                               else (x:num->A) (i:num))
                          (i:num) =
                          (@(x:A). (T:bool)))) /\
                (r:A->A->bool)
                ((\(i:num).
                      if (i:num) = (SUC:num->num) (k:num)
                      then @(x:A). (T:bool)
                      else (x:num->A) (i:num))
                (k:num))
                (p2:A) [27]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "x(SUC k):A"))),5,4,16,20,19,26;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\i. if i = SUC k then @x. T else x(i):A")),5,4,16,20,19,27;
          (!(i:num).
               (i:num) = (k:num) \/ (i:num) < (k:num)
               ==> (r:A->A->bool) ((x:num->A) (i:num))
                   ((x:num->A) ((i:num) + 1))) /\
          (!(i:num).
               (SUC:num->num) (k:num) < (i:num)
               ==> (x:num->A) (i:num) = (@(x:A). (T:bool)))
          ==> (?(p1:num->A) (p2:A).
                   (!(x':num).
                        (x:num->A) (x':num) =
                        (if (x':num) = (SUC:num->num) (k:num)
                         then (p2:A)
                         else (p1:num->A) (x':num))) /\
                   ((!(i:num).
                         (i:num) < (k:num)
                         ==> (r:A->A->bool) ((p1:num->A) (i:num))
                             ((p1:num->A) ((i:num) + 1))) /\
                    (!(i:num).
                         (k:num) < (i:num)
                         ==> (p1:num->A) (i:num) = (@(x:A). (T:bool)))) /\
                   (r:A->A->bool) ((p1:num->A) (k:num)) (p2:A)) [28]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),5,4,16,18;
          !(z:num->A) (a:A).
              (!(x':num).
                   (x:num->A) (x':num) =
                   (if (x':num) = (SUC:num->num) (k:num)
                    then (a:A)
                    else (z:num->A) (x':num))) /\
              ((!(i:num).
                    (i:num) < (k:num)
                    ==> (r:A->A->bool) ((z:num->A) (i:num))
                        ((z:num->A) ((i:num) + 1))) /\
               (!(i:num).
                    (k:num) < (i:num)
                    ==> (z:num->A) (i:num) = (@(x:A). (T:bool)))) /\
              (r:A->A->bool) ((z:num->A) (k:num)) (a:A)
              ==> (!(i:num).
                       (i:num) = (k:num) \/ (i:num) < (k:num)
                       ==> (r:A->A->bool) ((x:num->A) (i:num))
                           ((x:num->A) ((i:num) + 1))) /\
                  (!(i:num).
                       (SUC:num->num) (k:num) < (i:num)
                       ==> (x:num->A) (i:num) = (@(x:A). (T:bool))) [29]
          proof
            let z be num->A;
            let a be A;
            (r:A->A->bool) ((z:num->A) (k:num)) (a:A)
            ==> (!(i:num).
                     (k:num) < (i:num)
                     ==> (z:num->A) (i:num) = (@(x:A). (T:bool)))
            ==> (!(i:num).
                     (i:num) < (k:num)
                     ==> (r:A->A->bool) ((z:num->A) (i:num))
                         ((z:num->A) ((i:num) + 1)))
            ==> (!(x':num).
                     (x:num->A) (x':num) =
                     (if (x':num) = (SUC:num->num) (k:num)
                      then (a:A)
                      else (z:num->A) (x':num)))
            ==> (!(i:num).
                     (i:num) = (k:num) \/ (i:num) < (k:num)
                     ==> (r:A->A->bool) ((x:num->A) (i:num))
                         ((x:num->A) ((i:num) + 1))) /\
                (!(i:num).
                     (SUC:num->num) (k:num) < (i:num)
                     ==> (x:num->A) (i:num) = (@(x:A). (T:bool))) [30]
            proof
              assume (r:A->A->bool) ((z:num->A) (k:num)) (a:A) [31];
              assume !(i:num).
                         (k:num) < (i:num)
                         ==> (z:num->A) (i:num) = (@(x:A). (T:bool)) [32];
              assume !(i:num).
                         (i:num) < (k:num)
                         ==> (r:A->A->bool) ((z:num->A) (i:num))
                             ((z:num->A) ((i:num) + 1)) [33];
              assume !(x':num).
                     (x:num->A) (x':num) =
                     (if (x':num) = (SUC:num->num) (k:num)
                      then (a:A)
                      else (z:num->A) (x':num)) [34];
              (!(i:num).
                   (i:num) = (k:num) \/ (i:num) < (k:num)
                   ==> (r:A->A->bool) ((z:num->A) (i:num))
                       (if (i:num) = (k:num)
                        then (a:A)
                        else (z:num->A) ((i:num) + 1))) /\
              (!(i:num).
                   (SUC:num->num) (k:num) < (i:num)
                   ==> (if (i:num) = (SUC:num->num) (k:num)
                        then (a:A)
                        else (z:num->A) (i:num)) =
                       (@(x:A). (T:bool))) [35]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [ARITH_RULE (parse_term "SUC k < i ==> ~(i = SUC k) /\\ k < i")]),5,4,16,34,33,32,31;
              (!(i:num).
                   (i:num) = (k:num) \/ (i:num) < (k:num)
                   ==> (r:A->A->bool) ((z:num->A) (i:num))
                       (if (i:num) + 1 = (SUC:num->num) (k:num)
                        then (a:A)
                        else (z:num->A) ((i:num) + 1))) /\
              (!(i:num).
                   (SUC:num->num) (k:num) < (i:num)
                   ==> (if (i:num) = (SUC:num->num) (k:num)
                        then (a:A)
                        else (z:num->A) (i:num)) =
                       (@(x:A). (T:bool))) [36]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "i + 1 = SUC k <=> i = k")]),5,4,16,34,33,32,31,35;
              (!(i:num).
                   (i:num) = (k:num) \/ (i:num) < (k:num)
                   ==> (r:A->A->bool)
                       (if (i:num) = (SUC:num->num) (k:num)
                        then (a:A)
                        else (z:num->A) (i:num))
                       (if (i:num) + 1 = (SUC:num->num) (k:num)
                        then (a:A)
                        else (z:num->A) ((i:num) + 1))) /\
              (!(i:num).
                   (SUC:num->num) (k:num) < (i:num)
                   ==> (if (i:num) = (SUC:num->num) (k:num)
                        then (a:A)
                        else (z:num->A) (i:num)) =
                       (@(x:A). (T:bool))) [37]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [ARITH_RULE (parse_term "i = k \\/ i < k ==> ~(i = SUC k)")]),5,4,16,34,33,32,31,36;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,16,34,33,32,31,37;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),5,4,16,30;
          !(p1:num->A) (p2:A).
              (!(x':num).
                   (x:num->A) (x':num) =
                   (if (x':num) = (SUC:num->num) (k:num)
                    then (p2:A)
                    else (p1:num->A) (x':num))) /\
              ((!(i:num).
                    (i:num) < (k:num)
                    ==> (r:A->A->bool) ((p1:num->A) (i:num))
                        ((p1:num->A) ((i:num) + 1))) /\
               (!(i:num).
                    (k:num) < (i:num)
                    ==> (p1:num->A) (i:num) = (@(x:A). (T:bool)))) /\
              (r:A->A->bool) ((p1:num->A) (k:num)) (p2:A)
              ==> (!(i:num).
                       (i:num) = (k:num) \/ (i:num) < (k:num)
                       ==> (r:A->A->bool) ((x:num->A) (i:num))
                           ((x:num->A) ((i:num) + 1))) /\
                  (!(i:num).
                       (SUC:num->num) (k:num) < (i:num)
                       ==> (x:num->A) (i:num) = (@(x:A). (T:bool))) [38]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "z:num->A"; parse_term "a:A"]),5,4,16,29;
          (?(p1:num->A) (p2:A).
               (!(x':num).
                    (x:num->A) (x':num) =
                    (if (x':num) = (SUC:num->num) (k:num)
                     then (p2:A)
                     else (p1:num->A) (x':num))) /\
               ((!(i:num).
                     (i:num) < (k:num)
                     ==> (r:A->A->bool) ((p1:num->A) (i:num))
                         ((p1:num->A) ((i:num) + 1))) /\
                (!(i:num).
                     (k:num) < (i:num)
                     ==> (p1:num->A) (i:num) = (@(x:A). (T:bool)))) /\
               (r:A->A->bool) ((p1:num->A) (k:num)) (p2:A))
          ==> (!(i:num).
                   (i:num) = (k:num) \/ (i:num) < (k:num)
                   ==> (r:A->A->bool) ((x:num->A) (i:num))
                       ((x:num->A) ((i:num) + 1))) /\
              (!(i:num).
                   (SUC:num->num) (k:num) < (i:num)
                   ==> (x:num->A) (i:num) = (@(x:A). (T:bool))) [39]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),5,4,16,38;
          ((!(i:num).
                (i:num) = (k:num) \/ (i:num) < (k:num)
                ==> (r:A->A->bool) ((x:num->A) (i:num))
                    ((x:num->A) ((i:num) + 1))) /\
           (!(i:num).
                (SUC:num->num) (k:num) < (i:num)
                ==> (x:num->A) (i:num) = (@(x:A). (T:bool)))) =
          (?(p1:num->A) (p2:A).
               (!(x':num).
                    (x:num->A) (x':num) =
                    (if (x':num) = (SUC:num->num) (k:num)
                     then (p2:A)
                     else (p1:num->A) (x':num))) /\
               ((!(i:num).
                     (i:num) < (k:num)
                     ==> (r:A->A->bool) ((p1:num->A) (i:num))
                         ((p1:num->A) ((i:num) + 1))) /\
                (!(i:num).
                     (k:num) < (i:num)
                     ==> (p1:num->A) (i:num) = (@(x:A). (T:bool)))) /\
               (r:A->A->bool) ((p1:num->A) (k:num)) (p2:A)) [40]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (EQ_TAC),5,4,16,28,39;
          (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
          ((SUC:num->num) (k:num))
          (x:num->A) =
          (?(p1:num->A) (p2:A).
               (x:num->A) =
               (\(i:num).
                    if (i:num) = (SUC:num->num) (k:num)
                    then (p2:A)
                    else (p1:num->A) (i:num)) /\
               (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
               (k:num)
               (p1:num->A) /\
               (r:A->A->bool) ((p1:num->A) (k:num)) (p2:A)) [41]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM; path; LT]),5,4,16,40;
          (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
          ((SUC:num->num) (k:num))
          (x:num->A) =
          (?(p1:num->A) (p2:A).
               (x:num->A) =
               (\(i:num).
                    if (i:num) = (SUC:num->num) (k:num)
                    then (p2:A)
                    else (p1:num->A) (i:num)) /\
               (?(x:num->A) (a:A).
                    (p1:num->A) = (x:num->A) /\
                    (p2:A) = (a:A) /\
                    (path:(A->A->bool)->num->(num->A)->bool)
                    (r:A->A->bool)
                    (k:num)
                    (x:num->A) /\
                    (r:A->A->bool) ((x:num->A) (k:num)) (a:A))) [42]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [RIGHT_EXISTS_AND_THM; UNWIND_THM1]),5,4,16,41;
          (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
          ((SUC:num->num) (k:num))
          (x:num->A) =
          (?(p1:num->A) (p2:A).
               (x:num->A) =
               (\(i:num).
                    if (i:num) = (SUC:num->num) (k:num)
                    then (p2:A)
                    else (p1:num->A) (i:num)) /\
               (?(x:num->A) (a:A).
                    ((path:(A->A->bool)->num->(num->A)->bool)
                     (r:A->A->bool)
                     (k:num)
                     (x:num->A) /\
                     (r:A->A->bool) ((x:num->A) (k:num)) (a:A)) /\
                    (p1:num->A) = (x:num->A) /\
                    (p2:A) = (a:A))) [43]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC
  [TAUT (parse_term "(a /\\ b) /\\ c /\\ d <=> c /\\ d /\\ a /\\ b")]),5,4,16,42;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [PAIR_EQ]),5,4,16,43;
        {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                      (r:A->A->bool)
                      ((SUC:num->num) (k:num))
                      (x:num->A)} =
        (IMAGE:((num->A)#A->num->A)->((num->A)#A->bool)->(num->A)->bool)
        (\((x:num->A),(a:A)) (i:num).
             if (i:num) = (SUC:num->num) (k:num)
             then (a:A)
             else (x:num->A) (i:num))
        {(x:num->A),(a:A) | (x:num->A) IN
                            {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                                          (r:A->A->bool)
                                          (k:num)
                                          (x:num->A)} /\
                            (a:A) IN
                            {(u:A) | (r:A->A->bool)
                                     ((x:num->A) (k:num))
                                     (u:A)}} [44]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_IMAGE; EXISTS_PAIR_THM]),5,4,16,17;
        !(p1:num->A) (p1':num->A) (p2:A) (p2':A).
            (((!(i:num).
                   (i:num) < (k:num)
                   ==> (r:A->A->bool) ((p1:num->A) (i:num))
                       ((p1:num->A) ((i:num) + 1))) /\
              (!(i:num).
                   (k:num) < (i:num)
                   ==> (p1:num->A) (i:num) = (@(x:A). (T:bool)))) /\
             (r:A->A->bool) ((p1:num->A) (k:num)) (p2:A)) /\
            (((!(i:num).
                   (i:num) < (k:num)
                   ==> (r:A->A->bool) ((p1':num->A) (i:num))
                       ((p1':num->A) ((i:num) + 1))) /\
              (!(i:num).
                   (k:num) < (i:num)
                   ==> (p1':num->A) (i:num) = (@(x:A). (T:bool)))) /\
             (r:A->A->bool) ((p1':num->A) (k:num)) (p2':A)) /\
            (!(x:num).
                 (if (x:num) = (SUC:num->num) (k:num)
                  then (p2:A)
                  else (p1:num->A) (x:num)) =
                 (if (x:num) = (SUC:num->num) (k:num)
                  then (p2':A)
                  else (p1':num->A) (x:num)))
            ==> (!(x:num). (p1:num->A) (x:num) = (p1':num->A) (x:num)) /\
                (p2:A) = (p2':A) [45]
        proof
          let p1 p1' be num->A;
          let p2 p2' be A;
          (!(x:num).
               (if (x:num) = (SUC:num->num) (k:num)
                then (p2:A)
                else (p1:num->A) (x:num)) =
               (if (x:num) = (SUC:num->num) (k:num)
                then (p2':A)
                else (p1':num->A) (x:num)))
          ==> (r:A->A->bool) ((p1':num->A) (k:num)) (p2':A)
          ==> (!(i:num).
                   (k:num) < (i:num)
                   ==> (p1':num->A) (i:num) = (@(x:A). (T:bool)))
          ==> (!(i:num).
                   (i:num) < (k:num)
                   ==> (r:A->A->bool) ((p1':num->A) (i:num))
                       ((p1':num->A) ((i:num) + 1)))
          ==> (r:A->A->bool) ((p1:num->A) (k:num)) (p2:A)
          ==> (!(i:num).
                   (k:num) < (i:num)
                   ==> (p1:num->A) (i:num) = (@(x:A). (T:bool)))
          ==> (!(i:num).
                   (i:num) < (k:num)
                   ==> (r:A->A->bool) ((p1:num->A) (i:num))
                       ((p1:num->A) ((i:num) + 1)))
          ==> (!(x:num). (p1:num->A) (x:num) = (p1':num->A) (x:num)) /\
              (p2:A) = (p2':A) [46]
          proof
            assume !(x:num).
                       (if (x:num) = (SUC:num->num) (k:num)
                        then (p2:A)
                        else (p1:num->A) (x:num)) =
                       (if (x:num) = (SUC:num->num) (k:num)
                        then (p2':A)
                        else (p1':num->A) (x:num)) [47];
            assume (r:A->A->bool) ((p1':num->A) (k:num)) (p2':A) [48];
            assume !(i:num).
                       (k:num) < (i:num)
                       ==> (p1':num->A) (i:num) = (@(x:A). (T:bool)) [49];
            assume !(i:num).
                       (i:num) < (k:num)
                       ==> (r:A->A->bool) ((p1':num->A) (i:num))
                           ((p1':num->A) ((i:num) + 1)) [50];
            assume (r:A->A->bool) ((p1:num->A) (k:num)) (p2:A) [51];
            assume !(i:num).
                       (k:num) < (i:num)
                       ==> (p1:num->A) (i:num) = (@(x:A). (T:bool)) [52];
            assume !(i:num).
                       (i:num) < (k:num)
                       ==> (r:A->A->bool) ((p1:num->A) (i:num))
                           ((p1:num->A) ((i:num) + 1)) [53];
            !(i:num). (p1:num->A) (i:num) = (p1':num->A) (i:num) [54]
            proof
              let i be num;
              (i:num) = (SUC:num->num) (k:num)
              ==> (p1:num->A) (i:num) = (p1':num->A) (i:num) [55]
              proof
                assume (i:num) = (SUC:num->num) (k:num) [56];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ARITH_RULE (parse_term "k < SUC k")]),5,4,16,53,52,51,50,49,48,47,56;
              ~((i:num) = (SUC:num->num) (k:num))
              ==> (p1:num->A) (i:num) = (p1':num->A) (i:num) [57]
              proof
                assume ~((i:num) = (SUC:num->num) (k:num)) [58];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ARITH_RULE (parse_term "k < SUC k")]),5,4,16,53,52,51,50,49,48,47,58;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "i = SUC k")),5,4,16,53,52,51,50,49,48,47,55,57;
            !(x:num). (p1:num->A) (x:num) = (p1':num->A) (x:num) [59]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "i:num")),5,4,16,53,52,51,50,49,48,47,54;
            (p2:A) = (p2':A) [60]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,4,16,53,52,51,50,49,48,47;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,16,53,52,51,50,49,48,47,59,60;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),5,4,16,46;
        !(p1:num->A) (p2:A) (p1':num->A) (p2':A).
            (((!(i:num).
                   (i:num) < (k:num)
                   ==> (r:A->A->bool) ((p1:num->A) (i:num))
                       ((p1:num->A) ((i:num) + 1))) /\
              (!(i:num).
                   (k:num) < (i:num)
                   ==> (p1:num->A) (i:num) = (@(x:A). (T:bool)))) /\
             (r:A->A->bool) ((p1:num->A) (k:num)) (p2:A)) /\
            (((!(i:num).
                   (i:num) < (k:num)
                   ==> (r:A->A->bool) ((p1':num->A) (i:num))
                       ((p1':num->A) ((i:num) + 1))) /\
              (!(i:num).
                   (k:num) < (i:num)
                   ==> (p1':num->A) (i:num) = (@(x:A). (T:bool)))) /\
             (r:A->A->bool) ((p1':num->A) (k:num)) (p2':A)) /\
            (!(x:num).
                 (if (x:num) = (SUC:num->num) (k:num)
                  then (p2:A)
                  else (p1:num->A) (x:num)) =
                 (if (x:num) = (SUC:num->num) (k:num)
                  then (p2':A)
                  else (p1':num->A) (x:num)))
            ==> (!(x:num). (p1:num->A) (x:num) = (p1':num->A) (x:num)) /\
                (p2:A) = (p2':A) [61]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT GEN_TAC),5,4,16,45;
        !(p1:num->A) (p2:A) (p1':num->A) (p2':A).
            ((path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
             (k:num)
             (p1:num->A) /\
             (r:A->A->bool) ((p1:num->A) (k:num)) (p2:A)) /\
            ((path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
             (k:num)
             (p1':num->A) /\
             (r:A->A->bool) ((p1':num->A) (k:num)) (p2':A)) /\
            (\(i:num).
                 if (i:num) = (SUC:num->num) (k:num)
                 then (p2:A)
                 else (p1:num->A) (i:num)) =
            (\(i:num).
                 if (i:num) = (SUC:num->num) (k:num)
                 then (p2':A)
                 else (p1':num->A) (i:num))
            ==> (p1:num->A),(p2:A) = (p1':num->A),(p2':A) [62]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM; path; PAIR_EQ]),5,4,16,61;
        (((!) :((num->A)#A->bool)->bool)
         (\(x :(num->A)#A).
          (((!) :((num->A)#A->bool)->bool)
           (\(y :(num->A)#A).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((IN) :(num->A)#A->((num->A)#A->bool)->bool)
                  (x :(num->A)#A))
                 ((GSPEC :((num->A)#A->bool)->(num->A)#A->bool)
                  (\(v :(num->A)#A).
                   (((?) :((num->A)->bool)->bool)
                    (\(x :num->A).
                     (((?) :(A->bool)->bool)
                      (\(a :A).
                       ((((SETSPEC :(num->A)#A->bool->(num->A)#A->bool)
                          (v :(num->A)#A))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :(num->A)->((num->A)->bool)->bool)
                             (x :num->A))
                            ((GSPEC :((num->A)->bool)->(num->A)->bool)
                             (\(v :num->A).
                              (((?) :((num->A)->bool)->bool)
                               (\(x :num->A).
                                ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                                   (v :num->A))
                                  ((((path :(A->A->bool)->num->(num->A)->bool)
                                     (r :A->A->bool)) (k :num))
                                   (x :num->A))) (x :num->A))))))))
                          ((((IN) :A->(A->bool)->bool) (a :A))
                           ((GSPEC :(A->bool)->A->bool)
                            (\(v :A).
                             (((?) :(A->bool)->bool)
                              (\(u :A).
                               ((((SETSPEC :A->bool->A->bool) (v :A))
                                 (((r :A->A->bool)
                                   ((x :num->A) (k :num))) (u :A)))
                                (u :A)))))))))
                        ((((,) :(num->A)->A->(num->A)#A) (x :num->A))
                         (a :A)))))))))))
               ((((/\) :bool->bool->bool)
                 ((((IN) :(num->A)#A->((num->A)#A->bool)->bool)
                   (y :(num->A)#A))
                  ((GSPEC :((num->A)#A->bool)->(num->A)#A->bool)
                   (\(v :(num->A)#A).
                    (((?) :((num->A)->bool)->bool)
                     (\(x :num->A).
                      (((?) :(A->bool)->bool)
                       (\(a :A).
                        ((((SETSPEC :(num->A)#A->bool->(num->A)#A->bool)
                           (v :(num->A)#A))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :(num->A)->((num->A)->bool)->bool)
                              (x :num->A))
                             ((GSPEC :((num->A)->bool)->(num->A)->bool)
                              (\(v :num->A).
                               (((?) :((num->A)->bool)->bool)
                                (\(x :num->A).
                                 ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                                    (v :num->A))
                                   ((((path :(A->A->bool)->num->(num->A)->bool)
                                      (r :A->A->bool)) (k :num))
                                    (x :num->A))) (x :num->A))))))))
                           ((((IN) :A->(A->bool)->bool) (a :A))
                            ((GSPEC :(A->bool)->A->bool)
                             (\(v :A).
                              (((?) :(A->bool)->bool)
                               (\(u :A).
                                ((((SETSPEC :A->bool->A->bool) (v :A))
                                  (((r :A->A->bool)
                                    ((x :num->A) (k :num))) (u :A)))
                                 (u :A)))))))))
                         ((((,) :(num->A)->A->(num->A)#A) (x :num->A))
                          (a :A)))))))))))
                ((((=) :(num->A)->(num->A)->bool)
                  (((GABS :(((num->A)#A->num->A)->bool)->(num->A)#A->num->A)
                    (\(f :(num->A)#A->num->A).
                     (((!) :((num->A)->bool)->bool)
                      (\(x :num->A).
                       (((!) :(A->bool)->bool)
                        (\(a :A).
                         (((GEQ :(num->A)->(num->A)->bool)
                           ((f :(num->A)#A->num->A)
                            ((((,) :(num->A)->A->(num->A)#A)
                              (x :num->A)) (a :A))))
                          (\(i :num).
                           ((((COND :bool->A->A->A)
                              ((((=) :num->num->bool) (i :num))
                               ((SUC :num->num) (k :num)))) (a :A))
                            ((x :num->A) (i :num)))))))))))
                   (x :(num->A)#A)))
                 (((GABS :(((num->A)#A->num->A)->bool)->(num->A)#A->num->A)
                   (\(f :(num->A)#A->num->A).
                    (((!) :((num->A)->bool)->bool)
                     (\(x :num->A).
                      (((!) :(A->bool)->bool)
                       (\(a :A).
                        (((GEQ :(num->A)->(num->A)->bool)
                          ((f :(num->A)#A->num->A)
                           ((((,) :(num->A)->A->(num->A)#A)
                             (x :num->A)) (a :A))))
                         (\(i :num).
                          ((((COND :bool->A->A->A)
                             ((((=) :num->num->bool) (i :num))
                              ((SUC :num->num) (k :num)))) (a :A))
                           ((x :num->A) (i :num)))))))))))
                  (y :(num->A)#A))))))
             ((((=) :(num->A)#A->(num->A)#A->bool) (x :(num->A)#A))
              (y :(num->A)#A))))))) [63]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_ELIM_THM]),5,4,16,62;
        {(x:num->A),(a:A) | (x:num->A) IN
                            {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                                          (r:A->A->bool)
                                          (k:num)
                                          (x:num->A)} /\
                            (a:A) IN
                            {(u:A) | (r:A->A->bool)
                                     ((x:num->A) (k:num))
                                     (u:A)}} HAS_SIZE
        ((N:num) * (m:num) EXP (k:num)) * (m:num) [64]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [HAS_SIZE_PRODUCT_DEPENDENT]),5,4,16;
        ((((/\) :bool->bool->bool)
          (((!) :((num->A)#A->bool)->bool)
           (\(x :(num->A)#A).
            (((!) :((num->A)#A->bool)->bool)
             (\(y :(num->A)#A).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((IN) :(num->A)#A->((num->A)#A->bool)->bool)
                    (x :(num->A)#A))
                   ((GSPEC :((num->A)#A->bool)->(num->A)#A->bool)
                    (\(v :(num->A)#A).
                     (((?) :((num->A)->bool)->bool)
                      (\(x :num->A).
                       (((?) :(A->bool)->bool)
                        (\(a :A).
                         ((((SETSPEC :(num->A)#A->bool->(num->A)#A->bool)
                            (v :(num->A)#A))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :(num->A)->((num->A)->bool)->bool)
                               (x :num->A))
                              ((GSPEC :((num->A)->bool)->(num->A)->bool)
                               (\(v :num->A).
                                (((?) :((num->A)->bool)->bool)
                                 (\(x :num->A).
                                  ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                                     (v :num->A))
                                    ((((path :(A->A->bool)->num->(num->A)->bool)
                                       (r :A->A->bool)) (k :num))
                                     (x :num->A))) (x :num->A))))))))
                            ((((IN) :A->(A->bool)->bool) (a :A))
                             ((GSPEC :(A->bool)->A->bool)
                              (\(v :A).
                               (((?) :(A->bool)->bool)
                                (\(u :A).
                                 ((((SETSPEC :A->bool->A->bool) (v :A))
                                   (((r :A->A->bool)
                                     ((x :num->A) (k :num))) (u :A)))
                                  (u :A)))))))))
                          ((((,) :(num->A)->A->(num->A)#A) (x :num->A))
                           (a :A)))))))))))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :(num->A)#A->((num->A)#A->bool)->bool)
                     (y :(num->A)#A))
                    ((GSPEC :((num->A)#A->bool)->(num->A)#A->bool)
                     (\(v :(num->A)#A).
                      (((?) :((num->A)->bool)->bool)
                       (\(x :num->A).
                        (((?) :(A->bool)->bool)
                         (\(a :A).
                          ((((SETSPEC :(num->A)#A->bool->(num->A)#A->bool)
                             (v :(num->A)#A))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :(num->A)->((num->A)->bool)->bool)
                                (x :num->A))
                               ((GSPEC :((num->A)->bool)->(num->A)->bool)
                                (\(v :num->A).
                                 (((?) :((num->A)->bool)->bool)
                                  (\(x :num->A).
                                   ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                                      (v :num->A))
                                     ((((path :(A->A->bool)->num->(num->A)->bool)
                                        (r :A->A->bool)) (k :num))
                                      (x :num->A))) (x :num->A))))))))
                             ((((IN) :A->(A->bool)->bool) (a :A))
                              ((GSPEC :(A->bool)->A->bool)
                               (\(v :A).
                                (((?) :(A->bool)->bool)
                                 (\(u :A).
                                  ((((SETSPEC :A->bool->A->bool)
                                     (v :A))
                                    (((r :A->A->bool)
                                      ((x :num->A) (k :num))) (u :A)))
                                   (u :A)))))))))
                           ((((,) :(num->A)->A->(num->A)#A)
                             (x :num->A)) (a :A)))))))))))
                  ((((=) :(num->A)->(num->A)->bool)
                    (((GABS :(((num->A)#A->num->A)->bool)->(num->A)#A->num->A)
                      (\(f :(num->A)#A->num->A).
                       (((!) :((num->A)->bool)->bool)
                        (\(x :num->A).
                         (((!) :(A->bool)->bool)
                          (\(a :A).
                           (((GEQ :(num->A)->(num->A)->bool)
                             ((f :(num->A)#A->num->A)
                              ((((,) :(num->A)->A->(num->A)#A)
                                (x :num->A)) (a :A))))
                            (\(i :num).
                             ((((COND :bool->A->A->A)
                                ((((=) :num->num->bool) (i :num))
                                 ((SUC :num->num) (k :num)))) (a :A))
                              ((x :num->A) (i :num)))))))))))
                     (x :(num->A)#A)))
                   (((GABS :(((num->A)#A->num->A)->bool)->(num->A)#A->num->A)
                     (\(f :(num->A)#A->num->A).
                      (((!) :((num->A)->bool)->bool)
                       (\(x :num->A).
                        (((!) :(A->bool)->bool)
                         (\(a :A).
                          (((GEQ :(num->A)->(num->A)->bool)
                            ((f :(num->A)#A->num->A)
                             ((((,) :(num->A)->A->(num->A)#A)
                               (x :num->A)) (a :A))))
                           (\(i :num).
                            ((((COND :bool->A->A->A)
                               ((((=) :num->num->bool) (i :num))
                                ((SUC :num->num) (k :num)))) (a :A))
                             ((x :num->A) (i :num)))))))))))
                    (y :(num->A)#A))))))
               ((((=) :(num->A)#A->(num->A)#A->bool) (x :(num->A)#A))
                (y :(num->A)#A))))))))
         ((((HAS_SIZE) :((num->A)#A->bool)->num->bool)
           ((GSPEC :((num->A)#A->bool)->(num->A)#A->bool)
            (\(v :(num->A)#A).
             (((?) :((num->A)->bool)->bool)
              (\(x :num->A).
               (((?) :(A->bool)->bool)
                (\(a :A).
                 ((((SETSPEC :(num->A)#A->bool->(num->A)#A->bool)
                    (v :(num->A)#A))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :(num->A)->((num->A)->bool)->bool)
                       (x :num->A))
                      ((GSPEC :((num->A)->bool)->(num->A)->bool)
                       (\(v :num->A).
                        (((?) :((num->A)->bool)->bool)
                         (\(x :num->A).
                          ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                             (v :num->A))
                            ((((path :(A->A->bool)->num->(num->A)->bool)
                               (r :A->A->bool)) (k :num)) (x :num->A)))
                           (x :num->A))))))))
                    ((((IN) :A->(A->bool)->bool) (a :A))
                     ((GSPEC :(A->bool)->A->bool)
                      (\(v :A).
                       (((?) :(A->bool)->bool)
                        (\(u :A).
                         ((((SETSPEC :A->bool->A->bool) (v :A))
                           (((r :A->A->bool) ((x :num->A) (k :num)))
                            (u :A))) (u :A)))))))))
                  ((((,) :(num->A)->A->(num->A)#A) (x :num->A)) (a :A))))))))))
          ((((*) :num->num->num)
            ((((*) :num->num->num) (N :num))
             ((((EXP) :num->num->num) (m :num)) (k :num)))) (m :num)))) [65]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),5,4,16,63,64;
        (IMAGE:((num->A)#A->num->A)->((num->A)#A->bool)->(num->A)->bool)
        (\((x:num->A),(a:A)) (i:num).
             if (i:num) = (SUC:num->num) (k:num)
             then (a:A)
             else (x:num->A) (i:num))
        {(x:num->A),(a:A) | (x:num->A) IN
                            {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                                          (r:A->A->bool)
                                          (k:num)
                                          (x:num->A)} /\
                            (a:A) IN
                            {(u:A) | (r:A->A->bool)
                                     ((x:num->A) (k:num))
                                     (u:A)}} HAS_SIZE
        ((N:num) * (m:num) EXP (k:num)) * (m:num) [66]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC HAS_SIZE_IMAGE_INJ),5,4,16,65;
        (IMAGE:((num->A)#A->num->A)->((num->A)#A->bool)->(num->A)->bool)
        (\((x:num->A),(a:A)) (i:num).
             if (i:num) = (SUC:num->num) (k:num)
             then (a:A)
             else (x:num->A) (i:num))
        {(x:num->A),(a:A) | (x:num->A) IN
                            {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                                          (r:A->A->bool)
                                          (k:num)
                                          (x:num->A)} /\
                            (a:A) IN
                            {(u:A) | (r:A->A->bool)
                                     ((x:num->A) (k:num))
                                     (u:A)}} HAS_SIZE
        (N:num) * (m:num) * (m:num) EXP (k:num) [67]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC
  [ARITH_RULE (parse_term "N * m * m EXP k = (N * m EXP k) * m")]),5,4,16,66;
        {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                      (r:A->A->bool)
                      ((SUC:num->num) (k:num))
                      (x:num->A)} HAS_SIZE
        (N:num) * (m:num) * (m:num) EXP (k:num) [68] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "{x:num->A | path r (SUC k) x} =\n    IMAGE (\\(x,a) i. if i = SUC k then a else x i)\n          {x,a | x IN {x | path r k x} /\\ a IN {u | r (x k) u}}")
  SUBST1_TAC),5,4,16,44,67;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EXP; MULT_CLAUSES]),5,4,16,68;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (INDUCT_TAC),5,4,14,15;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  !(N:num) (m:num) (r:A->A->bool).
      (:A) HAS_SIZE (N:num) /\
      (!(x:A). {(y:A) | (r:A->A->bool) (x:A) (y:A)} HAS_SIZE (m:num))
      ==> (!(k:num).
               {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                             (r:A->A->bool)
                             (k:num)
                             (x:num->A)} HAS_SIZE
               (N:num) * (m:num) EXP (k:num)) [69]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),69;
|miz}));;

let FINITE_PATHS = Miz3_inline.prove
 (`!r k. FINITE(:A) ==> FINITE {x:num->A | path r k x}`,
  ("@binding:100/friendship.ml:212:4:FINITE_PATHS:0", {miz|!(r:A->A->bool) (k:num).
    (FINITE:(A->bool)->bool) (:A)
    ==> (FINITE:((num->A)->bool)->bool)
        {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                      (r:A->A->bool)
                      (k:num)
                      (x:num->A)} [1]
proof
  let r be A->A->bool;
  let k be num;
  assume (FINITE:(A->bool)->bool) (:A) [2];
  (:A) HAS_SIZE (CARD:(A->bool)->num) (:A) /\
  (!(x:A).
       {(y:A) | (\(a:A) (b:A). (T:bool)) (x:A) (y:A)} HAS_SIZE
       (CARD:(A->bool)->num) (:A)) [3]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [HAS_SIZE; SET_RULE (parse_term "{y | T} = (:A)")])),2;
  ((((==>) :bool->bool->bool)
    ((((HAS_SIZE) :((num->A)->bool)->num->bool)
      ((GSPEC :((num->A)->bool)->(num->A)->bool)
       (\(v :num->A).
        (((?) :((num->A)->bool)->bool)
         (\(x :num->A).
          ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
            ((((path :(A->A->bool)->num->(num->A)->bool)
               (\(a :A). (\(b :A). (T :bool)))) (k :num)) (x :num->A)))
           (x :num->A)))))))
     ((((*) :num->num->num) ((CARD :(A->bool)->num) (UNIV :A->bool)))
      ((((EXP) :num->num->num)
        ((CARD :(A->bool)->num) (UNIV :A->bool))) (k :num)))))
   ((FINITE :((num->A)->bool)->bool)
    ((GSPEC :((num->A)->bool)->(num->A)->bool)
     (\(v :num->A).
      (((?) :((num->A)->bool)->bool)
       (\(x :num->A).
        ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
          ((((path :(A->A->bool)->num->(num->A)->bool)
             (\(a :A). (\(b :A). (T :bool)))) (k :num)) (x :num->A)))
         (x :num->A)))))))) [4]
    by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [HAS_SIZE; SET_RULE (parse_term "{y | T} = (:A)")]),2;
  ((((==>) :bool->bool->bool)
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        ((((HAS_SIZE) :(A->bool)->num->bool) (UNIV :A->bool))
         ((CARD :(A->bool)->num) (UNIV :A->bool))))
       (((!) :(A->bool)->bool)
        (\(x :A).
         ((((HAS_SIZE) :(A->bool)->num->bool)
           ((GSPEC :(A->bool)->A->bool)
            (\(v :A).
             (((?) :(A->bool)->bool)
              (\(y :A).
               ((((SETSPEC :A->bool->A->bool) (v :A))
                 (((\(a :A). (\(b :A). (T :bool))) (x :A)) (y :A)))
                (y :A))))))) ((CARD :(A->bool)->num) (UNIV :A->bool)))))))
     ((((HAS_SIZE) :((num->A)->bool)->num->bool)
       ((GSPEC :((num->A)->bool)->(num->A)->bool)
        (\(v :num->A).
         (((?) :((num->A)->bool)->bool)
          (\(x :num->A).
           ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
             ((((path :(A->A->bool)->num->(num->A)->bool)
                (\(a :A). (\(b :A). (T :bool)))) (k :num)) (x :num->A)))
            (x :num->A)))))))
      ((((*) :num->num->num) ((CARD :(A->bool)->num) (UNIV :A->bool)))
       ((((EXP) :num->num->num)
         ((CARD :(A->bool)->num) (UNIV :A->bool))) (k :num))))))
   ((FINITE :((num->A)->bool)->bool)
    ((GSPEC :((num->A)->bool)->(num->A)->bool)
     (\(v :num->A).
      (((?) :((num->A)->bool)->bool)
       (\(x :num->A).
        ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
          ((((path :(A->A->bool)->num->(num->A)->bool)
             (\(a :A). (\(b :A). (T :bool)))) (k :num)) (x :num->A)))
         (x :num->A)))))))) [5]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 2 (ANTS_TAC)),2,3,4;
  (FINITE:((num->A)->bool)->bool)
  {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                (\(a:A) (b:A). (T:bool))
                (k:num)
                (x:num->A)} [6] by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (ISPECL
     [parse_term "CARD(:A)";
     parse_term "CARD(:A)";
     parse_term "\\a:A b:A. T";
     parse_term "k:num"] HAS_SIZE_PATHS)),2,5;
  ((((/\) :bool->bool->bool)
    ((FINITE :((num->A)->bool)->bool)
     ((GSPEC :((num->A)->bool)->(num->A)->bool)
      (\(v :num->A).
       (((?) :((num->A)->bool)->bool)
        (\(x :num->A).
         ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
           ((((path :(A->A->bool)->num->(num->A)->bool)
              (\(a :A). (\(b :A). (T :bool)))) (k :num)) (x :num->A)))
          (x :num->A))))))))
   ((((SUBSET) :((num->A)->bool)->((num->A)->bool)->bool)
     ((GSPEC :((num->A)->bool)->(num->A)->bool)
      (\(v :num->A).
       (((?) :((num->A)->bool)->bool)
        (\(x :num->A).
         ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
           ((((path :(A->A->bool)->num->(num->A)->bool)
              (r :A->A->bool)) (k :num)) (x :num->A))) (x :num->A)))))))
    ((GSPEC :((num->A)->bool)->(num->A)->bool)
     (\(v :num->A).
      (((?) :((num->A)->bool)->bool)
       (\(x :num->A).
        ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
          ((((path :(A->A->bool)->num->(num->A)->bool)
             (\(a :A). (\(b :A). (T :bool)))) (k :num)) (x :num->A)))
         (x :num->A)))))))) [7]
    by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [PATHS_MONO]),2,6;
  ?(t:(num->A)->bool).
      (FINITE:((num->A)->bool)->bool) (t:(num->A)->bool) /\
      {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                    (r:A->A->bool)
                    (k:num)
                    (x:num->A)} SUBSET
      (t:(num->A)->bool) [8]
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "{x:num->A | path (\\a b. T) k x}")),2,7;
qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC FINITE_SUBSET),2,8;
|miz}));;

let HAS_SIZE_CYCLES = Miz3_inline.prove
 (`!r k. FINITE(:A) /\ ~(k = 0)
         ==> {x:num->A | cycle r k x} HAS_SIZE
             CARD{x:num->A | path r k x /\ x(k) = x(0)}`,
  ("@binding:100/friendship.ml:220:4:HAS_SIZE_CYCLES:0", {miz|!(r:A->A->bool) (k:num).
    (FINITE:(A->bool)->bool) (:A) /\ ~((k:num) = 0)
    ==> {(x:num->A) | (cycle:(A->A->bool)->num->(num->A)->bool)
                      (r:A->A->bool)
                      (k:num)
                      (x:num->A)} HAS_SIZE
        (CARD:((num->A)->bool)->num)
        {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                      (r:A->A->bool)
                      (k:num)
                      (x:num->A) /\
                      (x:num->A) (k:num) = (x:num->A) 0} [1]
proof
  !(r:A->A->bool) (k:num).
      ~((k:num) = 0)
      ==> (FINITE:(A->bool)->bool) (:A)
      ==> {(x:num->A) | (cycle:(A->A->bool)->num->(num->A)->bool)
                        (r:A->A->bool)
                        (k:num)
                        (x:num->A)} HAS_SIZE
          (CARD:((num->A)->bool)->num)
          {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                        (r:A->A->bool)
                        (k:num)
                        (x:num->A) /\
                        (x:num->A) (k:num) = (x:num->A) 0} [2]
  proof
    let r be A->A->bool;
    let k be num;
    assume ~((k:num) = 0) [3];
    assume (FINITE:(A->bool)->bool) (:A) [4];
    !(x:num->A).
        (cycle:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
        (k:num)
        (x:num->A) =
        (?(x':num->A).
             (x:num->A) = (\(i:num). (x':num->A) ((i:num) MOD (k:num))) /\
             (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
             (k:num)
             (x':num->A) /\
             (x':num->A) (k:num) = (x':num->A) 0) [5]
    proof
      let x be num->A;
      (cycle:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool) (k:num)
      (x:num->A)
      ==> (?(x':num->A).
               (x:num->A) =
               (\(i:num). (x':num->A) ((i:num) MOD (k:num))) /\
               (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
               (k:num)
               (x':num->A) /\
               (x':num->A) (k:num) = (x':num->A) 0) [6]
      proof
        assume (cycle:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
               (k:num)
               (x:num->A) [7];
        !(x':num).
            (x:num->A) (x':num) = (x:num->A) ((x':num) MOD (k:num)) [8]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [CYCLE_MOD]),4,3,7;
        (x:num->A) =
        (\(i:num).
             (\(i:num).
                  if (i:num) <= (k:num)
                  then (x:num->A) (i:num)
                  else @(x:A). (T:bool))
             ((i:num) MOD (k:num))) [9]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [FUN_EQ_THM; LT_IMP_LE; DIVISION])),4,3,7,8;
        !(i:num).
            (i:num) < (k:num)
            ==> (r:A->A->bool) ((x:num->A) (i:num))
                ((x:num->A) ((i:num) + 1)) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [cycle]),4,3,7;
        (!(i:num).
             (i:num) < (k:num)
             ==> (r:A->A->bool) ((x:num->A) (i:num))
                 (if ~((k:num) < (i:num) + 1)
                  then (x:num->A) ((i:num) + 1)
                  else @(x:A). (T:bool))) /\
        (!(i:num).
             (k:num) < (i:num)
             ==> (if ~((k:num) < (i:num))
                  then (x:num->A) (i:num)
                  else @(x:A). (T:bool)) =
                 (@(x:A). (T:bool))) [11]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [ARITH_RULE (parse_term "i < k ==> ~(k < i + 1)")]),4,3,7,10;
        (!(i:num).
             (i:num) < (k:num)
             ==> (r:A->A->bool) ((x:num->A) (i:num))
                 (if (i:num) + 1 <= (k:num)
                  then (x:num->A) ((i:num) + 1)
                  else @(x:A). (T:bool))) /\
        (!(i:num).
             (k:num) < (i:num)
             ==> (if (i:num) <= (k:num)
                  then (x:num->A) (i:num)
                  else @(x:A). (T:bool)) =
                 (@(x:A). (T:bool))) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM NOT_LT]),4,3,7,11;
        (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool) (k:num)
        (\(i:num).
             if (i:num) <= (k:num)
             then (x:num->A) (i:num)
             else @(x:A). (T:bool)) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [path; LT_IMP_LE]),4,3,7,12;
        (x:num->A) (k:num) = (x:num->A) 0 [14]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [cycle; ADD_CLAUSES]),4,3,7;
        (\(i:num).
             if (i:num) <= (k:num)
             then (x:num->A) (i:num)
             else @(x:A). (T:bool))
        (k:num) =
        (\(i:num).
             if (i:num) <= (k:num)
             then (x:num->A) (i:num)
             else @(x:A). (T:bool))
        0 [15]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LE_0; LE_REFL])),4,3,7,14;
        (x:num->A) =
        (\(i:num).
             (\(i:num).
                  if (i:num) <= (k:num)
                  then (x:num->A) (i:num)
                  else @(x:A). (T:bool))
             ((i:num) MOD (k:num))) /\
        (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool) (k:num)
        (\(i:num).
             if (i:num) <= (k:num)
             then (x:num->A) (i:num)
             else @(x:A). (T:bool)) /\
        (\(i:num).
             if (i:num) <= (k:num)
             then (x:num->A) (i:num)
             else @(x:A). (T:bool))
        (k:num) =
        (\(i:num).
             if (i:num) <= (k:num)
             then (x:num->A) (i:num)
             else @(x:A). (T:bool))
        0 [16]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 3 (REPEAT CONJ_TAC)),4,3,7,9,13,15;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "\\i. if i <= k then x(i):A else @x. T")),4,3,7,16;
      !(y:num->A).
          (x:num->A) = (\(i:num). (y:num->A) ((i:num) MOD (k:num))) /\
          (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
          (k:num)
          (y:num->A) /\
          (y:num->A) (k:num) = (y:num->A) 0
          ==> (cycle:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
              (k:num)
              (x:num->A) [17]
      proof
        let y be num->A;
        (y:num->A) (k:num) = (y:num->A) 0
        ==> (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
            (k:num)
            (y:num->A)
        ==> (x:num->A) = (\(i:num). (y:num->A) ((i:num) MOD (k:num)))
        ==> (cycle:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
            (k:num)
            (x:num->A) [18]
        proof
          assume (y:num->A) (k:num) = (y:num->A) 0 [19];
          assume (path:(A->A->bool)->num->(num->A)->bool)
                 (r:A->A->bool)
                 (k:num)
                 (y:num->A) [20];
          assume (x:num->A) =
                 (\(i:num). (y:num->A) ((i:num) MOD (k:num))) [21];
          !(i:num).
              (r:A->A->bool) ((y:num->A) ((i:num) MOD (k:num)))
              ((y:num->A) (((i:num) + 1) MOD (k:num))) [22]
          proof
            let i be num;
            (i:num) =
            (i:num) DIV (k:num) * (k:num) + (i:num) MOD (k:num) [23]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [DIVISION]),4,3,21,20,19;
            (i:num) + 1 =
            ((i:num) MOD (k:num) + 1) + (i:num) DIV (k:num) * (k:num) [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "i + 1 = (m + 1) + ik <=> i = ik + m")]),4,3,21,20,19,23;
            ?(q:num).
                (i:num) + 1 =
                ((i:num) MOD (k:num) + 1) + (q:num) * (k:num) [25]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "i DIV k")),4,3,21,20,19,24;
            ((i:num) + 1) MOD (k:num) =
            ((i:num) MOD (k:num) + 1) MOD (k:num) [26]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MOD_EQ),4,3,21,20,19,25;
            !(j:num).
                (j:num) < (k:num)
                ==> (y:num->A) (((j:num) + 1) MOD (k:num)) =
                    (y:num->A) ((j:num) + 1) [27]
            proof
              let j be num;
              (j:num) + 1 < (k:num)
              ==> (y:num->A) (((j:num) + 1) MOD (k:num)) =
                  (y:num->A) ((j:num) + 1) [28]
              proof
                assume (j:num) + 1 < (k:num) [29];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [MOD_LT]),4,3,21,20,19,29;
              (j:num) + 1 = (k:num)
              ==> (y:num->A) (((j:num) + 1) MOD (k:num)) =
                  (y:num->A) ((j:num) + 1) [30]
              proof
                assume (j:num) + 1 = (k:num) [31];
                ~((k:num) = 0)
                ==> (k:num) = 1 * (k:num) + 0 /\ 0 < (k:num) [32]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ARITH_TAC),4,21,20,19,31;
                (k:num) = 1 * (k:num) + 0 /\ 0 < (k:num) [33]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(k = 0)")),4,3,21,20,19,31,32;
                ?(q:num).
                    (k:num) = (q:num) * (k:num) + 0 /\ 0 < (k:num) [34]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "1")),4,3,21,20,19,31,33;
                (k:num) MOD (k:num) = 0 [35]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MOD_UNIQ),4,3,21,20,19,31,34;
                (y:num->A) ((k:num) MOD (k:num)) = (y:num->A) 0 [36]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),4,3,21,20,19,31,35;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [MOD_LT]),4,3,21,20,19,31,36;
              (j:num) + 1 < (k:num) \/ (j:num) + 1 = (k:num)
              ==> (y:num->A) (((j:num) + 1) MOD (k:num)) =
                  (y:num->A) ((j:num) + 1) [37]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (STRIP_TAC),4,3,21,20,19,28,30;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [ARITH_RULE (parse_term "j < k <=> j + 1 < k \\/ j + 1 = k")]),4,3,21,20,19,37;
            (i:num) MOD (k:num) < (k:num)
            ==> (y:num->A) (((i:num) MOD (k:num) + 1) MOD (k:num)) =
                (y:num->A) ((i:num) MOD (k:num) + 1) [38]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "i MOD k"), (parse_term "j:num"))),4,3,21,20,19,27;
            (y:num->A) (((i:num) MOD (k:num) + 1) MOD (k:num)) =
            (y:num->A) ((i:num) MOD (k:num) + 1) [39] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) ((o) MP_TAC CONJUNCT2) (SPEC (parse_term "i:num")))
     (MATCH_MP DIVISION))),4,3,21,20,19,38;
            (y:num->A) (((i:num) + 1) MOD (k:num)) =
            (y:num->A) ((i:num) MOD (k:num) + 1) [40]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(i + 1) MOD k = (i MOD k + 1) MOD k") SUBST1_TAC),4,3,21,20,19,26,39;
            (r:A->A->bool) ((y:num->A) ((i:num) MOD (k:num)))
            ((y:num->A) ((i:num) MOD (k:num) + 1)) [41]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [path; DIVISION]),4,3,21,20,19;
            (r:A->A->bool) ((y:num->A) ((i:num) MOD (k:num)))
            ((y:num->A) (((i:num) + 1) MOD (k:num))) [42]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "y((i + 1) MOD k):A = y(i MOD k + 1)") SUBST1_TAC),4,3,21,20,19,40,41;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC),4,3,21,20,19,42;
          !(i:num).
              (y:num->A) (((i:num) + (k:num)) MOD (k:num)) =
              (y:num->A) ((i:num) MOD (k:num)) [43]
          proof
            let i be num;
            (i:num) + (k:num) = (i:num) + 1 * (k:num) [44]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [MULT_CLAUSES]),4,3,21,20,19;
            ?(q:num). (i:num) + (k:num) = (i:num) + (q:num) * (k:num) [45]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "1")),4,3,21,20,19,44;
            ((i:num) + (k:num)) MOD (k:num) = (i:num) MOD (k:num) [46]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MOD_EQ),4,3,21,20,19,45;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),4,3,21,20,19,46;
          (!(i:num).
               (r:A->A->bool) ((y:num->A) ((i:num) MOD (k:num)))
               ((y:num->A) (((i:num) + 1) MOD (k:num)))) /\
          (!(i:num).
               (y:num->A) (((i:num) + (k:num)) MOD (k:num)) =
               (y:num->A) ((i:num) MOD (k:num))) [47]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,21,20,19,22,43;
          (cycle:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
          (k:num)
          (\(i:num). (y:num->A) ((i:num) MOD (k:num))) [48]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [cycle]),4,3,21,20,19,47;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,21,20,19,48;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),4,3,18;
      !(x':num->A).
          (x:num->A) = (\(i:num). (x':num->A) ((i:num) MOD (k:num))) /\
          (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
          (k:num)
          (x':num->A) /\
          (x':num->A) (k:num) = (x':num->A) 0
          ==> (cycle:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
              (k:num)
              (x:num->A) [49]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "y:num->A")),4,3,17;
      (?(x':num->A).
           (x:num->A) = (\(i:num). (x':num->A) ((i:num) MOD (k:num))) /\
           (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
           (k:num)
           (x':num->A) /\
           (x':num->A) (k:num) = (x':num->A) 0)
      ==> (cycle:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
          (k:num)
          (x:num->A) [50]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LEFT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM]),4,3,49;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (EQ_TAC),4,3,6,50;
    {(x:num->A) | (cycle:(A->A->bool)->num->(num->A)->bool)
                  (r:A->A->bool)
                  (k:num)
                  (x:num->A)} =
    (IMAGE:((num->A)->num->A)->((num->A)->bool)->(num->A)->bool)
    (\(x:num->A) (i:num). (x:num->A) ((i:num) MOD (k:num)))
    {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                  (r:A->A->bool)
                  (k:num)
                  (x:num->A) /\
                  (x:num->A) (k:num) = (x:num->A) 0} [51]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXTENSION; IN_IMAGE; IN_ELIM_THM]),4,3,5;
    (((!) :((num->A)->bool)->bool)
    (\(x :num->A).
    (((!) :((num->A)->bool)->bool)
     (\(y :num->A).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((IN) :(num->A)->((num->A)->bool)->bool) (x :num->A))
           ((GSPEC :((num->A)->bool)->(num->A)->bool)
            (\(v :num->A).
             (((?) :((num->A)->bool)->bool)
              (\(x :num->A).
               ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                  (v :num->A))
                 ((((/\) :bool->bool->bool)
                   ((((path :(A->A->bool)->num->(num->A)->bool)
                      (r :A->A->bool)) (k :num)) (x :num->A)))
                  ((((=) :A->A->bool) ((x :num->A) (k :num)))
                   ((x :num->A) ((NUMERAL :num->num) (_0 :num))))))
                (x :num->A))))))))
         ((((/\) :bool->bool->bool)
           ((((IN) :(num->A)->((num->A)->bool)->bool) (y :num->A))
            ((GSPEC :((num->A)->bool)->(num->A)->bool)
             (\(v :num->A).
              (((?) :((num->A)->bool)->bool)
               (\(x :num->A).
                ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                   (v :num->A))
                  ((((/\) :bool->bool->bool)
                    ((((path :(A->A->bool)->num->(num->A)->bool)
                       (r :A->A->bool)) (k :num)) (x :num->A)))
                   ((((=) :A->A->bool) ((x :num->A) (k :num)))
                    ((x :num->A) ((NUMERAL :num->num) (_0 :num))))))
                 (x :num->A))))))))
          ((((=) :(num->A)->(num->A)->bool)
            ((\(x :num->A).
              (\(i :num).
               ((x :num->A)
                ((((MOD) :num->num->num) (i :num)) (k :num)))))
             (x :num->A)))
           ((\(x :num->A).
             (\(i :num).
              ((x :num->A)
               ((((MOD) :num->num->num) (i :num)) (k :num)))))
            (y :num->A))))))
       ((((=) :(num->A)->(num->A)->bool) (x :num->A)) (y :num->A))))))) [52]
    proof
      let x y be num->A;
      (!(x':num).
           (x:num->A) ((x':num) MOD (k:num)) =
           (y:num->A) ((x':num) MOD (k:num)))
      ==> (y:num->A) (k:num) = (y:num->A) 0
      ==> (!(i:num).
               (k:num) < (i:num)
               ==> (y:num->A) (i:num) = (@(x:A). (T:bool)))
      ==> (!(i:num).
               (i:num) < (k:num)
               ==> (r:A->A->bool) ((y:num->A) (i:num))
                   ((y:num->A) ((i:num) + 1)))
      ==> (x:num->A) (k:num) = (x:num->A) 0
      ==> (!(i:num).
               (k:num) < (i:num)
               ==> (x:num->A) (i:num) = (@(x:A). (T:bool)))
      ==> (!(i:num).
               (i:num) < (k:num)
               ==> (r:A->A->bool) ((x:num->A) (i:num))
                   ((x:num->A) ((i:num) + 1)))
      ==> (!(x':num). (x:num->A) (x':num) = (y:num->A) (x':num)) [53]
      proof
        assume !(x':num).
                   (x:num->A) ((x':num) MOD (k:num)) =
                   (y:num->A) ((x':num) MOD (k:num)) [54];
        assume (y:num->A) (k:num) = (y:num->A) 0 [55];
        assume !(i:num).
                   (k:num) < (i:num)
                   ==> (y:num->A) (i:num) = (@(x:A). (T:bool)) [56];
        assume !(i:num).
                   (i:num) < (k:num)
                   ==> (r:A->A->bool) ((y:num->A) (i:num))
                       ((y:num->A) ((i:num) + 1)) [57];
        assume (x:num->A) (k:num) = (x:num->A) 0 [58];
        assume !(i:num).
                   (k:num) < (i:num)
                   ==> (x:num->A) (i:num) = (@(x:A). (T:bool)) [59];
        assume !(i:num).
                   (i:num) < (k:num)
                   ==> (r:A->A->bool) ((x:num->A) (i:num))
                       ((x:num->A) ((i:num) + 1)) [60];
        !(i:num). (x:num->A) (i:num) = (y:num->A) (i:num) [61]
        proof
          let i be num;
          (i:num) < (k:num) ==> (x:num->A) (i:num) = (y:num->A) (i:num) [62]
          proof
            assume (i:num) < (k:num) [63];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MOD_LT]),4,3,60,59,58,57,56,55,54,63;
          (k:num) < (i:num) ==> (x:num->A) (i:num) = (y:num->A) (i:num) [64]
          proof
            assume (k:num) < (i:num) [65];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,60,59,58,57,56,55,54,65;
          (i:num) = (k:num) ==> (x:num->A) (i:num) = (y:num->A) (i:num) [66]
          proof
            assume (i:num) = (k:num) [67];
            (x:num->A) 0 = (y:num->A) 0 [68]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MOD_0]),4,3,60,59,58,57,56,55,54,67;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,60,59,58,57,56,55,54,67,68;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC
  (SPECL [parse_term "i:num"; parse_term "k:num"] LT_CASES)),4,3,60,59,58,57,56,55,54,62,64,66;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "i:num")),4,3,60,59,58,57,56,55,54,61;
      (((!(i:num).
             (i:num) < (k:num)
             ==> (r:A->A->bool) ((x:num->A) (i:num))
                 ((x:num->A) ((i:num) + 1))) /\
        (!(i:num).
             (k:num) < (i:num)
             ==> (x:num->A) (i:num) = (@(x:A). (T:bool)))) /\
       (x:num->A) (k:num) = (x:num->A) 0) /\
      (((!(i:num).
             (i:num) < (k:num)
             ==> (r:A->A->bool) ((y:num->A) (i:num))
                 ((y:num->A) ((i:num) + 1))) /\
        (!(i:num).
             (k:num) < (i:num)
             ==> (y:num->A) (i:num) = (@(x:A). (T:bool)))) /\
       (y:num->A) (k:num) = (y:num->A) 0) /\
      (!(x':num).
           (x:num->A) ((x':num) MOD (k:num)) =
           (y:num->A) ((x':num) MOD (k:num)))
      ==> (!(x':num). (x:num->A) (x':num) = (y:num->A) (x':num)) [69]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),4,3,53;
      ((path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool) (k:num)
       (x:num->A) /\
       (x:num->A) (k:num) = (x:num->A) 0) /\
      ((path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool) (k:num)
       (y:num->A) /\
       (y:num->A) (k:num) = (y:num->A) 0) /\
      (\(i:num). (x:num->A) ((i:num) MOD (k:num))) =
      (\(i:num). (y:num->A) ((i:num) MOD (k:num)))
      ==> (x:num->A) = (y:num->A) [70]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [path; FUN_EQ_THM]),4,3,69;
    qed
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [IN_ELIM_THM])),4,3,70;
    {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                  (r:A->A->bool)
                  (k:num)
                  (x:num->A) /\
                  (x:num->A) (k:num) = (x:num->A) 0} SUBSET
    {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                  (r:A->A->bool)
                  (k:num)
                  (x:num->A)} [71]
      by MIZ3_HOL_CONTEXT [""; ""] (SET_TAC []),4,3;
    ((((/\) :bool->bool->bool)
      ((FINITE :((num->A)->bool)->bool)
       ((GSPEC :((num->A)->bool)->(num->A)->bool)
        (\(v :num->A).
         (((?) :((num->A)->bool)->bool)
          (\(x :num->A).
           ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
             ((((path :(A->A->bool)->num->(num->A)->bool)
                (r :A->A->bool)) (k :num)) (x :num->A))) (x :num->A))))))))
     ((((SUBSET) :((num->A)->bool)->((num->A)->bool)->bool)
       ((GSPEC :((num->A)->bool)->(num->A)->bool)
        (\(v :num->A).
         (((?) :((num->A)->bool)->bool)
          (\(x :num->A).
           ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
             ((((/\) :bool->bool->bool)
               ((((path :(A->A->bool)->num->(num->A)->bool)
                  (r :A->A->bool)) (k :num)) (x :num->A)))
              ((((=) :A->A->bool) ((x :num->A) (k :num)))
               ((x :num->A) ((NUMERAL :num->num) (_0 :num))))))
            (x :num->A)))))))
      ((GSPEC :((num->A)->bool)->(num->A)->bool)
       (\(v :num->A).
        (((?) :((num->A)->bool)->bool)
         (\(x :num->A).
          ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
            ((((path :(A->A->bool)->num->(num->A)->bool)
               (r :A->A->bool)) (k :num)) (x :num->A))) (x :num->A)))))))) [72]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [FINITE_PATHS]),4,3,71;
    ?(t:(num->A)->bool).
        (FINITE:((num->A)->bool)->bool) (t:(num->A)->bool) /\
        {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                      (r:A->A->bool)
                      (k:num)
                      (x:num->A) /\
                      (x:num->A) (k:num) = (x:num->A) 0} SUBSET
        (t:(num->A)->bool) [73]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "{x:num->A | path r k x}")),4,3,72;
    (FINITE:((num->A)->bool)->bool)
    {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                  (r:A->A->bool)
                  (k:num)
                  (x:num->A) /\
                  (x:num->A) (k:num) = (x:num->A) 0} [74]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),4,3,73;
    ((((HAS_SIZE) :((num->A)->bool)->num->bool)
      ((GSPEC :((num->A)->bool)->(num->A)->bool)
       (\(v :num->A).
        (((?) :((num->A)->bool)->bool)
         (\(x :num->A).
          ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
            ((((/\) :bool->bool->bool)
              ((((path :(A->A->bool)->num->(num->A)->bool)
                 (r :A->A->bool)) (k :num)) (x :num->A)))
             ((((=) :A->A->bool) ((x :num->A) (k :num)))
              ((x :num->A) ((NUMERAL :num->num) (_0 :num))))))
           (x :num->A)))))))
     ((CARD :((num->A)->bool)->num)
      ((GSPEC :((num->A)->bool)->(num->A)->bool)
       (\(v :num->A).
        (((?) :((num->A)->bool)->bool)
         (\(x :num->A).
          ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
            ((((/\) :bool->bool->bool)
              ((((path :(A->A->bool)->num->(num->A)->bool)
                 (r :A->A->bool)) (k :num)) (x :num->A)))
             ((((=) :A->A->bool) ((x :num->A) (k :num)))
              ((x :num->A) ((NUMERAL :num->num) (_0 :num))))))
           (x :num->A)))))))) [75]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [HAS_SIZE]),4,3,74;
    ((((/\) :bool->bool->bool)
      (((!) :((num->A)->bool)->bool)
       (\(x :num->A).
        (((!) :((num->A)->bool)->bool)
         (\(y :num->A).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((IN) :(num->A)->((num->A)->bool)->bool) (x :num->A))
               ((GSPEC :((num->A)->bool)->(num->A)->bool)
                (\(v :num->A).
                 (((?) :((num->A)->bool)->bool)
                  (\(x :num->A).
                   ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                      (v :num->A))
                     ((((/\) :bool->bool->bool)
                       ((((path :(A->A->bool)->num->(num->A)->bool)
                          (r :A->A->bool)) (k :num)) (x :num->A)))
                      ((((=) :A->A->bool) ((x :num->A) (k :num)))
                       ((x :num->A) ((NUMERAL :num->num) (_0 :num))))))
                    (x :num->A))))))))
             ((((/\) :bool->bool->bool)
               ((((IN) :(num->A)->((num->A)->bool)->bool) (y :num->A))
                ((GSPEC :((num->A)->bool)->(num->A)->bool)
                 (\(v :num->A).
                  (((?) :((num->A)->bool)->bool)
                   (\(x :num->A).
                    ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                       (v :num->A))
                      ((((/\) :bool->bool->bool)
                        ((((path :(A->A->bool)->num->(num->A)->bool)
                           (r :A->A->bool)) (k :num)) (x :num->A)))
                       ((((=) :A->A->bool) ((x :num->A) (k :num)))
                        ((x :num->A) ((NUMERAL :num->num) (_0 :num))))))
                     (x :num->A))))))))
              ((((=) :(num->A)->(num->A)->bool)
                ((\(x :num->A).
                  (\(i :num).
                   ((x :num->A)
                    ((((MOD) :num->num->num) (i :num)) (k :num)))))
                 (x :num->A)))
               ((\(x :num->A).
                 (\(i :num).
                  ((x :num->A)
                   ((((MOD) :num->num->num) (i :num)) (k :num)))))
                (y :num->A))))))
           ((((=) :(num->A)->(num->A)->bool) (x :num->A)) (y :num->A))))))))
     ((((HAS_SIZE) :((num->A)->bool)->num->bool)
       ((GSPEC :((num->A)->bool)->(num->A)->bool)
        (\(v :num->A).
         (((?) :((num->A)->bool)->bool)
          (\(x :num->A).
           ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
             ((((/\) :bool->bool->bool)
               ((((path :(A->A->bool)->num->(num->A)->bool)
                  (r :A->A->bool)) (k :num)) (x :num->A)))
              ((((=) :A->A->bool) ((x :num->A) (k :num)))
               ((x :num->A) ((NUMERAL :num->num) (_0 :num))))))
            (x :num->A)))))))
      ((CARD :((num->A)->bool)->num)
       ((GSPEC :((num->A)->bool)->(num->A)->bool)
        (\(v :num->A).
         (((?) :((num->A)->bool)->bool)
          (\(x :num->A).
           ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
             ((((/\) :bool->bool->bool)
               ((((path :(A->A->bool)->num->(num->A)->bool)
                  (r :A->A->bool)) (k :num)) (x :num->A)))
              ((((=) :A->A->bool) ((x :num->A) (k :num)))
               ((x :num->A) ((NUMERAL :num->num) (_0 :num))))))
            (x :num->A))))))))) [76]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC)),4,3,52,75;
    ((((HAS_SIZE) :((num->A)->bool)->num->bool)
      (((IMAGE :((num->A)->num->A)->((num->A)->bool)->(num->A)->bool)
        (\(x :num->A).
         (\(i :num).
          ((x :num->A) ((((MOD) :num->num->num) (i :num)) (k :num))))))
       ((GSPEC :((num->A)->bool)->(num->A)->bool)
        (\(v :num->A).
         (((?) :((num->A)->bool)->bool)
          (\(x :num->A).
           ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
             ((((/\) :bool->bool->bool)
               ((((path :(A->A->bool)->num->(num->A)->bool)
                  (r :A->A->bool)) (k :num)) (x :num->A)))
              ((((=) :A->A->bool) ((x :num->A) (k :num)))
               ((x :num->A) ((NUMERAL :num->num) (_0 :num))))))
            (x :num->A))))))))
     ((CARD :((num->A)->bool)->num)
      ((GSPEC :((num->A)->bool)->(num->A)->bool)
       (\(v :num->A).
        (((?) :((num->A)->bool)->bool)
         (\(x :num->A).
          ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
            ((((/\) :bool->bool->bool)
              ((((path :(A->A->bool)->num->(num->A)->bool)
                 (r :A->A->bool)) (k :num)) (x :num->A)))
             ((((=) :A->A->bool) ((x :num->A) (k :num)))
              ((x :num->A) ((NUMERAL :num->num) (_0 :num))))))
           (x :num->A)))))))) [77]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC HAS_SIZE_IMAGE_INJ),4,3,76;
  qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "{x:num->A | cycle r k x} =\n    IMAGE (\\x i. x(i MOD k)) {x | path r k x /\\ x(k) = x(0)}")
  SUBST1_TAC),4,3,51,77;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let FINITE_CYCLES = Miz3_inline.prove
 (`!r k. FINITE(:A) /\ ~(k = 0) ==> FINITE {x:num->A | cycle r k x}`,
  ("@binding:100/friendship.ml:272:4:FINITE_CYCLES:0", {miz|!(r:A->A->bool) (k:num).
    (FINITE:(A->bool)->bool) (:A) /\ ~((k:num) = 0)
    ==> (FINITE:((num->A)->bool)->bool)
        {(x:num->A) | (cycle:(A->A->bool)->num->(num->A)->bool)
                      (r:A->A->bool)
                      (k:num)
                      (x:num->A)} [1] by MESON_TAC [HAS_SIZE_CYCLES; HAS_SIZE];
|miz}));;

let CARD_PATHCYCLES_STEP = Miz3_inline.prove
 (`!N m r k.
     (:A) HAS_SIZE N /\ ~(k = 0) /\ ~(m = 0) /\
     (!x:A. {y | r x y} HAS_SIZE m) /\
     (!x y. r x y ==> r y x) /\
     (!x y. ~(x = y) ==> ?!z. r x z /\ r z y)
     ==> {x | path r (k + 2) x /\ x(k + 2) = x(0)} HAS_SIZE
         (m * CARD {x | path r k x /\ x(k) = x(0)} +
          CARD {x | path r (k) x /\ ~(x(k) = x(0))})`,
  ("@binding:100/friendship.ml:276:4:CARD_PATHCYCLES_STEP:0", {miz|!(N:num) (m:num) (r:A->A->bool) (k:num).
    (:A) HAS_SIZE (N:num) /\
    ~((k:num) = 0) /\
    ~((m:num) = 0) /\
    (!(x:A). {(y:A) | (r:A->A->bool) (x:A) (y:A)} HAS_SIZE (m:num)) /\
    (!(x:A) (y:A).
         (r:A->A->bool) (x:A) (y:A) ==> (r:A->A->bool) (y:A) (x:A)) /\
    (!(x:A) (y:A).
         ~((x:A) = (y:A))
         ==> (?!(z:A).
                  (r:A->A->bool) (x:A) (z:A) /\
                  (r:A->A->bool) (z:A) (y:A)))
    ==> {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                      (r:A->A->bool)
                      ((k:num) + 2)
                      (x:num->A) /\
                      (x:num->A) ((k:num) + 2) = (x:num->A) 0} HAS_SIZE
        (m:num) *
        (CARD:((num->A)->bool)->num)
        {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                      (r:A->A->bool)
                      (k:num)
                      (x:num->A) /\
                      (x:num->A) (k:num) = (x:num->A) 0} +
        (CARD:((num->A)->bool)->num)
        {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                      (r:A->A->bool)
                      (k:num)
                      (x:num->A) /\
                      ~((x:num->A) (k:num) = (x:num->A) 0)} [1]
proof
  !(N:num) (m:num) (k:num) (r:A->A->bool).
      (!(x:A) (y:A).
           ~((x:A) = (y:A))
           ==> (?!(z:A).
                    (r:A->A->bool) (x:A) (z:A) /\
                    (r:A->A->bool) (z:A) (y:A)))
      ==> (!(x:A) (y:A).
               (r:A->A->bool) (x:A) (y:A)
               ==> (r:A->A->bool) (y:A) (x:A))
      ==> (!(x:A).
               {(y:A) | (r:A->A->bool) (x:A) (y:A)} HAS_SIZE (m:num))
      ==> ~((m:num) = 0)
      ==> ~((k:num) = 0)
      ==> (:A) HAS_SIZE (N:num)
      ==> {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                        (r:A->A->bool)
                        ((k:num) + 2)
                        (x:num->A) /\
                        (x:num->A) ((k:num) + 2) = (x:num->A) 0} HAS_SIZE
          (m:num) *
          (CARD:((num->A)->bool)->num)
          {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                        (r:A->A->bool)
                        (k:num)
                        (x:num->A) /\
                        (x:num->A) (k:num) = (x:num->A) 0} +
          (CARD:((num->A)->bool)->num)
          {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                        (r:A->A->bool)
                        (k:num)
                        (x:num->A) /\
                        ~((x:num->A) (k:num) = (x:num->A) 0)} [2]
  proof
    let N m k be num;
    let r be A->A->bool;
    assume !(x:A) (y:A).
               ~((x:A) = (y:A))
               ==> (?!(z:A).
                        (r:A->A->bool) (x:A) (z:A) /\
                        (r:A->A->bool) (z:A) (y:A)) [3];
    assume !(x:A) (y:A).
               (r:A->A->bool) (x:A) (y:A)
               ==> (r:A->A->bool) (y:A) (x:A) [4];
    assume !(x:A).
               {(y:A) | (r:A->A->bool) (x:A) (y:A)} HAS_SIZE (m:num) [5];
    assume ~((m:num) = 0) [6];
    assume ~((k:num) = 0) [7];
    assume (:A) HAS_SIZE (N:num) [8];
    !(x:num->A).
        ((path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
         ((k:num) + 2)
         (x:num->A) /\
         (x:num->A) (k:num) = (x:num->A) 0 /\
         (x:num->A) ((k:num) + 2) = (x:num->A) 0) =
        (?(p1:num->A) (p2:A).
             (!(x':num).
                  (x:num->A) (x':num) =
                  (if (x':num) = (k:num) + 1
                   then (p2:A)
                   else if (x':num) = (k:num) + 2
                        then (p1:num->A) 0
                        else (p1:num->A) (x':num))) /\
             ((path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
              (k:num)
              (p1:num->A) /\
              (p1:num->A) (k:num) = (p1:num->A) 0) /\
             (r:A->A->bool) ((p1:num->A) (k:num)) (p2:A)) [9]
    proof
      let x be num->A;
      (x:num->A) ((k:num) + 2) = (x:num->A) 0
      ==> (x:num->A) (k:num) = (x:num->A) 0
      ==> (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
          ((k:num) + 2)
          (x:num->A)
      ==> (?(p1:num->A) (p2:A).
               (!(x':num).
                    (x:num->A) (x':num) =
                    (if (x':num) = (k:num) + 1
                     then (p2:A)
                     else if (x':num) = (k:num) + 2
                          then (p1:num->A) 0
                          else (p1:num->A) (x':num))) /\
               ((path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
                (k:num)
                (p1:num->A) /\
                (p1:num->A) (k:num) = (p1:num->A) 0) /\
               (r:A->A->bool) ((p1:num->A) (k:num)) (p2:A)) [10]
      proof
        assume (x:num->A) ((k:num) + 2) = (x:num->A) 0 [11];
        assume (x:num->A) (k:num) = (x:num->A) 0 [12];
        assume (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
               ((k:num) + 2)
               (x:num->A) [13];
        !(i:num).
            (x:num->A) (i:num) =
            (if (i:num) = (k:num) + 1
             then (x:num->A) ((k:num) + 1)
             else if (i:num) = (k:num) + 2
                  then (x:num->A) 0
                  else if (i:num) <= (k:num)
                       then (x:num->A) (i:num)
                       else @(x:A). (T:bool)) [14]
        proof
          let i be num;
          (i:num) = (k:num) + 1
          ==> (x:num->A) (i:num) =
              (if (i:num) = (k:num) + 1
               then (x:num->A) ((k:num) + 1)
               else if (i:num) = (k:num) + 2
                    then (x:num->A) 0
                    else if (i:num) <= (k:num)
                         then (x:num->A) (i:num)
                         else @(x:A). (T:bool)) [15]
          proof
            assume (i:num) = (k:num) + 1 [16];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,6,5,4,3,13,12,11,16;
          ~((i:num) = (k:num) + 1)
          ==> (x:num->A) (i:num) =
              (if (i:num) = (k:num) + 1
               then (x:num->A) ((k:num) + 1)
               else if (i:num) = (k:num) + 2
                    then (x:num->A) 0
                    else if (i:num) <= (k:num)
                         then (x:num->A) (i:num)
                         else @(x:A). (T:bool)) [17]
          proof
            assume ~((i:num) = (k:num) + 1) [18];
            (i:num) = (k:num) + 2
            ==> (x:num->A) (i:num) =
                (if (i:num) = (k:num) + 2
                 then (x:num->A) 0
                 else if (i:num) <= (k:num)
                      then (x:num->A) (i:num)
                      else @(x:A). (T:bool)) [19]
            proof
              assume (i:num) = (k:num) + 2 [20];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,6,5,4,3,13,12,11,18,20;
            ~((i:num) = (k:num) + 2)
            ==> (x:num->A) (i:num) =
                (if (i:num) = (k:num) + 2
                 then (x:num->A) 0
                 else if (i:num) <= (k:num)
                      then (x:num->A) (i:num)
                      else @(x:A). (T:bool)) [21]
            proof
              assume ~((i:num) = (k:num) + 2) [22];
              (i:num) <= (k:num)
              ==> (!(i:num).
                       (i:num) < (k:num) + 2
                       ==> (r:A->A->bool) ((x:num->A) (i:num))
                           ((x:num->A) ((i:num) + 1))) /\
                  (!(i:num).
                       (k:num) + 2 < (i:num)
                       ==> (x:num->A) (i:num) = (@(x:A). (T:bool)))
              ==> (x:num->A) (i:num) = (x:num->A) (i:num) [23]
              proof
                assume (i:num) <= (k:num) [24];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,6,5,4,3,12,11,18,22,24;
              ~((i:num) <= (k:num))
              ==> (!(i:num).
                       (i:num) < (k:num) + 2
                       ==> (r:A->A->bool) ((x:num->A) (i:num))
                           ((x:num->A) ((i:num) + 1))) /\
                  (!(i:num).
                       (k:num) + 2 < (i:num)
                       ==> (x:num->A) (i:num) = (@(x:A). (T:bool)))
              ==> (x:num->A) (i:num) = (@(x:A). (T:bool)) [25]
              proof
                assume ~((i:num) <= (k:num)) [26];
                ((k:num) + 2 < (i:num)
                 ==> (x:num->A) (i:num) = (@(x:A). (T:bool)))
                ==> (x:num->A) (i:num) = (@(x:A). (T:bool)) [27]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC
  [ARITH_RULE
     (parse_term "k + 2 < i <=> ~(i <= k) /\\ ~(i = k + 1) /\\ ~(i = k + 2)")]),8,7,6,5,4,3,12,11,18,22,26;
                (!(i:num).
                     (i:num) < (k:num) + 2
                     ==> (r:A->A->bool) ((x:num->A) (i:num))
                         ((x:num->A) ((i:num) + 1))) /\
                (!(i:num).
                     (k:num) + 2 < (i:num)
                     ==> (x:num->A) (i:num) = (@(x:A). (T:bool)))
                ==> (x:num->A) (i:num) = (@(x:A). (T:bool)) [28]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) ((o) MP_TAC (SPEC (parse_term "i:num"))) CONJUNCT2)),8,7,6,5,4,3,12,11,18,22,26,27;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,3,12,11,18,22,26,28;
              (!(i:num).
                   (i:num) < (k:num) + 2
                   ==> (r:A->A->bool) ((x:num->A) (i:num))
                       ((x:num->A) ((i:num) + 1))) /\
              (!(i:num).
                   (k:num) + 2 < (i:num)
                   ==> (x:num->A) (i:num) = (@(x:A). (T:bool)))
              ==> (x:num->A) (i:num) =
                  (if (i:num) <= (k:num)
                   then (x:num->A) (i:num)
                   else @(x:A). (T:bool)) [29]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),8,7,6,5,4,3,12,11,18,22,23,25;
              (x:num->A) (i:num) =
              (if (i:num) <= (k:num)
               then (x:num->A) (i:num)
               else @(x:A). (T:bool)) [30]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [path]))),8,7,6,5,4,3,13,12,11,18,22,29;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,3,13,12,11,18,22,30;
            (x:num->A) (i:num) =
            (if (i:num) = (k:num) + 2
             then (x:num->A) 0
             else if (i:num) <= (k:num)
                  then (x:num->A) (i:num)
                  else @(x:A). (T:bool)) [31]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "i = k + 2")),8,7,6,5,4,3,13,12,11,18,19,21;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,3,13,12,11,18,31;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "i = k + 1")),8,7,6,5,4,3,13,12,11,15,17;
        !(x':num).
            (x:num->A) (x':num) =
            (if (x':num) = (k:num) + 1
             then (x:num->A) ((k:num) + 1)
             else if (x':num) = (k:num) + 2
                  then (x:num->A) 0
                  else if (x':num) <= (k:num)
                       then (x:num->A) (x':num)
                       else @(x:A). (T:bool)) [32]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "i:num")),8,7,6,5,4,3,13,12,11,14;
        (!(i:num).
             (i:num) < (k:num) + 2
             ==> (r:A->A->bool) ((x:num->A) (i:num))
                 ((x:num->A) ((i:num) + 1))) /\
        (!(i:num).
             (k:num) + 2 < (i:num)
             ==> (x:num->A) (i:num) = (@(x:A). (T:bool)))
        ==> (!(i:num).
                 (i:num) < (k:num)
                 ==> (r:A->A->bool) ((x:num->A) (i:num))
                     ((x:num->A) ((i:num) + 1))) [33]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [ARITH_RULE (parse_term "i < k ==> i < k + 2")]),8,7,6,5,4,3,12,11;
        (!(i:num).
             (i:num) < (k:num) + 2
             ==> (r:A->A->bool) ((x:num->A) (i:num))
                 ((x:num->A) ((i:num) + 1))) /\
        (!(i:num).
             (k:num) + 2 < (i:num)
             ==> (x:num->A) (i:num) = (@(x:A). (T:bool)))
        ==> (!(i:num).
                 (i:num) < (k:num)
                 ==> (r:A->A->bool) ((x:num->A) (i:num))
                     ((x:num->A) ((i:num) + 1))) /\
            (!(i:num).
                 (k:num) < (i:num)
                 ==> (if (i:num) <= (k:num)
                      then (x:num->A) (i:num)
                      else @(x:A). (T:bool)) =
                     (@(x:A). (T:bool))) [34]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [GSYM NOT_LT]),8,7,6,5,4,3,12,11,33;
        (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
        ((k:num) + 2)
        (x:num->A)
        ==> (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
            (k:num)
            (\(i:num).
                 if (i:num) <= (k:num)
                 then (x:num->A) (i:num)
                 else @(x:A). (T:bool)) [35]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [path; LT_IMP_LE; ARITH_RULE (parse_term "i < k ==> i + 1 <= k")]),8,7,6,5,4,3,12,11,34;
        (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool) (k:num)
        (\(i:num).
             if (i:num) <= (k:num)
             then (x:num->A) (i:num)
             else @(x:A). (T:bool)) [36]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "path r (k + 2) (x:num->A)")),8,7,6,5,4,3,13,12,11,35;
        (!(x':num).
             (x:num->A) (x':num) =
             (if (x':num) = (k:num) + 1
              then (x:num->A) ((k:num) + 1)
              else if (x':num) = (k:num) + 2
                   then (x:num->A) 0
                   else if (x':num) <= (k:num)
                        then (x:num->A) (x':num)
                        else @(x:A). (T:bool))) /\
        (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool) (k:num)
        (\(i:num).
             if (i:num) <= (k:num)
             then (x:num->A) (i:num)
             else @(x:A). (T:bool)) [37]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),8,7,6,5,4,3,13,12,11,32,36;
        (r:A->A->bool) ((x:num->A) 0) ((x:num->A) ((k:num) + 1)) [38]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [path; ARITH_RULE (parse_term "k < k + 2")]),8,7,6,5,4,3,13,12,11;
        ((!(x':num).
              (x:num->A) (x':num) =
              (if (x':num) = (k:num) + 1
               then (x:num->A) ((k:num) + 1)
               else if (x':num) = (k:num) + 2
                    then (x:num->A) 0
                    else if (x':num) <= (k:num)
                         then (x:num->A) (x':num)
                         else @(x:A). (T:bool))) /\
         (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
         (k:num)
         (\(i:num).
              if (i:num) <= (k:num)
              then (x:num->A) (i:num)
              else @(x:A). (T:bool))) /\
        (r:A->A->bool) ((x:num->A) 0) ((x:num->A) ((k:num) + 1)) [39]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),8,7,6,5,4,3,13,12,11,37,38;
        (!(x':num).
             (x:num->A) (x':num) =
             (if (x':num) = (k:num) + 1
              then (x:num->A) ((k:num) + 1)
              else if (x':num) = (k:num) + 2
                   then (x:num->A) 0
                   else if (x':num) <= (k:num)
                        then (x:num->A) (x':num)
                        else @(x:A). (T:bool))) /\
        ((path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
         (k:num)
         (\(i:num).
              if (i:num) <= (k:num)
              then (x:num->A) (i:num)
              else @(x:A). (T:bool)) /\
         (x:num->A) (k:num) = (x:num->A) 0) /\
        (r:A->A->bool) ((x:num->A) (k:num)) ((x:num->A) ((k:num) + 1)) [40]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [CONJ_ASSOC]),8,7,6,5,4,3,13,12,11,39;
        (!(x':num).
             (x:num->A) (x':num) =
             (if (x':num) = (k:num) + 1
              then (x:num->A) ((k:num) + 1)
              else if (x':num) = (k:num) + 2
                   then (\(i:num).
                             if (i:num) <= (k:num)
                             then (x:num->A) (i:num)
                             else @(x:A). (T:bool))
                        0
                   else (\(i:num).
                             if (i:num) <= (k:num)
                             then (x:num->A) (i:num)
                             else @(x:A). (T:bool))
                        (x':num))) /\
        ((path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
         (k:num)
         (\(i:num).
              if (i:num) <= (k:num)
              then (x:num->A) (i:num)
              else @(x:A). (T:bool)) /\
         (\(i:num).
              if (i:num) <= (k:num)
              then (x:num->A) (i:num)
              else @(x:A). (T:bool))
         (k:num) =
         (\(i:num).
              if (i:num) <= (k:num)
              then (x:num->A) (i:num)
              else @(x:A). (T:bool))
         0) /\
        (r:A->A->bool)
        ((\(i:num).
              if (i:num) <= (k:num)
              then (x:num->A) (i:num)
              else @(x:A). (T:bool))
        (k:num))
        ((x:num->A) ((k:num) + 1)) [41]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; LE_REFL; LE_0])),8,7,6,5,4,3,13,12,11,40;
        ?(p2:A).
            (!(x':num).
                 (x:num->A) (x':num) =
                 (if (x':num) = (k:num) + 1
                  then (p2:A)
                  else if (x':num) = (k:num) + 2
                       then (\(i:num).
                                 if (i:num) <= (k:num)
                                 then (x:num->A) (i:num)
                                 else @(x:A). (T:bool))
                            0
                       else (\(i:num).
                                 if (i:num) <= (k:num)
                                 then (x:num->A) (i:num)
                                 else @(x:A). (T:bool))
                            (x':num))) /\
            ((path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
             (k:num)
             (\(i:num).
                  if (i:num) <= (k:num)
                  then (x:num->A) (i:num)
                  else @(x:A). (T:bool)) /\
             (\(i:num).
                  if (i:num) <= (k:num)
                  then (x:num->A) (i:num)
                  else @(x:A). (T:bool))
             (k:num) =
             (\(i:num).
                  if (i:num) <= (k:num)
                  then (x:num->A) (i:num)
                  else @(x:A). (T:bool))
             0) /\
            (r:A->A->bool)
            ((\(i:num).
                  if (i:num) <= (k:num)
                  then (x:num->A) (i:num)
                  else @(x:A). (T:bool))
            (k:num))
            (p2:A) [42]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(x:num->A) (k + 1)"))),8,7,6,5,4,3,13,12,11,41;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\i. if i <= k then x(i):A else @x. T")),8,7,6,5,4,3,13,12,11,42;
      (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
      ((k:num) + 2)
      (x:num->A) /\
      (x:num->A) (k:num) = (x:num->A) 0 /\
      (x:num->A) ((k:num) + 2) = (x:num->A) 0
      ==> (?(p1:num->A) (p2:A).
               (!(x':num).
                    (x:num->A) (x':num) =
                    (if (x':num) = (k:num) + 1
                     then (p2:A)
                     else if (x':num) = (k:num) + 2
                          then (p1:num->A) 0
                          else (p1:num->A) (x':num))) /\
               ((path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
                (k:num)
                (p1:num->A) /\
                (p1:num->A) (k:num) = (p1:num->A) 0) /\
               (r:A->A->bool) ((p1:num->A) (k:num)) (p2:A)) [43]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),8,7,6,5,4,3,10;
      !(z:num->A) (b:A).
          (!(x':num).
               (x:num->A) (x':num) =
               (if (x':num) = (k:num) + 1
                then (b:A)
                else if (x':num) = (k:num) + 2
                     then (z:num->A) 0
                     else (z:num->A) (x':num))) /\
          ((path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
           (k:num)
           (z:num->A) /\
           (z:num->A) (k:num) = (z:num->A) 0) /\
          (r:A->A->bool) ((z:num->A) (k:num)) (b:A)
          ==> (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
              ((k:num) + 2)
              (x:num->A) /\
              (x:num->A) (k:num) = (x:num->A) 0 /\
              (x:num->A) ((k:num) + 2) = (x:num->A) 0 [44]
      proof
        let z be num->A;
        let b be A;
        (r:A->A->bool) ((z:num->A) (k:num)) (b:A)
        ==> (z:num->A) (k:num) = (z:num->A) 0
        ==> (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
            (k:num)
            (z:num->A)
        ==> (!(x':num).
                 (x:num->A) (x':num) =
                 (if (x':num) = (k:num) + 1
                  then (b:A)
                  else if (x':num) = (k:num) + 2
                       then (z:num->A) 0
                       else (z:num->A) (x':num)))
        ==> (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
            ((k:num) + 2)
            (x:num->A) /\
            (x:num->A) (k:num) = (x:num->A) 0 /\
            (x:num->A) ((k:num) + 2) = (x:num->A) 0 [45]
        proof
          assume (r:A->A->bool) ((z:num->A) (k:num)) (b:A) [46];
          assume (z:num->A) (k:num) = (z:num->A) 0 [47];
          assume (path:(A->A->bool)->num->(num->A)->bool)
                 (r:A->A->bool)
                 (k:num)
                 (z:num->A) [48];
          (x:num->A) 0 = (z:num->A) 0
          ==> (!(x':num).
                   (x:num->A) (x':num) =
                   (if (x':num) = (k:num) + 1
                    then (b:A)
                    else if (x':num) = (k:num) + 2
                         then (z:num->A) 0
                         else (z:num->A) (x':num)))
          ==> (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
              ((k:num) + 2)
              (x:num->A) /\
              (x:num->A) (k:num) = (x:num->A) 0 /\
              (x:num->A) ((k:num) + 2) = (x:num->A) 0 [49]
          proof
            assume (x:num->A) 0 = (z:num->A) 0 [50];
            (!(x':num).
                 (x:num->A) (x':num) =
                 (if (x':num) = (k:num) + 1
                  then (b:A)
                  else if (x':num) = (k:num) + 2
                       then (z:num->A) 0
                       else (z:num->A) (x':num)))
            ==> ((path:(A->A->bool)->num->(num->A)->bool)
                 (r:A->A->bool)
                 ((k:num) + 2)
                 (x:num->A) /\
                 (x:num->A) (k:num) = (x:num->A) 0) /\
                (x:num->A) ((k:num) + 2) = (x:num->A) 0 [51]
            proof
              assume !(x':num).
                         (x:num->A) (x':num) =
                         (if (x':num) = (k:num) + 1
                          then (b:A)
                          else if (x':num) = (k:num) + 2
                               then (z:num->A) 0
                               else (z:num->A) (x':num)) [52];
              (!(i:num).
                   (k:num) < (i:num)
                   ==> (z:num->A) (i:num) = (@(x:A). (T:bool)))
              ==> (!(i:num).
                       (i:num) < (k:num)
                       ==> (r:A->A->bool) ((z:num->A) (i:num))
                           ((z:num->A) ((i:num) + 1)))
              ==> (!(i:num).
                       (i:num) < (k:num) + 2
                       ==> (r:A->A->bool)
                           (if (i:num) = (k:num) + 1
                            then (b:A)
                            else if (i:num) = (k:num) + 2
                                 then (z:num->A) 0
                                 else (z:num->A) (i:num))
                           (if (i:num) + 1 = (k:num) + 1
                            then (b:A)
                            else if (i:num) + 1 = (k:num) + 2
                                 then (z:num->A) 0
                                 else (z:num->A) ((i:num) + 1))) [53]
              proof
                assume !(i:num).
                           (k:num) < (i:num)
                           ==> (z:num->A) (i:num) = (@(x:A). (T:bool)) [54];
                assume !(i:num).
                           (i:num) < (k:num)
                           ==> (r:A->A->bool) ((z:num->A) (i:num))
                               ((z:num->A) ((i:num) + 1)) [55];
                !(i:num).
                    (i:num) < (k:num) + 2
                    ==> (r:A->A->bool)
                        (if (i:num) = (k:num) + 1
                         then (b:A)
                         else if (i:num) = (k:num) + 2
                              then (z:num->A) 0
                              else (z:num->A) (i:num))
                        (if (i:num) + 1 = (k:num) + 1
                         then (b:A)
                         else if (i:num) + 1 = (k:num) + 2
                              then (z:num->A) 0
                              else (z:num->A) ((i:num) + 1)) [56]
                proof
                  let i be num;
                  (i:num) < (k:num) + 2
                  ==> (r:A->A->bool)
                      (if (i:num) = (k:num) + 1
                       then (b:A)
                       else if (i:num) = (k:num) + 2
                            then (z:num->A) 0
                            else (z:num->A) (i:num))
                      (if (i:num) + 1 = (k:num) + 1
                       then (b:A)
                       else if (i:num) + 1 = (k:num) + 2
                            then (z:num->A) 0
                            else (z:num->A) ((i:num) + 1)) [57]
                  proof
                    assume (i:num) < (k:num) + 2 [58];
                    (i:num) = (k:num) + 1
                    ==> (r:A->A->bool)
                        (if (i:num) = (k:num) + 1
                         then (b:A)
                         else (z:num->A) (i:num))
                        (if (i:num) + 1 = (k:num) + 1
                         then (b:A)
                         else if (i:num) = (k:num) + 1
                              then (z:num->A) 0
                              else (z:num->A) ((i:num) + 1)) [59]
                    proof
                      assume (i:num) = (k:num) + 1 [60];
                      (r:A->A->bool) (b:A)
                      (if ((k:num) + 1) + 1 = (k:num) + 1
                       then (b:A)
                       else (z:num->A) 0) [61]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""] (ASM_MESON_TAC [ARITH_RULE (parse_term "~(x + 1 = x)")]),8,7,6,5,4,3,47,46,50,52,55,54,58,60;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,3,47,46,50,52,55,54,58,60,61;
                    ~((i:num) = (k:num) + 1)
                    ==> (r:A->A->bool)
                        (if (i:num) = (k:num) + 1
                         then (b:A)
                         else (z:num->A) (i:num))
                        (if (i:num) + 1 = (k:num) + 1
                         then (b:A)
                         else if (i:num) = (k:num) + 1
                              then (z:num->A) 0
                              else (z:num->A) ((i:num) + 1)) [62]
                    proof
                      assume ~((i:num) = (k:num) + 1) [63];
                      (i:num) = (k:num)
                      ==> (r:A->A->bool) ((z:num->A) (i:num)) (b:A) [64]
                      proof
                        assume (i:num) = (k:num) [65];
                        (r:A->A->bool) ((z:num->A) 0) (b:A) [66]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),8,7,6,5,4,3,47,46,50,52,55,54,58,63,65;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),8,7,6,5,4,3,47,46,50,52,55,54,58,63,65,66;
                      ~((i:num) = (k:num))
                      ==> (r:A->A->bool) ((z:num->A) (i:num))
                          ((z:num->A) ((i:num) + 1)) [67]
                      proof
                        assume ~((i:num) = (k:num)) [68];
                        (r:A->A->bool) ((z:num->A) (i:num))
                        ((z:num->A) ((i:num) + 1)) [69]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [ARITH_RULE
     (parse_term
        "i < k + 2 /\\ ~(i = k) /\\ ~(i = k + 1)\n                              ==> i < k")]),8,7,6,5,4,3,47,46,50,52,55,54,58,63,68;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),8,7,6,5,4,3,47,46,50,52,55,54,58,63,68,69;
                      (r:A->A->bool) ((z:num->A) (i:num))
                      (if (i:num) = (k:num)
                       then (b:A)
                       else (z:num->A) ((i:num) + 1)) [70]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""] 2 (COND_CASES_TAC),8,7,6,5,4,3,47,46,50,52,55,54,58,63,64,67;
                      (r:A->A->bool) ((z:num->A) (i:num))
                      (if (i:num) + 1 = (k:num) + 1
                       then (b:A)
                       else (z:num->A) ((i:num) + 1)) [71]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""] 1 (REWRITE_TAC [EQ_ADD_RCANCEL]),8,7,6,5,4,3,47,46,50,52,55,54,58,63,70;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,3,47,46,50,52,55,54,58,63,71;
                    (r:A->A->bool)
                    (if (i:num) = (k:num) + 1
                     then (b:A)
                     else (z:num->A) (i:num))
                    (if (i:num) + 1 = (k:num) + 1
                     then (b:A)
                     else if (i:num) = (k:num) + 1
                          then (z:num->A) 0
                          else (z:num->A) ((i:num) + 1)) [72]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "i = k + 1")),8,7,6,5,4,3,47,46,50,52,55,54,58,59,62;
                    (r:A->A->bool)
                    (if (i:num) = (k:num) + 1
                     then (b:A)
                     else (z:num->A) (i:num))
                    (if (i:num) + 1 = (k:num) + 1
                     then (b:A)
                     else if (i:num) + 1 = (k:num) + 2
                          then (z:num->A) 0
                          else (z:num->A) ((i:num) + 1)) [73]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "i + 1 = k + 2 <=> i = k + 1")]),8,7,6,5,4,3,47,46,50,52,55,54,58,72;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "i < k + 2 ==> ~(i = k + 2)")]),8,7,6,5,4,3,47,46,50,52,55,54,58,73;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""] 1 (DISCH_TAC),8,7,6,5,4,3,47,46,50,52,55,54,57;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""] 1 (X_GEN_TAC (parse_term "i:num")),8,7,6,5,4,3,47,46,50,52,55,54,56;
              (!(i:num).
                   (i:num) < (k:num)
                   ==> (r:A->A->bool) ((z:num->A) (i:num))
                       ((z:num->A) ((i:num) + 1))) /\
              (!(i:num).
                   (k:num) < (i:num)
                   ==> (z:num->A) (i:num) = (@(x:A). (T:bool)))
              ==> (!(i:num).
                       (i:num) < (k:num) + 2
                       ==> (r:A->A->bool)
                           (if (i:num) = (k:num) + 1
                            then (b:A)
                            else if (i:num) = (k:num) + 2
                                 then (z:num->A) 0
                                 else (z:num->A) (i:num))
                           (if (i:num) + 1 = (k:num) + 1
                            then (b:A)
                            else if (i:num) + 1 = (k:num) + 2
                                 then (z:num->A) 0
                                 else (z:num->A) ((i:num) + 1))) [74]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (STRIP_TAC),8,7,6,5,4,3,47,46,50,52,53;
              (!(i:num).
                   (i:num) < (k:num)
                   ==> (r:A->A->bool) ((z:num->A) (i:num))
                       ((z:num->A) ((i:num) + 1))) /\
              (!(i:num).
                   (k:num) < (i:num)
                   ==> (z:num->A) (i:num) = (@(x:A). (T:bool)))
              ==> (!(i:num).
                       (i:num) < (k:num) + 2
                       ==> (r:A->A->bool)
                           (if (i:num) = (k:num) + 1
                            then (b:A)
                            else if (i:num) = (k:num) + 2
                                 then (z:num->A) 0
                                 else (z:num->A) (i:num))
                           (if (i:num) + 1 = (k:num) + 1
                            then (b:A)
                            else if (i:num) + 1 = (k:num) + 2
                                 then (z:num->A) 0
                                 else (z:num->A) ((i:num) + 1))) /\
                  (!(i:num).
                       (k:num) + 2 < (i:num)
                       ==> (if (i:num) = (k:num) + 1
                            then (b:A)
                            else if (i:num) = (k:num) + 2
                                 then (z:num->A) 0
                                 else (z:num->A) (i:num)) =
                           (@(x:A). (T:bool))) [75]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (SIMP_TAC
  [ARITH_RULE
     (parse_term "k + 2 < i ==> k < i /\\ ~(i = k + 1) /\\ ~(i = k + 2)")]),8,7,6,5,4,3,47,46,50,52,74;
              (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
              (k:num)
              (z:num->A)
              ==> (path:(A->A->bool)->num->(num->A)->bool)
                  (r:A->A->bool)
                  ((k:num) + 2)
                  (x:num->A) [76]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (ASM_REWRITE_TAC [path]),8,7,6,5,4,3,47,46,50,52,75;
              (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
              ((k:num) + 2)
              (x:num->A) [77]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (UNDISCH_TAC (parse_term "path r k (z:num->A)")),8,7,6,5,4,3,48,47,46,50,52,76;
              (x:num->A) (k:num) =
              (if (k:num) = (k:num) + 1
               then (b:A)
               else if (k:num) = (k:num) + 2
                    then (z:num->A) 0
                    else (z:num->A) (k:num))
              ==> (x:num->A) (k:num) = (x:num->A) 0 [78]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ARITH_RULE (parse_term "~(k = k + 2) /\\ ~(k = k + 1)")]),8,7,6,5,4,3,48,47,46,50;
              (x:num->A) (k:num) = (x:num->A) 0 [79]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (REMOVE_THEN "*" ((o) MP_TAC (SPEC (parse_term "k:num")))),8,7,6,5,4,3,48,47,46,50,52,78;
              (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
              ((k:num) + 2)
              (x:num->A) /\
              (x:num->A) (k:num) = (x:num->A) 0 [80]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 2 (CONJ_TAC),8,7,6,5,4,3,48,47,46,50,52,77,79;
              (x:num->A) ((k:num) + 2) =
              (if (k:num) + 2 = (k:num) + 1
               then (b:A)
               else if (k:num) + 2 = (k:num) + 2
                    then (z:num->A) 0
                    else (z:num->A) ((k:num) + 2))
              ==> (x:num->A) ((k:num) + 2) = (x:num->A) 0 [81]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ARITH_RULE (parse_term "~(k + 2 = k + 1)")]),8,7,6,5,4,3,48,47,46,50;
              (x:num->A) ((k:num) + 2) = (x:num->A) 0 [82]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (REMOVE_THEN "*" ((o) MP_TAC (SPEC (parse_term "k + 2")))),8,7,6,5,4,3,48,47,46,50,52,81;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 2 (CONJ_TAC),8,7,6,5,4,3,48,47,46,50,52,80,82;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONJ_ASSOC]),8,7,6,5,4,3,48,47,46,50,51;
          (x:num->A) 0 =
          (if 0 = (k:num) + 1
           then (b:A)
           else if 0 = (k:num) + 2 then (z:num->A) 0 else (z:num->A) 0)
          ==> (!(x':num).
                   (x:num->A) (x':num) =
                   (if (x':num) = (k:num) + 1
                    then (b:A)
                    else if (x':num) = (k:num) + 2
                         then (z:num->A) 0
                         else (z:num->A) (x':num)))
          ==> (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
              ((k:num) + 2)
              (x:num->A) /\
              (x:num->A) (k:num) = (x:num->A) 0 /\
              (x:num->A) ((k:num) + 2) = (x:num->A) 0 [83]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COND_ID; ARITH_RULE (parse_term "~(0 = k + 1)")]),8,7,6,5,4,3,48,47,46,49;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ (MP_TAC th) (MP_TAC (SPEC (parse_term "0") th)))),8,7,6,5,4,3,48,47,46,83;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)),8,7,6,5,4,3,45;
      !(p1:num->A) (p2:A).
          (!(x':num).
               (x:num->A) (x':num) =
               (if (x':num) = (k:num) + 1
                then (p2:A)
                else if (x':num) = (k:num) + 2
                     then (p1:num->A) 0
                     else (p1:num->A) (x':num))) /\
          ((path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
           (k:num)
           (p1:num->A) /\
           (p1:num->A) (k:num) = (p1:num->A) 0) /\
          (r:A->A->bool) ((p1:num->A) (k:num)) (p2:A)
          ==> (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
              ((k:num) + 2)
              (x:num->A) /\
              (x:num->A) (k:num) = (x:num->A) 0 /\
              (x:num->A) ((k:num) + 2) = (x:num->A) 0 [84]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "z:num->A"; parse_term "b:A"]),8,7,6,5,4,3,44;
      (?(p1:num->A) (p2:A).
           (!(x':num).
                (x:num->A) (x':num) =
                (if (x':num) = (k:num) + 1
                 then (p2:A)
                 else if (x':num) = (k:num) + 2
                      then (p1:num->A) 0
                      else (p1:num->A) (x':num))) /\
           ((path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
            (k:num)
            (p1:num->A) /\
            (p1:num->A) (k:num) = (p1:num->A) 0) /\
           (r:A->A->bool) ((p1:num->A) (k:num)) (p2:A))
      ==> (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
          ((k:num) + 2)
          (x:num->A) /\
          (x:num->A) (k:num) = (x:num->A) 0 /\
          (x:num->A) ((k:num) + 2) = (x:num->A) 0 [85]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),8,7,6,5,4,3,84;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (EQ_TAC),8,7,6,5,4,3,43,85;
    !(x:num->A).
        ((x:num->A) IN
         {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                       (r:A->A->bool)
                       ((k:num) + 2)
                       (x:num->A) /\
                       (x:num->A) (k:num) = (x:num->A) 0 /\
                       (x:num->A) ((k:num) + 2) = (x:num->A) 0}) =
        (?(p1:num->A) (p2:A).
             (x:num->A) =
             (\(i:num).
                  if (i:num) = (k:num) + 1
                  then (p2:A)
                  else if (i:num) = (k:num) + 2
                       then (p1:num->A) 0
                       else (p1:num->A) (i:num)) /\
             (p1:num->A) IN
             {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                           (r:A->A->bool)
                           (k:num)
                           (x:num->A) /\
                           (x:num->A) (k:num) = (x:num->A) 0} /\
             (p2:A) IN
             {(u:A) | (r:A->A->bool) ((p1:num->A) (k:num)) (u:A)}) [86]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM; IN_ELIM_THM]),8,7,6,5,4,3,9;
    !(x:num->A).
        ((x:num->A) IN
         {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                       (r:A->A->bool)
                       ((k:num) + 2)
                       (x:num->A) /\
                       (x:num->A) (k:num) = (x:num->A) 0 /\
                       (x:num->A) ((k:num) + 2) = (x:num->A) 0}) =
        (?(x':(num->A)#A).
             (x:num->A) =
             (\((x:num->A),(a:A)) (i:num).
                  if (i:num) = (k:num) + 1
                  then (a:A)
                  else if (i:num) = (k:num) + 2
                       then (x:num->A) 0
                       else (x:num->A) (i:num))
             (x':(num->A)#A) /\
             (x':(num->A)#A) IN
             {(x:num->A),(a:A) | (x:num->A) IN
                                 {(x:num->A) | 
                                 (path:(A->A->bool)->num->(num->A)->bool)
                                 (r:A->A->bool)
                                 (k:num)
                                 (x:num->A) /\
                                 (x:num->A) (k:num) = (x:num->A) 0} /\
                                 (a:A) IN
                                 {(u:A) | 
                                 (r:A->A->bool) ((x:num->A) (k:num))
                                 (u:A)}}) [87]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXISTS_PAIR_THM; IN_ELIM_PAIR_THM]),8,7,6,5,4,3,86;
    {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                  (r:A->A->bool)
                  ((k:num) + 2)
                  (x:num->A) /\
                  (x:num->A) (k:num) = (x:num->A) 0 /\
                  (x:num->A) ((k:num) + 2) = (x:num->A) 0} =
    (IMAGE:((num->A)#A->num->A)->((num->A)#A->bool)->(num->A)->bool)
    (\((x:num->A),(a:A)) (i:num).
         if (i:num) = (k:num) + 1
         then (a:A)
         else if (i:num) = (k:num) + 2
              then (x:num->A) 0
              else (x:num->A) (i:num))
    {(x:num->A),(a:A) | (x:num->A) IN
                        {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                                      (r:A->A->bool)
                                      (k:num)
                                      (x:num->A) /\
                                      (x:num->A) (k:num) = (x:num->A) 0} /\
                        (a:A) IN
                        {(u:A) | (r:A->A->bool) ((x:num->A) (k:num))
                                 (u:A)}} [88]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_IMAGE]),8,7,6,5,4,3,87;
    !(y:num->A) (z:num->A) (a:A) (b:A).
        (((path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
          (k:num)
          (y:num->A) /\
          (y:num->A) (k:num) = (y:num->A) 0) /\
         (r:A->A->bool) ((y:num->A) (k:num)) (a:A)) /\
        (((path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
          (k:num)
          (z:num->A) /\
          (z:num->A) (k:num) = (z:num->A) 0) /\
         (r:A->A->bool) ((z:num->A) (k:num)) (b:A)) /\
        (!(x:num).
             (if (x:num) = (k:num) + 1
              then (a:A)
              else if (x:num) = (k:num) + 2
                   then (y:num->A) 0
                   else (y:num->A) (x:num)) =
             (if (x:num) = (k:num) + 1
              then (b:A)
              else if (x:num) = (k:num) + 2
                   then (z:num->A) 0
                   else (z:num->A) (x:num)))
        ==> (!(x:num). (y:num->A) (x:num) = (z:num->A) (x:num)) /\
            (a:A) = (b:A) [89]
    proof
      let y z be num->A;
      let a b be A;
      (r:A->A->bool) ((z:num->A) (k:num)) (b:A)
      ==> (z:num->A) (k:num) = (z:num->A) 0
      ==> (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
          (k:num)
          (z:num->A)
      ==> (r:A->A->bool) ((y:num->A) (k:num)) (a:A)
      ==> (y:num->A) (k:num) = (y:num->A) 0
      ==> (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
          (k:num)
          (y:num->A)
      ==> (!(x:num).
               (if (x:num) = (k:num) + 1
                then (a:A)
                else if (x:num) = (k:num) + 2
                     then (y:num->A) 0
                     else (y:num->A) (x:num)) =
               (if (x:num) = (k:num) + 1
                then (b:A)
                else if (x:num) = (k:num) + 2
                     then (z:num->A) 0
                     else (z:num->A) (x:num)))
      ==> (!(x:num). (y:num->A) (x:num) = (z:num->A) (x:num)) [90]
      proof
        assume (r:A->A->bool) ((z:num->A) (k:num)) (b:A) [91];
        assume (z:num->A) (k:num) = (z:num->A) 0 [92];
        assume (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
               (k:num)
               (z:num->A) [93];
        assume (r:A->A->bool) ((y:num->A) (k:num)) (a:A) [94];
        assume (y:num->A) (k:num) = (y:num->A) 0 [95];
        assume (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
               (k:num)
               (y:num->A) [96];
        !(i:num).
            (!(x:num).
                 (if (x:num) = (k:num) + 1
                  then (a:A)
                  else if (x:num) = (k:num) + 2
                       then (y:num->A) 0
                       else (y:num->A) (x:num)) =
                 (if (x:num) = (k:num) + 1
                  then (b:A)
                  else if (x:num) = (k:num) + 2
                       then (z:num->A) 0
                       else (z:num->A) (x:num)))
            ==> (y:num->A) (i:num) = (z:num->A) (i:num) [97]
        proof
          let i be num;
          (y:num->A) 0 = (z:num->A) 0
          ==> (!(x:num).
                   (if (x:num) = (k:num) + 1
                    then (a:A)
                    else if (x:num) = (k:num) + 2
                         then (y:num->A) 0
                         else (y:num->A) (x:num)) =
                   (if (x:num) = (k:num) + 1
                    then (b:A)
                    else if (x:num) = (k:num) + 2
                         then (z:num->A) 0
                         else (z:num->A) (x:num)))
          ==> (y:num->A) (i:num) = (z:num->A) (i:num) [98]
          proof
            assume (y:num->A) 0 = (z:num->A) 0 [99];
            (k:num) < (i:num)
            ==> (!(x:num).
                     (if (x:num) = (k:num) + 1
                      then (a:A)
                      else if (x:num) = (k:num) + 2
                           then (y:num->A) 0
                           else (y:num->A) (x:num)) =
                     (if (x:num) = (k:num) + 1
                      then (b:A)
                      else if (x:num) = (k:num) + 2
                           then (z:num->A) 0
                           else (z:num->A) (x:num)))
            ==> (y:num->A) (i:num) = (z:num->A) (i:num) [100]
            proof
              assume (k:num) < (i:num) [101];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [path]),8,7,6,5,4,3,96,95,94,93,92,91,99,101;
            ~((k:num) < (i:num))
            ==> (!(x:num).
                     (if (x:num) = (k:num) + 1
                      then (a:A)
                      else if (x:num) = (k:num) + 2
                           then (y:num->A) 0
                           else (y:num->A) (x:num)) =
                     (if (x:num) = (k:num) + 1
                      then (b:A)
                      else if (x:num) = (k:num) + 2
                           then (z:num->A) 0
                           else (z:num->A) (x:num)))
            ==> (y:num->A) (i:num) = (z:num->A) (i:num) [102]
            proof
              assume ~((k:num) < (i:num)) [103];
              (if (i:num) = (k:num) + 1
               then (a:A)
               else if (i:num) = (k:num) + 2
                    then (y:num->A) 0
                    else (y:num->A) (i:num)) =
              (if (i:num) = (k:num) + 1
               then (b:A)
               else if (i:num) = (k:num) + 2
                    then (z:num->A) 0
                    else (z:num->A) (i:num))
              ==> (y:num->A) (i:num) = (z:num->A) (i:num) [104]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ARITH_RULE (parse_term "k < k + 1 /\\ k < k + 2")]),8,7,6,5,4,3,96,95,94,93,92,91,99,103;
              (!(x:num).
                   (if (x:num) = (k:num) + 1
                    then (a:A)
                    else if (x:num) = (k:num) + 2
                         then (y:num->A) 0
                         else (y:num->A) (x:num)) =
                   (if (x:num) = (k:num) + 1
                    then (b:A)
                    else if (x:num) = (k:num) + 2
                         then (z:num->A) 0
                         else (z:num->A) (x:num)))
              ==> (y:num->A) (i:num) = (z:num->A) (i:num) [105]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "i:num")))),8,7,6,5,4,3,96,95,94,93,92,91,99,103,104;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),8,7,6,5,4,3,96,95,94,93,92,91,99,103,105;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "k:num < i")),8,7,6,5,4,3,96,95,94,93,92,91,99,100,102;
          (if 0 = (k:num) + 1
           then (a:A)
           else if 0 = (k:num) + 2 then (y:num->A) 0 else (y:num->A) 0) =
          (if 0 = (k:num) + 1
           then (b:A)
           else if 0 = (k:num) + 2 then (z:num->A) 0 else (z:num->A) 0)
          ==> (!(x:num).
                   (if (x:num) = (k:num) + 1
                    then (a:A)
                    else if (x:num) = (k:num) + 2
                         then (y:num->A) 0
                         else (y:num->A) (x:num)) =
                   (if (x:num) = (k:num) + 1
                    then (b:A)
                    else if (x:num) = (k:num) + 2
                         then (z:num->A) 0
                         else (z:num->A) (x:num)))
          ==> (y:num->A) (i:num) = (z:num->A) (i:num) [106]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "~(0 = k + 1) /\\ ~(0 = k + 2)")]),8,7,6,5,4,3,96,95,94,93,92,91,98;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ (MP_TAC th) (MP_TAC (SPEC (parse_term "0") th)))),8,7,6,5,4,3,96,95,94,93,92,91,106;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ (X_GEN_TAC (parse_term "i:num")) (MP_TAC th))),8,7,6,5,4,3,96,95,94,93,92,91,97;
      (((path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool) (k:num)
        (y:num->A) /\
        (y:num->A) (k:num) = (y:num->A) 0) /\
       (r:A->A->bool) ((y:num->A) (k:num)) (a:A)) /\
      (((path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool) (k:num)
        (z:num->A) /\
        (z:num->A) (k:num) = (z:num->A) 0) /\
       (r:A->A->bool) ((z:num->A) (k:num)) (b:A)) /\
      (!(x:num).
           (if (x:num) = (k:num) + 1
            then (a:A)
            else if (x:num) = (k:num) + 2
                 then (y:num->A) 0
                 else (y:num->A) (x:num)) =
           (if (x:num) = (k:num) + 1
            then (b:A)
            else if (x:num) = (k:num) + 2
                 then (z:num->A) 0
                 else (z:num->A) (x:num)))
      ==> (!(x:num). (y:num->A) (x:num) = (z:num->A) (x:num)) [107]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC))),8,7,6,5,4,3,90;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (fun th -> thenl_ (then_ CONJ_TAC (MP_TAC th)) [ALL_TAC; MESON_TAC []])),8,7,6,5,4,3,107;
    !(p1:num->A) (p2:A) (p1':num->A) (p2':A).
        (((path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
          (k:num)
          (p1:num->A) /\
          (p1:num->A) (k:num) = (p1:num->A) 0) /\
         (r:A->A->bool) ((p1:num->A) (k:num)) (p2:A)) /\
        (((path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
          (k:num)
          (p1':num->A) /\
          (p1':num->A) (k:num) = (p1':num->A) 0) /\
         (r:A->A->bool) ((p1':num->A) (k:num)) (p2':A)) /\
        (!(x:num).
             (if (x:num) = (k:num) + 1
              then (p2:A)
              else if (x:num) = (k:num) + 2
                   then (p1:num->A) 0
                   else (p1:num->A) (x:num)) =
             (if (x:num) = (k:num) + 1
              then (p2':A)
              else if (x:num) = (k:num) + 2
                   then (p1':num->A) 0
                   else (p1':num->A) (x:num)))
        ==> (!(x:num). (p1:num->A) (x:num) = (p1':num->A) (x:num)) /\
            (p2:A) = (p2':A) [108] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "y:num->A";
  parse_term "a:A";
  parse_term "z:num->A";
  parse_term "b:A"]),8,7,6,5,4,3,89;
    (((!) :((num->A)->bool)->bool)
    (\(p1 :num->A).
    (((!) :(A->bool)->bool)
     (\(p2 :A).
      (((!) :((num->A)->bool)->bool)
       (\(p1' :num->A).
        (((!) :(A->bool)->bool)
         (\(p2' :A).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((IN) :(num->A)->((num->A)->bool)->bool)
                  (p1 :num->A))
                 ((GSPEC :((num->A)->bool)->(num->A)->bool)
                  (\(v :num->A).
                   (((?) :((num->A)->bool)->bool)
                    (\(x :num->A).
                     ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                        (v :num->A))
                       ((((/\) :bool->bool->bool)
                         ((((path :(A->A->bool)->num->(num->A)->bool)
                            (r :A->A->bool)) (k :num)) (x :num->A)))
                        ((((=) :A->A->bool) ((x :num->A) (k :num)))
                         ((x :num->A) ((NUMERAL :num->num) (_0 :num))))))
                      (x :num->A))))))))
               ((((IN) :A->(A->bool)->bool) (p2 :A))
                ((GSPEC :(A->bool)->A->bool)
                 (\(v :A).
                  (((?) :(A->bool)->bool)
                   (\(u :A).
                    ((((SETSPEC :A->bool->A->bool) (v :A))
                      (((r :A->A->bool) ((p1 :num->A) (k :num)))
                       (u :A))) (u :A)))))))))
             ((((/\) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((((IN) :(num->A)->((num->A)->bool)->bool)
                   (p1' :num->A))
                  ((GSPEC :((num->A)->bool)->(num->A)->bool)
                   (\(v :num->A).
                    (((?) :((num->A)->bool)->bool)
                     (\(x :num->A).
                      ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                         (v :num->A))
                        ((((/\) :bool->bool->bool)
                          ((((path :(A->A->bool)->num->(num->A)->bool)
                             (r :A->A->bool)) (k :num)) (x :num->A)))
                         ((((=) :A->A->bool) ((x :num->A) (k :num)))
                          ((x :num->A) ((NUMERAL :num->num) (_0 :num))))))
                       (x :num->A))))))))
                ((((IN) :A->(A->bool)->bool) (p2' :A))
                 ((GSPEC :(A->bool)->A->bool)
                  (\(v :A).
                   (((?) :(A->bool)->bool)
                    (\(u :A).
                     ((((SETSPEC :A->bool->A->bool) (v :A))
                       (((r :A->A->bool) ((p1' :num->A) (k :num)))
                        (u :A))) (u :A)))))))))
              ((((=) :(num->A)->(num->A)->bool)
                (\(i :num).
                 ((((COND :bool->A->A->A)
                    ((((=) :num->num->bool) (i :num))
                     ((((+) :num->num->num) (k :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))))) (p2 :A))
                  ((((COND :bool->A->A->A)
                     ((((=) :num->num->bool) (i :num))
                      ((((+) :num->num->num) (k :num))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                    ((p1 :num->A) ((NUMERAL :num->num) (_0 :num))))
                   ((p1 :num->A) (i :num))))))
               (\(i :num).
                ((((COND :bool->A->A->A)
                   ((((=) :num->num->bool) (i :num))
                    ((((+) :num->num->num) (k :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (p2' :A))
                 ((((COND :bool->A->A->A)
                    ((((=) :num->num->bool) (i :num))
                     ((((+) :num->num->num) (k :num))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                   ((p1' :num->A) ((NUMERAL :num->num) (_0 :num))))
                  ((p1' :num->A) (i :num)))))))))
           ((((=) :(num->A)#A->(num->A)#A->bool)
             ((((,) :(num->A)->A->(num->A)#A) (p1 :num->A)) (p2 :A)))
            ((((,) :(num->A)->A->(num->A)#A) (p1' :num->A)) (p2' :A)))))))))))) [109]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; FUN_EQ_THM; PAIR_EQ]),8,7,6,5,4,3,108;
    (((!) :((num->A)#A->bool)->bool)
     (\(x :(num->A)#A).
      (((!) :((num->A)#A->bool)->bool)
       (\(y :(num->A)#A).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((IN) :(num->A)#A->((num->A)#A->bool)->bool)
              (x :(num->A)#A))
             ((GSPEC :((num->A)#A->bool)->(num->A)#A->bool)
              (\(v :(num->A)#A).
               (((?) :((num->A)->bool)->bool)
                (\(x :num->A).
                 (((?) :(A->bool)->bool)
                  (\(a :A).
                   ((((SETSPEC :(num->A)#A->bool->(num->A)#A->bool)
                      (v :(num->A)#A))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :(num->A)->((num->A)->bool)->bool)
                         (x :num->A))
                        ((GSPEC :((num->A)->bool)->(num->A)->bool)
                         (\(v :num->A).
                          (((?) :((num->A)->bool)->bool)
                           (\(x :num->A).
                            ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                               (v :num->A))
                              ((((/\) :bool->bool->bool)
                                ((((path :(A->A->bool)->num->(num->A)->bool)
                                   (r :A->A->bool)) (k :num))
                                 (x :num->A)))
                               ((((=) :A->A->bool)
                                 ((x :num->A) (k :num)))
                                ((x :num->A)
                                 ((NUMERAL :num->num) (_0 :num))))))
                             (x :num->A))))))))
                      ((((IN) :A->(A->bool)->bool) (a :A))
                       ((GSPEC :(A->bool)->A->bool)
                        (\(v :A).
                         (((?) :(A->bool)->bool)
                          (\(u :A).
                           ((((SETSPEC :A->bool->A->bool) (v :A))
                             (((r :A->A->bool) ((x :num->A) (k :num)))
                              (u :A))) (u :A)))))))))
                    ((((,) :(num->A)->A->(num->A)#A) (x :num->A))
                     (a :A)))))))))))
           ((((/\) :bool->bool->bool)
             ((((IN) :(num->A)#A->((num->A)#A->bool)->bool)
               (y :(num->A)#A))
              ((GSPEC :((num->A)#A->bool)->(num->A)#A->bool)
               (\(v :(num->A)#A).
                (((?) :((num->A)->bool)->bool)
                 (\(x :num->A).
                  (((?) :(A->bool)->bool)
                   (\(a :A).
                    ((((SETSPEC :(num->A)#A->bool->(num->A)#A->bool)
                       (v :(num->A)#A))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :(num->A)->((num->A)->bool)->bool)
                          (x :num->A))
                         ((GSPEC :((num->A)->bool)->(num->A)->bool)
                          (\(v :num->A).
                           (((?) :((num->A)->bool)->bool)
                            (\(x :num->A).
                             ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                                (v :num->A))
                               ((((/\) :bool->bool->bool)
                                 ((((path :(A->A->bool)->num->(num->A)->bool)
                                    (r :A->A->bool)) (k :num))
                                  (x :num->A)))
                                ((((=) :A->A->bool)
                                  ((x :num->A) (k :num)))
                                 ((x :num->A)
                                  ((NUMERAL :num->num) (_0 :num))))))
                              (x :num->A))))))))
                       ((((IN) :A->(A->bool)->bool) (a :A))
                        ((GSPEC :(A->bool)->A->bool)
                         (\(v :A).
                          (((?) :(A->bool)->bool)
                           (\(u :A).
                            ((((SETSPEC :A->bool->A->bool) (v :A))
                              (((r :A->A->bool) ((x :num->A) (k :num)))
                               (u :A))) (u :A)))))))))
                     ((((,) :(num->A)->A->(num->A)#A) (x :num->A))
                      (a :A)))))))))))
            ((((=) :(num->A)->(num->A)->bool)
              (((GABS :(((num->A)#A->num->A)->bool)->(num->A)#A->num->A)
                (\(f :(num->A)#A->num->A).
                 (((!) :((num->A)->bool)->bool)
                  (\(x :num->A).
                   (((!) :(A->bool)->bool)
                    (\(a :A).
                     (((GEQ :(num->A)->(num->A)->bool)
                       ((f :(num->A)#A->num->A)
                        ((((,) :(num->A)->A->(num->A)#A) (x :num->A))
                         (a :A))))
                      (\(i :num).
                       ((((COND :bool->A->A->A)
                          ((((=) :num->num->bool) (i :num))
                           ((((+) :num->num->num) (k :num))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))))) (a :A))
                        ((((COND :bool->A->A->A)
                           ((((=) :num->num->bool) (i :num))
                            ((((+) :num->num->num) (k :num))
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num)))))))
                          ((x :num->A) ((NUMERAL :num->num) (_0 :num))))
                         ((x :num->A) (i :num))))))))))))
               (x :(num->A)#A)))
             (((GABS :(((num->A)#A->num->A)->bool)->(num->A)#A->num->A)
               (\(f :(num->A)#A->num->A).
                (((!) :((num->A)->bool)->bool)
                 (\(x :num->A).
                  (((!) :(A->bool)->bool)
                   (\(a :A).
                    (((GEQ :(num->A)->(num->A)->bool)
                      ((f :(num->A)#A->num->A)
                       ((((,) :(num->A)->A->(num->A)#A) (x :num->A))
                        (a :A))))
                     (\(i :num).
                      ((((COND :bool->A->A->A)
                         ((((=) :num->num->bool) (i :num))
                          ((((+) :num->num->num) (k :num))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))))) (a :A))
                       ((((COND :bool->A->A->A)
                          ((((=) :num->num->bool) (i :num))
                           ((((+) :num->num->num) (k :num))
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num)))))))
                         ((x :num->A) ((NUMERAL :num->num) (_0 :num))))
                        ((x :num->A) (i :num))))))))))))
              (y :(num->A)#A))))))
         ((((=) :(num->A)#A->(num->A)#A->bool) (x :(num->A)#A))
          (y :(num->A)#A))))))) [110]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_PAIR_THM; IN_ELIM_PAIR_THM]),8,7,6,5,4,3,109;
    (FINITE:((num->A)->bool)->bool)
    {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                  (r:A->A->bool)
                  (k:num)
                  (x:num->A)} [111]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [HAS_SIZE; FINITE_PATHS]),8,7,6,5,4,3;
    {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                  (r:A->A->bool)
                  (k:num)
                  (x:num->A) /\
                  (x:num->A) (k:num) = (x:num->A) 0} SUBSET
    {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                  (r:A->A->bool)
                  (k:num)
                  (x:num->A)} [112]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (SET_TAC []),8,7,6,5,4,3;
    ((((/\) :bool->bool->bool)
      ((FINITE :((num->A)->bool)->bool)
       ((GSPEC :((num->A)->bool)->(num->A)->bool)
        (\(v :num->A).
         (((?) :((num->A)->bool)->bool)
          (\(x :num->A).
           ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
             ((((path :(A->A->bool)->num->(num->A)->bool)
                (r :A->A->bool)) (k :num)) (x :num->A))) (x :num->A))))))))
     ((((SUBSET) :((num->A)->bool)->((num->A)->bool)->bool)
       ((GSPEC :((num->A)->bool)->(num->A)->bool)
        (\(v :num->A).
         (((?) :((num->A)->bool)->bool)
          (\(x :num->A).
           ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
             ((((/\) :bool->bool->bool)
               ((((path :(A->A->bool)->num->(num->A)->bool)
                  (r :A->A->bool)) (k :num)) (x :num->A)))
              ((((=) :A->A->bool) ((x :num->A) (k :num)))
               ((x :num->A) ((NUMERAL :num->num) (_0 :num))))))
            (x :num->A)))))))
      ((GSPEC :((num->A)->bool)->(num->A)->bool)
       (\(v :num->A).
        (((?) :((num->A)->bool)->bool)
         (\(x :num->A).
          ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
            ((((path :(A->A->bool)->num->(num->A)->bool)
               (r :A->A->bool)) (k :num)) (x :num->A))) (x :num->A)))))))) [113]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),8,7,6,5,4,3,111,112;
    ?(t:(num->A)->bool).
        (FINITE:((num->A)->bool)->bool) (t:(num->A)->bool) /\
        {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                      (r:A->A->bool)
                      (k:num)
                      (x:num->A) /\
                      (x:num->A) (k:num) = (x:num->A) 0} SUBSET
        (t:(num->A)->bool) [114]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "{x:num->A | path r k x}")),8,7,6,5,4,3,113;
    (FINITE:((num->A)->bool)->bool)
    {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                  (r:A->A->bool)
                  (k:num)
                  (x:num->A) /\
                  (x:num->A) (k:num) = (x:num->A) 0} [115]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),8,7,6,5,4,3,114;
    ((((HAS_SIZE) :((num->A)->bool)->num->bool)
      ((GSPEC :((num->A)->bool)->(num->A)->bool)
       (\(v :num->A).
        (((?) :((num->A)->bool)->bool)
         (\(x :num->A).
          ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
            ((((/\) :bool->bool->bool)
              ((((path :(A->A->bool)->num->(num->A)->bool)
                 (r :A->A->bool)) (k :num)) (x :num->A)))
             ((((=) :A->A->bool) ((x :num->A) (k :num)))
              ((x :num->A) ((NUMERAL :num->num) (_0 :num))))))
           (x :num->A)))))))
     ((CARD :((num->A)->bool)->num)
      ((GSPEC :((num->A)->bool)->(num->A)->bool)
       (\(v :num->A).
        (((?) :((num->A)->bool)->bool)
         (\(x :num->A).
          ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
            ((((/\) :bool->bool->bool)
              ((((path :(A->A->bool)->num->(num->A)->bool)
                 (r :A->A->bool)) (k :num)) (x :num->A)))
             ((((=) :A->A->bool) ((x :num->A) (k :num)))
              ((x :num->A) ((NUMERAL :num->num) (_0 :num))))))
           (x :num->A)))))))) [116]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HAS_SIZE]),8,7,6,5,4,3,115;
    ((((/\) :bool->bool->bool)
      ((((HAS_SIZE) :((num->A)->bool)->num->bool)
        ((GSPEC :((num->A)->bool)->(num->A)->bool)
         (\(v :num->A).
          (((?) :((num->A)->bool)->bool)
           (\(x :num->A).
            ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
              ((((/\) :bool->bool->bool)
                ((((path :(A->A->bool)->num->(num->A)->bool)
                   (r :A->A->bool)) (k :num)) (x :num->A)))
               ((((=) :A->A->bool) ((x :num->A) (k :num)))
                ((x :num->A) ((NUMERAL :num->num) (_0 :num))))))
             (x :num->A)))))))
       ((CARD :((num->A)->bool)->num)
        ((GSPEC :((num->A)->bool)->(num->A)->bool)
         (\(v :num->A).
          (((?) :((num->A)->bool)->bool)
           (\(x :num->A).
            ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
              ((((/\) :bool->bool->bool)
                ((((path :(A->A->bool)->num->(num->A)->bool)
                   (r :A->A->bool)) (k :num)) (x :num->A)))
               ((((=) :A->A->bool) ((x :num->A) (k :num)))
                ((x :num->A) ((NUMERAL :num->num) (_0 :num))))))
             (x :num->A)))))))))
     (((!) :((num->A)->bool)->bool)
      (\(x :num->A).
       ((((==>) :bool->bool->bool)
         ((((IN) :(num->A)->((num->A)->bool)->bool) (x :num->A))
          ((GSPEC :((num->A)->bool)->(num->A)->bool)
           (\(v :num->A).
            (((?) :((num->A)->bool)->bool)
             (\(x :num->A).
              ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
                ((((/\) :bool->bool->bool)
                  ((((path :(A->A->bool)->num->(num->A)->bool)
                     (r :A->A->bool)) (k :num)) (x :num->A)))
                 ((((=) :A->A->bool) ((x :num->A) (k :num)))
                  ((x :num->A) ((NUMERAL :num->num) (_0 :num))))))
               (x :num->A))))))))
        ((((HAS_SIZE) :(A->bool)->num->bool)
          ((GSPEC :(A->bool)->A->bool)
           (\(v :A).
            (((?) :(A->bool)->bool)
             (\(u :A).
              ((((SETSPEC :A->bool->A->bool) (v :A))
                (((r :A->A->bool) ((x :num->A) (k :num))) (u :A)))
               (u :A))))))) (m :num)))))) [117]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,3,116;
    ((((HAS_SIZE) :((num->A)#A->bool)->num->bool)
      ((GSPEC :((num->A)#A->bool)->(num->A)#A->bool)
       (\(v :(num->A)#A).
        (((?) :((num->A)->bool)->bool)
         (\(x :num->A).
          (((?) :(A->bool)->bool)
           (\(a :A).
            ((((SETSPEC :(num->A)#A->bool->(num->A)#A->bool)
               (v :(num->A)#A))
              ((((/\) :bool->bool->bool)
                ((((IN) :(num->A)->((num->A)->bool)->bool) (x :num->A))
                 ((GSPEC :((num->A)->bool)->(num->A)->bool)
                  (\(v :num->A).
                   (((?) :((num->A)->bool)->bool)
                    (\(x :num->A).
                     ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                        (v :num->A))
                       ((((/\) :bool->bool->bool)
                         ((((path :(A->A->bool)->num->(num->A)->bool)
                            (r :A->A->bool)) (k :num)) (x :num->A)))
                        ((((=) :A->A->bool) ((x :num->A) (k :num)))
                         ((x :num->A) ((NUMERAL :num->num) (_0 :num))))))
                      (x :num->A))))))))
               ((((IN) :A->(A->bool)->bool) (a :A))
                ((GSPEC :(A->bool)->A->bool)
                 (\(v :A).
                  (((?) :(A->bool)->bool)
                   (\(u :A).
                    ((((SETSPEC :A->bool->A->bool) (v :A))
                      (((r :A->A->bool) ((x :num->A) (k :num))) (u :A)))
                     (u :A)))))))))
             ((((,) :(num->A)->A->(num->A)#A) (x :num->A)) (a :A))))))))))
     ((((*) :num->num->num)
       ((CARD :((num->A)->bool)->num)
        ((GSPEC :((num->A)->bool)->(num->A)->bool)
         (\(v :num->A).
          (((?) :((num->A)->bool)->bool)
           (\(x :num->A).
            ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
              ((((/\) :bool->bool->bool)
                ((((path :(A->A->bool)->num->(num->A)->bool)
                   (r :A->A->bool)) (k :num)) (x :num->A)))
               ((((=) :A->A->bool) ((x :num->A) (k :num)))
                ((x :num->A) ((NUMERAL :num->num) (_0 :num))))))
             (x :num->A)))))))) (m :num))) [118]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HAS_SIZE_PRODUCT_DEPENDENT),8,7,6,5,4,3,117;
    ((((HAS_SIZE) :((num->A)#A->bool)->num->bool)
      ((GSPEC :((num->A)#A->bool)->(num->A)#A->bool)
       (\(v :(num->A)#A).
        (((?) :((num->A)->bool)->bool)
         (\(x :num->A).
          (((?) :(A->bool)->bool)
           (\(a :A).
            ((((SETSPEC :(num->A)#A->bool->(num->A)#A->bool)
               (v :(num->A)#A))
              ((((/\) :bool->bool->bool)
                ((((IN) :(num->A)->((num->A)->bool)->bool) (x :num->A))
                 ((GSPEC :((num->A)->bool)->(num->A)->bool)
                  (\(v :num->A).
                   (((?) :((num->A)->bool)->bool)
                    (\(x :num->A).
                     ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                        (v :num->A))
                       ((((/\) :bool->bool->bool)
                         ((((path :(A->A->bool)->num->(num->A)->bool)
                            (r :A->A->bool)) (k :num)) (x :num->A)))
                        ((((=) :A->A->bool) ((x :num->A) (k :num)))
                         ((x :num->A) ((NUMERAL :num->num) (_0 :num))))))
                      (x :num->A))))))))
               ((((IN) :A->(A->bool)->bool) (a :A))
                ((GSPEC :(A->bool)->A->bool)
                 (\(v :A).
                  (((?) :(A->bool)->bool)
                   (\(u :A).
                    ((((SETSPEC :A->bool->A->bool) (v :A))
                      (((r :A->A->bool) ((x :num->A) (k :num))) (u :A)))
                     (u :A)))))))))
             ((((,) :(num->A)->A->(num->A)#A) (x :num->A)) (a :A))))))))))
     ((((*) :num->num->num) (m :num))
      ((CARD :((num->A)->bool)->num)
       ((GSPEC :((num->A)->bool)->(num->A)->bool)
        (\(v :num->A).
         (((?) :((num->A)->bool)->bool)
          (\(x :num->A).
           ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
             ((((/\) :bool->bool->bool)
               ((((path :(A->A->bool)->num->(num->A)->bool)
                  (r :A->A->bool)) (k :num)) (x :num->A)))
              ((((=) :A->A->bool) ((x :num->A) (k :num)))
               ((x :num->A) ((NUMERAL :num->num) (_0 :num))))))
            (x :num->A))))))))) [119]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [MULT_SYM]),8,7,6,5,4,3,118;
    ((((/\) :bool->bool->bool)
      (((!) :((num->A)#A->bool)->bool)
       (\(x :(num->A)#A).
        (((!) :((num->A)#A->bool)->bool)
         (\(y :(num->A)#A).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((IN) :(num->A)#A->((num->A)#A->bool)->bool)
                (x :(num->A)#A))
               ((GSPEC :((num->A)#A->bool)->(num->A)#A->bool)
                (\(v :(num->A)#A).
                 (((?) :((num->A)->bool)->bool)
                  (\(x :num->A).
                   (((?) :(A->bool)->bool)
                    (\(a :A).
                     ((((SETSPEC :(num->A)#A->bool->(num->A)#A->bool)
                        (v :(num->A)#A))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :(num->A)->((num->A)->bool)->bool)
                           (x :num->A))
                          ((GSPEC :((num->A)->bool)->(num->A)->bool)
                           (\(v :num->A).
                            (((?) :((num->A)->bool)->bool)
                             (\(x :num->A).
                              ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                                 (v :num->A))
                                ((((/\) :bool->bool->bool)
                                  ((((path :(A->A->bool)->num->(num->A)->bool)
                                     (r :A->A->bool)) (k :num))
                                   (x :num->A)))
                                 ((((=) :A->A->bool)
                                   ((x :num->A) (k :num)))
                                  ((x :num->A)
                                   ((NUMERAL :num->num) (_0 :num))))))
                               (x :num->A))))))))
                        ((((IN) :A->(A->bool)->bool) (a :A))
                         ((GSPEC :(A->bool)->A->bool)
                          (\(v :A).
                           (((?) :(A->bool)->bool)
                            (\(u :A).
                             ((((SETSPEC :A->bool->A->bool) (v :A))
                               (((r :A->A->bool)
                                 ((x :num->A) (k :num))) (u :A)))
                              (u :A)))))))))
                      ((((,) :(num->A)->A->(num->A)#A) (x :num->A))
                       (a :A)))))))))))
             ((((/\) :bool->bool->bool)
               ((((IN) :(num->A)#A->((num->A)#A->bool)->bool)
                 (y :(num->A)#A))
                ((GSPEC :((num->A)#A->bool)->(num->A)#A->bool)
                 (\(v :(num->A)#A).
                  (((?) :((num->A)->bool)->bool)
                   (\(x :num->A).
                    (((?) :(A->bool)->bool)
                     (\(a :A).
                      ((((SETSPEC :(num->A)#A->bool->(num->A)#A->bool)
                         (v :(num->A)#A))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :(num->A)->((num->A)->bool)->bool)
                            (x :num->A))
                           ((GSPEC :((num->A)->bool)->(num->A)->bool)
                            (\(v :num->A).
                             (((?) :((num->A)->bool)->bool)
                              (\(x :num->A).
                               ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                                  (v :num->A))
                                 ((((/\) :bool->bool->bool)
                                   ((((path :(A->A->bool)->num->(num->A)->bool)
                                      (r :A->A->bool)) (k :num))
                                    (x :num->A)))
                                  ((((=) :A->A->bool)
                                    ((x :num->A) (k :num)))
                                   ((x :num->A)
                                    ((NUMERAL :num->num) (_0 :num))))))
                                (x :num->A))))))))
                         ((((IN) :A->(A->bool)->bool) (a :A))
                          ((GSPEC :(A->bool)->A->bool)
                           (\(v :A).
                            (((?) :(A->bool)->bool)
                             (\(u :A).
                              ((((SETSPEC :A->bool->A->bool) (v :A))
                                (((r :A->A->bool)
                                  ((x :num->A) (k :num))) (u :A)))
                               (u :A)))))))))
                       ((((,) :(num->A)->A->(num->A)#A) (x :num->A))
                        (a :A)))))))))))
              ((((=) :(num->A)->(num->A)->bool)
                (((GABS :(((num->A)#A->num->A)->bool)->(num->A)#A->num->A)
                  (\(f :(num->A)#A->num->A).
                   (((!) :((num->A)->bool)->bool)
                    (\(x :num->A).
                     (((!) :(A->bool)->bool)
                      (\(a :A).
                       (((GEQ :(num->A)->(num->A)->bool)
                         ((f :(num->A)#A->num->A)
                          ((((,) :(num->A)->A->(num->A)#A) (x :num->A))
                           (a :A))))
                        (\(i :num).
                         ((((COND :bool->A->A->A)
                            ((((=) :num->num->bool) (i :num))
                             ((((+) :num->num->num) (k :num))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num)))))) (a :A))
                          ((((COND :bool->A->A->A)
                             ((((=) :num->num->bool) (i :num))
                              ((((+) :num->num->num) (k :num))
                               ((NUMERAL :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))))
                            ((x :num->A)
                             ((NUMERAL :num->num) (_0 :num))))
                           ((x :num->A) (i :num))))))))))))
                 (x :(num->A)#A)))
               (((GABS :(((num->A)#A->num->A)->bool)->(num->A)#A->num->A)
                 (\(f :(num->A)#A->num->A).
                  (((!) :((num->A)->bool)->bool)
                   (\(x :num->A).
                    (((!) :(A->bool)->bool)
                     (\(a :A).
                      (((GEQ :(num->A)->(num->A)->bool)
                        ((f :(num->A)#A->num->A)
                         ((((,) :(num->A)->A->(num->A)#A) (x :num->A))
                          (a :A))))
                       (\(i :num).
                        ((((COND :bool->A->A->A)
                           ((((=) :num->num->bool) (i :num))
                            ((((+) :num->num->num) (k :num))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))))) (a :A))
                         ((((COND :bool->A->A->A)
                            ((((=) :num->num->bool) (i :num))
                             ((((+) :num->num->num) (k :num))
                              ((NUMERAL :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num)))))))
                           ((x :num->A)
                            ((NUMERAL :num->num) (_0 :num))))
                          ((x :num->A) (i :num))))))))))))
                (y :(num->A)#A))))))
           ((((=) :(num->A)#A->(num->A)#A->bool) (x :(num->A)#A))
            (y :(num->A)#A))))))))
     ((((HAS_SIZE) :((num->A)#A->bool)->num->bool)
       ((GSPEC :((num->A)#A->bool)->(num->A)#A->bool)
        (\(v :(num->A)#A).
         (((?) :((num->A)->bool)->bool)
          (\(x :num->A).
           (((?) :(A->bool)->bool)
            (\(a :A).
             ((((SETSPEC :(num->A)#A->bool->(num->A)#A->bool)
                (v :(num->A)#A))
               ((((/\) :bool->bool->bool)
                 ((((IN) :(num->A)->((num->A)->bool)->bool)
                   (x :num->A))
                  ((GSPEC :((num->A)->bool)->(num->A)->bool)
                   (\(v :num->A).
                    (((?) :((num->A)->bool)->bool)
                     (\(x :num->A).
                      ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                         (v :num->A))
                        ((((/\) :bool->bool->bool)
                          ((((path :(A->A->bool)->num->(num->A)->bool)
                             (r :A->A->bool)) (k :num)) (x :num->A)))
                         ((((=) :A->A->bool) ((x :num->A) (k :num)))
                          ((x :num->A) ((NUMERAL :num->num) (_0 :num))))))
                       (x :num->A))))))))
                ((((IN) :A->(A->bool)->bool) (a :A))
                 ((GSPEC :(A->bool)->A->bool)
                  (\(v :A).
                   (((?) :(A->bool)->bool)
                    (\(u :A).
                     ((((SETSPEC :A->bool->A->bool) (v :A))
                       (((r :A->A->bool) ((x :num->A) (k :num)))
                        (u :A))) (u :A)))))))))
              ((((,) :(num->A)->A->(num->A)#A) (x :num->A)) (a :A))))))))))
      ((((*) :num->num->num) (m :num))
       ((CARD :((num->A)->bool)->num)
        ((GSPEC :((num->A)->bool)->(num->A)->bool)
         (\(v :num->A).
          (((?) :((num->A)->bool)->bool)
           (\(x :num->A).
            ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
              ((((/\) :bool->bool->bool)
                ((((path :(A->A->bool)->num->(num->A)->bool)
                   (r :A->A->bool)) (k :num)) (x :num->A)))
               ((((=) :A->A->bool) ((x :num->A) (k :num)))
                ((x :num->A) ((NUMERAL :num->num) (_0 :num))))))
             (x :num->A)))))))))) [120]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),8,7,6,5,4,3,110,119;
    ((((HAS_SIZE) :((num->A)->bool)->num->bool)
      (((IMAGE :((num->A)#A->num->A)->((num->A)#A->bool)->(num->A)->bool)
        ((GABS :(((num->A)#A->num->A)->bool)->(num->A)#A->num->A)
         (\(f :(num->A)#A->num->A).
          (((!) :((num->A)->bool)->bool)
           (\(x :num->A).
            (((!) :(A->bool)->bool)
             (\(a :A).
              (((GEQ :(num->A)->(num->A)->bool)
                ((f :(num->A)#A->num->A)
                 ((((,) :(num->A)->A->(num->A)#A) (x :num->A)) (a :A))))
               (\(i :num).
                ((((COND :bool->A->A->A)
                   ((((=) :num->num->bool) (i :num))
                    ((((+) :num->num->num) (k :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (a :A))
                 ((((COND :bool->A->A->A)
                    ((((=) :num->num->bool) (i :num))
                     ((((+) :num->num->num) (k :num))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                   ((x :num->A) ((NUMERAL :num->num) (_0 :num))))
                  ((x :num->A) (i :num)))))))))))))
       ((GSPEC :((num->A)#A->bool)->(num->A)#A->bool)
        (\(v :(num->A)#A).
         (((?) :((num->A)->bool)->bool)
          (\(x :num->A).
           (((?) :(A->bool)->bool)
            (\(a :A).
             ((((SETSPEC :(num->A)#A->bool->(num->A)#A->bool)
                (v :(num->A)#A))
               ((((/\) :bool->bool->bool)
                 ((((IN) :(num->A)->((num->A)->bool)->bool)
                   (x :num->A))
                  ((GSPEC :((num->A)->bool)->(num->A)->bool)
                   (\(v :num->A).
                    (((?) :((num->A)->bool)->bool)
                     (\(x :num->A).
                      ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                         (v :num->A))
                        ((((/\) :bool->bool->bool)
                          ((((path :(A->A->bool)->num->(num->A)->bool)
                             (r :A->A->bool)) (k :num)) (x :num->A)))
                         ((((=) :A->A->bool) ((x :num->A) (k :num)))
                          ((x :num->A) ((NUMERAL :num->num) (_0 :num))))))
                       (x :num->A))))))))
                ((((IN) :A->(A->bool)->bool) (a :A))
                 ((GSPEC :(A->bool)->A->bool)
                  (\(v :A).
                   (((?) :(A->bool)->bool)
                    (\(u :A).
                     ((((SETSPEC :A->bool->A->bool) (v :A))
                       (((r :A->A->bool) ((x :num->A) (k :num)))
                        (u :A))) (u :A)))))))))
              ((((,) :(num->A)->A->(num->A)#A) (x :num->A)) (a :A)))))))))))
     ((((*) :num->num->num) (m :num))
      ((CARD :((num->A)->bool)->num)
       ((GSPEC :((num->A)->bool)->(num->A)->bool)
        (\(v :num->A).
         (((?) :((num->A)->bool)->bool)
          (\(x :num->A).
           ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
             ((((/\) :bool->bool->bool)
               ((((path :(A->A->bool)->num->(num->A)->bool)
                  (r :A->A->bool)) (k :num)) (x :num->A)))
              ((((=) :A->A->bool) ((x :num->A) (k :num)))
               ((x :num->A) ((NUMERAL :num->num) (_0 :num))))))
            (x :num->A))))))))) [121]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HAS_SIZE_IMAGE_INJ),8,7,6,5,4,3,120;
    {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                  (r:A->A->bool)
                  ((k:num) + 2)
                  (x:num->A) /\
                  (x:num->A) (k:num) = (x:num->A) 0 /\
                  (x:num->A) ((k:num) + 2) = (x:num->A) 0} HAS_SIZE
    (m:num) *
    (CARD:((num->A)->bool)->num)
    {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                  (r:A->A->bool)
                  (k:num)
                  (x:num->A) /\
                  (x:num->A) (k:num) = (x:num->A) 0} [122] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "{x:num->A | path r (k + 2) x /\\ x k = x 0 /\\ x (k + 2) = x 0} =\n      IMAGE (\\(x,a) i. if i = k + 1 then a\n                     else if i = k + 2 then x(0)\n                     else x(i))\n            {x,a | x IN {x | path r k x /\\ x(k) = x(0)} /\\\n                   a IN {u | r (x k) u}}")
  SUBST1_TAC),8,7,6,5,4,3,88,121;
    !(x:num->A).
        ((path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
         ((k:num) + 2)
         (x:num->A) /\
         ~((x:num->A) (k:num) = (x:num->A) 0) /\
         (x:num->A) ((k:num) + 2) = (x:num->A) 0) =
        (?(x':num->A).
             (x:num->A) =
             (\(i:num).
                  if (i:num) = (k:num) + 1
                  then @(z:A).
                           (r:A->A->bool) ((x':num->A) (k:num)) (z:A) /\
                           (r:A->A->bool) (z:A) ((x':num->A) 0)
                  else if (i:num) = (k:num) + 2
                       then (x':num->A) 0
                       else (x':num->A) (i:num)) /\
             (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
             (k:num)
             (x':num->A) /\
             ~((x':num->A) (k:num) = (x':num->A) 0)) [123]
    proof
      let x be num->A;
      (x:num->A) ((k:num) + 2) = (x:num->A) 0
      ==> ~((x:num->A) (k:num) = (x:num->A) 0)
      ==> (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
          ((k:num) + 2)
          (x:num->A)
      ==> (?(x':num->A).
               (x:num->A) =
               (\(i:num).
                    if (i:num) = (k:num) + 1
                    then @(z:A).
                             (r:A->A->bool) ((x':num->A) (k:num)) (z:A) /\
                             (r:A->A->bool) (z:A) ((x':num->A) 0)
                    else if (i:num) = (k:num) + 2
                         then (x':num->A) 0
                         else (x':num->A) (i:num)) /\
               (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
               (k:num)
               (x':num->A) /\
               ~((x':num->A) (k:num) = (x':num->A) 0)) [124]
      proof
        assume (x:num->A) ((k:num) + 2) = (x:num->A) 0 [125];
        assume ~((x:num->A) (k:num) = (x:num->A) 0) [126];
        assume (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
               ((k:num) + 2)
               (x:num->A) [127];
        !(i:num).
            (x:num->A) (i:num) =
            (if (i:num) = (k:num) + 1
             then @(z:A).
                      (r:A->A->bool) ((x:num->A) (k:num)) (z:A) /\
                      (r:A->A->bool) (z:A) ((x:num->A) 0)
             else if (i:num) = (k:num) + 2
                  then (x:num->A) 0
                  else if (i:num) <= (k:num)
                       then (x:num->A) (i:num)
                       else @(x:A). (T:bool)) [128]
        proof
          let i be num;
          (i:num) = (k:num) + 1
          ==> (x:num->A) (i:num) =
              (if (i:num) = (k:num) + 1
               then @(z:A).
                        (r:A->A->bool) ((x:num->A) (k:num)) (z:A) /\
                        (r:A->A->bool) (z:A) ((x:num->A) 0)
               else if (i:num) = (k:num) + 2
                    then (x:num->A) 0
                    else if (i:num) <= (k:num)
                         then (x:num->A) (i:num)
                         else @(x:A). (T:bool)) [129]
          proof
            assume (i:num) = (k:num) + 1 [130];
            (r:A->A->bool) ((x:num->A) ((k:num) + 1))
            ((x:num->A) ((k:num) + 2))
            ==> (r:A->A->bool) ((x:num->A) (k:num))
                ((x:num->A) ((k:num) + 1))
            ==> (!(y:A).
                     ((r:A->A->bool) ((x:num->A) (k:num)) (y:A) /\
                      (r:A->A->bool) (y:A) ((x:num->A) 0)) =
                     (y:A) =
                     (x:num->A) ((k:num) + 1)) [131]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),8,7,6,5,4,3,126,125,130;
            (r:A->A->bool) ((x:num->A) ((k:num) + 1))
            ((x:num->A) (((k:num) + 1) + 1))
            ==> (r:A->A->bool) ((x:num->A) (k:num))
                ((x:num->A) ((k:num) + 1))
            ==> (!(y:A).
                     ((r:A->A->bool) ((x:num->A) (k:num)) (y:A) /\
                      (r:A->A->bool) (y:A) ((x:num->A) 0)) =
                     (y:A) =
                     (x:num->A) ((k:num) + 1)) [132]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM ADD_ASSOC; ARITH]),8,7,6,5,4,3,126,125,130,131;
            ((k:num) + 1 < (k:num) + 2
             ==> (r:A->A->bool) ((x:num->A) ((k:num) + 1))
                 ((x:num->A) (((k:num) + 1) + 1)))
            ==> ((k:num) < (k:num) + 2
                 ==> (r:A->A->bool) ((x:num->A) (k:num))
                     ((x:num->A) ((k:num) + 1)))
            ==> (!(y:A).
                     ((r:A->A->bool) ((x:num->A) (k:num)) (y:A) /\
                      (r:A->A->bool) (y:A) ((x:num->A) 0)) =
                     (y:A) =
                     (x:num->A) ((k:num) + 1)) [133]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "k < k + 2 /\\ k + 1 < k + 2")]),8,7,6,5,4,3,126,125,130,132;
            (!(i:num).
                 (i:num) < (k:num) + 2
                 ==> (r:A->A->bool) ((x:num->A) (i:num))
                     ((x:num->A) ((i:num) + 1)))
            ==> (!(y:A).
                     ((r:A->A->bool) ((x:num->A) (k:num)) (y:A) /\
                      (r:A->A->bool) (y:A) ((x:num->A) 0)) =
                     (y:A) =
                     (x:num->A) ((k:num) + 1)) [134]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (fun th ->
     then_ (MP_TAC (SPEC (parse_term "k:num") th))
       (MP_TAC (SPEC (parse_term "k + 1") th)))),8,7,6,5,4,3,126,125,130,133;
            (!(i:num).
                 (i:num) < (k:num) + 2
                 ==> (r:A->A->bool) ((x:num->A) (i:num))
                     ((x:num->A) ((i:num) + 1))) /\
            (!(i:num).
                 (k:num) + 2 < (i:num)
                 ==> (x:num->A) (i:num) = (@(x:A). (T:bool)))
            ==> (!(y:A).
                     ((r:A->A->bool) ((x:num->A) (k:num)) (y:A) /\
                      (r:A->A->bool) (y:A) ((x:num->A) 0)) =
                     (y:A) =
                     (x:num->A) ((k:num) + 1)) [135]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC CONJUNCT1)),8,7,6,5,4,3,126,125,130,134;
            (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
            ((k:num) + 2)
            (x:num->A)
            ==> (!(y:A).
                     (\(z:A).
                          (r:A->A->bool) ((x:num->A) (k:num)) (z:A) /\
                          (r:A->A->bool) (z:A) ((x:num->A) 0))
                     (y:A) =
                     (y:A) =
                     (x:num->A) ((k:num) + 1)) [136]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [path])),8,7,6,5,4,3,126,125,130,135;
            !(y:A).
                (\(z:A).
                     (r:A->A->bool) ((x:num->A) (k:num)) (z:A) /\
                     (r:A->A->bool) (z:A) ((x:num->A) 0))
                (y:A) =
                (y:A) =
                (x:num->A) ((k:num) + 1) [137]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "path r (k + 2) (x:num->A)"))),8,7,6,5,4,3,127,126,125,130,136;
            (@(z:A).
                 (r:A->A->bool) ((x:num->A) (k:num)) (z:A) /\
                 (r:A->A->bool) (z:A) ((x:num->A) 0)) =
            (x:num->A) ((k:num) + 1) [138]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SELECT_UNIQUE),8,7,6,5,4,3,127,126,125,130,137;
            (x:num->A) ((k:num) + 1) =
            (@(z:A).
                 (r:A->A->bool) ((x:num->A) (k:num)) (z:A) /\
                 (r:A->A->bool) (z:A) ((x:num->A) 0)) [139]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),8,7,6,5,4,3,127,126,125,130,138;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,3,127,126,125,130,139;
          ~((i:num) = (k:num) + 1)
          ==> (x:num->A) (i:num) =
              (if (i:num) = (k:num) + 1
               then @(z:A).
                        (r:A->A->bool) ((x:num->A) (k:num)) (z:A) /\
                        (r:A->A->bool) (z:A) ((x:num->A) 0)
               else if (i:num) = (k:num) + 2
                    then (x:num->A) 0
                    else if (i:num) <= (k:num)
                         then (x:num->A) (i:num)
                         else @(x:A). (T:bool)) [140]
          proof
            assume ~((i:num) = (k:num) + 1) [141];
            (i:num) = (k:num) + 2
            ==> (x:num->A) (i:num) =
                (if (i:num) = (k:num) + 2
                 then (x:num->A) 0
                 else if (i:num) <= (k:num)
                      then (x:num->A) (i:num)
                      else @(x:A). (T:bool)) [142]
            proof
              assume (i:num) = (k:num) + 2 [143];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,6,5,4,3,127,126,125,141,143;
            ~((i:num) = (k:num) + 2)
            ==> (x:num->A) (i:num) =
                (if (i:num) = (k:num) + 2
                 then (x:num->A) 0
                 else if (i:num) <= (k:num)
                      then (x:num->A) (i:num)
                      else @(x:A). (T:bool)) [144]
            proof
              assume ~((i:num) = (k:num) + 2) [145];
              (i:num) <= (k:num)
              ==> (x:num->A) (i:num) = (x:num->A) (i:num) [146]
              proof
                assume (i:num) <= (k:num) [147];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,6,5,4,3,127,126,125,141,145,147;
              ~((i:num) <= (k:num))
              ==> (x:num->A) (i:num) = (@(x:A). (T:bool)) [148]
              proof
                assume ~((i:num) <= (k:num)) [149];
                (!(i:num).
                     (k:num) + 2 < (i:num)
                     ==> (x:num->A) (i:num) = (@(x:A). (T:bool)))
                ==> (x:num->A) (i:num) = (@(x:A). (T:bool)) [150]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [ARITH_RULE
     (parse_term
        "~(i <= k) /\\ ~(i = k + 1) /\\ ~(i = k + 2)\n                              ==> k + 2 < i")]),8,7,6,5,4,3,126,125,141,145,149;
                (!(i:num).
                     (i:num) < (k:num) + 2
                     ==> (r:A->A->bool) ((x:num->A) (i:num))
                         ((x:num->A) ((i:num) + 1))) /\
                (!(i:num).
                     (k:num) + 2 < (i:num)
                     ==> (x:num->A) (i:num) = (@(x:A). (T:bool)))
                ==> (x:num->A) (i:num) = (@(x:A). (T:bool)) [151]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC CONJUNCT2)),8,7,6,5,4,3,126,125,141,145,149,150;
                (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
                ((k:num) + 2)
                (x:num->A)
                ==> (x:num->A) (i:num) = (@(x:A). (T:bool)) [152]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [path]),8,7,6,5,4,3,126,125,141,145,149,151;
                (x:num->A) (i:num) = (@(x:A). (T:bool)) [153]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "path r (k + 2) (x:num->A)")),8,7,6,5,4,3,127,126,125,141,145,149,152;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,3,127,126,125,141,145,149,153;
              (x:num->A) (i:num) =
              (if (i:num) <= (k:num)
               then (x:num->A) (i:num)
               else @(x:A). (T:bool)) [154]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),8,7,6,5,4,3,127,126,125,141,145,146,148;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,3,127,126,125,141,145,154;
            (x:num->A) (i:num) =
            (if (i:num) = (k:num) + 2
             then (x:num->A) 0
             else if (i:num) <= (k:num)
                  then (x:num->A) (i:num)
                  else @(x:A). (T:bool)) [155]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "i = k + 2")),8,7,6,5,4,3,127,126,125,141,142,144;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,3,127,126,125,141,155;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "i = k + 1")),8,7,6,5,4,3,127,126,125,129,140;
        !(x':num).
            (x:num->A) (x':num) =
            (if (x':num) = (k:num) + 1
             then @(z:A).
                      (r:A->A->bool) ((x:num->A) (k:num)) (z:A) /\
                      (r:A->A->bool) (z:A) ((x:num->A) 0)
             else if (x':num) = (k:num) + 2
                  then (x:num->A) 0
                  else if (x':num) <= (k:num)
                       then (x:num->A) (x':num)
                       else @(x:A). (T:bool)) [156]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "i:num")),8,7,6,5,4,3,127,126,125,128;
        (x:num->A) =
        (\(i:num).
             if (i:num) = (k:num) + 1
             then @(z:A).
                      (r:A->A->bool) ((x:num->A) (k:num)) (z:A) /\
                      (r:A->A->bool) (z:A) ((x:num->A) 0)
             else if (i:num) = (k:num) + 2
                  then (x:num->A) 0
                  else if (i:num) <= (k:num)
                       then (x:num->A) (i:num)
                       else @(x:A). (T:bool)) [157]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),8,7,6,5,4,3,127,126,125,156;
        (!(i:num).
             (i:num) < (k:num) + 2
             ==> (r:A->A->bool) ((x:num->A) (i:num))
                 ((x:num->A) ((i:num) + 1))) /\
        (!(i:num).
             (k:num) + 2 < (i:num)
             ==> (x:num->A) (i:num) = (@(x:A). (T:bool)))
        ==> (!(i:num).
                 (i:num) < (k:num)
                 ==> (r:A->A->bool) ((x:num->A) (i:num))
                     ((x:num->A) ((i:num) + 1))) [158]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [ARITH_RULE (parse_term "i < k ==> i < k + 2")]),8,7,6,5,4,3,126,125;
        (!(i:num).
             (i:num) < (k:num) + 2
             ==> (r:A->A->bool) ((x:num->A) (i:num))
                 ((x:num->A) ((i:num) + 1))) /\
        (!(i:num).
             (k:num) + 2 < (i:num)
             ==> (x:num->A) (i:num) = (@(x:A). (T:bool)))
        ==> (!(i:num).
                 (i:num) < (k:num)
                 ==> (r:A->A->bool) ((x:num->A) (i:num))
                     ((x:num->A) ((i:num) + 1))) /\
            (!(i:num).
                 (k:num) < (i:num)
                 ==> (if (i:num) <= (k:num)
                      then (x:num->A) (i:num)
                      else @(x:A). (T:bool)) =
                     (@(x:A). (T:bool))) [159]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [GSYM NOT_LT]),8,7,6,5,4,3,126,125,158;
        (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
        ((k:num) + 2)
        (x:num->A)
        ==> (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
            (k:num)
            (\(i:num).
                 if (i:num) <= (k:num)
                 then (x:num->A) (i:num)
                 else @(x:A). (T:bool)) [160]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [path; LT_IMP_LE; ARITH_RULE (parse_term "i < k ==> i + 1 <= k")]),8,7,6,5,4,3,126,125,159;
        (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool) (k:num)
        (\(i:num).
             if (i:num) <= (k:num)
             then (x:num->A) (i:num)
             else @(x:A). (T:bool)) [161]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "path r (k + 2) (x:num->A)")),8,7,6,5,4,3,127,126,125,160;
        (x:num->A) =
        (\(i:num).
             if (i:num) = (k:num) + 1
             then @(z:A).
                      (r:A->A->bool) ((x:num->A) (k:num)) (z:A) /\
                      (r:A->A->bool) (z:A) ((x:num->A) 0)
             else if (i:num) = (k:num) + 2
                  then (x:num->A) 0
                  else if (i:num) <= (k:num)
                       then (x:num->A) (i:num)
                       else @(x:A). (T:bool)) /\
        (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool) (k:num)
        (\(i:num).
             if (i:num) <= (k:num)
             then (x:num->A) (i:num)
             else @(x:A). (T:bool)) [162]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),8,7,6,5,4,3,127,126,125,157,161;
        (x:num->A) =
        (\(i:num).
             if (i:num) = (k:num) + 1
             then @(z:A).
                      (r:A->A->bool)
                      ((\(i:num).
                            if (i:num) <= (k:num)
                            then (x:num->A) (i:num)
                            else @(x:A). (T:bool))
                      (k:num))
                      (z:A) /\
                      (r:A->A->bool) (z:A)
                      ((\(i:num).
                            if (i:num) <= (k:num)
                            then (x:num->A) (i:num)
                            else @(x:A). (T:bool))
                      0)
             else if (i:num) = (k:num) + 2
                  then (\(i:num).
                            if (i:num) <= (k:num)
                            then (x:num->A) (i:num)
                            else @(x:A). (T:bool))
                       0
                  else (\(i:num).
                            if (i:num) <= (k:num)
                            then (x:num->A) (i:num)
                            else @(x:A). (T:bool))
                       (i:num)) /\
        (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool) (k:num)
        (\(i:num).
             if (i:num) <= (k:num)
             then (x:num->A) (i:num)
             else @(x:A). (T:bool)) /\
        ~((\(i:num).
               if (i:num) <= (k:num)
               then (x:num->A) (i:num)
               else @(x:A). (T:bool))
          (k:num) =
          (\(i:num).
               if (i:num) <= (k:num)
               then (x:num->A) (i:num)
               else @(x:A). (T:bool))
          0) [163]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LE_REFL; LE_0])),8,7,6,5,4,3,127,126,125,162;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\i. if i <= k then x(i):A else @x. T")),8,7,6,5,4,3,127,126,125,163;
      (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
      ((k:num) + 2)
      (x:num->A) /\
      ~((x:num->A) (k:num) = (x:num->A) 0) /\
      (x:num->A) ((k:num) + 2) = (x:num->A) 0
      ==> (?(x':num->A).
               (x:num->A) =
               (\(i:num).
                    if (i:num) = (k:num) + 1
                    then @(z:A).
                             (r:A->A->bool) ((x':num->A) (k:num)) (z:A) /\
                             (r:A->A->bool) (z:A) ((x':num->A) 0)
                    else if (i:num) = (k:num) + 2
                         then (x':num->A) 0
                         else (x':num->A) (i:num)) /\
               (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
               (k:num)
               (x':num->A) /\
               ~((x':num->A) (k:num) = (x':num->A) 0)) [164]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),8,7,6,5,4,3,124;
      !(y:num->A).
          ~((y:num->A) (k:num) = (y:num->A) 0)
          ==> (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
              (k:num)
              (y:num->A)
          ==> (x:num->A) =
              (\(i:num).
                   if (i:num) = (k:num) + 1
                   then @(z:A).
                            (r:A->A->bool) ((y:num->A) (k:num)) (z:A) /\
                            (r:A->A->bool) (z:A) ((y:num->A) 0)
                   else if (i:num) = (k:num) + 2
                        then (y:num->A) 0
                        else (y:num->A) (i:num))
          ==> (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
              ((k:num) + 2)
              (x:num->A) /\
              ~((x:num->A) (k:num) = (x:num->A) 0) /\
              (x:num->A) ((k:num) + 2) = (x:num->A) 0 [165]
      proof
        let y be num->A;
        assume ~((y:num->A) (k:num) = (y:num->A) 0) [166];
        assume (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
               (k:num)
               (y:num->A) [167];
        assume (x:num->A) =
               (\(i:num).
                    if (i:num) = (k:num) + 1
                    then @(z:A).
                             (r:A->A->bool) ((y:num->A) (k:num)) (z:A) /\
                             (r:A->A->bool) (z:A) ((y:num->A) 0)
                    else if (i:num) = (k:num) + 2
                         then (y:num->A) 0
                         else (y:num->A) (i:num)) [168];
        !(i:num).
            (i:num) < (k:num) + 2
            ==> (r:A->A->bool)
                (if (i:num) = (k:num) + 1
                 then @(z:A).
                          (r:A->A->bool) ((y:num->A) (k:num)) (z:A) /\
                          (r:A->A->bool) (z:A) ((y:num->A) 0)
                 else if (i:num) = (k:num) + 2
                      then (y:num->A) 0
                      else (y:num->A) (i:num))
                (if (i:num) + 1 = (k:num) + 1
                 then @(z:A).
                          (r:A->A->bool) ((y:num->A) (k:num)) (z:A) /\
                          (r:A->A->bool) (z:A) ((y:num->A) 0)
                 else if (i:num) + 1 = (k:num) + 2
                      then (y:num->A) 0
                      else (y:num->A) ((i:num) + 1)) [169]
        proof
          let i be num;
          (i:num) < (k:num) + 2
          ==> (r:A->A->bool)
              (if (i:num) = (k:num) + 1
               then @(z:A).
                        (r:A->A->bool) ((y:num->A) (k:num)) (z:A) /\
                        (r:A->A->bool) (z:A) ((y:num->A) 0)
               else if (i:num) = (k:num) + 2
                    then (y:num->A) 0
                    else (y:num->A) (i:num))
              (if (i:num) + 1 = (k:num) + 1
               then @(z:A).
                        (r:A->A->bool) ((y:num->A) (k:num)) (z:A) /\
                        (r:A->A->bool) (z:A) ((y:num->A) 0)
               else if (i:num) + 1 = (k:num) + 2
                    then (y:num->A) 0
                    else (y:num->A) ((i:num) + 1)) [170]
          proof
            assume (i:num) < (k:num) + 2 [171];
            (i:num) = (k:num) + 1
            ==> (r:A->A->bool)
                (if (i:num) = (k:num) + 1
                 then @(z:A).
                          (r:A->A->bool) ((y:num->A) (k:num)) (z:A) /\
                          (r:A->A->bool) (z:A) ((y:num->A) 0)
                 else if (i:num) = (k:num) + 2
                      then (y:num->A) 0
                      else (y:num->A) (i:num))
                (if (i:num) + 1 = (k:num) + 1
                 then @(z:A).
                          (r:A->A->bool) ((y:num->A) (k:num)) (z:A) /\
                          (r:A->A->bool) (z:A) ((y:num->A) 0)
                 else if (i:num) = (k:num) + 1
                      then (y:num->A) 0
                      else (y:num->A) ((i:num) + 1)) [172]
            proof
              assume (i:num) = (k:num) + 1 [173];
              (r:A->A->bool)
              (@(z:A).
                   (r:A->A->bool) ((y:num->A) (k:num)) (z:A) /\
                   (r:A->A->bool) (z:A) ((y:num->A) 0))
              ((y:num->A) 0) [174]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),8,7,6,5,4,3,168,167,166,171,173;
              (r:A->A->bool)
              (@(z:A).
                   (r:A->A->bool) ((y:num->A) (k:num)) (z:A) /\
                   (r:A->A->bool) (z:A) ((y:num->A) 0))
              (if ((k:num) + 1) + 1 = (k:num) + 1
               then @(z:A).
                        (r:A->A->bool) ((y:num->A) (k:num)) (z:A) /\
                        (r:A->A->bool) (z:A) ((y:num->A) 0)
               else (y:num->A) 0) [175]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "(k + 1) + 1 = k + 1 <=> F")]),8,7,6,5,4,3,168,167,166,171,173,174;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,3,168,167,166,171,173,175;
            ~((i:num) = (k:num) + 1)
            ==> (r:A->A->bool)
                (if (i:num) = (k:num) + 1
                 then @(z:A).
                          (r:A->A->bool) ((y:num->A) (k:num)) (z:A) /\
                          (r:A->A->bool) (z:A) ((y:num->A) 0)
                 else if (i:num) = (k:num) + 2
                      then (y:num->A) 0
                      else (y:num->A) (i:num))
                (if (i:num) + 1 = (k:num) + 1
                 then @(z:A).
                          (r:A->A->bool) ((y:num->A) (k:num)) (z:A) /\
                          (r:A->A->bool) (z:A) ((y:num->A) 0)
                 else if (i:num) = (k:num) + 1
                      then (y:num->A) 0
                      else (y:num->A) ((i:num) + 1)) [176]
            proof
              assume ~((i:num) = (k:num) + 1) [177];
              (i:num) = (k:num)
              ==> (r:A->A->bool) ((y:num->A) (i:num))
                  (@(z:A).
                       (r:A->A->bool) ((y:num->A) (k:num)) (z:A) /\
                       (r:A->A->bool) (z:A) ((y:num->A) 0)) [178]
              proof
                assume (i:num) = (k:num) [179];
                (r:A->A->bool) ((y:num->A) (k:num))
                (@(z:A).
                     (r:A->A->bool) ((y:num->A) (k:num)) (z:A) /\
                     (r:A->A->bool) (z:A) ((y:num->A) 0)) [180]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),8,7,6,5,4,3,168,167,166,171,177,179;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),8,7,6,5,4,3,168,167,166,171,177,179,180;
              ~((i:num) = (k:num))
              ==> (r:A->A->bool) ((y:num->A) (i:num))
                  ((y:num->A) ((i:num) + 1)) [181]
              proof
                assume ~((i:num) = (k:num)) [182];
                (i:num) < (k:num) + 2
                ==> ~((i:num) = (k:num) + 1)
                ==> ~((i:num) = (k:num))
                ==> (i:num) < (k:num) [183]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),8,7,6,5,4,3,168,166;
                (i:num) < (k:num) [184] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "~(i:num = k)";
  parse_term "~(i = k + 1)";
  parse_term "i < k + 2"]),8,7,6,5,4,3,168,166,171,177,182,183;
                (!(i:num).
                     (i:num) < (k:num)
                     ==> (r:A->A->bool) ((y:num->A) (i:num))
                         ((y:num->A) ((i:num) + 1))) /\
                (!(i:num).
                     (k:num) < (i:num)
                     ==> (y:num->A) (i:num) = (@(x:A). (T:bool)))
                ==> (r:A->A->bool) ((y:num->A) (i:num))
                    ((y:num->A) ((i:num) + 1)) [185]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MATCH_MP_TAC CONJUNCT1)),8,7,6,5,4,3,168,166,171,177,182,184;
                (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
                (k:num)
                (y:num->A)
                ==> (r:A->A->bool) ((y:num->A) (i:num))
                    ((y:num->A) ((i:num) + 1)) [186]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [path]),8,7,6,5,4,3,168,166,171,177,182,185;
                (r:A->A->bool) ((y:num->A) (i:num))
                ((y:num->A) ((i:num) + 1)) [187]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "path r k (y:num->A)")),8,7,6,5,4,3,168,167,166,171,177,182,186;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),8,7,6,5,4,3,168,167,166,171,177,182,187;
              (r:A->A->bool) ((y:num->A) (i:num))
              (if (i:num) = (k:num)
               then @(z:A).
                        (r:A->A->bool) ((y:num->A) (k:num)) (z:A) /\
                        (r:A->A->bool) (z:A) ((y:num->A) 0)
               else (y:num->A) ((i:num) + 1)) [188]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),8,7,6,5,4,3,168,167,166,171,177,178,181;
              (r:A->A->bool) ((y:num->A) (i:num))
              (if (i:num) + 1 = (k:num) + 1
               then @(z:A).
                        (r:A->A->bool) ((y:num->A) (k:num)) (z:A) /\
                        (r:A->A->bool) (z:A) ((y:num->A) 0)
               else (y:num->A) ((i:num) + 1)) [189]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EQ_ADD_RCANCEL]),8,7,6,5,4,3,168,167,166,171,177,188;
              (r:A->A->bool)
              (if (i:num) = (k:num) + 2
               then (y:num->A) 0
               else (y:num->A) (i:num))
              (if (i:num) + 1 = (k:num) + 1
               then @(z:A).
                        (r:A->A->bool) ((y:num->A) (k:num)) (z:A) /\
                        (r:A->A->bool) (z:A) ((y:num->A) 0)
               else (y:num->A) ((i:num) + 1)) [190]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "i < k + 2 ==> ~(i = k + 2)")]),8,7,6,5,4,3,168,167,166,171,177,189;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,3,168,167,166,171,177,190;
            (r:A->A->bool)
            (if (i:num) = (k:num) + 1
             then @(z:A).
                      (r:A->A->bool) ((y:num->A) (k:num)) (z:A) /\
                      (r:A->A->bool) (z:A) ((y:num->A) 0)
             else if (i:num) = (k:num) + 2
                  then (y:num->A) 0
                  else (y:num->A) (i:num))
            (if (i:num) + 1 = (k:num) + 1
             then @(z:A).
                      (r:A->A->bool) ((y:num->A) (k:num)) (z:A) /\
                      (r:A->A->bool) (z:A) ((y:num->A) 0)
             else if (i:num) = (k:num) + 1
                  then (y:num->A) 0
                  else (y:num->A) ((i:num) + 1)) [191]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "i = k + 1")),8,7,6,5,4,3,168,167,166,171,172,176;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "i + 1 = k + 2 <=> i = k + 1")]),8,7,6,5,4,3,168,167,166,171,191;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),8,7,6,5,4,3,168,167,166,170;
        !(i:num).
            (k:num) + 2 < (i:num)
            ==> (if (i:num) = (k:num) + 1
                 then @(z:A).
                          (r:A->A->bool) ((y:num->A) (k:num)) (z:A) /\
                          (r:A->A->bool) (z:A) ((y:num->A) 0)
                 else if (i:num) = (k:num) + 2
                      then (y:num->A) 0
                      else (y:num->A) (i:num)) =
                (@(x:A). (T:bool)) [192]
        proof
          let i be num;
          (k:num) + 2 < (i:num)
          ==> (if (i:num) = (k:num) + 1
               then @(z:A).
                        (r:A->A->bool) ((y:num->A) (k:num)) (z:A) /\
                        (r:A->A->bool) (z:A) ((y:num->A) 0)
               else if (i:num) = (k:num) + 2
                    then (y:num->A) 0
                    else (y:num->A) (i:num)) =
              (@(x:A). (T:bool)) [193]
          proof
            assume (k:num) + 2 < (i:num) [194];
            (y:num->A) (i:num) = (@(x:A). (T:bool)) [195]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [path; ARITH_RULE (parse_term "k + 2 < i ==> k < i")]),8,7,6,5,4,3,168,167,166,194;
            (if (i:num) = (k:num) + 1
             then @(z:A).
                      (r:A->A->bool) ((y:num->A) (k:num)) (z:A) /\
                      (r:A->A->bool) (z:A) ((y:num->A) 0)
             else if (i:num) = (k:num) + 2
                  then (y:num->A) 0
                  else (y:num->A) (i:num)) =
            (@(x:A). (T:bool)) [196]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [ARITH_RULE (parse_term "k + 2 < i ==> ~(i = k + 1) /\\ ~(i = k + 2)")]),8,7,6,5,4,3,168,167,166,194,195;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),8,7,6,5,4,3,168,167,166,194,196;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),8,7,6,5,4,3,168,167,166,193;
        (!(i:num).
             (i:num) < (k:num) + 2
             ==> (r:A->A->bool)
                 (if (i:num) = (k:num) + 1
                  then @(z:A).
                           (r:A->A->bool) ((y:num->A) (k:num)) (z:A) /\
                           (r:A->A->bool) (z:A) ((y:num->A) 0)
                  else if (i:num) = (k:num) + 2
                       then (y:num->A) 0
                       else (y:num->A) (i:num))
                 (if (i:num) + 1 = (k:num) + 1
                  then @(z:A).
                           (r:A->A->bool) ((y:num->A) (k:num)) (z:A) /\
                           (r:A->A->bool) (z:A) ((y:num->A) 0)
                  else if (i:num) + 1 = (k:num) + 2
                       then (y:num->A) 0
                       else (y:num->A) ((i:num) + 1))) /\
        (!(i:num).
             (k:num) + 2 < (i:num)
             ==> (if (i:num) = (k:num) + 1
                  then @(z:A).
                           (r:A->A->bool) ((y:num->A) (k:num)) (z:A) /\
                           (r:A->A->bool) (z:A) ((y:num->A) 0)
                  else if (i:num) = (k:num) + 2
                       then (y:num->A) 0
                       else (y:num->A) (i:num)) =
                 (@(x:A). (T:bool))) [197]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),8,7,6,5,4,3,168,167,166,169,192;
        (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
        ((k:num) + 2)
        (\(i:num).
             if (i:num) = (k:num) + 1
             then @(z:A).
                      (r:A->A->bool) ((y:num->A) (k:num)) (z:A) /\
                      (r:A->A->bool) (z:A) ((y:num->A) 0)
             else if (i:num) = (k:num) + 2
                  then (y:num->A) 0
                  else (y:num->A) (i:num)) [198]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [path]),8,7,6,5,4,3,168,167,166,197;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [ARITH_RULE
     (parse_term
        "~(k + 2 = k + 1) /\\ ~(0 = k + 1) /\\ ~(0 = k + 2) /\\ ~(k = k + 1) /\\\n    ~(k = k + 2)")]),8,7,6,5,4,3,168,167,166,198;
      (?(x':num->A).
           (x:num->A) =
           (\(i:num).
                if (i:num) = (k:num) + 1
                then @(z:A).
                         (r:A->A->bool) ((x':num->A) (k:num)) (z:A) /\
                         (r:A->A->bool) (z:A) ((x':num->A) 0)
                else if (i:num) = (k:num) + 2
                     then (x':num->A) 0
                     else (x':num->A) (i:num)) /\
           (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
           (k:num)
           (x':num->A) /\
           ~((x':num->A) (k:num) = (x':num->A) 0))
      ==> (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
          ((k:num) + 2)
          (x:num->A) /\
          ~((x:num->A) (k:num) = (x:num->A) 0) /\
          (x:num->A) ((k:num) + 2) = (x:num->A) 0 [199]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "y:num->A") STRIP_ASSUME_TAC)),8,7,6,5,4,3,165;
      ((path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
       ((k:num) + 2)
       (x:num->A) /\
       ~((x:num->A) (k:num) = (x:num->A) 0) /\
       (x:num->A) ((k:num) + 2) = (x:num->A) 0) =
      (?(x':num->A).
           (x:num->A) =
           (\(i:num).
                if (i:num) = (k:num) + 1
                then @(z:A).
                         (r:A->A->bool) ((x':num->A) (k:num)) (z:A) /\
                         (r:A->A->bool) (z:A) ((x':num->A) 0)
                else if (i:num) = (k:num) + 2
                     then (x':num->A) 0
                     else (x':num->A) (i:num)) /\
           (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
           (k:num)
           (x':num->A) /\
           ~((x':num->A) (k:num) = (x':num->A) 0)) [200]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (EQ_TAC),8,7,6,5,4,3,164,199;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),8,7,6,5,4,3,200;
    {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                  (r:A->A->bool)
                  ((k:num) + 2)
                  (x:num->A) /\
                  ~((x:num->A) (k:num) = (x:num->A) 0) /\
                  (x:num->A) ((k:num) + 2) = (x:num->A) 0} =
    (IMAGE:((num->A)->num->A)->((num->A)->bool)->(num->A)->bool)
    (\(x:num->A) (i:num).
         if (i:num) = (k:num) + 1
         then @(z:A).
                  (r:A->A->bool) ((x:num->A) (k:num)) (z:A) /\
                  (r:A->A->bool) (z:A) ((x:num->A) 0)
         else if (i:num) = (k:num) + 2
              then (x:num->A) 0
              else (x:num->A) (i:num))
    {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                  (r:A->A->bool)
                  (k:num)
                  (x:num->A) /\
                  ~((x:num->A) (k:num) = (x:num->A) 0)} [201]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_IMAGE; IN_ELIM_THM]),8,7,6,5,4,3,123;
    (((!) :((num->A)->bool)->bool)
     (\(x :num->A).
      (((!) :((num->A)->bool)->bool)
       (\(y :num->A).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((IN) :(num->A)->((num->A)->bool)->bool) (x :num->A))
             ((GSPEC :((num->A)->bool)->(num->A)->bool)
              (\(v :num->A).
               (((?) :((num->A)->bool)->bool)
                (\(x :num->A).
                 ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                    (v :num->A))
                   ((((/\) :bool->bool->bool)
                     ((((path :(A->A->bool)->num->(num->A)->bool)
                        (r :A->A->bool)) (k :num)) (x :num->A)))
                    (((~) :bool->bool)
                     ((((=) :A->A->bool) ((x :num->A) (k :num)))
                      ((x :num->A) ((NUMERAL :num->num) (_0 :num)))))))
                  (x :num->A))))))))
           ((((/\) :bool->bool->bool)
             ((((IN) :(num->A)->((num->A)->bool)->bool) (y :num->A))
              ((GSPEC :((num->A)->bool)->(num->A)->bool)
               (\(v :num->A).
                (((?) :((num->A)->bool)->bool)
                 (\(x :num->A).
                  ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                     (v :num->A))
                    ((((/\) :bool->bool->bool)
                      ((((path :(A->A->bool)->num->(num->A)->bool)
                         (r :A->A->bool)) (k :num)) (x :num->A)))
                     (((~) :bool->bool)
                      ((((=) :A->A->bool) ((x :num->A) (k :num)))
                       ((x :num->A) ((NUMERAL :num->num) (_0 :num)))))))
                   (x :num->A))))))))
            ((((=) :(num->A)->(num->A)->bool)
              ((\(x :num->A).
                (\(i :num).
                 ((((COND :bool->A->A->A)
                    ((((=) :num->num->bool) (i :num))
                     ((((+) :num->num->num) (k :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   (((@) :(A->bool)->A)
                    (\(z :A).
                     ((((/\) :bool->bool->bool)
                       (((r :A->A->bool) ((x :num->A) (k :num)))
                        (z :A)))
                      (((r :A->A->bool) (z :A))
                       ((x :num->A) ((NUMERAL :num->num) (_0 :num))))))))
                  ((((COND :bool->A->A->A)
                     ((((=) :num->num->bool) (i :num))
                      ((((+) :num->num->num) (k :num))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                    ((x :num->A) ((NUMERAL :num->num) (_0 :num))))
                   ((x :num->A) (i :num)))))) (x :num->A)))
             ((\(x :num->A).
               (\(i :num).
                ((((COND :bool->A->A->A)
                   ((((=) :num->num->bool) (i :num))
                    ((((+) :num->num->num) (k :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((@) :(A->bool)->A)
                   (\(z :A).
                    ((((/\) :bool->bool->bool)
                      (((r :A->A->bool) ((x :num->A) (k :num))) (z :A)))
                     (((r :A->A->bool) (z :A))
                      ((x :num->A) ((NUMERAL :num->num) (_0 :num))))))))
                 ((((COND :bool->A->A->A)
                    ((((=) :num->num->bool) (i :num))
                     ((((+) :num->num->num) (k :num))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                   ((x :num->A) ((NUMERAL :num->num) (_0 :num))))
                  ((x :num->A) (i :num)))))) (y :num->A))))))
         ((((=) :(num->A)->(num->A)->bool) (x :num->A)) (y :num->A))))))) [202]
    proof
      let x y be num->A;
      (\(i:num).
           if (i:num) = (k:num) + 1
           then @(z:A).
                    (r:A->A->bool) ((x:num->A) (k:num)) (z:A) /\
                    (r:A->A->bool) (z:A) ((x:num->A) 0)
           else if (i:num) = (k:num) + 2
                then (x:num->A) 0
                else (x:num->A) (i:num)) =
      (\(i:num).
           if (i:num) = (k:num) + 1
           then @(z:A).
                    (r:A->A->bool) ((y:num->A) (k:num)) (z:A) /\
                    (r:A->A->bool) (z:A) ((y:num->A) 0)
           else if (i:num) = (k:num) + 2
                then (y:num->A) 0
                else (y:num->A) (i:num))
      ==> ~((y:num->A) (k:num) = (y:num->A) 0)
      ==> (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
          (k:num)
          (y:num->A)
      ==> ~((x:num->A) (k:num) = (x:num->A) 0)
      ==> (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
          (k:num)
          (x:num->A)
      ==> (x:num->A) = (y:num->A) [203]
      proof
        assume (\(i:num).
                    if (i:num) = (k:num) + 1
                    then @(z:A).
                             (r:A->A->bool) ((x:num->A) (k:num)) (z:A) /\
                             (r:A->A->bool) (z:A) ((x:num->A) 0)
                    else if (i:num) = (k:num) + 2
                         then (x:num->A) 0
                         else (x:num->A) (i:num)) =
               (\(i:num).
                    if (i:num) = (k:num) + 1
                    then @(z:A).
                             (r:A->A->bool) ((y:num->A) (k:num)) (z:A) /\
                             (r:A->A->bool) (z:A) ((y:num->A) 0)
                    else if (i:num) = (k:num) + 2
                         then (y:num->A) 0
                         else (y:num->A) (i:num)) [204];
        assume ~((y:num->A) (k:num) = (y:num->A) 0) [205];
        assume (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
               (k:num)
               (y:num->A) [206];
        assume ~((x:num->A) (k:num) = (x:num->A) 0) [207];
        assume (path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
               (k:num)
               (x:num->A) [208];
        !(i:num). (x:num->A) (i:num) = (y:num->A) (i:num) [209]
        proof
          let i be num;
          (k:num) < (i:num) ==> (x:num->A) (i:num) = (y:num->A) (i:num) [210]
          proof
            assume (k:num) < (i:num) [211];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [path]),8,7,6,5,4,3,208,207,206,205,204,211;
          ~((k:num) < (i:num))
          ==> (x:num->A) (i:num) = (y:num->A) (i:num) [212]
          proof
            assume ~((k:num) < (i:num)) [213];
            (\(i:num).
                 if (i:num) = (k:num) + 1
                 then @(z:A).
                          (r:A->A->bool) ((x:num->A) (k:num)) (z:A) /\
                          (r:A->A->bool) (z:A) ((x:num->A) 0)
                 else if (i:num) = (k:num) + 2
                      then (x:num->A) 0
                      else (x:num->A) (i:num))
            (i:num) =
            (\(i:num).
                 if (i:num) = (k:num) + 1
                 then @(z:A).
                          (r:A->A->bool) ((y:num->A) (k:num)) (z:A) /\
                          (r:A->A->bool) (z:A) ((y:num->A) 0)
                 else if (i:num) = (k:num) + 2
                      then (y:num->A) 0
                      else (y:num->A) (i:num))
            (i:num)
            ==> (x:num->A) (i:num) = (y:num->A) (i:num) [214]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ARITH_RULE (parse_term "k < k + 1 /\\ k < k + 2")])),8,7,6,5,4,3,208,207,206,205,213;
            (!(x':num).
                 (\(i:num).
                      if (i:num) = (k:num) + 1
                      then @(z:A).
                               (r:A->A->bool) ((x:num->A) (k:num))
                               (z:A) /\
                               (r:A->A->bool) (z:A) ((x:num->A) 0)
                      else if (i:num) = (k:num) + 2
                           then (x:num->A) 0
                           else (x:num->A) (i:num))
                 (x':num) =
                 (\(i:num).
                      if (i:num) = (k:num) + 1
                      then @(z:A).
                               (r:A->A->bool) ((y:num->A) (k:num))
                               (z:A) /\
                               (r:A->A->bool) (z:A) ((y:num->A) 0)
                      else if (i:num) = (k:num) + 2
                           then (y:num->A) 0
                           else (y:num->A) (i:num))
                 (x':num))
            ==> (x:num->A) (i:num) = (y:num->A) (i:num) [215]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "i:num"))))),8,7,6,5,4,3,208,207,206,205,213,214;
            (x:num->A) (i:num) = (y:num->A) (i:num) [216]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [FUN_EQ_THM]))),8,7,6,5,4,3,208,207,206,205,204,213,215;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),8,7,6,5,4,3,208,207,206,205,204,213,216;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "k:num < i")),8,7,6,5,4,3,208,207,206,205,204,210,212;
        !(x':num). (x:num->A) (x':num) = (y:num->A) (x':num) [217]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "i:num")),8,7,6,5,4,3,208,207,206,205,204,209;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),8,7,6,5,4,3,208,207,206,205,204,217;
      ((path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool) (k:num)
       (x:num->A) /\
       ~((x:num->A) (k:num) = (x:num->A) 0)) /\
      ((path:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool) (k:num)
       (y:num->A) /\
       ~((y:num->A) (k:num) = (y:num->A) 0)) /\
      (\(i:num).
           if (i:num) = (k:num) + 1
           then @(z:A).
                    (r:A->A->bool) ((x:num->A) (k:num)) (z:A) /\
                    (r:A->A->bool) (z:A) ((x:num->A) 0)
           else if (i:num) = (k:num) + 2
                then (x:num->A) 0
                else (x:num->A) (i:num)) =
      (\(i:num).
           if (i:num) = (k:num) + 1
           then @(z:A).
                    (r:A->A->bool) ((y:num->A) (k:num)) (z:A) /\
                    (r:A->A->bool) (z:A) ((y:num->A) 0)
           else if (i:num) = (k:num) + 2
                then (y:num->A) 0
                else (y:num->A) (i:num))
      ==> (x:num->A) = (y:num->A) [218]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),8,7,6,5,4,3,203;
    qed
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM])),8,7,6,5,4,3,218;
    (FINITE:((num->A)->bool)->bool)
    {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                  (r:A->A->bool)
                  (k:num)
                  (x:num->A)} [219]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [HAS_SIZE; FINITE_PATHS]),8,7,6,5,4,3;
    {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                  (r:A->A->bool)
                  (k:num)
                  (x:num->A) /\
                  ~((x:num->A) (k:num) = (x:num->A) 0)} SUBSET
    {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                  (r:A->A->bool)
                  (k:num)
                  (x:num->A)} [220]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (SET_TAC []),8,7,6,5,4,3;
    ((((/\) :bool->bool->bool)
      ((FINITE :((num->A)->bool)->bool)
       ((GSPEC :((num->A)->bool)->(num->A)->bool)
        (\(v :num->A).
         (((?) :((num->A)->bool)->bool)
          (\(x :num->A).
           ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
             ((((path :(A->A->bool)->num->(num->A)->bool)
                (r :A->A->bool)) (k :num)) (x :num->A))) (x :num->A))))))))
     ((((SUBSET) :((num->A)->bool)->((num->A)->bool)->bool)
       ((GSPEC :((num->A)->bool)->(num->A)->bool)
        (\(v :num->A).
         (((?) :((num->A)->bool)->bool)
          (\(x :num->A).
           ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
             ((((/\) :bool->bool->bool)
               ((((path :(A->A->bool)->num->(num->A)->bool)
                  (r :A->A->bool)) (k :num)) (x :num->A)))
              (((~) :bool->bool)
               ((((=) :A->A->bool) ((x :num->A) (k :num)))
                ((x :num->A) ((NUMERAL :num->num) (_0 :num)))))))
            (x :num->A)))))))
      ((GSPEC :((num->A)->bool)->(num->A)->bool)
       (\(v :num->A).
        (((?) :((num->A)->bool)->bool)
         (\(x :num->A).
          ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
            ((((path :(A->A->bool)->num->(num->A)->bool)
               (r :A->A->bool)) (k :num)) (x :num->A))) (x :num->A)))))))) [221]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),8,7,6,5,4,3,219,220;
    ?(t:(num->A)->bool).
        (FINITE:((num->A)->bool)->bool) (t:(num->A)->bool) /\
        {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                      (r:A->A->bool)
                      (k:num)
                      (x:num->A) /\
                      ~((x:num->A) (k:num) = (x:num->A) 0)} SUBSET
        (t:(num->A)->bool) [222]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "{x:num->A | path r k x}")),8,7,6,5,4,3,221;
    (FINITE:((num->A)->bool)->bool)
    {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                  (r:A->A->bool)
                  (k:num)
                  (x:num->A) /\
                  ~((x:num->A) (k:num) = (x:num->A) 0)} [223]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),8,7,6,5,4,3,222;
    ((((HAS_SIZE) :((num->A)->bool)->num->bool)
      ((GSPEC :((num->A)->bool)->(num->A)->bool)
       (\(v :num->A).
        (((?) :((num->A)->bool)->bool)
         (\(x :num->A).
          ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
            ((((/\) :bool->bool->bool)
              ((((path :(A->A->bool)->num->(num->A)->bool)
                 (r :A->A->bool)) (k :num)) (x :num->A)))
             (((~) :bool->bool)
              ((((=) :A->A->bool) ((x :num->A) (k :num)))
               ((x :num->A) ((NUMERAL :num->num) (_0 :num)))))))
           (x :num->A)))))))
     ((CARD :((num->A)->bool)->num)
      ((GSPEC :((num->A)->bool)->(num->A)->bool)
       (\(v :num->A).
        (((?) :((num->A)->bool)->bool)
         (\(x :num->A).
          ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
            ((((/\) :bool->bool->bool)
              ((((path :(A->A->bool)->num->(num->A)->bool)
                 (r :A->A->bool)) (k :num)) (x :num->A)))
             (((~) :bool->bool)
              ((((=) :A->A->bool) ((x :num->A) (k :num)))
               ((x :num->A) ((NUMERAL :num->num) (_0 :num)))))))
           (x :num->A)))))))) [224]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HAS_SIZE]),8,7,6,5,4,3,223;
    ((((/\) :bool->bool->bool)
      (((!) :((num->A)->bool)->bool)
       (\(x :num->A).
        (((!) :((num->A)->bool)->bool)
         (\(y :num->A).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((IN) :(num->A)->((num->A)->bool)->bool) (x :num->A))
               ((GSPEC :((num->A)->bool)->(num->A)->bool)
                (\(v :num->A).
                 (((?) :((num->A)->bool)->bool)
                  (\(x :num->A).
                   ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                      (v :num->A))
                     ((((/\) :bool->bool->bool)
                       ((((path :(A->A->bool)->num->(num->A)->bool)
                          (r :A->A->bool)) (k :num)) (x :num->A)))
                      (((~) :bool->bool)
                       ((((=) :A->A->bool) ((x :num->A) (k :num)))
                        ((x :num->A) ((NUMERAL :num->num) (_0 :num)))))))
                    (x :num->A))))))))
             ((((/\) :bool->bool->bool)
               ((((IN) :(num->A)->((num->A)->bool)->bool) (y :num->A))
                ((GSPEC :((num->A)->bool)->(num->A)->bool)
                 (\(v :num->A).
                  (((?) :((num->A)->bool)->bool)
                   (\(x :num->A).
                    ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                       (v :num->A))
                      ((((/\) :bool->bool->bool)
                        ((((path :(A->A->bool)->num->(num->A)->bool)
                           (r :A->A->bool)) (k :num)) (x :num->A)))
                       (((~) :bool->bool)
                        ((((=) :A->A->bool) ((x :num->A) (k :num)))
                         ((x :num->A) ((NUMERAL :num->num) (_0 :num)))))))
                     (x :num->A))))))))
              ((((=) :(num->A)->(num->A)->bool)
                ((\(x :num->A).
                  (\(i :num).
                   ((((COND :bool->A->A->A)
                      ((((=) :num->num->bool) (i :num))
                       ((((+) :num->num->num) (k :num))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))))
                     (((@) :(A->bool)->A)
                      (\(z :A).
                       ((((/\) :bool->bool->bool)
                         (((r :A->A->bool) ((x :num->A) (k :num)))
                          (z :A)))
                        (((r :A->A->bool) (z :A))
                         ((x :num->A) ((NUMERAL :num->num) (_0 :num))))))))
                    ((((COND :bool->A->A->A)
                       ((((=) :num->num->bool) (i :num))
                        ((((+) :num->num->num) (k :num))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num) (_0 :num)))))))
                      ((x :num->A) ((NUMERAL :num->num) (_0 :num))))
                     ((x :num->A) (i :num)))))) (x :num->A)))
               ((\(x :num->A).
                 (\(i :num).
                  ((((COND :bool->A->A->A)
                     ((((=) :num->num->bool) (i :num))
                      ((((+) :num->num->num) (k :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))
                    (((@) :(A->bool)->A)
                     (\(z :A).
                      ((((/\) :bool->bool->bool)
                        (((r :A->A->bool) ((x :num->A) (k :num)))
                         (z :A)))
                       (((r :A->A->bool) (z :A))
                        ((x :num->A) ((NUMERAL :num->num) (_0 :num))))))))
                   ((((COND :bool->A->A->A)
                      ((((=) :num->num->bool) (i :num))
                       ((((+) :num->num->num) (k :num))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num)))))))
                     ((x :num->A) ((NUMERAL :num->num) (_0 :num))))
                    ((x :num->A) (i :num)))))) (y :num->A))))))
           ((((=) :(num->A)->(num->A)->bool) (x :num->A)) (y :num->A))))))))
     ((((HAS_SIZE) :((num->A)->bool)->num->bool)
       ((GSPEC :((num->A)->bool)->(num->A)->bool)
        (\(v :num->A).
         (((?) :((num->A)->bool)->bool)
          (\(x :num->A).
           ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
             ((((/\) :bool->bool->bool)
               ((((path :(A->A->bool)->num->(num->A)->bool)
                  (r :A->A->bool)) (k :num)) (x :num->A)))
              (((~) :bool->bool)
               ((((=) :A->A->bool) ((x :num->A) (k :num)))
                ((x :num->A) ((NUMERAL :num->num) (_0 :num)))))))
            (x :num->A)))))))
      ((CARD :((num->A)->bool)->num)
       ((GSPEC :((num->A)->bool)->(num->A)->bool)
        (\(v :num->A).
         (((?) :((num->A)->bool)->bool)
          (\(x :num->A).
           ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
             ((((/\) :bool->bool->bool)
               ((((path :(A->A->bool)->num->(num->A)->bool)
                  (r :A->A->bool)) (k :num)) (x :num->A)))
              (((~) :bool->bool)
               ((((=) :A->A->bool) ((x :num->A) (k :num)))
                ((x :num->A) ((NUMERAL :num->num) (_0 :num)))))))
            (x :num->A))))))))) [225]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC)),8,7,6,5,4,3,202,224;
    ((((HAS_SIZE) :((num->A)->bool)->num->bool)
      (((IMAGE :((num->A)->num->A)->((num->A)->bool)->(num->A)->bool)
        (\(x :num->A).
         (\(i :num).
          ((((COND :bool->A->A->A)
             ((((=) :num->num->bool) (i :num))
              ((((+) :num->num->num) (k :num))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            (((@) :(A->bool)->A)
             (\(z :A).
              ((((/\) :bool->bool->bool)
                (((r :A->A->bool) ((x :num->A) (k :num))) (z :A)))
               (((r :A->A->bool) (z :A))
                ((x :num->A) ((NUMERAL :num->num) (_0 :num))))))))
           ((((COND :bool->A->A->A)
              ((((=) :num->num->bool) (i :num))
               ((((+) :num->num->num) (k :num))
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
             ((x :num->A) ((NUMERAL :num->num) (_0 :num))))
            ((x :num->A) (i :num)))))))
       ((GSPEC :((num->A)->bool)->(num->A)->bool)
        (\(v :num->A).
         (((?) :((num->A)->bool)->bool)
          (\(x :num->A).
           ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
             ((((/\) :bool->bool->bool)
               ((((path :(A->A->bool)->num->(num->A)->bool)
                  (r :A->A->bool)) (k :num)) (x :num->A)))
              (((~) :bool->bool)
               ((((=) :A->A->bool) ((x :num->A) (k :num)))
                ((x :num->A) ((NUMERAL :num->num) (_0 :num)))))))
            (x :num->A))))))))
     ((CARD :((num->A)->bool)->num)
      ((GSPEC :((num->A)->bool)->(num->A)->bool)
       (\(v :num->A).
        (((?) :((num->A)->bool)->bool)
         (\(x :num->A).
          ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
            ((((/\) :bool->bool->bool)
              ((((path :(A->A->bool)->num->(num->A)->bool)
                 (r :A->A->bool)) (k :num)) (x :num->A)))
             (((~) :bool->bool)
              ((((=) :A->A->bool) ((x :num->A) (k :num)))
               ((x :num->A) ((NUMERAL :num->num) (_0 :num)))))))
           (x :num->A)))))))) [226]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HAS_SIZE_IMAGE_INJ),8,7,6,5,4,3,225;
    {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                  (r:A->A->bool)
                  ((k:num) + 2)
                  (x:num->A) /\
                  ~((x:num->A) (k:num) = (x:num->A) 0) /\
                  (x:num->A) ((k:num) + 2) = (x:num->A) 0} HAS_SIZE
    (CARD:((num->A)->bool)->num)
    {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                  (r:A->A->bool)
                  (k:num)
                  (x:num->A) /\
                  ~((x:num->A) (k:num) = (x:num->A) 0)} [227] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "{x:num->A | path r (k + 2) x /\\ ~(x k = x 0) /\\ x (k + 2) = x 0} =\n    IMAGE (\\x i. if i = k + 1 then @z. r (x k) z /\\ r z (x 0)\n               else if i = k + 2 then x(0)\n               else x(i))\n        {x | path r k x /\\ ~(x(k) = x(0))}")
  SUBST1_TAC),8,7,6,5,4,3,201,226;
    {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                  (r:A->A->bool)
                  ((k:num) + 2)
                  (x:num->A) /\
                  (x:num->A) (k:num) = (x:num->A) 0 /\
                  (x:num->A) ((k:num) + 2) = (x:num->A) 0} HAS_SIZE
    (m:num) *
    (CARD:((num->A)->bool)->num)
    {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                  (r:A->A->bool)
                  (k:num)
                  (x:num->A) /\
                  (x:num->A) (k:num) = (x:num->A) 0} /\
    {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                  (r:A->A->bool)
                  ((k:num) + 2)
                  (x:num->A) /\
                  ~((x:num->A) (k:num) = (x:num->A) 0) /\
                  (x:num->A) ((k:num) + 2) = (x:num->A) 0} HAS_SIZE
    (CARD:((num->A)->bool)->num)
    {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                  (r:A->A->bool)
                  (k:num)
                  (x:num->A) /\
                  ~((x:num->A) (k:num) = (x:num->A) 0)} [228]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),8,7,6,5,4,3,122,227;
    (DISJOINT:((num->A)->bool)->((num->A)->bool)->bool)
    {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                  (r:A->A->bool)
                  ((k:num) + 2)
                  (x:num->A) /\
                  (x:num->A) (k:num) = (x:num->A) 0 /\
                  (x:num->A) ((k:num) + 2) = (x:num->A) 0}
    {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                  (r:A->A->bool)
                  ((k:num) + 2)
                  (x:num->A) /\
                  ~((x:num->A) (k:num) = (x:num->A) 0) /\
                  (x:num->A) ((k:num) + 2) = (x:num->A) 0} [229]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (SET_TAC []),8,7,6,5,4,3;
    ((((/\) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        ((((HAS_SIZE) :((num->A)->bool)->num->bool)
          ((GSPEC :((num->A)->bool)->(num->A)->bool)
           (\(v :num->A).
            (((?) :((num->A)->bool)->bool)
             (\(x :num->A).
              ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
                ((((/\) :bool->bool->bool)
                  ((((path :(A->A->bool)->num->(num->A)->bool)
                     (r :A->A->bool))
                    ((((+) :num->num->num) (k :num))
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (x :num->A)))
                 ((((/\) :bool->bool->bool)
                   ((((=) :A->A->bool) ((x :num->A) (k :num)))
                    ((x :num->A) ((NUMERAL :num->num) (_0 :num)))))
                  ((((=) :A->A->bool)
                    ((x :num->A)
                     ((((+) :num->num->num) (k :num))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                   ((x :num->A) ((NUMERAL :num->num) (_0 :num)))))))
               (x :num->A)))))))
         ((((*) :num->num->num) (m :num))
          ((CARD :((num->A)->bool)->num)
           ((GSPEC :((num->A)->bool)->(num->A)->bool)
            (\(v :num->A).
             (((?) :((num->A)->bool)->bool)
              (\(x :num->A).
               ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                  (v :num->A))
                 ((((/\) :bool->bool->bool)
                   ((((path :(A->A->bool)->num->(num->A)->bool)
                      (r :A->A->bool)) (k :num)) (x :num->A)))
                  ((((=) :A->A->bool) ((x :num->A) (k :num)))
                   ((x :num->A) ((NUMERAL :num->num) (_0 :num))))))
                (x :num->A))))))))))
       ((((HAS_SIZE) :((num->A)->bool)->num->bool)
         ((GSPEC :((num->A)->bool)->(num->A)->bool)
          (\(v :num->A).
           (((?) :((num->A)->bool)->bool)
            (\(x :num->A).
             ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
               ((((/\) :bool->bool->bool)
                 ((((path :(A->A->bool)->num->(num->A)->bool)
                    (r :A->A->bool))
                   ((((+) :num->num->num) (k :num))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (x :num->A)))
                ((((/\) :bool->bool->bool)
                  (((~) :bool->bool)
                   ((((=) :A->A->bool) ((x :num->A) (k :num)))
                    ((x :num->A) ((NUMERAL :num->num) (_0 :num))))))
                 ((((=) :A->A->bool)
                   ((x :num->A)
                    ((((+) :num->num->num) (k :num))
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                  ((x :num->A) ((NUMERAL :num->num) (_0 :num)))))))
              (x :num->A)))))))
        ((CARD :((num->A)->bool)->num)
         ((GSPEC :((num->A)->bool)->(num->A)->bool)
          (\(v :num->A).
           (((?) :((num->A)->bool)->bool)
            (\(x :num->A).
             ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
               ((((/\) :bool->bool->bool)
                 ((((path :(A->A->bool)->num->(num->A)->bool)
                    (r :A->A->bool)) (k :num)) (x :num->A)))
                (((~) :bool->bool)
                 ((((=) :A->A->bool) ((x :num->A) (k :num)))
                  ((x :num->A) ((NUMERAL :num->num) (_0 :num)))))))
              (x :num->A))))))))))
     (((DISJOINT :((num->A)->bool)->((num->A)->bool)->bool)
       ((GSPEC :((num->A)->bool)->(num->A)->bool)
        (\(v :num->A).
         (((?) :((num->A)->bool)->bool)
          (\(x :num->A).
           ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
             ((((/\) :bool->bool->bool)
               ((((path :(A->A->bool)->num->(num->A)->bool)
                  (r :A->A->bool))
                 ((((+) :num->num->num) (k :num))
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                (x :num->A)))
              ((((/\) :bool->bool->bool)
                ((((=) :A->A->bool) ((x :num->A) (k :num)))
                 ((x :num->A) ((NUMERAL :num->num) (_0 :num)))))
               ((((=) :A->A->bool)
                 ((x :num->A)
                  ((((+) :num->num->num) (k :num))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                ((x :num->A) ((NUMERAL :num->num) (_0 :num)))))))
            (x :num->A)))))))
      ((GSPEC :((num->A)->bool)->(num->A)->bool)
       (\(v :num->A).
        (((?) :((num->A)->bool)->bool)
         (\(x :num->A).
          ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
            ((((/\) :bool->bool->bool)
              ((((path :(A->A->bool)->num->(num->A)->bool)
                 (r :A->A->bool))
                ((((+) :num->num->num) (k :num))
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
               (x :num->A)))
             ((((/\) :bool->bool->bool)
               (((~) :bool->bool)
                ((((=) :A->A->bool) ((x :num->A) (k :num)))
                 ((x :num->A) ((NUMERAL :num->num) (_0 :num))))))
              ((((=) :A->A->bool)
                ((x :num->A)
                 ((((+) :num->num->num) (k :num))
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
               ((x :num->A) ((NUMERAL :num->num) (_0 :num)))))))
           (x :num->A)))))))) [230]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),8,7,6,5,4,3,228,229;
    ((((/\) :bool->bool->bool)
      ((((HAS_SIZE) :((num->A)->bool)->num->bool)
        ((GSPEC :((num->A)->bool)->(num->A)->bool)
         (\(v :num->A).
          (((?) :((num->A)->bool)->bool)
           (\(x :num->A).
            ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
              ((((/\) :bool->bool->bool)
                ((((path :(A->A->bool)->num->(num->A)->bool)
                   (r :A->A->bool))
                  ((((+) :num->num->num) (k :num))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (x :num->A)))
               ((((/\) :bool->bool->bool)
                 ((((=) :A->A->bool) ((x :num->A) (k :num)))
                  ((x :num->A) ((NUMERAL :num->num) (_0 :num)))))
                ((((=) :A->A->bool)
                  ((x :num->A)
                   ((((+) :num->num->num) (k :num))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 ((x :num->A) ((NUMERAL :num->num) (_0 :num)))))))
             (x :num->A)))))))
       ((((*) :num->num->num) (m :num))
        ((CARD :((num->A)->bool)->num)
         ((GSPEC :((num->A)->bool)->(num->A)->bool)
          (\(v :num->A).
           (((?) :((num->A)->bool)->bool)
            (\(x :num->A).
             ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
               ((((/\) :bool->bool->bool)
                 ((((path :(A->A->bool)->num->(num->A)->bool)
                    (r :A->A->bool)) (k :num)) (x :num->A)))
                ((((=) :A->A->bool) ((x :num->A) (k :num)))
                 ((x :num->A) ((NUMERAL :num->num) (_0 :num))))))
              (x :num->A))))))))))
     ((((/\) :bool->bool->bool)
       ((((HAS_SIZE) :((num->A)->bool)->num->bool)
         ((GSPEC :((num->A)->bool)->(num->A)->bool)
          (\(v :num->A).
           (((?) :((num->A)->bool)->bool)
            (\(x :num->A).
             ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
               ((((/\) :bool->bool->bool)
                 ((((path :(A->A->bool)->num->(num->A)->bool)
                    (r :A->A->bool))
                   ((((+) :num->num->num) (k :num))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (x :num->A)))
                ((((/\) :bool->bool->bool)
                  (((~) :bool->bool)
                   ((((=) :A->A->bool) ((x :num->A) (k :num)))
                    ((x :num->A) ((NUMERAL :num->num) (_0 :num))))))
                 ((((=) :A->A->bool)
                   ((x :num->A)
                    ((((+) :num->num->num) (k :num))
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                  ((x :num->A) ((NUMERAL :num->num) (_0 :num)))))))
              (x :num->A)))))))
        ((CARD :((num->A)->bool)->num)
         ((GSPEC :((num->A)->bool)->(num->A)->bool)
          (\(v :num->A).
           (((?) :((num->A)->bool)->bool)
            (\(x :num->A).
             ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
               ((((/\) :bool->bool->bool)
                 ((((path :(A->A->bool)->num->(num->A)->bool)
                    (r :A->A->bool)) (k :num)) (x :num->A)))
                (((~) :bool->bool)
                 ((((=) :A->A->bool) ((x :num->A) (k :num)))
                  ((x :num->A) ((NUMERAL :num->num) (_0 :num)))))))
              (x :num->A)))))))))
      (((DISJOINT :((num->A)->bool)->((num->A)->bool)->bool)
        ((GSPEC :((num->A)->bool)->(num->A)->bool)
         (\(v :num->A).
          (((?) :((num->A)->bool)->bool)
           (\(x :num->A).
            ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
              ((((/\) :bool->bool->bool)
                ((((path :(A->A->bool)->num->(num->A)->bool)
                   (r :A->A->bool))
                  ((((+) :num->num->num) (k :num))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (x :num->A)))
               ((((/\) :bool->bool->bool)
                 ((((=) :A->A->bool) ((x :num->A) (k :num)))
                  ((x :num->A) ((NUMERAL :num->num) (_0 :num)))))
                ((((=) :A->A->bool)
                  ((x :num->A)
                   ((((+) :num->num->num) (k :num))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 ((x :num->A) ((NUMERAL :num->num) (_0 :num)))))))
             (x :num->A)))))))
       ((GSPEC :((num->A)->bool)->(num->A)->bool)
        (\(v :num->A).
         (((?) :((num->A)->bool)->bool)
          (\(x :num->A).
           ((((SETSPEC :(num->A)->bool->(num->A)->bool) (v :num->A))
             ((((/\) :bool->bool->bool)
               ((((path :(A->A->bool)->num->(num->A)->bool)
                  (r :A->A->bool))
                 ((((+) :num->num->num) (k :num))
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                (x :num->A)))
              ((((/\) :bool->bool->bool)
                (((~) :bool->bool)
                 ((((=) :A->A->bool) ((x :num->A) (k :num)))
                  ((x :num->A) ((NUMERAL :num->num) (_0 :num))))))
               ((((=) :A->A->bool)
                 ((x :num->A)
                  ((((+) :num->num->num) (k :num))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                ((x :num->A) ((NUMERAL :num->num) (_0 :num)))))))
            (x :num->A))))))))) [231]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC I [CONJ_ASSOC]),8,7,6,5,4,3,230;
    {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                  (r:A->A->bool)
                  ((k:num) + 2)
                  (x:num->A) /\
                  (x:num->A) (k:num) = (x:num->A) 0 /\
                  (x:num->A) ((k:num) + 2) = (x:num->A) 0} UNION
    {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                  (r:A->A->bool)
                  ((k:num) + 2)
                  (x:num->A) /\
                  ~((x:num->A) (k:num) = (x:num->A) 0) /\
                  (x:num->A) ((k:num) + 2) = (x:num->A) 0} HAS_SIZE
    (m:num) *
    (CARD:((num->A)->bool)->num)
    {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                  (r:A->A->bool)
                  (k:num)
                  (x:num->A) /\
                  (x:num->A) (k:num) = (x:num->A) 0} +
    (CARD:((num->A)->bool)->num)
    {(x:num->A) | (path:(A->A->bool)->num->(num->A)->bool)
                  (r:A->A->bool)
                  (k:num)
                  (x:num->A) /\
                  ~((x:num->A) (k:num) = (x:num->A) 0)} [232]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HAS_SIZE_UNION),8,7,6,5,4,3,231;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [SET_RULE
     (parse_term
        "{x | path r (k + 2) x /\\ x(k + 2) = x(0)} =\n    {x | path r (k + 2) x /\\ x k = x 0 /\\ x(k + 2) = x(0)} UNION\n    {x | path r (k + 2) x /\\ ~(x k = x 0) /\\ x(k + 2) = x(0)}")]),8,7,6,5,4,3,232;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The first lemma about the number of cycles.                               *)
(* ------------------------------------------------------------------------- *)

let shiftable = new_definition
 `shiftable x y <=> ?k. !i. x(i) = y(i + k)`;;

let SHIFTABLE_REFL = Miz3_inline.prove
 (`!x. shiftable x x`,
  ("@binding:100/friendship.ml:449:4:SHIFTABLE_REFL:0", {miz|!(x:num->?173144).
    (shiftable:(num->?173144)->(num->?173144)->bool) (x:num->?173144)
    (x:num->?173144) [1]
proof
  !(x:num->?173144).
      ?(k:num).
          !(i:num).
              (x:num->?173144) (i:num) =
              (x:num->?173144) ((i:num) + (k:num)) [2]
    by MESON_TAC [ADD_CLAUSES];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [shiftable]),2;
|miz}));;

let SHIFTABLE_TRANS = Miz3_inline.prove
 (`!x y z. shiftable x y /\ shiftable y z ==> shiftable x z`,
  ("@binding:100/friendship.ml:453:4:SHIFTABLE_TRANS:0", {miz|!(x:num->?173164) (y:num->?173164) (z:num->?173164).
    (shiftable:(num->?173164)->(num->?173164)->bool) (x:num->?173164)
    (y:num->?173164) /\
    (shiftable:(num->?173164)->(num->?173164)->bool) (y:num->?173164)
    (z:num->?173164)
    ==> (shiftable:(num->?173164)->(num->?173164)->bool)
        (x:num->?173164)
        (z:num->?173164) [1]
proof
  !(x:num->?173164) (y:num->?173164) (z:num->?173164).
      (?(k:num).
           !(i:num).
               (x:num->?173164) (i:num) =
               (y:num->?173164) ((i:num) + (k:num))) /\
      (?(k:num).
           !(i:num).
               (y:num->?173164) (i:num) =
               (z:num->?173164) ((i:num) + (k:num)))
      ==> (?(k:num).
               !(i:num).
                   (x:num->?173164) (i:num) =
                   (z:num->?173164) ((i:num) + (k:num))) [2]
    by MESON_TAC [ADD_ASSOC];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [shiftable]),2;
|miz}));;

let SHIFTABLE_LOCAL = Miz3_inline.prove
 (`!x y p r. cycle r p x /\ cycle r p y /\ ~(p = 0)
             ==> (shiftable x y <=> ?k. k < p /\ !i. x(i) = y(i + k))`,
  ("@binding:100/friendship.ml:457:4:SHIFTABLE_LOCAL:0", {miz|!(x:num->?173229) (y:num->?173229) (p:num) (r:?173229->?173229->bool).
    (cycle:(?173229->?173229->bool)->num->(num->?173229)->bool)
    (r:?173229->?173229->bool)
    (p:num)
    (x:num->?173229) /\
    (cycle:(?173229->?173229->bool)->num->(num->?173229)->bool)
    (r:?173229->?173229->bool)
    (p:num)
    (y:num->?173229) /\
    ~((p:num) = 0)
    ==> (shiftable:(num->?173229)->(num->?173229)->bool)
        (x:num->?173229)
        (y:num->?173229) =
        (?(k:num).
             (k:num) < (p:num) /\
             (!(i:num).
                  (x:num->?173229) (i:num) =
                  (y:num->?173229) ((i:num) + (k:num)))) [1]
proof
  !(r:?173229->?173229->bool) (p:num) (x:num->?173229) (y:num->?173229).
      ~((p:num) = 0)
      ==> (cycle:(?173229->?173229->bool)->num->(num->?173229)->bool)
          (r:?173229->?173229->bool)
          (p:num)
          (y:num->?173229)
      ==> (cycle:(?173229->?173229->bool)->num->(num->?173229)->bool)
          (r:?173229->?173229->bool)
          (p:num)
          (x:num->?173229)
      ==> (shiftable:(num->?173229)->(num->?173229)->bool)
          (x:num->?173229)
          (y:num->?173229) =
          (?(k:num).
               (k:num) < (p:num) /\
               (!(i:num).
                    (x:num->?173229) (i:num) =
                    (y:num->?173229) ((i:num) + (k:num)))) [2]
  proof
    let r be ?173229->?173229->bool;
    let p be num;
    let x y be num->?173229;
    assume ~((p:num) = 0) [3];
    assume (cycle:(?173229->?173229->bool)->num->(num->?173229)->bool)
           (r:?173229->?173229->bool)
           (p:num)
           (y:num->?173229) [4];
    assume (cycle:(?173229->?173229->bool)->num->(num->?173229)->bool)
           (r:?173229->?173229->bool)
           (p:num)
           (x:num->?173229) [5];
    !(k:num).
        (!(i:num).
             (x:num->?173229) (i:num) =
             (y:num->?173229) ((i:num) + (k:num)))
        ==> (?(k:num).
                 (k:num) < (p:num) /\
                 (!(i:num).
                      (x:num->?173229) (i:num) =
                      (y:num->?173229) ((i:num) + (k:num)))) [6]
    proof
      let k be num;
      assume !(i:num).
                 (x:num->?173229) (i:num) =
                 (y:num->?173229) ((i:num) + (k:num)) [7];
      (k:num) MOD (p:num) < (p:num)
      ==> (k:num) = (k:num) DIV (p:num) * (p:num) + (k:num) MOD (p:num)
      ==> (k:num) MOD (p:num) < (p:num) /\
          (!(i:num).
               (x:num->?173229) (i:num) =
               (y:num->?173229) ((i:num) + (k:num) MOD (p:num))) [8]
      proof
        assume (k:num) MOD (p:num) < (p:num) [9];
        !(i:num).
            (y:num->?173229)
            ((i:num) +
             (k:num) DIV (p:num) * (p:num) +
             (k:num) MOD (p:num)) =
            (y:num->?173229) ((i:num) + (k:num) MOD (p:num)) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [CYCLE_OFFSET; ADD_AC]),5,4,3,7,9;
        (k:num) = (k:num) DIV (p:num) * (p:num) + (k:num) MOD (p:num)
        ==> (!(i:num).
                 (y:num->?173229) ((i:num) + (k:num)) =
                 (y:num->?173229) ((i:num) + (k:num) MOD (p:num))) [11]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN
  (fun th ->
     GEN_REWRITE_TAC ((o) ((o) BINDER_CONV LAND_CONV) ONCE_DEPTH_CONV) [th])),5,4,3,7,9,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,7,9,11;
      (k:num) = (k:num) DIV (p:num) * (p:num) + (k:num) MOD (p:num) /\
      (k:num) MOD (p:num) < (p:num)
      ==> (k:num) MOD (p:num) < (p:num) /\
          (!(i:num).
               (x:num->?173229) (i:num) =
               (y:num->?173229) ((i:num) + (k:num) MOD (p:num))) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)),5,4,3,7,8;
      (k:num) MOD (p:num) < (p:num) /\
      (!(i:num).
           (x:num->?173229) (i:num) =
           (y:num->?173229) ((i:num) + (k:num) MOD (p:num))) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "k:num"))) (MATCH_MP DIVISION))),5,4,3,7,12;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "k MOD p")),5,4,3,7,13;
    (?(k:num).
         !(i:num).
             (x:num->?173229) (i:num) =
             (y:num->?173229) ((i:num) + (k:num)))
    ==> (?(k:num).
             (k:num) < (p:num) /\
             (!(i:num).
                  (x:num->?173229) (i:num) =
                  (y:num->?173229) ((i:num) + (k:num)))) [14]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "k:num"))),5,4,3,6;
    (?(k:num).
         (k:num) < (p:num) /\
         (!(i:num).
              (x:num->?173229) (i:num) =
              (y:num->?173229) ((i:num) + (k:num))))
    ==> (?(k:num).
             !(i:num).
                 (x:num->?173229) (i:num) =
                 (y:num->?173229) ((i:num) + (k:num))) [15]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC []),5,4,3;
    (?(k:num).
         !(i:num).
             (x:num->?173229) (i:num) =
             (y:num->?173229) ((i:num) + (k:num))) =
    (?(k:num).
         (k:num) < (p:num) /\
         (!(i:num).
              (x:num->?173229) (i:num) =
              (y:num->?173229) ((i:num) + (k:num)))) [16]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (EQ_TAC),5,4,3,14,15;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [shiftable]),5,4,3,16;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let SHIFTABLE_SYM = Miz3_inline.prove
 (`!x y p r. cycle r p x /\ cycle r p y /\ ~(p = 0) /\ shiftable x y
             ==> shiftable y x`,
  ("@binding:100/friendship.ml:469:4:SHIFTABLE_SYM:0", {miz|!(x:num->?173302) (y:num->?173302) (p:num) (r:?173302->?173302->bool).
    (cycle:(?173302->?173302->bool)->num->(num->?173302)->bool)
    (r:?173302->?173302->bool)
    (p:num)
    (x:num->?173302) /\
    (cycle:(?173302->?173302->bool)->num->(num->?173302)->bool)
    (r:?173302->?173302->bool)
    (p:num)
    (y:num->?173302) /\
    ~((p:num) = 0) /\
    (shiftable:(num->?173302)->(num->?173302)->bool) (x:num->?173302)
    (y:num->?173302)
    ==> (shiftable:(num->?173302)->(num->?173302)->bool)
        (y:num->?173302)
        (x:num->?173302) [1]
proof
  !(r:?173302->?173302->bool) (p:num) (y:num->?173302) 
      (x:num->?173302).
      (cycle:(?173302->?173302->bool)->num->(num->?173302)->bool)
      (r:?173302->?173302->bool)
      (p:num)
      (x:num->?173302) /\
      (cycle:(?173302->?173302->bool)->num->(num->?173302)->bool)
      (r:?173302->?173302->bool)
      (p:num)
      (y:num->?173302) /\
      ~((p:num) = 0) /\
      (shiftable:(num->?173302)->(num->?173302)->bool) (x:num->?173302)
      (y:num->?173302)
      ==> (shiftable:(num->?173302)->(num->?173302)->bool)
          (y:num->?173302)
          (x:num->?173302) [2]
  proof
    let r be ?173302->?173302->bool;
    let p be num;
    let y x be num->?173302;
    (cycle:(?173302->?173302->bool)->num->(num->?173302)->bool)
    (r:?173302->?173302->bool)
    (p:num)
    (x:num->?173302) /\
    (cycle:(?173302->?173302->bool)->num->(num->?173302)->bool)
    (r:?173302->?173302->bool)
    (p:num)
    (y:num->?173302) /\
    ~((p:num) = 0)
    ==> (shiftable:(num->?173302)->(num->?173302)->bool)
        (x:num->?173302)
        (y:num->?173302)
    ==> (shiftable:(num->?173302)->(num->?173302)->bool)
        (y:num->?173302)
        (x:num->?173302) [3]
    proof
      assume (cycle:(?173302->?173302->bool)->num->(num->?173302)->bool)
             (r:?173302->?173302->bool)
             (p:num)
             (x:num->?173302) /\
             (cycle:(?173302->?173302->bool)->num->(num->?173302)->bool)
             (r:?173302->?173302->bool)
             (p:num)
             (y:num->?173302) /\
             ~((p:num) = 0) [4];
      !(k:num).
          (!(i:num).
               (x:num->?173302) (i:num) =
               (y:num->?173302) ((i:num) + (k:num)))
          ==> (k:num) < (p:num)
          ==> (shiftable:(num->?173302)->(num->?173302)->bool)
              (y:num->?173302)
              (x:num->?173302) [5]
      proof
        let k be num;
        assume !(i:num).
                   (x:num->?173302) (i:num) =
                   (y:num->?173302) ((i:num) + (k:num)) [6];
        assume (k:num) < (p:num) [7];
        !(i:num).
            (y:num->?173302) (i:num) =
            (y:num->?173302) ((i:num) + (p:num)) [8]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [cycle]),4,7,6;
        !(i:num).
            (y:num->?173302) (i:num) =
            (x:num->?173302) ((i:num) + (p:num) - (k:num)) [9]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC
  [ARITH_RULE (parse_term "k < p ==> (i + (p - k)) + k = i + p:num")]),4,7,6,8;
        ?(k:num).
            !(i:num).
                (y:num->?173302) (i:num) =
                (x:num->?173302) ((i:num) + (k:num)) [10]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "p - k:num")),4,7,6,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [shiftable]),4,7,6,10;
      (?(k:num).
           (k:num) < (p:num) /\
           (!(i:num).
                (x:num->?173302) (i:num) =
                (y:num->?173302) ((i:num) + (k:num))))
      ==> (shiftable:(num->?173302)->(num->?173302)->bool)
          (y:num->?173302)
          (x:num->?173302) [11]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "k:num") STRIP_ASSUME_TAC)),4,5;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) SUBST1_TAC (MATCH_MP SHIFTABLE_LOCAL))),4,11;
    ((cycle:(?173302->?173302->bool)->num->(num->?173302)->bool)
     (r:?173302->?173302->bool)
     (p:num)
     (x:num->?173302) /\
     (cycle:(?173302->?173302->bool)->num->(num->?173302)->bool)
     (r:?173302->?173302->bool)
     (p:num)
     (y:num->?173302) /\
     ~((p:num) = 0)) /\
    (shiftable:(num->?173302)->(num->?173302)->bool) (x:num->?173302)
    (y:num->?173302)
    ==> (shiftable:(num->?173302)->(num->?173302)->bool)
        (y:num->?173302)
        (x:num->?173302) [12]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),3;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC
  [TAUT (parse_term "a /\\ b /\\ c /\\ d <=> (a /\\ b /\\ c) /\\ d")]),12;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let CYCLES_PRIME_LEMMA = Miz3_inline.prove
 (`!r p x. FINITE(:A) /\ prime p /\ (!x. ~(r x x))
           ==> p divides CARD {x:num->A | cycle r p x}`,
  ("@binding:100/friendship.ml:481:4:CYCLES_PRIME_LEMMA:0", {miz|!(r:A->A->bool) (p:num) (x:?173530).
    (FINITE:(A->bool)->bool) (:A) /\
    (prime:num->bool) (p:num) /\
    (!(x:A). ~(r:A->A->bool) (x:A) (x:A))
    ==> (num_divides:num->num->bool) (p:num)
        ((CARD:((num->A)->bool)->num)
        {(x:num->A) | (cycle:(A->A->bool)->num->(num->A)->bool)
                      (r:A->A->bool)
                      (p:num)
                      (x:num->A)}) [1]
proof
  !(r:A->A->bool) (p:num).
      (FINITE:(A->bool)->bool) (:A) /\
      (prime:num->bool) (p:num) /\
      (!(x:A). ~(r:A->A->bool) (x:A) (x:A))
      ==> (num_divides:num->num->bool) (p:num)
          ((CARD:((num->A)->bool)->num)
          {(x:num->A) | (cycle:(A->A->bool)->num->(num->A)->bool)
                        (r:A->A->bool)
                        (p:num)
                        (x:num->A)}) [2]
  proof
    let r be A->A->bool;
    let p be num;
    (p:num) = 0
    ==> (FINITE:(A->bool)->bool) (:A) /\
        (prime:num->bool) (p:num) /\
        (!(x:A). ~(r:A->A->bool) (x:A) (x:A))
    ==> (num_divides:num->num->bool) (p:num)
        ((CARD:((num->A)->bool)->num)
        {(x:num->A) | (cycle:(A->A->bool)->num->(num->A)->bool)
                      (r:A->A->bool)
                      (p:num)
                      (x:num->A)}) [3]
    proof
      assume (p:num) = 0 [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [PRIME_0]),4;
    ~((p:num) = 0)
    ==> (FINITE:(A->bool)->bool) (:A) /\
        (prime:num->bool) (p:num) /\
        (!(x:A). ~(r:A->A->bool) (x:A) (x:A))
    ==> (num_divides:num->num->bool) (p:num)
        ((CARD:((num->A)->bool)->num)
        {(x:num->A) | (cycle:(A->A->bool)->num->(num->A)->bool)
                      (r:A->A->bool)
                      (p:num)
                      (x:num->A)}) [5]
    proof
      assume ~((p:num) = 0) [6];
      (!(x:A). ~(r:A->A->bool) (x:A) (x:A))
      ==> (prime:num->bool) (p:num)
      ==> (FINITE:(A->bool)->bool) (:A)
      ==> (num_divides:num->num->bool) (p:num)
          ((CARD:((num->A)->bool)->num)
          {(x:num->A) | (cycle:(A->A->bool)->num->(num->A)->bool)
                        (r:A->A->bool)
                        (p:num)
                        (x:num->A)}) [7]
      proof
        assume !(x:A). ~(r:A->A->bool) (x:A) (x:A) [8];
        assume (prime:num->bool) (p:num) [9];
        assume (FINITE:(A->bool)->bool) (:A) [10];
        !(x:num->A).
            (cycle:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
            (p:num)
            (x:num->A)
            ==> (shiftable:(num->A)->(num->A)->bool) (x:num->A)
                (x:num->A) [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (MESON_TAC [SHIFTABLE_REFL]),6,10,9,8;
        !(x:num->A) (y:num->A).
            (cycle:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
            (p:num)
            (x:num->A) /\
            (cycle:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
            (p:num)
            (y:num->A) /\
            (shiftable:(num->A)->(num->A)->bool) (x:num->A) (y:num->A)
            ==> (shiftable:(num->A)->(num->A)->bool) (y:num->A)
                (x:num->A) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [SHIFTABLE_SYM]),6,10,9,8;
        !(x:num->A) (y:num->A) (z:num->A).
            (cycle:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
            (p:num)
            (x:num->A) /\
            (cycle:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
            (p:num)
            (y:num->A) /\
            (cycle:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
            (p:num)
            (z:num->A) /\
            (shiftable:(num->A)->(num->A)->bool) (x:num->A) (y:num->A) /\
            (shiftable:(num->A)->(num->A)->bool) (y:num->A) (z:num->A)
            ==> (shiftable:(num->A)->(num->A)->bool) (x:num->A)
                (z:num->A) [13]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (MESON_TAC [SHIFTABLE_TRANS]),6,10,9,8;
        !(x:num->A).
            (cycle:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
            (p:num)
            (x:num->A)
            ==> (CARD:((num->A)->bool)->num)
                {(y:num->A) | (cycle:(A->A->bool)->num->(num->A)->bool)
                              (r:A->A->bool)
                              (p:num)
                              (y:num->A) /\
                              (shiftable:(num->A)->(num->A)->bool)
                              (x:num->A)
                              (y:num->A)} =
                (p:num) [14]
        proof
          let x be num->A;
          (cycle:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
          (p:num)
          (x:num->A)
          ==> (CARD:((num->A)->bool)->num)
              {(y:num->A) | (cycle:(A->A->bool)->num->(num->A)->bool)
                            (r:A->A->bool)
                            (p:num)
                            (y:num->A) /\
                            (shiftable:(num->A)->(num->A)->bool)
                            (x:num->A)
                            (y:num->A)} =
              (p:num) [15]
          proof
            assume (cycle:(A->A->bool)->num->(num->A)->bool)
                   (r:A->A->bool)
                   (p:num)
                   (x:num->A) [16];
            !(y:num->A).
                ((cycle:(A->A->bool)->num->(num->A)->bool)
                 (r:A->A->bool)
                 (p:num)
                 (y:num->A) /\
                 (shiftable:(num->A)->(num->A)->bool) (x:num->A)
                 (y:num->A)) =
                (?(x':num).
                     (y:num->A) =
                     (\(i:num). (x:num->A) ((i:num) + (x':num))) /\
                     (x':num) < (p:num)) [17]
            proof
              let y be num->A;
              (cycle:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
              (p:num)
              (y:num->A) /\
              (shiftable:(num->A)->(num->A)->bool) (x:num->A)
              (y:num->A)
              ==> (?(x':num).
                       (!(x'':num).
                            (y:num->A) (x'':num) =
                            (x:num->A) ((x'':num) + (x':num))) /\
                       (x':num) < (p:num)) [18]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [SHIFTABLE_LOCAL; SHIFTABLE_SYM]),6,10,9,8,16;
              !(x':num).
                  (x':num) < (p:num)
                  ==> (!(x'':num).
                           (y:num->A) (x'':num) =
                           (x:num->A) ((x'':num) + (x':num)))
                  ==> (cycle:(A->A->bool)->num->(num->A)->bool)
                      (r:A->A->bool)
                      (p:num)
                      (y:num->A) [19]
              proof
                let x' be num;
                assume (x':num) < (p:num) [20];
                assume !(x'':num).
                           (y:num->A) (x'':num) =
                           (x:num->A) ((x'':num) + (x':num)) [21];
                (!(i:num).
                     (r:A->A->bool) ((x:num->A) (i:num))
                     ((x:num->A) ((i:num) + 1))) /\
                (!(i:num).
                     (x:num->A) ((i:num) + (p:num)) =
                     (x:num->A) (i:num))
                ==> (!(i:num).
                         (r:A->A->bool)
                         ((x:num->A) ((i:num) + (x':num)))
                         ((x:num->A) (((i:num) + 1) + (x':num)))) /\
                    (!(i:num).
                         (x:num->A) (((i:num) + (p:num)) + (x':num)) =
                         (x:num->A) ((i:num) + (x':num))) [22]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (MESON_TAC [ADD_AC]),6,10,9,8,21,20;
                (!(i:num).
                     (r:A->A->bool) ((x:num->A) (i:num))
                     ((x:num->A) ((i:num) + 1))) /\
                (!(i:num).
                     (x:num->A) ((i:num) + (p:num)) =
                     (x:num->A) (i:num))
                ==> (cycle:(A->A->bool)->num->(num->A)->bool)
                    (r:A->A->bool)
                    (p:num)
                    (y:num->A) [23]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [cycle]),6,10,9,8,21,20,22;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [cycle]))),6,10,9,8,16,21,20,23;
              !(x':num).
                  (x':num) < (p:num)
                  ==> (!(x'':num).
                           (y:num->A) (x'':num) =
                           (x:num->A) ((x'':num) + (x':num)))
                  ==> (shiftable:(num->A)->(num->A)->bool) (x:num->A)
                      (y:num->A) [24]
              proof
                let x' be num;
                assume (x':num) < (p:num) [25];
                assume !(x'':num).
                           (y:num->A) (x'':num) =
                           (x:num->A) ((x'':num) + (x':num)) [26];
                (!(i:num).
                     (r:A->A->bool) ((x:num->A) (i:num))
                     ((x:num->A) ((i:num) + 1))) /\
                (!(i:num).
                     (x:num->A) ((i:num) + (p:num)) =
                     (x:num->A) (i:num))
                ==> ((!(i:num).
                          (r:A->A->bool)
                          ((x:num->A) ((i:num) + (x':num)))
                          ((x:num->A) (((i:num) + 1) + (x':num)))) /\
                     (!(i:num).
                          (x:num->A) (((i:num) + (p:num)) + (x':num)) =
                          (x:num->A) ((i:num) + (x':num)))) /\
                    (?(k:num).
                         !(i:num).
                             (x:num->A) ((i:num) + (x':num)) =
                             (x:num->A) ((i:num) + (k:num))) [27]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (MESON_TAC [ADD_AC]),6,10,9,8,26,25;
                (!(i:num).
                     (r:A->A->bool) ((x:num->A) (i:num))
                     ((x:num->A) ((i:num) + 1))) /\
                (!(i:num).
                     (x:num->A) ((i:num) + (p:num)) =
                     (x:num->A) (i:num))
                ==> (cycle:(A->A->bool)->num->(num->A)->bool)
                    (r:A->A->bool)
                    (p:num)
                    (y:num->A) /\
                    (shiftable:(num->A)->(num->A)->bool) (y:num->A)
                    (x:num->A) [28]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [cycle; shiftable]),6,10,9,8,26,25,27;
                (cycle:(A->A->bool)->num->(num->A)->bool)
                (r:A->A->bool)
                (p:num)
                (y:num->A) /\
                (shiftable:(num->A)->(num->A)->bool) (y:num->A)
                (x:num->A) [29]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [cycle]))),6,10,9,8,16,26,25,28;
                (cycle:(A->A->bool)->num->(num->A)->bool)
                (r:A->A->bool)
                (p:num)
                (y:num->A) /\
                (cycle:(A->A->bool)->num->(num->A)->bool)
                (r:A->A->bool)
                (p:num)
                (x:num->A) /\
                ~((p:num) = 0) /\
                (shiftable:(num->A)->(num->A)->bool) (y:num->A)
                (x:num->A) [30]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,10,9,8,16,26,25,29;
                ?(p:num) (r:A->A->bool).
                    (cycle:(A->A->bool)->num->(num->A)->bool)
                    (r:A->A->bool)
                    (p:num)
                    (y:num->A) /\
                    (cycle:(A->A->bool)->num->(num->A)->bool)
                    (r:A->A->bool)
                    (p:num)
                    (x:num->A) /\
                    ~((p:num) = 0) /\
                    (shiftable:(num->A)->(num->A)->bool) (y:num->A)
                    (x:num->A) [31]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "p:num"; parse_term "r:A->A->bool"]),6,10,9,8,16,26,25,30;
                (shiftable:(num->A)->(num->A)->bool) (x:num->A)
                (y:num->A) [32]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SHIFTABLE_SYM),6,10,9,8,16,26,25,31;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),6,10,9,8,16,26,25,32;
              (?(x':num).
                   (!(x'':num).
                        (y:num->A) (x'':num) =
                        (x:num->A) ((x'':num) + (x':num))) /\
                   (x':num) < (p:num))
              ==> (cycle:(A->A->bool)->num->(num->A)->bool)
                  (r:A->A->bool)
                  (p:num)
                  (y:num->A) /\
                  (shiftable:(num->A)->(num->A)->bool) (x:num->A)
                  (y:num->A) [33]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),6,10,9,8,16,19,24;
              ((cycle:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
               (p:num)
               (y:num->A) /\
               (shiftable:(num->A)->(num->A)->bool) (x:num->A)
               (y:num->A)) =
              (?(x':num).
                   (!(x'':num).
                        (y:num->A) (x'':num) =
                        (x:num->A) ((x'':num) + (x':num))) /\
                   (x':num) < (p:num)) [34]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (EQ_TAC),6,10,9,8,16,18,33;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),6,10,9,8,16,34;
            !(x':num->A).
                ((cycle:(A->A->bool)->num->(num->A)->bool)
                 (r:A->A->bool)
                 (p:num)
                 (x':num->A) /\
                 (shiftable:(num->A)->(num->A)->bool) (x:num->A)
                 (x':num->A)) =
                (?(x'':num).
                     (x':num->A) =
                     (\(i:num). (x:num->A) ((i:num) + (x'':num))) /\
                     (x'':num) < (p:num)) [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "y:num->A")),6,10,9,8,16,17;
            {(y:num->A) | (cycle:(A->A->bool)->num->(num->A)->bool)
                          (r:A->A->bool)
                          (p:num)
                          (y:num->A) /\
                          (shiftable:(num->A)->(num->A)->bool)
                          (x:num->A)
                          (y:num->A)} =
            (IMAGE:(num->num->A)->(num->bool)->(num->A)->bool)
            (\(k:num) (i:num). (x:num->A) ((i:num) + (k:num)))
            {(k:num) | (k:num) < (p:num)} [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_IMAGE; IN_ELIM_THM]),6,10,9,8,16,35;
            !(x':num) (y:num).
                ((x':num) < (p:num) /\
                 (y:num) < (p:num) /\
                 (!(x'':num).
                      (x:num->A) ((x'':num) + (x':num)) =
                      (x:num->A) ((x'':num) + (y:num)))
                 ==> (x':num) = (y:num)) =
                ((y:num) < (p:num) /\
                 (x':num) < (p:num) /\
                 (!(x'':num).
                      (x:num->A) ((x'':num) + (y:num)) =
                      (x:num->A) ((x'':num) + (x':num)))
                 ==> (y:num) = (x':num)) [37]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (MESON_TAC []),6,10,9,8,16;
            !(k:num) (l:num).
                (k:num) <= (l:num)
                ==> (k:num) < (p:num) /\
                    (l:num) < (p:num) /\
                    (!(x':num).
                         (x:num->A) ((x':num) + (k:num)) =
                         (x:num->A) ((x':num) + (l:num)))
                ==> (k:num) = (l:num) [38]
            proof
              let k l be num;
              (!(x':num).
                   (x:num->A) ((x':num) + (k:num)) =
                   (x:num->A) ((x':num) + (l:num)))
              ==> (l:num) < (p:num)
              ==> (k:num) < (p:num)
              ==> (k:num) <= (l:num)
              ==> (k:num) = (l:num) [39]
              proof
                assume !(x':num).
                           (x:num->A) ((x':num) + (k:num)) =
                           (x:num->A) ((x':num) + (l:num)) [40];
                assume (l:num) < (p:num) [41];
                assume (k:num) < (p:num) [42];
                assume (k:num) <= (l:num) [43];
                ~((k:num) = (l:num)) ==> (F:bool) [44]
                proof
                  assume ~((k:num) = (l:num)) [45];
                  !(i:num).
                      (x:num->A) ((i:num) + (p:num)) =
                      (x:num->A) (i:num) [46]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [cycle]),6,10,9,8,16,43,42,41,40,45;
                  !(i:num).
                      (x:num->A)
                      ((i:num) + (l:num) + (p:num) - (k:num)) =
                      (x:num->A) (i:num) [47]
                  proof
                    let i be num;
                    (x:num->A) ((i:num) + (p:num)) = (x:num->A) (i:num) [48]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [cycle]),6,10,9,8,16,43,42,41,40,45;
                    (x:num->A)
                    (((i:num) + (p:num) - (k:num)) + (k:num)) =
                    (x:num->A) (i:num) [49] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC
  [ARITH_RULE (parse_term "k < p ==> (i + p - k) + k = i + p:num");
  ASSUME (parse_term "k < p:num")]),6,10,9,8,16,43,42,41,40,45,48;
                    (x:num->A)
                    (((i:num) + (p:num) - (k:num)) + (l:num)) =
                    (x:num->A) (i:num) [50]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASSUM_LIST ((o) REWRITE_TAC (map GSYM))),6,10,9,8,16,43,42,41,40,45,49;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ARITH_RULE (parse_term "i + l + pk = (i + pk) + l:num")]),6,10,9,8,16,43,42,41,40,45,50;
                  (k:num) <= (l:num)
                  ==> (k:num) < (p:num)
                  ==> (l:num) + (p:num) - (k:num) =
                      (p:num) + (l:num) - (k:num) [51]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),6,10,9,8,16,41,40,45;
                  (l:num) + (p:num) - (k:num) =
                  (p:num) + (l:num) - (k:num) [52]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC [parse_term "k < p:num"; parse_term "k <= l:num"]),6,10,9,8,16,43,42,41,40,45,51;
                  0 < (l:num) - (k:num) /\ (l:num) - (k:num) < (p:num) [53]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),6,10,9,8,16,43,42,41,40,45;
                  (prime:num->bool) (p:num) /\
                  0 < (l:num) - (k:num) /\
                  (l:num) - (k:num) < (p:num) [54]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,10,9,8,16,43,42,41,40,45,53;
                  (num_coprime:num#num->bool)
                  ((l:num) - (k:num),(p:num)) [55]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PRIME_COPRIME_LT),6,10,9,8,16,43,42,41,40,45,54;
                  (num_coprime:num#num->bool)
                  ((p:num),(p:num) + (l:num) - (k:num)) [56]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NUMBER_RULE (parse_term "coprime(p,p + d) <=> coprime(d,p)")]),6,10,9,8,16,43,42,41,40,45,55;
                  (num_coprime:num#num->bool)
                  ((p:num),(l:num) + (p:num) - (k:num)) [57]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "l + p - k = p + l - k:num") SUBST1_TAC),6,10,9,8,16,43,42,41,40,45,52,56;
                  (!(i:num).
                       (x:num->A)
                       ((i:num) + (l:num) + (p:num) - (k:num)) =
                       (x:num->A) (i:num)) /\
                  (num_coprime:num#num->bool)
                  ((p:num),(l:num) + (p:num) - (k:num)) [58]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,10,9,8,16,43,42,41,40,45,47,57;
                  ?(n:num).
                      (!(i:num).
                           (x:num->A) ((i:num) + (n:num)) =
                           (x:num->A) (i:num)) /\
                      (num_coprime:num#num->bool) ((p:num),(n:num)) [59]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "l + (p - k):num")),6,10,9,8,16,43,42,41,40,45,58;
                  (!(i:num).
                       (x:num->A) ((i:num) + (p:num)) =
                       (x:num->A) (i:num)) /\
                  (?(n:num).
                       (!(i:num).
                            (x:num->A) ((i:num) + (n:num)) =
                            (x:num->A) (i:num)) /\
                       (num_coprime:num#num->bool) ((p:num),(n:num))) [60]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,10,9,8,16,43,42,41,40,45,46,59;
                  ?(n:num).
                      (!(i:num).
                           (x:num->A) ((i:num) + (p:num)) =
                           (x:num->A) (i:num)) /\
                      (!(i:num).
                           (x:num->A) ((i:num) + (n:num)) =
                           (x:num->A) (i:num)) /\
                      (num_coprime:num#num->bool) ((p:num),(n:num)) [61]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_EXISTS_AND_THM]),6,10,9,8,16,43,42,41,40,45,60;
                  ?(m:num) (n:num).
                      (!(i:num).
                           (x:num->A) ((i:num) + (m:num)) =
                           (x:num->A) (i:num)) /\
                      (!(i:num).
                           (x:num->A) ((i:num) + (n:num)) =
                           (x:num->A) (i:num)) /\
                      (num_coprime:num#num->bool) ((m:num),(n:num)) [62]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p:num")),6,10,9,8,16,43,42,41,40,45,61;
                  !(i:num). (x:num->A) (i:num) = (x:num->A) 0 [63]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LOOP_COPRIME),6,10,9,8,16,43,42,41,40,45,62;
                  (!(i:num). (x:num->A) (i:num) = (x:num->A) 0)
                  ==> (F:bool) [64]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [cycle]),6,10,9,8,16,43,42,41,40,45;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!i. x(i):A = x(0)") MP_TAC),6,10,9,8,16,43,42,41,40,45,63,64;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(~p ==> F) ==> p"))),6,10,9,8,16,43,42,41,40,44;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,10,9,8,16,39;
            !(x':num) (y:num).
                (x':num) <= (y:num)
                ==> (x':num) < (p:num) /\
                    (y:num) < (p:num) /\
                    (!(x'':num).
                         (x:num->A) ((x'':num) + (x':num)) =
                         (x:num->A) ((x'':num) + (y:num)))
                ==> (x':num) = (y:num) [65]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "k:num"; parse_term "l:num"]),6,10,9,8,16,38;
            (!(x':num) (y:num).
                 ((x':num) < (p:num) /\
                  (y:num) < (p:num) /\
                  (!(x'':num).
                       (x:num->A) ((x'':num) + (x':num)) =
                       (x:num->A) ((x'':num) + (y:num)))
                  ==> (x':num) = (y:num)) =
                 ((y:num) < (p:num) /\
                  (x':num) < (p:num) /\
                  (!(x'':num).
                       (x:num->A) ((x'':num) + (y:num)) =
                       (x:num->A) ((x'':num) + (x':num)))
                  ==> (y:num) = (x':num))) /\
            (!(x':num) (y:num).
                 (x':num) <= (y:num)
                 ==> (x':num) < (p:num) /\
                     (y:num) < (p:num) /\
                     (!(x'':num).
                          (x:num->A) ((x'':num) + (x':num)) =
                          (x:num->A) ((x'':num) + (y:num)))
                 ==> (x':num) = (y:num)) [66]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),6,10,9,8,16,37,65;
            (!(x':num) (y:num).
                 ((x':num) < (p:num) /\
                  (y:num) < (p:num) /\
                  (\(i:num). (x:num->A) ((i:num) + (x':num))) =
                  (\(i:num). (x:num->A) ((i:num) + (y:num)))
                  ==> (x':num) = (y:num)) =
                 ((y:num) < (p:num) /\
                  (x':num) < (p:num) /\
                  (\(i:num). (x:num->A) ((i:num) + (y:num))) =
                  (\(i:num). (x:num->A) ((i:num) + (x':num)))
                  ==> (y:num) = (x':num))) /\
            (!(x':num) (y:num).
                 (x':num) <= (y:num)
                 ==> (x':num) < (p:num) /\
                     (y:num) < (p:num) /\
                     (\(i:num). (x:num->A) ((i:num) + (x':num))) =
                     (\(i:num). (x:num->A) ((i:num) + (y:num)))
                 ==> (x':num) = (y:num)) [67]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),6,10,9,8,16,66;
            !(x':num) (y:num).
                (x':num) < (p:num) /\
                (y:num) < (p:num) /\
                (\(i:num). (x:num->A) ((i:num) + (x':num))) =
                (\(i:num). (x:num->A) ((i:num) + (y:num)))
                ==> (x':num) = (y:num) [68]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC WLOG_LE),6,10,9,8,16,67;
            (((!) :(num->bool)->bool)
             (\(x' :num).
              (((!) :(num->bool)->bool)
               (\(y :num).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (x' :num))
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(k :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           ((((<) :num->num->bool) (k :num)) (p :num)))
                          (k :num))))))))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (y :num))
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(k :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((<) :num->num->bool) (k :num)) (p :num)))
                           (k :num))))))))
                    ((((=) :(num->A)->(num->A)->bool)
                      (\(i :num).
                       ((x :num->A)
                        ((((+) :num->num->num) (i :num)) (x' :num)))))
                     (\(i :num).
                      ((x :num->A)
                       ((((+) :num->num->num) (i :num)) (y :num))))))))
                 ((((=) :num->num->bool) (x' :num)) (y :num))))))) [69]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),6,10,9,8,16,68;
            ((((/\) :bool->bool->bool)
              (((!) :(num->bool)->bool)
               (\(x' :num).
                (((!) :(num->bool)->bool)
                 (\(y :num).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (x' :num))
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(k :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((<) :num->num->bool) (k :num))
                              (p :num))) (k :num))))))))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (y :num))
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(k :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((<) :num->num->bool) (k :num))
                               (p :num))) (k :num))))))))
                      ((((=) :(num->A)->(num->A)->bool)
                        ((\(k :num).
                          (\(i :num).
                           ((x :num->A)
                            ((((+) :num->num->num) (i :num)) (k :num)))))
                         (x' :num)))
                       ((\(k :num).
                         (\(i :num).
                          ((x :num->A)
                           ((((+) :num->num->num) (i :num)) (k :num)))))
                        (y :num))))))
                   ((((=) :num->num->bool) (x' :num)) (y :num))))))))
             ((((HAS_SIZE) :(num->bool)->num->bool)
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(k :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     ((((<) :num->num->bool) (k :num)) (p :num)))
                    (k :num))))))) (p :num))) [70]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [HAS_SIZE_NUMSEG_LT])),6,10,9,8,16,69;
            (IMAGE:(num->num->A)->(num->bool)->(num->A)->bool)
            (\(k:num) (i:num). (x:num->A) ((i:num) + (k:num)))
            {(k:num) | (k:num) < (p:num)} HAS_SIZE
            (p:num) [71]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HAS_SIZE_IMAGE_INJ),6,10,9,8,16,70;
            {(y:num->A) | (cycle:(A->A->bool)->num->(num->A)->bool)
                          (r:A->A->bool)
                          (p:num)
                          (y:num->A) /\
                          (shiftable:(num->A)->(num->A)->bool)
                          (x:num->A)
                          (y:num->A)} HAS_SIZE
            (p:num) [72] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "{y:num->A | cycle r p y /\\ shiftable x y} =\n                IMAGE (\\k i. x(i + k)) {k | k < p}")
  SUBST1_TAC),6,10,9,8,16,36,71;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term "{y:num->A | cycle r p y /\\ shiftable x y} HAS_SIZE p")
  (fun th -> MESON_TAC [HAS_SIZE; th])),6,10,9,8,16,72;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_TAC),6,10,9,8,15;
        (!(x:num->A) (y:num->A) (z:num->A).
             (cycle:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
             (p:num)
             (x:num->A) /\
             (cycle:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
             (p:num)
             (y:num->A) /\
             (cycle:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
             (p:num)
             (z:num->A) /\
             (shiftable:(num->A)->(num->A)->bool) (x:num->A) (y:num->A) /\
             (shiftable:(num->A)->(num->A)->bool) (y:num->A) (z:num->A)
             ==> (shiftable:(num->A)->(num->A)->bool) (x:num->A)
                 (z:num->A)) /\
        (!(x:num->A).
             (cycle:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
             (p:num)
             (x:num->A)
             ==> (CARD:((num->A)->bool)->num)
                 {(y:num->A) | (cycle:(A->A->bool)->num->(num->A)->bool)
                               (r:A->A->bool)
                               (p:num)
                               (y:num->A) /\
                               (shiftable:(num->A)->(num->A)->bool)
                               (x:num->A)
                               (y:num->A)} =
                 (p:num)) [73]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),6,10,9,8,13,14;
        (!(x:num->A) (y:num->A).
             (cycle:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
             (p:num)
             (x:num->A) /\
             (cycle:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
             (p:num)
             (y:num->A) /\
             (shiftable:(num->A)->(num->A)->bool) (x:num->A) (y:num->A)
             ==> (shiftable:(num->A)->(num->A)->bool) (y:num->A)
                 (x:num->A)) /\
        (!(x:num->A) (y:num->A) (z:num->A).
             (cycle:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
             (p:num)
             (x:num->A) /\
             (cycle:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
             (p:num)
             (y:num->A) /\
             (cycle:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
             (p:num)
             (z:num->A) /\
             (shiftable:(num->A)->(num->A)->bool) (x:num->A) (y:num->A) /\
             (shiftable:(num->A)->(num->A)->bool) (y:num->A) (z:num->A)
             ==> (shiftable:(num->A)->(num->A)->bool) (x:num->A)
                 (z:num->A)) /\
        (!(x:num->A).
             (cycle:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
             (p:num)
             (x:num->A)
             ==> (CARD:((num->A)->bool)->num)
                 {(y:num->A) | (cycle:(A->A->bool)->num->(num->A)->bool)
                               (r:A->A->bool)
                               (p:num)
                               (y:num->A) /\
                               (shiftable:(num->A)->(num->A)->bool)
                               (x:num->A)
                               (y:num->A)} =
                 (p:num)) [74]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),6,10,9,8,12,73;
        (!(x:num->A).
             (cycle:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
             (p:num)
             (x:num->A)
             ==> (shiftable:(num->A)->(num->A)->bool) (x:num->A)
                 (x:num->A)) /\
        (!(x:num->A) (y:num->A).
             (cycle:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
             (p:num)
             (x:num->A) /\
             (cycle:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
             (p:num)
             (y:num->A) /\
             (shiftable:(num->A)->(num->A)->bool) (x:num->A) (y:num->A)
             ==> (shiftable:(num->A)->(num->A)->bool) (y:num->A)
                 (x:num->A)) /\
        (!(x:num->A) (y:num->A) (z:num->A).
             (cycle:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
             (p:num)
             (x:num->A) /\
             (cycle:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
             (p:num)
             (y:num->A) /\
             (cycle:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
             (p:num)
             (z:num->A) /\
             (shiftable:(num->A)->(num->A)->bool) (x:num->A) (y:num->A) /\
             (shiftable:(num->A)->(num->A)->bool) (y:num->A) (z:num->A)
             ==> (shiftable:(num->A)->(num->A)->bool) (x:num->A)
                 (z:num->A)) /\
        (!(x:num->A).
             (cycle:(A->A->bool)->num->(num->A)->bool) (r:A->A->bool)
             (p:num)
             (x:num->A)
             ==> (CARD:((num->A)->bool)->num)
                 {(y:num->A) | (cycle:(A->A->bool)->num->(num->A)->bool)
                               (r:A->A->bool)
                               (p:num)
                               (y:num->A) /\
                               (shiftable:(num->A)->(num->A)->bool)
                               (x:num->A)
                               (y:num->A)} =
                 (p:num)) [75]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),6,10,9,8,11,74;
        ((((/\) :bool->bool->bool)
          ((FINITE :((num->A)->bool)->bool)
           ((GSPEC :((num->A)->bool)->(num->A)->bool)
            (\(v :num->A).
             (((?) :((num->A)->bool)->bool)
              (\(x :num->A).
               ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                  (v :num->A))
                 ((((cycle :(A->A->bool)->num->(num->A)->bool)
                    (r :A->A->bool)) (p :num)) (x :num->A)))
                (x :num->A))))))))
         ((((/\) :bool->bool->bool)
           (((!) :((num->A)->bool)->bool)
            (\(x :num->A).
             ((((==>) :bool->bool->bool)
               ((((IN) :(num->A)->((num->A)->bool)->bool) (x :num->A))
                ((GSPEC :((num->A)->bool)->(num->A)->bool)
                 (\(v :num->A).
                  (((?) :((num->A)->bool)->bool)
                   (\(x :num->A).
                    ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                       (v :num->A))
                      ((((cycle :(A->A->bool)->num->(num->A)->bool)
                         (r :A->A->bool)) (p :num)) (x :num->A)))
                     (x :num->A))))))))
              (((shiftable :(num->A)->(num->A)->bool) (x :num->A))
               (x :num->A))))))
          ((((/\) :bool->bool->bool)
            (((!) :((num->A)->bool)->bool)
             (\(x :num->A).
              (((!) :((num->A)->bool)->bool)
               (\(y :num->A).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((IN) :(num->A)->((num->A)->bool)->bool)
                      (x :num->A))
                     ((GSPEC :((num->A)->bool)->(num->A)->bool)
                      (\(v :num->A).
                       (((?) :((num->A)->bool)->bool)
                        (\(x :num->A).
                         ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                            (v :num->A))
                           ((((cycle :(A->A->bool)->num->(num->A)->bool)
                              (r :A->A->bool)) (p :num)) (x :num->A)))
                          (x :num->A))))))))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :(num->A)->((num->A)->bool)->bool)
                       (y :num->A))
                      ((GSPEC :((num->A)->bool)->(num->A)->bool)
                       (\(v :num->A).
                        (((?) :((num->A)->bool)->bool)
                         (\(x :num->A).
                          ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                             (v :num->A))
                            ((((cycle :(A->A->bool)->num->(num->A)->bool)
                               (r :A->A->bool)) (p :num)) (x :num->A)))
                           (x :num->A))))))))
                    (((shiftable :(num->A)->(num->A)->bool)
                      (x :num->A)) (y :num->A)))))
                 (((shiftable :(num->A)->(num->A)->bool) (y :num->A))
                  (x :num->A))))))))
           ((((/\) :bool->bool->bool)
             (((!) :((num->A)->bool)->bool)
              (\(x :num->A).
               (((!) :((num->A)->bool)->bool)
                (\(y :num->A).
                 (((!) :((num->A)->bool)->bool)
                  (\(z :num->A).
                   ((((==>) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((IN) :(num->A)->((num->A)->bool)->bool)
                         (x :num->A))
                        ((GSPEC :((num->A)->bool)->(num->A)->bool)
                         (\(v :num->A).
                          (((?) :((num->A)->bool)->bool)
                           (\(x :num->A).
                            ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                               (v :num->A))
                              ((((cycle :(A->A->bool)->num->(num->A)->bool)
                                 (r :A->A->bool)) (p :num))
                               (x :num->A))) (x :num->A))))))))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :(num->A)->((num->A)->bool)->bool)
                          (y :num->A))
                         ((GSPEC :((num->A)->bool)->(num->A)->bool)
                          (\(v :num->A).
                           (((?) :((num->A)->bool)->bool)
                            (\(x :num->A).
                             ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                                (v :num->A))
                               ((((cycle :(A->A->bool)->num->(num->A)->bool)
                                  (r :A->A->bool)) (p :num))
                                (x :num->A))) (x :num->A))))))))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :(num->A)->((num->A)->bool)->bool)
                           (z :num->A))
                          ((GSPEC :((num->A)->bool)->(num->A)->bool)
                           (\(v :num->A).
                            (((?) :((num->A)->bool)->bool)
                             (\(x :num->A).
                              ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                                 (v :num->A))
                                ((((cycle :(A->A->bool)->num->(num->A)->bool)
                                   (r :A->A->bool)) (p :num))
                                 (x :num->A))) (x :num->A))))))))
                        ((((/\) :bool->bool->bool)
                          (((shiftable :(num->A)->(num->A)->bool)
                            (x :num->A)) (y :num->A)))
                         (((shiftable :(num->A)->(num->A)->bool)
                           (y :num->A)) (z :num->A)))))))
                    (((shiftable :(num->A)->(num->A)->bool)
                      (x :num->A)) (z :num->A))))))))))
            (((!) :((num->A)->bool)->bool)
             (\(x :num->A).
              ((((==>) :bool->bool->bool)
                ((((IN) :(num->A)->((num->A)->bool)->bool) (x :num->A))
                 ((GSPEC :((num->A)->bool)->(num->A)->bool)
                  (\(v :num->A).
                   (((?) :((num->A)->bool)->bool)
                    (\(x :num->A).
                     ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                        (v :num->A))
                       ((((cycle :(A->A->bool)->num->(num->A)->bool)
                          (r :A->A->bool)) (p :num)) (x :num->A)))
                      (x :num->A))))))))
               ((((=) :num->num->bool)
                 ((CARD :((num->A)->bool)->num)
                  ((GSPEC :((num->A)->bool)->(num->A)->bool)
                   (\(v :num->A).
                    (((?) :((num->A)->bool)->bool)
                     (\(y :num->A).
                      ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                         (v :num->A))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :(num->A)->((num->A)->bool)->bool)
                            (y :num->A))
                           ((GSPEC :((num->A)->bool)->(num->A)->bool)
                            (\(v :num->A).
                             (((?) :((num->A)->bool)->bool)
                              (\(x :num->A).
                               ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                                  (v :num->A))
                                 ((((cycle :(A->A->bool)->num->(num->A)->bool)
                                    (r :A->A->bool)) (p :num))
                                  (x :num->A))) (x :num->A))))))))
                         (((shiftable :(num->A)->(num->A)->bool)
                           (x :num->A)) (y :num->A)))) (y :num->A))))))))
                (p :num))))))))) [76]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [IN_ELIM_THM; FINITE_CYCLES]),6,10,9,8,75;
        (((?) :(((num->A)->(num->A)->bool)->bool)->bool)
         (\(R :(num->A)->(num->A)->bool).
          ((((/\) :bool->bool->bool)
            ((FINITE :((num->A)->bool)->bool)
             ((GSPEC :((num->A)->bool)->(num->A)->bool)
              (\(v :num->A).
               (((?) :((num->A)->bool)->bool)
                (\(x :num->A).
                 ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                    (v :num->A))
                   ((((cycle :(A->A->bool)->num->(num->A)->bool)
                      (r :A->A->bool)) (p :num)) (x :num->A)))
                  (x :num->A))))))))
           ((((/\) :bool->bool->bool)
             (((!) :((num->A)->bool)->bool)
              (\(x :num->A).
               ((((==>) :bool->bool->bool)
                 ((((IN) :(num->A)->((num->A)->bool)->bool)
                   (x :num->A))
                  ((GSPEC :((num->A)->bool)->(num->A)->bool)
                   (\(v :num->A).
                    (((?) :((num->A)->bool)->bool)
                     (\(x :num->A).
                      ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                         (v :num->A))
                        ((((cycle :(A->A->bool)->num->(num->A)->bool)
                           (r :A->A->bool)) (p :num)) (x :num->A)))
                       (x :num->A))))))))
                (((R :(num->A)->(num->A)->bool) (x :num->A))
                 (x :num->A))))))
            ((((/\) :bool->bool->bool)
              (((!) :((num->A)->bool)->bool)
               (\(x :num->A).
                (((!) :((num->A)->bool)->bool)
                 (\(y :num->A).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((IN) :(num->A)->((num->A)->bool)->bool)
                        (x :num->A))
                       ((GSPEC :((num->A)->bool)->(num->A)->bool)
                        (\(v :num->A).
                         (((?) :((num->A)->bool)->bool)
                          (\(x :num->A).
                           ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                              (v :num->A))
                             ((((cycle :(A->A->bool)->num->(num->A)->bool)
                                (r :A->A->bool)) (p :num)) (x :num->A)))
                            (x :num->A))))))))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :(num->A)->((num->A)->bool)->bool)
                         (y :num->A))
                        ((GSPEC :((num->A)->bool)->(num->A)->bool)
                         (\(v :num->A).
                          (((?) :((num->A)->bool)->bool)
                           (\(x :num->A).
                            ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                               (v :num->A))
                              ((((cycle :(A->A->bool)->num->(num->A)->bool)
                                 (r :A->A->bool)) (p :num))
                               (x :num->A))) (x :num->A))))))))
                      (((R :(num->A)->(num->A)->bool) (x :num->A))
                       (y :num->A)))))
                   (((R :(num->A)->(num->A)->bool) (y :num->A))
                    (x :num->A))))))))
             ((((/\) :bool->bool->bool)
               (((!) :((num->A)->bool)->bool)
                (\(x :num->A).
                 (((!) :((num->A)->bool)->bool)
                  (\(y :num->A).
                   (((!) :((num->A)->bool)->bool)
                    (\(z :num->A).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((IN) :(num->A)->((num->A)->bool)->bool)
                           (x :num->A))
                          ((GSPEC :((num->A)->bool)->(num->A)->bool)
                           (\(v :num->A).
                            (((?) :((num->A)->bool)->bool)
                             (\(x :num->A).
                              ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                                 (v :num->A))
                                ((((cycle :(A->A->bool)->num->(num->A)->bool)
                                   (r :A->A->bool)) (p :num))
                                 (x :num->A))) (x :num->A))))))))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :(num->A)->((num->A)->bool)->bool)
                            (y :num->A))
                           ((GSPEC :((num->A)->bool)->(num->A)->bool)
                            (\(v :num->A).
                             (((?) :((num->A)->bool)->bool)
                              (\(x :num->A).
                               ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                                  (v :num->A))
                                 ((((cycle :(A->A->bool)->num->(num->A)->bool)
                                    (r :A->A->bool)) (p :num))
                                  (x :num->A))) (x :num->A))))))))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :(num->A)->((num->A)->bool)->bool)
                             (z :num->A))
                            ((GSPEC :((num->A)->bool)->(num->A)->bool)
                             (\(v :num->A).
                              (((?) :((num->A)->bool)->bool)
                               (\(x :num->A).
                                ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                                   (v :num->A))
                                  ((((cycle :(A->A->bool)->num->(num->A)->bool)
                                     (r :A->A->bool)) (p :num))
                                   (x :num->A))) (x :num->A))))))))
                          ((((/\) :bool->bool->bool)
                            (((R :(num->A)->(num->A)->bool)
                              (x :num->A)) (y :num->A)))
                           (((R :(num->A)->(num->A)->bool) (y :num->A))
                            (z :num->A)))))))
                      (((R :(num->A)->(num->A)->bool) (x :num->A))
                       (z :num->A))))))))))
              (((!) :((num->A)->bool)->bool)
               (\(x :num->A).
                ((((==>) :bool->bool->bool)
                  ((((IN) :(num->A)->((num->A)->bool)->bool)
                    (x :num->A))
                   ((GSPEC :((num->A)->bool)->(num->A)->bool)
                    (\(v :num->A).
                     (((?) :((num->A)->bool)->bool)
                      (\(x :num->A).
                       ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                          (v :num->A))
                         ((((cycle :(A->A->bool)->num->(num->A)->bool)
                            (r :A->A->bool)) (p :num)) (x :num->A)))
                        (x :num->A))))))))
                 ((((=) :num->num->bool)
                   ((CARD :((num->A)->bool)->num)
                    ((GSPEC :((num->A)->bool)->(num->A)->bool)
                     (\(v :num->A).
                      (((?) :((num->A)->bool)->bool)
                       (\(y :num->A).
                        ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                           (v :num->A))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :(num->A)->((num->A)->bool)->bool)
                              (y :num->A))
                             ((GSPEC :((num->A)->bool)->(num->A)->bool)
                              (\(v :num->A).
                               (((?) :((num->A)->bool)->bool)
                                (\(x :num->A).
                                 ((((SETSPEC :(num->A)->bool->(num->A)->bool)
                                    (v :num->A))
                                   ((((cycle :(A->A->bool)->num->(num->A)->bool)
                                      (r :A->A->bool)) (p :num))
                                    (x :num->A))) (x :num->A))))))))
                           (((R :(num->A)->(num->A)->bool) (x :num->A))
                            (y :num->A)))) (y :num->A)))))))) (p :num))))))))))) [77]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "shiftable:(num->A)->(num->A)->bool")),6,10,9,8,76;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC EQUIVALENCE_UNIFORM_PARTITION_RESTRICT),6,10,9,8,77;
      (FINITE:(A->bool)->bool) (:A) /\
      (prime:num->bool) (p:num) /\
      (!(x:A). ~(r:A->A->bool) (x:A) (x:A))
      ==> (num_divides:num->num->bool) (p:num)
          ((CARD:((num->A)->bool)->num)
          {(x:num->A) | (cycle:(A->A->bool)->num->(num->A)->bool)
                        (r:A->A->bool)
                        (p:num)
                        (x:num->A)}) [78]
        by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),6,7;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [PRIME_0]),6,78;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "p = 0")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The theorem itself.                                                       *)
(* ------------------------------------------------------------------------- *)

let FRIENDSHIP = Miz3_inline.prove
 (`!friend:person->person->bool.
      FINITE(:person) /\
      (!x. ~(friend x x)) /\
      (!x y. friend x y ==> friend y x) /\
      (!x y. ~(x = y) ==> ?!z. friend x z /\ friend y z)
      ==> ?u. !v. ~(v = u) ==> friend u v`,
  ("@binding:100/friendship.ml:539:4:FRIENDSHIP:0", {miz|!(friend :person->person->bool).
    FINITE (:person) /\
    (!x. ~(friend :person->person->bool) x x) /\
    (!x y.
         (friend :person->person->bool) x y
         ==> (friend :person->person->bool) y x) /\
    (!x y.
         ~(x = y)
         ==> (?!z.
                  (friend :person->person->bool) x z /\
                  (friend :person->person->bool) y z))
    ==> (?u. !v. ~(v = u) ==> (friend :person->person->bool) u v) [1]
proof
  !friend.
      (!(x :person) y.
           ~((x :person) = y)
           ==> (?!z. friend (x :person) z /\ friend y z))
      ==> (!(x :person) y.
               friend (x :person) y ==> friend y (x :person))
      ==> (!(x :person). ~friend (x :person) (x :person))
      ==> FINITE (:person)
      ==> (?u. !v. ~(v = u) ==> friend u v) [2]
  proof
    let friend be person->person->bool;
    assume !x y. ~(x = y) ==> (?!z. friend x z /\ friend y z) [3];
    assume !x y. friend x y ==> friend y x [4];
    assume !x. ~friend x x [5];
    assume FINITE (:person) [6];
    (!x y z x'.
    ~(x = y) /\ friend x z /\ friend y z /\ friend x x' /\ friend y x'
    ==> z = x')
    ==> (?z. !x y. ~(x = y) ==> friend x (z x y) /\ friend y (z x y))
    ==> (?u. !v. ~(v = u) ==> friend u v) [7]
    proof
      assume !x y z x'.
                 ~(x = y) /\
                 friend x z /\
                 friend y z /\
                 friend x x' /\
                 friend y x'
                 ==> z = x' [8];
      !mutualfriend.
          (!x y.
               ~(x = y)
               ==> friend x (mutualfriend x y) /\
                   friend y (mutualfriend x y))
          ==> (?u. !v. ~(v = u) ==> friend u v) [9]
      proof
        let mutualfriend be person->person->person;
        assume !x y.
                   ~(x = y)
                   ==> friend x (mutualfriend x y) /\
                       friend y (mutualfriend x y) [10];
        !(s :person->bool). FINITE (s :person->bool) [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [SUBSET_UNIV; FINITE_SUBSET]),6,5,4,8,10;
        (!(s :person->bool). FINITE (s :person->bool))
        ==> (?u. !v. ~(v = u) ==> friend u v) [12]
        proof
          assume !(s :person->bool). FINITE (s :person->bool) [13];
          !degree.
              (\p. CARD {q | friend p q}) = degree
              ==> (?u. !v. ~(v = u) ==> friend u v) [14]
          proof
            let degree be person->num;
            assume (\p. CARD {q | friend p q}) = degree [15];
            !x y. ~friend x y ==> degree x <= degree y [16]
            proof
              let x y be person;
              assume ~friend x y [17];
              x = y ==> degree x <= degree y [18]
              proof
                assume x = y [19];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [LE_REFL]),6,5,4,8,10,13,15,17,19;
              ~(x = y) ==> degree x <= degree y [20]
              proof
                assume ~(x = y) [21];
                !u1 u2.
                    friend x u1 /\
                    friend x u2 /\
                    mutualfriend u1 y = mutualfriend u2 y
                    ==> u1 = u2 [22]
                proof
                  let u1 u2 be person;
                  mutualfriend u1 y = mutualfriend u2 y
                  ==> friend x u2
                  ==> friend x u1
                  ==> u1 = u2 [23]
                  proof
                    assume mutualfriend u1 y = mutualfriend u2 y [24];
                    assume friend x u2 [25];
                    assume friend x u1 [26];
                    (~(x = mutualfriend u1 y) /\
                     friend x u1 /\
                     friend (mutualfriend u1 y) u1 /\
                     friend x u2 /\
                     friend (mutualfriend u1 y) u2
                     ==> u1 = u2)
                    ==> u1 = u2 [27]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,10,13,15,17,21,26,25,24;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPECL
        [parse_term "x:person";
        parse_term "(mutualfriend:person->person->person) u1 y";
        parse_term "u1:person";
        parse_term "u2:person"]))),6,5,4,8,10,13,15,17,21,26,25,24,27;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,8,10,13,15,17,21,23;
                !x' y'.
                    friend x x' /\
                    friend x y' /\
                    mutualfriend x' y = mutualfriend y' y
                    ==> x' = y' [28]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "u1:person"; parse_term "u2:person"]),6,5,4,8,10,13,15,17,21,22;
                (!x' y'.
                     x' IN {q | friend x q} /\
                     y' IN {q | friend x q} /\
                     (\u. mutualfriend u y) x' =
                     (\u. mutualfriend u y) y'
                     ==> x' = y') /\
                FINITE {q | friend x q} [29]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_ELIM_THM])),6,5,4,8,10,13,15,17,21,28;
                CARD (IMAGE (\u. mutualfriend u y) {q | friend x q}) =
                CARD {q | friend x q} [30]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_IMAGE_INJ),6,5,4,8,10,13,15,17,21,29;
                CARD {q | friend x q} =
                CARD (IMAGE (\u. mutualfriend u y) {q | friend x q}) [31]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),6,5,4,8,10,13,15,17,21,30;
                CARD {q | friend x q} <=
                CARD (IMAGE (\u. mutualfriend u y) {q | friend x q}) [32]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP_LE),6,5,4,8,10,13,15,17,21,31;
                IMAGE (\u. mutualfriend u y) {q | friend x q} SUBSET
                {q | friend y q} /\
                FINITE {q | friend y q} [33]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),6,5,4,8,10,13,15,17,21;
                CARD (IMAGE (\u. mutualfriend u y) {q | friend x q}) <=
                CARD {q | friend y q} [34]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_SUBSET),6,5,4,8,10,13,15,17,21,33;
                CARD {q | friend x q} <=
                CARD (IMAGE (\u. mutualfriend u y) {q | friend x q}) /\
                CARD (IMAGE (\u. mutualfriend u y) {q | friend x q}) <=
                CARD {q | friend y q} [35]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,8,10,13,15,17,21,32,34;
                ?n.
                    CARD {q | friend x q} <= n /\
                    n <= CARD {q | friend y q} [36]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "CARD(IMAGE (\\u. (mutualfriend:person->person->person) u y)\n                           {q | friend (x:person) q})")),6,5,4,8,10,13,15,17,21,35;
                CARD {q | friend x q} <= CARD {q | friend y q} [37]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),6,5,4,8,10,13,15,17,21,36;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "degree"),6,5,4,8,10,13,15,17,21,37;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "x:person = y")),6,5,4,8,10,13,15,17,18,20;
            (!x y. ~friend x y ==> degree x <= degree y)
            ==> (?u. !v. ~(v = u) ==> friend u v) [38]
            proof
              assume !x y. ~friend x y ==> degree x <= degree y [39];
              !x y. ~friend x y ==> degree x = degree y [40]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [LE_ANTISYM]),6,5,4,8,10,13,15,39;
              (!x y. ~friend x y ==> degree x = degree y)
              ==> (?u. !v. ~(v = u) ==> friend u v) [41]
              proof
                assume !x y. ~friend x y ==> degree x = degree y [42];
                (!u. ?v. ~(v = u) /\ ~friend u v) ==> F [43]
                proof
                  assume !u. ?v. ~(v = u) /\ ~friend u v [44];
                  !b a.
                      ~friend a b
                      ==> ~(b = a)
                      ==> (?m. !x. degree x = m) [45]
                  proof
                    let b a be person;
                    assume ~friend a b [46];
                    assume ~(b = a) [47];
                    !c. mutualfriend a b = c ==> (?m. !x. degree x = m) [48]
                    proof
                      let c be person;
                      assume mutualfriend a b = c [49];
                      !k. degree a = k ==> (?m. !x. degree x = m) [50]
                      proof
                        let k be num;
                        assume degree a = k [51];
                        degree b = k /\
                        ~friend a b /\
                        friend a c /\
                        friend b c [52]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,8,10,13,15,39,42,44,47,46,49,51;
                        friend b c
                        ==> friend a c
                        ==> degree b = k
                        ==> (!x. degree x = k) [53]
                        proof
                          assume friend b c [54];
                          assume friend a c [55];
                          assume degree b = k [56];
                          !x. ~(x = c) ==> degree x = k [57]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,8,10,13,15,39,42,44,47,46,49,51,56,55,54;
                          (!x. ~(x = c) ==> degree x = k)
                          ==> (!x. degree x = k) [58]
                          proof
                            assume !x. ~(x = c) ==> degree x = k [59];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,8,10,13,15,39,42,44,47,46,49,51,56,55,54,59;
                        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!x:person. ~(x = c) ==> degree x = (k:num)")
  ASSUME_TAC),6,5,4,8,10,13,15,39,42,44,47,46,49,51,56,55,54,57,58;
                        !x. degree x = k [60] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(degree:person->num)(b) = k /\\ ~(friend a b) /\\\n                  friend a c /\\ friend b c")
  STRIP_ASSUME_TAC),6,5,4,8,10,13,15,39,42,44,47,46,49,51,52,53;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "k:num")),6,5,4,8,10,13,15,39,42,44,47,46,49,51,60;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "k = (degree:person->num) a")),6,5,4,8,10,13,15,39,42,44,47,46,49,50;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "c = (mutualfriend:person->person->person) a b")),6,5,4,8,10,13,15,39,42,44,47,46,48;
                  ?m. !x. degree x = m [61] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "b:person") STRIP_ASSUME_TAC)
     (SPEC (parse_term "a:person")))),6,5,4,8,10,13,15,39,42,44,45;
                  !m. (!x. degree x = m) ==> F [62]
                  proof
                    let m be num;
                    assume !x. degree x = m [63];
                    !p. {q | friend p q} HAS_SIZE m [64]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [HAS_SIZE]),6,5,4,8,10,13,15,39,42,44,63;
                    (!p. {q | friend p q} HAS_SIZE m) ==> F [65]
                    proof
                      assume !p. {q | friend p q} HAS_SIZE m [66];
                      m = 0 ==> F [67]
                      proof
                        assume m = 0 [68];
                        ~(!p x. ~friend p x) [69]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,8,10,13,15,39,42,44,63,68;
                        (!p. {q | friend p q} HAS_SIZE m) ==> F [70]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [HAS_SIZE_0; EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY]),6,5,4,8,10,13,15,39,42,44,63,68,69;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!p:person. {q:person | friend p q} HAS_SIZE m")),6,5,4,8,10,13,15,39,42,44,63,66,68,70;
                      ~(m = 0) [71]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),6,5,4,8,10,13,15,39,42,44,63,66,67;
                      ~(m = 0) ==> F [72]
                      proof
                        assume ~(m = 0) [73];
                        !a. EVEN (degree a) [74]
                        proof
                          let a be person;
                          FINITE {q | friend a q} /\
                          (!x.
                               friend a x
                               ==> ~(friend a x /\
                                     friend a x /\
                                     friend x x)) /\
                          (!x y.
                               friend a x /\
                               friend a y /\
                               friend a x /\
                               friend a y /\
                               friend x y
                               ==> friend a y /\
                                   friend a x /\
                                   friend y x) /\
                          (!x.
                               friend a x
                               ==> (?!y.
                                        friend a y /\
                                        friend a x /\
                                        friend a y /\
                                        friend x y)) [75]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [HAS_SIZE]),6,5,4,8,10,13,15,39,42,44,66,73;
                          FINITE {q | friend a q} /\
                          (!x.
                               x IN {q | friend a q}
                               ==> ~(\x y.
                                         friend a x /\
                                         friend a y /\
                                         friend x y)
                                    x
                                    x) /\
                          (!x y.
                               x IN {q | friend a q} /\
                               y IN {q | friend a q} /\
                               (\x y.
                                    friend a x /\
                                    friend a y /\
                                    friend x y)
                               x
                               y
                               ==> (\x y.
                                        friend a x /\
                                        friend a y /\
                                        friend x y)
                                   y
                                   x) /\
                          (!x.
                               x IN {q | friend a q}
                               ==> (?!y.
                                        y IN {q | friend a q} /\
                                        (\x y.
                                             friend a x /\
                                             friend a y /\
                                             friend x y)
                                        x
                                        y)) [76]
                            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM])),6,5,4,8,10,13,15,39,42,44,66,73,75;
                          ?r.
                              FINITE {q | friend a q} /\
                              (!x. x IN {q | friend a q} ==> ~r x x) /\
                              (!x y.
                                   x IN {q | friend a q} /\
                                   y IN {q | friend a q} /\
                                   r x y
                                   ==> r y x) /\
                              (!x.
                                   x IN {q | friend a q}
                                   ==> (?!y.
                                            y IN {q | friend a q} /\
                                            r x y)) [77]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term "\\x y:person. friend a x /\\ friend a y /\\ friend x y")),6,5,4,8,10,13,15,39,42,44,66,73,76;
                          EVEN (CARD {q | friend a q}) [78]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ELEMENTS_PAIR_UP),6,5,4,8,10,13,15,39,42,44,66,73,77;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "degree"),6,5,4,8,10,13,15,39,42,44,66,73,78;
                        (!x. degree x = m) ==> EVEN m [79]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) ((o) SUBST1_TAC SYM) (SPEC (parse_term "a:person")))),6,5,4,8,10,13,15,39,42,44,66,73,74;
                        EVEN m [80]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!x:person. degree x = (m:num)")),6,5,4,8,10,13,15,39,42,44,63,66,73,79;
                        EVEN m ==> F [81]
                        proof
                          assume EVEN m [82];
                          !N. CARD (:person) = N ==> F [83]
                          proof
                            let N be num;
                            assume CARD (:person) = N [84];
                            !a t.
                                {q | friend a q} = t
                                ==> N = m * (m - 1) + 1 [85]
                            proof
                              let a be person;
                              let t be person->bool;
                              assume {q | friend a q} = t [86];
                              FINITE t /\ CARD t = m [87]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [HAS_SIZE]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86;
                              CARD t = m
                              ==> FINITE t
                              ==> N = m * (m - 1) + 1 [88]
                              proof
                                assume CARD t = m [89];
                                assume FINITE t [90];
                                !u.
                                    (\b.
                                         {c | friend b c /\
                                              ~(c IN a INSERT t)}) =
                                    u
                                    ==> N = m * (m - 1) + 1 [91]
                                proof
                                  let u be person->person->bool;
                                  assume (\b.
                                              {c | friend b c /\
                                                   ~(c IN a INSERT t)}) =
                                         u [92];
                                  !x.
                                      (x = a \/ friend a x) \/
                                      (?t'.
                                           (?b.
                                                friend a b /\
                                                t' =
                                                {c | friend b c /\
                                                     ~(c IN a INSERT t)}) /\
                                           x IN t') [93]
                                  proof
                                    let x be person;
                                    ~friend a x
                                    ==> ~(x = a)
                                    ==> (?t'.
                                             (?b.
                                                  friend a b /\
                                                  t' =
                                                  {c | friend b c /\
                                                       ~(c IN
                                                         a INSERT t)}) /\
                                             x IN t') [94]
                                    proof
                                      assume ~friend a x [95];
                                      assume ~(x = a) [96];
                                      friend a (mutualfriend a x) /\
                                      friend (mutualfriend a x) x /\
                                      ~(x = a) /\
                                      ~friend a x [97]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,96,95;
                                      friend a (mutualfriend a x) /\
                                      friend (mutualfriend a x) x /\
                                      ~(x = a) /\
                                      ~(x IN {q | friend a q}) [98]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,96,95,97;
                                      friend a (mutualfriend a x) /\
                                      friend (mutualfriend a x) x /\
                                      ~(x = a) /\
                                      ~(x IN t) [99]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "t"),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,96,95,98;
                                      ?b.
                                          friend a b /\
                                          friend b x /\
                                          ~(x = a) /\
                                          ~(x IN t) [100]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "mutualfriend (a:person) (x:person) :person")),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,96,95,99;
                                      ?b.
                                          friend a b /\
                                          x IN
                                          {c | friend b c /\
                                               ~(c IN a INSERT t)} [101]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; IN_INSERT; DE_MORGAN_THM]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,96,95,100;
                                      ?b t'.
                                          t' =
                                          {c | friend b c /\
                                               ~(c IN a INSERT t)} /\
                                          friend a b /\
                                          x IN t' [102]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [UNWIND_THM2]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,96,95,101;
                                      ?t' b.
                                          t' =
                                          {c | friend b c /\
                                               ~(c IN a INSERT t)} /\
                                          friend a b /\
                                          x IN t' [103]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SWAP_EXISTS_THM]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,96,95,102;
                                      ?t' b.
                                          (friend a b /\
                                           t' =
                                           {c | friend b c /\
                                                ~(c IN a INSERT t)}) /\
                                          x IN t' [104]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "(a /\\ b) /\\ c <=> b /\\ a /\\ c")]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,96,95,103;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_AND_EXISTS_THM]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,96,95,104;
                                    ~(x = a) /\ ~friend a x
                                    ==> (?t'.
                                             (?b.
                                                  friend a b /\
                                                  t' =
                                                  {c | friend b c /\
                                                       ~(c IN
                                                         a INSERT t)}) /\
                                             x IN t') [105]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,94;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(~a /\\ ~b ==> c) ==> (a \\/ b) \\/ c"))),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,105;
                                  !x.
                                      (x = a \/ x IN {q | friend a q}) \/
                                      (?t'.
                                           t' IN
                                           {{c | friend b c /\
                                                 ~(c IN a INSERT t)} | b | 
                                           b IN
                                           {q | friend a q}} /\
                                           x IN t') [106]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,93;
                                  !x.
                                      (x = a \/ x IN t) \/
                                      (?t'.
                                           t' IN {u b | b IN t} /\
                                           x IN t') [107]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["t"; "u"]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,106;
                                  (:person) =
                                  a INSERT t UNION
                                  UNIONS {u b | b IN t} [108]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_INSERT; IN_UNIV; IN_UNION; IN_UNIONS]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,107;
                                  m = 1
                                  ==> EVEN m
                                  ==> m - 1 = 1 + m - 2 [109]
                                  proof
                                    assume m = 1 [110];
                                  qed
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ARITH]),6,5,4,8,10,13,15,39,42,44,63,66,73,84,86,90,89,92,110;
                                  ~(m = 1)
                                  ==> EVEN m
                                  ==> m - 1 = 1 + m - 2 [111]
                                  proof
                                    assume ~(m = 1) [112];
                                    EVEN m ==> m - 1 = 1 + m - 2 [113]
                                    proof
                                      assume EVEN m [114];
                                      ~(m = 1)
                                      ==> ~(m = 0)
                                      ==> m - 1 = 1 + m - 2 [115]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),6,5,4,8,10,13,15,39,42,44,63,66,84,86,90,89,92,114;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC [parse_term "~(m = 0)"; parse_term "~(m = 1)"]),6,5,4,8,10,13,15,39,42,44,63,66,73,84,86,90,89,92,112,114,115;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),6,5,4,8,10,13,15,39,42,44,63,66,73,84,86,90,89,92,112,113;
                                  EVEN m ==> m - 1 = 1 + m - 2 [116]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "m = 1")),6,5,4,8,10,13,15,39,42,44,63,66,73,84,86,90,89,92,109,111;
                                  m - 1 = 1 + m - 2 [117]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "EVEN m")),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,116;
                                  m * (m - 1) = m * (1 + m - 2) [118]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,117;
                                  m * (m - 1) + 1 =
                                  (m + 1) + m * (m - 2) [119]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC
  [ARITH_RULE (parse_term "a + 1 = (m + 1) + m * c <=> a = m * (1 + c)")]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,118;
                                  m + 1 =
                                  (if friend a a then m else m + 1) [120]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92;
                                  m + 1 =
                                  (if a IN {q | friend a q}
                                   then m
                                   else m + 1) [121]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,120;
                                  m + 1 = (if a IN t then m else m + 1) [122]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "t"),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,121;
                                  m + 1 = CARD (a INSERT t) [123]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CARD_CLAUSES; ADD1]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,122;
                                  t HAS_SIZE m [124]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [HAS_SIZE]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92;
                                  !b. b IN t ==> u b HAS_SIZE m - 2 [125]
                                  proof
                                    let b be person;
                                    assume b IN t [126];
                                    friend a b ==> u b HAS_SIZE m - 2 [127]
                                    proof
                                      assume friend a b [128];
                                      !x.
                                          (friend b x /\
                                           ~(x = a \/ friend a x)) =
                                          ((friend x b /\ ~(x = a)) /\
                                           ~(x = mutualfriend a b)) [129]
                                      proof
                                        let x be person;
                                        (~(a = b) /\
                                         friend a (mutualfriend a b) /\
                                         friend b (mutualfriend a b) /\
                                         friend a x /\
                                         friend b x
                                         ==> mutualfriend a b = x)
                                        ==> (friend b x /\
                                             ~(x = a \/ friend a x)) =
                                            ((friend x b /\ ~(x = a)) /\
                                             ~(x = mutualfriend a b)) [130]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,126,128;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPECL
        [parse_term "a:person";
        parse_term "b:person";
        parse_term "(mutualfriend:person->person->person) a b";
        parse_term "x:person"]))),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,126,128,130;
                                      {c | friend b c /\
                                           ~(c IN
                                             a INSERT {q | friend a q})} =
                                      {q | friend q b} DELETE
                                      a DELETE
                                      mutualfriend a b [131]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_INSERT; IN_DELETE; IN_ELIM_THM]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,126,128,129;
                                      u b =
                                      {q | friend q b} DELETE
                                      a DELETE
                                      mutualfriend a b [132]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["u"; "t"]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,126,128,131;
                                      friend (mutualfriend a b) b /\
                                      ~(mutualfriend a b = a)
                                      ==> (if friend a b
                                           then CARD {q | friend q b} -
                                                1
                                           else CARD {q | friend q b}) -
                                          1 =
                                          m - 2 [133]
                                      proof
                                        assume friend
                                               (mutualfriend a b)
                                               b /\
                                               ~(mutualfriend a b = a) [134];
                                        {q | friend q b} =
                                        {q | friend b q} [135]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,126,128,134;
                                        CARD {q | friend b q} - 2 =
                                        m - 2 [136]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [HAS_SIZE]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,126,128,134;
                                        (if friend a b
                                         then CARD {q | friend b q} - 1
                                         else CARD {q | friend b q}) -
                                        1 =
                                        m - 2 [137]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ARITH_RULE (parse_term "m - 1 - 1 = m - 2")]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,126,128,134,136;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "{q:person | friend q (b:person)} = {q | friend b q}")
  SUBST1_TAC),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,126,128,134,135,137;
                                      ~(friend (mutualfriend a b) b /\
                                        ~(mutualfriend a b = a))
                                      ==> (if friend a b
                                           then CARD {q | friend q b} -
                                                1
                                           else CARD {q | friend q b}) =
                                          m - 2 [138]
                                      proof
                                        assume ~(friend
                                                 (mutualfriend a b)
                                                 b /\
                                                 ~(mutualfriend a b =
                                                   a)) [139];
                                      qed
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,126,128,139;
                                      (if friend (mutualfriend a b) b /\
                                          ~(mutualfriend a b = a)
                                       then (if friend a b
                                             then CARD {q | friend q b} -
                                                  1
                                             else CARD {q | friend q b}) -
                                            1
                                       else if friend a b
                                            then CARD {q | friend q b} -
                                                 1
                                            else CARD {q | friend q b}) =
                                      m - 2 [140]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,126,128,133,138;
                                      (if mutualfriend a b IN
                                          {q | friend q b} DELETE a
                                       then (if a IN {q | friend q b}
                                             then CARD {q | friend q b} -
                                                  1
                                             else CARD {q | friend q b}) -
                                            1
                                       else if a IN {q | friend q b}
                                            then CARD {q | friend q b} -
                                                 1
                                            else CARD {q | friend q b}) =
                                      m - 2 [141]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; IN_DELETE]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,126,128,140;
                                      {q | friend q b} DELETE
                                      a DELETE
                                      mutualfriend a b HAS_SIZE
                                      m - 2 [142]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CARD_DELETE; HAS_SIZE]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,126,128,141;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "u (b:person) =\n        {q:person | friend q b} DELETE a DELETE (mutualfriend a b)")
  SUBST1_TAC),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,126,128,132,142;
                                    b IN {q | friend a q}
                                    ==> u b HAS_SIZE m - 2 [143]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,126,127;
                                    b IN t ==> u b HAS_SIZE m - 2 [144]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "t"),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,126,143;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (ASSUME (parse_term "(b:person) IN t"))),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,126,144;
                                  !b y.
                                      friend a b /\
                                      friend a y /\
                                      ~(b = y)
                                      ==> (!x.
                                               ~((friend b x /\
                                                  ~(x = a \/
                                                    friend a x)) /\
                                                 friend y x /\
                                                 ~(x = a \/ friend a x))) [145]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92;
                                  !b y.
                                      b IN {q | friend a q} /\
                                      y IN {q | friend a q} /\
                                      ~(b = y)
                                      ==> (!x.
                                               ~((friend b x /\
                                                  ~(x = a \/
                                                    x IN
                                                    {q | friend a q})) /\
                                                 friend y x /\
                                                 ~(x = a \/
                                                   x IN
                                                   {q | friend a q}))) [146]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,145;
                                  !b y.
                                      b IN t /\ y IN t /\ ~(b = y)
                                      ==> (!x.
                                               ~((friend b x /\
                                                  ~(x = a \/ x IN t)) /\
                                                 friend y x /\
                                                 ~(x = a \/ x IN t))) [147]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "t"),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,146;
                                  !b y.
                                      b IN t /\ y IN t /\ ~(b = y)
                                      ==> (!x.
                                               (x IN
                                                {c | friend b c /\
                                                     ~(c IN a INSERT t)} /\
                                                x IN
                                                {c | friend y c /\
                                                     ~(c IN a INSERT t)}) =
                                               (x IN {})) [148]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_IN_EMPTY; IN_ELIM_THM; IN_INSERT]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,147;
                                  !b y.
                                      b IN t /\ y IN t /\ ~(b = y)
                                      ==> DISJOINT
                                          {c | friend b c /\
                                               ~(c IN a INSERT t)}
                                          {c | friend y c /\
                                               ~(c IN a INSERT t)} [149]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [DISJOINT; EXTENSION; IN_INTER]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,148;
                                  !b y.
                                      b IN t /\ y IN t /\ ~(b = y)
                                      ==> DISJOINT (u b) (u y) [150]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "u"),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,149;
                                  (!b. b IN t ==> u b HAS_SIZE m - 2) /\
                                  (!b y.
                                       b IN t /\ y IN t /\ ~(b = y)
                                       ==> DISJOINT (u b) (u y)) [151]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,125,150;
                                  t HAS_SIZE m /\
                                  (!b. b IN t ==> u b HAS_SIZE m - 2) /\
                                  (!b y.
                                       b IN t /\ y IN t /\ ~(b = y)
                                       ==> DISJOINT (u b) (u y)) [152]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,124,151;
                                  UNIONS {u b | b IN t} HAS_SIZE
                                  m * (m - 2) [153]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HAS_SIZE_UNIONS),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,152;
                                  !x.
                                      ~((x = a \/ friend a x) /\
                                        (?b.
                                             friend a b /\
                                             friend b x /\
                                             ~(x = a \/ friend a x))) [154]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92;
                                  !x.
                                      ~((x = a \/
                                         x IN {q | friend a q}) /\
                                        (?b.
                                             b IN {q | friend a q} /\
                                             x IN
                                             {c | friend b c /\
                                                  ~(c IN
                                                    a INSERT
                                                    {q | friend a q})})) [155]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; IN_INSERT]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,154;
                                  !x.
                                      ~((x = a \/ x IN t) /\
                                        (?b. b IN t /\ x IN u b)) [156]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["u"; "t"]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,155;
                                  !x.
                                      ~((x = a \/ x IN t) /\
                                        (?b t'.
                                             t' = u b /\
                                             b IN t /\
                                             x IN t')) [157]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [UNWIND_THM2]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,156;
                                  !x.
                                      ~((x = a \/ x IN t) /\
                                        (?t' b.
                                             t' = u b /\
                                             b IN t /\
                                             x IN t')) [158]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SWAP_EXISTS_THM]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,157;
                                  !x.
                                      ~((x = a \/ x IN t) /\
                                        (?t' b.
                                             (b IN t /\ t' = u b) /\
                                             x IN t')) [159]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "(a /\\ b) /\\ c <=> b /\\ a /\\ c")]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,158;
                                  !x.
                                      ~((x = a \/ x IN t) /\
                                        (?t'.
                                             t' IN {u b | b IN t} /\
                                             x IN t')) [160]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; LEFT_AND_EXISTS_THM]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,159;
                                  a INSERT t INTER
                                  UNIONS {u b | b IN t} =
                                  {} [161]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_INSERT; IN_INTER; NOT_IN_EMPTY; IN_UNIONS]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,160;
                                  FINITE (a INSERT t) /\
                                  FINITE (UNIONS {u b | b IN t}) /\
                                  a INSERT t INTER
                                  UNIONS {u b | b IN t} =
                                  {} [162]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,161;
                                  CARD
                                  (a INSERT t UNION
                                   UNIONS {u b | b IN t}) =
                                  CARD (a INSERT t) +
                                  CARD (UNIONS {u b | b IN t}) [163]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_UNION),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,162;
                                  FINITE (UNIONS {u b | b IN t}) /\
                                  CARD (UNIONS {u b | b IN t}) =
                                  m * (m - 2)
                                  ==> CARD
                                      (a INSERT t UNION
                                       UNIONS {u b | b IN t}) =
                                      CARD (a INSERT t) + m * (m - 2) [164]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) ((o) SUBST1_TAC SYM) CONJUNCT2)),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,163;
                                  UNIONS {u b | b IN t} HAS_SIZE
                                  m * (m - 2)
                                  ==> CARD
                                      (a INSERT t UNION
                                       UNIONS {u b | b IN t}) =
                                      CARD (a INSERT t) + m * (m - 2) [165]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HAS_SIZE]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,164;
                                  CARD
                                  (a INSERT t UNION
                                   UNIONS {u b | b IN t}) =
                                  CARD (a INSERT t) + m * (m - 2) [166] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "UNIONS {u b :person->bool | (b:person) IN t} HAS_SIZE m * (m - 2)")
  MP_TAC),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,153,165;
                                  CARD
                                  (a INSERT t UNION
                                   UNIONS {u b | b IN t}) =
                                  (m + 1) + m * (m - 2) [167]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "m + 1 = CARD((a:person) INSERT t)") SUBST1_TAC),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,123,166;
                                  CARD
                                  (a INSERT t UNION
                                   UNIONS {u b | b IN t}) =
                                  m * (m - 1) + 1 [168]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "m * (m - 1) + 1 = (m + 1) + m * (m - 2)")
  SUBST1_TAC),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,119,167;
                                  CARD (:person) = m * (m - 1) + 1 [169]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "(:person) = (a INSERT t) UNION UNIONS {u(b) | b IN t}")
  SUBST1_TAC),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,108,168;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "N"),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,92,169;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "u = \\b:person. {c:person | friend b c /\\ ~(c IN (a INSERT t))}")),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,90,89,91;
                            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "FINITE(t:person->bool) /\\ CARD t = m")
  STRIP_ASSUME_TAC),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,86,87,88;
                            N = m * (m - 1) + 1 [170]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "t = {q:person | friend (a:person) q}")),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,85;
                            N = m * (m - 1) + 1 ==> F [171]
                            proof
                              assume N = m * (m - 1) + 1 [172];
                              N = 2 * (2 - 1) + 1
                              ==> CARD (:person) = N
                              ==> EVEN 2
                              ==> ~(2 = 0)
                              ==> (!p. {q | friend p q} HAS_SIZE 2)
                              ==> (!x. degree x = 2)
                              ==> F [173]
                              proof
                                assume N = 2 * (2 - 1) + 1 [174];
                                assume CARD (:person) = N [175];
                                assume EVEN 2 [176];
                                assume ~(2 = 0) [177];
                                assume !p. {q | friend p q} HAS_SIZE 2 [178];
                                assume !x. degree x = 2 [179];
                                N = 3
                                ==> CARD (:person) = N
                                ==> T
                                ==> T
                                ==> F [180]
                                proof
                                  assume N = 3 [181];
                                  assume CARD (:person) = N [182];
                                  assume T [183];
                                  assume T [184];
                                  (:person) HAS_SIZE 3 [185]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [HAS_SIZE]),6,5,4,8,10,13,15,39,42,44,179,178,184,184,182,181;
                                  !a b c.
                                      ~(~(b = c) /\
                                        ~(a = b) /\
                                        ~(a = c) /\
                                        (:person) = {a, b, c}) [186]
                                  proof
                                    let a b c be person;
                                    (!x. x = a \/ x = b \/ x = c)
                                    ==> ~(a = c)
                                    ==> ~(a = b)
                                    ==> ~(b = c)
                                    ==> F [187]
                                    proof
                                      assume !x.
                                                 x = a \/
                                                 x = b \/
                                                 x = c [188];
                                      assume ~(a = c) [189];
                                      assume ~(a = b) [190];
                                      assume ~(b = c) [191];
                                      !x y.
                                          ~(x = y) /\
                                          (!x'.
                                               friend a x' =
                                               (x' = x \/ x' = y))
                                          ==> (!v.
                                                   ~(~(v = a) /\
                                                     ~friend a v)) [192]
                                      proof
                                        let x y be person;
                                        (!x'.
                                             friend a x' =
                                             (x' = x \/ x' = y))
                                        ==> ~(x = y)
                                        ==> (!v.
                                                 ~(~(v = a) /\
                                                   ~friend a v)) [193]
                                        proof
                                          assume !x'.
                                                     friend a x' =
                                                     (x' = x \/ x' = y) [194];
                                          assume ~(x = y) [195];
                                          !z.
                                              ~(~(z = a) /\
                                                ~friend a z) [196]
                                          proof
                                            let z be person;
                                            z = a \/ z = b \/ z = c
                                            ==> y = a \/ y = b \/ y = c
                                            ==> x = a \/ x = b \/ x = c
                                            ==> ~(~(z = a) /\
                                                  ~friend a z) [197]
                                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,8,10,13,15,39,42,179,184,184,182,181,191,190,189,195,194;
                                            (!x.
                                                 x = a \/
                                                 x = b \/
                                                 x = c)
                                            ==> ~(~(z = a) /\
                                                  ~friend a z) [198]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (fun th ->
     MAP_EVERY (fun x -> MP_TAC (SPEC x th))
       [parse_term "x:person"; parse_term "y:person"; parse_term "z:person"])),6,5,4,8,10,13,15,39,42,179,184,184,182,181,191,190,189,195,194,197;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!x:person. x = a \\/ x = b \\/ x = c")),6,5,4,8,10,13,15,39,42,179,184,184,182,181,191,190,189,188,195,194,198;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "z:person")),6,5,4,8,10,13,15,39,42,179,184,184,182,181,191,190,189,188,195,194,196;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,8,10,13,15,39,42,179,184,184,182,181,191,190,189,188,193;
                                      !a' a''.
                                          ~(a' = a'') /\
                                          (!x.
                                               friend a x =
                                               (x = a' \/ x = a''))
                                          ==> (!v.
                                                   ~(~(v = a) /\
                                                     ~friend a v)) [199]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "x:person"; parse_term "y:person"]),6,5,4,8,10,13,15,39,42,179,184,184,182,181,191,190,189,188,192;
                                      (?a' a''.
                                           ~(a' = a'') /\
                                           (!x.
                                                friend a x =
                                                (x = a' \/ x = a'')))
                                      ==> (!v.
                                               ~(~(v = a) /\
                                                 ~friend a v)) [200]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),6,5,4,8,10,13,15,39,42,179,184,184,182,181,191,190,189,188,199;
                                      (?a' a''.
                                           ~(a' = a'') /\
                                           {q | friend a q} = {a', a''})
                                      ==> (!v.
                                               ~(~(v = a) /\
                                                 ~friend a v)) [201]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY]),6,5,4,8,10,13,15,39,42,179,184,184,182,181,191,190,189,188,200;
                                      {q | friend a q} HAS_SIZE 2
                                      ==> (!v.
                                               ~(~(v = a) /\
                                                 ~friend a v)) [202]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (LAND_CONV HAS_SIZE_CONV)),6,5,4,8,10,13,15,39,42,179,184,184,182,181,191,190,189,188,201;
                                      (!p. {q | friend p q} HAS_SIZE 2)
                                      ==> (!v.
                                               ~(~(v = a) /\
                                                 ~friend a v)) [203]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "a:person")))),6,5,4,8,10,13,15,39,42,179,184,184,182,181,191,190,189,188,202;
                                      !v. ~(~(v = a) /\ ~friend a v) [204]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!p:person. {q:person | friend p q} HAS_SIZE 2")),6,5,4,8,10,13,15,39,42,179,178,184,184,182,181,191,190,189,188,203;
                                      ?u.
                                          !v.
                                              ~(~(v = u) /\
                                                ~friend u v) [205]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "a:person")),6,5,4,8,10,13,15,39,42,179,178,184,184,182,181,191,190,189,188,204;
                                      (!u. ?v. ~(v = u) /\ ~friend u v)
                                      ==> F [206]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_FORALL_THM; NOT_EXISTS_THM]),6,5,4,8,10,13,15,39,42,179,178,184,184,182,181,191,190,189,188,205;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!u:person. ?v:person. ~(v = u) /\\ ~friend u v")),6,5,4,8,10,13,15,39,42,44,179,178,184,184,182,181,191,190,189,188,206;
                                    ~(~(b = c) /\
                                      ~(a = b) /\
                                      ~(a = c) /\
                                      (!x. x = a \/ x = b \/ x = c)) [207]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,8,10,13,15,39,42,44,179,178,184,184,182,181,187;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_UNIV; IN_INSERT; NOT_IN_EMPTY]),6,5,4,8,10,13,15,39,42,44,179,178,184,184,182,181,207;
                                  !a a' a''.
                                      ~(~(a' = a'') /\
                                        ~(a = a') /\
                                        ~(a = a'') /\
                                        (:person) = {a, a', a''}) [208]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "a:person"; parse_term "b:person"; parse_term "c:person"]),6,5,4,8,10,13,15,39,42,44,179,178,184,184,182,181,186;
                                  (?a a' a''.
                                       ~(a' = a'') /\
                                       ~(a = a') /\
                                       ~(a = a'') /\
                                       (:person) = {a, a', a''})
                                  ==> F [209]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_EXISTS_THM]),6,5,4,8,10,13,15,39,42,44,179,178,184,184,182,181,208;
                                  (:person) HAS_SIZE 3 ==> F [210]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (LAND_CONV HAS_SIZE_CONV)),6,5,4,8,10,13,15,39,42,44,179,178,184,184,182,181,209;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(:person) HAS_SIZE 3") MP_TAC),6,5,4,8,10,13,15,39,42,44,179,178,184,184,182,181,185,210;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (CONV_RULE NUM_REDUCE_CONV)),6,5,4,8,10,13,15,39,42,44,179,178,177,176,175,174,180;
                              ~(m = 2) [211]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,173;
                              ~(m = 2) ==> F [212]
                              proof
                                assume ~(m = 2) [213];
                                ~(m = 2) ==> ~(m - 1 = 1) [214]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172;
                                ~(m - 1 = 1) [215]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(m = 2)")),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,214;
                                !p.
                                    num_divides p (m - 1)
                                    ==> prime p
                                    ==> F [216]
                                proof
                                  let p be num;
                                  assume num_divides p (m - 1) [217];
                                  assume prime p [218];
                                  ~num_divides p 1 [219]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIVIDES_ONE; PRIME_1]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217;
                                  FINITE (:person) /\
                                  prime p /\
                                  (!x. ~friend x x) [220]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217;
                                  num_divides p
                                  (CARD {x | cycle friend p x}) [221]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CYCLES_PRIME_LEMMA),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,220;
                                  num_divides 2 (m - 1)
                                  ==> prime 2
                                  ==> F [222]
                                  proof
                                    assume num_divides 2 (m - 1) [223];
                                    assume prime 2 [224];
                                    ~(m = 0) ==> m = m - 1 + 1 [225]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),6,5,4,8,10,13,15,39,42,44,63,66,84,172,213,224,223;
                                    m = m - 1 + 1 [226]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(m = 0)")),6,5,4,8,10,13,15,39,42,44,63,66,73,84,172,213,224,223,225;
                                    num_divides 2 (m - 1) /\
                                    m = m - 1 + 1 [227]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,8,10,13,15,39,42,44,63,66,73,84,172,213,224,223,226;
                                    ?q. num_divides 2 q /\ m = q + 1 [228]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "m - 1")),6,5,4,8,10,13,15,39,42,44,63,66,73,84,172,213,224,223,227;
                                    num_divides 2 m ==> num_divides 2 1 [229]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (NUMBER_RULE
     (parse_term
        "!q. t divides q /\\ m = q + 1 ==> t divides m ==> t divides w"))),6,5,4,8,10,13,15,39,42,44,63,66,73,84,172,213,224,223,228;
                                    num_divides 2 1 = F
                                    ==> num_divides 2 m
                                    ==> F [230]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONTRAPOS_THM]),6,5,4,8,10,13,15,39,42,44,63,66,73,84,172,213,224,223,229;
                                    num_divides 2 m ==> F [231]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (DIVIDES_CONV (parse_term "2 divides 1"))),6,5,4,8,10,13,15,39,42,44,63,66,73,84,172,213,224,223,230;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [GSYM DIVIDES_2]))),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,224,223,231;
                                  ~(p = 2) [232]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,222;
                                  2 <= p /\ ~(p = 2) [233]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [PRIME_GE_2]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,232;
                                  3 <= p [234]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "2 <= p /\\ ~(p = 2) ==> 3 <= p"))),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,233;
                                  3 <= p
                                  ==> CARD {x | cycle friend p x} =
                                      (m - 1 + 1) *
                                      CARD
                                      {x | path friend (p - 2) x /\
                                           x (p - 2) = x 0} +
                                      CARD
                                      {x | path friend (p - 2) x /\
                                           ~(x (p - 2) = x 0)} /\
                                      CARD
                                      {x | path friend (p - 2) x /\
                                           x (p - 2) = x 0} +
                                      CARD
                                      {x | path friend (p - 2) x /\
                                           ~(x (p - 2) = x 0)} =
                                      ((m - 1 + 1) * (m - 1) + 1) *
                                      m EXP (p - 2) [235]
                                  proof
                                    assume 3 <= p [236];
                                    FINITE (:person) /\ ~(p = 0) [237]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_0]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,236;
                                    p = p - 2 + 2 [238]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_GE_2; SUB_ADD]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,236;
                                    (:person) HAS_SIZE m * (m - 1) + 1 [239]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [HAS_SIZE]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,236;
                                    3 <= p ==> ~(p - 2 = 0) [240]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217;
                                    ~(p - 2 = 0) [241]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "3 <= p")),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,236,240;
                                    !x y.
                                        ~(x = y)
                                        ==> (?!z.
                                                 friend x z /\
                                                 friend z y) [242]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,236;
                                    ~(p - 2 = 0) /\
                                    (!x y.
                                         ~(x = y)
                                         ==> (?!z.
                                                  friend x z /\
                                                  friend z y)) [243]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,236,241,242;
                                    (:person) HAS_SIZE m * (m - 1) + 1 /\
                                    ~(p - 2 = 0) /\
                                    (!x y.
                                         ~(x = y)
                                         ==> (?!z.
                                                  friend x z /\
                                                  friend z y)) [244]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,236,239,243;
                                    (:person) HAS_SIZE N /\
                                    ~(p - 2 = 0) /\
                                    ~(m = 0) /\
                                    (!x. {y | friend x y} HAS_SIZE m) /\
                                    (!x y. friend x y ==> friend y x) /\
                                    (!x y.
                                         ~(x = y)
                                         ==> (?!z.
                                                  friend x z /\
                                                  friend z y)) [245]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,236,244;
                                    ?N.
                                        (:person) HAS_SIZE N /\
                                        ~(p - 2 = 0) /\
                                        ~(m = 0) /\
                                        (!x.
                                             {y | friend x y} HAS_SIZE
                                             m) /\
                                        (!x y.
                                             friend x y ==> friend y x) /\
                                        (!x y.
                                             ~(x = y)
                                             ==> (?!z.
                                                      friend x z /\
                                                      friend z y)) [246]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "N:num")),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,236,245;
                                    {x | path friend (p - 2 + 2) x /\
                                         x (p - 2 + 2) = x 0} HAS_SIZE
                                    m *
                                    CARD
                                    {x | path friend (p - 2) x /\
                                         x (p - 2) = x 0} +
                                    CARD
                                    {x | path friend (p - 2) x /\
                                         ~(x (p - 2) = x 0)} [247]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_PATHCYCLES_STEP),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,236,246;
                                    {x | path friend p x /\ x p = x 0} HAS_SIZE
                                    m *
                                    CARD
                                    {x | path friend (p - 2) x /\
                                         x (p - 2) = x 0} +
                                    CARD
                                    {x | path friend (p - 2) x /\
                                         ~(x (p - 2) = x 0)} [248]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "p = (p - 2) + 2")
  (fun th -> GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [th])),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,236,238,247;
                                    CARD
                                    {x | path friend p x /\ x p = x 0} =
                                    m *
                                    CARD
                                    {x | path friend (p - 2) x /\
                                         x (p - 2) = x 0} +
                                    CARD
                                    {x | path friend (p - 2) x /\
                                         ~(x (p - 2) = x 0)} [249]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HAS_SIZE_CARD),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,236,248;
                                    FINITE {x | cycle friend p x} /\
                                    CARD {x | cycle friend p x} =
                                    CARD
                                    {x | path friend p x /\ x p = x 0}
                                    ==> CARD
                                        {x | path friend p x /\
                                             x p = x 0} =
                                        m *
                                        CARD
                                        {x | path friend (p - 2) x /\
                                             x (p - 2) = x 0} +
                                        CARD
                                        {x | path friend (p - 2) x /\
                                             ~(x (p - 2) = x 0)} [250]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,236,249;
                                    {x | cycle friend p x} HAS_SIZE
                                    CARD
                                    {x | path friend p x /\ x p = x 0}
                                    ==> CARD {x | cycle friend p x} =
                                        m *
                                        CARD
                                        {x | path friend (p - 2) x /\
                                             x (p - 2) = x 0} +
                                        CARD
                                        {x | path friend (p - 2) x /\
                                             ~(x (p - 2) = x 0)} [251]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [HAS_SIZE]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,236,250;
                                    (FINITE (:person) /\ ~(p = 0)
                                     ==> {x | cycle friend p x} HAS_SIZE
                                         CARD
                                         {x | path friend p x /\
                                              x p = x 0})
                                    ==> CARD {x | cycle friend p x} =
                                        m *
                                        CARD
                                        {x | path friend (p - 2) x /\
                                             x (p - 2) = x 0} +
                                        CARD
                                        {x | path friend (p - 2) x /\
                                             ~(x (p - 2) = x 0)} [252]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,236,237,251;
                                    CARD {x | cycle friend p x} =
                                    m *
                                    CARD
                                    {x | path friend (p - 2) x /\
                                         x (p - 2) = x 0} +
                                    CARD
                                    {x | path friend (p - 2) x /\
                                         ~(x (p - 2) = x 0)} [253]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "friend:person->person->bool"; parse_term "p:num"]
     HAS_SIZE_CYCLES)),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,236,252;
                                    (:person) HAS_SIZE N /\
                                    (!x. {y | friend x y} HAS_SIZE m) [254]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [HAS_SIZE]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,236;
                                    {x | path friend (p - 2) x /\
                                         x (p - 2) = x 0} INTER
                                    {x | path friend (p - 2) x /\
                                         ~(x (p - 2) = x 0)} =
                                    {} /\
                                    {x | path friend (p - 2) x /\
                                         x (p - 2) = x 0} UNION
                                    {x | path friend (p - 2) x /\
                                         ~(x (p - 2) = x 0)} =
                                    {x | path friend (p - 2) x} [255]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,236;
                                    FINITE {x | path friend (p - 2) x} /\
                                    {x | path friend (p - 2) x /\
                                         x (p - 2) = x 0} INTER
                                    {x | path friend (p - 2) x /\
                                         ~(x (p - 2) = x 0)} =
                                    {} /\
                                    {x | path friend (p - 2) x /\
                                         x (p - 2) = x 0} UNION
                                    {x | path friend (p - 2) x /\
                                         ~(x (p - 2) = x 0)} =
                                    {x | path friend (p - 2) x} [256]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_PATHS]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,236,255;
                                    CARD
                                    {x | path friend (p - 2) x /\
                                         x (p - 2) = x 0} +
                                    CARD
                                    {x | path friend (p - 2) x /\
                                         ~(x (p - 2) = x 0)} =
                                    CARD {x | path friend (p - 2) x} [257]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_UNION_EQ),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,236,256;
                                    FINITE {x | path friend (p - 2) x} /\
                                    CARD {x | path friend (p - 2) x} =
                                    (m * (m - 1) + 1) * m EXP (p - 2)
                                    ==> CARD
                                        {x | path friend (p - 2) x /\
                                             x (p - 2) = x 0} +
                                        CARD
                                        {x | path friend (p - 2) x /\
                                             ~(x (p - 2) = x 0)} =
                                        (m * (m - 1) + 1) *
                                        m EXP (p - 2) [258]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) ((o) SUBST1_TAC SYM) CONJUNCT2)),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,236,257;
                                    {x | path friend (p - 2) x} HAS_SIZE
                                    N * m EXP (p - 2)
                                    ==> CARD
                                        {x | path friend (p - 2) x /\
                                             x (p - 2) = x 0} +
                                        CARD
                                        {x | path friend (p - 2) x /\
                                             ~(x (p - 2) = x 0)} =
                                        (m * (m - 1) + 1) *
                                        m EXP (p - 2) [259]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [HAS_SIZE]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,236,258;
                                    ((:person) HAS_SIZE N /\
                                     (!x. {y | friend x y} HAS_SIZE m)
                                     ==> {x | path friend (p - 2) x} HAS_SIZE
                                         N * m EXP (p - 2))
                                    ==> CARD
                                        {x | path friend (p - 2) x /\
                                             x (p - 2) = x 0} +
                                        CARD
                                        {x | path friend (p - 2) x /\
                                             ~(x (p - 2) = x 0)} =
                                        (m * (m - 1) + 1) *
                                        m EXP (p - 2) [260]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,236,254,259;
                                    CARD
                                    {x | path friend (p - 2) x /\
                                         x (p - 2) = x 0} +
                                    CARD
                                    {x | path friend (p - 2) x /\
                                         ~(x (p - 2) = x 0)} =
                                    (m * (m - 1) + 1) * m EXP (p - 2) [261]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "N:num";
     parse_term "m:num";
     parse_term "friend:person->person->bool";
     parse_term "p - 2"] HAS_SIZE_PATHS)),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,236,260;
                                    CARD {x | cycle friend p x} =
                                    m *
                                    CARD
                                    {x | path friend (p - 2) x /\
                                         x (p - 2) = x 0} +
                                    CARD
                                    {x | path friend (p - 2) x /\
                                         ~(x (p - 2) = x 0)} /\
                                    CARD
                                    {x | path friend (p - 2) x /\
                                         x (p - 2) = x 0} +
                                    CARD
                                    {x | path friend (p - 2) x /\
                                         ~(x (p - 2) = x 0)} =
                                    (m * (m - 1) + 1) * m EXP (p - 2) [262]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,236,253,261;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "~(m = 0) ==> m - 1 + 1 = m")]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,236,262;
                                  CARD {x | cycle friend p x} =
                                  (m - 1 + 1) *
                                  CARD
                                  {x | path friend (p - 2) x /\
                                       x (p - 2) = x 0} +
                                  CARD
                                  {x | path friend (p - 2) x /\
                                       ~(x (p - 2) = x 0)} /\
                                  CARD
                                  {x | path friend (p - 2) x /\
                                       x (p - 2) = x 0} +
                                  CARD
                                  {x | path friend (p - 2) x /\
                                       ~(x (p - 2) = x 0)} =
                                  ((m - 1 + 1) * (m - 1) + 1) *
                                  m EXP (p - 2) [263]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "3 <= p") ASSUME_TAC),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,234,235;
                                  num_divides p
                                  (CARD {x | cycle friend p x}) /\
                                  CARD {x | cycle friend p x} =
                                  (m - 1 + 1) *
                                  CARD
                                  {x | path friend (p - 2) x /\
                                       x (p - 2) = x 0} +
                                  CARD
                                  {x | path friend (p - 2) x /\
                                       ~(x (p - 2) = x 0)} /\
                                  CARD
                                  {x | path friend (p - 2) x /\
                                       x (p - 2) = x 0} +
                                  CARD
                                  {x | path friend (p - 2) x /\
                                       ~(x (p - 2) = x 0)} =
                                  ((m - 1 + 1) * (m - 1) + 1) *
                                  m EXP (p - 2) [264]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,221,263;
                                  num_divides p (m - 1) /\
                                  num_divides p
                                  (CARD {x | cycle friend p x}) /\
                                  CARD {x | cycle friend p x} =
                                  (m - 1 + 1) *
                                  CARD
                                  {x | path friend (p - 2) x /\
                                       x (p - 2) = x 0} +
                                  CARD
                                  {x | path friend (p - 2) x /\
                                       ~(x (p - 2) = x 0)} /\
                                  CARD
                                  {x | path friend (p - 2) x /\
                                       x (p - 2) = x 0} +
                                  CARD
                                  {x | path friend (p - 2) x /\
                                       ~(x (p - 2) = x 0)} =
                                  ((m - 1 + 1) * (m - 1) + 1) *
                                  m EXP (p - 2) [265]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,264;
                                  ?q c K1 K2.
                                      num_divides p q /\
                                      num_divides p c /\
                                      c = (q + 1) * K1 + K2 /\
                                      K1 + K2 =
                                      ((q + 1) * q + 1) * m EXP (p - 2) [266]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "m - 1";
  parse_term "CARD {x:num->person | cycle friend p x}";
  parse_term "CARD {x:num->person | path friend (p-2) x /\\ x (p-2) = x 0}";
  parse_term
    "CARD {x:num->person | path friend (p-2) x /\\ ~(x (p-2) = x 0)}"]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,265;
                                  num_divides p (m EXP (p - 2)) [267]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (NUMBER_RULE
     (parse_term
        "!q c K1 K2.\n        p divides q /\\ p divides c /\\\n        c = (q + 1) * K1 + K2 /\\\n        K1 + K2 = ((q + 1) * q + 1) * nep2\n        ==> p divides nep2"))),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,266;
                                  prime p /\
                                  num_divides p (m EXP (p - 2)) [268]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,267;
                                  ?n.
                                      prime p /\
                                      num_divides p (m EXP n) [269]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p - 2")),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,268;
                                  num_divides p m [270]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PRIME_DIVEXP),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,269;
                                  num_divides p (m - 1 + 1) [271]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "~(m = 0) ==> m - 1 + 1 = m")]),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,270;
                                  num_divides p (m - 1 + 1) /\
                                  num_divides p (m - 1) [272]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,271;
                                  ?x.
                                      num_divides p (x + 1) /\
                                      num_divides p x [273]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "m - 1")),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,272;
                                  num_divides p 1 [274]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (NUMBER_RULE
     (parse_term "!x. p divides (x + 1) /\\ p divides x ==> p divides 1"))),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,273;
                                  ~num_divides p 1 ==> F [275]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,274;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(p divides 1)") MP_TAC),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,218,217,219,275;
                                (?p. prime p /\ num_divides p (m - 1))
                                ==> F [276]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "p:num") STRIP_ASSUME_TAC)),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,216;
                                (~(m - 1 = 1)
                                 ==> (?p.
                                          prime p /\
                                          num_divides p (m - 1)))
                                ==> F [277]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,215,276;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "m - 1") PRIME_FACTOR)),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,213,277;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(m = 2)") ASSUME_TAC),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,172,211,212;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "N = m * (m - 1) + 1") ASSUME_TAC),6,5,4,8,10,13,15,39,42,44,63,66,73,82,84,170,171;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "N = CARD(:person)")),6,5,4,8,10,13,15,39,42,44,63,66,73,82,83;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "EVEN(m)") ASSUME_TAC),6,5,4,8,10,13,15,39,42,44,63,66,73,80,81;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(m = 0)") ASSUME_TAC),6,5,4,8,10,13,15,39,42,44,63,66,71,72;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!p:person. {q:person | friend p q} HAS_SIZE m")
  ASSUME_TAC),6,5,4,8,10,13,15,39,42,44,63,64,65;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?m:num. !x:person. degree(x) = m") STRIP_ASSUME_TAC),6,5,4,8,10,13,15,39,42,44,61,62;
                ~(!u. ~(!v. ~(v = u) ==> friend u v)) [278]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) ASSUME_TAC (REWRITE_RULE [NOT_FORALL_THM; NOT_IMP]))),6,5,4,8,10,13,15,39,42,43;
                ~ ~(?u. !v. ~(v = u) ==> friend u v) [279]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [NOT_EXISTS_THM]),6,5,4,8,10,13,15,39,42,278;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC I [TAUT (parse_term "p <=> ~ ~ p")]),6,5,4,8,10,13,15,39,42,279;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!x y:person. ~(friend x y) ==> degree x:num = degree y")
  ASSUME_TAC),6,5,4,8,10,13,15,39,40,41;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!x y:person. ~(friend x y) ==> degree(x):num <= degree(y)")
  ASSUME_TAC),6,5,4,8,10,13,15,16,38;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "degree = \\p:person. CARD {q:person | friend p q}")),6,5,4,8,10,13,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!s:person->bool. FINITE s") ASSUME_TAC),6,5,4,8,10,11,12;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "mutualfriend:person->person->person"))),6,5,4,8,9;
    (?z. !x y. ~(x = y) ==> friend x (z x y) /\ friend y (z x y)) /\
    (!x y z x'.
    ~(x = y) /\ friend x z /\ friend y z /\ friend x x' /\ friend y x'
    ==> z = x')
    ==> (?u. !v. ~(v = u) ==> friend u v) [280]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)),6,5,4,7;
    (!x y. ?z. ~(x = y) ==> friend x z /\ friend y z) /\
    (!x y z x'.
    ~(x = y)
    ==> (friend x z /\ friend y z) /\ friend x x' /\ friend y x'
    ==> z = x')
    ==> (?u. !v. ~(v = u) ==> friend u v) [281]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SKOLEM_THM; IMP_IMP; GSYM CONJ_ASSOC]),6,5,4,280;
    (!x y. ~(x = y) ==> (?z. friend x z /\ friend y z)) /\
    (!x y z x'.
    ~(x = y)
    ==> (friend x z /\ friend y z) /\ friend x x' /\ friend y x'
    ==> z = x')
    ==> (?u. !v. ~(v = u) ==> friend u v) [282]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM]),6,5,4,281;
    (!x y.
    (~(x = y) ==> (?z. friend x z /\ friend y z)) /\
    (~(x = y)
    ==> (!z x'.
         (friend x z /\ friend y z) /\ friend x x' /\ friend y x'
         ==> z = x')))
    ==> (?u. !v. ~(v = u) ==> friend u v) [283]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FORALL_AND_THM; RIGHT_IMP_FORALL_THM]),6,5,4,282;
    (!x y.
    ~(x = y)
    ==> (?z. friend x z /\ friend y z) /\
    (!z x'.
        (friend x z /\ friend y z) /\ friend x x' /\ friend y x'
        ==> z = x'))
    ==> (?u. !v. ~(v = u) ==> friend u v) [284]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "a ==> b /\\ c <=> (a ==> b) /\\ (a ==> c)")]),6,5,4,283;
    (!x y. ~(x = y) ==> (?!z. friend x z /\ friend y z))
    ==> (?u. !v. ~(v = u) ==> friend u v) [285]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EXISTS_UNIQUE_THM]),6,5,4,284;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "!x y:person. ~(x = y) ==> ?!z:person. friend x z /\\ friend y z")),6,5,4,3,285;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

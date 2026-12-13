(* ========================================================================= *)
(* Legendre's three-square theorem and Gauss's triangular number theorem.    *)
(*                                                                           *)
(* Main results: LEGENDRE_THREE_SQUARES characterizes the natural numbers    *)
(* that are sums of three squares; GAUSS_TRIANGULAR and                      *)
(* GAUSS_TRIANGULAR_SUM state that every natural number is a sum of three    *)
(* triangular numbers.                                                       *)
(*                                                                           *)
(* The development follows the self-contained elementary proof of Nathanson, *)
(* "Additive Number Theory: The Classical Bases", section 1.5:               *)
(*   (A) reduction theory of integral quadratic forms -- a positive-definite *)
(*       ternary form of discriminant 1 represents only sums of three        *)
(*       squares (Nathanson Thm 1.3, here TSQ_DISC1);                        *)
(*   (B) Lemma 1.7 (LEMMA_1_7 / LEMMA_1_7_CONG) -- if -d' is a quadratic     *)
(*       residue mod d'n - 1 then n is a sum of three squares (an explicit   *)
(*       discriminant-1 form representing n);                                *)
(*   (C) Lemmas 1.8/1.9 -- Dirichlet's theorem on primes in arithmetic       *)
(*       progressions together with quadratic reciprocity supply the needed  *)
(*       residue for each class n = 1,2,3,5,6 (mod 8);                       *)
(*   (D) the 4^a descent and parity assemble the full iff and Gauss's        *)
(*       theorem.                                                            *)
(* ========================================================================= *)

needs "Library/jacobi.ml";;
needs "100/dirichlet.ml";;

prioritize_int();;

(* ------------------------------------------------------------------------- *)
(* Nearest-integer approximation and the resulting square bound.             *)
(* ------------------------------------------------------------------------- *)

let INT_BALANCED_REM = Miz3_inline.prove
 (`!x q:int. &0 < q ==> ?b. abs(x - q * b) * &2 <= q`,
  ("@binding:Autoformalization/three_squares.ml:33:4:INT_BALANCED_REM:0", {miz|!x q.
    int_lt (int_of_num 0) q
    ==> (?b.
             int_le
             (int_mul (int_abs (int_sub x (int_mul q b)))
             (int_of_num 2))
             q) [1]
proof
  let x q be int;
  assume int_lt (int_of_num 0) q [2];
  ~(q = (int_of_num 0)) [3]
    by MIZ3_HOL_CONTEXT [""] (ASM_INT_ARITH_TAC),2;
  !r.
      x rem q = r
      ==> x = int_add (int_mul (x div q) q) r /\
          int_le (int_of_num 0) r /\
          int_lt r (int_abs q)
      ==> (?b.
               int_le
               (int_mul (int_abs (int_sub x (int_mul q b)))
               (int_of_num 2))
               q) [4]
  proof
    let r be int;
    assume x rem q = r [5];
    !d.
    x div q = d
    ==> x = int_add (int_mul d q) r /\
    int_le (int_of_num 0) r /\
    int_lt r (int_abs q)
    ==> (?b.
       int_le
       (int_mul (int_abs (int_sub x (int_mul q b))) (int_of_num 2))
       q) [6]
    proof
      let d be int;
      assume x div q = d [7];
      int_lt r (int_abs q)
      ==> int_le (int_of_num 0) r
      ==> x = int_add (int_mul d q) r
      ==> (?b.
               int_le
               (int_mul (int_abs (int_sub x (int_mul q b)))
               (int_of_num 2))
               q) [8]
      proof
        assume int_lt r (int_abs q) [9];
        assume int_le (int_of_num 0) r [10];
        assume x = int_add (int_mul d q) r [11];
        int_le (int_mul r (int_of_num 2)) q
        ==> (?b.
                 int_le
                 (int_mul (int_abs (int_sub x (int_mul q b)))
                 (int_of_num 2))
                 q) [12]
        proof
          assume int_le (int_mul r (int_of_num 2)) q [13];
          int_le
          (int_mul (int_abs (int_sub x (int_mul q d))) (int_of_num 2))
          q [14]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_INT_ARITH_TAC),2,5,7,11,10,9,13;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "d:int")),2,5,7,11,10,9,13,14;
        ~int_le (int_mul r (int_of_num 2)) q
        ==> (?b.
                 int_le
                 (int_mul (int_abs (int_sub x (int_mul q b)))
                 (int_of_num 2))
                 q) [15]
        proof
          assume ~int_le (int_mul r (int_of_num 2)) q [16];
          int_le
          (int_mul
           (int_abs (int_sub x (int_mul q (int_add d (int_of_num 1)))))
          (int_of_num 2))
          q [17]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_INT_ARITH_TAC),2,5,7,11,10,9,16;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term "(int_add:int->int->int) (d:int) ((int_of_num:num->int)1)")),2,5,7,11,10,9,16,17;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC
  (parse_term
     "(int_le:int->int->bool)\n((int_mul:int->int->int) (r:int) ((int_of_num:num->int)2))\n(q:int)")),2,5,7,11,10,9,12,15;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),2,5,7,8;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ABBREV_TAC (parse_term "d = x div q")),2,5,6;
  x = int_add (int_mul (x div q) q) (x rem q) /\
  int_le (int_of_num 0) (x rem q) /\
  int_lt (x rem q) (int_abs q)
  ==> (?b.
           int_le
           (int_mul (int_abs (int_sub x (int_mul q b))) (int_of_num 2))
           q) [18]
    by MIZ3_HOL_BRANCHES [""] 1 (ABBREV_TAC (parse_term "r = x rem q")),2,4;
  (~(q = (int_of_num 0))
   ==> x = int_add (int_mul (x div q) q) (x rem q) /\
       int_le (int_of_num 0) (x rem q) /\
       int_lt (x rem q) (int_abs q))
  ==> (?b.
           int_le
           (int_mul (int_abs (int_sub x (int_mul q b))) (int_of_num 2))
           q) [19] by MIZ3_HOL_BRANCHES [""] 2 (ANTS_TAC),2,3,18;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPECL [parse_term "x:int"; parse_term "q:int"] INT_DIVISION)),2,19;
|miz}));;

let SQ_BOUND = Miz3_inline.prove
 (`!a q:int. abs a * &2 <= q ==> &4 * a pow 2 <= q pow 2`,
  ("@binding:Autoformalization/three_squares.ml:42:4:SQ_BOUND:0", {miz|!(a:int) q. (abs a * &2 <= q ==> &4 * a pow 2 <= q pow 2)
proof
  let a q be int;
  assume abs a * &2 <= q [hyp];
  (abs a * &2) pow 2 <= q pow 2 [first]
  proof
    (&0 :int) <= abs a /\ (&0 :int) <= &2 [sufficient3] by (REWRITE_TAC [INT_ABS_POS] THEN INT_ARITH_TAC), hyp;
    &0 <= abs a * &2 [sufficient2] by MATCH_MP_TAC INT_LE_MUL, sufficient3;
    &0 <= abs a * &2 /\ abs a * &2 <= q [sufficient] by ASM_REWRITE_TAC [], hyp, sufficient2;
  qed by MATCH_MP_TAC INT_POW_LE2, sufficient;
  (abs a * &2) pow 2 <= q pow 2 ==> &4 * a pow 2 <= q pow 2 [second] by (REWRITE_TAC [INT_POW_MUL; INT_POW2_ABS] THEN INT_ARITH_TAC), hyp;
qed by SUBGOAL_THEN
  `(int_le:int->int->bool)
((int_pow:int->num->int)
 ((int_mul:int->int->int) ((int_abs:int->int) (a:int))
 ((int_of_num:num->int)2))
2)
((int_pow:int->num->int) (q:int) 2)`
  MP_TAC, hyp, first, second;
|miz}));;

(* ========================================================================= *)
(* QUADRATIC FORM REDUCTION THEORY (Nathanson sec 1.4-1.5). Forms are        *)
(* encoded by their integer matrix entries; a binary form is (A11,A12,A22)   *)
(* |-> A11 x^2 + 2 A12 x y + A22 y^2 with discriminant A11 A22 - A12^2, and  *)
(* similarly for ternary forms.                                              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Binary forms: positive-definiteness criterion (Nathanson Lemma 1.1, hard  *)
(* direction) and the discriminant-1 reduction theorem (Nathanson Thm 1.2):  *)
(* a positive-definite binary form of discriminant 1 represents only sums of *)
(* two squares. Proved by the classical reduce-and-swap descent on A11.      *)
(* ------------------------------------------------------------------------- *)

let POSDEF_BINARY_CRITERION = Miz3_inline.prove
 (`!A11 A12 A22:int.
     &0 < A11 /\ &0 < A11 * A22 - A12 pow 2
     ==> !x y. ~(x = &0 /\ y = &0)
               ==> &0 < A11 * x pow 2 + &2 * A12 * x * y + A22 * y pow 2`,
  ("@binding:Autoformalization/three_squares.ml:64:4:POSDEF_BINARY_CRITERION:0", {miz|!A11 A12 A22.
    int_lt (int_of_num 0) A11 /\
    int_lt (int_of_num 0) (int_sub (int_mul A11 A22) (int_pow A12 2))
    ==> (!x y.
             ~(x = (int_of_num 0) /\ y = (int_of_num 0))
             ==> int_lt (int_of_num 0)
                 (int_add (int_mul A11 (int_pow x 2))
                 (int_add
                  (int_mul (int_of_num 2) (int_mul A12 (int_mul x y)))
                 (int_mul A22 (int_pow y 2))))) [1]
proof
  !A11 A12 x A22 y.
      ~(x = (int_of_num 0) /\ y = (int_of_num 0))
      ==> int_lt (int_of_num 0)
          (int_sub (int_mul A11 A22) (int_pow A12 2))
      ==> int_lt (int_of_num 0) A11
      ==> int_lt (int_of_num 0)
          (int_add (int_mul A11 (int_pow x 2))
          (int_add (int_mul (int_of_num 2) (int_mul A12 (int_mul x y)))
          (int_mul A22 (int_pow y 2)))) [2]
  proof
    let A11 A12 x A22 y be int;
    assume ~(x = (int_of_num 0) /\ y = (int_of_num 0)) [3];
    assume int_lt (int_of_num 0)
           (int_sub (int_mul A11 A22) (int_pow A12 2)) [4];
    assume int_lt (int_of_num 0) A11 [5];
    y = (int_of_num 0)
    ==> int_lt (int_of_num 0)
    (int_add (int_mul A11 (int_pow x 2))
    (int_add (int_mul (int_of_num 2) (int_mul A12 (int_mul x y)))
    (int_mul A22 (int_pow y 2)))) [6]
    proof
      assume y = (int_of_num 0) [7];
      ~(x = (int_of_num 0) /\ y = (int_of_num 0))
      ==> ~(x = (int_of_num 0)) [8]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),5,4,7;
      ~(x = (int_of_num 0)) [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "~((x:int) = (int_of_num:num->int)0 /\\ (y:int) = (int_of_num:num->int)0)")),5,4,3,7,8;
      ~(x = (int_of_num 0))
      ==> int_lt (int_of_num 0)
          (int_add (int_mul A11 (int_pow x 2))
          (int_add (int_mul (int_of_num 2) (int_mul A12 (int_mul x y)))
          (int_mul A22 (int_pow y 2)))) [10]
      proof
        assume ~(x = (int_of_num 0)) [11];
        int_add (int_mul A11 (int_pow x 2))
        (int_add
         (int_mul (int_of_num 2)
         (int_mul A12 (int_mul x (int_of_num 0))))
        (int_mul A22 (int_pow (int_of_num 0) 2))) =
        int_mul A11 (int_pow x 2) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (CONV_TAC INT_RING),5,4,3,7,11;
        int_add (int_mul A11 (int_pow x 2))
        (int_add (int_mul (int_of_num 2) (int_mul A12 (int_mul x y)))
        (int_mul A22 (int_pow y 2))) =
        int_mul A11 (int_pow x 2) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,7,11,12;
        int_lt (int_of_num 0) A11 /\
        int_lt (int_of_num 0) (int_pow x 2) [14]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [INT_LT_POW_2]),5,4,3,7,11;
        int_lt (int_of_num 0) (int_mul A11 (int_pow x 2)) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INT_LT_MUL),5,4,3,7,11,14;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(int_add:int->int->int)\n((int_mul:int->int->int) (A11:int) ((int_pow:int->num->int) (x:int) 2))\n((int_add:int->int->int)\n ((int_mul:int->int->int) ((int_of_num:num->int)2)\n ((int_mul:int->int->int) (A12:int)\n ((int_mul:int->int->int) (x:int) (y:int))))\n((int_mul:int->int->int) (A22:int) ((int_pow:int->num->int) (y:int) 2))) =\n(int_mul:int->int->int) (A11:int) ((int_pow:int->num->int) (x:int) 2)")
  SUBST1_TAC),5,4,3,7,11,13,15;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~((x:int) = (int_of_num:num->int)0)") ASSUME_TAC),5,4,3,7,9,10;
    ~(y = (int_of_num 0))
    ==> int_lt (int_of_num 0)
    (int_add (int_mul A11 (int_pow x 2))
    (int_add (int_mul (int_of_num 2) (int_mul A12 (int_mul x y)))
    (int_mul A22 (int_pow y 2)))) [16]
    proof
      assume ~(y = (int_of_num 0)) [17];
      int_mul A11
      (int_add (int_mul A11 (int_pow x 2))
      (int_add (int_mul (int_of_num 2) (int_mul A12 (int_mul x y)))
      (int_mul A22 (int_pow y 2)))) =
      int_add (int_pow (int_add (int_mul A11 x) (int_mul A12 y)) 2)
      (int_mul (int_sub (int_mul A11 A22) (int_pow A12 2))
      (int_pow y 2)) [18]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (CONV_TAC INT_RING),5,4,3,17;
      int_lt (int_of_num 0) (int_sub (int_mul A11 A22) (int_pow A12 2)) /\
      int_lt (int_of_num 0) (int_pow y 2) [19]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [INT_LT_POW_2]),5,4,3,17;
      int_lt (int_of_num 0)
      (int_mul (int_sub (int_mul A11 A22) (int_pow A12 2))
      (int_pow y 2)) [20]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC INT_LT_MUL),5,4,3,17,19;
      int_le (int_of_num 0)
      (int_pow (int_add (int_mul A11 x) (int_mul A12 y)) 2) /\
      int_lt (int_of_num 0)
      (int_mul (int_sub (int_mul A11 A22) (int_pow A12 2))
      (int_pow y 2)) [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [INT_LE_POW_2]),5,4,3,17,20;
      int_lt (int_of_num 0)
      (int_add (int_pow (int_add (int_mul A11 x) (int_mul A12 y)) 2)
      (int_mul (int_sub (int_mul A11 A22) (int_pow A12 2))
      (int_pow y 2))) [22]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (INT_ARITH
     (parse_term
        "(int_le:int->int->bool) ((int_of_num:num->int)0) (a:int) /\\\n(int_lt:int->int->bool) ((int_of_num:num->int)0) (b:int)\n==> (int_lt:int->int->bool) ((int_of_num:num->int)0)\n    ((int_add:int->int->int) (a:int) (b:int))"))),5,4,3,17,21;
      int_lt (int_of_num 0)
      (int_mul A11
      (int_add (int_mul A11 (int_pow x 2))
      (int_add (int_mul (int_of_num 2) (int_mul A12 (int_mul x y)))
      (int_mul A22 (int_pow y 2))))) [23] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(int_mul:int->int->int) (A11:int)\n((int_add:int->int->int)\n ((int_mul:int->int->int) (A11:int) ((int_pow:int->num->int) (x:int) 2))\n((int_add:int->int->int)\n ((int_mul:int->int->int) ((int_of_num:num->int)2)\n ((int_mul:int->int->int) (A12:int)\n ((int_mul:int->int->int) (x:int) (y:int))))\n((int_mul:int->int->int) (A22:int) ((int_pow:int->num->int) (y:int) 2)))) =\n(int_add:int->int->int)\n((int_pow:int->num->int)\n ((int_add:int->int->int) ((int_mul:int->int->int) (A11:int) (x:int))\n ((int_mul:int->int->int) (A12:int) (y:int)))\n2)\n((int_mul:int->int->int)\n ((int_sub:int->int->int) ((int_mul:int->int->int) (A11:int) (A22:int))\n ((int_pow:int->num->int) (A12:int) 2))\n((int_pow:int->num->int) (y:int) 2))")
  SUBST1_TAC),5,4,3,17,18,22;
      int_lt (int_of_num 0)
      (int_mul A11
      (int_add (int_mul A11 (int_pow x 2))
      (int_add (int_mul (int_of_num 2) (int_mul A12 (int_mul x y)))
      (int_mul A22 (int_pow y 2)))))
      ==> int_lt (int_of_num 0)
          (int_add (int_mul A11 (int_pow x 2))
          (int_add (int_mul (int_of_num 2) (int_mul A12 (int_mul x y)))
          (int_mul A22 (int_pow y 2)))) [24]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [INT_LT_MUL_EQ]),5,4,3,17;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(int_lt:int->int->bool) ((int_of_num:num->int)0)\n((int_mul:int->int->int) (A11:int)\n((int_add:int->int->int)\n ((int_mul:int->int->int) (A11:int) ((int_pow:int->num->int) (x:int) 2))\n((int_add:int->int->int)\n ((int_mul:int->int->int) ((int_of_num:num->int)2)\n ((int_mul:int->int->int) (A12:int)\n ((int_mul:int->int->int) (x:int) (y:int))))\n((int_mul:int->int->int) (A22:int) ((int_pow:int->num->int) (y:int) 2)))))")
  MP_TAC),5,4,3,17,23,24;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(y:int) = (int_of_num:num->int)0")),5,4,3,6,16;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let BINARY_DISC1 = Miz3_inline.prove
 (`!A11. &0 < A11
   ==> !A12 A22. A11 * A22 - A12 pow 2 = &1
       ==> !n. (?x y. A11 * x pow 2 + &2 * A12 * x * y + A22 * y pow 2 = n)
               ==> ?u v:int. u pow 2 + v pow 2 = n`,
  ("@binding:Autoformalization/three_squares.ml:89:4:BINARY_DISC1:0", {miz|!A11.
    int_lt (int_of_num 0) A11
    ==> (!A12 A22.
             int_sub (int_mul A11 A22) (int_pow A12 2) = (int_of_num 1)
             ==> (!n.
                      (?x y.
                           int_add (int_mul A11 (int_pow x 2))
                           (int_add
                            (int_mul (int_of_num 2)
                            (int_mul A12 (int_mul x y)))
                           (int_mul A22 (int_pow y 2))) =
                           n)
                      ==> (?u v.
                               int_add (int_pow u 2) (int_pow v 2) = n))) [1]
proof
  !A11.
      (!y.
           int_lt (int_abs y) (int_abs A11)
           ==> int_lt (int_of_num 0) y
           ==> (!A12 A22.
                    int_sub (int_mul y A22) (int_pow A12 2) =
                    (int_of_num 1)
                    ==> (!n.
                             (?x y'.
                                  int_add (int_mul y (int_pow x 2))
                                  (int_add
                                   (int_mul (int_of_num 2)
                                   (int_mul A12 (int_mul x y')))
                                  (int_mul A22 (int_pow y' 2))) =
                                  n)
                             ==> (?u v.
                                      int_add (int_pow u 2)
                                      (int_pow v 2) =
                                      n))))
      ==> int_lt (int_of_num 0) A11
      ==> (!A12 A22.
               int_sub (int_mul A11 A22) (int_pow A12 2) =
               (int_of_num 1)
               ==> (!n.
                        (?x y.
                             int_add (int_mul A11 (int_pow x 2))
                             (int_add
                              (int_mul (int_of_num 2)
                              (int_mul A12 (int_mul x y)))
                             (int_mul A22 (int_pow y 2))) =
                             n)
                        ==> (?u v.
                                 int_add (int_pow u 2) (int_pow v 2) =
                                 n))) [2]
  proof
    let A11 be int;
    (!y.
    int_lt (int_abs y) (int_abs A11)
    ==> int_lt (int_of_num 0) y
    ==> (!A12 A22.
        int_sub (int_mul y A22) (int_pow A12 2) = (int_of_num 1)
        ==> (!n.
                 (?x y'.
                      int_add (int_mul y (int_pow x 2))
                      (int_add
                       (int_mul (int_of_num 2)
                       (int_mul A12 (int_mul x y')))
                      (int_mul A22 (int_pow y' 2))) =
                      n)
                 ==> (?u v. int_add (int_pow u 2) (int_pow v 2) = n))))
    ==> int_lt (int_of_num 0) A11
    ==> (!A12 A22.
    int_sub (int_mul A11 A22) (int_pow A12 2) = (int_of_num 1)
    ==> (!n.
            (?x y.
                 int_add (int_mul A11 (int_pow x 2))
                 (int_add
                  (int_mul (int_of_num 2) (int_mul A12 (int_mul x y)))
                 (int_mul A22 (int_pow y 2))) =
                 n)
            ==> (?u v. int_add (int_pow u 2) (int_pow v 2) = n))) [3]
    proof
      assume !y.
                 int_lt (int_abs y) (int_abs A11)
                 ==> int_lt (int_of_num 0) y
                 ==> (!A12 A22.
                          int_sub (int_mul y A22) (int_pow A12 2) =
                          (int_of_num 1)
                          ==> (!n.
                                   (?x y'.
                                        int_add
                                        (int_mul y (int_pow x 2))
                                        (int_add
                                         (int_mul (int_of_num 2)
                                         (int_mul A12 (int_mul x y')))
                                        (int_mul A22 (int_pow y' 2))) =
                                        n)
                                   ==> (?u v.
                                            int_add (int_pow u 2)
                                            (int_pow v 2) =
                                            n))) [4];
      int_lt (int_of_num 0) A11
      ==> (!A12 A22.
               int_sub (int_mul A11 A22) (int_pow A12 2) =
               (int_of_num 1)
               ==> (!n.
                        (?x y.
                             int_add (int_mul A11 (int_pow x 2))
                             (int_add
                              (int_mul (int_of_num 2)
                              (int_mul A12 (int_mul x y)))
                             (int_mul A22 (int_pow y 2))) =
                             n)
                        ==> (?u v.
                                 int_add (int_pow u 2) (int_pow v 2) =
                                 n))) [5]
      proof
        assume int_lt (int_of_num 0) A11 [6];
        !A12 A22.
            int_sub (int_mul A11 A22) (int_pow A12 2) = (int_of_num 1)
            ==> (!n.
                     (?x y.
                          int_add (int_mul A11 (int_pow x 2))
                          (int_add
                           (int_mul (int_of_num 2)
                           (int_mul A12 (int_mul x y)))
                          (int_mul A22 (int_pow y 2))) =
                          n)
                     ==> (?u v.
                              int_add (int_pow u 2) (int_pow v 2) = n)) [7]
        proof
          let A12 A22 be int;
          int_sub (int_mul A11 A22) (int_pow A12 2) = (int_of_num 1)
          ==> (!n.
                   (?x y.
                        int_add (int_mul A11 (int_pow x 2))
                        (int_add
                         (int_mul (int_of_num 2)
                         (int_mul A12 (int_mul x y)))
                        (int_mul A22 (int_pow y 2))) =
                        n)
                   ==> (?u v. int_add (int_pow u 2) (int_pow v 2) = n)) [8]
          proof
            assume int_sub (int_mul A11 A22) (int_pow A12 2) =
                   (int_of_num 1) [9];
            !n.
                (?x y.
                     int_add (int_mul A11 (int_pow x 2))
                     (int_add
                      (int_mul (int_of_num 2)
                      (int_mul A12 (int_mul x y)))
                     (int_mul A22 (int_pow y 2))) =
                     n)
                ==> (?u v. int_add (int_pow u 2) (int_pow v 2) = n) [10]
            proof
              let n be int;
              !x y.
                  int_add (int_mul A11 (int_pow x 2))
                  (int_add
                   (int_mul (int_of_num 2) (int_mul A12 (int_mul x y)))
                  (int_mul A22 (int_pow y 2))) =
                  n
                  ==> (?u v. int_add (int_pow u 2) (int_pow v 2) = n) [11]
              proof
                let x y be int;
                assume int_add (int_mul A11 (int_pow x 2))
                       (int_add
                        (int_mul (int_of_num 2)
                        (int_mul A12 (int_mul x y)))
                       (int_mul A22 (int_pow y 2))) =
                       n [12];
                A11 = (int_of_num 1)
                ==> (?u v. int_add (int_pow u 2) (int_pow v 2) = n) [13]
                proof
                  assume A11 = (int_of_num 1) [14];
                  int_sub (int_mul (int_of_num 1) A22) (int_pow A12 2) =
                  (int_of_num 1)
                  ==> A22 = int_add (int_of_num 1) (int_pow A12 2) [15]
                    by MIZ3_HOL_CONTEXT [""; ""; ""] (INT_ARITH_TAC),4,6,14;
                  int_sub (int_mul A11 A22) (int_pow A12 2) =
                  (int_of_num 1)
                  ==> A22 = int_add (int_of_num 1) (int_pow A12 2) [16]
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,6,14,15;
                  A22 = int_add (int_of_num 1) (int_pow A12 2) [17]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(int_sub:int->int->int) ((int_mul:int->int->int) (A11:int) (A22:int))\n((int_pow:int->num->int) (A12:int) 2) =\n(int_of_num:num->int)1")),4,6,9,14,16;
                  int_add (int_mul (int_of_num 1) (int_pow x 2))
                  (int_add
                   (int_mul (int_of_num 2) (int_mul A12 (int_mul x y)))
                  (int_mul (int_add (int_of_num 1) (int_pow A12 2))
                  (int_pow y 2))) =
                  n
                  ==> int_add (int_pow (int_add x (int_mul A12 y)) 2)
                      (int_pow y 2) =
                      n [18]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (CONV_TAC INT_RING),4,6,9,14;
                  int_add (int_mul A11 (int_pow x 2))
                  (int_add
                   (int_mul (int_of_num 2) (int_mul A12 (int_mul x y)))
                  (int_mul (int_add (int_of_num 1) (int_pow A12 2))
                  (int_pow y 2))) =
                  n
                  ==> int_add (int_pow (int_add x (int_mul A12 y)) 2)
                      (int_pow y 2) =
                      n [19]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,6,9,14,18;
                  int_add (int_mul A11 (int_pow x 2))
                  (int_add
                   (int_mul (int_of_num 2) (int_mul A12 (int_mul x y)))
                  (int_mul A22 (int_pow y 2))) =
                  n
                  ==> int_add (int_pow (int_add x (int_mul A12 y)) 2)
                      (int_pow y 2) =
                      n [20] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(A22:int) =\n(int_add:int->int->int) ((int_of_num:num->int)1)\n((int_pow:int->num->int) (A12:int) 2)")
  SUBST1_TAC),4,6,9,14,17,19;
                  int_add (int_pow (int_add x (int_mul A12 y)) 2)
                  (int_pow y 2) =
                  n [21]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(int_add:int->int->int)\n((int_mul:int->int->int) (A11:int) ((int_pow:int->num->int) (x:int) 2))\n((int_add:int->int->int)\n ((int_mul:int->int->int) ((int_of_num:num->int)2)\n ((int_mul:int->int->int) (A12:int)\n ((int_mul:int->int->int) (x:int) (y:int))))\n((int_mul:int->int->int) (A22:int) ((int_pow:int->num->int) (y:int) 2))) =\n(n:int)")),4,6,9,12,14,20;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "x + A12 * y:int"; parse_term "y:int"]),4,6,9,12,14,21;
                ~(A11 = (int_of_num 1))
                ==> (?u v. int_add (int_pow u 2) (int_pow v 2) = n) [22]
                proof
                  assume ~(A11 = (int_of_num 1)) [23];
                  !b.
                      int_le
                      (int_mul (int_abs (int_sub A12 (int_mul A11 b)))
                      (int_of_num 2))
                      A11
                      ==> (?u v.
                               int_add (int_pow u 2) (int_pow v 2) = n) [24]
                  proof
                    let b be int;
                    assume int_le
                           (int_mul
                            (int_abs (int_sub A12 (int_mul A11 b)))
                           (int_of_num 2))
                           A11 [25];
                    !r.
                        int_neg b = r
                        ==> (?u v.
                                 int_add (int_pow u 2) (int_pow v 2) =
                                 n) [26]
                    proof
                      let r be int;
                      assume int_neg b = r [27];
                      !A12'.
                          int_add A12 (int_mul A11 r) = A12'
                          ==> (?u v.
                                   int_add (int_pow u 2) (int_pow v 2) =
                                   n) [28]
                      proof
                        let A12' be int;
                        assume int_add A12 (int_mul A11 r) = A12' [29];
                        !A22'.
                            int_add (int_mul A11 (int_pow r 2))
                            (int_add
                             (int_mul (int_of_num 2) (int_mul A12 r))
                            A22) =
                            A22'
                            ==> (?u v.
                                     int_add (int_pow u 2)
                                     (int_pow v 2) =
                                     n) [30]
                        proof
                          let A22' be int;
                          assume int_add (int_mul A11 (int_pow r 2))
                                 (int_add
                                  (int_mul (int_of_num 2)
                                  (int_mul A12 r))
                                 A22) =
                                 A22' [31];
                          int_le
                          (int_mul
                           (int_abs (int_sub A12 (int_mul A11 b)))
                          (int_of_num 2))
                          A11
                          ==> int_le
                              (int_mul
                               (int_abs
                               (int_add A12 (int_mul A11 (int_neg b))))
                              (int_of_num 2))
                              A11 [32]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC
  [INT_ARITH
     (parse_term
        "(int_add:int->int->int) (A12:int)\n((int_mul:int->int->int) (A11:int) ((int_neg:int->int) (b:int))) =\n(int_sub:int->int->int) (A12:int) ((int_mul:int->int->int) (A11:int) (b:int))")]),4,6,9,12,23,27,29,31;
                          int_le
                          (int_mul
                           (int_abs
                           (int_add A12 (int_mul A11 (int_neg b))))
                          (int_of_num 2))
                          A11 [33]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(int_le:int->int->bool)\n((int_mul:int->int->int)\n ((int_abs:int->int)\n ((int_sub:int->int->int) (A12:int)\n ((int_mul:int->int->int) (A11:int) (b:int))))\n((int_of_num:num->int)2))\n(A11:int)")),4,6,9,12,23,25,27,29,31,32;
                          int_le
                          (int_mul (int_abs A12') (int_of_num 2))
                          A11 [34]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["A12'"; "r"]),4,6,9,12,23,25,27,29,31,33;
                          int_le
                          (int_mul (int_abs A12') (int_of_num 2))
                          A11
                          ==> (?u v.
                                   int_add (int_pow u 2) (int_pow v 2) =
                                   n) [35]
                          proof
                            assume int_le
                                   (int_mul (int_abs A12')
                                   (int_of_num 2))
                                   A11 [36];
                            int_sub (int_mul A11 A22) (int_pow A12 2) =
                            (int_of_num 1)
                            ==> int_sub
                                (int_mul A11
                                (int_add (int_mul A11 (int_pow r 2))
                                (int_add
                                 (int_mul (int_of_num 2)
                                 (int_mul A12 r))
                                A22)))
                                (int_pow (int_add A12 (int_mul A11 r))
                                2) =
                                (int_of_num 1) [37]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (INT_ARITH_TAC),4,6,12,23,25,27,29,31,36;
                            int_sub
                            (int_mul A11
                            (int_add (int_mul A11 (int_pow r 2))
                            (int_add
                             (int_mul (int_of_num 2) (int_mul A12 r))
                            A22)))
                            (int_pow (int_add A12 (int_mul A11 r)) 2) =
                            (int_of_num 1) [38]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(int_sub:int->int->int) ((int_mul:int->int->int) (A11:int) (A22:int))\n((int_pow:int->num->int) (A12:int) 2) =\n(int_of_num:num->int)1")),4,6,9,12,23,25,27,29,31,36,37;
                            int_sub (int_mul A11 A22') (int_pow A12' 2) =
                            (int_of_num 1) [39]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["A12'"; "A22'"]),4,6,9,12,23,25,27,29,31,36,38;
                            int_sub (int_mul A11 A22') (int_pow A12' 2) =
                            (int_of_num 1)
                            ==> (?u v.
                                     int_add (int_pow u 2)
                                     (int_pow v 2) =
                                     n) [40]
                            proof
                              assume int_sub (int_mul A11 A22')
                                     (int_pow A12' 2) =
                                     (int_of_num 1) [41];
                              int_mul A11 A22' =
                              int_add (int_of_num 1) (int_pow A12' 2) [42]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_INT_ARITH_TAC),4,6,9,12,23,25,27,29,31,36,41;
                              int_le (int_of_num 0) (int_pow A12' 2)
                              ==> int_lt (int_of_num 0)
                                  (int_add (int_of_num 1)
                                  (int_pow A12' 2)) [43]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (INT_ARITH_TAC),4,6,9,12,23,25,27,29,31,36,41;
                              int_lt (int_of_num 0)
                              (int_add (int_of_num 1) (int_pow A12' 2)) [44]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (ISPEC (parse_term "A12':int") INT_LE_POW_2)),4,6,9,12,23,25,27,29,31,36,41,43;
                              int_lt (int_of_num 0) (int_mul A11 A22') [45] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(int_mul:int->int->int) (A11:int) (A22':int) =\n(int_add:int->int->int) ((int_of_num:num->int)1)\n((int_pow:int->num->int) (A12':int) 2)")
  SUBST1_TAC),4,6,9,12,23,25,27,29,31,36,41,42,44;
                              int_lt (int_of_num 0) (int_mul A11 A22')
                              ==> int_lt (int_of_num 0) A22' [46]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [INT_LT_MUL_EQ]),4,6,9,12,23,25,27,29,31,36,41;
                              int_lt (int_of_num 0) A22' [47] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(int_lt:int->int->bool) ((int_of_num:num->int)0)\n((int_mul:int->int->int) (A11:int) (A22':int))")
  MP_TAC),4,6,9,12,23,25,27,29,31,36,41,45,46;
                              int_lt (int_of_num 0) A22'
                              ==> (?u v.
                                       int_add (int_pow u 2)
                                       (int_pow v 2) =
                                       n) [48]
                              proof
                                assume int_lt (int_of_num 0) A22' [49];
                                int_le
                                (int_mul (int_of_num 4)
                                (int_pow A12' 2))
                                (int_pow A11 2)
                                ==> int_le
                                    (int_mul (int_of_num 4)
                                    (int_add (int_of_num 1)
                                    (int_pow A12' 2)))
                                    (int_add (int_of_num 4)
                                    (int_pow A11 2)) [50]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (INT_ARITH_TAC),4,6,9,12,23,25,27,29,31,36,41,49;
                                int_le
                                (int_mul (int_of_num 4)
                                (int_add (int_of_num 1)
                                (int_pow A12' 2)))
                                (int_add (int_of_num 4)
                                (int_pow A11 2)) [51]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (MATCH_MP SQ_BOUND
     (ASSUME
        (parse_term
           "(int_le:int->int->bool)\n((int_mul:int->int->int) ((int_abs:int->int) (A12':int))\n((int_of_num:num->int)2))\n(A11:int)")))),4,6,9,12,23,25,27,29,31,36,41,49,50;
                                int_le
                                (int_mul (int_of_num 4)
                                (int_mul A11 A22'))
                                (int_add (int_of_num 4)
                                (int_pow A11 2)) [52] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(int_mul:int->int->int) (A11:int) (A22':int) =\n(int_add:int->int->int) ((int_of_num:num->int)1)\n((int_pow:int->num->int) (A12':int) 2)")
  (fun th -> REWRITE_TAC [th])),4,6,9,12,23,25,27,29,31,36,41,49,42,51;
                                int_le
                                (int_mul (int_of_num 4)
                                (int_mul A11 A22'))
                                (int_add (int_of_num 4)
                                (int_pow A11 2))
                                ==> int_lt A22' A11 [53]
                                proof
                                  assume int_le
                                         (int_mul (int_of_num 4)
                                         (int_mul A11 A22'))
                                         (int_add (int_of_num 4)
                                         (int_pow A11 2)) [54];
                                  int_le (int_of_num 2) A11 [55]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_INT_ARITH_TAC),4,6,9,12,23,25,27,29,31,36,41,49,54;
                                  int_le (int_of_num 2) A11
                                  ==> int_lt A22' A11 [56]
                                  proof
                                    assume int_le (int_of_num 2) A11 [57];
                                    int_le (int_of_num 4)
                                    (int_mul (int_of_num 2) A11) [58]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_INT_ARITH_TAC),4,6,9,12,23,25,27,29,31,36,41,49,54,57;
                                    int_le (int_of_num 2) A11 /\
                                    int_le (int_of_num 0) A11 [59]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_INT_ARITH_TAC),4,6,9,12,23,25,27,29,31,36,41,49,54,57;
                                    int_le (int_mul (int_of_num 2) A11)
                                    (int_mul A11 A11) [60]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INT_LE_RMUL),4,6,9,12,23,25,27,29,31,36,41,49,54,57,59;
                                    int_le (int_of_num 4)
                                    (int_mul (int_of_num 2) A11) /\
                                    int_le (int_mul (int_of_num 2) A11)
                                    (int_mul A11 A11) [61]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,6,9,12,23,25,27,29,31,36,41,49,54,57,58,60;
                                    ?y.
                                        int_le (int_of_num 4) y /\
                                        int_le y (int_mul A11 A11) [62]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term "(int_mul:int->int->int) ((int_of_num:num->int)2) (A11:int)")),4,6,9,12,23,25,27,29,31,36,41,49,54,57,61;
                                    int_le (int_of_num 4)
                                    (int_mul A11 A11) [63]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INT_LE_TRANS),4,6,9,12,23,25,27,29,31,36,41,49,54,57,62;
                                    int_le (int_of_num 4)
                                    (int_mul A11 A11)
                                    ==> int_lt A22' A11 [64]
                                    proof
                                      assume int_le (int_of_num 4)
                                             (int_mul A11 A11) [65];
                                      int_le
                                      (int_mul (int_of_num 4)
                                      (int_mul A11 A22'))
                                      (int_add (int_of_num 4)
                                      (int_pow A11 2))
                                      ==> int_le
                                          (int_mul A11
                                          (int_mul (int_of_num 4) A22'))
                                          (int_add (int_of_num 4)
                                          (int_pow A11 2)) [66]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (INT_ARITH_TAC),4,6,9,12,23,25,27,29,31,36,41,49,57,65;
                                      int_le
                                      (int_mul A11
                                      (int_mul (int_of_num 4) A22'))
                                      (int_add (int_of_num 4)
                                      (int_pow A11 2)) [67]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(int_le:int->int->bool)\n((int_mul:int->int->int) ((int_of_num:num->int)4)\n((int_mul:int->int->int) (A11:int) (A22':int)))\n((int_add:int->int->int) ((int_of_num:num->int)4)\n((int_pow:int->num->int) (A11:int) 2))")),4,6,9,12,23,25,27,29,31,36,41,49,54,57,65,66;
                                      int_le (int_of_num 4)
                                      (int_mul A11 A11)
                                      ==> int_lt
                                          (int_add (int_of_num 4)
                                          (int_mul A11 A11))
                                          (int_mul A11
                                          (int_mul (int_of_num 4) A11)) [68]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (INT_ARITH_TAC),4,6,9,12,23,25,27,29,31,36,41,49,54,57;
                                      int_lt
                                      (int_add (int_of_num 4)
                                      (int_mul A11 A11))
                                      (int_mul A11
                                      (int_mul (int_of_num 4) A11)) [69]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(int_le:int->int->bool) ((int_of_num:num->int)4)\n((int_mul:int->int->int) (A11:int) (A11:int))")),4,6,9,12,23,25,27,29,31,36,41,49,54,57,65,68;
                                      int_lt
                                      (int_add (int_of_num 4)
                                      (int_pow A11 2))
                                      (int_mul A11
                                      (int_mul (int_of_num 4) A11)) [70]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INT_POW_2]),4,6,9,12,23,25,27,29,31,36,41,49,54,57,65,69;
                                      int_le
                                      (int_mul A11
                                      (int_mul (int_of_num 4) A22'))
                                      (int_add (int_of_num 4)
                                      (int_pow A11 2)) /\
                                      int_lt
                                      (int_add (int_of_num 4)
                                      (int_pow A11 2))
                                      (int_mul A11
                                      (int_mul (int_of_num 4) A11)) [71]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,6,9,12,23,25,27,29,31,36,41,49,54,57,65,67,70;
                                      ?y.
                                          int_le
                                          (int_mul A11
                                          (int_mul (int_of_num 4) A22'))
                                          y /\
                                          int_lt y
                                          (int_mul A11
                                          (int_mul (int_of_num 4) A11)) [72]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(int_add:int->int->int) ((int_of_num:num->int)4)\n((int_pow:int->num->int) (A11:int) 2)")),4,6,9,12,23,25,27,29,31,36,41,49,54,57,65,71;
                                      int_lt
                                      (int_mul A11
                                      (int_mul (int_of_num 4) A22'))
                                      (int_mul A11
                                      (int_mul (int_of_num 4) A11)) [73]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INT_LET_TRANS),4,6,9,12,23,25,27,29,31,36,41,49,54,57,65,72;
                                      int_lt
                                      (int_mul (int_of_num 4) A22')
                                      (int_mul (int_of_num 4) A11)
                                      ==> int_lt A22' A11 [74]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (INT_ARITH_TAC),4,6,9,12,23,25,27,29,31,36,41,49,54,57,65;
                                      int_lt
                                      (int_mul A11
                                      (int_mul (int_of_num 4) A22'))
                                      (int_mul A11
                                      (int_mul (int_of_num 4) A11))
                                      ==> int_lt A22' A11 [75]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [INT_LT_LMUL_EQ]),4,6,9,12,23,25,27,29,31,36,41,49,54,57,65,74;
                                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(int_lt:int->int->bool)\n((int_mul:int->int->int) (A11:int)\n((int_mul:int->int->int) ((int_of_num:num->int)4) (A22':int)))\n((int_mul:int->int->int) (A11:int)\n((int_mul:int->int->int) ((int_of_num:num->int)4) (A11:int)))")
  MP_TAC),4,6,9,12,23,25,27,29,31,36,41,49,54,57,65,73,75;
                                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(int_le:int->int->bool) ((int_of_num:num->int)4)\n((int_mul:int->int->int) (A11:int) (A11:int))")
  ASSUME_TAC),4,6,9,12,23,25,27,29,31,36,41,49,54,57,63,64;
                                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "(int_le:int->int->bool) ((int_of_num:num->int)2) (A11:int)")
  ASSUME_TAC),4,6,9,12,23,25,27,29,31,36,41,49,54,55,56;
                                int_lt A22' A11 [76] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(int_le:int->int->bool)\n((int_mul:int->int->int) ((int_of_num:num->int)4)\n((int_mul:int->int->int) (A11:int) (A22':int)))\n((int_add:int->int->int) ((int_of_num:num->int)4)\n((int_pow:int->num->int) (A11:int) 2))")
  ASSUME_TAC),4,6,9,12,23,25,27,29,31,36,41,49,52,53;
                                int_lt A22' A11
                                ==> (?u v.
                                         int_add (int_pow u 2)
                                         (int_pow v 2) =
                                         n) [77]
                                proof
                                  assume int_lt A22' A11 [78];
                                  int_lt (int_abs A22') (int_abs A11) [79]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_INT_ARITH_TAC),6,9,12,23,25,27,29,31,36,41,49,78;
                                  int_sub (int_mul A11 A22')
                                  (int_pow A12' 2) =
                                  (int_of_num 1)
                                  ==> int_sub (int_mul A22' A11)
                                      (int_pow A12' 2) =
                                      (int_of_num 1) [80]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (INT_ARITH_TAC),6,9,12,23,25,27,29,31,36,49,78;
                                  int_sub (int_mul A22' A11)
                                  (int_pow A12' 2) =
                                  (int_of_num 1) [81]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(int_sub:int->int->int) ((int_mul:int->int->int) (A11:int) (A22':int))\n((int_pow:int->num->int) (A12':int) 2) =\n(int_of_num:num->int)1")),6,9,12,23,25,27,29,31,36,41,49,78,80;
                                  int_add (int_mul A11 (int_pow x 2))
                                  (int_add
                                   (int_mul (int_of_num 2)
                                   (int_mul A12 (int_mul x y)))
                                  (int_mul A22 (int_pow y 2))) =
                                  n
                                  ==> int_add
                                      (int_mul
                                       (int_add
                                        (int_mul A11 (int_pow r 2))
                                       (int_add
                                        (int_mul (int_of_num 2)
                                        (int_mul A12 r))
                                       A22))
                                      (int_pow y 2))
                                      (int_add
                                       (int_mul (int_of_num 2)
                                       (int_mul
                                        (int_add A12 (int_mul A11 r))
                                       (int_mul y
                                       (int_sub x (int_mul r y)))))
                                      (int_mul A11
                                      (int_pow
                                       (int_sub x (int_mul r y))
                                      2))) =
                                      n [82]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC INT_RING),6,9,23,25,27,29,31,36,41,49,78;
                                  int_add
                                  (int_mul
                                   (int_add (int_mul A11 (int_pow r 2))
                                   (int_add
                                    (int_mul (int_of_num 2)
                                    (int_mul A12 r))
                                   A22))
                                  (int_pow y 2))
                                  (int_add
                                   (int_mul (int_of_num 2)
                                   (int_mul
                                    (int_add A12 (int_mul A11 r))
                                   (int_mul y
                                   (int_sub x (int_mul r y)))))
                                  (int_mul A11
                                  (int_pow (int_sub x (int_mul r y)) 2))) =
                                  n [83]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(int_add:int->int->int)\n((int_mul:int->int->int) (A11:int) ((int_pow:int->num->int) (x:int) 2))\n((int_add:int->int->int)\n ((int_mul:int->int->int) ((int_of_num:num->int)2)\n ((int_mul:int->int->int) (A12:int)\n ((int_mul:int->int->int) (x:int) (y:int))))\n((int_mul:int->int->int) (A22:int) ((int_pow:int->num->int) (y:int) 2))) =\n(n:int)")),6,9,12,23,25,27,29,31,36,41,49,78,82;
                                  int_add (int_mul A22' (int_pow y 2))
                                  (int_add
                                   (int_mul (int_of_num 2)
                                   (int_mul A12'
                                   (int_mul y
                                   (int_sub x (int_mul r y)))))
                                  (int_mul A11
                                  (int_pow (int_sub x (int_mul r y)) 2))) =
                                  n [84]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["A12'"; "A22'"]),6,9,12,23,25,27,29,31,36,41,49,78,83;
                                  ?x y'.
                                      int_add
                                      (int_mul A22' (int_pow x 2))
                                      (int_add
                                       (int_mul (int_of_num 2)
                                       (int_mul A12' (int_mul x y')))
                                      (int_mul A11 (int_pow y' 2))) =
                                      n [85]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "y:int"; parse_term "x - r * y:int"]),6,9,12,23,25,27,29,31,36,41,49,78,84;
                                  (!n.
                                       (?x y'.
                                            int_add
                                            (int_mul A22'
                                            (int_pow x 2))
                                            (int_add
                                             (int_mul (int_of_num 2)
                                             (int_mul A12'
                                             (int_mul x y')))
                                            (int_mul A11
                                            (int_pow y' 2))) =
                                            n)
                                       ==> (?u v.
                                                int_add (int_pow u 2)
                                                (int_pow v 2) =
                                                n))
                                  ==> (?u v.
                                           int_add (int_pow u 2)
                                           (int_pow v 2) =
                                           n) [86]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),6,9,12,23,25,27,29,31,36,41,49,78,85;
                                  (int_sub (int_mul A22' A11)
                                   (int_pow A12' 2) =
                                   (int_of_num 1)
                                   ==> (!n.
                                            (?x y'.
                                                 int_add
                                                 (int_mul A22'
                                                 (int_pow x 2))
                                                 (int_add
                                                  (int_mul
                                                   (int_of_num 2)
                                                  (int_mul A12'
                                                  (int_mul x y')))
                                                 (int_mul A11
                                                 (int_pow y' 2))) =
                                                 n)
                                            ==> (?u v.
                                                     int_add
                                                     (int_pow u 2)
                                                     (int_pow v 2) =
                                                     n)))
                                  ==> (?u v.
                                           int_add (int_pow u 2)
                                           (int_pow v 2) =
                                           n) [87]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),6,9,12,23,25,27,29,31,36,41,49,78,81,86;
                                  (!A12 A22.
                                       int_sub (int_mul A22' A22)
                                       (int_pow A12 2) =
                                       (int_of_num 1)
                                       ==> (!n.
                                                (?x y'.
                                                     int_add
                                                     (int_mul A22'
                                                     (int_pow x 2))
                                                     (int_add
                                                      (int_mul
                                                       (int_of_num 2)
                                                      (int_mul A12
                                                      (int_mul x y')))
                                                     (int_mul A22
                                                     (int_pow y' 2))) =
                                                     n)
                                                ==> (?u v.
                                                         int_add
                                                         (int_pow u 2)
                                                         (int_pow v 2) =
                                                         n)))
                                  ==> (?u v.
                                           int_add (int_pow u 2)
                                           (int_pow v 2) =
                                           n) [88]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPECL [parse_term "A12':int"; parse_term "A11:int"]))),6,9,12,23,25,27,29,31,36,41,49,78,87;
                                  (int_lt (int_of_num 0) A22'
                                   ==> (!A12 A22.
                                            int_sub (int_mul A22' A22)
                                            (int_pow A12 2) =
                                            (int_of_num 1)
                                            ==> (!n.
                                                     (?x y'.
                                                          int_add
                                                          (int_mul A22'
                                                          (int_pow x 2))
                                                          (int_add
                                                           (int_mul
                                                            (int_of_num 2)
                                                           (int_mul A12
                                                           (int_mul x
                                                           y')))
                                                          (int_mul A22
                                                          (int_pow y'
                                                          2))) =
                                                          n)
                                                     ==> (?u v.
                                                              int_add
                                                              (
                                                              int_pow
                                                              u
                                                              2)
                                                              (
                                                              int_pow
                                                              v
                                                              2) =
                                                              n))))
                                  ==> (?u v.
                                           int_add (int_pow u 2)
                                           (int_pow v 2) =
                                           n) [89]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),6,9,12,23,25,27,29,31,36,41,49,78,49,88;
                                  (int_lt (int_abs A22') (int_abs A11)
                                   ==> int_lt (int_of_num 0) A22'
                                   ==> (!A12 A22.
                                            int_sub (int_mul A22' A22)
                                            (int_pow A12 2) =
                                            (int_of_num 1)
                                            ==> (!n.
                                                     (?x y'.
                                                          int_add
                                                          (int_mul A22'
                                                          (int_pow x 2))
                                                          (int_add
                                                           (int_mul
                                                            (int_of_num 2)
                                                           (int_mul A12
                                                           (int_mul x
                                                           y')))
                                                          (int_mul A22
                                                          (int_pow y'
                                                          2))) =
                                                          n)
                                                     ==> (?u v.
                                                              int_add
                                                              (
                                                              int_pow
                                                              u
                                                              2)
                                                              (
                                                              int_pow
                                                              v
                                                              2) =
                                                              n))))
                                  ==> (?u v.
                                           int_add (int_pow u 2)
                                           (int_pow v 2) =
                                           n) [90]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),6,9,12,23,25,27,29,31,36,41,49,78,79,89;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "A22':int")))),4,6,9,12,23,25,27,29,31,36,41,49,78,90;
                              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(int_lt:int->int->bool) (A22':int) (A11:int)")
  ASSUME_TAC),4,6,9,12,23,25,27,29,31,36,41,49,76,77;
                            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "(int_lt:int->int->bool) ((int_of_num:num->int)0) (A22':int)")
  ASSUME_TAC),4,6,9,12,23,25,27,29,31,36,41,47,48;
                          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(int_sub:int->int->int) ((int_mul:int->int->int) (A11:int) (A22':int))\n((int_pow:int->num->int) (A12':int) 2) =\n(int_of_num:num->int)1")
  ASSUME_TAC),4,6,9,12,23,25,27,29,31,36,39,40;
                        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(int_le:int->int->bool)\n((int_mul:int->int->int) ((int_abs:int->int) (A12':int))\n((int_of_num:num->int)2))\n(A11:int)")
  ASSUME_TAC),4,6,9,12,23,25,27,29,31,34,35;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "(A22':int) =\n(int_add:int->int->int)\n((int_mul:int->int->int) (A11:int) ((int_pow:int->num->int) (r:int) 2))\n((int_add:int->int->int)\n ((int_mul:int->int->int) ((int_of_num:num->int)2)\n ((int_mul:int->int->int) (A12:int) (r:int)))\n(A22:int))")),4,6,9,12,23,25,27,29,30;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "(A12':int) =\n(int_add:int->int->int) (A12:int) ((int_mul:int->int->int) (A11:int) (r:int))")),4,6,9,12,23,25,27,28;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "r = --b:int")),4,6,9,12,23,25,26;
                  (?b.
                       int_le
                       (int_mul (int_abs (int_sub A12 (int_mul A11 b)))
                       (int_of_num 2))
                       A11)
                  ==> (?u v. int_add (int_pow u 2) (int_pow v 2) = n) [91]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "b:int"))),4,6,9,12,23,24;
                  (int_lt (int_of_num 0) A11
                   ==> (?b.
                            int_le
                            (int_mul
                             (int_abs (int_sub A12 (int_mul A11 b)))
                            (int_of_num 2))
                            A11))
                  ==> (?u v. int_add (int_pow u 2) (int_pow v 2) = n) [92]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,6,9,12,23,91;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC (SPECL [parse_term "A12:int"; parse_term "A11:int"] INT_BALANCED_REM)),4,6,9,12,23,92;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(A11:int) = (int_of_num:num->int)1")),4,6,9,12,13,22;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "x:int") (X_CHOOSE_TAC (parse_term "y:int")))),4,6,9,11;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_TAC),4,6,9,10;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),4,6,8;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT GEN_TAC),4,6,7;
    qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
  (!A11. int_le (int_of_num 0) (int_abs A11)) /\
  (!A11.
       (!y.
            int_lt (int_abs y) (int_abs A11)
            ==> int_lt (int_of_num 0) y
            ==> (!A12 A22.
                     int_sub (int_mul y A22) (int_pow A12 2) =
                     (int_of_num 1)
                     ==> (!n.
                              (?x y'.
                                   int_add (int_mul y (int_pow x 2))
                                   (int_add
                                    (int_mul (int_of_num 2)
                                    (int_mul A12 (int_mul x y')))
                                   (int_mul A22 (int_pow y' 2))) =
                                   n)
                              ==> (?u v.
                                       int_add (int_pow u 2)
                                       (int_pow v 2) =
                                       n))))
       ==> int_lt (int_of_num 0) A11
       ==> (!A12 A22.
                int_sub (int_mul A11 A22) (int_pow A12 2) =
                (int_of_num 1)
                ==> (!n.
                         (?x y.
                              int_add (int_mul A11 (int_pow x 2))
                              (int_add
                               (int_mul (int_of_num 2)
                               (int_mul A12 (int_mul x y)))
                              (int_mul A22 (int_pow y 2))) =
                              n)
                         ==> (?u v.
                                  int_add (int_pow u 2) (int_pow v 2) =
                                  n)))) [93]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_ABS_POS]),2;
  ?m.
      (!A11. int_le (int_of_num 0) (m A11)) /\
      (!A11.
           (!y.
                int_lt (m y) (m A11)
                ==> int_lt (int_of_num 0) y
                ==> (!A12 A22.
                         int_sub (int_mul y A22) (int_pow A12 2) =
                         (int_of_num 1)
                         ==> (!n.
                                  (?x y'.
                                       int_add
                                       (int_mul y (int_pow x 2))
                                       (int_add
                                        (int_mul (int_of_num 2)
                                        (int_mul A12 (int_mul x y')))
                                       (int_mul A22 (int_pow y' 2))) =
                                       n)
                                  ==> (?u v.
                                           int_add (int_pow u 2)
                                           (int_pow v 2) =
                                           n))))
           ==> int_lt (int_of_num 0) A11
           ==> (!A12 A22.
                    int_sub (int_mul A11 A22) (int_pow A12 2) =
                    (int_of_num 1)
                    ==> (!n.
                             (?x y.
                                  int_add (int_mul A11 (int_pow x 2))
                                  (int_add
                                   (int_mul (int_of_num 2)
                                   (int_mul A12 (int_mul x y)))
                                  (int_mul A22 (int_pow y 2))) =
                                  n)
                             ==> (?u v.
                                      int_add (int_pow u 2)
                                      (int_pow v 2) =
                                      n)))) [94]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "abs:int->int")),93;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC WF_INT_MEASURE),94;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Ternary forms: completion of the square (Nathanson Lemma 1.3) and the     *)
(* discriminant-1 representation theorem. TERNARY_COMPLETE expresses a11*F = *)
(* (a11 x1 + a12 x2 + a13 x3)^2 + G(x2,x3) with G the "lower" binary form.   *)
(* TSQ_DISC1_A11_1 handles the reduced case a11 = 1 by completing the square *)
(* and applying the binary theorem BINARY_DISC1 to G.                        *)
(* ------------------------------------------------------------------------- *)

let TERNARY_COMPLETE = (Miz3_inline.theorem "@binding:Autoformalization/three_squares.ml:171:4:TERNARY_COMPLETE:0" {miz|!a11 a12 a13 a22 a23 a33 x1 x2 x3.
    int_mul a11
    (int_add (int_mul a11 (int_pow x1 2))
    (int_add (int_mul a22 (int_pow x2 2))
    (int_add (int_mul a33 (int_pow x3 2))
    (int_add (int_mul (int_of_num 2) (int_mul a12 (int_mul x1 x2)))
    (int_add (int_mul (int_of_num 2) (int_mul a13 (int_mul x1 x3)))
    (int_mul (int_of_num 2) (int_mul a23 (int_mul x2 x3)))))))) =
    int_add
    (int_pow
     (int_add (int_mul a11 x1)
     (int_add (int_mul a12 x2) (int_mul a13 x3)))
    2)
    (int_add
     (int_mul (int_sub (int_mul a11 a22) (int_pow a12 2))
     (int_pow x2 2))
    (int_add
     (int_mul (int_of_num 2)
     (int_mul (int_sub (int_mul a11 a23) (int_mul a12 a13))
     (int_mul x2 x3)))
    (int_mul (int_sub (int_mul a11 a33) (int_pow a13 2))
    (int_pow x3 2)))) [1] by ACCEPT_TAC (INT_RING
  (parse_term
     "!a11 a12 a13 a22 a23 a33 x1 x2 x3:int.\n    a11 * (a11 * x1 pow 2 + a22 * x2 pow 2 + a33 * x3 pow 2 +\n           &2 * a12 * x1 * x2 + &2 * a13 * x1 * x3 + &2 * a23 * x2 * x3) =\n    (a11 * x1 + a12 * x2 + a13 * x3) pow 2 +\n    ((a11 * a22 - a12 pow 2) * x2 pow 2 +\n     &2 * (a11 * a23 - a12 * a13) * x2 * x3 +\n     (a11 * a33 - a13 pow 2) * x3 pow 2)"));
|miz});;

let TSQ_DISC1_A11_1 = Miz3_inline.prove
 (`!a12 a13 a22 a23 a33 n:int.
     &0 < &1 * a22 - a12 pow 2 /\
     &1 * (a22 * a33 - a23 pow 2) - a12 * (a12 * a33 - a23 * a13) +
       a13 * (a12 * a23 - a22 * a13) = &1 /\
     (?x1 x2 x3. &1 * x1 pow 2 + a22 * x2 pow 2 + a33 * x3 pow 2 +
                 &2 * a12 * x1 * x2 + &2 * a13 * x1 * x3 +
                 &2 * a23 * x2 * x3 = n)
     ==> ?u v w:int. u pow 2 + v pow 2 + w pow 2 = n`,
  ("@binding:Autoformalization/three_squares.ml:180:4:TSQ_DISC1_A11_1:0", {miz|!(a12:int) a13 a22 a23 a33 n. (&0 < &1 * a22 - a12 pow 2 /\
&1 * (a22 * a33 - a23 pow 2) - a12 * (a12 * a33 - a23 * a13) +
a13 * (a12 * a23 - a22 * a13) =
&1 /\
(exists x1 x2 x3.
     &1 * x1 pow 2 +
     a22 * x2 pow 2 +
     a33 * x3 pow 2 +
     &2 * a12 * x1 * x2 +
     &2 * a13 * x1 * x3 +
     &2 * a23 * x2 * x3 =
     n)
==> (exists u v w. u pow 2 + v pow 2 + w pow 2 = n))
proof
  let a12 a13 a22 a23 a33 n be int;
  assume &0 < &1 * a22 - a12 pow 2 /\
  &1 * (a22 * a33 - a23 pow 2) - a12 * (a12 * a33 - a23 * a13) +
  a13 * (a12 * a23 - a22 * a13) =
  &1 /\
  (exists x1 x2 x3.
       &1 * x1 pow 2 +
       a22 * x2 pow 2 +
       a33 * x3 pow 2 +
       &2 * a12 * x1 * x2 +
       &2 * a13 * x1 * x3 +
       &2 * a23 * x2 * x3 =
       n) [given];
  &0 < &1 * a22 - a12 pow 2 [given_fact] by MESON_TAC, given;
  &1 * (a22 * a33 - a23 pow 2) - a12 * (a12 * a33 - a23 * a13) +
  a13 * (a12 * a23 - a22 * a13) =
  &1 [given_fact2] by MESON_TAC, given;
  consider x1 x2 x3 such that &1 * x1 pow 2 +
  a22 * x2 pow 2 +
  a33 * x3 pow 2 +
  &2 * a12 * x1 * x2 +
  &2 * a13 * x1 * x3 +
  &2 * a23 * x2 * x3 =
  n [given_fact3] by MESON_TAC, given;
  set G11 = a22 - a12 pow 2 [definition];
  a22 - a12 pow 2 = G11 [fold] by SYM, definition;
  set G12 = a23 - a12 * a13 [definition2];
  a23 - a12 * a13 = G12 [fold2] by SYM, definition2;
  set G22 = a33 - a13 pow 2 [definition3];
  a33 - a13 pow 2 = G22 [fold3] by SYM, definition3;
  G11 * G22 - G12 pow 2 = &1 [fact]
  proof
    &1 * (a22 * a33 - a23 pow 2) - a12 * (a12 * a33 - a23 * a13) +
    a13 * (a12 * a23 - a22 * a13) =
    &1
    ==> (a22 - a12 pow 2) * (a33 - a13 pow 2) - (a23 - a12 * a13) pow 2 =
        &1 [sufficient14] by INT_ARITH_TAC, given_fact, given_fact3, fold, fold2, fold3;
    (a22 - a12 pow 2) * (a33 - a13 pow 2) - (a23 - a12 * a13) pow 2 = &1 [sufficient13] by MATCH_MP_TAC, sufficient14, given_fact2;
  qed by MAP_EVERY EXPAND_TAC ["G11"; "G12"; "G22"], given_fact, given_fact2, given_fact3, fold, fold2, fold3, sufficient13;
  &0 < G11 [fact2]
  proof
    &0 < &1 * a22 - a12 pow 2 ==> &0 < a22 - a12 pow 2 [sufficient12] by INT_ARITH_TAC, given_fact2, given_fact3, fold, fold2, fold3, fact;
    &0 < a22 - a12 pow 2 [sufficient11] by MATCH_MP_TAC, sufficient12, given_fact;
  qed by EXPAND_TAC "G11", given_fact, given_fact2, given_fact3, fold, fold2, fold3, fact, sufficient11;
  set L = x1 + a12 * x2 + a13 * x3 [definition4];
  x1 + a12 * x2 + a13 * x3 = L [fold4] by SYM, definition4;
  exists x y.
      G11 * x pow 2 + &2 * G12 * x * y + G22 * y pow 2 = n - L pow 2 [first]
  proof
    n = L pow 2 + G11 * x2 pow 2 + &2 * G12 * x2 * x3 + G22 * x3 pow 2
    ==> G11 * x2 pow 2 + &2 * G12 * x2 * x3 + G22 * x3 pow 2 = n - L pow 2 [sufficient8] by (MAP_EVERY EXPAND_TAC ["G11"; "G12"; "G22"; "L"] THEN INT_ARITH_TAC), given_fact, given_fact2, given_fact3, fold, fold2, fold3, fact, fact2, fold4;
    &1 *
    (&1 * x1 pow 2 +
     a22 * x2 pow 2 +
     a33 * x3 pow 2 +
     &2 * a12 * x1 * x2 +
     &2 * a13 * x1 * x3 +
     &2 * a23 * x2 * x3) =
    (&1 * x1 + a12 * x2 + a13 * x3) pow 2 +
    (&1 * a22 - a12 pow 2) * x2 pow 2 +
    &2 * (&1 * a23 - a12 * a13) * x2 * x3 +
    (&1 * a33 - a13 pow 2) * x3 pow 2
    ==> G11 * x2 pow 2 + &2 * G12 * x2 * x3 + G22 * x3 pow 2 = n - L pow 2 [sufficient7] by ASM_REWRITE_TAC [INT_MUL_LID], given_fact, given_fact2, given_fact3, fold, fold2, fold3, fact, fact2, fold4, sufficient8;
    G11 * x2 pow 2 + &2 * G12 * x2 * x3 + G22 * x3 pow 2 = n - L pow 2 [sufficient6] by MP_TAC
      (SPECL
         [`&1:int`;
         `a12:int`;
         `a13:int`;
         `a22:int`;
         `a23:int`;
         `a33:int`;
         `x1:int`;
         `x2:int`;
         `x3:int`] TERNARY_COMPLETE), given_fact, given_fact2, given_fact3, fold, fold2, fold3, fact, fact2, fold4, sufficient7;
  qed by MAP_EVERY EXISTS_TAC [`x2:int`; `x3:int`], given_fact, given_fact2, given_fact3, fold, fold2, fold3, fact, fact2, fold4, sufficient6;
  (exists u v. u pow 2 + v pow 2 = n - L pow 2)
  ==> (exists u v w. u pow 2 + v pow 2 + w pow 2 = n) [second]
  proof
    assume exists u v. u pow 2 + v pow 2 = n - L pow 2 [given2];
    consider u v such that u pow 2 + v pow 2 = n - L pow 2 [given_fact4] by MESON_TAC, given2;
    u pow 2 + v pow 2 = n - L pow 2 ==> L pow 2 + u pow 2 + v pow 2 = n [sufficient10] by INT_ARITH_TAC, given_fact, given_fact2, given_fact3, fold, fold2, fold3, fact, fact2, fold4;
    L pow 2 + u pow 2 + v pow 2 = n [sufficient9] by MATCH_MP_TAC, sufficient10, given_fact4;
  qed by MAP_EVERY EXISTS_TAC
    [`L:int`; `u:int`; `v:int`], given_fact, given_fact2, given_fact3, fold, fold2, fold3, fact, fact2, fold4, given_fact4, sufficient9;
  ((exists x y.
        G11 * x pow 2 + &2 * G12 * x * y + G22 * y pow 2 = n - L pow 2)
   ==> (exists u v. u pow 2 + v pow 2 = n - L pow 2))
  ==> (exists u v w. u pow 2 + v pow 2 + w pow 2 = n) [sufficient5] by ANTS_TAC, given_fact, given_fact2, given_fact3, fold, fold2, fold3, fact, fact2, fold4, first, second;
  (forall n.
       (exists x y. G11 * x pow 2 + &2 * G12 * x * y + G22 * y pow 2 = n)
       ==> (exists u v. u pow 2 + v pow 2 = n))
  ==> (exists u v w. u pow 2 + v pow 2 + w pow 2 = n) [sufficient4] by DISCH_THEN
    ((o) MP_TAC
       (SPEC
          `(int_sub:int->int->int) (n:int) ((int_pow:int->num->int) (L:int) 2)`)), given_fact, given_fact2, given_fact3, fold, fold2, fold3, fact, fact2, fold4, sufficient5;
  (G11 * G22 - G12 pow 2 = &1
   ==> (forall n.
            (exists x y.
                 G11 * x pow 2 + &2 * G12 * x * y + G22 * y pow 2 = n)
            ==> (exists u v. u pow 2 + v pow 2 = n)))
  ==> (exists u v w. u pow 2 + v pow 2 + w pow 2 = n) [sufficient3] by ASM_REWRITE_TAC [], given_fact, given_fact2, given_fact3, fold, fold2, fold3, fact, fact2, fold4, sufficient4;
  (forall A12 A22.
       G11 * A22 - A12 pow 2 = &1
       ==> (forall n.
                (exists x y.
                     G11 * x pow 2 + &2 * A12 * x * y + A22 * y pow 2 = n)
                ==> (exists u v. u pow 2 + v pow 2 = n)))
  ==> (exists u v w. u pow 2 + v pow 2 + w pow 2 = n) [sufficient2] by DISCH_THEN ((o) MP_TAC (SPECL [`G12:int`; `G22:int`])), given_fact, given_fact2, given_fact3, fold, fold2, fold3, fact, fact2, fold4, sufficient3;
  (&0 < G11
   ==> (forall A12 A22.
            G11 * A22 - A12 pow 2 = &1
            ==> (forall n.
                     (exists x y.
                          G11 * x pow 2 +
                          &2 * A12 * x * y +
                          A22 * y pow 2 =
                          n)
                     ==> (exists u v. u pow 2 + v pow 2 = n))))
  ==> (exists u v w. u pow 2 + v pow 2 + w pow 2 = n) [sufficient] by ASM_REWRITE_TAC [], given_fact, given_fact2, given_fact3, fold, fold2, fold3, fact, fact2, fold4, sufficient2;
qed by MP_TAC (ISPECL [`G11:int`] BINARY_DISC1), given_fact, given_fact2, given_fact3, fold, fold2, fold3, fact, fact2, fold4, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* SL3 extension (Nathanson Lemma 1.5): a primitive integer vector           *)
(* (u1,u2,u3) [i.e. exists x y z. u1 x + u2 y + u3 z = 1] occurs as the      *)
(* first column of a 3x3 integer matrix of determinant 1. We expose only the *)
(* cofactor identity needed downstream (the determinant expanded along the   *)
(* first column equals 1, with the first column = (u1,u2,u3)). Built from    *)
(* two Bezout steps; the explicit second/third columns are c2 = (-y', x',    *)
(* 0), c3 = (-u1' z, -u2' z, u1' x + u2' y) where a = gcd(u1,u2) = u1 x' +   *)
(* u2 y', u1 = a u1', u2 = a u2'.                                            *)
(* ------------------------------------------------------------------------- *)

let SL3_EXTEND = Miz3_inline.prove
 (`!u1 u2 u3:int. (?x y z. u1 * x + u2 * y + u3 * z = &1)
     ==> ?c12 c13 c22 c23 c32 c33.
            u1 * (c22 * c33 - c23 * c32) -
            c12 * (u2 * c33 - c23 * u3) +
            c13 * (u2 * c32 - c22 * u3) = &1`,
  ("@binding:Autoformalization/three_squares.ml:230:4:SL3_EXTEND:0", {miz|!u1 u2 u3.
    (?x y z.
         int_add (int_mul u1 x) (int_add (int_mul u2 y) (int_mul u3 z)) =
         (int_of_num 1))
    ==> (?c12 c13 c22 c23 c32 c33.
             int_add
             (int_sub
              (int_mul u1
              (int_sub (int_mul c22 c33) (int_mul c23 c32)))
             (int_mul c12 (int_sub (int_mul u2 c33) (int_mul c23 u3))))
             (int_mul c13 (int_sub (int_mul u2 c32) (int_mul c22 u3))) =
             (int_of_num 1)) [1]
proof
  !x y z u1 u2 u3.
      int_add (int_mul u1 x) (int_add (int_mul u2 y) (int_mul u3 z)) =
      (int_of_num 1)
      ==> (?c12 c13 c22 c23 c32 c33.
               int_add
               (int_sub
                (int_mul u1
                (int_sub (int_mul c22 c33) (int_mul c23 c32)))
               (int_mul c12
               (int_sub (int_mul u2 c33) (int_mul c23 u3))))
               (int_mul c13
               (int_sub (int_mul u2 c32) (int_mul c22 u3))) =
               (int_of_num 1)) [2]
  proof
    let x y z u1 u2 u3 be int;
    assume int_add (int_mul u1 x)
           (int_add (int_mul u2 y) (int_mul u3 z)) =
           (int_of_num 1) [3];
    u1 = (int_of_num 0) /\ u2 = (int_of_num 0)
    ==> (?c12 c13 c22 c23 c32 c33.
    int_add
    (int_sub (int_mul u1 (int_sub (int_mul c22 c33) (int_mul c23 c32)))
    (int_mul c12 (int_sub (int_mul u2 c33) (int_mul c23 u3))))
    (int_mul c13 (int_sub (int_mul u2 c32) (int_mul c22 u3))) =
    (int_of_num 1)) [4]
    proof
      assume u1 = (int_of_num 0) /\ u2 = (int_of_num 0) [5];
      u2 = (int_of_num 0)
      ==> u1 = (int_of_num 0)
      ==> (?c12 c13 c22 c23 c32 c33.
               int_add
               (int_sub
                (int_mul u1
                (int_sub (int_mul c22 c33) (int_mul c23 c32)))
               (int_mul c12
               (int_sub (int_mul u2 c33) (int_mul c23 u3))))
               (int_mul c13
               (int_sub (int_mul u2 c32) (int_mul c22 u3))) =
               (int_of_num 1)) [6]
      proof
        assume u2 = (int_of_num 0) [7];
        assume u1 = (int_of_num 0) [8];
        int_add (int_mul (int_of_num 0) x)
        (int_add (int_mul (int_of_num 0) y) (int_mul u3 z)) =
        (int_of_num 1)
        ==> int_add
            (int_sub
             (int_mul (int_of_num 0)
             (int_sub (int_mul (int_of_num 0) (int_of_num 0))
             (int_mul (int_of_num 1) (int_of_num 0))))
            (int_mul z
            (int_sub (int_mul (int_of_num 0) (int_of_num 0))
            (int_mul (int_of_num 1) u3))))
            (int_mul (int_of_num 0)
            (int_sub (int_mul (int_of_num 0) (int_of_num 0))
            (int_mul (int_of_num 0) u3))) =
            (int_of_num 1) [9]
          by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC INT_RING),8,7;
        int_add (int_mul u1 x) (int_add (int_mul u2 y) (int_mul u3 z)) =
        (int_of_num 1)
        ==> int_add
            (int_sub
             (int_mul u1
             (int_sub (int_mul (int_of_num 0) (int_of_num 0))
             (int_mul (int_of_num 1) (int_of_num 0))))
            (int_mul z
            (int_sub (int_mul u2 (int_of_num 0))
            (int_mul (int_of_num 1) u3))))
            (int_mul (int_of_num 0)
            (int_sub (int_mul u2 (int_of_num 0))
            (int_mul (int_of_num 0) u3))) =
            (int_of_num 1) [10]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),8,7,9;
        int_add
        (int_sub
         (int_mul u1
         (int_sub (int_mul (int_of_num 0) (int_of_num 0))
         (int_mul (int_of_num 1) (int_of_num 0))))
        (int_mul z
        (int_sub (int_mul u2 (int_of_num 0))
        (int_mul (int_of_num 1) u3))))
        (int_mul (int_of_num 0)
        (int_sub (int_mul u2 (int_of_num 0))
        (int_mul (int_of_num 0) u3))) =
        (int_of_num 1) [11]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(int_add:int->int->int) ((int_mul:int->int->int) (u1:int) (x:int))\n((int_add:int->int->int) ((int_mul:int->int->int) (u2:int) (y:int))\n((int_mul:int->int->int) (u3:int) (z:int))) =\n(int_of_num:num->int)1")),3,8,7,10;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "z:int";
  parse_term "&0:int";
  parse_term "&0:int";
  parse_term "&1:int";
  parse_term "&0:int";
  parse_term "&0:int"]),3,8,7,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM STRIP_ASSUME_TAC),3,5,6;
    ~(u1 = (int_of_num 0) /\ u2 = (int_of_num 0))
    ==> (?c12 c13 c22 c23 c32 c33.
    int_add
    (int_sub (int_mul u1 (int_sub (int_mul c22 c33) (int_mul c23 c32)))
    (int_mul c12 (int_sub (int_mul u2 c33) (int_mul c23 u3))))
    (int_mul c13 (int_sub (int_mul u2 c32) (int_mul c22 u3))) =
    (int_of_num 1)) [12]
    proof
      assume ~(u1 = (int_of_num 0) /\ u2 = (int_of_num 0)) [13];
      !a.
          int_gcd (u1,u2) = a
          ==> int_le (int_of_num 0) a /\
              int_divides a u1 /\
              int_divides a u2 /\
              (?x y. a = int_add (int_mul u1 x) (int_mul u2 y))
          ==> (?c12 c13 c22 c23 c32 c33.
                   int_add
                   (int_sub
                    (int_mul u1
                    (int_sub (int_mul c22 c33) (int_mul c23 c32)))
                   (int_mul c12
                   (int_sub (int_mul u2 c33) (int_mul c23 u3))))
                   (int_mul c13
                   (int_sub (int_mul u2 c32) (int_mul c22 u3))) =
                   (int_of_num 1)) [14]
      proof
        let a be int;
        assume int_gcd (u1,u2) = a [15];
        !x' y'.
            a = int_add (int_mul u1 x') (int_mul u2 y')
            ==> int_divides a u2
            ==> int_divides a u1
            ==> int_le (int_of_num 0) a
            ==> (?c12 c13 c22 c23 c32 c33.
                     int_add
                     (int_sub
                      (int_mul u1
                      (int_sub (int_mul c22 c33) (int_mul c23 c32)))
                     (int_mul c12
                     (int_sub (int_mul u2 c33) (int_mul c23 u3))))
                     (int_mul c13
                     (int_sub (int_mul u2 c32) (int_mul c22 u3))) =
                     (int_of_num 1)) [16]
        proof
          let x' y' be int;
          assume a = int_add (int_mul u1 x') (int_mul u2 y') [17];
          assume int_divides a u2 [18];
          assume int_divides a u1 [19];
          assume int_le (int_of_num 0) a [20];
          (int_of_num 0) = int_add (int_mul u1 x') (int_mul u2 y')
          ==> F [21]
          proof
            assume (int_of_num 0) =
                   int_add (int_mul u1 x') (int_mul u2 y') [22];
            u1 = (int_of_num 0) /\ u2 = (int_of_num 0) [23]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [INT_GCD_EQ_0]),3,15,20,19,18,17,22;
            ~(u1 = (int_of_num 0) /\ u2 = (int_of_num 0)) ==> F [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),3,15,20,19,18,17,22,23;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "~((u1:int) = (int_of_num:num->int)0 /\\ (u2:int) = (int_of_num:num->int)0)")),3,13,15,20,19,18,17,22,24;
          ~((int_of_num 0) = int_add (int_mul u1 x') (int_mul u2 y')) [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),3,13,15,20,19,18,17,21;
          int_le (int_of_num 0) a /\ ~((int_of_num 0) = a) [26]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,13,15,20,19,18,17,25;
          int_lt (int_of_num 0) a [27]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INT_LT_LE]),3,13,15,20,19,18,17,26;
          int_lt (int_of_num 0) a
          ==> (?c12 c13 c22 c23 c32 c33.
                   int_add
                   (int_sub
                    (int_mul u1
                    (int_sub (int_mul c22 c33) (int_mul c23 c32)))
                   (int_mul c12
                   (int_sub (int_mul u2 c33) (int_mul c23 u3))))
                   (int_mul c13
                   (int_sub (int_mul u2 c32) (int_mul c22 u3))) =
                   (int_of_num 1)) [28]
          proof
            assume int_lt (int_of_num 0) a [29];
            !u1'.
                u1 = int_mul a u1'
                ==> (?c12 c13 c22 c23 c32 c33.
                         int_add
                         (int_sub
                          (int_mul u1
                          (int_sub (int_mul c22 c33) (int_mul c23 c32)))
                         (int_mul c12
                         (int_sub (int_mul u2 c33) (int_mul c23 u3))))
                         (int_mul c13
                         (int_sub (int_mul u2 c32) (int_mul c22 u3))) =
                         (int_of_num 1)) [30]
            proof
              let u1' be int;
              assume u1 = int_mul a u1' [31];
              !u2'.
                  u2 = int_mul a u2'
                  ==> (?c12 c13 c22 c23 c32 c33.
                           int_add
                           (int_sub
                            (int_mul u1
                            (int_sub (int_mul c22 c33)
                            (int_mul c23 c32)))
                           (int_mul c12
                           (int_sub (int_mul u2 c33) (int_mul c23 u3))))
                           (int_mul c13
                           (int_sub (int_mul u2 c32) (int_mul c22 u3))) =
                           (int_of_num 1)) [32]
              proof
                let u2' be int;
                assume u2 = int_mul a u2' [33];
                u2 = int_mul a u2'
                ==> u1 = int_mul a u1'
                ==> a = int_add (int_mul u1 x') (int_mul u2 y')
                ==> int_mul a
                    (int_add (int_mul u1' x') (int_mul u2' y')) =
                    int_mul a (int_of_num 1) [34]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC INT_RING),3,13,15,20,19,18,17,29,31,33;
                u1 = int_mul a u1'
                ==> a = int_add (int_mul u1 x') (int_mul u2 y')
                ==> int_mul a
                    (int_add (int_mul u1' x') (int_mul u2' y')) =
                    int_mul a (int_of_num 1) [35]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ASSUME (parse_term "(u2:int) = (int_mul:int->int->int) (a:int) (u2':int)"))),3,13,15,20,19,18,17,29,31,33,34;
                a = int_add (int_mul u1 x') (int_mul u2 y')
                ==> int_mul a
                    (int_add (int_mul u1' x') (int_mul u2' y')) =
                    int_mul a (int_of_num 1) [36]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ASSUME (parse_term "(u1:int) = (int_mul:int->int->int) (a:int) (u1':int)"))),3,13,15,20,19,18,17,29,31,33,35;
                int_mul a (int_add (int_mul u1' x') (int_mul u2' y')) =
                int_mul a (int_of_num 1) [37]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ASSUME
     (parse_term
        "(a:int) =\n(int_add:int->int->int) ((int_mul:int->int->int) (u1:int) (x':int))\n((int_mul:int->int->int) (u2:int) (y':int))"))),3,13,15,20,19,18,17,29,31,33,36;
                a = (int_of_num 0) \/
                int_add (int_mul u1' x') (int_mul u2' y') =
                (int_of_num 1)
                ==> int_add (int_mul u1' x') (int_mul u2' y') =
                    (int_of_num 1) [38]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_INT_ARITH_TAC),3,13,15,20,19,18,17,29,31,33;
                int_mul a (int_add (int_mul u1' x') (int_mul u2' y')) =
                int_mul a (int_of_num 1)
                ==> int_add (int_mul u1' x') (int_mul u2' y') =
                    (int_of_num 1) [39]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INT_EQ_MUL_LCANCEL]),3,13,15,20,19,18,17,29,31,33,38;
                int_add (int_mul u1' x') (int_mul u2' y') =
                (int_of_num 1) [40] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(int_mul:int->int->int) (a:int)\n((int_add:int->int->int) ((int_mul:int->int->int) (u1':int) (x':int))\n((int_mul:int->int->int) (u2':int) (y':int))) =\n(int_mul:int->int->int) (a:int) ((int_of_num:num->int)1)")
  MP_TAC),3,13,15,20,19,18,17,29,31,33,37,39;
                int_add (int_mul u1' x') (int_mul u2' y') =
                (int_of_num 1)
                ==> (?c12 c13 c22 c23 c32 c33.
                         int_add
                         (int_sub
                          (int_mul u1
                          (int_sub (int_mul c22 c33) (int_mul c23 c32)))
                         (int_mul c12
                         (int_sub (int_mul u2 c33) (int_mul c23 u3))))
                         (int_mul c13
                         (int_sub (int_mul u2 c32) (int_mul c22 u3))) =
                         (int_of_num 1)) [41]
                proof
                  assume int_add (int_mul u1' x') (int_mul u2' y') =
                         (int_of_num 1) [42];
                  u2 = int_mul a u2'
                  ==> u1 = int_mul a u1'
                  ==> int_add (int_mul u1 x)
                      (int_add (int_mul u2 y) (int_mul u3 z)) =
                      (int_of_num 1)
                  ==> int_add
                      (int_mul a
                      (int_add (int_mul u1' x) (int_mul u2' y)))
                      (int_mul u3 z) =
                      (int_of_num 1) [43]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC INT_RING),3,13,15,20,19,18,17,29,31,33,42;
                  u1 = int_mul a u1'
                  ==> int_add (int_mul u1 x)
                      (int_add (int_mul u2 y) (int_mul u3 z)) =
                      (int_of_num 1)
                  ==> int_add
                      (int_mul a
                      (int_add (int_mul u1' x) (int_mul u2' y)))
                      (int_mul u3 z) =
                      (int_of_num 1) [44]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ASSUME (parse_term "(u2:int) = (int_mul:int->int->int) (a:int) (u2':int)"))),3,13,15,20,19,18,17,29,31,33,42,43;
                  int_add (int_mul u1 x)
                  (int_add (int_mul u2 y) (int_mul u3 z)) =
                  (int_of_num 1)
                  ==> int_add
                      (int_mul a
                      (int_add (int_mul u1' x) (int_mul u2' y)))
                      (int_mul u3 z) =
                      (int_of_num 1) [45]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ASSUME (parse_term "(u1:int) = (int_mul:int->int->int) (a:int) (u1':int)"))),3,13,15,20,19,18,17,29,31,33,42,44;
                  int_add
                  (int_mul a (int_add (int_mul u1' x) (int_mul u2' y)))
                  (int_mul u3 z) =
                  (int_of_num 1) [46]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ASSUME
     (parse_term
        "(int_add:int->int->int) ((int_mul:int->int->int) (u1:int) (x:int))\n((int_add:int->int->int) ((int_mul:int->int->int) (u2:int) (y:int))\n((int_mul:int->int->int) (u3:int) (z:int))) =\n(int_of_num:num->int)1"))),3,13,15,20,19,18,17,29,31,33,42,45;
                  int_add
                  (int_mul a (int_add (int_mul u1' x) (int_mul u2' y)))
                  (int_mul u3 z) =
                  (int_of_num 1)
                  ==> (?c12 c13 c22 c23 c32 c33.
                           int_add
                           (int_sub
                            (int_mul u1
                            (int_sub (int_mul c22 c33)
                            (int_mul c23 c32)))
                           (int_mul c12
                           (int_sub (int_mul u2 c33) (int_mul c23 u3))))
                           (int_mul c13
                           (int_sub (int_mul u2 c32) (int_mul c22 u3))) =
                           (int_of_num 1)) [47]
                  proof
                    assume int_add
                           (int_mul a
                           (int_add (int_mul u1' x) (int_mul u2' y)))
                           (int_mul u3 z) =
                           (int_of_num 1) [48];
                    int_add
                    (int_mul a
                    (int_add (int_mul u1' x) (int_mul u2' y)))
                    (int_mul u3 z) =
                    (int_of_num 1)
                    ==> int_add (int_mul u1' x') (int_mul u2' y') =
                        (int_of_num 1)
                    ==> u2 = int_mul a u2'
                    ==> u1 = int_mul a u1'
                    ==> int_add
                        (int_sub
                         (int_mul u1
                         (int_sub
                          (int_mul x'
                          (int_add (int_mul u1' x) (int_mul u2' y)))
                         (int_mul (int_neg (int_mul u2' z))
                         (int_of_num 0))))
                        (int_mul (int_neg y')
                        (int_sub
                         (int_mul u2
                         (int_add (int_mul u1' x) (int_mul u2' y)))
                        (int_mul (int_neg (int_mul u2' z)) u3))))
                        (int_mul (int_neg (int_mul u1' z))
                        (int_sub (int_mul u2 (int_of_num 0))
                        (int_mul x' u3))) =
                        (int_of_num 1) [49]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC INT_RING),3,13,15,20,19,18,17,29,31,33,42,48;
                    int_add (int_mul u1' x') (int_mul u2' y') =
                    (int_of_num 1)
                    ==> u2 = int_mul a u2'
                    ==> u1 = int_mul a u1'
                    ==> int_add
                        (int_sub
                         (int_mul u1
                         (int_sub
                          (int_mul x'
                          (int_add (int_mul u1' x) (int_mul u2' y)))
                         (int_mul (int_neg (int_mul u2' z))
                         (int_of_num 0))))
                        (int_mul (int_neg y')
                        (int_sub
                         (int_mul u2
                         (int_add (int_mul u1' x) (int_mul u2' y)))
                        (int_mul (int_neg (int_mul u2' z)) u3))))
                        (int_mul (int_neg (int_mul u1' z))
                        (int_sub (int_mul u2 (int_of_num 0))
                        (int_mul x' u3))) =
                        (int_of_num 1) [50]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ASSUME
     (parse_term
        "(int_add:int->int->int)\n((int_mul:int->int->int) (a:int)\n((int_add:int->int->int) ((int_mul:int->int->int) (u1':int) (x:int))\n((int_mul:int->int->int) (u2':int) (y:int))))\n((int_mul:int->int->int) (u3:int) (z:int)) =\n(int_of_num:num->int)1"))),3,13,15,20,19,18,17,29,31,33,42,48,49;
                    u2 = int_mul a u2'
                    ==> u1 = int_mul a u1'
                    ==> int_add
                        (int_sub
                         (int_mul u1
                         (int_sub
                          (int_mul x'
                          (int_add (int_mul u1' x) (int_mul u2' y)))
                         (int_mul (int_neg (int_mul u2' z))
                         (int_of_num 0))))
                        (int_mul (int_neg y')
                        (int_sub
                         (int_mul u2
                         (int_add (int_mul u1' x) (int_mul u2' y)))
                        (int_mul (int_neg (int_mul u2' z)) u3))))
                        (int_mul (int_neg (int_mul u1' z))
                        (int_sub (int_mul u2 (int_of_num 0))
                        (int_mul x' u3))) =
                        (int_of_num 1) [51]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ASSUME
     (parse_term
        "(int_add:int->int->int) ((int_mul:int->int->int) (u1':int) (x':int))\n((int_mul:int->int->int) (u2':int) (y':int)) =\n(int_of_num:num->int)1"))),3,13,15,20,19,18,17,29,31,33,42,48,50;
                    u1 = int_mul a u1'
                    ==> int_add
                        (int_sub
                         (int_mul u1
                         (int_sub
                          (int_mul x'
                          (int_add (int_mul u1' x) (int_mul u2' y)))
                         (int_mul (int_neg (int_mul u2' z))
                         (int_of_num 0))))
                        (int_mul (int_neg y')
                        (int_sub
                         (int_mul u2
                         (int_add (int_mul u1' x) (int_mul u2' y)))
                        (int_mul (int_neg (int_mul u2' z)) u3))))
                        (int_mul (int_neg (int_mul u1' z))
                        (int_sub (int_mul u2 (int_of_num 0))
                        (int_mul x' u3))) =
                        (int_of_num 1) [52]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ASSUME (parse_term "(u2:int) = (int_mul:int->int->int) (a:int) (u2':int)"))),3,13,15,20,19,18,17,29,31,33,42,48,51;
                    int_add
                    (int_sub
                     (int_mul u1
                     (int_sub
                      (int_mul x'
                      (int_add (int_mul u1' x) (int_mul u2' y)))
                     (int_mul (int_neg (int_mul u2' z)) (int_of_num 0))))
                    (int_mul (int_neg y')
                    (int_sub
                     (int_mul u2
                     (int_add (int_mul u1' x) (int_mul u2' y)))
                    (int_mul (int_neg (int_mul u2' z)) u3))))
                    (int_mul (int_neg (int_mul u1' z))
                    (int_sub (int_mul u2 (int_of_num 0))
                    (int_mul x' u3))) =
                    (int_of_num 1) [53]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ASSUME (parse_term "(u1:int) = (int_mul:int->int->int) (a:int) (u1':int)"))),3,13,15,20,19,18,17,29,31,33,42,48,52;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "--y':int";
  parse_term "--(u1' * z):int";
  parse_term "x':int";
  parse_term "--(u2' * z):int";
  parse_term "&0:int";
  parse_term "u1'*x + u2'*y:int"]),3,13,15,20,19,18,17,29,31,33,42,48,53;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(int_add:int->int->int)\n((int_mul:int->int->int) (a:int)\n((int_add:int->int->int) ((int_mul:int->int->int) (u1':int) (x:int))\n((int_mul:int->int->int) (u2':int) (y:int))))\n((int_mul:int->int->int) (u3:int) (z:int)) =\n(int_of_num:num->int)1")
  ASSUME_TAC),3,13,15,20,19,18,17,29,31,33,42,46,47;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(int_add:int->int->int) ((int_mul:int->int->int) (u1':int) (x':int))\n((int_mul:int->int->int) (u2':int) (y':int)) =\n(int_of_num:num->int)1")
  ASSUME_TAC),3,13,15,20,19,18,17,29,31,33,40,41;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o)
     ((o) (X_CHOOSE_TAC (parse_term "u2':int")) (REWRITE_RULE [int_divides]))
     (check (fun th -> (rand (concl th)) = (parse_term "u2:int"))))),3,13,15,20,19,18,17,29,31,32;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o)
     ((o) (X_CHOOSE_TAC (parse_term "u1':int")) (REWRITE_RULE [int_divides]))
     (check (fun th -> (rand (concl th)) = (parse_term "u1:int"))))),3,13,15,20,19,18,17,29,30;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "(int_lt:int->int->bool) ((int_of_num:num->int)0) (a:int)")
  ASSUME_TAC),3,13,15,20,19,18,17,27,28;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),3,13,15,16;
      int_le (int_of_num 0) (int_gcd (u1,u2)) /\
      int_divides (int_gcd (u1,u2)) u1 /\
      int_divides (int_gcd (u1,u2)) u2 /\
      (?x y. int_gcd (u1,u2) = int_add (int_mul u1 x) (int_mul u2 y))
      ==> (?c12 c13 c22 c23 c32 c33.
               int_add
               (int_sub
                (int_mul u1
                (int_sub (int_mul c22 c33) (int_mul c23 c32)))
               (int_mul c12
               (int_sub (int_mul u2 c33) (int_mul c23 u3))))
               (int_mul c13
               (int_sub (int_mul u2 c32) (int_mul c22 u3))) =
               (int_of_num 1)) [54]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ABBREV_TAC (parse_term "a = gcd(u1,u2)")),3,13,14;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPECL [parse_term "u1:int"; parse_term "u2:int"] int_gcd)),3,13,54;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC
  (parse_term
     "(u1:int) = (int_of_num:num->int)0 /\\ (u2:int) = (int_of_num:num->int)0")),3,4,12;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Binary Hermite bound (the short-vector half of Nathanson Lemma 1.6 in the *)
(* binary case): a positive-definite binary form of discriminant D > 0       *)
(* represents, at some nonzero integer vector, a value m with 3 m^2 <= 4 D.  *)
(* Proved by the same reduce-and-swap descent as BINARY_DISC1, terminating   *)
(* once 3 A11^2 <= 4 D (the reduced regime), where the witness is (1,0).     *)
(* ------------------------------------------------------------------------- *)

let BINARY_HERMITE = Miz3_inline.prove
 (`!D. &0 < D ==>
     !A11. &0 < A11
       ==> !A12 A22. A11 * A22 - A12 pow 2 = D
           ==> ?x y. ~(x = &0 /\ y = &0) /\
                     &3 * (A11 * x pow 2 + &2 * A12 * x * y +
                           A22 * y pow 2) pow 2
                       <= &4 * D`,
  ("@binding:Autoformalization/three_squares.ml:283:4:BINARY_HERMITE:0", {miz|!D.
    int_lt (int_of_num 0) D
    ==> (!A11.
             int_lt (int_of_num 0) A11
             ==> (!A12 A22.
                      int_sub (int_mul A11 A22) (int_pow A12 2) = D
                      ==> (?x y.
                               ~(x = (int_of_num 0) /\
                                 y = (int_of_num 0)) /\
                               int_le
                               (int_mul (int_of_num 3)
                               (int_pow
                                (int_add (int_mul A11 (int_pow x 2))
                                (int_add
                                 (int_mul (int_of_num 2)
                                 (int_mul A12 (int_mul x y)))
                                (int_mul A22 (int_pow y 2))))
                               2))
                               (int_mul (int_of_num 4) D)))) [1]
proof
  let D be int;
  int_lt (int_of_num 0) D
  ==> (!A11.
           int_lt (int_of_num 0) A11
           ==> (!A12 A22.
                    int_sub (int_mul A11 A22) (int_pow A12 2) = D
                    ==> (?x y.
                             ~(x = (int_of_num 0) /\
                               y = (int_of_num 0)) /\
                             int_le
                             (int_mul (int_of_num 3)
                             (int_pow
                              (int_add (int_mul A11 (int_pow x 2))
                              (int_add
                               (int_mul (int_of_num 2)
                               (int_mul A12 (int_mul x y)))
                              (int_mul A22 (int_pow y 2))))
                             2))
                             (int_mul (int_of_num 4) D)))) [2]
  proof
    assume int_lt (int_of_num 0) D [3];
    !A11.
    (!y.
    int_lt (int_abs y) (int_abs A11)
    ==> int_lt (int_of_num 0) y
    ==> (!A12 A22.
            int_sub (int_mul y A22) (int_pow A12 2) = D
            ==> (?x y'.
                     ~(x = (int_of_num 0) /\ y' = (int_of_num 0)) /\
                     int_le
                     (int_mul (int_of_num 3)
                     (int_pow
                      (int_add (int_mul y (int_pow x 2))
                      (int_add
                       (int_mul (int_of_num 2)
                       (int_mul A12 (int_mul x y')))
                      (int_mul A22 (int_pow y' 2))))
                     2))
                     (int_mul (int_of_num 4) D))))
    ==> int_lt (int_of_num 0) A11
    ==> (!A12 A22.
       int_sub (int_mul A11 A22) (int_pow A12 2) = D
       ==> (?x y.
                ~(x = (int_of_num 0) /\ y = (int_of_num 0)) /\
                int_le
                (int_mul (int_of_num 3)
                (int_pow
                 (int_add (int_mul A11 (int_pow x 2))
                 (int_add
                  (int_mul (int_of_num 2) (int_mul A12 (int_mul x y)))
                 (int_mul A22 (int_pow y 2))))
                2))
                (int_mul (int_of_num 4) D))) [4]
    proof
      let A11 be int;
      (!y.
           int_lt (int_abs y) (int_abs A11)
           ==> int_lt (int_of_num 0) y
           ==> (!A12 A22.
                    int_sub (int_mul y A22) (int_pow A12 2) = D
                    ==> (?x y'.
                             ~(x = (int_of_num 0) /\
                               y' = (int_of_num 0)) /\
                             int_le
                             (int_mul (int_of_num 3)
                             (int_pow
                              (int_add (int_mul y (int_pow x 2))
                              (int_add
                               (int_mul (int_of_num 2)
                               (int_mul A12 (int_mul x y')))
                              (int_mul A22 (int_pow y' 2))))
                             2))
                             (int_mul (int_of_num 4) D))))
      ==> int_lt (int_of_num 0) A11
      ==> (!A12 A22.
               int_sub (int_mul A11 A22) (int_pow A12 2) = D
               ==> (?x y.
                        ~(x = (int_of_num 0) /\ y = (int_of_num 0)) /\
                        int_le
                        (int_mul (int_of_num 3)
                        (int_pow
                         (int_add (int_mul A11 (int_pow x 2))
                         (int_add
                          (int_mul (int_of_num 2)
                          (int_mul A12 (int_mul x y)))
                         (int_mul A22 (int_pow y 2))))
                        2))
                        (int_mul (int_of_num 4) D))) [5]
      proof
        assume !y.
                   int_lt (int_abs y) (int_abs A11)
                   ==> int_lt (int_of_num 0) y
                   ==> (!A12 A22.
                            int_sub (int_mul y A22) (int_pow A12 2) = D
                            ==> (?x y'.
                                     ~(x = (int_of_num 0) /\
                                       y' = (int_of_num 0)) /\
                                     int_le
                                     (int_mul (int_of_num 3)
                                     (int_pow
                                      (int_add
                                       (int_mul y (int_pow x 2))
                                      (int_add
                                       (int_mul (int_of_num 2)
                                       (int_mul A12 (int_mul x y')))
                                      (int_mul A22 (int_pow y' 2))))
                                     2))
                                     (int_mul (int_of_num 4) D))) [6];
        int_lt (int_of_num 0) A11
        ==> (!A12 A22.
                 int_sub (int_mul A11 A22) (int_pow A12 2) = D
                 ==> (?x y.
                          ~(x = (int_of_num 0) /\ y = (int_of_num 0)) /\
                          int_le
                          (int_mul (int_of_num 3)
                          (int_pow
                           (int_add (int_mul A11 (int_pow x 2))
                           (int_add
                            (int_mul (int_of_num 2)
                            (int_mul A12 (int_mul x y)))
                           (int_mul A22 (int_pow y 2))))
                          2))
                          (int_mul (int_of_num 4) D))) [7]
        proof
          assume int_lt (int_of_num 0) A11 [8];
          !A12 A22.
              int_sub (int_mul A11 A22) (int_pow A12 2) = D
              ==> (?x y.
                       ~(x = (int_of_num 0) /\ y = (int_of_num 0)) /\
                       int_le
                       (int_mul (int_of_num 3)
                       (int_pow
                        (int_add (int_mul A11 (int_pow x 2))
                        (int_add
                         (int_mul (int_of_num 2)
                         (int_mul A12 (int_mul x y)))
                        (int_mul A22 (int_pow y 2))))
                       2))
                       (int_mul (int_of_num 4) D)) [9]
          proof
            let A12 A22 be int;
            int_sub (int_mul A11 A22) (int_pow A12 2) = D
            ==> (?x y.
                     ~(x = (int_of_num 0) /\ y = (int_of_num 0)) /\
                     int_le
                     (int_mul (int_of_num 3)
                     (int_pow
                      (int_add (int_mul A11 (int_pow x 2))
                      (int_add
                       (int_mul (int_of_num 2)
                       (int_mul A12 (int_mul x y)))
                      (int_mul A22 (int_pow y 2))))
                     2))
                     (int_mul (int_of_num 4) D)) [10]
            proof
              assume int_sub (int_mul A11 A22) (int_pow A12 2) = D [11];
              !b.
                  int_le
                  (int_mul (int_abs (int_sub A12 (int_mul A11 b)))
                  (int_of_num 2))
                  A11
                  ==> (?x y.
                           ~(x = (int_of_num 0) /\ y = (int_of_num 0)) /\
                           int_le
                           (int_mul (int_of_num 3)
                           (int_pow
                            (int_add (int_mul A11 (int_pow x 2))
                            (int_add
                             (int_mul (int_of_num 2)
                             (int_mul A12 (int_mul x y)))
                            (int_mul A22 (int_pow y 2))))
                           2))
                           (int_mul (int_of_num 4) D)) [12]
              proof
                let b be int;
                assume int_le
                       (int_mul (int_abs (int_sub A12 (int_mul A11 b)))
                       (int_of_num 2))
                       A11 [13];
                !r.
                    int_neg b = r
                    ==> (?x y.
                             ~(x = (int_of_num 0) /\
                               y = (int_of_num 0)) /\
                             int_le
                             (int_mul (int_of_num 3)
                             (int_pow
                              (int_add (int_mul A11 (int_pow x 2))
                              (int_add
                               (int_mul (int_of_num 2)
                               (int_mul A12 (int_mul x y)))
                              (int_mul A22 (int_pow y 2))))
                             2))
                             (int_mul (int_of_num 4) D)) [14]
                proof
                  let r be int;
                  assume int_neg b = r [15];
                  !A12'.
                      int_add A12 (int_mul A11 r) = A12'
                      ==> (?x y.
                               ~(x = (int_of_num 0) /\
                                 y = (int_of_num 0)) /\
                               int_le
                               (int_mul (int_of_num 3)
                               (int_pow
                                (int_add (int_mul A11 (int_pow x 2))
                                (int_add
                                 (int_mul (int_of_num 2)
                                 (int_mul A12 (int_mul x y)))
                                (int_mul A22 (int_pow y 2))))
                               2))
                               (int_mul (int_of_num 4) D)) [16]
                  proof
                    let A12' be int;
                    assume int_add A12 (int_mul A11 r) = A12' [17];
                    !A22'.
                        int_add (int_mul A11 (int_pow r 2))
                        (int_add
                         (int_mul (int_of_num 2) (int_mul A12 r))
                        A22) =
                        A22'
                        ==> (?x y.
                                 ~(x = (int_of_num 0) /\
                                   y = (int_of_num 0)) /\
                                 int_le
                                 (int_mul (int_of_num 3)
                                 (int_pow
                                  (int_add (int_mul A11 (int_pow x 2))
                                  (int_add
                                   (int_mul (int_of_num 2)
                                   (int_mul A12 (int_mul x y)))
                                  (int_mul A22 (int_pow y 2))))
                                 2))
                                 (int_mul (int_of_num 4) D)) [18]
                    proof
                      let A22' be int;
                      assume int_add (int_mul A11 (int_pow r 2))
                             (int_add
                              (int_mul (int_of_num 2) (int_mul A12 r))
                             A22) =
                             A22' [19];
                      int_le
                      (int_mul (int_abs (int_sub A12 (int_mul A11 b)))
                      (int_of_num 2))
                      A11
                      ==> int_le
                          (int_mul
                           (int_abs
                           (int_add A12 (int_mul A11 (int_neg b))))
                          (int_of_num 2))
                          A11 [20]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC
  [INT_ARITH
     (parse_term
        "(int_add:int->int->int) (A12:int)\n((int_mul:int->int->int) (A11:int) ((int_neg:int->int) (b:int))) =\n(int_sub:int->int->int) (A12:int) ((int_mul:int->int->int) (A11:int) (b:int))")]),3,6,8,11,15,17,19;
                      int_le
                      (int_mul
                       (int_abs
                       (int_add A12 (int_mul A11 (int_neg b))))
                      (int_of_num 2))
                      A11 [21]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(int_le:int->int->bool)\n((int_mul:int->int->int)\n ((int_abs:int->int)\n ((int_sub:int->int->int) (A12:int)\n ((int_mul:int->int->int) (A11:int) (b:int))))\n((int_of_num:num->int)2))\n(A11:int)")),3,6,8,11,13,15,17,19,20;
                      int_le (int_mul (int_abs A12') (int_of_num 2))
                      A11 [22]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["A12'"; "r"]),3,6,8,11,13,15,17,19,21;
                      int_le (int_mul (int_abs A12') (int_of_num 2))
                      A11
                      ==> (?x y.
                               ~(x = (int_of_num 0) /\
                                 y = (int_of_num 0)) /\
                               int_le
                               (int_mul (int_of_num 3)
                               (int_pow
                                (int_add (int_mul A11 (int_pow x 2))
                                (int_add
                                 (int_mul (int_of_num 2)
                                 (int_mul A12 (int_mul x y)))
                                (int_mul A22 (int_pow y 2))))
                               2))
                               (int_mul (int_of_num 4) D)) [23]
                      proof
                        assume int_le
                               (int_mul (int_abs A12') (int_of_num 2))
                               A11 [24];
                        int_sub (int_mul A11 A22) (int_pow A12 2) = D
                        ==> int_sub
                            (int_mul A11
                            (int_add (int_mul A11 (int_pow r 2))
                            (int_add
                             (int_mul (int_of_num 2) (int_mul A12 r))
                            A22)))
                            (int_pow (int_add A12 (int_mul A11 r)) 2) =
                            D [25]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (INT_ARITH_TAC),3,6,8,13,15,17,19,24;
                        int_sub
                        (int_mul A11
                        (int_add (int_mul A11 (int_pow r 2))
                        (int_add
                         (int_mul (int_of_num 2) (int_mul A12 r))
                        A22)))
                        (int_pow (int_add A12 (int_mul A11 r)) 2) =
                        D [26]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(int_sub:int->int->int) ((int_mul:int->int->int) (A11:int) (A22:int))\n((int_pow:int->num->int) (A12:int) 2) =\n(D:int)")),3,6,8,11,13,15,17,19,24,25;
                        int_sub (int_mul A11 A22') (int_pow A12' 2) = D [27]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["A12'"; "A22'"]),3,6,8,11,13,15,17,19,24,26;
                        int_sub (int_mul A11 A22') (int_pow A12' 2) = D
                        ==> (?x y.
                                 ~(x = (int_of_num 0) /\
                                   y = (int_of_num 0)) /\
                                 int_le
                                 (int_mul (int_of_num 3)
                                 (int_pow
                                  (int_add (int_mul A11 (int_pow x 2))
                                  (int_add
                                   (int_mul (int_of_num 2)
                                   (int_mul A12 (int_mul x y)))
                                  (int_mul A22 (int_pow y 2))))
                                 2))
                                 (int_mul (int_of_num 4) D)) [28]
                        proof
                          assume int_sub (int_mul A11 A22')
                                 (int_pow A12' 2) =
                                 D [29];
                          int_mul A11 A22' = int_add D (int_pow A12' 2) [30]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_INT_ARITH_TAC),3,6,8,11,13,15,17,19,24,29;
                          int_le (int_of_num 0) (int_pow A12' 2)
                          ==> int_lt (int_of_num 0)
                              (int_add D (int_pow A12' 2)) [31]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_INT_ARITH_TAC),3,6,8,11,13,15,17,19,24,29;
                          int_lt (int_of_num 0)
                          (int_add D (int_pow A12' 2)) [32]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (ISPEC (parse_term "A12':int") INT_LE_POW_2)),3,6,8,11,13,15,17,19,24,29,31;
                          int_lt (int_of_num 0) (int_mul A11 A22') [33] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(int_mul:int->int->int) (A11:int) (A22':int) =\n(int_add:int->int->int) (D:int) ((int_pow:int->num->int) (A12':int) 2)")
  SUBST1_TAC),3,6,8,11,13,15,17,19,24,29,30,32;
                          int_lt (int_of_num 0) (int_mul A11 A22')
                          ==> int_lt (int_of_num 0) A22' [34]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [INT_LT_MUL_EQ]),3,6,8,11,13,15,17,19,24,29;
                          int_lt (int_of_num 0) A22' [35] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(int_lt:int->int->bool) ((int_of_num:num->int)0)\n((int_mul:int->int->int) (A11:int) (A22':int))")
  MP_TAC),3,6,8,11,13,15,17,19,24,29,33,34;
                          int_lt (int_of_num 0) A22'
                          ==> (?x y.
                                   ~(x = (int_of_num 0) /\
                                     y = (int_of_num 0)) /\
                                   int_le
                                   (int_mul (int_of_num 3)
                                   (int_pow
                                    (int_add
                                     (int_mul A11 (int_pow x 2))
                                    (int_add
                                     (int_mul (int_of_num 2)
                                     (int_mul A12 (int_mul x y)))
                                    (int_mul A22 (int_pow y 2))))
                                   2))
                                   (int_mul (int_of_num 4) D)) [36]
                          proof
                            assume int_lt (int_of_num 0) A22' [37];
                            int_le
                            (int_mul (int_of_num 3) (int_pow A11 2))
                            (int_mul (int_of_num 4) D)
                            ==> (?x y.
                                     ~(x = (int_of_num 0) /\
                                       y = (int_of_num 0)) /\
                                     int_le
                                     (int_mul (int_of_num 3)
                                     (int_pow
                                      (int_add
                                       (int_mul A11 (int_pow x 2))
                                      (int_add
                                       (int_mul (int_of_num 2)
                                       (int_mul A12 (int_mul x y)))
                                      (int_mul A22 (int_pow y 2))))
                                     2))
                                     (int_mul (int_of_num 4) D)) [38]
                            proof
                              assume int_le
                                     (int_mul (int_of_num 3)
                                     (int_pow A11 2))
                                     (int_mul (int_of_num 4) D) [39];
                              ~((int_of_num 1) = (int_of_num 0) /\
                                (int_of_num 0) = (int_of_num 0)) [40]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (INT_ARITH_TAC),3,6,8,11,13,15,17,19,24,29,37,39;
                              int_add
                              (int_mul A11 (int_pow (int_of_num 1) 2))
                              (int_add
                               (int_mul (int_of_num 2)
                               (int_mul A12
                               (int_mul (int_of_num 1) (int_of_num 0))))
                              (int_mul A22 (int_pow (int_of_num 0) 2))) =
                              A11 [41]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC INT_RING),3,6,8,11,13,15,17,19,24,29,37,39;
                              int_le
                              (int_mul (int_of_num 3)
                              (int_pow
                               (int_add
                                (int_mul A11
                                (int_pow (int_of_num 1) 2))
                               (int_add
                                (int_mul (int_of_num 2)
                                (int_mul A12
                                (int_mul (int_of_num 1) (int_of_num 0))))
                               (int_mul A22 (int_pow (int_of_num 0) 2))))
                              2))
                              (int_mul (int_of_num 4) D) [42] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "A11 * (&1:int) pow 2 + &2*A12*(&1)*(&0) + A22*(&0) pow 2 = A11")
  SUBST1_TAC),3,6,8,11,13,15,17,19,24,29,37,39,41,39;
                              ~((int_of_num 1) = (int_of_num 0) /\
                                (int_of_num 0) = (int_of_num 0)) /\
                              int_le
                              (int_mul (int_of_num 3)
                              (int_pow
                               (int_add
                                (int_mul A11
                                (int_pow (int_of_num 1) 2))
                               (int_add
                                (int_mul (int_of_num 2)
                                (int_mul A12
                                (int_mul (int_of_num 1) (int_of_num 0))))
                               (int_mul A22 (int_pow (int_of_num 0) 2))))
                              2))
                              (int_mul (int_of_num 4) D) [43]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,6,8,11,13,15,17,19,24,29,37,39,40,42;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "&1:int"; parse_term "&0:int"]),3,6,8,11,13,15,17,19,24,29,37,39,43;
                            ~int_le
                             (int_mul (int_of_num 3) (int_pow A11 2))
                             (int_mul (int_of_num 4) D)
                            ==> (?x y.
                                     ~(x = (int_of_num 0) /\
                                       y = (int_of_num 0)) /\
                                     int_le
                                     (int_mul (int_of_num 3)
                                     (int_pow
                                      (int_add
                                       (int_mul A11 (int_pow x 2))
                                      (int_add
                                       (int_mul (int_of_num 2)
                                       (int_mul A12 (int_mul x y)))
                                      (int_mul A22 (int_pow y 2))))
                                     2))
                                     (int_mul (int_of_num 4) D)) [44]
                            proof
                              assume ~int_le
                                      (int_mul (int_of_num 3)
                                      (int_pow A11 2))
                                      (int_mul (int_of_num 4) D) [45];
                              int_le
                              (int_mul (int_of_num 4) (int_pow A12' 2))
                              (int_pow A11 2)
                              ==> int_le
                                  (int_mul (int_of_num 4)
                                  (int_add D (int_pow A12' 2)))
                                  (int_add (int_mul (int_of_num 4) D)
                                  (int_pow A11 2)) [46]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (INT_ARITH_TAC),3,6,8,11,13,15,17,19,24,29,37,45;
                              int_le
                              (int_mul (int_of_num 4)
                              (int_add D (int_pow A12' 2)))
                              (int_add (int_mul (int_of_num 4) D)
                              (int_pow A11 2)) [47]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (MATCH_MP SQ_BOUND
     (ASSUME
        (parse_term
           "(int_le:int->int->bool)\n((int_mul:int->int->int) ((int_abs:int->int) (A12':int))\n((int_of_num:num->int)2))\n(A11:int)")))),3,6,8,11,13,15,17,19,24,29,37,45,46;
                              int_le
                              (int_mul (int_of_num 4)
                              (int_mul A11 A22'))
                              (int_add (int_mul (int_of_num 4) D)
                              (int_pow A11 2)) [48] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(int_mul:int->int->int) (A11:int) (A22':int) =\n(int_add:int->int->int) (D:int) ((int_pow:int->num->int) (A12':int) 2)")
  (fun th -> REWRITE_TAC [th])),3,6,8,11,13,15,17,19,24,29,37,45,30,47;
                              int_le
                              (int_mul (int_of_num 4)
                              (int_mul A11 A22'))
                              (int_add (int_mul (int_of_num 4) D)
                              (int_pow A11 2))
                              ==> int_lt A22' A11 [49]
                              proof
                                assume int_le
                                       (int_mul (int_of_num 4)
                                       (int_mul A11 A22'))
                                       (int_add
                                        (int_mul (int_of_num 4) D)
                                       (int_pow A11 2)) [50];
                                int_lt (int_mul (int_of_num 4) D)
                                (int_mul (int_of_num 3)
                                (int_pow A11 2)) [51]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_INT_ARITH_TAC),3,6,8,11,13,15,17,19,24,29,37,45,50;
                                int_lt (int_mul (int_of_num 4) D)
                                (int_mul (int_of_num 3)
                                (int_pow A11 2))
                                ==> int_lt A22' A11 [52]
                                proof
                                  assume int_lt
                                         (int_mul (int_of_num 4) D)
                                         (int_mul (int_of_num 3)
                                         (int_pow A11 2)) [53];
                                  int_le
                                  (int_mul (int_of_num 4)
                                  (int_mul A11 A22'))
                                  (int_add (int_mul (int_of_num 4) D)
                                  (int_pow A11 2))
                                  ==> int_le
                                      (int_mul A11
                                      (int_mul (int_of_num 4) A22'))
                                      (int_add
                                       (int_mul (int_of_num 4) D)
                                      (int_pow A11 2)) [54]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (INT_ARITH_TAC),3,6,8,11,13,15,17,19,24,29,37,45,53;
                                  int_le
                                  (int_mul A11
                                  (int_mul (int_of_num 4) A22'))
                                  (int_add (int_mul (int_of_num 4) D)
                                  (int_pow A11 2)) [55]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(int_le:int->int->bool)\n((int_mul:int->int->int) ((int_of_num:num->int)4)\n((int_mul:int->int->int) (A11:int) (A22':int)))\n((int_add:int->int->int)\n ((int_mul:int->int->int) ((int_of_num:num->int)4) (D:int))\n((int_pow:int->num->int) (A11:int) 2))")),3,6,8,11,13,15,17,19,24,29,37,45,50,53,54;
                                  int_lt (int_mul (int_of_num 4) D)
                                  (int_mul (int_of_num 3)
                                  (int_mul A11 A11))
                                  ==> int_lt
                                      (int_add
                                       (int_mul (int_of_num 4) D)
                                      (int_mul A11 A11))
                                      (int_mul A11
                                      (int_mul (int_of_num 4) A11)) [56]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (INT_ARITH_TAC),3,6,8,11,13,15,17,19,24,29,37,45,50;
                                  int_lt (int_mul (int_of_num 4) D)
                                  (int_mul (int_of_num 3)
                                  (int_pow A11 2))
                                  ==> int_lt
                                      (int_add
                                       (int_mul (int_of_num 4) D)
                                      (int_mul A11 A11))
                                      (int_mul A11
                                      (int_mul (int_of_num 4) A11)) [57]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INT_POW_2]),3,6,8,11,13,15,17,19,24,29,37,45,50,56;
                                  int_lt
                                  (int_add (int_mul (int_of_num 4) D)
                                  (int_mul A11 A11))
                                  (int_mul A11
                                  (int_mul (int_of_num 4) A11)) [58]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(int_lt:int->int->bool)\n((int_mul:int->int->int) ((int_of_num:num->int)4) (D:int))\n((int_mul:int->int->int) ((int_of_num:num->int)3)\n((int_pow:int->num->int) (A11:int) 2))")),3,6,8,11,13,15,17,19,24,29,37,45,50,53,57;
                                  int_lt
                                  (int_add (int_mul (int_of_num 4) D)
                                  (int_pow A11 2))
                                  (int_mul A11
                                  (int_mul (int_of_num 4) A11)) [59]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INT_POW_2]),3,6,8,11,13,15,17,19,24,29,37,45,50,53,58;
                                  int_le
                                  (int_mul A11
                                  (int_mul (int_of_num 4) A22'))
                                  (int_add (int_mul (int_of_num 4) D)
                                  (int_pow A11 2)) /\
                                  int_lt
                                  (int_add (int_mul (int_of_num 4) D)
                                  (int_pow A11 2))
                                  (int_mul A11
                                  (int_mul (int_of_num 4) A11)) [60]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,6,8,11,13,15,17,19,24,29,37,45,50,53,55,59;
                                  ?y.
                                      int_le
                                      (int_mul A11
                                      (int_mul (int_of_num 4) A22'))
                                      y /\
                                      int_lt y
                                      (int_mul A11
                                      (int_mul (int_of_num 4) A11)) [61]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(int_add:int->int->int)\n((int_mul:int->int->int) ((int_of_num:num->int)4) (D:int))\n((int_pow:int->num->int) (A11:int) 2)")),3,6,8,11,13,15,17,19,24,29,37,45,50,53,60;
                                  int_lt
                                  (int_mul A11
                                  (int_mul (int_of_num 4) A22'))
                                  (int_mul A11
                                  (int_mul (int_of_num 4) A11)) [62]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INT_LET_TRANS),3,6,8,11,13,15,17,19,24,29,37,45,50,53,61;
                                  int_lt (int_mul (int_of_num 4) A22')
                                  (int_mul (int_of_num 4) A11)
                                  ==> int_lt A22' A11 [63]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (INT_ARITH_TAC),3,6,8,11,13,15,17,19,24,29,37,45,50,53;
                                  int_lt
                                  (int_mul A11
                                  (int_mul (int_of_num 4) A22'))
                                  (int_mul A11
                                  (int_mul (int_of_num 4) A11))
                                  ==> int_lt A22' A11 [64]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [INT_LT_LMUL_EQ]),3,6,8,11,13,15,17,19,24,29,37,45,50,53,63;
                                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(int_lt:int->int->bool)\n((int_mul:int->int->int) (A11:int)\n((int_mul:int->int->int) ((int_of_num:num->int)4) (A22':int)))\n((int_mul:int->int->int) (A11:int)\n((int_mul:int->int->int) ((int_of_num:num->int)4) (A11:int)))")
  MP_TAC),3,6,8,11,13,15,17,19,24,29,37,45,50,53,62,64;
                              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(int_lt:int->int->bool)\n((int_mul:int->int->int) ((int_of_num:num->int)4) (D:int))\n((int_mul:int->int->int) ((int_of_num:num->int)3)\n((int_pow:int->num->int) (A11:int) 2))")
  ASSUME_TAC),3,6,8,11,13,15,17,19,24,29,37,45,50,51,52;
                              int_lt A22' A11 [65] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(int_le:int->int->bool)\n((int_mul:int->int->int) ((int_of_num:num->int)4)\n((int_mul:int->int->int) (A11:int) (A22':int)))\n((int_add:int->int->int)\n ((int_mul:int->int->int) ((int_of_num:num->int)4) (D:int))\n((int_pow:int->num->int) (A11:int) 2))")
  ASSUME_TAC),3,6,8,11,13,15,17,19,24,29,37,45,48,49;
                              int_lt A22' A11
                              ==> (?x y.
                                       ~(x = (int_of_num 0) /\
                                         y = (int_of_num 0)) /\
                                       int_le
                                       (int_mul (int_of_num 3)
                                       (int_pow
                                        (int_add
                                         (int_mul A11 (int_pow x 2))
                                        (int_add
                                         (int_mul (int_of_num 2)
                                         (int_mul A12 (int_mul x y)))
                                        (int_mul A22 (int_pow y 2))))
                                       2))
                                       (int_mul (int_of_num 4) D)) [66]
                              proof
                                assume int_lt A22' A11 [67];
                                int_lt (int_abs A22') (int_abs A11) [68]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_INT_ARITH_TAC),3,8,11,13,15,17,19,24,29,37,45,67;
                                int_sub (int_mul A11 A22')
                                (int_pow A12' 2) =
                                D
                                ==> int_sub (int_mul A22' A11)
                                    (int_pow A12' 2) =
                                    D [69]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (INT_ARITH_TAC),3,8,11,13,15,17,19,24,37,45,67;
                                int_sub (int_mul A22' A11)
                                (int_pow A12' 2) =
                                D [70]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(int_sub:int->int->int) ((int_mul:int->int->int) (A11:int) (A22':int))\n((int_pow:int->num->int) (A12':int) 2) =\n(D:int)")),3,8,11,13,15,17,19,24,29,37,45,67,69;
                                !x' y'.
                                    int_le
                                    (int_mul (int_of_num 3)
                                    (int_pow
                                     (int_add
                                      (int_mul A22' (int_pow x' 2))
                                     (int_add
                                      (int_mul (int_of_num 2)
                                      (int_mul A12' (int_mul x' y')))
                                     (int_mul A11 (int_pow y' 2))))
                                    2))
                                    (int_mul (int_of_num 4) D)
                                    ==> ~(x' = (int_of_num 0) /\
                                          y' = (int_of_num 0))
                                    ==> (?x y.
                                             ~(x = (int_of_num 0) /\
                                               y = (int_of_num 0)) /\
                                             int_le
                                             (int_mul (int_of_num 3)
                                             (int_pow
                                              (int_add
                                               (int_mul A11
                                               (int_pow x 2))
                                              (int_add
                                               (int_mul (int_of_num 2)
                                               (int_mul A12
                                               (int_mul x y)))
                                              (int_mul A22
                                              (int_pow y 2))))
                                             2))
                                             (int_mul (int_of_num 4) D)) [71]
                                proof
                                  let x' y' be int;
                                  assume int_le
                                         (int_mul (int_of_num 3)
                                         (int_pow
                                          (int_add
                                           (int_mul A22'
                                           (int_pow x' 2))
                                          (int_add
                                           (int_mul (int_of_num 2)
                                           (int_mul A12'
                                           (int_mul x' y')))
                                          (int_mul A11 (int_pow y' 2))))
                                         2))
                                         (int_mul (int_of_num 4) D) [72];
                                  assume ~(x' = (int_of_num 0) /\
                                           y' = (int_of_num 0)) [73];
                                  x' = (int_of_num 0)
                                  ==> ~(int_add y' (int_mul r x') =
                                        (int_of_num 0) /\
                                        x' = (int_of_num 0)) [74]
                                  proof
                                    assume x' = (int_of_num 0) [75];
                                    ~(x' = (int_of_num 0) /\
                                      y' = (int_of_num 0))
                                    ==> ~(int_add y' (int_mul r x') =
                                          (int_of_num 0) /\
                                          x' = (int_of_num 0)) [76]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [INT_MUL_RZERO; INT_ADD_RID]),3,8,11,13,15,17,19,24,29,37,45,67,72,75;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "~((x':int) = (int_of_num:num->int)0 /\\ (y':int) = (int_of_num:num->int)0)")),3,8,11,13,15,17,19,24,29,37,45,67,73,72,75,76;
                                  ~(x' = (int_of_num 0))
                                  ==> ~(int_add y' (int_mul r x') =
                                        (int_of_num 0) /\
                                        x' = (int_of_num 0)) [77]
                                  proof
                                    assume ~(x' = (int_of_num 0)) [78];
                                  qed
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,8,11,13,15,17,19,24,29,37,45,67,73,72,78;
                                  ~(int_add y' (int_mul r x') =
                                    (int_of_num 0) /\
                                    x' = (int_of_num 0)) [79]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(x':int) = (int_of_num:num->int)0")),3,8,11,13,15,17,19,24,29,37,45,67,73,72,74,77;
                                  int_add
                                  (int_mul A11
                                  (int_pow (int_add y' (int_mul r x'))
                                  2))
                                  (int_add
                                   (int_mul (int_of_num 2)
                                   (int_mul A12
                                   (int_mul (int_add y' (int_mul r x'))
                                   x')))
                                  (int_mul A22 (int_pow x' 2))) =
                                  int_add
                                  (int_mul
                                   (int_add (int_mul A11 (int_pow r 2))
                                   (int_add
                                    (int_mul (int_of_num 2)
                                    (int_mul A12 r))
                                   A22))
                                  (int_pow x' 2))
                                  (int_add
                                   (int_mul (int_of_num 2)
                                   (int_mul
                                    (int_add A12 (int_mul A11 r))
                                   (int_mul x' y')))
                                  (int_mul A11 (int_pow y' 2))) [80]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC INT_RING),3,8,11,13,15,17,19,24,29,37,45,67,73,72;
                                  int_add
                                  (int_mul A11
                                  (int_pow (int_add y' (int_mul r x'))
                                  2))
                                  (int_add
                                   (int_mul (int_of_num 2)
                                   (int_mul A12
                                   (int_mul (int_add y' (int_mul r x'))
                                   x')))
                                  (int_mul A22 (int_pow x' 2))) =
                                  int_add (int_mul A22' (int_pow x' 2))
                                  (int_add
                                   (int_mul (int_of_num 2)
                                   (int_mul A12' (int_mul x' y')))
                                  (int_mul A11 (int_pow y' 2))) [81]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["A22'"; "A12'"]),3,8,11,13,15,17,19,24,29,37,45,67,73,72,80;
                                  int_add
                                  (int_mul A11
                                  (int_pow (int_add y' (int_mul r x'))
                                  2))
                                  (int_add
                                   (int_mul (int_of_num 2)
                                   (int_mul A12
                                   (int_mul (int_add y' (int_mul r x'))
                                   x')))
                                  (int_mul A22 (int_pow x' 2))) =
                                  int_add (int_mul A22' (int_pow x' 2))
                                  (int_add
                                   (int_mul (int_of_num 2)
                                   (int_mul A12' (int_mul x' y')))
                                  (int_mul A11 (int_pow y' 2)))
                                  ==> int_le
                                      (int_mul (int_of_num 3)
                                      (int_pow
                                       (int_add
                                        (int_mul A11
                                        (int_pow
                                         (int_add y' (int_mul r x'))
                                        2))
                                       (int_add
                                        (int_mul (int_of_num 2)
                                        (int_mul A12
                                        (int_mul
                                         (int_add y' (int_mul r x'))
                                        x')))
                                       (int_mul A22 (int_pow x' 2))))
                                      2))
                                      (int_mul (int_of_num 4) D) [82]
                                  proof
                                    assume int_add
                                           (int_mul A11
                                           (int_pow
                                            (int_add y' (int_mul r x'))
                                           2))
                                           (int_add
                                            (int_mul (int_of_num 2)
                                            (int_mul A12
                                            (int_mul
                                             (int_add y'
                                             (int_mul r x'))
                                            x')))
                                           (int_mul A22 (int_pow x' 2))) =
                                           int_add
                                           (int_mul A22'
                                           (int_pow x' 2))
                                           (int_add
                                            (int_mul (int_of_num 2)
                                            (int_mul A12'
                                            (int_mul x' y')))
                                           (int_mul A11 (int_pow y' 2))) [83];
                                  qed
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,8,11,13,15,17,19,24,29,37,45,67,73,72,83;
                                  int_le
                                  (int_mul (int_of_num 3)
                                  (int_pow
                                   (int_add
                                    (int_mul A11
                                    (int_pow
                                     (int_add y' (int_mul r x'))
                                    2))
                                   (int_add
                                    (int_mul (int_of_num 2)
                                    (int_mul A12
                                    (int_mul
                                     (int_add y' (int_mul r x'))
                                    x')))
                                   (int_mul A22 (int_pow x' 2))))
                                  2))
                                  (int_mul (int_of_num 4) D) [84] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(int_add:int->int->int)\n((int_mul:int->int->int) (A11:int)\n((int_pow:int->num->int)\n ((int_add:int->int->int) (y':int)\n ((int_mul:int->int->int) (r:int) (x':int)))\n2))\n((int_add:int->int->int)\n ((int_mul:int->int->int) ((int_of_num:num->int)2)\n ((int_mul:int->int->int) (A12:int)\n ((int_mul:int->int->int)\n  ((int_add:int->int->int) (y':int)\n  ((int_mul:int->int->int) (r:int) (x':int)))\n (x':int))))\n((int_mul:int->int->int) (A22:int) ((int_pow:int->num->int) (x':int) 2))) =\n(int_add:int->int->int)\n((int_mul:int->int->int) (A22':int) ((int_pow:int->num->int) (x':int) 2))\n((int_add:int->int->int)\n ((int_mul:int->int->int) ((int_of_num:num->int)2)\n ((int_mul:int->int->int) (A12':int)\n ((int_mul:int->int->int) (x':int) (y':int))))\n((int_mul:int->int->int) (A11:int) ((int_pow:int->num->int) (y':int) 2)))")
  ASSUME_TAC),3,8,11,13,15,17,19,24,29,37,45,67,73,72,81,82;
                                  ~(int_add y' (int_mul r x') =
                                    (int_of_num 0) /\
                                    x' = (int_of_num 0)) /\
                                  int_le
                                  (int_mul (int_of_num 3)
                                  (int_pow
                                   (int_add
                                    (int_mul A11
                                    (int_pow
                                     (int_add y' (int_mul r x'))
                                    2))
                                   (int_add
                                    (int_mul (int_of_num 2)
                                    (int_mul A12
                                    (int_mul
                                     (int_add y' (int_mul r x'))
                                    x')))
                                   (int_mul A22 (int_pow x' 2))))
                                  2))
                                  (int_mul (int_of_num 4) D) [85]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,8,11,13,15,17,19,24,29,37,45,67,73,72,79,84;
                                  ?y.
                                      ~(int_add y' (int_mul r x') =
                                        (int_of_num 0) /\
                                        y = (int_of_num 0)) /\
                                      int_le
                                      (int_mul (int_of_num 3)
                                      (int_pow
                                       (int_add
                                        (int_mul A11
                                        (int_pow
                                         (int_add y' (int_mul r x'))
                                        2))
                                       (int_add
                                        (int_mul (int_of_num 2)
                                        (int_mul A12
                                        (int_mul
                                         (int_add y' (int_mul r x'))
                                        y)))
                                       (int_mul A22 (int_pow y 2))))
                                      2))
                                      (int_mul (int_of_num 4) D) [86]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "x':int")),3,8,11,13,15,17,19,24,29,37,45,67,73,72,85;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "y' + r * x':int")),3,8,11,13,15,17,19,24,29,37,45,67,73,72,86;
                                (?x y'.
                                     ~(x = (int_of_num 0) /\
                                       y' = (int_of_num 0)) /\
                                     int_le
                                     (int_mul (int_of_num 3)
                                     (int_pow
                                      (int_add
                                       (int_mul A22' (int_pow x 2))
                                      (int_add
                                       (int_mul (int_of_num 2)
                                       (int_mul A12' (int_mul x y')))
                                      (int_mul A11 (int_pow y' 2))))
                                     2))
                                     (int_mul (int_of_num 4) D))
                                ==> (?x y.
                                         ~(x = (int_of_num 0) /\
                                           y = (int_of_num 0)) /\
                                         int_le
                                         (int_mul (int_of_num 3)
                                         (int_pow
                                          (int_add
                                           (int_mul A11 (int_pow x 2))
                                          (int_add
                                           (int_mul (int_of_num 2)
                                           (int_mul A12 (int_mul x y)))
                                          (int_mul A22 (int_pow y 2))))
                                         2))
                                         (int_mul (int_of_num 4) D)) [87]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "x':int")
     (X_CHOOSE_THEN (parse_term "y':int") STRIP_ASSUME_TAC))),3,8,11,13,15,17,19,24,29,37,45,67,71;
                                (int_sub (int_mul A22' A11)
                                 (int_pow A12' 2) =
                                 D
                                 ==> (?x y'.
                                          ~(x = (int_of_num 0) /\
                                            y' = (int_of_num 0)) /\
                                          int_le
                                          (int_mul (int_of_num 3)
                                          (int_pow
                                           (int_add
                                            (int_mul A22'
                                            (int_pow x 2))
                                           (int_add
                                            (int_mul (int_of_num 2)
                                            (int_mul A12'
                                            (int_mul x y')))
                                           (int_mul A11 (int_pow y' 2))))
                                          2))
                                          (int_mul (int_of_num 4) D)))
                                ==> (?x y.
                                         ~(x = (int_of_num 0) /\
                                           y = (int_of_num 0)) /\
                                         int_le
                                         (int_mul (int_of_num 3)
                                         (int_pow
                                          (int_add
                                           (int_mul A11 (int_pow x 2))
                                          (int_add
                                           (int_mul (int_of_num 2)
                                           (int_mul A12 (int_mul x y)))
                                          (int_mul A22 (int_pow y 2))))
                                         2))
                                         (int_mul (int_of_num 4) D)) [88]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),3,8,11,13,15,17,19,24,29,37,45,67,70,87;
                                (!A12 A22.
                                     int_sub (int_mul A22' A22)
                                     (int_pow A12 2) =
                                     D
                                     ==> (?x y'.
                                              ~(x = (int_of_num 0) /\
                                                y' = (int_of_num 0)) /\
                                              int_le
                                              (int_mul (int_of_num 3)
                                              (int_pow
                                               (int_add
                                                (int_mul A22'
                                                (int_pow x 2))
                                               (int_add
                                                (int_mul (int_of_num 2)
                                                (int_mul A12
                                                (int_mul x y')))
                                               (int_mul A22
                                               (int_pow y' 2))))
                                              2))
                                              (int_mul (int_of_num 4)
                                              D)))
                                ==> (?x y.
                                         ~(x = (int_of_num 0) /\
                                           y = (int_of_num 0)) /\
                                         int_le
                                         (int_mul (int_of_num 3)
                                         (int_pow
                                          (int_add
                                           (int_mul A11 (int_pow x 2))
                                          (int_add
                                           (int_mul (int_of_num 2)
                                           (int_mul A12 (int_mul x y)))
                                          (int_mul A22 (int_pow y 2))))
                                         2))
                                         (int_mul (int_of_num 4) D)) [89]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPECL [parse_term "A12':int"; parse_term "A11:int"]))),3,8,11,13,15,17,19,24,29,37,45,67,88;
                                (int_lt (int_of_num 0) A22'
                                 ==> (!A12 A22.
                                          int_sub (int_mul A22' A22)
                                          (int_pow A12 2) =
                                          D
                                          ==> (?x y'.
                                                   ~(x = (int_of_num 0) /\
                                                     y' =
                                                     (int_of_num 0)) /\
                                                   int_le
                                                   (int_mul
                                                    (int_of_num 3)
                                                   (int_pow
                                                    (int_add
                                                     (int_mul A22'
                                                     (int_pow x 2))
                                                    (int_add
                                                     (int_mul
                                                      (int_of_num 2)
                                                     (int_mul A12
                                                     (int_mul x y')))
                                                    (int_mul A22
                                                    (int_pow y' 2))))
                                                   2))
                                                   (int_mul
                                                    (int_of_num 4)
                                                   D))))
                                ==> (?x y.
                                         ~(x = (int_of_num 0) /\
                                           y = (int_of_num 0)) /\
                                         int_le
                                         (int_mul (int_of_num 3)
                                         (int_pow
                                          (int_add
                                           (int_mul A11 (int_pow x 2))
                                          (int_add
                                           (int_mul (int_of_num 2)
                                           (int_mul A12 (int_mul x y)))
                                          (int_mul A22 (int_pow y 2))))
                                         2))
                                         (int_mul (int_of_num 4) D)) [90]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),3,8,11,13,15,17,19,24,29,37,45,67,37,89;
                                (int_lt (int_abs A22') (int_abs A11)
                                 ==> int_lt (int_of_num 0) A22'
                                 ==> (!A12 A22.
                                          int_sub (int_mul A22' A22)
                                          (int_pow A12 2) =
                                          D
                                          ==> (?x y'.
                                                   ~(x = (int_of_num 0) /\
                                                     y' =
                                                     (int_of_num 0)) /\
                                                   int_le
                                                   (int_mul
                                                    (int_of_num 3)
                                                   (int_pow
                                                    (int_add
                                                     (int_mul A22'
                                                     (int_pow x 2))
                                                    (int_add
                                                     (int_mul
                                                      (int_of_num 2)
                                                     (int_mul A12
                                                     (int_mul x y')))
                                                    (int_mul A22
                                                    (int_pow y' 2))))
                                                   2))
                                                   (int_mul
                                                    (int_of_num 4)
                                                   D))))
                                ==> (?x y.
                                         ~(x = (int_of_num 0) /\
                                           y = (int_of_num 0)) /\
                                         int_le
                                         (int_mul (int_of_num 3)
                                         (int_pow
                                          (int_add
                                           (int_mul A11 (int_pow x 2))
                                          (int_add
                                           (int_mul (int_of_num 2)
                                           (int_mul A12 (int_mul x y)))
                                          (int_mul A22 (int_pow y 2))))
                                         2))
                                         (int_mul (int_of_num 4) D)) [91]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),3,8,11,13,15,17,19,24,29,37,45,67,68,90;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "A22':int")))),3,6,8,11,13,15,17,19,24,29,37,45,67,91;
                            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(int_lt:int->int->bool) (A22':int) (A11:int)")
  ASSUME_TAC),3,6,8,11,13,15,17,19,24,29,37,45,65,66;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC
  (parse_term
     "(int_le:int->int->bool)\n((int_mul:int->int->int) ((int_of_num:num->int)3)\n((int_pow:int->num->int) (A11:int) 2))\n((int_mul:int->int->int) ((int_of_num:num->int)4) (D:int))")),3,6,8,11,13,15,17,19,24,29,37,38,44;
                        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "(int_lt:int->int->bool) ((int_of_num:num->int)0) (A22':int)")
  ASSUME_TAC),3,6,8,11,13,15,17,19,24,29,35,36;
                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(int_sub:int->int->int) ((int_mul:int->int->int) (A11:int) (A22':int))\n((int_pow:int->num->int) (A12':int) 2) =\n(D:int)")
  ASSUME_TAC),3,6,8,11,13,15,17,19,24,27,28;
                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(int_le:int->int->bool)\n((int_mul:int->int->int) ((int_abs:int->int) (A12':int))\n((int_of_num:num->int)2))\n(A11:int)")
  ASSUME_TAC),3,6,8,11,13,15,17,19,22,23;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "(A22':int) =\n(int_add:int->int->int)\n((int_mul:int->int->int) (A11:int) ((int_pow:int->num->int) (r:int) 2))\n((int_add:int->int->int)\n ((int_mul:int->int->int) ((int_of_num:num->int)2)\n ((int_mul:int->int->int) (A12:int) (r:int)))\n(A22:int))")),3,6,8,11,13,15,17,18;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "(A12':int) =\n(int_add:int->int->int) (A12:int) ((int_mul:int->int->int) (A11:int) (r:int))")),3,6,8,11,13,15,16;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "r = --b:int")),3,6,8,11,13,14;
              (?b.
                   int_le
                   (int_mul (int_abs (int_sub A12 (int_mul A11 b)))
                   (int_of_num 2))
                   A11)
              ==> (?x y.
                       ~(x = (int_of_num 0) /\ y = (int_of_num 0)) /\
                       int_le
                       (int_mul (int_of_num 3)
                       (int_pow
                        (int_add (int_mul A11 (int_pow x 2))
                        (int_add
                         (int_mul (int_of_num 2)
                         (int_mul A12 (int_mul x y)))
                        (int_mul A22 (int_pow y 2))))
                       2))
                       (int_mul (int_of_num 4) D)) [92]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "b:int"))),3,6,8,11,12;
              (int_lt (int_of_num 0) A11
               ==> (?b.
                        int_le
                        (int_mul
                         (int_abs (int_sub A12 (int_mul A11 b)))
                        (int_of_num 2))
                        A11))
              ==> (?x y.
                       ~(x = (int_of_num 0) /\ y = (int_of_num 0)) /\
                       int_le
                       (int_mul (int_of_num 3)
                       (int_pow
                        (int_add (int_mul A11 (int_pow x 2))
                        (int_add
                         (int_mul (int_of_num 2)
                         (int_mul A12 (int_mul x y)))
                        (int_mul A22 (int_pow y 2))))
                       2))
                       (int_mul (int_of_num 4) D)) [93]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,6,8,11,92;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC (SPECL [parse_term "A12:int"; parse_term "A11:int"] INT_BALANCED_REM)),3,6,8,11,93;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),3,6,8,10;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT GEN_TAC),3,6,8,9;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),3,6,7;
    qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),3,5;
    (!A11. int_le (int_of_num 0) (int_abs A11)) /\
    (!A11.
    (!y.
    int_lt (int_abs y) (int_abs A11)
    ==> int_lt (int_of_num 0) y
    ==> (!A12 A22.
             int_sub (int_mul y A22) (int_pow A12 2) = D
             ==> (?x y'.
                      ~(x = (int_of_num 0) /\ y' = (int_of_num 0)) /\
                      int_le
                      (int_mul (int_of_num 3)
                      (int_pow
                       (int_add (int_mul y (int_pow x 2))
                       (int_add
                        (int_mul (int_of_num 2)
                        (int_mul A12 (int_mul x y')))
                       (int_mul A22 (int_pow y' 2))))
                      2))
                      (int_mul (int_of_num 4) D))))
    ==> int_lt (int_of_num 0) A11
    ==> (!A12 A22.
        int_sub (int_mul A11 A22) (int_pow A12 2) = D
        ==> (?x y.
                 ~(x = (int_of_num 0) /\ y = (int_of_num 0)) /\
                 int_le
                 (int_mul (int_of_num 3)
                 (int_pow
                  (int_add (int_mul A11 (int_pow x 2))
                  (int_add
                   (int_mul (int_of_num 2) (int_mul A12 (int_mul x y)))
                  (int_mul A22 (int_pow y 2))))
                 2))
                 (int_mul (int_of_num 4) D)))) [94]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_ABS_POS]),3,4;
    ?m.
    (!A11. int_le (int_of_num 0) (m A11)) /\
    (!A11.
    (!y.
        int_lt (m y) (m A11)
        ==> int_lt (int_of_num 0) y
        ==> (!A12 A22.
                 int_sub (int_mul y A22) (int_pow A12 2) = D
                 ==> (?x y'.
                          ~(x = (int_of_num 0) /\ y' = (int_of_num 0)) /\
                          int_le
                          (int_mul (int_of_num 3)
                          (int_pow
                           (int_add (int_mul y (int_pow x 2))
                           (int_add
                            (int_mul (int_of_num 2)
                            (int_mul A12 (int_mul x y')))
                           (int_mul A22 (int_pow y' 2))))
                          2))
                          (int_mul (int_of_num 4) D))))
    ==> int_lt (int_of_num 0) A11
    ==> (!A12 A22.
            int_sub (int_mul A11 A22) (int_pow A12 2) = D
            ==> (?x y.
                     ~(x = (int_of_num 0) /\ y = (int_of_num 0)) /\
                     int_le
                     (int_mul (int_of_num 3)
                     (int_pow
                      (int_add (int_mul A11 (int_pow x 2))
                      (int_add
                       (int_mul (int_of_num 2)
                       (int_mul A12 (int_mul x y)))
                      (int_mul A22 (int_pow y 2))))
                     2))
                     (int_mul (int_of_num 4) D)))) [95]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "abs:int->int")),3,94;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC WF_INT_MEASURE),3,95;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The minimal represented value of a positive-definite ternary form, and    *)
(* its primitivity (Nathanson, start of Lemma 1.6). TERNARY_MIN: the form    *)
(* attains a least value over nonzero integer vectors (well-ordering of the  *)
(* nonnegative integers, INT_WOP). MIN_PRIMITIVE: that minimizing vector is  *)
(* primitive -- if a common divisor g divided all coordinates then F scales  *)
(* by g^2, giving a strictly smaller value, so g is a unit. A determinant-1  *)
(* integer matrix is injective, which transfers nonzeroness through          *)
(* conjugation.                                                              *)
(* ------------------------------------------------------------------------- *)

let INT_GCD3_EXISTS = Miz3_inline.prove
 (`!a b c:int. ?d. d divides a /\ d divides b /\ d divides c /\
                   (?x y z. d = a * x + b * y + c * z)`,
  ("@binding:Autoformalization/three_squares.ml:377:4:INT_GCD3_EXISTS:0", {miz|!a b c. (exists d.
    d divides a /\
    d divides b /\
    d divides c /\
    (exists x y z. d = a * x + b * y + c * z))
proof
  let a b c be int;
  now [sufficient2]
    let x y e be int;
    assume e divides a [hyp];
    assume e divides b [hyp2];
    assume e = a * x + b * y [hyp3];
    thus exists d.
        d divides a /\
        d divides b /\
        d divides c /\
        (exists x y z. d = a * x + b * y + c * z)
    proof
      now [sufficient4]
        let x' y' d be int;
        assume d divides e [hyp4];
        assume d divides c [hyp5];
        assume d = e * x' + c * y' [hyp6];
        thus exists d.
            d divides a /\
            d divides b /\
            d divides c /\
            (exists x y z. d = a * x + b * y + c * z)
        proof
          d divides a [branch] by ASM_MESON_TAC [INT_DIVIDES_TRANS], hyp, hyp2, hyp3, hyp4, hyp5, hyp6;
          d divides b [branch2] by ASM_MESON_TAC [INT_DIVIDES_TRANS], hyp, hyp2, hyp3, hyp4, hyp5, hyp6;
          exists x y z. d = a * x + b * y + c * z [branch3]
          proof
            d = e * x' + c * y' /\ e = a * x + b * y
            ==> (exists x y z. d = a * x + b * y + c * z) [sufficient8]
            proof
              assume d = e * x' + c * y' /\ e = a * x + b * y [hyp7];
              d = a * x * x' + b * y * x' + c * y' [sufficient9] by (ASM_REWRITE_TAC [] THEN INT_ARITH_TAC), hyp, hyp2, hyp4, hyp5, hyp7;
            qed by MAP_EVERY EXISTS_TAC
              [`x * x':int`; `y * x':int`; `y':int`], hyp, hyp2, hyp4, hyp5, hyp7, sufficient9;
            d = e * x' + c * y'
            ==> e = a * x + b * y
            ==> (exists x y z. d = a * x + b * y + c * z) [sufficient7] by REWRITE_TAC [IMP_IMP], sufficient8;
            e = a * x + b * y ==> (exists x y z. d = a * x + b * y + c * z) [sufficient6] by MATCH_MP_TAC, sufficient7, hyp6;
          qed by MATCH_MP_TAC, sufficient6, hyp3;
          d divides a /\
          d divides b /\
          d divides c /\
          (exists x y z. d = a * x + b * y + c * z) [sufficient5] by REPEAT CONJ_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, branch, branch2, branch3;
        qed by EXISTS_TAC `d:int`, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient5;
      end;
      (exists d.
           d divides e /\ d divides c /\ (exists x y. d = e * x + c * y))
      ==> (exists d.
               d divides a /\
               d divides b /\
               d divides c /\
               (exists x y z. d = a * x + b * y + c * z)) [sufficient3] by DISCH_THEN (X_CHOOSE_THEN `d:int` STRIP_ASSUME_TAC), hyp, hyp2, hyp3, sufficient4;
    qed by MP_TAC (SPECL [`e:int`; `c:int`] INT_GCD_EXISTS), hyp, hyp2, hyp3, sufficient3;
  end;
  (exists d.
       d divides a /\ d divides b /\ (exists x y. d = a * x + b * y))
  ==> (exists d.
           d divides a /\
           d divides b /\
           d divides c /\
           (exists x y z. d = a * x + b * y + c * z)) [sufficient] by DISCH_THEN (X_CHOOSE_THEN `e:int` STRIP_ASSUME_TAC), sufficient2;
qed by MP_TAC (SPECL [`a:int`; `b:int`] INT_GCD_EXISTS), sufficient;
|miz}));;

let TERNARY_MIN = Miz3_inline.prove
 (`!a11 a12 a13 a22 a23 a33:int.
     (!x y z. ~(x = &0 /\ y = &0 /\ z = &0)
              ==> &0 < a11 * x pow 2 + a22 * y pow 2 + a33 * z pow 2 +
                       &2 * a12 * x * y + &2 * a13 * x * z + &2 * a23 * y * z)
     ==> ?v1 v2 v3.
            ~(v1 = &0 /\ v2 = &0 /\ v3 = &0) /\
            (!x y z. ~(x = &0 /\ y = &0 /\ z = &0)
                     ==> a11 * v1 pow 2 + a22 * v2 pow 2 + a33 * v3 pow 2 +
                         &2 * a12 * v1 * v2 + &2 * a13 * v1 * v3 +
                         &2 * a23 * v2 * v3
                         <= a11 * x pow 2 + a22 * y pow 2 + a33 * z pow 2 +
                            &2 * a12 * x * y + &2 * a13 * x * z +
                            &2 * a23 * y * z)`,
  ("@binding:Autoformalization/three_squares.ml:398:4:TERNARY_MIN:0", {miz|!(a11:int) a12 a13 a22 a23 a33. ((forall x y z.
     ~(x = &0 /\ y = &0 /\ z = &0)
     ==> &0 <
         a11 * x pow 2 +
         a22 * y pow 2 +
         a33 * z pow 2 +
         &2 * a12 * x * y +
         &2 * a13 * x * z +
         &2 * a23 * y * z)
==> (exists v1 v2 v3.
         ~(v1 = &0 /\ v2 = &0 /\ v3 = &0) /\
         (forall x y z.
              ~(x = &0 /\ y = &0 /\ z = &0)
              ==> a11 * v1 pow 2 +
                  a22 * v2 pow 2 +
                  a33 * v3 pow 2 +
                  &2 * a12 * v1 * v2 +
                  &2 * a13 * v1 * v3 +
                  &2 * a23 * v2 * v3 <=
                  a11 * x pow 2 +
                  a22 * y pow 2 +
                  a33 * z pow 2 +
                  &2 * a12 * x * y +
                  &2 * a13 * x * z +
                  &2 * a23 * y * z)))
proof
  let a11 a12 a13 a22 a23 a33 be int;
  assume forall x y z.
      ~(x = &0 /\ y = &0 /\ z = &0)
      ==> &0 <
          a11 * x pow 2 +
          a22 * y pow 2 +
          a33 * z pow 2 +
          &2 * a12 * x * y +
          &2 * a13 * x * z +
          &2 * a23 * y * z [hyp];
  exists v.
      &0 <= v /\
      (exists x y z.
           ~(x = &0 /\ y = &0 /\ z = &0) /\
           v =
           a11 * x pow 2 +
           a22 * y pow 2 +
           a33 * z pow 2 +
           &2 * a12 * x * y +
           &2 * a13 * x * z +
           &2 * a23 * y * z) [first]
  proof
    take a11 * &1 pow 2 +
    a22 * &0 pow 2 +
    a33 * &0 pow 2 +
    &2 * a12 * &1 * &0 +
    &2 * a13 * &1 * &0 +
    &2 * a23 * &0 * &0;
    thus &0 <=
    a11 * &1 pow 2 +
    a22 * &0 pow 2 +
    a33 * &0 pow 2 +
    &2 * a12 * &1 * &0 +
    &2 * a13 * &1 * &0 +
    &2 * a23 * &0 * &0
    proof
      ~(&1 = (&0 :int) /\ (&0 :int) = (&0 :int) /\ (&0 :int) = (&0 :int))
      ==> (&0 :int) <
          a11 * &1 pow 2 +
          a22 * (&0 :int) pow 2 +
          a33 * (&0 :int) pow 2 +
          &2 * a12 * &1 * (&0 :int) +
          &2 * a13 * &1 * (&0 :int) +
          &2 * a23 * (&0 :int) * (&0 :int) [fact] by SPECL [`&1:int`; `&0:int`; `&0:int`], hyp;
      ~(&1 = (&0 :int) /\ (&0 :int) = (&0 :int) /\ (&0 :int) = (&0 :int)) [first2] by INT_ARITH_TAC;
      &0 <
      a11 * &1 pow 2 +
      a22 * &0 pow 2 +
      a33 * &0 pow 2 +
      &2 * a12 * &1 * &0 +
      &2 * a13 * &1 * &0 +
      &2 * a23 * &0 * &0
      ==> &0 <=
          a11 * &1 pow 2 +
          a22 * &0 pow 2 +
          a33 * &0 pow 2 +
          &2 * a12 * &1 * &0 +
          &2 * a13 * &1 * &0 +
          &2 * a23 * &0 * &0 [second] by INT_ARITH_TAC;
      (~(&1 = (&0 :int) /\ (&0 :int) = (&0 :int) /\ (&0 :int) = (&0 :int))
       ==> (&0 :int) <
           a11 * &1 pow 2 +
           a22 * (&0 :int) pow 2 +
           a33 * (&0 :int) pow 2 +
           &2 * a12 * &1 * (&0 :int) +
           &2 * a13 * &1 * (&0 :int) +
           &2 * a23 * (&0 :int) * (&0 :int))
      ==> (&0 :int) <=
          a11 * &1 pow 2 +
          a22 * (&0 :int) pow 2 +
          a33 * (&0 :int) pow 2 +
          &2 * a12 * &1 * (&0 :int) +
          &2 * a13 * &1 * (&0 :int) +
          &2 * a23 * (&0 :int) * (&0 :int) [sufficient4] by ANTS_TAC, first2, second;
    qed by MATCH_MP_TAC, sufficient4, fact;
    thus exists x y z.
        ~(x = &0 /\ y = &0 /\ z = &0) /\
        a11 * &1 pow 2 +
        a22 * &0 pow 2 +
        a33 * &0 pow 2 +
        &2 * a12 * &1 * &0 +
        &2 * a13 * &1 * &0 +
        &2 * a23 * &0 * &0 =
        a11 * x pow 2 +
        a22 * y pow 2 +
        a33 * z pow 2 +
        &2 * a12 * x * y +
        &2 * a13 * x * z +
        &2 * a23 * y * z
    proof
      ~(&1 = (&0 :int) /\ (&0 :int) = (&0 :int) /\ (&0 :int) = (&0 :int)) /\
      a11 * &1 pow 2 +
      a22 * (&0 :int) pow 2 +
      a33 * (&0 :int) pow 2 +
      &2 * a12 * &1 * (&0 :int) +
      &2 * a13 * &1 * (&0 :int) +
      &2 * a23 * (&0 :int) * (&0 :int) =
      a11 * &1 pow 2 +
      a22 * (&0 :int) pow 2 +
      a33 * (&0 :int) pow 2 +
      &2 * a12 * &1 * (&0 :int) +
      &2 * a13 * &1 * (&0 :int) +
      &2 * a23 * (&0 :int) * (&0 :int) [sufficient3] by (REWRITE_TAC [] THEN INT_ARITH_TAC), hyp;
    qed by MAP_EVERY EXISTS_TAC
      [`&1:int`; `&0:int`; `&0:int`], hyp, sufficient3;
  end;
  (exists x.
       &0 <= x /\
       (exists x' y z.
            ~(x' = &0 /\ y = &0 /\ z = &0) /\
            x =
            a11 * x' pow 2 +
            a22 * y pow 2 +
            a33 * z pow 2 +
            &2 * a12 * x' * y +
            &2 * a13 * x' * z +
            &2 * a23 * y * z) /\
       (forall y.
            &0 <= y /\
            (exists x y' z.
                 ~(x = &0 /\ y' = &0 /\ z = &0) /\
                 y =
                 a11 * x pow 2 +
                 a22 * y' pow 2 +
                 a33 * z pow 2 +
                 &2 * a12 * x * y' +
                 &2 * a13 * x * z +
                 &2 * a23 * y' * z)
            ==> x <= y))
  ==> (exists v1 v2 v3.
           ~(v1 = &0 /\ v2 = &0 /\ v3 = &0) /\
           (forall x y z.
                ~(x = &0 /\ y = &0 /\ z = &0)
                ==> a11 * v1 pow 2 +
                    a22 * v2 pow 2 +
                    a33 * v3 pow 2 +
                    &2 * a12 * v1 * v2 +
                    &2 * a13 * v1 * v3 +
                    &2 * a23 * v2 * v3 <=
                    a11 * x pow 2 +
                    a22 * y pow 2 +
                    a33 * z pow 2 +
                    &2 * a12 * x * y +
                    &2 * a13 * x * z +
                    &2 * a23 * y * z)) [second2]
  proof
    now [sufficient5]
      let x' y z mn be int;
      assume &0 <= mn [hyp2];
      assume ~(x' = &0 /\ y = &0 /\ z = &0) [hyp3];
      assume mn =
      a11 * x' pow 2 +
      a22 * y pow 2 +
      a33 * z pow 2 +
      &2 * a12 * x' * y +
      &2 * a13 * x' * z +
      &2 * a23 * y * z [hyp4];
      assume forall y.
          &0 <= y /\
          (exists x y' z.
               ~(x = &0 /\ y' = &0 /\ z = &0) /\
               y =
               a11 * x pow 2 +
               a22 * y' pow 2 +
               a33 * z pow 2 +
               &2 * a12 * x * y' +
               &2 * a13 * x * z +
               &2 * a23 * y' * z)
          ==> mn <= y [hyp5];
      thus exists v1 v2 v3.
          ~(v1 = &0 /\ v2 = &0 /\ v3 = &0) /\
          (forall x y z.
               ~(x = &0 /\ y = &0 /\ z = &0)
               ==> a11 * v1 pow 2 +
                   a22 * v2 pow 2 +
                   a33 * v3 pow 2 +
                   &2 * a12 * v1 * v2 +
                   &2 * a13 * v1 * v3 +
                   &2 * a23 * v2 * v3 <=
                   a11 * x pow 2 +
                   a22 * y pow 2 +
                   a33 * z pow 2 +
                   &2 * a12 * x * y +
                   &2 * a13 * x * z +
                   &2 * a23 * y * z)
      proof
        now [sufficient8]
          let p q s be int;
          thus ~(p = &0 /\ q = &0 /\ s = &0)
          ==> a11 * x' pow 2 +
              a22 * y pow 2 +
              a33 * z pow 2 +
              &2 * a12 * x' * y +
              &2 * a13 * x' * z +
              &2 * a23 * y * z <=
              a11 * p pow 2 +
              a22 * q pow 2 +
              a33 * s pow 2 +
              &2 * a12 * p * q +
              &2 * a13 * p * s +
              &2 * a23 * q * s
          proof
            assume ~(p = &0 /\ q = &0 /\ s = &0) [hyp6];
            &0 <=
            a11 * p pow 2 +
            a22 * q pow 2 +
            a33 * s pow 2 +
            &2 * a12 * p * q +
            &2 * a13 * p * s +
            &2 * a23 * q * s /\
            (exists x y' z.
                 ~(x = &0 /\ y' = &0 /\ z = &0) /\
                 a11 * p pow 2 +
                 a22 * q pow 2 +
                 a33 * s pow 2 +
                 &2 * a12 * p * q +
                 &2 * a13 * p * s +
                 &2 * a23 * q * s =
                 a11 * x pow 2 +
                 a22 * y' pow 2 +
                 a33 * z pow 2 +
                 &2 * a12 * x * y' +
                 &2 * a13 * x * z +
                 &2 * a23 * y' * z)
            ==> mn <=
                a11 * p pow 2 +
                a22 * q pow 2 +
                a33 * s pow 2 +
                &2 * a12 * p * q +
                &2 * a13 * p * s +
                &2 * a23 * q * s [fact2] by SPEC
              `(int_add:int->int->int)
            ((int_mul:int->int->int) (a11:int) ((int_pow:int->num->int) (p:int) 2))
            ((int_add:int->int->int)
             ((int_mul:int->int->int) (a22:int) ((int_pow:int->num->int) (q:int) 2))
            ((int_add:int->int->int)
             ((int_mul:int->int->int) (a33:int) ((int_pow:int->num->int) (s:int) 2))
            ((int_add:int->int->int)
             ((int_mul:int->int->int) ((int_of_num:num->int)2)
             ((int_mul:int->int->int) (a12:int)
             ((int_mul:int->int->int) (p:int) (q:int))))
            ((int_add:int->int->int)
             ((int_mul:int->int->int) ((int_of_num:num->int)2)
             ((int_mul:int->int->int) (a13:int)
             ((int_mul:int->int->int) (p:int) (s:int))))
            ((int_mul:int->int->int) ((int_of_num:num->int)2)
            ((int_mul:int->int->int) (a23:int) ((int_mul:int->int->int) (q:int) (s:int))))))))`, hyp5;
            &0 <=
            a11 * p pow 2 +
            a22 * q pow 2 +
            a33 * s pow 2 +
            &2 * a12 * p * q +
            &2 * a13 * p * s +
            &2 * a23 * q * s /\
            (exists x y' z.
                 ~(x = &0 /\ y' = &0 /\ z = &0) /\
                 a11 * p pow 2 +
                 a22 * q pow 2 +
                 a33 * s pow 2 +
                 &2 * a12 * p * q +
                 &2 * a13 * p * s +
                 &2 * a23 * q * s =
                 a11 * x pow 2 +
                 a22 * y' pow 2 +
                 a33 * z pow 2 +
                 &2 * a12 * x * y' +
                 &2 * a13 * x * z +
                 &2 * a23 * y' * z) [first3]
            proof
              thus &0 <=
              a11 * p pow 2 +
              a22 * q pow 2 +
              a33 * s pow 2 +
              &2 * a12 * p * q +
              &2 * a13 * p * s +
              &2 * a23 * q * s
              proof
                &0 <
                a11 * p pow 2 +
                a22 * q pow 2 +
                a33 * s pow 2 +
                &2 * a12 * p * q +
                &2 * a13 * p * s +
                &2 * a23 * q * s [sufficient10] by ASM_SIMP_TAC [], hyp, hyp6;
              qed by MATCH_MP_TAC INT_LT_IMP_LE, sufficient10;
              thus exists x y' z.
                  ~(x = &0 /\ y' = &0 /\ z = &0) /\
                  a11 * p pow 2 +
                  a22 * q pow 2 +
                  a33 * s pow 2 +
                  &2 * a12 * p * q +
                  &2 * a13 * p * s +
                  &2 * a23 * q * s =
                  a11 * x pow 2 +
                  a22 * y' pow 2 +
                  a33 * z pow 2 +
                  &2 * a12 * x * y' +
                  &2 * a13 * x * z +
                  &2 * a23 * y' * z by (MAP_EVERY EXISTS_TAC
                [`p:int`; `q:int`; `s:int`] THEN ASM_REWRITE_TAC []), hyp, hyp2, hyp3, hyp4, hyp6;
            end;
            mn <=
            a11 * p pow 2 +
            a22 * q pow 2 +
            a33 * s pow 2 +
            &2 * a12 * p * q +
            &2 * a13 * p * s +
            &2 * a23 * q * s
            ==> a11 * x' pow 2 +
                a22 * y pow 2 +
                a33 * z pow 2 +
                &2 * a12 * x' * y +
                &2 * a13 * x' * z +
                &2 * a23 * y * z <=
                a11 * p pow 2 +
                a22 * q pow 2 +
                a33 * s pow 2 +
                &2 * a12 * p * q +
                &2 * a13 * p * s +
                &2 * a23 * q * s [second3]
            proof
              mn =
              a11 * x' pow 2 +
              a22 * y pow 2 +
              a33 * z pow 2 +
              &2 * a12 * x' * y +
              &2 * a13 * x' * z +
              &2 * a23 * y * z
              ==> mn <=
                  a11 * p pow 2 +
                  a22 * q pow 2 +
                  a33 * s pow 2 +
                  &2 * a12 * p * q +
                  &2 * a13 * p * s +
                  &2 * a23 * q * s
              ==> a11 * x' pow 2 +
                  a22 * y pow 2 +
                  a33 * z pow 2 +
                  &2 * a12 * x' * y +
                  &2 * a13 * x' * z +
                  &2 * a23 * y * z <=
                  a11 * p pow 2 +
                  a22 * q pow 2 +
                  a33 * s pow 2 +
                  &2 * a12 * p * q +
                  &2 * a13 * p * s +
                  &2 * a23 * q * s [sufficient11] by DISCH_THEN (fun th -> REWRITE_TAC [SYM th]), hyp, hyp2, hyp3, hyp6;
            qed by MATCH_MP_TAC, sufficient11, hyp4;
            (&0 <=
             a11 * p pow 2 +
             a22 * q pow 2 +
             a33 * s pow 2 +
             &2 * a12 * p * q +
             &2 * a13 * p * s +
             &2 * a23 * q * s /\
             (exists x y' z.
                  ~(x = &0 /\ y' = &0 /\ z = &0) /\
                  a11 * p pow 2 +
                  a22 * q pow 2 +
                  a33 * s pow 2 +
                  &2 * a12 * p * q +
                  &2 * a13 * p * s +
                  &2 * a23 * q * s =
                  a11 * x pow 2 +
                  a22 * y' pow 2 +
                  a33 * z pow 2 +
                  &2 * a12 * x * y' +
                  &2 * a13 * x * z +
                  &2 * a23 * y' * z)
             ==> mn <=
                 a11 * p pow 2 +
                 a22 * q pow 2 +
                 a33 * s pow 2 +
                 &2 * a12 * p * q +
                 &2 * a13 * p * s +
                 &2 * a23 * q * s)
            ==> a11 * x' pow 2 +
                a22 * y pow 2 +
                a33 * z pow 2 +
                &2 * a12 * x' * y +
                &2 * a13 * x' * z +
                &2 * a23 * y * z <=
                a11 * p pow 2 +
                a22 * q pow 2 +
                a33 * s pow 2 +
                &2 * a12 * p * q +
                &2 * a13 * p * s +
                &2 * a23 * q * s [sufficient9] by ANTS_TAC, hyp, hyp2, hyp3, hyp4, hyp6, first3, second3;
          qed by MATCH_MP_TAC, sufficient9, fact2;
        end;
        forall x y' z'.
            ~(x = &0 /\ y' = &0 /\ z' = &0)
            ==> a11 * x' pow 2 +
                a22 * y pow 2 +
                a33 * z pow 2 +
                &2 * a12 * x' * y +
                &2 * a13 * x' * z +
                &2 * a23 * y * z <=
                a11 * x pow 2 +
                a22 * y' pow 2 +
                a33 * z' pow 2 +
                &2 * a12 * x * y' +
                &2 * a13 * x * z' +
                &2 * a23 * y' * z' [sufficient7] by MAP_EVERY X_GEN_TAC
          [`p:int`; `q:int`; `s:int`], hyp, hyp2, hyp3, hyp4, hyp5, sufficient8;
        ~(x' = &0 /\ y = &0 /\ z = &0) /\
        (forall x y' z'.
             ~(x = &0 /\ y' = &0 /\ z' = &0)
             ==> a11 * x' pow 2 +
                 a22 * y pow 2 +
                 a33 * z pow 2 +
                 &2 * a12 * x' * y +
                 &2 * a13 * x' * z +
                 &2 * a23 * y * z <=
                 a11 * x pow 2 +
                 a22 * y' pow 2 +
                 a33 * z' pow 2 +
                 &2 * a12 * x * y' +
                 &2 * a13 * x * z' +
                 &2 * a23 * y' * z') [sufficient6] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, sufficient7;
      qed by MAP_EVERY EXISTS_TAC
        [`x':int`; `y:int`; `z:int`], hyp, hyp2, hyp3, hyp4, hyp5, sufficient6;
    end;
  qed by DISCH_THEN (X_CHOOSE_THEN `mn:int` STRIP_ASSUME_TAC), hyp, sufficient5;
  ((exists x.
        &0 <= x /\
        (exists x' y z.
             ~(x' = &0 /\ y = &0 /\ z = &0) /\
             x =
             a11 * x' pow 2 +
             a22 * y pow 2 +
             a33 * z pow 2 +
             &2 * a12 * x' * y +
             &2 * a13 * x' * z +
             &2 * a23 * y * z)) <=>
   (exists x.
        &0 <= x /\
        (exists x' y z.
             ~(x' = &0 /\ y = &0 /\ z = &0) /\
             x =
             a11 * x' pow 2 +
             a22 * y pow 2 +
             a33 * z pow 2 +
             &2 * a12 * x' * y +
             &2 * a13 * x' * z +
             &2 * a23 * y * z) /\
        (forall y.
             &0 <= y /\
             (exists x y' z.
                  ~(x = &0 /\ y' = &0 /\ z = &0) /\
                  y =
                  a11 * x pow 2 +
                  a22 * y' pow 2 +
                  a33 * z pow 2 +
                  &2 * a12 * x * y' +
                  &2 * a13 * x * z +
                  &2 * a23 * y' * z)
             ==> x <= y)))
  ==> (exists v1 v2 v3.
           ~(v1 = &0 /\ v2 = &0 /\ v3 = &0) /\
           (forall x y z.
                ~(x = &0 /\ y = &0 /\ z = &0)
                ==> a11 * v1 pow 2 +
                    a22 * v2 pow 2 +
                    a33 * v3 pow 2 +
                    &2 * a12 * v1 * v2 +
                    &2 * a13 * v1 * v3 +
                    &2 * a23 * v2 * v3 <=
                    a11 * x pow 2 +
                    a22 * y pow 2 +
                    a33 * z pow 2 +
                    &2 * a12 * x * y +
                    &2 * a13 * x * z +
                    &2 * a23 * y * z)) [sufficient2] by SUBGOAL_THEN
    `?(v:int).
      (int_le:int->int->bool) ((int_of_num:num->int)0) (v:int) /\
      (?(x:int) (y:int) (z:int).
           ~((x:int) = (int_of_num:num->int)0 /\
             (y:int) = (int_of_num:num->int)0 /\
             (z:int) = (int_of_num:num->int)0) /\
           (v:int) =
           (int_add:int->int->int)
           ((int_mul:int->int->int) (a11:int)
           ((int_pow:int->num->int) (x:int) 2))
           ((int_add:int->int->int)
            ((int_mul:int->int->int) (a22:int)
            ((int_pow:int->num->int) (y:int) 2))
           ((int_add:int->int->int)
            ((int_mul:int->int->int) (a33:int)
            ((int_pow:int->num->int) (z:int) 2))
           ((int_add:int->int->int)
            ((int_mul:int->int->int) ((int_of_num:num->int)2)
            ((int_mul:int->int->int) (a12:int)
            ((int_mul:int->int->int) (x:int) (y:int))))
           ((int_add:int->int->int)
            ((int_mul:int->int->int) ((int_of_num:num->int)2)
            ((int_mul:int->int->int) (a13:int)
            ((int_mul:int->int->int) (x:int) (z:int))))
           ((int_mul:int->int->int) ((int_of_num:num->int)2)
           ((int_mul:int->int->int) (a23:int)
           ((int_mul:int->int->int) (y:int) (z:int)))))))))`
    (fun th -> REWRITE_TAC [th]), hyp, first, second2;
  ((exists x.
        &0 <= x /\
        (\v.
             exists x y z.
                 ~(x = &0 /\ y = &0 /\ z = &0) /\
                 v =
                 a11 * x pow 2 +
                 a22 * y pow 2 +
                 a33 * z pow 2 +
                 &2 * a12 * x * y +
                 &2 * a13 * x * z +
                 &2 * a23 * y * z)
        x) <=>
   (exists x.
        &0 <= x /\
        (\v.
             exists x y z.
                 ~(x = &0 /\ y = &0 /\ z = &0) /\
                 v =
                 a11 * x pow 2 +
                 a22 * y pow 2 +
                 a33 * z pow 2 +
                 &2 * a12 * x * y +
                 &2 * a13 * x * z +
                 &2 * a23 * y * z)
        x /\
        (forall y.
             &0 <= y /\
             (\v.
                  exists x y z.
                      ~(x = &0 /\ y = &0 /\ z = &0) /\
                      v =
                      a11 * x pow 2 +
                      a22 * y pow 2 +
                      a33 * z pow 2 +
                      &2 * a12 * x * y +
                      &2 * a13 * x * z +
                      &2 * a23 * y * z)
             y
             ==> x <= y)))
  ==> (exists v1 v2 v3.
           ~(v1 = &0 /\ v2 = &0 /\ v3 = &0) /\
           (forall x y z.
                ~(x = &0 /\ y = &0 /\ z = &0)
                ==> a11 * v1 pow 2 +
                    a22 * v2 pow 2 +
                    a33 * v3 pow 2 +
                    &2 * a12 * v1 * v2 +
                    &2 * a13 * v1 * v3 +
                    &2 * a23 * v2 * v3 <=
                    a11 * x pow 2 +
                    a22 * y pow 2 +
                    a33 * z pow 2 +
                    &2 * a12 * x * y +
                    &2 * a13 * x * z +
                    &2 * a23 * y * z)) [sufficient] by REWRITE_TAC [], sufficient2;
qed by MP_TAC
  (ISPEC
     `\v:int. ?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                v = a11*x pow 2 + a22*y pow 2 + a33*z pow 2 +
                    &2*a12*x*y + &2*a13*x*z + &2*a23*y*z`
     (GEN `P:int->bool` INT_WOP)), hyp, sufficient;
|miz}));;

let MIN_PRIMITIVE = Miz3_inline.prove
 (`!a11 a12 a13 a22 a23 a33 v1 v2 v3:int.
     (!x y z. ~(x = &0 /\ y = &0 /\ z = &0)
              ==> &0 < a11 * x pow 2 + a22 * y pow 2 + a33 * z pow 2 +
                       &2 * a12 * x * y + &2 * a13 * x * z +
                       &2 * a23 * y * z) /\
     ~(v1 = &0 /\ v2 = &0 /\ v3 = &0) /\
     (!x y z. ~(x = &0 /\ y = &0 /\ z = &0)
              ==> a11 * v1 pow 2 + a22 * v2 pow 2 + a33 * v3 pow 2 +
                  &2 * a12 * v1 * v2 + &2 * a13 * v1 * v3 +
                  &2 * a23 * v2 * v3
                  <= a11 * x pow 2 + a22 * y pow 2 + a33 * z pow 2 +
                     &2 * a12 * x * y + &2 * a13 * x * z + &2 * a23 * y * z)
     ==> ?x y z. v1 * x + v2 * y + v3 * z = &1`,
  ("@binding:Autoformalization/three_squares.ml:448:4:MIN_PRIMITIVE:0", {miz|!a11 a12 a13 a22 a23 a33 v1 v2 v3.
    (!x y z.
         ~(x = (int_of_num 0) /\
           y = (int_of_num 0) /\
           z = (int_of_num 0))
         ==> int_lt (int_of_num 0)
             (int_add (int_mul a11 (int_pow x 2))
             (int_add (int_mul a22 (int_pow y 2))
             (int_add (int_mul a33 (int_pow z 2))
             (int_add
              (int_mul (int_of_num 2) (int_mul a12 (int_mul x y)))
             (int_add
              (int_mul (int_of_num 2) (int_mul a13 (int_mul x z)))
             (int_mul (int_of_num 2) (int_mul a23 (int_mul y z))))))))) /\
    ~(v1 = (int_of_num 0) /\
      v2 = (int_of_num 0) /\
      v3 = (int_of_num 0)) /\
    (!x y z.
         ~(x = (int_of_num 0) /\
           y = (int_of_num 0) /\
           z = (int_of_num 0))
         ==> int_le
             (int_add (int_mul a11 (int_pow v1 2))
             (int_add (int_mul a22 (int_pow v2 2))
             (int_add (int_mul a33 (int_pow v3 2))
             (int_add
              (int_mul (int_of_num 2) (int_mul a12 (int_mul v1 v2)))
             (int_add
              (int_mul (int_of_num 2) (int_mul a13 (int_mul v1 v3)))
             (int_mul (int_of_num 2) (int_mul a23 (int_mul v2 v3))))))))
             (int_add (int_mul a11 (int_pow x 2))
             (int_add (int_mul a22 (int_pow y 2))
             (int_add (int_mul a33 (int_pow z 2))
             (int_add
              (int_mul (int_of_num 2) (int_mul a12 (int_mul x y)))
             (int_add
              (int_mul (int_of_num 2) (int_mul a13 (int_mul x z)))
             (int_mul (int_of_num 2) (int_mul a23 (int_mul y z)))))))))
    ==> (?x y z.
             int_add (int_mul v1 x)
             (int_add (int_mul v2 y) (int_mul v3 z)) =
             (int_of_num 1)) [1]
proof
  !a11 a22 a33 a12 a13 a23 v1 v2 v3.
      (!x y z.
           ~(x = (int_of_num 0) /\
             y = (int_of_num 0) /\
             z = (int_of_num 0))
           ==> int_lt (int_of_num 0)
               (int_add (int_mul a11 (int_pow x 2))
               (int_add (int_mul a22 (int_pow y 2))
               (int_add (int_mul a33 (int_pow z 2))
               (int_add
                (int_mul (int_of_num 2) (int_mul a12 (int_mul x y)))
               (int_add
                (int_mul (int_of_num 2) (int_mul a13 (int_mul x z)))
               (int_mul (int_of_num 2) (int_mul a23 (int_mul y z))))))))) /\
      ~(v1 = (int_of_num 0) /\
        v2 = (int_of_num 0) /\
        v3 = (int_of_num 0)) /\
      (!x y z.
           ~(x = (int_of_num 0) /\
             y = (int_of_num 0) /\
             z = (int_of_num 0))
           ==> int_le
               (int_add (int_mul a11 (int_pow v1 2))
               (int_add (int_mul a22 (int_pow v2 2))
               (int_add (int_mul a33 (int_pow v3 2))
               (int_add
                (int_mul (int_of_num 2) (int_mul a12 (int_mul v1 v2)))
               (int_add
                (int_mul (int_of_num 2) (int_mul a13 (int_mul v1 v3)))
               (int_mul (int_of_num 2) (int_mul a23 (int_mul v2 v3))))))))
               (int_add (int_mul a11 (int_pow x 2))
               (int_add (int_mul a22 (int_pow y 2))
               (int_add (int_mul a33 (int_pow z 2))
               (int_add
                (int_mul (int_of_num 2) (int_mul a12 (int_mul x y)))
               (int_add
                (int_mul (int_of_num 2) (int_mul a13 (int_mul x z)))
               (int_mul (int_of_num 2) (int_mul a23 (int_mul y z)))))))))
      ==> (?x y z.
               int_add (int_mul v1 x)
               (int_add (int_mul v2 y) (int_mul v3 z)) =
               (int_of_num 1)) [2]
  proof
    let a11 a22 a33 a12 a13 a23 v1 v2 v3 be int;
    (!x y z.
    ~(x = (int_of_num 0) /\ y = (int_of_num 0) /\ z = (int_of_num 0))
    ==> int_le
    (int_add (int_mul a11 (int_pow v1 2))
    (int_add (int_mul a22 (int_pow v2 2))
    (int_add (int_mul a33 (int_pow v3 2))
    (int_add (int_mul (int_of_num 2) (int_mul a12 (int_mul v1 v2)))
    (int_add (int_mul (int_of_num 2) (int_mul a13 (int_mul v1 v3)))
    (int_mul (int_of_num 2) (int_mul a23 (int_mul v2 v3))))))))
    (int_add (int_mul a11 (int_pow x 2))
    (int_add (int_mul a22 (int_pow y 2))
    (int_add (int_mul a33 (int_pow z 2))
    (int_add (int_mul (int_of_num 2) (int_mul a12 (int_mul x y)))
    (int_add (int_mul (int_of_num 2) (int_mul a13 (int_mul x z)))
    (int_mul (int_of_num 2) (int_mul a23 (int_mul y z)))))))))
    ==> ~(v1 = (int_of_num 0) /\ v2 = (int_of_num 0) /\ v3 = (int_of_num 0))
    ==> (!x y z.
    ~(x = (int_of_num 0) /\ y = (int_of_num 0) /\ z = (int_of_num 0))
    ==> int_lt (int_of_num 0)
       (int_add (int_mul a11 (int_pow x 2))
       (int_add (int_mul a22 (int_pow y 2))
       (int_add (int_mul a33 (int_pow z 2))
       (int_add (int_mul (int_of_num 2) (int_mul a12 (int_mul x y)))
       (int_add (int_mul (int_of_num 2) (int_mul a13 (int_mul x z)))
       (int_mul (int_of_num 2) (int_mul a23 (int_mul y z)))))))))
    ==> (?x y z.
    int_add (int_mul v1 x) (int_add (int_mul v2 y) (int_mul v3 z)) =
    (int_of_num 1)) [3]
    proof
      assume !x y z.
                 ~(x = (int_of_num 0) /\
                   y = (int_of_num 0) /\
                   z = (int_of_num 0))
                 ==> int_le
                     (int_add (int_mul a11 (int_pow v1 2))
                     (int_add (int_mul a22 (int_pow v2 2))
                     (int_add (int_mul a33 (int_pow v3 2))
                     (int_add
                      (int_mul (int_of_num 2)
                      (int_mul a12 (int_mul v1 v2)))
                     (int_add
                      (int_mul (int_of_num 2)
                      (int_mul a13 (int_mul v1 v3)))
                     (int_mul (int_of_num 2)
                     (int_mul a23 (int_mul v2 v3))))))))
                     (int_add (int_mul a11 (int_pow x 2))
                     (int_add (int_mul a22 (int_pow y 2))
                     (int_add (int_mul a33 (int_pow z 2))
                     (int_add
                      (int_mul (int_of_num 2)
                      (int_mul a12 (int_mul x y)))
                     (int_add
                      (int_mul (int_of_num 2)
                      (int_mul a13 (int_mul x z)))
                     (int_mul (int_of_num 2)
                     (int_mul a23 (int_mul y z)))))))) [4];
      assume ~(v1 = (int_of_num 0) /\
               v2 = (int_of_num 0) /\
               v3 = (int_of_num 0)) [5];
      assume !x y z.
                 ~(x = (int_of_num 0) /\
                   y = (int_of_num 0) /\
                   z = (int_of_num 0))
                 ==> int_lt (int_of_num 0)
                     (int_add (int_mul a11 (int_pow x 2))
                     (int_add (int_mul a22 (int_pow y 2))
                     (int_add (int_mul a33 (int_pow z 2))
                     (int_add
                      (int_mul (int_of_num 2)
                      (int_mul a12 (int_mul x y)))
                     (int_add
                      (int_mul (int_of_num 2)
                      (int_mul a13 (int_mul x z)))
                     (int_mul (int_of_num 2)
                     (int_mul a23 (int_mul y z)))))))) [6];
      !x y z g.
          g =
          int_add (int_mul v1 x)
          (int_add (int_mul v2 y) (int_mul v3 z))
          ==> int_divides g v3
          ==> int_divides g v2
          ==> int_divides g v1
          ==> (?x y z.
                   int_add (int_mul v1 x)
                   (int_add (int_mul v2 y) (int_mul v3 z)) =
                   (int_of_num 1)) [7]
      proof
        let x y z g be int;
        assume g =
               int_add (int_mul v1 x)
               (int_add (int_mul v2 y) (int_mul v3 z)) [8];
        assume int_divides g v3 [9];
        assume int_divides g v2 [10];
        assume int_divides g v1 [11];
        !w1.
            v1 = int_mul g w1
            ==> (?x y z.
                     int_add (int_mul v1 x)
                     (int_add (int_mul v2 y) (int_mul v3 z)) =
                     (int_of_num 1)) [12]
        proof
          let w1 be int;
          assume v1 = int_mul g w1 [13];
          !w2.
              v2 = int_mul g w2
              ==> (?x y z.
                       int_add (int_mul v1 x)
                       (int_add (int_mul v2 y) (int_mul v3 z)) =
                       (int_of_num 1)) [14]
          proof
            let w2 be int;
            assume v2 = int_mul g w2 [15];
            !w3.
                v3 = int_mul g w3
                ==> (?x y z.
                         int_add (int_mul v1 x)
                         (int_add (int_mul v2 y) (int_mul v3 z)) =
                         (int_of_num 1)) [16]
            proof
              let w3 be int;
              assume v3 = int_mul g w3 [17];
              g =
              int_add (int_mul (int_mul g w1) x)
              (int_add (int_mul (int_mul g w2) y)
              (int_mul (int_mul g w3) z))
              ==> int_divides g (int_mul g w3)
              ==> int_divides g (int_mul g w2)
              ==> int_divides g (int_mul g w1)
              ==> (!x y z.
                       ~(x = (int_of_num 0) /\
                         y = (int_of_num 0) /\
                         z = (int_of_num 0))
                       ==> int_le
                           (int_add
                            (int_mul a11 (int_pow (int_mul g w1) 2))
                           (int_add
                            (int_mul a22 (int_pow (int_mul g w2) 2))
                           (int_add
                            (int_mul a33 (int_pow (int_mul g w3) 2))
                           (int_add
                            (int_mul (int_of_num 2)
                            (int_mul a12
                            (int_mul (int_mul g w1) (int_mul g w2))))
                           (int_add
                            (int_mul (int_of_num 2)
                            (int_mul a13
                            (int_mul (int_mul g w1) (int_mul g w3))))
                           (int_mul (int_of_num 2)
                           (int_mul a23
                           (int_mul (int_mul g w2) (int_mul g w3)))))))))
                           (int_add (int_mul a11 (int_pow x 2))
                           (int_add (int_mul a22 (int_pow y 2))
                           (int_add (int_mul a33 (int_pow z 2))
                           (int_add
                            (int_mul (int_of_num 2)
                            (int_mul a12 (int_mul x y)))
                           (int_add
                            (int_mul (int_of_num 2)
                            (int_mul a13 (int_mul x z)))
                           (int_mul (int_of_num 2)
                           (int_mul a23 (int_mul y z)))))))))
              ==> ~(int_mul g w1 = (int_of_num 0) /\
                    int_mul g w2 = (int_of_num 0) /\
                    int_mul g w3 = (int_of_num 0))
              ==> (?x y z.
                       int_add (int_mul (int_mul g w1) x)
                       (int_add (int_mul (int_mul g w2) y)
                       (int_mul (int_mul g w3) z)) =
                       (int_of_num 1)) [18]
              proof
                assume g =
                       int_add (int_mul (int_mul g w1) x)
                       (int_add (int_mul (int_mul g w2) y)
                       (int_mul (int_mul g w3) z)) [19];
                assume int_divides g (int_mul g w3) [20];
                assume int_divides g (int_mul g w2) [21];
                assume int_divides g (int_mul g w1) [22];
                assume !x y z.
                           ~(x = (int_of_num 0) /\
                             y = (int_of_num 0) /\
                             z = (int_of_num 0))
                           ==> int_le
                               (int_add
                                (int_mul a11
                                (int_pow (int_mul g w1) 2))
                               (int_add
                                (int_mul a22
                                (int_pow (int_mul g w2) 2))
                               (int_add
                                (int_mul a33
                                (int_pow (int_mul g w3) 2))
                               (int_add
                                (int_mul (int_of_num 2)
                                (int_mul a12
                                (int_mul (int_mul g w1) (int_mul g w2))))
                               (int_add
                                (int_mul (int_of_num 2)
                                (int_mul a13
                                (int_mul (int_mul g w1) (int_mul g w3))))
                               (int_mul (int_of_num 2)
                               (int_mul a23
                               (int_mul (int_mul g w2) (int_mul g w3)))))))))
                               (int_add (int_mul a11 (int_pow x 2))
                               (int_add (int_mul a22 (int_pow y 2))
                               (int_add (int_mul a33 (int_pow z 2))
                               (int_add
                                (int_mul (int_of_num 2)
                                (int_mul a12 (int_mul x y)))
                               (int_add
                                (int_mul (int_of_num 2)
                                (int_mul a13 (int_mul x z)))
                               (int_mul (int_of_num 2)
                               (int_mul a23 (int_mul y z)))))))) [23];
                assume ~(int_mul g w1 = (int_of_num 0) /\
                         int_mul g w2 = (int_of_num 0) /\
                         int_mul g w3 = (int_of_num 0)) [24];
                g = (int_of_num 0) ==> F [25]
                proof
                  assume g = (int_of_num 0) [26];
                  ~(int_mul g w1 = (int_of_num 0) /\
                    int_mul g w2 = (int_of_num 0) /\
                    int_mul g w3 = (int_of_num 0))
                  ==> F [27]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [INT_MUL_LZERO]),6,23,22,21,20,19,26;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "~((int_mul:int->int->int) (g:int) (w1:int) = (int_of_num:num->int)0 /\\\n  (int_mul:int->int->int) (g:int) (w2:int) = (int_of_num:num->int)0 /\\\n  (int_mul:int->int->int) (g:int) (w3:int) = (int_of_num:num->int)0)")),6,24,23,22,21,20,19,26,27;
                ~(g = (int_of_num 0)) [28]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),6,24,23,22,21,20,19,25;
                ~(g = (int_of_num 0))
                ==> (?x y z.
                         int_add (int_mul (int_mul g w1) x)
                         (int_add (int_mul (int_mul g w2) y)
                         (int_mul (int_mul g w3) z)) =
                         (int_of_num 1)) [29]
                proof
                  assume ~(g = (int_of_num 0)) [30];
                  g =
                  int_add (int_mul (int_mul g w1) x)
                  (int_add (int_mul (int_mul g w2) y)
                  (int_mul (int_mul g w3) z))
                  ==> int_mul g
                      (int_add (int_mul w1 x)
                      (int_add (int_mul w2 y) (int_mul w3 z))) =
                      g [31]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC INT_RING),6,24,23,22,21,20,19,30;
                  int_mul g
                  (int_add (int_mul w1 x)
                  (int_add (int_mul w2 y) (int_mul w3 z))) =
                  g [32]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ASSUME
     (parse_term
        "(g:int) =\n(int_add:int->int->int)\n((int_mul:int->int->int) ((int_mul:int->int->int) (g:int) (w1:int)) (x:int))\n((int_add:int->int->int)\n ((int_mul:int->int->int) ((int_mul:int->int->int) (g:int) (w2:int)) (y:int))\n((int_mul:int->int->int) ((int_mul:int->int->int) (g:int) (w3:int)) (z:int)))"))),6,24,23,22,21,20,19,30,31;
                  int_mul g
                  (int_add (int_mul w1 x)
                  (int_add (int_mul w2 y) (int_mul w3 z))) =
                  int_mul g (int_of_num 1) [33]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INT_MUL_RID]),6,24,23,22,21,20,19,30,32;
                  int_mul g
                  (int_add (int_mul w1 x)
                  (int_add (int_mul w2 y) (int_mul w3 z))) =
                  int_mul g (int_of_num 1)
                  ==> int_add (int_mul w1 x)
                      (int_add (int_mul w2 y) (int_mul w3 z)) =
                      (int_of_num 1) [34]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [INT_EQ_MUL_LCANCEL]),6,24,23,22,21,20,19,30;
                  int_add (int_mul w1 x)
                  (int_add (int_mul w2 y) (int_mul w3 z)) =
                  (int_of_num 1) [35] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(int_mul:int->int->int) (g:int)\n((int_add:int->int->int) ((int_mul:int->int->int) (w1:int) (x:int))\n((int_add:int->int->int) ((int_mul:int->int->int) (w2:int) (y:int))\n((int_mul:int->int->int) (w3:int) (z:int)))) =\n(int_mul:int->int->int) (g:int) ((int_of_num:num->int)1)")
  MP_TAC),6,24,23,22,21,20,19,30,33,34;
                  int_add (int_mul w1 x)
                  (int_add (int_mul w2 y) (int_mul w3 z)) =
                  (int_of_num 1)
                  ==> (?x y z.
                           int_add (int_mul (int_mul g w1) x)
                           (int_add (int_mul (int_mul g w2) y)
                           (int_mul (int_mul g w3) z)) =
                           (int_of_num 1)) [36]
                  proof
                    assume int_add (int_mul w1 x)
                           (int_add (int_mul w2 y) (int_mul w3 z)) =
                           (int_of_num 1) [37];
                    w3 = (int_of_num 0)
                    ==> w2 = (int_of_num 0)
                    ==> w1 = (int_of_num 0)
                    ==> F [38]
                    proof
                      assume w3 = (int_of_num 0) [39];
                      assume w2 = (int_of_num 0) [40];
                      assume w1 = (int_of_num 0) [41];
                      ~(int_add (int_mul (int_of_num 0) x)
                        (int_add (int_mul (int_of_num 0) y)
                        (int_mul (int_of_num 0) z)) =
                        (int_of_num 1)) [42]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (INT_ARITH_TAC),6,24,23,22,21,20,19,30,41,40,39;
                      int_add (int_mul w1 x)
                      (int_add (int_mul w2 y) (int_mul w3 z)) =
                      (int_of_num 1)
                      ==> F [43]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,24,23,22,21,20,19,30,41,40,39,42;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(int_add:int->int->int) ((int_mul:int->int->int) (w1:int) (x:int))\n((int_add:int->int->int) ((int_mul:int->int->int) (w2:int) (y:int))\n((int_mul:int->int->int) (w3:int) (z:int))) =\n(int_of_num:num->int)1")),6,24,23,22,21,20,19,30,37,41,40,39,43;
                    ~(w1 = (int_of_num 0) /\
                      w2 = (int_of_num 0) /\
                      w3 = (int_of_num 0)) [44]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,24,23,22,21,20,19,30,37,38;
                    ~(w1 = (int_of_num 0) /\
                      w2 = (int_of_num 0) /\
                      w3 = (int_of_num 0))
                    ==> (?x y z.
                             int_add (int_mul (int_mul g w1) x)
                             (int_add (int_mul (int_mul g w2) y)
                             (int_mul (int_mul g w3) z)) =
                             (int_of_num 1)) [45]
                    proof
                      assume ~(w1 = (int_of_num 0) /\
                               w2 = (int_of_num 0) /\
                               w3 = (int_of_num 0)) [46];
                      !Fw.
                          int_add (int_mul a11 (int_pow w1 2))
                          (int_add (int_mul a22 (int_pow w2 2))
                          (int_add (int_mul a33 (int_pow w3 2))
                          (int_add
                           (int_mul (int_of_num 2)
                           (int_mul a12 (int_mul w1 w2)))
                          (int_add
                           (int_mul (int_of_num 2)
                           (int_mul a13 (int_mul w1 w3)))
                          (int_mul (int_of_num 2)
                          (int_mul a23 (int_mul w2 w3))))))) =
                          Fw
                          ==> int_pow g 2 = (int_of_num 1) [47]
                      proof
                        let Fw be int;
                        assume int_add (int_mul a11 (int_pow w1 2))
                               (int_add (int_mul a22 (int_pow w2 2))
                               (int_add (int_mul a33 (int_pow w3 2))
                               (int_add
                                (int_mul (int_of_num 2)
                                (int_mul a12 (int_mul w1 w2)))
                               (int_add
                                (int_mul (int_of_num 2)
                                (int_mul a13 (int_mul w1 w3)))
                               (int_mul (int_of_num 2)
                               (int_mul a23 (int_mul w2 w3))))))) =
                               Fw [48];
                        int_lt (int_of_num 0)
                        (int_add (int_mul a11 (int_pow w1 2))
                        (int_add (int_mul a22 (int_pow w2 2))
                        (int_add (int_mul a33 (int_pow w3 2))
                        (int_add
                         (int_mul (int_of_num 2)
                         (int_mul a12 (int_mul w1 w2)))
                        (int_add
                         (int_mul (int_of_num 2)
                         (int_mul a13 (int_mul w1 w3)))
                        (int_mul (int_of_num 2)
                        (int_mul a23 (int_mul w2 w3)))))))) [49]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),6,24,23,22,21,20,19,30,37,46,48;
                        int_lt (int_of_num 0) Fw [50]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "Fw"),6,24,23,22,21,20,19,30,37,46,48,49;
                        int_lt (int_of_num 0) Fw
                        ==> int_pow g 2 = (int_of_num 1) [51]
                        proof
                          assume int_lt (int_of_num 0) Fw [52];
                          int_add
                          (int_mul a11 (int_pow (int_mul g w1) 2))
                          (int_add
                           (int_mul a22 (int_pow (int_mul g w2) 2))
                          (int_add
                           (int_mul a33 (int_pow (int_mul g w3) 2))
                          (int_add
                           (int_mul (int_of_num 2)
                           (int_mul a12
                           (int_mul (int_mul g w1) (int_mul g w2))))
                          (int_add
                           (int_mul (int_of_num 2)
                           (int_mul a13
                           (int_mul (int_mul g w1) (int_mul g w3))))
                          (int_mul (int_of_num 2)
                          (int_mul a23
                          (int_mul (int_mul g w2) (int_mul g w3)))))))) =
                          int_mul (int_pow g 2)
                          (int_add (int_mul a11 (int_pow w1 2))
                          (int_add (int_mul a22 (int_pow w2 2))
                          (int_add (int_mul a33 (int_pow w3 2))
                          (int_add
                           (int_mul (int_of_num 2)
                           (int_mul a12 (int_mul w1 w2)))
                          (int_add
                           (int_mul (int_of_num 2)
                           (int_mul a13 (int_mul w1 w3)))
                          (int_mul (int_of_num 2)
                          (int_mul a23 (int_mul w2 w3)))))))) [53]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC INT_RING),6,24,22,21,20,19,30,37,46,48,52;
                          int_add
                          (int_mul a11 (int_pow (int_mul g w1) 2))
                          (int_add
                           (int_mul a22 (int_pow (int_mul g w2) 2))
                          (int_add
                           (int_mul a33 (int_pow (int_mul g w3) 2))
                          (int_add
                           (int_mul (int_of_num 2)
                           (int_mul a12
                           (int_mul (int_mul g w1) (int_mul g w2))))
                          (int_add
                           (int_mul (int_of_num 2)
                           (int_mul a13
                           (int_mul (int_mul g w1) (int_mul g w3))))
                          (int_mul (int_of_num 2)
                          (int_mul a23
                          (int_mul (int_mul g w2) (int_mul g w3)))))))) =
                          int_mul (int_pow g 2) Fw [54]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "Fw"),6,24,22,21,20,19,30,37,46,48,52,53;
                          int_lt (int_of_num 0) (int_pow g 2) [55]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [INT_LT_POW_2]),6,24,22,21,20,19,30,37,46,48,52;
                          int_le (int_of_num 1) (int_pow g 2) [56]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [INT_ARITH
     (parse_term
        "(int_le:int->int->bool) ((int_of_num:num->int)1) (x:int) =\n(int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int)")]),6,24,22,21,20,19,30,37,46,48,52,55;
                          int_le (int_of_num 1) (int_pow g 2)
                          ==> int_le (int_pow g 2) (int_of_num 1)
                          ==> int_pow g 2 = (int_of_num 1) [57]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (INT_ARITH_TAC),6,24,22,21,20,19,30,37,46,48,52;
                          int_le (int_pow g 2) (int_of_num 1)
                          ==> int_pow g 2 = (int_of_num 1) [58] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(int_le:int->int->bool) ((int_of_num:num->int)1)\n((int_pow:int->num->int) (g:int) 2)")
  MP_TAC),6,24,22,21,20,19,30,37,46,48,52,56,57;
                          int_le (int_mul (int_pow g 2) Fw)
                          (int_mul (int_of_num 1) Fw)
                          ==> int_pow g 2 = (int_of_num 1) [59]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [INT_LE_RMUL_EQ]),6,24,22,21,20,19,30,37,46,48,52,58;
                          int_le (int_mul (int_pow g 2) Fw) Fw
                          ==> int_pow g 2 = (int_of_num 1) [60]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV)
  [GSYM
     (INT_ARITH
        (parse_term
           "(int_mul:int->int->int) ((int_of_num:num->int)1) (Fw:int) = (Fw:int)"))]),6,24,22,21,20,19,30,37,46,48,52,59;
                          int_le
                          (int_add
                           (int_mul a11 (int_pow (int_mul g w1) 2))
                          (int_add
                           (int_mul a22 (int_pow (int_mul g w2) 2))
                          (int_add
                           (int_mul a33 (int_pow (int_mul g w3) 2))
                          (int_add
                           (int_mul (int_of_num 2)
                           (int_mul a12
                           (int_mul (int_mul g w1) (int_mul g w2))))
                          (int_add
                           (int_mul (int_of_num 2)
                           (int_mul a13
                           (int_mul (int_mul g w1) (int_mul g w3))))
                          (int_mul (int_of_num 2)
                          (int_mul a23
                          (int_mul (int_mul g w2) (int_mul g w3)))))))))
                          Fw
                          ==> int_pow g 2 = (int_of_num 1) [61] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(int_add:int->int->int)\n((int_mul:int->int->int) (a11:int)\n((int_pow:int->num->int) ((int_mul:int->int->int) (g:int) (w1:int)) 2))\n((int_add:int->int->int)\n ((int_mul:int->int->int) (a22:int)\n ((int_pow:int->num->int) ((int_mul:int->int->int) (g:int) (w2:int)) 2))\n((int_add:int->int->int)\n ((int_mul:int->int->int) (a33:int)\n ((int_pow:int->num->int) ((int_mul:int->int->int) (g:int) (w3:int)) 2))\n((int_add:int->int->int)\n ((int_mul:int->int->int) ((int_of_num:num->int)2)\n ((int_mul:int->int->int) (a12:int)\n ((int_mul:int->int->int) ((int_mul:int->int->int) (g:int) (w1:int))\n ((int_mul:int->int->int) (g:int) (w2:int)))))\n((int_add:int->int->int)\n ((int_mul:int->int->int) ((int_of_num:num->int)2)\n ((int_mul:int->int->int) (a13:int)\n ((int_mul:int->int->int) ((int_mul:int->int->int) (g:int) (w1:int))\n ((int_mul:int->int->int) (g:int) (w3:int)))))\n((int_mul:int->int->int) ((int_of_num:num->int)2)\n((int_mul:int->int->int) (a23:int)\n((int_mul:int->int->int) ((int_mul:int->int->int) (g:int) (w2:int))\n((int_mul:int->int->int) (g:int) (w3:int))))))))) =\n(int_mul:int->int->int) ((int_pow:int->num->int) (g:int) 2) (Fw:int)")
  SUBST1_TAC),6,24,22,21,20,19,30,37,46,48,52,54,60;
                          (~(w1 = (int_of_num 0) /\
                             w2 = (int_of_num 0) /\
                             w3 = (int_of_num 0))
                           ==> int_le
                               (int_add
                                (int_mul a11
                                (int_pow (int_mul g w1) 2))
                               (int_add
                                (int_mul a22
                                (int_pow (int_mul g w2) 2))
                               (int_add
                                (int_mul a33
                                (int_pow (int_mul g w3) 2))
                               (int_add
                                (int_mul (int_of_num 2)
                                (int_mul a12
                                (int_mul (int_mul g w1) (int_mul g w2))))
                               (int_add
                                (int_mul (int_of_num 2)
                                (int_mul a13
                                (int_mul (int_mul g w1) (int_mul g w3))))
                               (int_mul (int_of_num 2)
                               (int_mul a23
                               (int_mul (int_mul g w2) (int_mul g w3)))))))))
                               (int_add (int_mul a11 (int_pow w1 2))
                               (int_add (int_mul a22 (int_pow w2 2))
                               (int_add (int_mul a33 (int_pow w3 2))
                               (int_add
                                (int_mul (int_of_num 2)
                                (int_mul a12 (int_mul w1 w2)))
                               (int_add
                                (int_mul (int_of_num 2)
                                (int_mul a13 (int_mul w1 w3)))
                               (int_mul (int_of_num 2)
                               (int_mul a23 (int_mul w2 w3)))))))))
                          ==> int_pow g 2 = (int_of_num 1) [62]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,24,22,21,20,19,30,37,46,48,52,61;
                          (!x y z.
                               ~(x = (int_of_num 0) /\
                                 y = (int_of_num 0) /\
                                 z = (int_of_num 0))
                               ==> int_le
                                   (int_add
                                    (int_mul a11
                                    (int_pow (int_mul g w1) 2))
                                   (int_add
                                    (int_mul a22
                                    (int_pow (int_mul g w2) 2))
                                   (int_add
                                    (int_mul a33
                                    (int_pow (int_mul g w3) 2))
                                   (int_add
                                    (int_mul (int_of_num 2)
                                    (int_mul a12
                                    (int_mul (int_mul g w1)
                                    (int_mul g w2))))
                                   (int_add
                                    (int_mul (int_of_num 2)
                                    (int_mul a13
                                    (int_mul (int_mul g w1)
                                    (int_mul g w3))))
                                   (int_mul (int_of_num 2)
                                   (int_mul a23
                                   (int_mul (int_mul g w2)
                                   (int_mul g w3)))))))))
                                   (int_add (int_mul a11 (int_pow x 2))
                                   (int_add (int_mul a22 (int_pow y 2))
                                   (int_add (int_mul a33 (int_pow z 2))
                                   (int_add
                                    (int_mul (int_of_num 2)
                                    (int_mul a12 (int_mul x y)))
                                   (int_add
                                    (int_mul (int_of_num 2)
                                    (int_mul a13 (int_mul x z)))
                                   (int_mul (int_of_num 2)
                                   (int_mul a23 (int_mul y z)))))))))
                          ==> int_pow g 2 = (int_of_num 1) [63]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPECL [parse_term "w1:int"; parse_term "w2:int"; parse_term "w3:int"]))),6,24,22,21,20,19,30,37,46,48,52,62;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "!(x:int) (y:int) (z:int).\n    ~((x:int) = (int_of_num:num->int)0 /\\\n      (y:int) = (int_of_num:num->int)0 /\\\n      (z:int) = (int_of_num:num->int)0)\n    ==> (int_le:int->int->bool)\n        ((int_add:int->int->int)\n         ((int_mul:int->int->int) (a11:int)\n         ((int_pow:int->num->int) ((int_mul:int->int->int) (g:int) (w1:int))\n         2))\n        ((int_add:int->int->int)\n         ((int_mul:int->int->int) (a22:int)\n         ((int_pow:int->num->int) ((int_mul:int->int->int) (g:int) (w2:int))\n         2))\n        ((int_add:int->int->int)\n         ((int_mul:int->int->int) (a33:int)\n         ((int_pow:int->num->int) ((int_mul:int->int->int) (g:int) (w3:int))\n         2))\n        ((int_add:int->int->int)\n         ((int_mul:int->int->int) ((int_of_num:num->int)2)\n         ((int_mul:int->int->int) (a12:int)\n         ((int_mul:int->int->int) ((int_mul:int->int->int) (g:int) (w1:int))\n         ((int_mul:int->int->int) (g:int) (w2:int)))))\n        ((int_add:int->int->int)\n         ((int_mul:int->int->int) ((int_of_num:num->int)2)\n         ((int_mul:int->int->int) (a13:int)\n         ((int_mul:int->int->int) ((int_mul:int->int->int) (g:int) (w1:int))\n         ((int_mul:int->int->int) (g:int) (w3:int)))))\n        ((int_mul:int->int->int) ((int_of_num:num->int)2)\n        ((int_mul:int->int->int) (a23:int)\n        ((int_mul:int->int->int) ((int_mul:int->int->int) (g:int) (w2:int))\n        ((int_mul:int->int->int) (g:int) (w3:int))))))))))\n        ((int_add:int->int->int)\n         ((int_mul:int->int->int) (a11:int)\n         ((int_pow:int->num->int) (x:int) 2))\n        ((int_add:int->int->int)\n         ((int_mul:int->int->int) (a22:int)\n         ((int_pow:int->num->int) (y:int) 2))\n        ((int_add:int->int->int)\n         ((int_mul:int->int->int) (a33:int)\n         ((int_pow:int->num->int) (z:int) 2))\n        ((int_add:int->int->int)\n         ((int_mul:int->int->int) ((int_of_num:num->int)2)\n         ((int_mul:int->int->int) (a12:int)\n         ((int_mul:int->int->int) (x:int) (y:int))))\n        ((int_add:int->int->int)\n         ((int_mul:int->int->int) ((int_of_num:num->int)2)\n         ((int_mul:int->int->int) (a13:int)\n         ((int_mul:int->int->int) (x:int) (z:int))))\n        ((int_mul:int->int->int) ((int_of_num:num->int)2)\n        ((int_mul:int->int->int) (a23:int)\n        ((int_mul:int->int->int) (y:int) (z:int)))))))))")),6,24,23,22,21,20,19,30,37,46,48,52,63;
                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "(int_lt:int->int->bool) ((int_of_num:num->int)0) (Fw:int)")
  ASSUME_TAC),6,24,23,22,21,20,19,30,37,46,48,50,51;
                      int_pow g 2 = (int_of_num 1) [64]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "(Fw:int) =\n(int_add:int->int->int)\n((int_mul:int->int->int) (a11:int) ((int_pow:int->num->int) (w1:int) 2))\n((int_add:int->int->int)\n ((int_mul:int->int->int) (a22:int) ((int_pow:int->num->int) (w2:int) 2))\n((int_add:int->int->int)\n ((int_mul:int->int->int) (a33:int) ((int_pow:int->num->int) (w3:int) 2))\n((int_add:int->int->int)\n ((int_mul:int->int->int) ((int_of_num:num->int)2)\n ((int_mul:int->int->int) (a12:int)\n ((int_mul:int->int->int) (w1:int) (w2:int))))\n((int_add:int->int->int)\n ((int_mul:int->int->int) ((int_of_num:num->int)2)\n ((int_mul:int->int->int) (a13:int)\n ((int_mul:int->int->int) (w1:int) (w3:int))))\n((int_mul:int->int->int) ((int_of_num:num->int)2)\n((int_mul:int->int->int) (a23:int)\n((int_mul:int->int->int) (w2:int) (w3:int))))))))")),6,24,23,22,21,20,19,30,37,46,47;
                      int_pow g 2 = (int_of_num 1)
                      ==> (?x y z.
                               int_add (int_mul (int_mul g w1) x)
                               (int_add (int_mul (int_mul g w2) y)
                               (int_mul (int_mul g w3) z)) =
                               (int_of_num 1)) [65]
                      proof
                        assume int_pow g 2 = (int_of_num 1) [66];
                        int_mul g g = (int_of_num 1)
                        ==> g =
                            int_add (int_mul (int_mul g w1) x)
                            (int_add (int_mul (int_mul g w2) y)
                            (int_mul (int_mul g w3) z))
                        ==> int_add
                            (int_mul (int_mul g w1) (int_mul g x))
                            (int_add
                             (int_mul (int_mul g w2) (int_mul g y))
                            (int_mul (int_mul g w3) (int_mul g z))) =
                            (int_of_num 1) [67]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC INT_RING),6,24,23,22,21,20,19,30,37,46,66;
                        int_pow g 2 = (int_of_num 1)
                        ==> g =
                            int_add (int_mul (int_mul g w1) x)
                            (int_add (int_mul (int_mul g w2) y)
                            (int_mul (int_mul g w3) z))
                        ==> int_add
                            (int_mul (int_mul g w1) (int_mul g x))
                            (int_add
                             (int_mul (int_mul g w2) (int_mul g y))
                            (int_mul (int_mul g w3) (int_mul g z))) =
                            (int_of_num 1) [68]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INT_POW_2]),6,24,23,22,21,20,19,30,37,46,66,67;
                        g =
                        int_add (int_mul (int_mul g w1) x)
                        (int_add (int_mul (int_mul g w2) y)
                        (int_mul (int_mul g w3) z))
                        ==> int_add
                            (int_mul (int_mul g w1) (int_mul g x))
                            (int_add
                             (int_mul (int_mul g w2) (int_mul g y))
                            (int_mul (int_mul g w3) (int_mul g z))) =
                            (int_of_num 1) [69]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ASSUME
     (parse_term "(int_pow:int->num->int) (g:int) 2 = (int_of_num:num->int)1"))),6,24,23,22,21,20,19,30,37,46,66,68;
                        int_add (int_mul (int_mul g w1) (int_mul g x))
                        (int_add (int_mul (int_mul g w2) (int_mul g y))
                        (int_mul (int_mul g w3) (int_mul g z))) =
                        (int_of_num 1) [70]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ASSUME
     (parse_term
        "(g:int) =\n(int_add:int->int->int)\n((int_mul:int->int->int) ((int_mul:int->int->int) (g:int) (w1:int)) (x:int))\n((int_add:int->int->int)\n ((int_mul:int->int->int) ((int_mul:int->int->int) (g:int) (w2:int)) (y:int))\n((int_mul:int->int->int) ((int_mul:int->int->int) (g:int) (w3:int)) (z:int)))"))),6,24,23,22,21,20,19,30,37,46,66,69;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "g*x:int"; parse_term "g*y:int"; parse_term "g*z:int"]),6,24,23,22,21,20,19,30,37,46,66,70;
                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "(int_pow:int->num->int) (g:int) 2 = (int_of_num:num->int)1")
  ASSUME_TAC),6,24,23,22,21,20,19,30,37,46,64,65;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "~((w1:int) = (int_of_num:num->int)0 /\\\n  (w2:int) = (int_of_num:num->int)0 /\\\n  (w3:int) = (int_of_num:num->int)0)")
  ASSUME_TAC),6,24,23,22,21,20,19,30,37,44,45;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(int_add:int->int->int) ((int_mul:int->int->int) (w1:int) (x:int))\n((int_add:int->int->int) ((int_mul:int->int->int) (w2:int) (y:int))\n((int_mul:int->int->int) (w3:int) (z:int))) =\n(int_of_num:num->int)1")
  ASSUME_TAC),6,24,23,22,21,20,19,30,35,36;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~((g:int) = (int_of_num:num->int)0)") ASSUME_TAC),6,24,23,22,21,20,19,28,29;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "REPEAT\n  (FIRST_X_ASSUM\n     ((o) SUBST_ALL_TAC\n        (check\n           (fun th ->\n              (is_eq (concl th)) &&\n                (let l = lhand (concl th) in\n                 (l = (parse_term \"v1:int\")) ||\n                   ((l = (parse_term \"v2:int\")) ||\n                      (l = (parse_term \"v3:int\"))))))))"),6,5,4,11,10,9,8,13,15,17,18;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o)
     ((o) (X_CHOOSE_TAC (parse_term "w3:int")) (REWRITE_RULE [int_divides]))
     (check (fun th -> (rand (concl th)) = (parse_term "v3:int"))))),6,5,4,11,10,9,8,13,15,16;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o)
     ((o) (X_CHOOSE_TAC (parse_term "w2:int")) (REWRITE_RULE [int_divides]))
     (check (fun th -> (rand (concl th)) = (parse_term "v2:int"))))),6,5,4,11,10,9,8,13,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o)
     ((o) (X_CHOOSE_TAC (parse_term "w1:int")) (REWRITE_RULE [int_divides]))
     (check (fun th -> (rand (concl th)) = (parse_term "v1:int"))))),6,5,4,11,10,9,8,12;
      (?d.
           int_divides d v1 /\
           int_divides d v2 /\
           int_divides d v3 /\
           (?x y z.
                d =
                int_add (int_mul v1 x)
                (int_add (int_mul v2 y) (int_mul v3 z))))
      ==> (?x y z.
               int_add (int_mul v1 x)
               (int_add (int_mul v2 y) (int_mul v3 z)) =
               (int_of_num 1)) [71]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "g:int") STRIP_ASSUME_TAC)),6,5,4,7;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "v1:int"; parse_term "v2:int"; parse_term "v3:int"]
     INT_GCD3_EXISTS)),6,5,4,71;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hermite reduction arithmetic (Nathanson Lemma 1.6, ternary case). With    *)
(* a11 the minimal value of a positive-definite form of discriminant 1, the  *)
(* completed binary form G has discriminant a11 (DISC_G with det = 1), so    *)
(* BINARY_HERMITE gives a nonzero vector with 3 G^2 <= 4 a11; minimality and *)
(* a balanced first coordinate give 3 a11^2 <= 4 G (HERMITE_LOWER); together *)
(* these force 27 a11^3 <= 64 (HERMITE_CUBE), hence a11 = 1 (CUBE_GE_8).     *)
(* ------------------------------------------------------------------------- *)

let DISC_G = (Miz3_inline.theorem "@binding:Autoformalization/three_squares.ml:535:4:DISC_G:0" {miz|!a11 a12 a13 a22 a23 a33.
    int_sub
    (int_mul (int_sub (int_mul a11 a22) (int_pow a12 2))
    (int_sub (int_mul a11 a33) (int_pow a13 2)))
    (int_pow (int_sub (int_mul a11 a23) (int_mul a12 a13)) 2) =
    int_mul a11
    (int_add
     (int_sub (int_mul a11 (int_sub (int_mul a22 a33) (int_pow a23 2)))
     (int_mul a12 (int_sub (int_mul a12 a33) (int_mul a23 a13))))
    (int_mul a13 (int_sub (int_mul a12 a23) (int_mul a22 a13)))) [1] by ACCEPT_TAC (INT_RING
  (parse_term
     "!a11 a12 a13 a22 a23 a33:int.\n    (a11 * a22 - a12 pow 2) * (a11 * a33 - a13 pow 2) -\n    (a11 * a23 - a12 * a13) pow 2 =\n    a11 * (a11 * (a22 * a33 - a23 pow 2) -\n           a12 * (a12 * a33 - a23 * a13) +\n           a13 * (a12 * a23 - a22 * a13))"));
|miz});;

let CUBE_GE_8 = Miz3_inline.prove
 (`!a:int. &2 <= a ==> &8 <= a pow 3`,
  ("@binding:Autoformalization/three_squares.ml:543:4:CUBE_GE_8:0", {miz|!(a:int). (&2 <= a ==> &8 <= a pow 3)
proof
  let a be int;
  assume &2 <= a [hyp];
  exists y. &8 <= y /\ y <= a pow 3 [sufficient]
  proof
    take (&2 :int) pow 3;
    thus (&8 :int) <= &2 pow 3 by INT_ARITH_TAC, hyp;
    thus &2 pow 3 <= a pow 3
    proof
      (&0 :int) <= &2 /\ &2 <= a [sufficient2] by ASM_INT_ARITH_TAC, hyp;
    qed by MATCH_MP_TAC INT_POW_LE2, sufficient2;
  end;
qed by MATCH_MP_TAC INT_LE_TRANS, sufficient;
|miz}));;

let HERMITE_LOWER = Miz3_inline.prove
 (`!a11 a12 a13 a22 a23 a33 x1 s t Gst:int.
     &0 < a11 /\
     a11 <= a11 * x1 pow 2 + a22 * s pow 2 + a33 * t pow 2 +
             &2 * a12 * x1 * s + &2 * a13 * x1 * t + &2 * a23 * s * t /\
     &4 * (a11 * x1 + a12 * s + a13 * t) pow 2 <= a11 pow 2 /\
     a11 * (a11 * x1 pow 2 + a22 * s pow 2 + a33 * t pow 2 +
            &2 * a12 * x1 * s + &2 * a13 * x1 * t + &2 * a23 * s * t) =
       (a11 * x1 + a12 * s + a13 * t) pow 2 + Gst
     ==> &3 * a11 pow 2 <= &4 * Gst`,
  ("@binding:Autoformalization/three_squares.ml:550:4:HERMITE_LOWER:0", {miz|!(a11:int) a12 a13 a22 a23 a33 x1 s t Gst. (&0 < a11 /\
a11 <=
a11 * x1 pow 2 +
a22 * s pow 2 +
a33 * t pow 2 +
&2 * a12 * x1 * s +
&2 * a13 * x1 * t +
&2 * a23 * s * t /\
&4 * (a11 * x1 + a12 * s + a13 * t) pow 2 <= a11 pow 2 /\
a11 *
(a11 * x1 pow 2 +
 a22 * s pow 2 +
 a33 * t pow 2 +
 &2 * a12 * x1 * s +
 &2 * a13 * x1 * t +
 &2 * a23 * s * t) =
(a11 * x1 + a12 * s + a13 * t) pow 2 + Gst
==> &3 * a11 pow 2 <= &4 * Gst)
proof
  let a11 a12 a13 a22 a23 a33 x1 s t Gst be int;
  assume &0 < a11 /\
  a11 <=
  a11 * x1 pow 2 +
  a22 * s pow 2 +
  a33 * t pow 2 +
  &2 * a12 * x1 * s +
  &2 * a13 * x1 * t +
  &2 * a23 * s * t /\
  &4 * (a11 * x1 + a12 * s + a13 * t) pow 2 <= a11 pow 2 /\
  a11 *
  (a11 * x1 pow 2 +
   a22 * s pow 2 +
   a33 * t pow 2 +
   &2 * a12 * x1 * s +
   &2 * a13 * x1 * t +
   &2 * a23 * s * t) =
  (a11 * x1 + a12 * s + a13 * t) pow 2 + Gst [hyp];
  &0 < a11 [part] by MESON_TAC, hyp;
  a11 <=
  a11 * x1 pow 2 +
  a22 * s pow 2 +
  a33 * t pow 2 +
  &2 * a12 * x1 * s +
  &2 * a13 * x1 * t +
  &2 * a23 * s * t [part2] by MESON_TAC, hyp;
  &4 * (a11 * x1 + a12 * s + a13 * t) pow 2 <= a11 pow 2 [part3] by MESON_TAC, hyp;
  a11 *
  (a11 * x1 pow 2 +
   a22 * s pow 2 +
   a33 * t pow 2 +
   &2 * a12 * x1 * s +
   &2 * a13 * x1 * t +
   &2 * a23 * s * t) =
  (a11 * x1 + a12 * s + a13 * t) pow 2 + Gst [part4] by MESON_TAC, hyp;
  a11 * a11 <=
  a11 *
  (a11 * x1 pow 2 +
   a22 * s pow 2 +
   a33 * t pow 2 +
   &2 * a12 * x1 * s +
   &2 * a13 * x1 * t +
   &2 * a23 * s * t) [first]
  proof
    &0 <= a11 /\
    a11 <=
    a11 * x1 pow 2 +
    a22 * s pow 2 +
    a33 * t pow 2 +
    &2 * a12 * x1 * s +
    &2 * a13 * x1 * t +
    &2 * a23 * s * t [sufficient] by ASM_SIMP_TAC [INT_LT_IMP_LE], part, part2;
  qed by MATCH_MP_TAC INT_LE_LMUL, sufficient;
  a11 * a11 <=
  a11 *
  (a11 * x1 pow 2 +
   a22 * s pow 2 +
   a33 * t pow 2 +
   &2 * a12 * x1 * s +
   &2 * a13 * x1 * t +
   &2 * a23 * s * t)
  ==> &3 * a11 pow 2 <= &4 * Gst [second]
  proof
    &4 * (a11 * x1 + a12 * s + a13 * t) pow 2 <= a11 pow 2
    ==> a11 * a11 <= (a11 * x1 + a12 * s + a13 * t) pow 2 + Gst
    ==> &3 * a11 pow 2 <= &4 * Gst [sufficient3] by (REWRITE_TAC [INT_POW_2] THEN INT_ARITH_TAC), part, part2, part3, part4;
    a11 * a11 <= (a11 * x1 + a12 * s + a13 * t) pow 2 + Gst
    ==> &3 * a11 pow 2 <= &4 * Gst [sufficient2] by MP_TAC
      (ASSUME
         `(int_le:int->int->bool)
    ((int_mul:int->int->int) ((int_of_num:num->int)4)
    ((int_pow:int->num->int)
     ((int_add:int->int->int) ((int_mul:int->int->int) (a11:int) (x1:int))
     ((int_add:int->int->int) ((int_mul:int->int->int) (a12:int) (s:int))
     ((int_mul:int->int->int) (a13:int) (t:int))))
    2))
    ((int_pow:int->num->int) (a11:int) 2)`), part, part2, part3, part4, sufficient3;
  qed by ASM_REWRITE_TAC [], part, part2, part3, part4, sufficient2;
qed by SUBGOAL_THEN
  `(int_le:int->int->bool) ((int_mul:int->int->int) (a11:int) (a11:int))
((int_mul:int->int->int) (a11:int)
((int_add:int->int->int)
 ((int_mul:int->int->int) (a11:int) ((int_pow:int->num->int) (x1:int) 2))
((int_add:int->int->int)
 ((int_mul:int->int->int) (a22:int) ((int_pow:int->num->int) (s:int) 2))
((int_add:int->int->int)
 ((int_mul:int->int->int) (a33:int) ((int_pow:int->num->int) (t:int) 2))
((int_add:int->int->int)
 ((int_mul:int->int->int) ((int_of_num:num->int)2)
 ((int_mul:int->int->int) (a12:int)
 ((int_mul:int->int->int) (x1:int) (s:int))))
((int_add:int->int->int)
 ((int_mul:int->int->int) ((int_of_num:num->int)2)
 ((int_mul:int->int->int) (a13:int)
 ((int_mul:int->int->int) (x1:int) (t:int))))
((int_mul:int->int->int) ((int_of_num:num->int)2)
((int_mul:int->int->int) (a23:int) ((int_mul:int->int->int) (s:int) (t:int))))))))))`
  MP_TAC, part, part2, part3, part4, first, second;
|miz}));;

let HERMITE_CUBE = Miz3_inline.prove
 (`!a G:int.
     &0 < a /\ &0 < G /\
     &3 * a pow 2 <= &4 * G /\ &3 * G pow 2 <= &4 * a
     ==> &27 * a pow 3 <= &64`,
  ("@binding:Autoformalization/three_squares.ml:568:4:HERMITE_CUBE:0", {miz|!(a:int) G. (&0 < a /\ &0 < G /\ &3 * a pow 2 <= &4 * G /\ &3 * G pow 2 <= &4 * a
==> &27 * a pow 3 <= &64)
proof
  let a G be int;
  assume &0 < a /\ &0 < G /\ &3 * a pow 2 <= &4 * G /\ &3 * G pow 2 <= &4 * a [hyp];
  &0 < a [part] by MESON_TAC, hyp;
  &0 < G [part2] by MESON_TAC, hyp;
  &3 * a pow 2 <= &4 * G [part3] by MESON_TAC, hyp;
  &3 * G pow 2 <= &4 * a [part4] by MESON_TAC, hyp;
  (&3 * a pow 2) pow 2 <= (&4 * G) pow 2 [first]
  proof
    &0 <= &3 * a pow 2 /\ &3 * a pow 2 <= &4 * G [sufficient]
    proof
      thus &0 <= &3 * a pow 2
      proof
        (&0 :int) <= &3 /\ (&0 :int) <= a pow 2 [sufficient2] by (REWRITE_TAC [INT_LE_POW_2] THEN INT_ARITH_TAC), part, part2, part3, part4;
      qed by MATCH_MP_TAC INT_LE_MUL, sufficient2;
      thus &3 * a pow 2 <= &4 * G by ASM_REWRITE_TAC [], part3;
    end;
  qed by MATCH_MP_TAC INT_POW_LE2, sufficient;
  (&3 * a pow 2) pow 2 <= (&4 * G) pow 2 ==> &27 * a pow 3 <= &64 [second]
  proof
    &3 pow 2 * a pow 2 pow 2 <= &4 pow 2 * G pow 2 ==> &27 * a pow 3 <= &64 [sufficient3]
    proof
      assume &3 pow 2 * a pow 2 pow 2 <= &4 pow 2 * G pow 2 [hyp2];
      exists z. &0 < z /\ (&27 * a pow 3) * z <= &64 * z [sufficient4]
      proof
        take a;
        thus &0 < a by FIRST_ASSUM ACCEPT_TAC, part, part2, part3, part4, hyp2;
        thus (&27 * a pow 3) * a <= &64 * a
        proof
          exists y. (&27 * a pow 3) * a <= y /\ y <= &64 * a [sufficient5]
          proof
            take &16 * &3 * G pow 2;
            thus (&27 * a pow 3) * a <= &16 * &3 * G pow 2
            proof
              (&3 * &3) * a pow 3 * a <= (&4 * &4) * G * G
              ==> (&27 * a pow 3) * a <= &16 * &3 * G * G [sufficient8] by INT_ARITH_TAC, part, part2, part3, part4, hyp2;
              &3 pow 2 * a pow 2 pow 2 <= &4 pow 2 * G pow 2
              ==> (&27 * a pow 3) * a <= &16 * &3 * G pow 2 [sufficient7] by REWRITE_TAC
                [INT_ARITH
                   `(int_pow:int->num->int) ((int_pow:int->num->int) (a:int) 2) 2 =
              (int_mul:int->int->int) ((int_pow:int->num->int) (a:int) 3) (a:int)`;
                INT_POW_2], sufficient8;
            qed by MP_TAC
              (ASSUME
                 `(int_le:int->int->bool)
            ((int_mul:int->int->int) ((int_pow:int->num->int) ((int_of_num:num->int)3) 2)
            ((int_pow:int->num->int) ((int_pow:int->num->int) (a:int) 2) 2))
            ((int_mul:int->int->int) ((int_pow:int->num->int) ((int_of_num:num->int)4) 2)
            ((int_pow:int->num->int) (G:int) 2))`), part, part2, part3, part4, hyp2, sufficient7;
            thus &16 * &3 * G pow 2 <= &64 * a
            proof
              &3 * G pow 2 <= &4 * a ==> &16 * &3 * G pow 2 <= &64 * a [sufficient6] by INT_ARITH_TAC, part, part2, part3, part4, hyp2;
            qed by MP_TAC
              (ASSUME
                 `(int_le:int->int->bool)
            ((int_mul:int->int->int) ((int_of_num:num->int)3)
            ((int_pow:int->num->int) (G:int) 2))
            ((int_mul:int->int->int) ((int_of_num:num->int)4) (a:int))`), part, part2, part3, part4, hyp2, sufficient6;
          end;
        qed by MATCH_MP_TAC INT_LE_TRANS, sufficient5;
      end;
    qed by MATCH_MP_TAC INT_LE_RCANCEL_IMP, sufficient4;
  qed by REWRITE_TAC [INT_POW_MUL], sufficient3;
qed by SUBGOAL_THEN
  `(int_le:int->int->bool)
((int_pow:int->num->int)
 ((int_mul:int->int->int) ((int_of_num:num->int)3)
 ((int_pow:int->num->int) (a:int) 2))
2)
((int_pow:int->num->int)
 ((int_mul:int->int->int) ((int_of_num:num->int)4) (G:int))
2)`
  MP_TAC, part, part2, part3, part4, first, second;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Positive-definiteness of a ternary form from its principal minors         *)
(* (Nathanson Lemma 1.3, the "if" direction), and surjectivity over Z of a   *)
(* determinant-1 integer matrix (ADJ_PREIMAGE: every target has an integer   *)
(* preimage, via the adjugate -- used to transfer "represents n" through a   *)
(* change of variables).                                                     *)
(* ------------------------------------------------------------------------- *)

let TERNARY_POSDEF = Miz3_inline.prove
 (`!a11 a12 a13 a22 a23 a33:int.
     &0 < a11 /\ &0 < a11 * a22 - a12 pow 2 /\
     &0 < a11 * (a22 * a33 - a23 pow 2) -
          a12 * (a12 * a33 - a23 * a13) +
          a13 * (a12 * a23 - a22 * a13)
     ==> !x y z. ~(x = &0 /\ y = &0 /\ z = &0)
                 ==> &0 < a11 * x pow 2 + a22 * y pow 2 + a33 * z pow 2 +
                          &2 * a12 * x * y + &2 * a13 * x * z +
                          &2 * a23 * y * z`,
  ("@binding:Autoformalization/three_squares.ml:598:4:TERNARY_POSDEF:0", {miz|!a11 a12 a13 a22 a23 a33.
    int_lt (int_of_num 0) a11 /\
    int_lt (int_of_num 0) (int_sub (int_mul a11 a22) (int_pow a12 2)) /\
    int_lt (int_of_num 0)
    (int_add
     (int_sub (int_mul a11 (int_sub (int_mul a22 a33) (int_pow a23 2)))
     (int_mul a12 (int_sub (int_mul a12 a33) (int_mul a23 a13))))
    (int_mul a13 (int_sub (int_mul a12 a23) (int_mul a22 a13))))
    ==> (!x y z.
             ~(x = (int_of_num 0) /\
               y = (int_of_num 0) /\
               z = (int_of_num 0))
             ==> int_lt (int_of_num 0)
                 (int_add (int_mul a11 (int_pow x 2))
                 (int_add (int_mul a22 (int_pow y 2))
                 (int_add (int_mul a33 (int_pow z 2))
                 (int_add
                  (int_mul (int_of_num 2) (int_mul a12 (int_mul x y)))
                 (int_add
                  (int_mul (int_of_num 2) (int_mul a13 (int_mul x z)))
                 (int_mul (int_of_num 2) (int_mul a23 (int_mul y z))))))))) [1]
proof
  !a11 a22 a33 a12 a13 a23.
      int_lt (int_of_num 0) a11 /\
      int_lt (int_of_num 0) (int_sub (int_mul a11 a22) (int_pow a12 2)) /\
      int_lt (int_of_num 0)
      (int_add
       (int_sub
        (int_mul a11 (int_sub (int_mul a22 a33) (int_pow a23 2)))
       (int_mul a12 (int_sub (int_mul a12 a33) (int_mul a23 a13))))
      (int_mul a13 (int_sub (int_mul a12 a23) (int_mul a22 a13))))
      ==> (!x y z.
               ~(x = (int_of_num 0) /\
                 y = (int_of_num 0) /\
                 z = (int_of_num 0))
               ==> int_lt (int_of_num 0)
                   (int_add (int_mul a11 (int_pow x 2))
                   (int_add (int_mul a22 (int_pow y 2))
                   (int_add (int_mul a33 (int_pow z 2))
                   (int_add
                    (int_mul (int_of_num 2)
                    (int_mul a12 (int_mul x y)))
                   (int_add
                    (int_mul (int_of_num 2)
                    (int_mul a13 (int_mul x z)))
                   (int_mul (int_of_num 2) (int_mul a23 (int_mul y z))))))))) [2]
  proof
    let a11 a22 a33 a12 a13 a23 be int;
    int_lt (int_of_num 0)
    (int_add
    (int_sub (int_mul a11 (int_sub (int_mul a22 a33) (int_pow a23 2)))
    (int_mul a12 (int_sub (int_mul a12 a33) (int_mul a23 a13))))
    (int_mul a13 (int_sub (int_mul a12 a23) (int_mul a22 a13))))
    ==> int_lt (int_of_num 0) (int_sub (int_mul a11 a22) (int_pow a12 2))
    ==> int_lt (int_of_num 0) a11
    ==> (!x y z.
    ~(x = (int_of_num 0) /\ y = (int_of_num 0) /\ z = (int_of_num 0))
    ==> int_lt (int_of_num 0)
       (int_add (int_mul a11 (int_pow x 2))
       (int_add (int_mul a22 (int_pow y 2))
       (int_add (int_mul a33 (int_pow z 2))
       (int_add (int_mul (int_of_num 2) (int_mul a12 (int_mul x y)))
       (int_add (int_mul (int_of_num 2) (int_mul a13 (int_mul x z)))
       (int_mul (int_of_num 2) (int_mul a23 (int_mul y z))))))))) [3]
    proof
      assume int_lt (int_of_num 0)
             (int_add
              (int_sub
               (int_mul a11
               (int_sub (int_mul a22 a33) (int_pow a23 2)))
              (int_mul a12
              (int_sub (int_mul a12 a33) (int_mul a23 a13))))
             (int_mul a13
             (int_sub (int_mul a12 a23) (int_mul a22 a13)))) [4];
      assume int_lt (int_of_num 0)
             (int_sub (int_mul a11 a22) (int_pow a12 2)) [5];
      assume int_lt (int_of_num 0) a11 [6];
      !x y z.
          ~(x = (int_of_num 0) /\
            y = (int_of_num 0) /\
            z = (int_of_num 0))
          ==> int_lt (int_of_num 0)
              (int_add (int_mul a11 (int_pow x 2))
              (int_add (int_mul a22 (int_pow y 2))
              (int_add (int_mul a33 (int_pow z 2))
              (int_add
               (int_mul (int_of_num 2) (int_mul a12 (int_mul x y)))
              (int_add
               (int_mul (int_of_num 2) (int_mul a13 (int_mul x z)))
              (int_mul (int_of_num 2) (int_mul a23 (int_mul y z)))))))) [7]
      proof
        let x y z be int;
        ~(x = (int_of_num 0) /\
          y = (int_of_num 0) /\
          z = (int_of_num 0))
        ==> int_lt (int_of_num 0)
            (int_add (int_mul a11 (int_pow x 2))
            (int_add (int_mul a22 (int_pow y 2))
            (int_add (int_mul a33 (int_pow z 2))
            (int_add
             (int_mul (int_of_num 2) (int_mul a12 (int_mul x y)))
            (int_add
             (int_mul (int_of_num 2) (int_mul a13 (int_mul x z)))
            (int_mul (int_of_num 2) (int_mul a23 (int_mul y z)))))))) [8]
        proof
          assume ~(x = (int_of_num 0) /\
                   y = (int_of_num 0) /\
                   z = (int_of_num 0)) [9];
          !G11.
              int_sub (int_mul a11 a22) (int_pow a12 2) = G11
              ==> ~(x = (int_of_num 0) /\
                    y = (int_of_num 0) /\
                    z = (int_of_num 0))
              ==> int_lt (int_of_num 0)
                  (int_add
                   (int_sub
                    (int_mul a11
                    (int_sub (int_mul a22 a33) (int_pow a23 2)))
                   (int_mul a12
                   (int_sub (int_mul a12 a33) (int_mul a23 a13))))
                  (int_mul a13
                  (int_sub (int_mul a12 a23) (int_mul a22 a13))))
              ==> int_lt (int_of_num 0) G11
              ==> int_lt (int_of_num 0)
                  (int_add (int_mul a11 (int_pow x 2))
                  (int_add (int_mul a22 (int_pow y 2))
                  (int_add (int_mul a33 (int_pow z 2))
                  (int_add
                   (int_mul (int_of_num 2) (int_mul a12 (int_mul x y)))
                  (int_add
                   (int_mul (int_of_num 2) (int_mul a13 (int_mul x z)))
                  (int_mul (int_of_num 2) (int_mul a23 (int_mul y z)))))))) [10]
          proof
            let G11 be int;
            assume int_sub (int_mul a11 a22) (int_pow a12 2) = G11 [11];
            assume ~(x = (int_of_num 0) /\
                     y = (int_of_num 0) /\
                     z = (int_of_num 0)) [12];
            assume int_lt (int_of_num 0)
                   (int_add
                    (int_sub
                     (int_mul a11
                     (int_sub (int_mul a22 a33) (int_pow a23 2)))
                    (int_mul a12
                    (int_sub (int_mul a12 a33) (int_mul a23 a13))))
                   (int_mul a13
                   (int_sub (int_mul a12 a23) (int_mul a22 a13)))) [13];
            assume int_lt (int_of_num 0) G11 [14];
            !G12.
                int_sub (int_mul a11 a23) (int_mul a12 a13) = G12
                ==> int_lt (int_of_num 0)
                    (int_add (int_mul a11 (int_pow x 2))
                    (int_add (int_mul a22 (int_pow y 2))
                    (int_add (int_mul a33 (int_pow z 2))
                    (int_add
                     (int_mul (int_of_num 2)
                     (int_mul a12 (int_mul x y)))
                    (int_add
                     (int_mul (int_of_num 2)
                     (int_mul a13 (int_mul x z)))
                    (int_mul (int_of_num 2)
                    (int_mul a23 (int_mul y z)))))))) [15]
            proof
              let G12 be int;
              assume int_sub (int_mul a11 a23) (int_mul a12 a13) = G12 [16];
              !G22.
                  int_sub (int_mul a11 a33) (int_pow a13 2) = G22
                  ==> int_lt (int_of_num 0)
                      (int_add (int_mul a11 (int_pow x 2))
                      (int_add (int_mul a22 (int_pow y 2))
                      (int_add (int_mul a33 (int_pow z 2))
                      (int_add
                       (int_mul (int_of_num 2)
                       (int_mul a12 (int_mul x y)))
                      (int_add
                       (int_mul (int_of_num 2)
                       (int_mul a13 (int_mul x z)))
                      (int_mul (int_of_num 2)
                      (int_mul a23 (int_mul y z)))))))) [17]
              proof
                let G22 be int;
                assume int_sub (int_mul a11 a33) (int_pow a13 2) = G22 [18];
                int_sub
                (int_mul (int_sub (int_mul a11 a22) (int_pow a12 2))
                (int_sub (int_mul a11 a33) (int_pow a13 2)))
                (int_pow (int_sub (int_mul a11 a23) (int_mul a12 a13))
                2) =
                int_mul a11
                (int_add
                 (int_sub
                  (int_mul a11
                  (int_sub (int_mul a22 a33) (int_pow a23 2)))
                 (int_mul a12
                 (int_sub (int_mul a12 a33) (int_mul a23 a13))))
                (int_mul a13
                (int_sub (int_mul a12 a23) (int_mul a22 a13)))) [19]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [DISC_G]),6,14,13,12,11,16,18;
                int_lt (int_of_num 0) a11 /\
                int_lt (int_of_num 0)
                (int_add
                 (int_sub
                  (int_mul a11
                  (int_sub (int_mul a22 a33) (int_pow a23 2)))
                 (int_mul a12
                 (int_sub (int_mul a12 a33) (int_mul a23 a13))))
                (int_mul a13
                (int_sub (int_mul a12 a23) (int_mul a22 a13)))) [20]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,14,13,12,11,16,18;
                int_lt (int_of_num 0)
                (int_mul a11
                (int_add
                 (int_sub
                  (int_mul a11
                  (int_sub (int_mul a22 a33) (int_pow a23 2)))
                 (int_mul a12
                 (int_sub (int_mul a12 a33) (int_mul a23 a13))))
                (int_mul a13
                (int_sub (int_mul a12 a23) (int_mul a22 a13))))) [21]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INT_LT_MUL),6,14,13,12,11,16,18,20;
                int_lt (int_of_num 0)
                (int_sub
                 (int_mul (int_sub (int_mul a11 a22) (int_pow a12 2))
                 (int_sub (int_mul a11 a33) (int_pow a13 2)))
                (int_pow (int_sub (int_mul a11 a23) (int_mul a12 a13))
                2)) [22] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(int_sub:int->int->int)\n((int_mul:int->int->int)\n ((int_sub:int->int->int) ((int_mul:int->int->int) (a11:int) (a22:int))\n ((int_pow:int->num->int) (a12:int) 2))\n((int_sub:int->int->int) ((int_mul:int->int->int) (a11:int) (a33:int))\n((int_pow:int->num->int) (a13:int) 2)))\n((int_pow:int->num->int)\n ((int_sub:int->int->int) ((int_mul:int->int->int) (a11:int) (a23:int))\n ((int_mul:int->int->int) (a12:int) (a13:int)))\n2) =\n(int_mul:int->int->int) (a11:int)\n((int_add:int->int->int)\n ((int_sub:int->int->int)\n  ((int_mul:int->int->int) (a11:int)\n  ((int_sub:int->int->int) ((int_mul:int->int->int) (a22:int) (a33:int))\n  ((int_pow:int->num->int) (a23:int) 2)))\n ((int_mul:int->int->int) (a12:int)\n ((int_sub:int->int->int) ((int_mul:int->int->int) (a12:int) (a33:int))\n ((int_mul:int->int->int) (a23:int) (a13:int)))))\n((int_mul:int->int->int) (a13:int)\n((int_sub:int->int->int) ((int_mul:int->int->int) (a12:int) (a23:int))\n((int_mul:int->int->int) (a22:int) (a13:int)))))")
  SUBST1_TAC),6,14,13,12,11,16,18,19,21;
                int_lt (int_of_num 0)
                (int_sub (int_mul G11 G22) (int_pow G12 2)) [23]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["G11"; "G12"; "G22"]),6,14,13,12,11,16,18,22;
                int_lt (int_of_num 0)
                (int_sub (int_mul G11 G22) (int_pow G12 2))
                ==> int_lt (int_of_num 0)
                    (int_add (int_mul a11 (int_pow x 2))
                    (int_add (int_mul a22 (int_pow y 2))
                    (int_add (int_mul a33 (int_pow z 2))
                    (int_add
                     (int_mul (int_of_num 2)
                     (int_mul a12 (int_mul x y)))
                    (int_add
                     (int_mul (int_of_num 2)
                     (int_mul a13 (int_mul x z)))
                    (int_mul (int_of_num 2)
                    (int_mul a23 (int_mul y z)))))))) [24]
                proof
                  assume int_lt (int_of_num 0)
                         (int_sub (int_mul G11 G22) (int_pow G12 2)) [25];
                  int_mul a11
                  (int_add (int_mul a11 (int_pow x 2))
                  (int_add (int_mul a22 (int_pow y 2))
                  (int_add (int_mul a33 (int_pow z 2))
                  (int_add
                   (int_mul (int_of_num 2) (int_mul a12 (int_mul x y)))
                  (int_add
                   (int_mul (int_of_num 2) (int_mul a13 (int_mul x z)))
                  (int_mul (int_of_num 2) (int_mul a23 (int_mul y z)))))))) =
                  int_add
                  (int_pow
                   (int_add (int_mul a11 x)
                   (int_add (int_mul a12 y) (int_mul a13 z)))
                  2)
                  (int_add
                   (int_mul (int_sub (int_mul a11 a22) (int_pow a12 2))
                   (int_pow y 2))
                  (int_add
                   (int_mul (int_of_num 2)
                   (int_mul
                    (int_sub (int_mul a11 a23) (int_mul a12 a13))
                   (int_mul y z)))
                  (int_mul (int_sub (int_mul a11 a33) (int_pow a13 2))
                  (int_pow z 2))))
                  ==> int_mul a11
                      (int_add (int_mul a11 (int_pow x 2))
                      (int_add (int_mul a22 (int_pow y 2))
                      (int_add (int_mul a33 (int_pow z 2))
                      (int_add
                       (int_mul (int_of_num 2)
                       (int_mul a12 (int_mul x y)))
                      (int_add
                       (int_mul (int_of_num 2)
                       (int_mul a13 (int_mul x z)))
                      (int_mul (int_of_num 2)
                      (int_mul a23 (int_mul y z)))))))) =
                      int_add
                      (int_pow
                       (int_add (int_mul a11 x)
                       (int_add (int_mul a12 y) (int_mul a13 z)))
                      2)
                      (int_add
                       (int_mul
                        (int_sub (int_mul a11 a22) (int_pow a12 2))
                       (int_pow y 2))
                      (int_add
                       (int_mul (int_of_num 2)
                       (int_mul
                        (int_sub (int_mul a11 a23) (int_mul a12 a13))
                       (int_mul y z)))
                      (int_mul
                       (int_sub (int_mul a11 a33) (int_pow a13 2))
                      (int_pow z 2)))) [26]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (INT_ARITH_TAC),6,14,13,12,11,16,18,25;
                  int_mul a11
                  (int_add (int_mul a11 (int_pow x 2))
                  (int_add (int_mul a22 (int_pow y 2))
                  (int_add (int_mul a33 (int_pow z 2))
                  (int_add
                   (int_mul (int_of_num 2) (int_mul a12 (int_mul x y)))
                  (int_add
                   (int_mul (int_of_num 2) (int_mul a13 (int_mul x z)))
                  (int_mul (int_of_num 2) (int_mul a23 (int_mul y z)))))))) =
                  int_add
                  (int_pow
                   (int_add (int_mul a11 x)
                   (int_add (int_mul a12 y) (int_mul a13 z)))
                  2)
                  (int_add
                   (int_mul (int_sub (int_mul a11 a22) (int_pow a12 2))
                   (int_pow y 2))
                  (int_add
                   (int_mul (int_of_num 2)
                   (int_mul
                    (int_sub (int_mul a11 a23) (int_mul a12 a13))
                   (int_mul y z)))
                  (int_mul (int_sub (int_mul a11 a33) (int_pow a13 2))
                  (int_pow z 2)))) [27] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "a11:int";
     parse_term "a12:int";
     parse_term "a13:int";
     parse_term "a22:int";
     parse_term "a23:int";
     parse_term "a33:int";
     parse_term "x:int";
     parse_term "y:int";
     parse_term "z:int"] TERNARY_COMPLETE)),6,14,13,12,11,16,18,25,26;
                  int_mul a11
                  (int_add (int_mul a11 (int_pow x 2))
                  (int_add (int_mul a22 (int_pow y 2))
                  (int_add (int_mul a33 (int_pow z 2))
                  (int_add
                   (int_mul (int_of_num 2) (int_mul a12 (int_mul x y)))
                  (int_add
                   (int_mul (int_of_num 2) (int_mul a13 (int_mul x z)))
                  (int_mul (int_of_num 2) (int_mul a23 (int_mul y z)))))))) =
                  int_add
                  (int_pow
                   (int_add (int_mul a11 x)
                   (int_add (int_mul a12 y) (int_mul a13 z)))
                  2)
                  (int_add (int_mul G11 (int_pow y 2))
                  (int_add
                   (int_mul (int_of_num 2) (int_mul G12 (int_mul y z)))
                  (int_mul G22 (int_pow z 2)))) [28]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["G11"; "G12"; "G22"]),6,14,13,12,11,16,18,25,27;
                  y = (int_of_num 0) /\ z = (int_of_num 0)
                  ==> int_lt (int_of_num 0)
                      (int_add
                       (int_pow
                        (int_add (int_mul a11 x)
                        (int_add (int_mul a12 y) (int_mul a13 z)))
                       2)
                      (int_add (int_mul G11 (int_pow y 2))
                      (int_add
                       (int_mul (int_of_num 2)
                       (int_mul G12 (int_mul y z)))
                      (int_mul G22 (int_pow z 2))))) [29]
                  proof
                    assume y = (int_of_num 0) /\ z = (int_of_num 0) [30];
                    z = (int_of_num 0)
                    ==> y = (int_of_num 0)
                    ==> int_lt (int_of_num 0)
                        (int_add
                         (int_pow
                          (int_add (int_mul a11 x)
                          (int_add (int_mul a12 y) (int_mul a13 z)))
                         2)
                        (int_add (int_mul G11 (int_pow y 2))
                        (int_add
                         (int_mul (int_of_num 2)
                         (int_mul G12 (int_mul y z)))
                        (int_mul G22 (int_pow z 2))))) [31]
                    proof
                      assume z = (int_of_num 0) [32];
                      assume y = (int_of_num 0) [33];
                      ~(x = (int_of_num 0) /\
                        y = (int_of_num 0) /\
                        z = (int_of_num 0))
                      ==> ~(x = (int_of_num 0)) [34]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,14,13,11,16,18,25,33,32;
                      ~(x = (int_of_num 0)) [35]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "~((x:int) = (int_of_num:num->int)0 /\\\n  (y:int) = (int_of_num:num->int)0 /\\\n  (z:int) = (int_of_num:num->int)0)")),6,14,13,12,11,16,18,25,33,32,34;
                      ~(x = (int_of_num 0))
                      ==> int_lt (int_of_num 0)
                          (int_add
                           (int_pow
                            (int_add (int_mul a11 x)
                            (int_add (int_mul a12 y) (int_mul a13 z)))
                           2)
                          (int_add (int_mul G11 (int_pow y 2))
                          (int_add
                           (int_mul (int_of_num 2)
                           (int_mul G12 (int_mul y z)))
                          (int_mul G22 (int_pow z 2))))) [36]
                      proof
                        assume ~(x = (int_of_num 0)) [37];
                        ~(a11 = (int_of_num 0)) [38]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_INT_ARITH_TAC),6,14,13,12,11,16,18,25,33,32,37;
                        ~(a11 = (int_of_num 0)) /\
                        ~(x = (int_of_num 0)) [39]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,14,13,12,11,16,18,25,33,32,37,38,37;
                        ~(int_mul a11 x = (int_of_num 0)) [40]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INT_ENTIRE; DE_MORGAN_THM]),6,14,13,12,11,16,18,25,33,32,37,39;
                        int_lt (int_of_num 0)
                        (int_pow (int_mul a11 x) 2) [41]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INT_LT_POW_2]),6,14,13,12,11,16,18,25,33,32,37,40;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [INT_MUL_RZERO; INT_ADD_RID; INT_MUL_LZERO; INT_POW_ZERO; ARITH_EQ]),6,14,13,12,11,16,18,25,33,32,37,41;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~((x:int) = (int_of_num:num->int)0)") ASSUME_TAC),6,14,13,12,11,16,18,25,33,32,35,36;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM STRIP_ASSUME_TAC),6,14,13,12,11,16,18,25,30,31;
                  ~(y = (int_of_num 0) /\ z = (int_of_num 0))
                  ==> int_lt (int_of_num 0)
                      (int_add
                       (int_pow
                        (int_add (int_mul a11 x)
                        (int_add (int_mul a12 y) (int_mul a13 z)))
                       2)
                      (int_add (int_mul G11 (int_pow y 2))
                      (int_add
                       (int_mul (int_of_num 2)
                       (int_mul G12 (int_mul y z)))
                      (int_mul G22 (int_pow z 2))))) [42]
                  proof
                    assume ~(y = (int_of_num 0) /\ z = (int_of_num 0)) [43];
                    (!x y.
                         ~(x = (int_of_num 0) /\ y = (int_of_num 0))
                         ==> int_lt (int_of_num 0)
                             (int_add (int_mul G11 (int_pow x 2))
                             (int_add
                              (int_mul (int_of_num 2)
                              (int_mul G12 (int_mul x y)))
                             (int_mul G22 (int_pow y 2)))))
                    ==> int_lt (int_of_num 0)
                        (int_add (int_mul G11 (int_pow y 2))
                        (int_add
                         (int_mul (int_of_num 2)
                         (int_mul G12 (int_mul y z)))
                        (int_mul G22 (int_pow z 2)))) [44]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),6,14,13,12,11,16,18,25,43,43;
                    (int_lt (int_of_num 0) G11 /\
                     int_lt (int_of_num 0)
                     (int_sub (int_mul G11 G22) (int_pow G12 2))
                     ==> (!x y.
                              ~(x = (int_of_num 0) /\
                                y = (int_of_num 0))
                              ==> int_lt (int_of_num 0)
                                  (int_add (int_mul G11 (int_pow x 2))
                                  (int_add
                                   (int_mul (int_of_num 2)
                                   (int_mul G12 (int_mul x y)))
                                  (int_mul G22 (int_pow y 2))))))
                    ==> int_lt (int_of_num 0)
                        (int_add (int_mul G11 (int_pow y 2))
                        (int_add
                         (int_mul (int_of_num 2)
                         (int_mul G12 (int_mul y z)))
                        (int_mul G22 (int_pow z 2)))) [45]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,14,13,12,11,16,18,25,43,44;
                    int_lt (int_of_num 0)
                    (int_add (int_mul G11 (int_pow y 2))
                    (int_add
                     (int_mul (int_of_num 2)
                     (int_mul G12 (int_mul y z)))
                    (int_mul G22 (int_pow z 2)))) [46] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "G11:int"; parse_term "G12:int"; parse_term "G22:int"]
     POSDEF_BINARY_CRITERION)),6,14,13,12,11,16,18,25,43,45;
                    int_le (int_of_num 0)
                    (int_pow
                     (int_add (int_mul a11 x)
                     (int_add (int_mul a12 y) (int_mul a13 z)))
                    2) /\
                    int_lt (int_of_num 0)
                    (int_add (int_mul G11 (int_pow y 2))
                    (int_add
                     (int_mul (int_of_num 2)
                     (int_mul G12 (int_mul y z)))
                    (int_mul G22 (int_pow z 2)))) [47]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INT_LE_POW_2]),6,14,13,12,11,16,18,25,43,46;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (INT_ARITH
     (parse_term
        "(int_le:int->int->bool) ((int_of_num:num->int)0) (a:int) /\\\n(int_lt:int->int->bool) ((int_of_num:num->int)0) (b:int)\n==> (int_lt:int->int->bool) ((int_of_num:num->int)0)\n    ((int_add:int->int->int) (a:int) (b:int))"))),6,14,13,12,11,16,18,25,43,47;
                  int_lt (int_of_num 0)
                  (int_add
                   (int_pow
                    (int_add (int_mul a11 x)
                    (int_add (int_mul a12 y) (int_mul a13 z)))
                   2)
                  (int_add (int_mul G11 (int_pow y 2))
                  (int_add
                   (int_mul (int_of_num 2) (int_mul G12 (int_mul y z)))
                  (int_mul G22 (int_pow z 2))))) [48]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC
  (parse_term
     "(y:int) = (int_of_num:num->int)0 /\\ (z:int) = (int_of_num:num->int)0")),6,14,13,12,11,16,18,25,29,42;
                  int_lt (int_of_num 0)
                  (int_mul a11
                  (int_add (int_mul a11 (int_pow x 2))
                  (int_add (int_mul a22 (int_pow y 2))
                  (int_add (int_mul a33 (int_pow z 2))
                  (int_add
                   (int_mul (int_of_num 2) (int_mul a12 (int_mul x y)))
                  (int_add
                   (int_mul (int_of_num 2) (int_mul a13 (int_mul x z)))
                  (int_mul (int_of_num 2) (int_mul a23 (int_mul y z))))))))) [49] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(int_mul:int->int->int) (a11:int)\n((int_add:int->int->int)\n ((int_mul:int->int->int) (a11:int) ((int_pow:int->num->int) (x:int) 2))\n((int_add:int->int->int)\n ((int_mul:int->int->int) (a22:int) ((int_pow:int->num->int) (y:int) 2))\n((int_add:int->int->int)\n ((int_mul:int->int->int) (a33:int) ((int_pow:int->num->int) (z:int) 2))\n((int_add:int->int->int)\n ((int_mul:int->int->int) ((int_of_num:num->int)2)\n ((int_mul:int->int->int) (a12:int)\n ((int_mul:int->int->int) (x:int) (y:int))))\n((int_add:int->int->int)\n ((int_mul:int->int->int) ((int_of_num:num->int)2)\n ((int_mul:int->int->int) (a13:int)\n ((int_mul:int->int->int) (x:int) (z:int))))\n((int_mul:int->int->int) ((int_of_num:num->int)2)\n((int_mul:int->int->int) (a23:int) ((int_mul:int->int->int) (y:int) (z:int))))))))) =\n(int_add:int->int->int)\n((int_pow:int->num->int)\n ((int_add:int->int->int) ((int_mul:int->int->int) (a11:int) (x:int))\n ((int_add:int->int->int) ((int_mul:int->int->int) (a12:int) (y:int))\n ((int_mul:int->int->int) (a13:int) (z:int))))\n2)\n((int_add:int->int->int)\n ((int_mul:int->int->int) (G11:int) ((int_pow:int->num->int) (y:int) 2))\n((int_add:int->int->int)\n ((int_mul:int->int->int) ((int_of_num:num->int)2)\n ((int_mul:int->int->int) (G12:int)\n ((int_mul:int->int->int) (y:int) (z:int))))\n((int_mul:int->int->int) (G22:int) ((int_pow:int->num->int) (z:int) 2))))")
  SUBST1_TAC),6,14,13,12,11,16,18,25,28,48;
                  int_lt (int_of_num 0)
                  (int_mul a11
                  (int_add (int_mul a11 (int_pow x 2))
                  (int_add (int_mul a22 (int_pow y 2))
                  (int_add (int_mul a33 (int_pow z 2))
                  (int_add
                   (int_mul (int_of_num 2) (int_mul a12 (int_mul x y)))
                  (int_add
                   (int_mul (int_of_num 2) (int_mul a13 (int_mul x z)))
                  (int_mul (int_of_num 2) (int_mul a23 (int_mul y z)))))))))
                  ==> int_lt (int_of_num 0)
                      (int_add (int_mul a11 (int_pow x 2))
                      (int_add (int_mul a22 (int_pow y 2))
                      (int_add (int_mul a33 (int_pow z 2))
                      (int_add
                       (int_mul (int_of_num 2)
                       (int_mul a12 (int_mul x y)))
                      (int_add
                       (int_mul (int_of_num 2)
                       (int_mul a13 (int_mul x z)))
                      (int_mul (int_of_num 2)
                      (int_mul a23 (int_mul y z)))))))) [50]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [INT_LT_MUL_EQ]),6,14,13,12,11,16,18,25;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(int_lt:int->int->bool) ((int_of_num:num->int)0)\n((int_mul:int->int->int) (a11:int)\n((int_add:int->int->int)\n ((int_mul:int->int->int) (a11:int) ((int_pow:int->num->int) (x:int) 2))\n((int_add:int->int->int)\n ((int_mul:int->int->int) (a22:int) ((int_pow:int->num->int) (y:int) 2))\n((int_add:int->int->int)\n ((int_mul:int->int->int) (a33:int) ((int_pow:int->num->int) (z:int) 2))\n((int_add:int->int->int)\n ((int_mul:int->int->int) ((int_of_num:num->int)2)\n ((int_mul:int->int->int) (a12:int)\n ((int_mul:int->int->int) (x:int) (y:int))))\n((int_add:int->int->int)\n ((int_mul:int->int->int) ((int_of_num:num->int)2)\n ((int_mul:int->int->int) (a13:int)\n ((int_mul:int->int->int) (x:int) (z:int))))\n((int_mul:int->int->int) ((int_of_num:num->int)2)\n((int_mul:int->int->int) (a23:int) ((int_mul:int->int->int) (y:int) (z:int))))))))))")
  MP_TAC),6,14,13,12,11,16,18,25,49,50;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(int_lt:int->int->bool) ((int_of_num:num->int)0)\n((int_sub:int->int->int) ((int_mul:int->int->int) (G11:int) (G22:int))\n((int_pow:int->num->int) (G12:int) 2))")
  ASSUME_TAC),6,14,13,12,11,16,18,23,24;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "(G22:int) =\n(int_sub:int->int->int) ((int_mul:int->int->int) (a11:int) (a33:int))\n((int_pow:int->num->int) (a13:int) 2)")),6,14,13,12,11,16,17;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "(G12:int) =\n(int_sub:int->int->int) ((int_mul:int->int->int) (a11:int) (a23:int))\n((int_mul:int->int->int) (a12:int) (a13:int))")),6,14,13,12,11,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "(G11:int) =\n(int_sub:int->int->int) ((int_mul:int->int->int) (a11:int) (a22:int))\n((int_pow:int->num->int) (a12:int) 2)")),6,5,4,9,10;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),6,5,4,8;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT GEN_TAC),6,5,4,7;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let ADJ_PREIMAGE = Miz3_inline.prove
 (`!u1 u2 u3 c12 c22 c32 c13 c23 c33 X1 X2 X3:int.
     u1 * (c22 * c33 - c23 * c32) -
     c12 * (u2 * c33 - c23 * u3) +
     c13 * (u2 * c32 - c22 * u3) = &1
     ==> ?y1 y2 y3.
            u1 * y1 + c12 * y2 + c13 * y3 = X1 /\
            u2 * y1 + c22 * y2 + c23 * y3 = X2 /\
            u3 * y1 + c32 * y2 + c33 * y3 = X3`,
  ("@binding:Autoformalization/three_squares.ml:653:4:ADJ_PREIMAGE:0", {miz|!(u1:int) u2 u3 c12 c22 c32 c13 c23 c33 X1 X2 X3. (u1 * (c22 * c33 - c23 * c32) - c12 * (u2 * c33 - c23 * u3) +
c13 * (u2 * c32 - c22 * u3) =
&1
==> (exists y1 y2 y3.
         u1 * y1 + c12 * y2 + c13 * y3 = X1 /\
         u2 * y1 + c22 * y2 + c23 * y3 = X2 /\
         u3 * y1 + c32 * y2 + c33 * y3 = X3))
proof
  let u1 u2 u3 c12 c22 c32 c13 c23 c33 X1 X2 X3 be int;
  assume u1 * (c22 * c33 - c23 * c32) - c12 * (u2 * c33 - c23 * u3) +
  c13 * (u2 * c32 - c22 * u3) =
  &1 [hyp];
  u1 * (c22 * c33 - c23 * c32) - c12 * (u2 * c33 - c23 * u3) +
  c13 * (u2 * c32 - c22 * u3) =
  &1
  ==> u1 *
      ((c22 * c33 - c23 * c32) * X1 +
       (c13 * c32 - c12 * c33) * X2 +
       (c12 * c23 - c13 * c22) * X3) +
      c12 *
      ((c23 * u3 - u2 * c33) * X1 +
       (u1 * c33 - c13 * u3) * X2 +
       (c13 * u2 - u1 * c23) * X3) +
      c13 *
      ((u2 * c32 - u3 * c22) * X1 +
       (u3 * c12 - u1 * c32) * X2 +
       (u1 * c22 - u2 * c12) * X3) =
      X1 /\
      u2 *
      ((c22 * c33 - c23 * c32) * X1 +
       (c13 * c32 - c12 * c33) * X2 +
       (c12 * c23 - c13 * c22) * X3) +
      c22 *
      ((c23 * u3 - u2 * c33) * X1 +
       (u1 * c33 - c13 * u3) * X2 +
       (c13 * u2 - u1 * c23) * X3) +
      c23 *
      ((u2 * c32 - u3 * c22) * X1 +
       (u3 * c12 - u1 * c32) * X2 +
       (u1 * c22 - u2 * c12) * X3) =
      X2 /\
      u3 *
      ((c22 * c33 - c23 * c32) * X1 +
       (c13 * c32 - c12 * c33) * X2 +
       (c12 * c23 - c13 * c22) * X3) +
      c32 *
      ((c23 * u3 - u2 * c33) * X1 +
       (u1 * c33 - c13 * u3) * X2 +
       (c13 * u2 - u1 * c23) * X3) +
      c33 *
      ((u2 * c32 - u3 * c22) * X1 +
       (u3 * c12 - u1 * c32) * X2 +
       (u1 * c22 - u2 * c12) * X3) =
      X3 [sufficient2] by CONV_TAC INT_RING, hyp;
  u1 *
  ((c22 * c33 - c23 * c32) * X1 +
   (c13 * c32 - c12 * c33) * X2 +
   (c12 * c23 - c13 * c22) * X3) +
  c12 *
  ((c23 * u3 - u2 * c33) * X1 +
   (u1 * c33 - c13 * u3) * X2 +
   (c13 * u2 - u1 * c23) * X3) +
  c13 *
  ((u2 * c32 - u3 * c22) * X1 +
   (u3 * c12 - u1 * c32) * X2 +
   (u1 * c22 - u2 * c12) * X3) =
  X1 /\
  u2 *
  ((c22 * c33 - c23 * c32) * X1 +
   (c13 * c32 - c12 * c33) * X2 +
   (c12 * c23 - c13 * c22) * X3) +
  c22 *
  ((c23 * u3 - u2 * c33) * X1 +
   (u1 * c33 - c13 * u3) * X2 +
   (c13 * u2 - u1 * c23) * X3) +
  c23 *
  ((u2 * c32 - u3 * c22) * X1 +
   (u3 * c12 - u1 * c32) * X2 +
   (u1 * c22 - u2 * c12) * X3) =
  X2 /\
  u3 *
  ((c22 * c33 - c23 * c32) * X1 +
   (c13 * c32 - c12 * c33) * X2 +
   (c12 * c23 - c13 * c22) * X3) +
  c32 *
  ((c23 * u3 - u2 * c33) * X1 +
   (u1 * c33 - c13 * u3) * X2 +
   (c13 * u2 - u1 * c23) * X3) +
  c33 *
  ((u2 * c32 - u3 * c22) * X1 +
   (u3 * c12 - u1 * c32) * X2 +
   (u1 * c22 - u2 * c12) * X3) =
  X3 [sufficient] by MP_TAC
    (ASSUME
       `(int_add:int->int->int)
  ((int_sub:int->int->int)
   ((int_mul:int->int->int) (u1:int)
   ((int_sub:int->int->int) ((int_mul:int->int->int) (c22:int) (c33:int))
   ((int_mul:int->int->int) (c23:int) (c32:int))))
  ((int_mul:int->int->int) (c12:int)
  ((int_sub:int->int->int) ((int_mul:int->int->int) (u2:int) (c33:int))
  ((int_mul:int->int->int) (c23:int) (u3:int)))))
  ((int_mul:int->int->int) (c13:int)
  ((int_sub:int->int->int) ((int_mul:int->int->int) (u2:int) (c32:int))
  ((int_mul:int->int->int) (c22:int) (u3:int)))) =
  (int_of_num:num->int)1`), hyp, sufficient2;
qed by MAP_EVERY EXISTS_TAC
  [`(int_add:int->int->int)
((int_mul:int->int->int)
 ((int_sub:int->int->int) ((int_mul:int->int->int) (c22:int) (c33:int))
 ((int_mul:int->int->int) (c23:int) (c32:int)))
(X1:int))
((int_add:int->int->int)
 ((int_mul:int->int->int)
  ((int_sub:int->int->int) ((int_mul:int->int->int) (c13:int) (c32:int))
  ((int_mul:int->int->int) (c12:int) (c33:int)))
 (X2:int))
((int_mul:int->int->int)
 ((int_sub:int->int->int) ((int_mul:int->int->int) (c12:int) (c23:int))
 ((int_mul:int->int->int) (c13:int) (c22:int)))
(X3:int)))`;
  `(int_add:int->int->int)
((int_mul:int->int->int)
 ((int_sub:int->int->int) ((int_mul:int->int->int) (c23:int) (u3:int))
 ((int_mul:int->int->int) (u2:int) (c33:int)))
(X1:int))
((int_add:int->int->int)
 ((int_mul:int->int->int)
  ((int_sub:int->int->int) ((int_mul:int->int->int) (u1:int) (c33:int))
  ((int_mul:int->int->int) (c13:int) (u3:int)))
 (X2:int))
((int_mul:int->int->int)
 ((int_sub:int->int->int) ((int_mul:int->int->int) (c13:int) (u2:int))
 ((int_mul:int->int->int) (u1:int) (c23:int)))
(X3:int)))`;
  `(int_add:int->int->int)
((int_mul:int->int->int)
 ((int_sub:int->int->int) ((int_mul:int->int->int) (u2:int) (c32:int))
 ((int_mul:int->int->int) (u3:int) (c22:int)))
(X1:int))
((int_add:int->int->int)
 ((int_mul:int->int->int)
  ((int_sub:int->int->int) ((int_mul:int->int->int) (u3:int) (c12:int))
  ((int_mul:int->int->int) (u1:int) (c32:int)))
 (X2:int))
((int_mul:int->int->int)
 ((int_sub:int->int->int) ((int_mul:int->int->int) (u1:int) (c22:int))
 ((int_mul:int->int->int) (u2:int) (c12:int)))
(X3:int)))`], hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The Hermite reduction packaged: a positive-definite ternary form of       *)
(* discriminant 1 whose leading coefficient b11 is the MINIMAL value it      *)
(* represents must have b11 = 1 (Nathanson Lemma 1.6 + Theorem 1.3, the a11  *)
(* = 1 conclusion). Completing the square gives a binary form G of           *)
(* discriminant b11; the short vector from BINARY_HERMITE plus minimality    *)
(* (with a balanced first coordinate, HERMITE_LOWER) bound 27 b11^3 <= 64,   *)
(* so b11 = 1.                                                               *)
(* ------------------------------------------------------------------------- *)

let HERMITE_A1 = Miz3_inline.prove
  (`!b11 b12 b13 b22 b23 b33:int.
     &0 < b11 /\
     b11 * (b22 * b33 - b23 pow 2) - b12 * (b12 * b33 - b13 * b23) +
       b13 * (b12 * b23 - b13 * b22) = &1 /\
     &0 < b11 * b22 - b12 pow 2 /\
     (!x y z. ~(x = &0 /\ y = &0 /\ z = &0)
              ==> b11 <= b11 * x pow 2 + b22 * y pow 2 + b33 * z pow 2 +
                         &2 * b12 * x * y + &2 * b13 * x * z +
                         &2 * b23 * y * z)
     ==> b11 = &1`,
  ("@binding:Autoformalization/three_squares.ml:682:4:HERMITE_A1:0", {miz|!(b11:int) b12 b13 b22 b23 b33. (&0 < b11 /\
b11 * (b22 * b33 - b23 pow 2) - b12 * (b12 * b33 - b13 * b23) +
b13 * (b12 * b23 - b13 * b22) =
&1 /\
&0 < b11 * b22 - b12 pow 2 /\
(forall x y z.
     ~(x = &0 /\ y = &0 /\ z = &0)
     ==> b11 <=
         b11 * x pow 2 +
         b22 * y pow 2 +
         b33 * z pow 2 +
         &2 * b12 * x * y +
         &2 * b13 * x * z +
         &2 * b23 * y * z)
==> b11 = &1)
proof
  let b11 b12 b13 b22 b23 b33 be int;
  assume &0 < b11 /\
  b11 * (b22 * b33 - b23 pow 2) - b12 * (b12 * b33 - b13 * b23) +
  b13 * (b12 * b23 - b13 * b22) =
  &1 /\
  &0 < b11 * b22 - b12 pow 2 /\
  (forall x y z.
       ~(x = &0 /\ y = &0 /\ z = &0)
       ==> b11 <=
           b11 * x pow 2 +
           b22 * y pow 2 +
           b33 * z pow 2 +
           &2 * b12 * x * y +
           &2 * b13 * x * z +
           &2 * b23 * y * z) [hyp];
  &0 < b11 [part] by MESON_TAC, hyp;
  b11 * (b22 * b33 - b23 pow 2) - b12 * (b12 * b33 - b13 * b23) +
  b13 * (b12 * b23 - b13 * b22) =
  &1 [part2] by MESON_TAC, hyp;
  &0 < b11 * b22 - b12 pow 2 [part3] by MESON_TAC, hyp;
  forall x y z.
      ~(x = &0 /\ y = &0 /\ z = &0)
      ==> b11 <=
          b11 * x pow 2 +
          b22 * y pow 2 +
          b33 * z pow 2 +
          &2 * b12 * x * y +
          &2 * b13 * x * z +
          &2 * b23 * y * z [part4] by MESON_TAC, hyp;
  set G11 = b11 * b22 - b12 pow 2 [definition];
  b11 * b22 - b12 pow 2 = G11 [fold] by SYM, definition;
  &0 < G11 [given] by SUBS, fold, part3;
  set G12 = b11 * b23 - b12 * b13 [definition2];
  b11 * b23 - b12 * b13 = G12 [fold2] by SYM, definition2;
  set G22 = b11 * b33 - b13 pow 2 [definition3];
  b11 * b33 - b13 pow 2 = G22 [fold3] by SYM, definition3;
  G11 * G22 - G12 pow 2 = b11 [fact]
  proof
    b11 * (b22 * b33 - b23 pow 2) - b12 * (b12 * b33 - b13 * b23) +
    b13 * (b12 * b23 - b13 * b22) =
    &1
    ==> b11 *
        (b11 * (b22 * b33 - b23 pow 2) - b12 * (b12 * b33 - b23 * b13) +
         b13 * (b12 * b23 - b22 * b13)) =
        b11 [sufficient30] by CONV_TAC INT_RING, part, part2, given, part4, fold, fold2, fold3;
    b11 *
    (b11 * (b22 * b33 - b23 pow 2) - b12 * (b12 * b33 - b23 * b13) +
     b13 * (b12 * b23 - b22 * b13)) =
    b11 [sufficient29] by MP_TAC
      (ASSUME
         `(int_add:int->int->int)
    ((int_sub:int->int->int)
     ((int_mul:int->int->int) (b11:int)
     ((int_sub:int->int->int) ((int_mul:int->int->int) (b22:int) (b33:int))
     ((int_pow:int->num->int) (b23:int) 2)))
    ((int_mul:int->int->int) (b12:int)
    ((int_sub:int->int->int) ((int_mul:int->int->int) (b12:int) (b33:int))
    ((int_mul:int->int->int) (b13:int) (b23:int)))))
    ((int_mul:int->int->int) (b13:int)
    ((int_sub:int->int->int) ((int_mul:int->int->int) (b12:int) (b23:int))
    ((int_mul:int->int->int) (b13:int) (b22:int)))) =
    (int_of_num:num->int)1`), part, part2, given, part4, fold, fold2, fold3, sufficient30;
    (b11 * b22 - b12 pow 2) * (b11 * b33 - b13 pow 2) -
    (b11 * b23 - b12 * b13) pow 2 =
    b11 [sufficient28] by REWRITE_TAC [DISC_G], sufficient29;
  qed by MAP_EVERY EXPAND_TAC ["G11"; "G12"; "G22"], part, part2, given, part4, fold, fold2, fold3, sufficient28;
  now [sufficient7]
    let s t be int;
    assume ~(s = &0 /\ t = &0) [hyp2];
    assume &3 * (G11 * s pow 2 + &2 * G12 * s * t + G22 * t pow 2) pow 2 <=
    &4 * b11 [hyp3];
    thus b11 = &1
    proof
      set Gst = G11 * s pow 2 + &2 * G12 * s * t + G22 * t pow 2 [definition4];
      G11 * s pow 2 + &2 * G12 * s * t + G22 * t pow 2 = Gst [fold4] by SYM, definition4;
      &3 * Gst pow 2 <= &4 * b11 [given3] by SUBS, fold4, hyp3;
      (exists b. abs ((b12 * s + b13 * t) - b11 * b) * &2 <= b11)
      ==> b11 = &1 [sufficient9]
      proof
        assume exists b. abs ((b12 * s + b13 * t) - b11 * b) * &2 <= b11 [given4];
        consider bb such that abs ((b12 * s + b13 * t) - b11 * bb) * &2 <= b11 [given_fact] by MESON_TAC, given4;
        set x1 = --bb [definition5];
        --bb = x1 [fold5] by SYM, definition5;
        &4 * (b11 * x1 + b12 * s + b13 * t) pow 2 <= b11 pow 2 [fact2]
        proof
          &4 * ((b12 * s + b13 * t) - b11 * bb) pow 2 <= b11 pow 2
          ==> &4 * (b11 * --bb + b12 * s + b13 * t) pow 2 <= b11 pow 2 [sufficient27] by REWRITE_TAC
            [INT_ARITH
               `(int_add:int->int->int)
          ((int_mul:int->int->int) (b11:int) ((int_neg:int->int) (bb:int)))
          ((int_add:int->int->int) ((int_mul:int->int->int) (b12:int) (s:int))
          ((int_mul:int->int->int) (b13:int) (t:int))) =
          (int_sub:int->int->int)
          ((int_add:int->int->int) ((int_mul:int->int->int) (b12:int) (s:int))
          ((int_mul:int->int->int) (b13:int) (t:int)))
          ((int_mul:int->int->int) (b11:int) (bb:int))`];
          &4 * ((b12 * s + b13 * t) - b11 * bb) pow 2 <= b11 pow 2
          ==> &4 * (b11 * x1 + b12 * s + b13 * t) pow 2 <= b11 pow 2 [sufficient26] by EXPAND_TAC "x1", part, part2, given, part4, fold, fold2, fold3, fact, hyp2, given3, fold4, given_fact, fold5, sufficient27;
        qed by MP_TAC
          (MATCH_MP SQ_BOUND
             (ASSUME
                `(int_le:int->int->bool)
        ((int_mul:int->int->int)
         ((int_abs:int->int)
         ((int_sub:int->int->int)
          ((int_add:int->int->int) ((int_mul:int->int->int) (b12:int) (s:int))
          ((int_mul:int->int->int) (b13:int) (t:int)))
         ((int_mul:int->int->int) (b11:int) (bb:int))))
        ((int_of_num:num->int)2))
        (b11:int)`)), part, part2, given, part4, fold, fold2, fold3, fact, hyp2, given3, fold4, given_fact, fold5, sufficient26;
        &3 * b11 pow 2 <= &4 * Gst [fact3]
        proof
          b11 <=
          b11 * x1 pow 2 +
          b22 * s pow 2 +
          b33 * t pow 2 +
          &2 * b12 * x1 * s +
          &2 * b13 * x1 * t +
          &2 * b23 * s * t /\
          b11 *
          (b11 * x1 pow 2 +
           b22 * s pow 2 +
           b33 * t pow 2 +
           &2 * b12 * x1 * s +
           &2 * b13 * x1 * t +
           &2 * b23 * s * t) =
          (b11 * x1 + b12 * s + b13 * t) pow 2 + Gst [sufficient22]
          proof
            thus b11 <=
            b11 * x1 pow 2 +
            b22 * s pow 2 +
            b33 * t pow 2 +
            &2 * b12 * x1 * s +
            &2 * b13 * x1 * t +
            &2 * b23 * s * t by FIRST_X_ASSUM
              (fun th ->
                 then_
                   (thenl_
                      (then_
                         (MP_TAC
                            (SPECL
                               [`x1:int`;
                               `s:int`;
                               `t:int`] th)) ANTS_TAC)
                      [then_
                         (UNDISCH_TAC
                            `~((s:int) = (int_of_num:num->int)0 /\ (t:int) = (int_of_num:num->int)0)`)
                         (MESON_TAC []);
                      ALL_TAC])
                   (DISCH_THEN (fun th2 -> orelse_ (ACCEPT_TAC th2) (MP_TAC th2)))), part, part2, given, part4, fold, fold2, fold3, fact, hyp2, given3, fold4, given_fact, fold5, fact2;
            thus b11 *
            (b11 * x1 pow 2 +
             b22 * s pow 2 +
             b33 * t pow 2 +
             &2 * b12 * x1 * s +
             &2 * b13 * x1 * t +
             &2 * b23 * s * t) =
            (b11 * x1 + b12 * s + b13 * t) pow 2 + Gst
            proof
              b11 * b33 - b13 pow 2 = G22
              ==> b11 * b23 - b12 * b13 = G12
              ==> b11 * b22 - b12 pow 2 = G11
              ==> b11 *
                  (b11 * x1 pow 2 +
                   b22 * s pow 2 +
                   b33 * t pow 2 +
                   &2 * b12 * x1 * s +
                   &2 * b13 * x1 * t +
                   &2 * b23 * s * t) =
                  (b11 * x1 + b12 * s + b13 * t) pow 2 +
                  (b11 * b22 - b12 pow 2) * s pow 2 +
                  &2 * (b11 * b23 - b12 * b13) * s * t +
                  (b11 * b33 - b13 pow 2) * t pow 2
              ==> b11 *
                  (b11 * x1 pow 2 +
                   b22 * s pow 2 +
                   b33 * t pow 2 +
                   &2 * b12 * x1 * s +
                   &2 * b13 * x1 * t +
                   &2 * b23 * s * t) =
                  (b11 * x1 + b12 * s + b13 * t) pow 2 +
                  G11 * s pow 2 +
                  &2 * G12 * s * t +
                  G22 * t pow 2 [sufficient25] by CONV_TAC INT_RING, part, part2, given, part4, fact, hyp2, given3, fold4, given_fact, fold5, fact2;
              b11 *
              (b11 * x1 pow 2 +
               b22 * s pow 2 +
               b33 * t pow 2 +
               &2 * b12 * x1 * s +
               &2 * b13 * x1 * t +
               &2 * b23 * s * t) =
              (b11 * x1 + b12 * s + b13 * t) pow 2 +
              (b11 * b22 - b12 pow 2) * s pow 2 +
              &2 * (b11 * b23 - b12 * b13) * s * t +
              (b11 * b33 - b13 pow 2) * t pow 2
              ==> b11 *
                  (b11 * x1 pow 2 +
                   b22 * s pow 2 +
                   b33 * t pow 2 +
                   &2 * b12 * x1 * s +
                   &2 * b13 * x1 * t +
                   &2 * b23 * s * t) =
                  (b11 * x1 + b12 * s + b13 * t) pow 2 +
                  G11 * s pow 2 +
                  &2 * G12 * s * t +
                  G22 * t pow 2 [sufficient24] by MAP_EVERY (fun e -> UNDISCH_TAC e)
                [`(int_sub:int->int->int) ((int_mul:int->int->int) (b11:int) (b22:int))
              ((int_pow:int->num->int) (b12:int) 2) =
              (G11:int)`;
                `(int_sub:int->int->int) ((int_mul:int->int->int) (b11:int) (b23:int))
              ((int_mul:int->int->int) (b12:int) (b13:int)) =
              (G12:int)`;
                `(int_sub:int->int->int) ((int_mul:int->int->int) (b11:int) (b33:int))
              ((int_pow:int->num->int) (b13:int) 2) =
              (G22:int)`], part, part2, given, part4, fold, fold2, fold3, fact, hyp2, given3, fold4, given_fact, fold5, fact2, sufficient25;
              b11 *
              (b11 * x1 pow 2 +
               b22 * s pow 2 +
               b33 * t pow 2 +
               &2 * b12 * x1 * s +
               &2 * b13 * x1 * t +
               &2 * b23 * s * t) =
              (b11 * x1 + b12 * s + b13 * t) pow 2 +
              G11 * s pow 2 +
              &2 * G12 * s * t +
              G22 * t pow 2 [sufficient23] by MP_TAC
                (SPECL
                   [`b11:int`;
                   `b12:int`;
                   `b13:int`;
                   `b22:int`;
                   `b23:int`;
                   `b33:int`;
                   `x1:int`;
                   `s:int`;
                   `t:int`] TERNARY_COMPLETE), part, part2, given, part4, fold, fold2, fold3, fact, hyp2, given3, fold4, given_fact, fold5, fact2, sufficient24;
            qed by EXPAND_TAC "Gst", part, part2, given, part4, fold, fold2, fold3, fact, hyp2, given3, fold4, given_fact, fold5, fact2, sufficient23;
          end;
          &0 < b11 /\
          b11 <=
          b11 * x1 pow 2 +
          b22 * s pow 2 +
          b33 * t pow 2 +
          &2 * b12 * x1 * s +
          &2 * b13 * x1 * t +
          &2 * b23 * s * t /\
          &4 * (b11 * x1 + b12 * s + b13 * t) pow 2 <= b11 pow 2 /\
          b11 *
          (b11 * x1 pow 2 +
           b22 * s pow 2 +
           b33 * t pow 2 +
           &2 * b12 * x1 * s +
           &2 * b13 * x1 * t +
           &2 * b23 * s * t) =
          (b11 * x1 + b12 * s + b13 * t) pow 2 + Gst [sufficient21] by ASM_REWRITE_TAC [], part, part2, given, part4, fold, fold2, fold3, fact, hyp2, given3, fold4, given_fact, fold5, fact2, sufficient22;
          exists x1 s t.
              &0 < b11 /\
              b11 <=
              b11 * x1 pow 2 +
              b22 * s pow 2 +
              b33 * t pow 2 +
              &2 * b12 * x1 * s +
              &2 * b13 * x1 * t +
              &2 * b23 * s * t /\
              &4 * (b11 * x1 + b12 * s + b13 * t) pow 2 <= b11 pow 2 /\
              b11 *
              (b11 * x1 pow 2 +
               b22 * s pow 2 +
               b33 * t pow 2 +
               &2 * b12 * x1 * s +
               &2 * b13 * x1 * t +
               &2 * b23 * s * t) =
              (b11 * x1 + b12 * s + b13 * t) pow 2 + Gst [sufficient20] by MAP_EVERY EXISTS_TAC
            [`x1:int`; `s:int`; `t:int`], part, part2, given, part4, fold, fold2, fold3, fact, hyp2, given3, fold4, given_fact, fold5, fact2, sufficient21;
          exists a12 a13 a22 a23 a33 x1 s t.
              &0 < b11 /\
              b11 <=
              b11 * x1 pow 2 +
              a22 * s pow 2 +
              a33 * t pow 2 +
              &2 * a12 * x1 * s +
              &2 * a13 * x1 * t +
              &2 * a23 * s * t /\
              &4 * (b11 * x1 + a12 * s + a13 * t) pow 2 <= b11 pow 2 /\
              b11 *
              (b11 * x1 pow 2 +
               a22 * s pow 2 +
               a33 * t pow 2 +
               &2 * a12 * x1 * s +
               &2 * a13 * x1 * t +
               &2 * a23 * s * t) =
              (b11 * x1 + a12 * s + a13 * t) pow 2 + Gst [sufficient19] by MAP_EVERY EXISTS_TAC
            [`b12:int`;
            `b13:int`;
            `b22:int`;
            `b23:int`;
            `b33:int`], part, part2, given, part4, fold, fold2, fold3, fact, hyp2, given3, fold4, given_fact, fold5, fact2, sufficient20;
        qed by MATCH_MP_TAC HERMITE_LOWER, sufficient19;
        &0 < Gst [fact4]
        proof
          &0 < G11 /\ &0 < G11 * G22 - G12 pow 2 [first] by ASM_REWRITE_TAC [], part, part2, given, part4, fold, fold2, fold3, fact, hyp2, given3, fold4, given_fact, fold5, fact2, fact3;
          (forall x y.
               ~(x = &0 /\ y = &0)
               ==> &0 < G11 * x pow 2 + &2 * G12 * x * y + G22 * y pow 2)
          ==> &0 < G11 * s pow 2 + &2 * G12 * s * t + G22 * t pow 2 [second]
          proof
            &0 < G11 * s pow 2 + &2 * G12 * s * t + G22 * t pow 2
            ==> &0 < G11 * s pow 2 + &2 * G12 * s * t + G22 * t pow 2 [second2] by REWRITE_TAC [];
            (~(s = &0 /\ t = &0)
             ==> &0 < G11 * s pow 2 + &2 * G12 * s * t + G22 * t pow 2)
            ==> &0 < G11 * s pow 2 + &2 * G12 * s * t + G22 * t pow 2 [sufficient18] by ANTS_TAC, part, part2, given, part4, fold, fold2, fold3, fact, hyp2, given3, fold4, given_fact, fold5, fact2, fact3, hyp2, second2;
          qed by DISCH_THEN ((o) MP_TAC (SPECL [`s:int`; `t:int`])), part, part2, given, part4, fold, fold2, fold3, fact, hyp2, given3, fold4, given_fact, fold5, fact2, fact3, sufficient18;
          (&0 < G11 /\ &0 < G11 * G22 - G12 pow 2
           ==> (forall x y.
                    ~(x = &0 /\ y = &0)
                    ==> &0 < G11 * x pow 2 + &2 * G12 * x * y + G22 * y pow 2))
          ==> &0 < G11 * s pow 2 + &2 * G12 * s * t + G22 * t pow 2 [sufficient17] by ANTS_TAC, part, part2, given, part4, fold, fold2, fold3, fact, hyp2, given3, fold4, given_fact, fold5, fact2, fact3, first, second;
          &0 < G11 * s pow 2 + &2 * G12 * s * t + G22 * t pow 2 [sufficient16] by MP_TAC
            (SPECL [`G11:int`; `G12:int`; `G22:int`]
               POSDEF_BINARY_CRITERION), part, part2, given, part4, fold, fold2, fold3, fact, hyp2, given3, fold4, given_fact, fold5, fact2, fact3, sufficient17;
        qed by EXPAND_TAC "Gst", part, part2, given, part4, fold, fold2, fold3, fact, hyp2, given3, fold4, given_fact, fold5, fact2, fact3, sufficient16;
        &27 * b11 pow 3 <= &64 ==> b11 = &1 [sufficient11]
        proof
          assume &27 * b11 pow 3 <= &64 [hyp4];
          ~(&2 <= b11) [fact5]
          proof
            now [sufficient12]
              assume &2 <= b11 [hyp5];
              thus false
              proof
                &27 * b11 pow 3 <= &64 ==> ~(&8 <= b11 pow 3) [sufficient15] by INT_ARITH_TAC, part, part2, given, part4, fold, fold2, fold3, fact, hyp2, given3, fold4, given_fact, fold5, fact2, fact3, fact4, hyp5;
                ~(&8 <= b11 pow 3) [sufficient14] by MATCH_MP_TAC, sufficient15, hyp4;
                (&2 <= b11 ==> &8 <= b11 pow 3) ==> false [sufficient13] by ASM_REWRITE_TAC [], part, part2, given, part4, fold, fold2, fold3, fact, hyp2, given3, fold4, given_fact, fold5, fact2, fact3, fact4, hyp4, hyp5, sufficient14;
              qed by MP_TAC (SPEC `b11:int` CUBE_GE_8), part, part2, given, part4, fold, fold2, fold3, fact, hyp2, given3, fold4, given_fact, fold5, fact2, fact3, fact4, hyp4, hyp5, sufficient13;
            end;
          qed by DISCH_TAC, part, part2, given, part4, fold, fold2, fold3, fact, hyp2, given3, fold4, given_fact, fold5, fact2, fact3, fact4, hyp4, sufficient12;
        qed by ASM_INT_ARITH_TAC, part, part2, given, part4, fold, fold2, fold3, fact, hyp2, given3, fold4, given_fact, fold5, fact2, fact3, fact4, hyp4, fact5;
        (&0 < b11 /\
         &0 < Gst /\
         &3 * b11 pow 2 <= &4 * Gst /\
         &3 * Gst pow 2 <= &4 * b11
         ==> &27 * b11 pow 3 <= &64)
        ==> b11 = &1 [sufficient10] by ASM_REWRITE_TAC [], part, part2, given, part4, fold, fold2, fold3, fact, hyp2, given3, fold4, given_fact, fold5, fact2, fact3, fact4, sufficient11;
      qed by MP_TAC (SPECL [`b11:int`; `Gst:int`] HERMITE_CUBE), part, part2, given, part4, fold, fold2, fold3, fact, hyp2, given3, fold4, given_fact, fold5, fact2, fact3, fact4, sufficient10;
      (&0 < b11
       ==> (exists b. abs ((b12 * s + b13 * t) - b11 * b) * &2 <= b11))
      ==> b11 = &1 [sufficient8] by ASM_REWRITE_TAC [], part, part2, given, part4, fold, fold2, fold3, fact, hyp2, given3, fold4, sufficient9;
    qed by MP_TAC
      (SPECL
         [`(int_add:int->int->int) ((int_mul:int->int->int) (b12:int) (s:int))
    ((int_mul:int->int->int) (b13:int) (t:int))`;
         `b11:int`] INT_BALANCED_REM), part, part2, given, part4, fold, fold2, fold3, fact, hyp2, given3, fold4, sufficient8;
  end;
  (exists x y.
       ~(x = &0 /\ y = &0) /\
       &3 * (G11 * x pow 2 + &2 * G12 * x * y + G22 * y pow 2) pow 2 <=
       &4 * b11)
  ==> b11 = &1 [sufficient6] by DISCH_THEN
    (X_CHOOSE_THEN `s:int`
       (X_CHOOSE_THEN `t:int` STRIP_ASSUME_TAC)), part, part2, given, part4, fold, fold2, fold3, fact, sufficient7;
  (G11 * G22 - G12 pow 2 = b11
   ==> (exists x y.
            ~(x = &0 /\ y = &0) /\
            &3 * (G11 * x pow 2 + &2 * G12 * x * y + G22 * y pow 2) pow 2 <=
            &4 * b11))
  ==> b11 = &1 [sufficient5] by ASM_REWRITE_TAC [], part, part2, given, part4, fold, fold2, fold3, fact, sufficient6;
  (forall A12 A22.
       G11 * A22 - A12 pow 2 = b11
       ==> (exists x y.
                ~(x = &0 /\ y = &0) /\
                &3 *
                (G11 * x pow 2 + &2 * A12 * x * y + A22 * y pow 2) pow 2 <=
                &4 * b11))
  ==> b11 = &1 [sufficient4] by DISCH_THEN ((o) MP_TAC (SPECL [`G12:int`; `G22:int`])), part, part2, given, part4, fold, fold2, fold3, fact, sufficient5;
  (&0 < G11
   ==> (forall A12 A22.
            G11 * A22 - A12 pow 2 = b11
            ==> (exists x y.
                     ~(x = &0 /\ y = &0) /\
                     &3 *
                     (G11 * x pow 2 + &2 * A12 * x * y + A22 * y pow 2) pow
                     2 <=
                     &4 * b11)))
  ==> b11 = &1 [sufficient3] by ASM_REWRITE_TAC [], part, part2, given, part4, fold, fold2, fold3, fact, sufficient4;
  (forall A11.
       &0 < A11
       ==> (forall A12 A22.
                A11 * A22 - A12 pow 2 = b11
                ==> (exists x y.
                         ~(x = &0 /\ y = &0) /\
                         &3 *
                         (A11 * x pow 2 +
                          &2 * A12 * x * y +
                          A22 * y pow 2) pow
                         2 <=
                         &4 * b11)))
  ==> b11 = &1 [sufficient2] by DISCH_THEN ((o) MP_TAC (SPEC `G11:int`)), part, part2, given, part4, fold, fold2, fold3, fact, sufficient3;
  (&0 < b11
   ==> (forall A11.
            &0 < A11
            ==> (forall A12 A22.
                     A11 * A22 - A12 pow 2 = b11
                     ==> (exists x y.
                              ~(x = &0 /\ y = &0) /\
                              &3 *
                              (A11 * x pow 2 +
                               &2 * A12 * x * y +
                               A22 * y pow 2) pow
                              2 <=
                              &4 * b11))))
  ==> b11 = &1 [sufficient] by ASM_REWRITE_TAC [], part, part2, given, part4, fold, fold2, fold3, fact, sufficient2;
qed by MP_TAC (SPEC `b11:int` BINARY_HERMITE), part, part2, given, part4, fold, fold2, fold3, fact, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Minimality transfers through the conjugation: if A's minimal value is     *)
(* attained at the primitive vector v, and the matrix U (columns v, c2, c3)  *)
(* has determinant 1, then the conjugated form B, with entries the b_ij      *)
(* below and satisfying B(p) = A(U p), attains the same minimal value.       *)
(* Injectivity of U ensures that a nonzero p maps to a nonzero point where   *)
(* A's minimality applies.                                                   *)
(* ------------------------------------------------------------------------- *)

let CONJ_MIN = Miz3_inline.prove
 (`!a11 a12 a13 a22 a23 a33 v1 v2 v3 c12 c13 c22 c23 c32 c33
     b11 b12 b13 b22 b23 b33:int.
     (!x y z. ~(x = &0 /\ y = &0 /\ z = &0)
              ==> a11 * v1 pow 2 + a22 * v2 pow 2 + a33 * v3 pow 2 +
                  &2 * a12 * v1 * v2 + &2 * a13 * v1 * v3 +
                  &2 * a23 * v2 * v3
                  <= a11 * x pow 2 + a22 * y pow 2 + a33 * z pow 2 +
                     &2 * a12 * x * y + &2 * a13 * x * z + &2 * a23 * y * z) /\
     v1 * (c22 * c33 - c23 * c32) -
     c12 * (v2 * c33 - c23 * v3) +
     c13 * (v2 * c32 - c22 * v3) = &1 /\
     b11 = a11 * v1 pow 2 + &2 * a12 * v1 * v2 + &2 * a13 * v1 * v3 +
            a22 * v2 pow 2 + &2 * a23 * v2 * v3 + a33 * v3 pow 2 /\
     b22 = a11 * c12 pow 2 + &2 * a12 * c12 * c22 + &2 * a13 * c12 * c32 +
            a22 * c22 pow 2 + &2 * a23 * c22 * c32 + a33 * c32 pow 2 /\
     b33 = a11 * c13 pow 2 + &2 * a12 * c13 * c23 + &2 * a13 * c13 * c33 +
            a22 * c23 pow 2 + &2 * a23 * c23 * c33 + a33 * c33 pow 2 /\
     b12 = a11 * v1 * c12 + a12 * (v1 * c22 + v2 * c12) +
            a13 * (v1 * c32 + v3 * c12) +
            a22 * v2 * c22 + a23 * (v2 * c32 + v3 * c22) + a33 * v3 * c32 /\
     b13 = a11 * v1 * c13 + a12 * (v1 * c23 + v2 * c13) +
            a13 * (v1 * c33 + v3 * c13) +
            a22 * v2 * c23 + a23 * (v2 * c33 + v3 * c23) + a33 * v3 * c33 /\
     b23 = a11 * c12 * c13 + a12 * (c12 * c23 + c22 * c13) +
            a13 * (c12 * c33 + c32 * c13) +
            a22 * c22 * c23 + a23 * (c22 * c33 + c32 * c23) + a33 * c32 * c33
     ==> !x y z. ~(x = &0 /\ y = &0 /\ z = &0)
                 ==> b11 <= b11 * x pow 2 + b22 * y pow 2 + b33 * z pow 2 +
                            &2 * b12 * x * y + &2 * b13 * x * z +
                            &2 * b23 * y * z`,
  ("@binding:Autoformalization/three_squares.ml:769:4:CONJ_MIN:0", {miz|!a11 a12 a13 a22 a23 a33 v1 v2 v3 c12 c13 c22 c23 c32 c33 b11 b12 b13 b22 b23 b33.
    (!x y z.
         ~(x = (int_of_num 0) /\
           y = (int_of_num 0) /\
           z = (int_of_num 0))
         ==> int_le
             (int_add (int_mul a11 (int_pow v1 2))
             (int_add (int_mul a22 (int_pow v2 2))
             (int_add (int_mul a33 (int_pow v3 2))
             (int_add
              (int_mul (int_of_num 2) (int_mul a12 (int_mul v1 v2)))
             (int_add
              (int_mul (int_of_num 2) (int_mul a13 (int_mul v1 v3)))
             (int_mul (int_of_num 2) (int_mul a23 (int_mul v2 v3))))))))
             (int_add (int_mul a11 (int_pow x 2))
             (int_add (int_mul a22 (int_pow y 2))
             (int_add (int_mul a33 (int_pow z 2))
             (int_add
              (int_mul (int_of_num 2) (int_mul a12 (int_mul x y)))
             (int_add
              (int_mul (int_of_num 2) (int_mul a13 (int_mul x z)))
             (int_mul (int_of_num 2) (int_mul a23 (int_mul y z))))))))) /\
    int_add
    (int_sub (int_mul v1 (int_sub (int_mul c22 c33) (int_mul c23 c32)))
    (int_mul c12 (int_sub (int_mul v2 c33) (int_mul c23 v3))))
    (int_mul c13 (int_sub (int_mul v2 c32) (int_mul c22 v3))) =
    (int_of_num 1) /\
    b11 =
    int_add (int_mul a11 (int_pow v1 2))
    (int_add (int_mul (int_of_num 2) (int_mul a12 (int_mul v1 v2)))
    (int_add (int_mul (int_of_num 2) (int_mul a13 (int_mul v1 v3)))
    (int_add (int_mul a22 (int_pow v2 2))
    (int_add (int_mul (int_of_num 2) (int_mul a23 (int_mul v2 v3)))
    (int_mul a33 (int_pow v3 2)))))) /\
    b22 =
    int_add (int_mul a11 (int_pow c12 2))
    (int_add (int_mul (int_of_num 2) (int_mul a12 (int_mul c12 c22)))
    (int_add (int_mul (int_of_num 2) (int_mul a13 (int_mul c12 c32)))
    (int_add (int_mul a22 (int_pow c22 2))
    (int_add (int_mul (int_of_num 2) (int_mul a23 (int_mul c22 c32)))
    (int_mul a33 (int_pow c32 2)))))) /\
    b33 =
    int_add (int_mul a11 (int_pow c13 2))
    (int_add (int_mul (int_of_num 2) (int_mul a12 (int_mul c13 c23)))
    (int_add (int_mul (int_of_num 2) (int_mul a13 (int_mul c13 c33)))
    (int_add (int_mul a22 (int_pow c23 2))
    (int_add (int_mul (int_of_num 2) (int_mul a23 (int_mul c23 c33)))
    (int_mul a33 (int_pow c33 2)))))) /\
    b12 =
    int_add (int_mul a11 (int_mul v1 c12))
    (int_add (int_mul a12 (int_add (int_mul v1 c22) (int_mul v2 c12)))
    (int_add (int_mul a13 (int_add (int_mul v1 c32) (int_mul v3 c12)))
    (int_add (int_mul a22 (int_mul v2 c22))
    (int_add (int_mul a23 (int_add (int_mul v2 c32) (int_mul v3 c22)))
    (int_mul a33 (int_mul v3 c32)))))) /\
    b13 =
    int_add (int_mul a11 (int_mul v1 c13))
    (int_add (int_mul a12 (int_add (int_mul v1 c23) (int_mul v2 c13)))
    (int_add (int_mul a13 (int_add (int_mul v1 c33) (int_mul v3 c13)))
    (int_add (int_mul a22 (int_mul v2 c23))
    (int_add (int_mul a23 (int_add (int_mul v2 c33) (int_mul v3 c23)))
    (int_mul a33 (int_mul v3 c33)))))) /\
    b23 =
    int_add (int_mul a11 (int_mul c12 c13))
    (int_add
     (int_mul a12 (int_add (int_mul c12 c23) (int_mul c22 c13)))
    (int_add
     (int_mul a13 (int_add (int_mul c12 c33) (int_mul c32 c13)))
    (int_add (int_mul a22 (int_mul c22 c23))
    (int_add
     (int_mul a23 (int_add (int_mul c22 c33) (int_mul c32 c23)))
    (int_mul a33 (int_mul c32 c33))))))
    ==> (!x y z.
             ~(x = (int_of_num 0) /\
               y = (int_of_num 0) /\
               z = (int_of_num 0))
             ==> int_le b11
                 (int_add (int_mul b11 (int_pow x 2))
                 (int_add (int_mul b22 (int_pow y 2))
                 (int_add (int_mul b33 (int_pow z 2))
                 (int_add
                  (int_mul (int_of_num 2) (int_mul b12 (int_mul x y)))
                 (int_add
                  (int_mul (int_of_num 2) (int_mul b13 (int_mul x z)))
                 (int_mul (int_of_num 2) (int_mul b23 (int_mul y z))))))))) [1]
proof
  !v1 v2 v3 a11 a12 a13 c12 c13 a22 a23 c22 c23 a33 c32 c33 b11 b22 b33 b12 b13 b23.
      (!x y z.
           ~(x = (int_of_num 0) /\
             y = (int_of_num 0) /\
             z = (int_of_num 0))
           ==> int_le
               (int_add (int_mul a11 (int_pow v1 2))
               (int_add (int_mul a22 (int_pow v2 2))
               (int_add (int_mul a33 (int_pow v3 2))
               (int_add
                (int_mul (int_of_num 2) (int_mul a12 (int_mul v1 v2)))
               (int_add
                (int_mul (int_of_num 2) (int_mul a13 (int_mul v1 v3)))
               (int_mul (int_of_num 2) (int_mul a23 (int_mul v2 v3))))))))
               (int_add (int_mul a11 (int_pow x 2))
               (int_add (int_mul a22 (int_pow y 2))
               (int_add (int_mul a33 (int_pow z 2))
               (int_add
                (int_mul (int_of_num 2) (int_mul a12 (int_mul x y)))
               (int_add
                (int_mul (int_of_num 2) (int_mul a13 (int_mul x z)))
               (int_mul (int_of_num 2) (int_mul a23 (int_mul y z))))))))) /\
      int_add
      (int_sub
       (int_mul v1 (int_sub (int_mul c22 c33) (int_mul c23 c32)))
      (int_mul c12 (int_sub (int_mul v2 c33) (int_mul c23 v3))))
      (int_mul c13 (int_sub (int_mul v2 c32) (int_mul c22 v3))) =
      (int_of_num 1) /\
      b11 =
      int_add (int_mul a11 (int_pow v1 2))
      (int_add (int_mul (int_of_num 2) (int_mul a12 (int_mul v1 v2)))
      (int_add (int_mul (int_of_num 2) (int_mul a13 (int_mul v1 v3)))
      (int_add (int_mul a22 (int_pow v2 2))
      (int_add (int_mul (int_of_num 2) (int_mul a23 (int_mul v2 v3)))
      (int_mul a33 (int_pow v3 2)))))) /\
      b22 =
      int_add (int_mul a11 (int_pow c12 2))
      (int_add (int_mul (int_of_num 2) (int_mul a12 (int_mul c12 c22)))
      (int_add (int_mul (int_of_num 2) (int_mul a13 (int_mul c12 c32)))
      (int_add (int_mul a22 (int_pow c22 2))
      (int_add (int_mul (int_of_num 2) (int_mul a23 (int_mul c22 c32)))
      (int_mul a33 (int_pow c32 2)))))) /\
      b33 =
      int_add (int_mul a11 (int_pow c13 2))
      (int_add (int_mul (int_of_num 2) (int_mul a12 (int_mul c13 c23)))
      (int_add (int_mul (int_of_num 2) (int_mul a13 (int_mul c13 c33)))
      (int_add (int_mul a22 (int_pow c23 2))
      (int_add (int_mul (int_of_num 2) (int_mul a23 (int_mul c23 c33)))
      (int_mul a33 (int_pow c33 2)))))) /\
      b12 =
      int_add (int_mul a11 (int_mul v1 c12))
      (int_add
       (int_mul a12 (int_add (int_mul v1 c22) (int_mul v2 c12)))
      (int_add
       (int_mul a13 (int_add (int_mul v1 c32) (int_mul v3 c12)))
      (int_add (int_mul a22 (int_mul v2 c22))
      (int_add
       (int_mul a23 (int_add (int_mul v2 c32) (int_mul v3 c22)))
      (int_mul a33 (int_mul v3 c32)))))) /\
      b13 =
      int_add (int_mul a11 (int_mul v1 c13))
      (int_add
       (int_mul a12 (int_add (int_mul v1 c23) (int_mul v2 c13)))
      (int_add
       (int_mul a13 (int_add (int_mul v1 c33) (int_mul v3 c13)))
      (int_add (int_mul a22 (int_mul v2 c23))
      (int_add
       (int_mul a23 (int_add (int_mul v2 c33) (int_mul v3 c23)))
      (int_mul a33 (int_mul v3 c33)))))) /\
      b23 =
      int_add (int_mul a11 (int_mul c12 c13))
      (int_add
       (int_mul a12 (int_add (int_mul c12 c23) (int_mul c22 c13)))
      (int_add
       (int_mul a13 (int_add (int_mul c12 c33) (int_mul c32 c13)))
      (int_add (int_mul a22 (int_mul c22 c23))
      (int_add
       (int_mul a23 (int_add (int_mul c22 c33) (int_mul c32 c23)))
      (int_mul a33 (int_mul c32 c33))))))
      ==> (!x y z.
               ~(x = (int_of_num 0) /\
                 y = (int_of_num 0) /\
                 z = (int_of_num 0))
               ==> int_le b11
                   (int_add (int_mul b11 (int_pow x 2))
                   (int_add (int_mul b22 (int_pow y 2))
                   (int_add (int_mul b33 (int_pow z 2))
                   (int_add
                    (int_mul (int_of_num 2)
                    (int_mul b12 (int_mul x y)))
                   (int_add
                    (int_mul (int_of_num 2)
                    (int_mul b13 (int_mul x z)))
                   (int_mul (int_of_num 2) (int_mul b23 (int_mul y z))))))))) [2]
  proof
    let v1 v2 v3 a11 a12 a13 c12 c13 a22 a23 c22 c23 a33 c32 c33 b11 b22 b33 b12 b13 b23 be int;
    b23 =
    int_add (int_mul a11 (int_mul c12 c13))
    (int_add (int_mul a12 (int_add (int_mul c12 c23) (int_mul c22 c13)))
    (int_add (int_mul a13 (int_add (int_mul c12 c33) (int_mul c32 c13)))
    (int_add (int_mul a22 (int_mul c22 c23))
    (int_add (int_mul a23 (int_add (int_mul c22 c33) (int_mul c32 c23)))
    (int_mul a33 (int_mul c32 c33))))))
    ==> b13 =
    int_add (int_mul a11 (int_mul v1 c13))
    (int_add (int_mul a12 (int_add (int_mul v1 c23) (int_mul v2 c13)))
    (int_add (int_mul a13 (int_add (int_mul v1 c33) (int_mul v3 c13)))
    (int_add (int_mul a22 (int_mul v2 c23))
    (int_add (int_mul a23 (int_add (int_mul v2 c33) (int_mul v3 c23)))
    (int_mul a33 (int_mul v3 c33))))))
    ==> b12 =
    int_add (int_mul a11 (int_mul v1 c12))
    (int_add (int_mul a12 (int_add (int_mul v1 c22) (int_mul v2 c12)))
    (int_add (int_mul a13 (int_add (int_mul v1 c32) (int_mul v3 c12)))
    (int_add (int_mul a22 (int_mul v2 c22))
    (int_add (int_mul a23 (int_add (int_mul v2 c32) (int_mul v3 c22)))
    (int_mul a33 (int_mul v3 c32))))))
    ==> b33 =
    int_add (int_mul a11 (int_pow c13 2))
    (int_add (int_mul (int_of_num 2) (int_mul a12 (int_mul c13 c23)))
    (int_add (int_mul (int_of_num 2) (int_mul a13 (int_mul c13 c33)))
    (int_add (int_mul a22 (int_pow c23 2))
    (int_add (int_mul (int_of_num 2) (int_mul a23 (int_mul c23 c33)))
    (int_mul a33 (int_pow c33 2))))))
    ==> b22 =
    int_add (int_mul a11 (int_pow c12 2))
    (int_add (int_mul (int_of_num 2) (int_mul a12 (int_mul c12 c22)))
    (int_add (int_mul (int_of_num 2) (int_mul a13 (int_mul c12 c32)))
    (int_add (int_mul a22 (int_pow c22 2))
    (int_add (int_mul (int_of_num 2) (int_mul a23 (int_mul c22 c32)))
    (int_mul a33 (int_pow c32 2))))))
    ==> b11 =
    int_add (int_mul a11 (int_pow v1 2))
    (int_add (int_mul (int_of_num 2) (int_mul a12 (int_mul v1 v2)))
    (int_add (int_mul (int_of_num 2) (int_mul a13 (int_mul v1 v3)))
    (int_add (int_mul a22 (int_pow v2 2))
    (int_add (int_mul (int_of_num 2) (int_mul a23 (int_mul v2 v3)))
    (int_mul a33 (int_pow v3 2))))))
    ==> int_add
    (int_sub (int_mul v1 (int_sub (int_mul c22 c33) (int_mul c23 c32)))
    (int_mul c12 (int_sub (int_mul v2 c33) (int_mul c23 v3))))
    (int_mul c13 (int_sub (int_mul v2 c32) (int_mul c22 v3))) =
    (int_of_num 1)
    ==> (!x y z.
    ~(x = (int_of_num 0) /\ y = (int_of_num 0) /\ z = (int_of_num 0))
    ==> int_le
       (int_add (int_mul a11 (int_pow v1 2))
       (int_add (int_mul a22 (int_pow v2 2))
       (int_add (int_mul a33 (int_pow v3 2))
       (int_add (int_mul (int_of_num 2) (int_mul a12 (int_mul v1 v2)))
       (int_add (int_mul (int_of_num 2) (int_mul a13 (int_mul v1 v3)))
       (int_mul (int_of_num 2) (int_mul a23 (int_mul v2 v3))))))))
       (int_add (int_mul a11 (int_pow x 2))
       (int_add (int_mul a22 (int_pow y 2))
       (int_add (int_mul a33 (int_pow z 2))
       (int_add (int_mul (int_of_num 2) (int_mul a12 (int_mul x y)))
       (int_add (int_mul (int_of_num 2) (int_mul a13 (int_mul x z)))
       (int_mul (int_of_num 2) (int_mul a23 (int_mul y z)))))))))
    ==> (!x y z.
    ~(x = (int_of_num 0) /\ y = (int_of_num 0) /\ z = (int_of_num 0))
    ==> int_le b11
       (int_add (int_mul b11 (int_pow x 2))
       (int_add (int_mul b22 (int_pow y 2))
       (int_add (int_mul b33 (int_pow z 2))
       (int_add (int_mul (int_of_num 2) (int_mul b12 (int_mul x y)))
       (int_add (int_mul (int_of_num 2) (int_mul b13 (int_mul x z)))
       (int_mul (int_of_num 2) (int_mul b23 (int_mul y z))))))))) [3]
    proof
      assume b23 =
             int_add (int_mul a11 (int_mul c12 c13))
             (int_add
              (int_mul a12
              (int_add (int_mul c12 c23) (int_mul c22 c13)))
             (int_add
              (int_mul a13
              (int_add (int_mul c12 c33) (int_mul c32 c13)))
             (int_add (int_mul a22 (int_mul c22 c23))
             (int_add
              (int_mul a23
              (int_add (int_mul c22 c33) (int_mul c32 c23)))
             (int_mul a33 (int_mul c32 c33)))))) [4];
      assume b13 =
             int_add (int_mul a11 (int_mul v1 c13))
             (int_add
              (int_mul a12 (int_add (int_mul v1 c23) (int_mul v2 c13)))
             (int_add
              (int_mul a13 (int_add (int_mul v1 c33) (int_mul v3 c13)))
             (int_add (int_mul a22 (int_mul v2 c23))
             (int_add
              (int_mul a23 (int_add (int_mul v2 c33) (int_mul v3 c23)))
             (int_mul a33 (int_mul v3 c33)))))) [5];
      assume b12 =
             int_add (int_mul a11 (int_mul v1 c12))
             (int_add
              (int_mul a12 (int_add (int_mul v1 c22) (int_mul v2 c12)))
             (int_add
              (int_mul a13 (int_add (int_mul v1 c32) (int_mul v3 c12)))
             (int_add (int_mul a22 (int_mul v2 c22))
             (int_add
              (int_mul a23 (int_add (int_mul v2 c32) (int_mul v3 c22)))
             (int_mul a33 (int_mul v3 c32)))))) [6];
      assume b33 =
             int_add (int_mul a11 (int_pow c13 2))
             (int_add
              (int_mul (int_of_num 2) (int_mul a12 (int_mul c13 c23)))
             (int_add
              (int_mul (int_of_num 2) (int_mul a13 (int_mul c13 c33)))
             (int_add (int_mul a22 (int_pow c23 2))
             (int_add
              (int_mul (int_of_num 2) (int_mul a23 (int_mul c23 c33)))
             (int_mul a33 (int_pow c33 2)))))) [7];
      assume b22 =
             int_add (int_mul a11 (int_pow c12 2))
             (int_add
              (int_mul (int_of_num 2) (int_mul a12 (int_mul c12 c22)))
             (int_add
              (int_mul (int_of_num 2) (int_mul a13 (int_mul c12 c32)))
             (int_add (int_mul a22 (int_pow c22 2))
             (int_add
              (int_mul (int_of_num 2) (int_mul a23 (int_mul c22 c32)))
             (int_mul a33 (int_pow c32 2)))))) [8];
      assume b11 =
             int_add (int_mul a11 (int_pow v1 2))
             (int_add
              (int_mul (int_of_num 2) (int_mul a12 (int_mul v1 v2)))
             (int_add
              (int_mul (int_of_num 2) (int_mul a13 (int_mul v1 v3)))
             (int_add (int_mul a22 (int_pow v2 2))
             (int_add
              (int_mul (int_of_num 2) (int_mul a23 (int_mul v2 v3)))
             (int_mul a33 (int_pow v3 2)))))) [9];
      assume int_add
             (int_sub
              (int_mul v1
              (int_sub (int_mul c22 c33) (int_mul c23 c32)))
             (int_mul c12 (int_sub (int_mul v2 c33) (int_mul c23 v3))))
             (int_mul c13 (int_sub (int_mul v2 c32) (int_mul c22 v3))) =
             (int_of_num 1) [10];
      assume !x y z.
                 ~(x = (int_of_num 0) /\
                   y = (int_of_num 0) /\
                   z = (int_of_num 0))
                 ==> int_le
                     (int_add (int_mul a11 (int_pow v1 2))
                     (int_add (int_mul a22 (int_pow v2 2))
                     (int_add (int_mul a33 (int_pow v3 2))
                     (int_add
                      (int_mul (int_of_num 2)
                      (int_mul a12 (int_mul v1 v2)))
                     (int_add
                      (int_mul (int_of_num 2)
                      (int_mul a13 (int_mul v1 v3)))
                     (int_mul (int_of_num 2)
                     (int_mul a23 (int_mul v2 v3))))))))
                     (int_add (int_mul a11 (int_pow x 2))
                     (int_add (int_mul a22 (int_pow y 2))
                     (int_add (int_mul a33 (int_pow z 2))
                     (int_add
                      (int_mul (int_of_num 2)
                      (int_mul a12 (int_mul x y)))
                     (int_add
                      (int_mul (int_of_num 2)
                      (int_mul a13 (int_mul x z)))
                     (int_mul (int_of_num 2)
                     (int_mul a23 (int_mul y z)))))))) [11];
      !x y z.
          ~(x = (int_of_num 0) /\
            y = (int_of_num 0) /\
            z = (int_of_num 0))
          ==> int_le b11
              (int_add (int_mul b11 (int_pow x 2))
              (int_add (int_mul b22 (int_pow y 2))
              (int_add (int_mul b33 (int_pow z 2))
              (int_add
               (int_mul (int_of_num 2) (int_mul b12 (int_mul x y)))
              (int_add
               (int_mul (int_of_num 2) (int_mul b13 (int_mul x z)))
              (int_mul (int_of_num 2) (int_mul b23 (int_mul y z)))))))) [12]
      proof
        let x y z be int;
        assume ~(x = (int_of_num 0) /\
                 y = (int_of_num 0) /\
                 z = (int_of_num 0)) [13];
        int_add (int_mul x v1)
        (int_add (int_mul y c12) (int_mul z c13)) =
        (int_of_num 0) /\
        int_add (int_mul x v2)
        (int_add (int_mul y c22) (int_mul z c23)) =
        (int_of_num 0) /\
        int_add (int_mul x v3)
        (int_add (int_mul y c32) (int_mul z c33)) =
        (int_of_num 0)
        ==> F [14]
        proof
          assume int_add (int_mul x v1)
                 (int_add (int_mul y c12) (int_mul z c13)) =
                 (int_of_num 0) /\
                 int_add (int_mul x v2)
                 (int_add (int_mul y c22) (int_mul z c23)) =
                 (int_of_num 0) /\
                 int_add (int_mul x v3)
                 (int_add (int_mul y c32) (int_mul z c33)) =
                 (int_of_num 0) [15];
          int_add
          (int_sub
           (int_mul v1 (int_sub (int_mul c22 c33) (int_mul c23 c32)))
          (int_mul c12 (int_sub (int_mul v2 c33) (int_mul c23 v3))))
          (int_mul c13 (int_sub (int_mul v2 c32) (int_mul c22 v3))) =
          (int_of_num 1)
          ==> b11 =
              int_add (int_mul a11 (int_pow v1 2))
              (int_add
               (int_mul (int_of_num 2) (int_mul a12 (int_mul v1 v2)))
              (int_add
               (int_mul (int_of_num 2) (int_mul a13 (int_mul v1 v3)))
              (int_add (int_mul a22 (int_pow v2 2))
              (int_add
               (int_mul (int_of_num 2) (int_mul a23 (int_mul v2 v3)))
              (int_mul a33 (int_pow v3 2))))))
          ==> b22 =
              int_add (int_mul a11 (int_pow c12 2))
              (int_add
               (int_mul (int_of_num 2) (int_mul a12 (int_mul c12 c22)))
              (int_add
               (int_mul (int_of_num 2) (int_mul a13 (int_mul c12 c32)))
              (int_add (int_mul a22 (int_pow c22 2))
              (int_add
               (int_mul (int_of_num 2) (int_mul a23 (int_mul c22 c32)))
              (int_mul a33 (int_pow c32 2))))))
          ==> b33 =
              int_add (int_mul a11 (int_pow c13 2))
              (int_add
               (int_mul (int_of_num 2) (int_mul a12 (int_mul c13 c23)))
              (int_add
               (int_mul (int_of_num 2) (int_mul a13 (int_mul c13 c33)))
              (int_add (int_mul a22 (int_pow c23 2))
              (int_add
               (int_mul (int_of_num 2) (int_mul a23 (int_mul c23 c33)))
              (int_mul a33 (int_pow c33 2))))))
          ==> b12 =
              int_add (int_mul a11 (int_mul v1 c12))
              (int_add
               (int_mul a12
               (int_add (int_mul v1 c22) (int_mul v2 c12)))
              (int_add
               (int_mul a13
               (int_add (int_mul v1 c32) (int_mul v3 c12)))
              (int_add (int_mul a22 (int_mul v2 c22))
              (int_add
               (int_mul a23
               (int_add (int_mul v2 c32) (int_mul v3 c22)))
              (int_mul a33 (int_mul v3 c32))))))
          ==> b13 =
              int_add (int_mul a11 (int_mul v1 c13))
              (int_add
               (int_mul a12
               (int_add (int_mul v1 c23) (int_mul v2 c13)))
              (int_add
               (int_mul a13
               (int_add (int_mul v1 c33) (int_mul v3 c13)))
              (int_add (int_mul a22 (int_mul v2 c23))
              (int_add
               (int_mul a23
               (int_add (int_mul v2 c33) (int_mul v3 c23)))
              (int_mul a33 (int_mul v3 c33))))))
          ==> b23 =
              int_add (int_mul a11 (int_mul c12 c13))
              (int_add
               (int_mul a12
               (int_add (int_mul c12 c23) (int_mul c22 c13)))
              (int_add
               (int_mul a13
               (int_add (int_mul c12 c33) (int_mul c32 c13)))
              (int_add (int_mul a22 (int_mul c22 c23))
              (int_add
               (int_mul a23
               (int_add (int_mul c22 c33) (int_mul c32 c23)))
              (int_mul a33 (int_mul c32 c33))))))
          ==> int_add (int_mul x v1)
              (int_add (int_mul y c12) (int_mul z c13)) =
              (int_of_num 0) /\
              int_add (int_mul x v2)
              (int_add (int_mul y c22) (int_mul z c23)) =
              (int_of_num 0) /\
              int_add (int_mul x v3)
              (int_add (int_mul y c32) (int_mul z c33)) =
              (int_of_num 0)
          ==> x = (int_of_num 0) /\
              y = (int_of_num 0) /\
              z = (int_of_num 0) [16] from CONV_TAC INT_RING;
          x = (int_of_num 0) /\
          y = (int_of_num 0) /\
          z = (int_of_num 0) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM_LIST (MAP_EVERY MP_TAC)),10,9,8,7,6,5,4,15,16;
          ~(x = (int_of_num 0) /\
            y = (int_of_num 0) /\
            z = (int_of_num 0))
          ==> F [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),10,9,8,7,6,5,4,15,17;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "~((x:int) = (int_of_num:num->int)0 /\\\n  (y:int) = (int_of_num:num->int)0 /\\\n  (z:int) = (int_of_num:num->int)0)")),10,9,8,7,6,5,4,13,15,18;
        ~(int_add (int_mul x v1)
          (int_add (int_mul y c12) (int_mul z c13)) =
          (int_of_num 0) /\
          int_add (int_mul x v2)
          (int_add (int_mul y c22) (int_mul z c23)) =
          (int_of_num 0) /\
          int_add (int_mul x v3)
          (int_add (int_mul y c32) (int_mul z c33)) =
          (int_of_num 0)) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),10,9,8,7,6,5,4,13,14;
        int_add (int_mul a11 (int_pow v1 2))
        (int_add (int_mul (int_of_num 2) (int_mul a12 (int_mul v1 v2)))
        (int_add (int_mul (int_of_num 2) (int_mul a13 (int_mul v1 v3)))
        (int_add (int_mul a22 (int_pow v2 2))
        (int_add (int_mul (int_of_num 2) (int_mul a23 (int_mul v2 v3)))
        (int_mul a33 (int_pow v3 2)))))) =
        int_add (int_mul a11 (int_pow v1 2))
        (int_add (int_mul a22 (int_pow v2 2))
        (int_add (int_mul a33 (int_pow v3 2))
        (int_add (int_mul (int_of_num 2) (int_mul a12 (int_mul v1 v2)))
        (int_add (int_mul (int_of_num 2) (int_mul a13 (int_mul v1 v3)))
        (int_mul (int_of_num 2) (int_mul a23 (int_mul v2 v3))))))) [20]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC INT_RING),10,9,8,7,6,5,4,13;
        b11 =
        int_add (int_mul a11 (int_pow v1 2))
        (int_add (int_mul a22 (int_pow v2 2))
        (int_add (int_mul a33 (int_pow v3 2))
        (int_add (int_mul (int_of_num 2) (int_mul a12 (int_mul v1 v2)))
        (int_add (int_mul (int_of_num 2) (int_mul a13 (int_mul v1 v3)))
        (int_mul (int_of_num 2) (int_mul a23 (int_mul v2 v3))))))) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),10,9,8,7,6,5,4,13,20;
        int_add
        (int_mul
         (int_add (int_mul a11 (int_pow v1 2))
         (int_add
          (int_mul (int_of_num 2) (int_mul a12 (int_mul v1 v2)))
         (int_add
          (int_mul (int_of_num 2) (int_mul a13 (int_mul v1 v3)))
         (int_add (int_mul a22 (int_pow v2 2))
         (int_add
          (int_mul (int_of_num 2) (int_mul a23 (int_mul v2 v3)))
         (int_mul a33 (int_pow v3 2)))))))
        (int_pow x 2))
        (int_add
         (int_mul
          (int_add (int_mul a11 (int_pow c12 2))
          (int_add
           (int_mul (int_of_num 2) (int_mul a12 (int_mul c12 c22)))
          (int_add
           (int_mul (int_of_num 2) (int_mul a13 (int_mul c12 c32)))
          (int_add (int_mul a22 (int_pow c22 2))
          (int_add
           (int_mul (int_of_num 2) (int_mul a23 (int_mul c22 c32)))
          (int_mul a33 (int_pow c32 2)))))))
         (int_pow y 2))
        (int_add
         (int_mul
          (int_add (int_mul a11 (int_pow c13 2))
          (int_add
           (int_mul (int_of_num 2) (int_mul a12 (int_mul c13 c23)))
          (int_add
           (int_mul (int_of_num 2) (int_mul a13 (int_mul c13 c33)))
          (int_add (int_mul a22 (int_pow c23 2))
          (int_add
           (int_mul (int_of_num 2) (int_mul a23 (int_mul c23 c33)))
          (int_mul a33 (int_pow c33 2)))))))
         (int_pow z 2))
        (int_add
         (int_mul (int_of_num 2)
         (int_mul
          (int_add (int_mul a11 (int_mul v1 c12))
          (int_add
           (int_mul a12 (int_add (int_mul v1 c22) (int_mul v2 c12)))
          (int_add
           (int_mul a13 (int_add (int_mul v1 c32) (int_mul v3 c12)))
          (int_add (int_mul a22 (int_mul v2 c22))
          (int_add
           (int_mul a23 (int_add (int_mul v2 c32) (int_mul v3 c22)))
          (int_mul a33 (int_mul v3 c32)))))))
         (int_mul x y)))
        (int_add
         (int_mul (int_of_num 2)
         (int_mul
          (int_add (int_mul a11 (int_mul v1 c13))
          (int_add
           (int_mul a12 (int_add (int_mul v1 c23) (int_mul v2 c13)))
          (int_add
           (int_mul a13 (int_add (int_mul v1 c33) (int_mul v3 c13)))
          (int_add (int_mul a22 (int_mul v2 c23))
          (int_add
           (int_mul a23 (int_add (int_mul v2 c33) (int_mul v3 c23)))
          (int_mul a33 (int_mul v3 c33)))))))
         (int_mul x z)))
        (int_mul (int_of_num 2)
        (int_mul
         (int_add (int_mul a11 (int_mul c12 c13))
         (int_add
          (int_mul a12 (int_add (int_mul c12 c23) (int_mul c22 c13)))
         (int_add
          (int_mul a13 (int_add (int_mul c12 c33) (int_mul c32 c13)))
         (int_add (int_mul a22 (int_mul c22 c23))
         (int_add
          (int_mul a23 (int_add (int_mul c22 c33) (int_mul c32 c23)))
         (int_mul a33 (int_mul c32 c33)))))))
        (int_mul y z))))))) =
        int_add
        (int_mul a11
        (int_pow
         (int_add (int_mul x v1)
         (int_add (int_mul y c12) (int_mul z c13)))
        2))
        (int_add
         (int_mul a22
         (int_pow
          (int_add (int_mul x v2)
          (int_add (int_mul y c22) (int_mul z c23)))
         2))
        (int_add
         (int_mul a33
         (int_pow
          (int_add (int_mul x v3)
          (int_add (int_mul y c32) (int_mul z c33)))
         2))
        (int_add
         (int_mul (int_of_num 2)
         (int_mul a12
         (int_mul
          (int_add (int_mul x v1)
          (int_add (int_mul y c12) (int_mul z c13)))
         (int_add (int_mul x v2)
         (int_add (int_mul y c22) (int_mul z c23))))))
        (int_add
         (int_mul (int_of_num 2)
         (int_mul a13
         (int_mul
          (int_add (int_mul x v1)
          (int_add (int_mul y c12) (int_mul z c13)))
         (int_add (int_mul x v3)
         (int_add (int_mul y c32) (int_mul z c33))))))
        (int_mul (int_of_num 2)
        (int_mul a23
        (int_mul
         (int_add (int_mul x v2)
         (int_add (int_mul y c22) (int_mul z c23)))
        (int_add (int_mul x v3)
        (int_add (int_mul y c32) (int_mul z c33)))))))))) [22]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC INT_RING),10,9,8,7,6,5,4,13;
        int_add (int_mul b11 (int_pow x 2))
        (int_add (int_mul b22 (int_pow y 2))
        (int_add (int_mul b33 (int_pow z 2))
        (int_add (int_mul (int_of_num 2) (int_mul b12 (int_mul x y)))
        (int_add (int_mul (int_of_num 2) (int_mul b13 (int_mul x z)))
        (int_mul (int_of_num 2) (int_mul b23 (int_mul y z))))))) =
        int_add
        (int_mul a11
        (int_pow
         (int_add (int_mul x v1)
         (int_add (int_mul y c12) (int_mul z c13)))
        2))
        (int_add
         (int_mul a22
         (int_pow
          (int_add (int_mul x v2)
          (int_add (int_mul y c22) (int_mul z c23)))
         2))
        (int_add
         (int_mul a33
         (int_pow
          (int_add (int_mul x v3)
          (int_add (int_mul y c32) (int_mul z c33)))
         2))
        (int_add
         (int_mul (int_of_num 2)
         (int_mul a12
         (int_mul
          (int_add (int_mul x v1)
          (int_add (int_mul y c12) (int_mul z c13)))
         (int_add (int_mul x v2)
         (int_add (int_mul y c22) (int_mul z c23))))))
        (int_add
         (int_mul (int_of_num 2)
         (int_mul a13
         (int_mul
          (int_add (int_mul x v1)
          (int_add (int_mul y c12) (int_mul z c13)))
         (int_add (int_mul x v3)
         (int_add (int_mul y c32) (int_mul z c33))))))
        (int_mul (int_of_num 2)
        (int_mul a23
        (int_mul
         (int_add (int_mul x v2)
         (int_add (int_mul y c22) (int_mul z c23)))
        (int_add (int_mul x v3)
        (int_add (int_mul y c32) (int_mul z c33)))))))))) [23]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),10,9,8,7,6,5,4,13,22;
        b11 =
        int_add (int_mul a11 (int_pow v1 2))
        (int_add (int_mul a22 (int_pow v2 2))
        (int_add (int_mul a33 (int_pow v3 2))
        (int_add (int_mul (int_of_num 2) (int_mul a12 (int_mul v1 v2)))
        (int_add (int_mul (int_of_num 2) (int_mul a13 (int_mul v1 v3)))
        (int_mul (int_of_num 2) (int_mul a23 (int_mul v2 v3))))))) /\
        int_add (int_mul b11 (int_pow x 2))
        (int_add (int_mul b22 (int_pow y 2))
        (int_add (int_mul b33 (int_pow z 2))
        (int_add (int_mul (int_of_num 2) (int_mul b12 (int_mul x y)))
        (int_add (int_mul (int_of_num 2) (int_mul b13 (int_mul x z)))
        (int_mul (int_of_num 2) (int_mul b23 (int_mul y z))))))) =
        int_add
        (int_mul a11
        (int_pow
         (int_add (int_mul x v1)
         (int_add (int_mul y c12) (int_mul z c13)))
        2))
        (int_add
         (int_mul a22
         (int_pow
          (int_add (int_mul x v2)
          (int_add (int_mul y c22) (int_mul z c23)))
         2))
        (int_add
         (int_mul a33
         (int_pow
          (int_add (int_mul x v3)
          (int_add (int_mul y c32) (int_mul z c33)))
         2))
        (int_add
         (int_mul (int_of_num 2)
         (int_mul a12
         (int_mul
          (int_add (int_mul x v1)
          (int_add (int_mul y c12) (int_mul z c13)))
         (int_add (int_mul x v2)
         (int_add (int_mul y c22) (int_mul z c23))))))
        (int_add
         (int_mul (int_of_num 2)
         (int_mul a13
         (int_mul
          (int_add (int_mul x v1)
          (int_add (int_mul y c12) (int_mul z c13)))
         (int_add (int_mul x v3)
         (int_add (int_mul y c32) (int_mul z c33))))))
        (int_mul (int_of_num 2)
        (int_mul a23
        (int_mul
         (int_add (int_mul x v2)
         (int_add (int_mul y c22) (int_mul z c23)))
        (int_add (int_mul x v3)
        (int_add (int_mul y c32) (int_mul z c33)))))))))) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),10,9,8,7,6,5,4,13,21,23;
        int_le
        (int_add (int_mul a11 (int_pow v1 2))
        (int_add (int_mul a22 (int_pow v2 2))
        (int_add (int_mul a33 (int_pow v3 2))
        (int_add (int_mul (int_of_num 2) (int_mul a12 (int_mul v1 v2)))
        (int_add (int_mul (int_of_num 2) (int_mul a13 (int_mul v1 v3)))
        (int_mul (int_of_num 2) (int_mul a23 (int_mul v2 v3))))))))
        (int_add
         (int_mul a11
         (int_pow
          (int_add (int_mul x v1)
          (int_add (int_mul y c12) (int_mul z c13)))
         2))
        (int_add
         (int_mul a22
         (int_pow
          (int_add (int_mul x v2)
          (int_add (int_mul y c22) (int_mul z c23)))
         2))
        (int_add
         (int_mul a33
         (int_pow
          (int_add (int_mul x v3)
          (int_add (int_mul y c32) (int_mul z c33)))
         2))
        (int_add
         (int_mul (int_of_num 2)
         (int_mul a12
         (int_mul
          (int_add (int_mul x v1)
          (int_add (int_mul y c12) (int_mul z c13)))
         (int_add (int_mul x v2)
         (int_add (int_mul y c22) (int_mul z c23))))))
        (int_add
         (int_mul (int_of_num 2)
         (int_mul a13
         (int_mul
          (int_add (int_mul x v1)
          (int_add (int_mul y c12) (int_mul z c13)))
         (int_add (int_mul x v3)
         (int_add (int_mul y c32) (int_mul z c33))))))
        (int_mul (int_of_num 2)
        (int_mul a23
        (int_mul
         (int_add (int_mul x v2)
         (int_add (int_mul y c22) (int_mul z c23)))
        (int_add (int_mul x v3)
        (int_add (int_mul y c32) (int_mul z c33)))))))))))
        ==> int_le b11
            (int_add (int_mul b11 (int_pow x 2))
            (int_add (int_mul b22 (int_pow y 2))
            (int_add (int_mul b33 (int_pow z 2))
            (int_add
             (int_mul (int_of_num 2) (int_mul b12 (int_mul x y)))
            (int_add
             (int_mul (int_of_num 2) (int_mul b13 (int_mul x z)))
            (int_mul (int_of_num 2) (int_mul b23 (int_mul y z)))))))) [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (INT_ARITH
     (parse_term
        "(lhs1:int) = (lhs2:int) /\\ (rhs1:int) = (rhs2:int)\n==> (int_le:int->int->bool) (lhs2:int) (rhs2:int)\n==> (int_le:int->int->bool) (lhs1:int) (rhs1:int)"))),10,9,8,7,6,5,4,13,24;
        (~(int_add (int_mul x v1)
           (int_add (int_mul y c12) (int_mul z c13)) =
           (int_of_num 0) /\
           int_add (int_mul x v2)
           (int_add (int_mul y c22) (int_mul z c23)) =
           (int_of_num 0) /\
           int_add (int_mul x v3)
           (int_add (int_mul y c32) (int_mul z c33)) =
           (int_of_num 0))
         ==> int_le
             (int_add (int_mul a11 (int_pow v1 2))
             (int_add (int_mul a22 (int_pow v2 2))
             (int_add (int_mul a33 (int_pow v3 2))
             (int_add
              (int_mul (int_of_num 2) (int_mul a12 (int_mul v1 v2)))
             (int_add
              (int_mul (int_of_num 2) (int_mul a13 (int_mul v1 v3)))
             (int_mul (int_of_num 2) (int_mul a23 (int_mul v2 v3))))))))
             (int_add
              (int_mul a11
              (int_pow
               (int_add (int_mul x v1)
               (int_add (int_mul y c12) (int_mul z c13)))
              2))
             (int_add
              (int_mul a22
              (int_pow
               (int_add (int_mul x v2)
               (int_add (int_mul y c22) (int_mul z c23)))
              2))
             (int_add
              (int_mul a33
              (int_pow
               (int_add (int_mul x v3)
               (int_add (int_mul y c32) (int_mul z c33)))
              2))
             (int_add
              (int_mul (int_of_num 2)
              (int_mul a12
              (int_mul
               (int_add (int_mul x v1)
               (int_add (int_mul y c12) (int_mul z c13)))
              (int_add (int_mul x v2)
              (int_add (int_mul y c22) (int_mul z c23))))))
             (int_add
              (int_mul (int_of_num 2)
              (int_mul a13
              (int_mul
               (int_add (int_mul x v1)
               (int_add (int_mul y c12) (int_mul z c13)))
              (int_add (int_mul x v3)
              (int_add (int_mul y c32) (int_mul z c33))))))
             (int_mul (int_of_num 2)
             (int_mul a23
             (int_mul
              (int_add (int_mul x v2)
              (int_add (int_mul y c22) (int_mul z c23)))
             (int_add (int_mul x v3)
             (int_add (int_mul y c32) (int_mul z c33))))))))))))
        ==> int_le b11
            (int_add (int_mul b11 (int_pow x 2))
            (int_add (int_mul b22 (int_pow y 2))
            (int_add (int_mul b33 (int_pow z 2))
            (int_add
             (int_mul (int_of_num 2) (int_mul b12 (int_mul x y)))
            (int_add
             (int_mul (int_of_num 2) (int_mul b13 (int_mul x z)))
            (int_mul (int_of_num 2) (int_mul b23 (int_mul y z)))))))) [26]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),10,9,8,7,6,5,4,13,19,25;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPECL
        [parse_term
           "(int_add:int->int->int) ((int_mul:int->int->int) (x:int) (v1:int))\n((int_add:int->int->int) ((int_mul:int->int->int) (y:int) (c12:int))\n((int_mul:int->int->int) (z:int) (c13:int)))";
        parse_term
          "(int_add:int->int->int) ((int_mul:int->int->int) (x:int) (v2:int))\n((int_add:int->int->int) ((int_mul:int->int->int) (y:int) (c22:int))\n((int_mul:int->int->int) (z:int) (c23:int)))";
        parse_term
          "(int_add:int->int->int) ((int_mul:int->int->int) (x:int) (v3:int))\n((int_add:int->int->int) ((int_mul:int->int->int) (y:int) (c32:int))\n((int_mul:int->int->int) (z:int) (c33:int)))"]))),11,10,9,8,7,6,5,4,13,26;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),11,10,9,8,7,6,5,4,12;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* A positive-definite ternary form has positive leading 2x2 minor b11 b22 - *)
(* b12^2 (evaluate the form at (-b12, b11, 0) and divide by b11).            *)

let POSDEF_MINOR2 = Miz3_inline.prove
 (`!b11 b12 b13 b22 b23 b33:int.
     &0 < b11 /\
     (!x y z. ~(x = &0 /\ y = &0 /\ z = &0)
              ==> &0 < b11 * x pow 2 + b22 * y pow 2 + b33 * z pow 2 +
                       &2 * b12 * x * y + &2 * b13 * x * z + &2 * b23 * y * z)
     ==> &0 < b11 * b22 - b12 pow 2`,
  ("@binding:Autoformalization/three_squares.ml:818:4:POSDEF_MINOR2:0", {miz|!(b11:int) b12 b13 b22 b23 b33. (&0 < b11 /\
(forall x y z.
     ~(x = &0 /\ y = &0 /\ z = &0)
     ==> &0 <
         b11 * x pow 2 +
         b22 * y pow 2 +
         b33 * z pow 2 +
         &2 * b12 * x * y +
         &2 * b13 * x * z +
         &2 * b23 * y * z)
==> &0 < b11 * b22 - b12 pow 2)
proof
  let b11 b12 b13 b22 b23 b33 be int;
  assume &0 < b11 /\
  (forall x y z.
       ~(x = &0 /\ y = &0 /\ z = &0)
       ==> &0 <
           b11 * x pow 2 +
           b22 * y pow 2 +
           b33 * z pow 2 +
           &2 * b12 * x * y +
           &2 * b13 * x * z +
           &2 * b23 * y * z) [hyp];
  &0 < b11 [part] by MESON_TAC, hyp;
  forall x y z.
      ~(x = &0 /\ y = &0 /\ z = &0)
      ==> &0 <
          b11 * x pow 2 +
          b22 * y pow 2 +
          b33 * z pow 2 +
          &2 * b12 * x * y +
          &2 * b13 * x * z +
          &2 * b23 * y * z [part2] by MESON_TAC, hyp;
  &0 < b11 * (b11 * b22 - b12 pow 2) [first]
  proof
    ~(--b12 = (&0 :int) /\ b11 = (&0 :int) /\ (&0 :int) = (&0 :int))
    ==> (&0 :int) <
        b11 * --b12 pow 2 +
        b22 * b11 pow 2 +
        b33 * (&0 :int) pow 2 +
        &2 * b12 * --b12 * b11 +
        &2 * b13 * --b12 * (&0 :int) +
        &2 * b23 * b11 * (&0 :int) [fact] by SPECL [`--b12:int`; `b11:int`; `&0:int`], part2;
    ~(--b12 = (&0 :int) /\ b11 = (&0 :int) /\ (&0 :int) = (&0 :int)) [first2]
    proof
      ~(b11 = &0) [first3] by ASM_INT_ARITH_TAC, part;
      ~(b11 = (&0 :int))
      ==> ~(--b12 = (&0 :int) /\ b11 = (&0 :int) /\ (&0 :int) = (&0 :int)) [second] by MESON_TAC [], part;
    qed by SUBGOAL_THEN `~((b11:int) = (int_of_num:num->int)0)` MP_TAC, part, first3, second;
    &0 <
    b11 * --b12 pow 2 +
    b22 * b11 pow 2 +
    b33 * &0 pow 2 +
    &2 * b12 * --b12 * b11 +
    &2 * b13 * --b12 * &0 +
    &2 * b23 * b11 * &0
    ==> &0 < b11 * (b11 * b22 - b12 pow 2) [second2]
    proof
      b11 * --b12 pow 2 +
      b22 * b11 pow 2 +
      b33 * &0 pow 2 +
      &2 * b12 * --b12 * b11 +
      &2 * b13 * --b12 * &0 +
      &2 * b23 * b11 * &0 =
      b11 * (b11 * b22 - b12 pow 2) [sufficient2] by CONV_TAC INT_RING, part;
    qed by MATCH_MP_TAC
      (INT_ARITH
         `(a:int) = (b:int)
    ==> (int_lt:int->int->bool) ((int_of_num:num->int)0) (a:int)
    ==> (int_lt:int->int->bool) ((int_of_num:num->int)0) (b:int)`), sufficient2;
    (~(--b12 = (&0 :int) /\ b11 = (&0 :int) /\ (&0 :int) = (&0 :int))
     ==> (&0 :int) <
         b11 * --b12 pow 2 +
         b22 * b11 pow 2 +
         b33 * (&0 :int) pow 2 +
         &2 * b12 * --b12 * b11 +
         &2 * b13 * --b12 * (&0 :int) +
         &2 * b23 * b11 * (&0 :int))
    ==> (&0 :int) < b11 * (b11 * b22 - b12 pow 2) [sufficient] by ANTS_TAC, part, first2, second2;
  qed by MATCH_MP_TAC, sufficient, fact;
  &0 < b11 * (b11 * b22 - b12 pow 2) ==> &0 < b11 * b22 - b12 pow 2 [second3] by part from ASM_SIMP_TAC [INT_LT_MUL_EQ];
qed by SUBGOAL_THEN
  `(int_lt:int->int->bool) ((int_of_num:num->int)0)
((int_mul:int->int->int) (b11:int)
((int_sub:int->int->int) ((int_mul:int->int->int) (b11:int) (b22:int))
((int_pow:int->num->int) (b12:int) 2)))`
  MP_TAC, part, part2, first, second3;
|miz}));;

(* Representation transfers through the conjugation: the conjugated form B   *)
(* represents every integer A represents. Given U has determinant 1, the     *)
(* adjugate (ADJ_PREIMAGE) supplies an integer preimage y of the             *)
(* representing vector X; expanding the b_ij definitions gives              *)
(* B(y) = A(U y) = A(X).                                                     *)

let CONJ_REPS = Miz3_inline.prove
 (`!a11 a12 a13 a22 a23 a33 v1 v2 v3 c12 c13 c22 c23 c32 c33
     b11 b12 b13 b22 b23 b33 n:int.
     v1 * (c22 * c33 - c23 * c32) -
     c12 * (v2 * c33 - c23 * v3) +
     c13 * (v2 * c32 - c22 * v3) = &1 /\
     b11 = a11 * v1 pow 2 + &2 * a12 * v1 * v2 + &2 * a13 * v1 * v3 +
            a22 * v2 pow 2 + &2 * a23 * v2 * v3 + a33 * v3 pow 2 /\
     b22 = a11 * c12 pow 2 + &2 * a12 * c12 * c22 + &2 * a13 * c12 * c32 +
            a22 * c22 pow 2 + &2 * a23 * c22 * c32 + a33 * c32 pow 2 /\
     b33 = a11 * c13 pow 2 + &2 * a12 * c13 * c23 + &2 * a13 * c13 * c33 +
            a22 * c23 pow 2 + &2 * a23 * c23 * c33 + a33 * c33 pow 2 /\
     b12 = a11 * v1 * c12 + a12 * (v1 * c22 + v2 * c12) +
            a13 * (v1 * c32 + v3 * c12) +
            a22 * v2 * c22 + a23 * (v2 * c32 + v3 * c22) + a33 * v3 * c32 /\
     b13 = a11 * v1 * c13 + a12 * (v1 * c23 + v2 * c13) +
            a13 * (v1 * c33 + v3 * c13) +
            a22 * v2 * c23 + a23 * (v2 * c33 + v3 * c23) + a33 * v3 * c33 /\
     b23 = a11 * c12 * c13 + a12 * (c12 * c23 + c22 * c13) +
            a13 * (c12 * c33 + c32 * c13) +
            a22 * c22 * c23 + a23 * (c22 * c33 + c32 * c23) +
            a33 * c32 * c33 /\
     (?x1 x2 x3. a11 * x1 pow 2 + a22 * x2 pow 2 + a33 * x3 pow 2 +
                 &2 * a12 * x1 * x2 + &2 * a13 * x1 * x3 +
                 &2 * a23 * x2 * x3 = n)
     ==> ?y1 y2 y3. b11 * y1 pow 2 + b22 * y2 pow 2 + b33 * y3 pow 2 +
                    &2 * b12 * y1 * y2 + &2 * b13 * y1 * y3 +
                    &2 * b23 * y2 * y3 = n`,
  ("@binding:Autoformalization/three_squares.ml:842:4:CONJ_REPS:0", {miz|!a11 a12 a13 a22 a23 a33 v1 v2 v3 c12 c13 c22 c23 c32 c33 b11 b12 b13 b22 b23 b33 n.
    int_add
    (int_sub (int_mul v1 (int_sub (int_mul c22 c33) (int_mul c23 c32)))
    (int_mul c12 (int_sub (int_mul v2 c33) (int_mul c23 v3))))
    (int_mul c13 (int_sub (int_mul v2 c32) (int_mul c22 v3))) =
    (int_of_num 1) /\
    b11 =
    int_add (int_mul a11 (int_pow v1 2))
    (int_add (int_mul (int_of_num 2) (int_mul a12 (int_mul v1 v2)))
    (int_add (int_mul (int_of_num 2) (int_mul a13 (int_mul v1 v3)))
    (int_add (int_mul a22 (int_pow v2 2))
    (int_add (int_mul (int_of_num 2) (int_mul a23 (int_mul v2 v3)))
    (int_mul a33 (int_pow v3 2)))))) /\
    b22 =
    int_add (int_mul a11 (int_pow c12 2))
    (int_add (int_mul (int_of_num 2) (int_mul a12 (int_mul c12 c22)))
    (int_add (int_mul (int_of_num 2) (int_mul a13 (int_mul c12 c32)))
    (int_add (int_mul a22 (int_pow c22 2))
    (int_add (int_mul (int_of_num 2) (int_mul a23 (int_mul c22 c32)))
    (int_mul a33 (int_pow c32 2)))))) /\
    b33 =
    int_add (int_mul a11 (int_pow c13 2))
    (int_add (int_mul (int_of_num 2) (int_mul a12 (int_mul c13 c23)))
    (int_add (int_mul (int_of_num 2) (int_mul a13 (int_mul c13 c33)))
    (int_add (int_mul a22 (int_pow c23 2))
    (int_add (int_mul (int_of_num 2) (int_mul a23 (int_mul c23 c33)))
    (int_mul a33 (int_pow c33 2)))))) /\
    b12 =
    int_add (int_mul a11 (int_mul v1 c12))
    (int_add (int_mul a12 (int_add (int_mul v1 c22) (int_mul v2 c12)))
    (int_add (int_mul a13 (int_add (int_mul v1 c32) (int_mul v3 c12)))
    (int_add (int_mul a22 (int_mul v2 c22))
    (int_add (int_mul a23 (int_add (int_mul v2 c32) (int_mul v3 c22)))
    (int_mul a33 (int_mul v3 c32)))))) /\
    b13 =
    int_add (int_mul a11 (int_mul v1 c13))
    (int_add (int_mul a12 (int_add (int_mul v1 c23) (int_mul v2 c13)))
    (int_add (int_mul a13 (int_add (int_mul v1 c33) (int_mul v3 c13)))
    (int_add (int_mul a22 (int_mul v2 c23))
    (int_add (int_mul a23 (int_add (int_mul v2 c33) (int_mul v3 c23)))
    (int_mul a33 (int_mul v3 c33)))))) /\
    b23 =
    int_add (int_mul a11 (int_mul c12 c13))
    (int_add
     (int_mul a12 (int_add (int_mul c12 c23) (int_mul c22 c13)))
    (int_add
     (int_mul a13 (int_add (int_mul c12 c33) (int_mul c32 c13)))
    (int_add (int_mul a22 (int_mul c22 c23))
    (int_add
     (int_mul a23 (int_add (int_mul c22 c33) (int_mul c32 c23)))
    (int_mul a33 (int_mul c32 c33)))))) /\
    (?x1 x2 x3.
         int_add (int_mul a11 (int_pow x1 2))
         (int_add (int_mul a22 (int_pow x2 2))
         (int_add (int_mul a33 (int_pow x3 2))
         (int_add
          (int_mul (int_of_num 2) (int_mul a12 (int_mul x1 x2)))
         (int_add
          (int_mul (int_of_num 2) (int_mul a13 (int_mul x1 x3)))
         (int_mul (int_of_num 2) (int_mul a23 (int_mul x2 x3))))))) =
         n)
    ==> (?y1 y2 y3.
             int_add (int_mul b11 (int_pow y1 2))
             (int_add (int_mul b22 (int_pow y2 2))
             (int_add (int_mul b33 (int_pow y3 2))
             (int_add
              (int_mul (int_of_num 2) (int_mul b12 (int_mul y1 y2)))
             (int_add
              (int_mul (int_of_num 2) (int_mul b13 (int_mul y1 y3)))
             (int_mul (int_of_num 2) (int_mul b23 (int_mul y2 y3))))))) =
             n) [1]
proof
  !v1 v2 v3 c12 c13 c22 c23 c32 c33 a11 a22 a33 a12 a13 a23 b11 b22 b33 b12 b13 b23 n.
      int_add
      (int_sub
       (int_mul v1 (int_sub (int_mul c22 c33) (int_mul c23 c32)))
      (int_mul c12 (int_sub (int_mul v2 c33) (int_mul c23 v3))))
      (int_mul c13 (int_sub (int_mul v2 c32) (int_mul c22 v3))) =
      (int_of_num 1) /\
      b11 =
      int_add (int_mul a11 (int_pow v1 2))
      (int_add (int_mul (int_of_num 2) (int_mul a12 (int_mul v1 v2)))
      (int_add (int_mul (int_of_num 2) (int_mul a13 (int_mul v1 v3)))
      (int_add (int_mul a22 (int_pow v2 2))
      (int_add (int_mul (int_of_num 2) (int_mul a23 (int_mul v2 v3)))
      (int_mul a33 (int_pow v3 2)))))) /\
      b22 =
      int_add (int_mul a11 (int_pow c12 2))
      (int_add (int_mul (int_of_num 2) (int_mul a12 (int_mul c12 c22)))
      (int_add (int_mul (int_of_num 2) (int_mul a13 (int_mul c12 c32)))
      (int_add (int_mul a22 (int_pow c22 2))
      (int_add (int_mul (int_of_num 2) (int_mul a23 (int_mul c22 c32)))
      (int_mul a33 (int_pow c32 2)))))) /\
      b33 =
      int_add (int_mul a11 (int_pow c13 2))
      (int_add (int_mul (int_of_num 2) (int_mul a12 (int_mul c13 c23)))
      (int_add (int_mul (int_of_num 2) (int_mul a13 (int_mul c13 c33)))
      (int_add (int_mul a22 (int_pow c23 2))
      (int_add (int_mul (int_of_num 2) (int_mul a23 (int_mul c23 c33)))
      (int_mul a33 (int_pow c33 2)))))) /\
      b12 =
      int_add (int_mul a11 (int_mul v1 c12))
      (int_add
       (int_mul a12 (int_add (int_mul v1 c22) (int_mul v2 c12)))
      (int_add
       (int_mul a13 (int_add (int_mul v1 c32) (int_mul v3 c12)))
      (int_add (int_mul a22 (int_mul v2 c22))
      (int_add
       (int_mul a23 (int_add (int_mul v2 c32) (int_mul v3 c22)))
      (int_mul a33 (int_mul v3 c32)))))) /\
      b13 =
      int_add (int_mul a11 (int_mul v1 c13))
      (int_add
       (int_mul a12 (int_add (int_mul v1 c23) (int_mul v2 c13)))
      (int_add
       (int_mul a13 (int_add (int_mul v1 c33) (int_mul v3 c13)))
      (int_add (int_mul a22 (int_mul v2 c23))
      (int_add
       (int_mul a23 (int_add (int_mul v2 c33) (int_mul v3 c23)))
      (int_mul a33 (int_mul v3 c33)))))) /\
      b23 =
      int_add (int_mul a11 (int_mul c12 c13))
      (int_add
       (int_mul a12 (int_add (int_mul c12 c23) (int_mul c22 c13)))
      (int_add
       (int_mul a13 (int_add (int_mul c12 c33) (int_mul c32 c13)))
      (int_add (int_mul a22 (int_mul c22 c23))
      (int_add
       (int_mul a23 (int_add (int_mul c22 c33) (int_mul c32 c23)))
      (int_mul a33 (int_mul c32 c33)))))) /\
      (?x1 x2 x3.
           int_add (int_mul a11 (int_pow x1 2))
           (int_add (int_mul a22 (int_pow x2 2))
           (int_add (int_mul a33 (int_pow x3 2))
           (int_add
            (int_mul (int_of_num 2) (int_mul a12 (int_mul x1 x2)))
           (int_add
            (int_mul (int_of_num 2) (int_mul a13 (int_mul x1 x3)))
           (int_mul (int_of_num 2) (int_mul a23 (int_mul x2 x3))))))) =
           n)
      ==> (?y1 y2 y3.
               int_add (int_mul b11 (int_pow y1 2))
               (int_add (int_mul b22 (int_pow y2 2))
               (int_add (int_mul b33 (int_pow y3 2))
               (int_add
                (int_mul (int_of_num 2) (int_mul b12 (int_mul y1 y2)))
               (int_add
                (int_mul (int_of_num 2) (int_mul b13 (int_mul y1 y3)))
               (int_mul (int_of_num 2) (int_mul b23 (int_mul y2 y3))))))) =
               n) [2]
  proof
    let v1 v2 v3 c12 c13 c22 c23 c32 c33 a11 a22 a33 a12 a13 a23 b11 b22 b33 b12 b13 b23 n be int;
    !x1 x2 x3.
    int_add (int_mul a11 (int_pow x1 2))
    (int_add (int_mul a22 (int_pow x2 2))
    (int_add (int_mul a33 (int_pow x3 2))
    (int_add (int_mul (int_of_num 2) (int_mul a12 (int_mul x1 x2)))
    (int_add (int_mul (int_of_num 2) (int_mul a13 (int_mul x1 x3)))
    (int_mul (int_of_num 2) (int_mul a23 (int_mul x2 x3))))))) =
    n
    ==> b23 =
    int_add (int_mul a11 (int_mul c12 c13))
    (int_add (int_mul a12 (int_add (int_mul c12 c23) (int_mul c22 c13)))
    (int_add (int_mul a13 (int_add (int_mul c12 c33) (int_mul c32 c13)))
    (int_add (int_mul a22 (int_mul c22 c23))
    (int_add (int_mul a23 (int_add (int_mul c22 c33) (int_mul c32 c23)))
    (int_mul a33 (int_mul c32 c33))))))
    ==> b13 =
    int_add (int_mul a11 (int_mul v1 c13))
    (int_add (int_mul a12 (int_add (int_mul v1 c23) (int_mul v2 c13)))
    (int_add (int_mul a13 (int_add (int_mul v1 c33) (int_mul v3 c13)))
    (int_add (int_mul a22 (int_mul v2 c23))
    (int_add (int_mul a23 (int_add (int_mul v2 c33) (int_mul v3 c23)))
    (int_mul a33 (int_mul v3 c33))))))
    ==> b12 =
    int_add (int_mul a11 (int_mul v1 c12))
    (int_add (int_mul a12 (int_add (int_mul v1 c22) (int_mul v2 c12)))
    (int_add (int_mul a13 (int_add (int_mul v1 c32) (int_mul v3 c12)))
    (int_add (int_mul a22 (int_mul v2 c22))
    (int_add (int_mul a23 (int_add (int_mul v2 c32) (int_mul v3 c22)))
    (int_mul a33 (int_mul v3 c32))))))
    ==> b33 =
    int_add (int_mul a11 (int_pow c13 2))
    (int_add (int_mul (int_of_num 2) (int_mul a12 (int_mul c13 c23)))
    (int_add (int_mul (int_of_num 2) (int_mul a13 (int_mul c13 c33)))
    (int_add (int_mul a22 (int_pow c23 2))
    (int_add (int_mul (int_of_num 2) (int_mul a23 (int_mul c23 c33)))
    (int_mul a33 (int_pow c33 2))))))
    ==> b22 =
    int_add (int_mul a11 (int_pow c12 2))
    (int_add (int_mul (int_of_num 2) (int_mul a12 (int_mul c12 c22)))
    (int_add (int_mul (int_of_num 2) (int_mul a13 (int_mul c12 c32)))
    (int_add (int_mul a22 (int_pow c22 2))
    (int_add (int_mul (int_of_num 2) (int_mul a23 (int_mul c22 c32)))
    (int_mul a33 (int_pow c32 2))))))
    ==> b11 =
    int_add (int_mul a11 (int_pow v1 2))
    (int_add (int_mul (int_of_num 2) (int_mul a12 (int_mul v1 v2)))
    (int_add (int_mul (int_of_num 2) (int_mul a13 (int_mul v1 v3)))
    (int_add (int_mul a22 (int_pow v2 2))
    (int_add (int_mul (int_of_num 2) (int_mul a23 (int_mul v2 v3)))
    (int_mul a33 (int_pow v3 2))))))
    ==> int_add
    (int_sub (int_mul v1 (int_sub (int_mul c22 c33) (int_mul c23 c32)))
    (int_mul c12 (int_sub (int_mul v2 c33) (int_mul c23 v3))))
    (int_mul c13 (int_sub (int_mul v2 c32) (int_mul c22 v3))) =
    (int_of_num 1)
    ==> (?y1 y2 y3.
       int_add (int_mul b11 (int_pow y1 2))
       (int_add (int_mul b22 (int_pow y2 2))
       (int_add (int_mul b33 (int_pow y3 2))
       (int_add (int_mul (int_of_num 2) (int_mul b12 (int_mul y1 y2)))
       (int_add (int_mul (int_of_num 2) (int_mul b13 (int_mul y1 y3)))
       (int_mul (int_of_num 2) (int_mul b23 (int_mul y2 y3))))))) =
       n) [3]
    proof
      let x1 x2 x3 be int;
      assume int_add (int_mul a11 (int_pow x1 2))
             (int_add (int_mul a22 (int_pow x2 2))
             (int_add (int_mul a33 (int_pow x3 2))
             (int_add
              (int_mul (int_of_num 2) (int_mul a12 (int_mul x1 x2)))
             (int_add
              (int_mul (int_of_num 2) (int_mul a13 (int_mul x1 x3)))
             (int_mul (int_of_num 2) (int_mul a23 (int_mul x2 x3))))))) =
             n [4];
      assume b23 =
             int_add (int_mul a11 (int_mul c12 c13))
             (int_add
              (int_mul a12
              (int_add (int_mul c12 c23) (int_mul c22 c13)))
             (int_add
              (int_mul a13
              (int_add (int_mul c12 c33) (int_mul c32 c13)))
             (int_add (int_mul a22 (int_mul c22 c23))
             (int_add
              (int_mul a23
              (int_add (int_mul c22 c33) (int_mul c32 c23)))
             (int_mul a33 (int_mul c32 c33)))))) [5];
      assume b13 =
             int_add (int_mul a11 (int_mul v1 c13))
             (int_add
              (int_mul a12 (int_add (int_mul v1 c23) (int_mul v2 c13)))
             (int_add
              (int_mul a13 (int_add (int_mul v1 c33) (int_mul v3 c13)))
             (int_add (int_mul a22 (int_mul v2 c23))
             (int_add
              (int_mul a23 (int_add (int_mul v2 c33) (int_mul v3 c23)))
             (int_mul a33 (int_mul v3 c33)))))) [6];
      assume b12 =
             int_add (int_mul a11 (int_mul v1 c12))
             (int_add
              (int_mul a12 (int_add (int_mul v1 c22) (int_mul v2 c12)))
             (int_add
              (int_mul a13 (int_add (int_mul v1 c32) (int_mul v3 c12)))
             (int_add (int_mul a22 (int_mul v2 c22))
             (int_add
              (int_mul a23 (int_add (int_mul v2 c32) (int_mul v3 c22)))
             (int_mul a33 (int_mul v3 c32)))))) [7];
      assume b33 =
             int_add (int_mul a11 (int_pow c13 2))
             (int_add
              (int_mul (int_of_num 2) (int_mul a12 (int_mul c13 c23)))
             (int_add
              (int_mul (int_of_num 2) (int_mul a13 (int_mul c13 c33)))
             (int_add (int_mul a22 (int_pow c23 2))
             (int_add
              (int_mul (int_of_num 2) (int_mul a23 (int_mul c23 c33)))
             (int_mul a33 (int_pow c33 2)))))) [8];
      assume b22 =
             int_add (int_mul a11 (int_pow c12 2))
             (int_add
              (int_mul (int_of_num 2) (int_mul a12 (int_mul c12 c22)))
             (int_add
              (int_mul (int_of_num 2) (int_mul a13 (int_mul c12 c32)))
             (int_add (int_mul a22 (int_pow c22 2))
             (int_add
              (int_mul (int_of_num 2) (int_mul a23 (int_mul c22 c32)))
             (int_mul a33 (int_pow c32 2)))))) [9];
      assume b11 =
             int_add (int_mul a11 (int_pow v1 2))
             (int_add
              (int_mul (int_of_num 2) (int_mul a12 (int_mul v1 v2)))
             (int_add
              (int_mul (int_of_num 2) (int_mul a13 (int_mul v1 v3)))
             (int_add (int_mul a22 (int_pow v2 2))
             (int_add
              (int_mul (int_of_num 2) (int_mul a23 (int_mul v2 v3)))
             (int_mul a33 (int_pow v3 2)))))) [10];
      assume int_add
             (int_sub
              (int_mul v1
              (int_sub (int_mul c22 c33) (int_mul c23 c32)))
             (int_mul c12 (int_sub (int_mul v2 c33) (int_mul c23 v3))))
             (int_mul c13 (int_sub (int_mul v2 c32) (int_mul c22 v3))) =
             (int_of_num 1) [11];
      !y1 y2 y3.
          int_add (int_mul v3 y1)
          (int_add (int_mul c32 y2) (int_mul c33 y3)) =
          x3
          ==> int_add (int_mul v2 y1)
              (int_add (int_mul c22 y2) (int_mul c23 y3)) =
              x2
          ==> int_add (int_mul v1 y1)
              (int_add (int_mul c12 y2) (int_mul c13 y3)) =
              x1
          ==> (?y1 y2 y3.
                   int_add (int_mul b11 (int_pow y1 2))
                   (int_add (int_mul b22 (int_pow y2 2))
                   (int_add (int_mul b33 (int_pow y3 2))
                   (int_add
                    (int_mul (int_of_num 2)
                    (int_mul b12 (int_mul y1 y2)))
                   (int_add
                    (int_mul (int_of_num 2)
                    (int_mul b13 (int_mul y1 y3)))
                   (int_mul (int_of_num 2)
                   (int_mul b23 (int_mul y2 y3))))))) =
                   n) [12]
      proof
        let y1 y2 y3 be int;
        assume int_add (int_mul v3 y1)
               (int_add (int_mul c32 y2) (int_mul c33 y3)) =
               x3 [13];
        assume int_add (int_mul v2 y1)
               (int_add (int_mul c22 y2) (int_mul c23 y3)) =
               x2 [14];
        assume int_add (int_mul v1 y1)
               (int_add (int_mul c12 y2) (int_mul c13 y3)) =
               x1 [15];
        int_add
        (int_sub
         (int_mul v1 (int_sub (int_mul c22 c33) (int_mul c23 c32)))
        (int_mul c12 (int_sub (int_mul v2 c33) (int_mul c23 v3))))
        (int_mul c13 (int_sub (int_mul v2 c32) (int_mul c22 v3))) =
        (int_of_num 1)
        ==> b11 =
            int_add (int_mul a11 (int_pow v1 2))
            (int_add
             (int_mul (int_of_num 2) (int_mul a12 (int_mul v1 v2)))
            (int_add
             (int_mul (int_of_num 2) (int_mul a13 (int_mul v1 v3)))
            (int_add (int_mul a22 (int_pow v2 2))
            (int_add
             (int_mul (int_of_num 2) (int_mul a23 (int_mul v2 v3)))
            (int_mul a33 (int_pow v3 2))))))
        ==> b22 =
            int_add (int_mul a11 (int_pow c12 2))
            (int_add
             (int_mul (int_of_num 2) (int_mul a12 (int_mul c12 c22)))
            (int_add
             (int_mul (int_of_num 2) (int_mul a13 (int_mul c12 c32)))
            (int_add (int_mul a22 (int_pow c22 2))
            (int_add
             (int_mul (int_of_num 2) (int_mul a23 (int_mul c22 c32)))
            (int_mul a33 (int_pow c32 2))))))
        ==> b33 =
            int_add (int_mul a11 (int_pow c13 2))
            (int_add
             (int_mul (int_of_num 2) (int_mul a12 (int_mul c13 c23)))
            (int_add
             (int_mul (int_of_num 2) (int_mul a13 (int_mul c13 c33)))
            (int_add (int_mul a22 (int_pow c23 2))
            (int_add
             (int_mul (int_of_num 2) (int_mul a23 (int_mul c23 c33)))
            (int_mul a33 (int_pow c33 2))))))
        ==> b12 =
            int_add (int_mul a11 (int_mul v1 c12))
            (int_add
             (int_mul a12 (int_add (int_mul v1 c22) (int_mul v2 c12)))
            (int_add
             (int_mul a13 (int_add (int_mul v1 c32) (int_mul v3 c12)))
            (int_add (int_mul a22 (int_mul v2 c22))
            (int_add
             (int_mul a23 (int_add (int_mul v2 c32) (int_mul v3 c22)))
            (int_mul a33 (int_mul v3 c32))))))
        ==> b13 =
            int_add (int_mul a11 (int_mul v1 c13))
            (int_add
             (int_mul a12 (int_add (int_mul v1 c23) (int_mul v2 c13)))
            (int_add
             (int_mul a13 (int_add (int_mul v1 c33) (int_mul v3 c13)))
            (int_add (int_mul a22 (int_mul v2 c23))
            (int_add
             (int_mul a23 (int_add (int_mul v2 c33) (int_mul v3 c23)))
            (int_mul a33 (int_mul v3 c33))))))
        ==> b23 =
            int_add (int_mul a11 (int_mul c12 c13))
            (int_add
             (int_mul a12
             (int_add (int_mul c12 c23) (int_mul c22 c13)))
            (int_add
             (int_mul a13
             (int_add (int_mul c12 c33) (int_mul c32 c13)))
            (int_add (int_mul a22 (int_mul c22 c23))
            (int_add
             (int_mul a23
             (int_add (int_mul c22 c33) (int_mul c32 c23)))
            (int_mul a33 (int_mul c32 c33))))))
        ==> int_add (int_mul a11 (int_pow x1 2))
            (int_add (int_mul a22 (int_pow x2 2))
            (int_add (int_mul a33 (int_pow x3 2))
            (int_add
             (int_mul (int_of_num 2) (int_mul a12 (int_mul x1 x2)))
            (int_add
             (int_mul (int_of_num 2) (int_mul a13 (int_mul x1 x3)))
            (int_mul (int_of_num 2) (int_mul a23 (int_mul x2 x3))))))) =
            n
        ==> int_add (int_mul v1 y1)
            (int_add (int_mul c12 y2) (int_mul c13 y3)) =
            x1
        ==> int_add (int_mul v2 y1)
            (int_add (int_mul c22 y2) (int_mul c23 y3)) =
            x2
        ==> int_add (int_mul v3 y1)
            (int_add (int_mul c32 y2) (int_mul c33 y3)) =
            x3
        ==> int_add (int_mul b11 (int_pow y1 2))
            (int_add (int_mul b22 (int_pow y2 2))
            (int_add (int_mul b33 (int_pow y3 2))
            (int_add
             (int_mul (int_of_num 2) (int_mul b12 (int_mul y1 y2)))
            (int_add
             (int_mul (int_of_num 2) (int_mul b13 (int_mul y1 y3)))
            (int_mul (int_of_num 2) (int_mul b23 (int_mul y2 y3))))))) =
            n [16] from CONV_TAC INT_RING;
        int_add (int_mul b11 (int_pow y1 2))
        (int_add (int_mul b22 (int_pow y2 2))
        (int_add (int_mul b33 (int_pow y3 2))
        (int_add (int_mul (int_of_num 2) (int_mul b12 (int_mul y1 y2)))
        (int_add (int_mul (int_of_num 2) (int_mul b13 (int_mul y1 y3)))
        (int_mul (int_of_num 2) (int_mul b23 (int_mul y2 y3))))))) =
        n [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM_LIST (MAP_EVERY MP_TAC)),11,10,9,8,7,6,5,4,15,14,13,16;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "y1:int"; parse_term "y2:int"; parse_term "y3:int"]),11,10,9,8,7,6,5,4,15,14,13,17;
      (?y1 y2 y3.
           int_add (int_mul v1 y1)
           (int_add (int_mul c12 y2) (int_mul c13 y3)) =
           x1 /\
           int_add (int_mul v2 y1)
           (int_add (int_mul c22 y2) (int_mul c23 y3)) =
           x2 /\
           int_add (int_mul v3 y1)
           (int_add (int_mul c32 y2) (int_mul c33 y3)) =
           x3)
      ==> (?y1 y2 y3.
               int_add (int_mul b11 (int_pow y1 2))
               (int_add (int_mul b22 (int_pow y2 2))
               (int_add (int_mul b33 (int_pow y3 2))
               (int_add
                (int_mul (int_of_num 2) (int_mul b12 (int_mul y1 y2)))
               (int_add
                (int_mul (int_of_num 2) (int_mul b13 (int_mul y1 y3)))
               (int_mul (int_of_num 2) (int_mul b23 (int_mul y2 y3))))))) =
               n) [18]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "y1:int")
     (X_CHOOSE_THEN (parse_term "y2:int")
        (X_CHOOSE_THEN (parse_term "y3:int") STRIP_ASSUME_TAC)))),11,10,9,8,7,6,5,4,12;
      (int_add
       (int_sub
        (int_mul v1 (int_sub (int_mul c22 c33) (int_mul c23 c32)))
       (int_mul c12 (int_sub (int_mul v2 c33) (int_mul c23 v3))))
       (int_mul c13 (int_sub (int_mul v2 c32) (int_mul c22 v3))) =
       (int_of_num 1)
       ==> (?y1 y2 y3.
                int_add (int_mul v1 y1)
                (int_add (int_mul c12 y2) (int_mul c13 y3)) =
                x1 /\
                int_add (int_mul v2 y1)
                (int_add (int_mul c22 y2) (int_mul c23 y3)) =
                x2 /\
                int_add (int_mul v3 y1)
                (int_add (int_mul c32 y2) (int_mul c33 y3)) =
                x3))
      ==> (?y1 y2 y3.
               int_add (int_mul b11 (int_pow y1 2))
               (int_add (int_mul b22 (int_pow y2 2))
               (int_add (int_mul b33 (int_pow y3 2))
               (int_add
                (int_mul (int_of_num 2) (int_mul b12 (int_mul y1 y2)))
               (int_add
                (int_mul (int_of_num 2) (int_mul b13 (int_mul y1 y3)))
               (int_mul (int_of_num 2) (int_mul b23 (int_mul y2 y3))))))) =
               n) [19]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),11,10,9,8,7,6,5,4,11,18;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "v1:int";
     parse_term "v2:int";
     parse_term "v3:int";
     parse_term "c12:int";
     parse_term "c22:int";
     parse_term "c32:int";
     parse_term "c13:int";
     parse_term "c23:int";
     parse_term "c33:int";
     parse_term "x1:int";
     parse_term "x2:int";
     parse_term "x3:int"] ADJ_PREIMAGE)),11,10,9,8,7,6,5,4,19;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ========================================================================= *)
(* THE TERNARY DISCRIMINANT-1 REPRESENTATION THEOREM (Nathanson Theorem      *)
(* 1.3): every positive-definite ternary quadratic form of discriminant 1    *)
(* represents only sums of three integer squares. This is the crux of the    *)
(* elementary three-squares proof. Assembly:                                 *)
(*   - TERNARY_POSDEF: the form is positive-definite (from the principal     *)
(*     minors a11 > 0, d' > 0, det = 1 > 0);                                 *)
(*   - TERNARY_MIN + MIN_PRIMITIVE: it attains a least value at a PRIMITIVE  *)
(*     vector v;                                                             *)
(*   - SL3_EXTEND: v is the first column of a determinant-1 matrix U;        *)
(*   - the conjugated form B = U^T A U has b11 equal to the minimal value,   *)
(*     discriminant 1, is positive-definite, and represents the same n;      *)
(*   - HERMITE_A1 forces b11 = 1, so by TSQ_DISC1_A11_1 (the a11 = 1 case,   *)
(*     which completes the square and invokes the binary theorem) n is a sum *)
(*     of three squares.                                                     *)
(* ========================================================================= *)

let TSQ_DISC1 = Miz3_inline.prove
 (`!a11 a12 a13 a22 a23 a33 n:int.
     &0 < a11 /\
     &0 < a11 * a22 - a12 pow 2 /\
     a11 * (a22 * a33 - a23 pow 2) - a12 * (a12 * a33 - a23 * a13) +
       a13 * (a12 * a23 - a22 * a13) = &1 /\
     (?x1 x2 x3. a11 * x1 pow 2 + a22 * x2 pow 2 + a33 * x3 pow 2 +
                 &2 * a12 * x1 * x2 + &2 * a13 * x1 * x3 +
                 &2 * a23 * x2 * x3 = n)
     ==> ?u v w:int. u pow 2 + v pow 2 + w pow 2 = n`,
  ("@binding:Autoformalization/three_squares.ml:897:4:TSQ_DISC1:0", {miz|!a11 a12 a13 a22 a23 a33 n. (&0 < a11 /\
&0 < a11 * a22 - a12 pow 2 /\
a11 * (a22 * a33 - a23 pow 2) - a12 * (a12 * a33 - a23 * a13) +
a13 * (a12 * a23 - a22 * a13) =
&1 /\
(exists x1 x2 x3.
     a11 * x1 pow 2 +
     a22 * x2 pow 2 +
     a33 * x3 pow 2 +
     &2 * a12 * x1 * x2 +
     &2 * a13 * x1 * x3 +
     &2 * a23 * x2 * x3 =
     n)
==> (exists u v w. u pow 2 + v pow 2 + w pow 2 = n)) by exec_tactic "REPEAT GEN_TAC THEN STRIP_TAC THEN\n  SUBGOAL_THEN\n   `!x y z. ~(x = &0 /\\ y = &0 /\\ z = &0)\n            ==> &0 < a11*x pow 2 + a22*y pow 2 + a33*z pow 2 +\n                     &2*a12*x*y + &2*a13*x*z + &2*a23*y*z`\n   ASSUME_TAC THENL\n   [MATCH_MP_TAC TERNARY_POSDEF THEN ASM_REWRITE_TAC[] THEN\n    UNDISCH_TAC `a11*(a22*a33 - a23 pow 2) - a12*(a12*a33 - a23*a13) +\n       a13*(a12*a23 - a22*a13) = &1` THEN INT_ARITH_TAC;\n    ALL_TAC] THEN\n  MP_TAC(SPECL [`a11:int`;`a12:int`;`a13:int`;`a22:int`;`a23:int`;\n    `a33:int`] TERNARY_MIN) THEN\n  ASM_REWRITE_TAC[] THEN\n  DISCH_THEN(X_CHOOSE_THEN `v1:int` (X_CHOOSE_THEN `v2:int`\n    (X_CHOOSE_THEN `v3:int` STRIP_ASSUME_TAC))) THEN\n  SUBGOAL_THEN `?p q s. v1*p + v2*q + v3*s = &1` STRIP_ASSUME_TAC THENL\n   [MATCH_MP_TAC MIN_PRIMITIVE THEN\n    MAP_EVERY EXISTS_TAC [`a11:int`;`a12:int`;`a13:int`;`a22:int`;`a23:int`;\n      `a33:int`] THEN\n    ASM_REWRITE_TAC[];\n    ALL_TAC] THEN\n  MP_TAC(SPECL [`v1:int`;`v2:int`;`v3:int`] SL3_EXTEND) THEN\n  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN\n  DISCH_THEN(X_CHOOSE_THEN `c12:int` (X_CHOOSE_THEN `c13:int`\n    (X_CHOOSE_THEN `c22:int` (X_CHOOSE_THEN `c23:int`\n     (X_CHOOSE_THEN `c32:int` (X_CHOOSE_THEN `c33:int` ASSUME_TAC)))))) THEN\n  ABBREV_TAC `b11 = a11*v1 pow 2 + &2*a12*v1*v2 + &2*a13*v1*v3 +\n                a22*v2 pow 2 + &2*a23*v2*v3 + a33*v3 pow 2` THEN\n  ABBREV_TAC `b22 = a11*c12 pow 2 + &2*a12*c12*c22 + &2*a13*c12*c32 +\n                a22*c22 pow 2 + &2*a23*c22*c32 + a33*c32 pow 2` THEN\n  ABBREV_TAC `b33 = a11*c13 pow 2 + &2*a12*c13*c23 + &2*a13*c13*c33 +\n                a22*c23 pow 2 + &2*a23*c23*c33 + a33*c33 pow 2` THEN\n  ABBREV_TAC `b12 = a11*v1*c12 + a12*(v1*c22+v2*c12) + a13*(v1*c32+v3*c12) +\n                a22*v2*c22 + a23*(v2*c32+v3*c22) + a33*v3*c32` THEN\n  ABBREV_TAC `b13 = a11*v1*c13 + a12*(v1*c23+v2*c13) + a13*(v1*c33+v3*c13) +\n                a22*v2*c23 + a23*(v2*c33+v3*c23) + a33*v3*c33` THEN\n  ABBREV_TAC\n   `b23 = a11*c12*c13 + a12*(c12*c23+c22*c13) +\n          a13*(c12*c33+c32*c13) + a22*c22*c23 +\n          a23*(c22*c33+c32*c23) + a33*c32*c33` THEN\n  SUBGOAL_THEN\n   `!x y z. ~(x = &0 /\\ y = &0 /\\ z = &0)\n            ==> b11 <= b11*x pow 2 + b22*y pow 2 + b33*z pow 2 +\n                       &2*b12*x*y + &2*b13*x*z + &2*b23*y*z`\n   ASSUME_TAC THENL\n   [MATCH_MP_TAC CONJ_MIN THEN\n    MAP_EVERY EXISTS_TAC\n     [`a11:int`;`a12:int`;`a13:int`;`a22:int`;`a23:int`;`a33:int`;\n      `v1:int`;`v2:int`;`v3:int`;`c12:int`;`c13:int`;`c22:int`;`c23:int`;\n        `c32:int`;`c33:int`] THEN\n    ASM_REWRITE_TAC[];\n    ALL_TAC] THEN\n  SUBGOAL_THEN `&0 < b11` ASSUME_TAC THENL\n   [FIRST_X_ASSUM(fun th -> MP_TAC(SPECL [`v1:int`;`v2:int`;`v3:int`] th) THEN\n      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN\n      DISCH_THEN(fun t -> if rand(rator(concl t)) = `&0` then MP_TAC t\n        else NO_TAC)) THEN\n    MP_TAC(ASSUME\n     `a11 * v1 pow 2 + &2 * a12 * v1 * v2 + &2 * a13 * v1 * v3 +\n      a22 * v2 pow 2 + &2 * a23 * v2 * v3 + a33 * v3 pow 2 = b11`) THEN\n    INT_ARITH_TAC;\n    ALL_TAC] THEN\n  SUBGOAL_THEN\n   `b11*(b22*b33 - b23 pow 2) - b12*(b12*b33 - b13*b23) +\n    b13*(b12*b23 - b13*b22) = &1`\n   ASSUME_TAC THENL\n   [MAP_EVERY EXPAND_TAC [\"b11\";\"b12\";\"b13\";\"b22\";\"b23\";\"b33\"] THEN\n    MP_TAC(ASSUME `v1 * (c22 * c33 - c23 * c32) - c12 * (v2 * c33 - c23 * v3) +\n                   c13 * (v2 * c32 - c22 * v3) = &1`) THEN\n    MP_TAC(ASSUME\n     `a11 * (a22 * a33 - a23 pow 2) -\n      a12 * (a12 * a33 - a23 * a13) +\n      a13 * (a12 * a23 - a22 * a13) = &1`) THEN\n    CONV_TAC INT_RING;\n    ALL_TAC] THEN\n  SUBGOAL_THEN\n   `!x y z. ~(x = &0 /\\ y = &0 /\\ z = &0)\n            ==> &0 < b11*x pow 2 + b22*y pow 2 + b33*z pow 2 +\n                     &2*b12*x*y + &2*b13*x*z + &2*b23*y*z`\n   ASSUME_TAC THENL\n   [REPEAT STRIP_TAC THEN\n    MATCH_MP_TAC INT_LTE_TRANS THEN EXISTS_TAC `b11:int` THEN\n    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];\n    ALL_TAC] THEN\n  SUBGOAL_THEN `&0 < b11*b22 - b12 pow 2` ASSUME_TAC THENL\n   [MATCH_MP_TAC POSDEF_MINOR2 THEN\n    MAP_EVERY EXISTS_TAC [`b13:int`;`b23:int`;`b33:int`] THEN\n    ASM_REWRITE_TAC[];\n    ALL_TAC] THEN\n  SUBGOAL_THEN `b11 = &1` ASSUME_TAC THENL\n   [MATCH_MP_TAC HERMITE_A1 THEN\n    MAP_EVERY EXISTS_TAC [`b12:int`;`b13:int`;`b22:int`;`b23:int`;\n      `b33:int`] THEN\n    ASM_REWRITE_TAC[];\n    ALL_TAC] THEN\n  SUBGOAL_THEN\n   `?y1 y2 y3. b11*y1 pow 2 + b22*y2 pow 2 + b33*y3 pow 2 +\n               &2*b12*y1*y2 + &2*b13*y1*y3 + &2*b23*y2*y3 = n`\n   STRIP_ASSUME_TAC THENL\n   [MATCH_MP_TAC CONJ_REPS THEN\n    MAP_EVERY EXISTS_TAC\n     [`a11:int`;`a12:int`;`a13:int`;`a22:int`;`a23:int`;`a33:int`;\n      `v1:int`;`v2:int`;`v3:int`;`c12:int`;`c13:int`;`c22:int`;`c23:int`;\n        `c32:int`;`c33:int`] THEN\n    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];\n    ALL_TAC] THEN\n  MATCH_MP_TAC TSQ_DISC1_A11_1 THEN\n  MAP_EVERY EXISTS_TAC [`b12:int`;`b13:int`;`b22:int`;`b23:int`;`b33:int`] THEN\n  SUBST1_TAC(ASSUME `b11 = &1`) THEN\n  REPEAT CONJ_TAC THENL\n   [UNDISCH_TAC `&0 < b11*b22 - b12 pow 2` THEN\n    SUBST1_TAC(ASSUME `b11 = &1`) THEN REWRITE_TAC[INT_MUL_LID];\n    UNDISCH_TAC\n     `b11 * (b22 * b33 - b23 pow 2) -\n      b12 * (b12 * b33 - b13 * b23) +\n      b13 * (b12 * b23 - b13 * b22) = &1` THEN\n    SUBST1_TAC(ASSUME `b11 = &1`) THEN REWRITE_TAC[INT_MUL_LID] THEN\n    CONV_TAC INT_RING;\n    MAP_EVERY EXISTS_TAC [`y1:int`;`y2:int`;`y3:int`] THEN\n    UNDISCH_TAC\n     `b11 * y1 pow 2 + b22 * y2 pow 2 + b33 * y3 pow 2 +\n      &2 * b12 * y1 * y2 + &2 * b13 * y1 * y3 +\n      &2 * b23 * y2 * y3 = n` THEN\n    SUBST1_TAC(ASSUME `b11 = &1`) THEN REWRITE_TAC[]]";
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Nathanson Lemma 1.7: if 1 < n, 0 < d', and (d'n - 1) divides (t^2 + d')   *)
(* (i.e. -d' is a quadratic residue mod d'n - 1, witnessed by t), then n is  *)
(* a sum of three squares. Build the explicit discriminant-1 matrix A =      *)
(* [[a11, t, 1], [t, a22, 0], [1, 0, n]] with a22 = d'n - 1, a11 = (t^2 +    *)
(* d')/a22 (so a11 a22 - t^2 = d'); then det A = 1 and FA is                 *)
(* positive-definite and represents n at (0, 0, 1). TSQ_DISC1 finishes.      *)
(* ------------------------------------------------------------------------- *)

let LEMMA_1_7 = Miz3_inline.prove
 (`!n d' t:int.
     &1 < n /\ &0 < d' /\ (d' * n - &1) divides (t pow 2 + d')
     ==> ?u v w:int. u pow 2 + v pow 2 + w pow 2 = n`,
  ("@binding:Autoformalization/three_squares.ml:1041:4:LEMMA_1_7:0", {miz|forall n d' t.
    &1 < n /\ &0 < d' /\ d' * n - &1 divides t pow 2 + d'
    ==> (exists u v w. u pow 2 + v pow 2 + w pow 2 = n)
proof
  let n d' t be int;
  assume &1 < n /\ &0 < d' /\ d' * n - &1 divides t pow 2 + d' [hyp];
  &1 < n [part] by MESON_TAC, hyp;
  &0 < d' [part2] by MESON_TAC, hyp;
  d' * n - &1 divides t pow 2 + d' [part3] by MESON_TAC, hyp;
  set a22 = d' * n - &1 [definition];
  d' * n - &1 = a22 [fold] by SYM, definition;
  a22 divides t pow 2 + d' [given] by SUBS, fold, part3;
  (exists x. t pow 2 + d' = a22 * x)
  ==> (exists u v w. u pow 2 + v pow 2 + w pow 2 = n) [sufficient2]
  proof
    assume exists x. t pow 2 + d' = a22 * x [given2];
    consider a11 such that t pow 2 + d' = a22 * a11 [given_fact] by MESON_TAC, given2;
    &0 < a22 [fact]
    proof
      &1 * &2 <= d' * n [first3]
      proof
        (&0 :int) <= &1 /\ &1 <= d' /\ (&0 :int) <= &2 /\ &2 <= n [sufficient10] by ASM_INT_ARITH_TAC, part, part2;
      qed by MATCH_MP_TAC INT_LE_MUL2, sufficient10;
      &1 * &2 <= d' * n ==> &0 < d' * n - &1 [second3] by INT_ARITH_TAC, part, part2, fold, given_fact;
      &0 < d' * n - &1 [sufficient9] by SUBGOAL_THEN
        `(int_le:int->int->bool)
      ((int_mul:int->int->int) ((int_of_num:num->int)1) ((int_of_num:num->int)2))
      ((int_mul:int->int->int) (d':int) (n:int))`
        MP_TAC, part, part2, fold, given_fact, first3, second3;
    qed by EXPAND_TAC "a22", part, part2, fold, given_fact, sufficient9;
    a11 * a22 - t pow 2 = d' [fact2]
    proof
      t pow 2 + d' = a22 * a11 ==> a11 * a22 - t pow 2 = d' [sufficient8] by INT_ARITH_TAC, part, part2, fold, given_fact, fact;
    qed by MP_TAC
      (ASSUME
         `(int_add:int->int->int) ((int_pow:int->num->int) (t:int) 2) (d':int) =
    (int_mul:int->int->int) (a22:int) (a11:int)`), part, part2, fold, given_fact, fact, sufficient8;
    &0 < a11 [fact3]
    proof
      &0 < a11 * a22 [first]
      proof
        a11 * a22 = t pow 2 + d' [first2] by ASM_INT_ARITH_TAC, part, part2, fold, given_fact, fact, fact2;
        &0 < t pow 2 + d' [second] by (MP_TAC (ISPEC `t:int` INT_LE_POW_2) THEN ASM_INT_ARITH_TAC), part, part2, fold, given_fact, fact, fact2;
      qed by SUBGOAL_THEN
        `(int_mul:int->int->int) (a11:int) (a22:int) =
      (int_add:int->int->int) ((int_pow:int->num->int) (t:int) 2) (d':int)`
        SUBST1_TAC, part, part2, fold, given_fact, fact, fact2, first2, second;
      &0 < a11 * a22 ==> &0 < a11 [second2] by part, part2, fold, given_fact, fact, fact2 from ASM_SIMP_TAC [INT_LT_MUL_EQ];
    qed by SUBGOAL_THEN
      `(int_lt:int->int->bool) ((int_of_num:num->int)0)
    ((int_mul:int->int->int) (a11:int) (a22:int))`
      MP_TAC, part, part2, fold, given_fact, fact, fact2, first, second2;
    &0 < a11 * a22 - t pow 2 [branch]
    proof
      a11 * a22 - t pow 2 = d' ==> &0 < a11 * a22 - t pow 2 [sufficient5] by ASM_INT_ARITH_TAC, part, part2, fold, given_fact, fact, fact2, fact3;
    qed by MP_TAC
      (ASSUME
         `(int_sub:int->int->int) ((int_mul:int->int->int) (a11:int) (a22:int))
    ((int_pow:int->num->int) (t:int) 2) =
    (d':int)`), part, part2, fold, given_fact, fact, fact2, fact3, sufficient5;
    a11 * (a22 * n - &0 pow 2) - t * (t * n - &0 * &1) +
    &1 * (t * &0 - a22 * &1) =
    &1 [branch2]
    proof
      d' * n - &1 = a22
      ==> a11 * a22 - t pow 2 = d'
      ==> a11 * (a22 * n - &0 pow 2) - t * (t * n - &0 * &1) +
          &1 * (t * &0 - a22 * &1) =
          &1 [sufficient7] by CONV_TAC INT_RING, part, part2, fold, given_fact, fact, fact2, fact3;
      a11 * a22 - t pow 2 = d'
      ==> a11 * (a22 * n - &0 pow 2) - t * (t * n - &0 * &1) +
          &1 * (t * &0 - a22 * &1) =
          &1 [sufficient6] by MP_TAC
        (ASSUME
           `(int_sub:int->int->int) ((int_mul:int->int->int) (d':int) (n:int))
      ((int_of_num:num->int)1) =
      (a22:int)`), part, part2, fold, given_fact, fact, fact2, fact3, sufficient7;
    qed by MP_TAC
      (ASSUME
         `(int_sub:int->int->int) ((int_mul:int->int->int) (a11:int) (a22:int))
    ((int_pow:int->num->int) (t:int) 2) =
    (d':int)`), part, part2, fold, given_fact, fact, fact2, fact3, sufficient6;
    exists x1 x2 x3.
        a11 * x1 pow 2 +
        a22 * x2 pow 2 +
        n * x3 pow 2 +
        &2 * t * x1 * x2 +
        &2 * &1 * x1 * x3 +
        &2 * &0 * x2 * x3 =
        n [branch3] by (MAP_EVERY EXISTS_TAC
      [`&0:int`; `&0:int`; `&1:int`] THEN CONV_TAC INT_RING), part, part2, fold, given_fact, fact, fact2, fact3;
    &0 < a11 /\
    &0 < a11 * a22 - t pow 2 /\
    a11 * (a22 * n - &0 pow 2) - t * (t * n - &0 * &1) +
    &1 * (t * &0 - a22 * &1) =
    &1 /\
    (exists x1 x2 x3.
         a11 * x1 pow 2 +
         a22 * x2 pow 2 +
         n * x3 pow 2 +
         &2 * t * x1 * x2 +
         &2 * &1 * x1 * x3 +
         &2 * &0 * x2 * x3 =
         n) [sufficient4] by REPEAT CONJ_TAC, part, part2, fold, given_fact, fact, fact2, fact3, fact3, branch, branch2, branch3;
    exists a11 a12 a13 a22 a23 a33.
        &0 < a11 /\
        &0 < a11 * a22 - a12 pow 2 /\
        a11 * (a22 * a33 - a23 pow 2) - a12 * (a12 * a33 - a23 * a13) +
        a13 * (a12 * a23 - a22 * a13) =
        &1 /\
        (exists x1 x2 x3.
             a11 * x1 pow 2 +
             a22 * x2 pow 2 +
             a33 * x3 pow 2 +
             &2 * a12 * x1 * x2 +
             &2 * a13 * x1 * x3 +
             &2 * a23 * x2 * x3 =
             n) [sufficient3] by MAP_EVERY EXISTS_TAC
      [`a11:int`;
      `t:int`;
      `&1:int`;
      `a22:int`;
      `&0:int`;
      `n:int`], part, part2, fold, given_fact, fact, fact2, fact3, sufficient4;
  qed by MATCH_MP_TAC TSQ_DISC1, sufficient3;
  a22 divides t pow 2 + d'
  ==> (exists u v w. u pow 2 + v pow 2 + w pow 2 = n) [sufficient] by REWRITE_TAC [int_divides], sufficient2;
qed by MATCH_MP_TAC, sufficient, given;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Congruence-form interface to Lemma 1.7: it suffices that -d' is a         *)
(* quadratic residue modulo d'n - 1 (the form in which Dirichlet's theorem + *)
(* quadratic reciprocity will supply the hypothesis).                        *)
(* ------------------------------------------------------------------------- *)

let LEMMA_1_7_CONG = Miz3_inline.prove
 (`!n d':int.
     &1 < n /\ &0 < d' /\ (?x:int. (x pow 2 + d' == &0) (mod (d' * n - &1)))
     ==> ?u v w:int. u pow 2 + v pow 2 + w pow 2 = n`,
  ("@binding:Autoformalization/three_squares.ml:1083:4:LEMMA_1_7_CONG:0", {miz|!(n:int) d'. (&1 < n /\
&0 < d' /\
(exists x. (x pow 2 + d' == &0) (mod (d' * n - &1)))
==> (exists u v w. u pow 2 + v pow 2 + w pow 2 = n))
proof
  now [sufficient]
    let x d' n be int;
    assume &1 < n [hyp];
    assume &0 < d' [hyp2];
    assume (x pow 2 + d' == &0) (mod (d' * n - &1)) [hyp3];
    thus exists u v w. u pow 2 + v pow 2 + w pow 2 = n
    proof
      (exists d. (x pow 2 + d') - &0 = (d' * n - &1) * d)
      ==> (exists x'. x pow 2 + d' = (d' * n - &1) * x') [sufficient7]
      proof
        assume exists d. (x pow 2 + d') - &0 = (d' * n - &1) * d [given];
        consider d such that (x pow 2 + d') - &0 = (d' * n - &1) * d [given_fact] by MESON_TAC, given;
        take d;
        (x pow 2 + d') - &0 = (d' * n - &1) * d
        ==> x pow 2 + d' = (d' * n - &1) * d [sufficient8] by INT_ARITH_TAC, hyp, hyp2;
      qed by MATCH_MP_TAC, sufficient8, given_fact;
      (exists d. (x pow 2 + d') - &0 = (d' * n - &1) * d)
      ==> d' * n - &1 divides x pow 2 + d' [sufficient6] by REWRITE_TAC [int_divides], sufficient7;
      (x pow 2 + d' == &0) (mod (d' * n - &1))
      ==> d' * n - &1 divides x pow 2 + d' [sufficient5] by REWRITE_TAC [int_congruent], sufficient6;
      d' * n - &1 divides x pow 2 + d' [sufficient4] by MATCH_MP_TAC, sufficient5, hyp3;
      &1 < n /\ &0 < d' /\ d' * n - &1 divides x pow 2 + d' [sufficient3] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, sufficient4;
      exists d' t. &1 < n /\ &0 < d' /\ d' * n - &1 divides t pow 2 + d' [sufficient2] by MAP_EVERY EXISTS_TAC [`d':int`; `x:int`], hyp, hyp2, hyp3, sufficient3;
    qed by MATCH_MP_TAC LEMMA_1_7, sufficient2;
  end;
qed by REPEAT STRIP_TAC, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Quadratic-residue endgame (Nathanson Lemmas 1.8/1.9): Dirichlet's theorem *)
(* and quadratic reciprocity supply an integer d' with -d' a quadratic       *)
(* residue modulo d'n - 1. This part is natural-number number theory; its    *)
(* terms carry explicit :num annotations and num-only operators (EXP, DIV,   *)
(* MOD, jacobi, coprime, ...), so it runs under the file-wide                *)
(* prioritize_int() with no priority switch.                                 *)
(* ------------------------------------------------------------------------- *)

let CONG_1_MOD_8 = Miz3_inline.prove
 (`!d:num. (d == 1) (mod 8) ==> ?q. d = 8 * q + 1`,
  ("@binding:Autoformalization/three_squares.ml:1105:4:CONG_1_MOD_8:0", {miz|forall d. (d == 1) (mod 8) ==> (exists q. d = 8 * q + 1) by MESON_TAC [CONG_CASE; MULT_SYM; ARITH_RULE `1 < 8`];
|miz}));;

let CONG_MOD_8_IMP_MOD_4 = Miz3_inline.prove
 (`!x a:num. (x == a) (mod 8) ==> (x == a) (mod 4)`,
  ("@binding:Autoformalization/three_squares.ml:1109:4:CONG_MOD_8_IMP_MOD_4:0", {miz|forall x a. (x == a) (mod 8) ==> (x == a) (mod 4)
proof
  let x a be num;
  assume (x == a) (mod 8) [hyp];
  (x == a) (mod 8) /\ 4 divides 8 [sufficient] by (ASM_REWRITE_TAC [] THEN CONV_TAC DIVIDES_CONV), hyp;
qed by MATCH_MP_TAC
  (SPECL
     [`x:num`; `a:num`; `8`; `4`]
     CONG_DIVIDES_MODULUS), sufficient;
|miz}));;

let JACOBI_2_1MOD8 = Miz3_inline.prove
 (`!d:num. (d == 1) (mod 8) ==> jacobi(2, d) = &1`,
  ("@binding:Autoformalization/three_squares.ml:1115:4:JACOBI_2_1MOD8:0", {miz|forall d. (d == 1) (mod 8) ==> jacobi (2,d) = &1
proof
  let d be num;
  assume (d == 1) (mod 8) [hyp];
  now [sufficient]
    let q be num;
    assume d = 8 * q + 1 [hyp2];
    thus jacobi (2,d) = &1
    proof
      -- (&1 :int) pow (8 * q * q + 2 * q) = (&1 :int) [sufficient4] by REWRITE_TAC [INT_POW_NEG; EVEN_ADD; EVEN_MULT; ARITH; INT_POW_ONE];
      -- (&1 :int) pow (((8 * q + 1) EXP 2 - 1) DIV 8) = (&1 :int) [sufficient3] by ASM_REWRITE_TAC
        [ARITH_RULE `((8 * q + 1) EXP 2 - 1) DIV 8 = 8*q*q + 2*q`], hyp, hyp2, sufficient4;
      (if EVEN (8 * q + 1)
       then (&0 :int)
       else -- &1 pow (((8 * q + 1) EXP 2 - 1) DIV 8)) =
      &1 [sufficient2] by ASM_REWRITE_TAC [EVEN_ADD; EVEN_MULT; ARITH], hyp, hyp2, sufficient3;
    qed by ASM_SIMP_TAC [JACOBI_OF_2], hyp, hyp2, sufficient2;
  end;
qed by FIRST_ASSUM ((o) (X_CHOOSE_TAC `q:num`) (MATCH_MP CONG_1_MOD_8)), hyp, sufficient;
|miz}));;

let CONG_1_MOD_4 = Miz3_inline.prove
 (`!d:num. (d == 1) (mod 4) ==> ?q. d = 4 * q + 1`,
  ("@binding:Autoformalization/three_squares.ml:1125:4:CONG_1_MOD_4:0", {miz|forall d. (d == 1) (mod 4) ==> (exists q. d = 4 * q + 1) by MESON_TAC [CONG_CASE; MULT_SYM; ARITH_RULE `1 < 4`];
|miz}));;

let ODD_OF_1MOD4 = Miz3_inline.prove
 (`!p:num. (p == 1) (mod 4) ==> ODD p`,
  ("@binding:Autoformalization/three_squares.ml:1129:4:ODD_OF_1MOD4:0", {miz|forall p. (p == 1) (mod 4) ==> ODD p
proof
  let p be num;
  assume (p == 1) (mod 4) [hyp];
  now [sufficient]
    let q be num;
    thus ODD (4 * q + 1) by REWRITE_TAC [ODD_ADD; ODD_MULT; ARITH];
  end;
qed by FIRST_ASSUM
  ((o) (X_CHOOSE_THEN `q:num` SUBST1_TAC)
     (MATCH_MP CONG_1_MOD_4)), hyp, sufficient;
|miz}));;

let JACOBI_M1_1MOD4 = Miz3_inline.prove
 (`!p:num. (p == 1) (mod 4) ==> jacobi(p - 1, p) = &1`,
  ("@binding:Autoformalization/three_squares.ml:1136:4:JACOBI_M1_1MOD4:0", {miz|forall p. (p == 1) (mod 4) ==> jacobi (p - 1,p) = &1 by SIMP_TAC [JACOBI_MINUS1_CASES; ODD_OF_1MOD4];
|miz}));;

let CONG_3_MOD_8 = Miz3_inline.prove
 (`!d:num. (d == 3) (mod 8) ==> ?q. d = 8 * q + 3`,
  ("@binding:Autoformalization/three_squares.ml:1140:4:CONG_3_MOD_8:0", {miz|forall d. (d == 3) (mod 8) ==> (exists q. d = 8 * q + 3) by MESON_TAC [CONG_CASE; MULT_SYM; ARITH_RULE `3 < 8`];
|miz}));;

let CONG_3_MOD_4 = Miz3_inline.prove
 (`!d:num. (d == 3) (mod 4) ==> ?q. d = 4 * q + 3`,
  ("@binding:Autoformalization/three_squares.ml:1144:4:CONG_3_MOD_4:0", {miz|forall d. (d == 3) (mod 4) ==> (exists q. d = 4 * q + 3) by MESON_TAC [CONG_CASE; MULT_SYM; ARITH_RULE `3 < 4`];
|miz}));;

let ODD_OF_3MOD4 = Miz3_inline.prove
 (`!p:num. (p == 3) (mod 4) ==> ODD p`,
  ("@binding:Autoformalization/three_squares.ml:1148:4:ODD_OF_3MOD4:0", {miz|forall p. (p == 3) (mod 4) ==> ODD p
proof
  let p be num;
  assume (p == 3) (mod 4) [hyp];
  now [sufficient]
    let q be num;
    assume p = 4 * q + 3 [hyp2];
    thus ODD p by ASM_REWRITE_TAC [ODD_ADD; ODD_MULT; ARITH], hyp2;
  end;
qed by FIRST_ASSUM ((o) (X_CHOOSE_TAC `q:num`) (MATCH_MP CONG_3_MOD_4)), hyp, sufficient;
|miz}));;

let JACOBI_M1_3MOD4 = Miz3_inline.prove
 (`!p:num. (p == 3) (mod 4) ==> jacobi(p - 1, p) = -- &1`,
  ("@binding:Autoformalization/three_squares.ml:1154:4:JACOBI_M1_3MOD4:0", {miz|forall p. (p == 3) (mod 4) ==> jacobi (p - 1,p) = -- &1
proof
  let p be num;
  assume (p == 3) (mod 4) [hyp];
  now [sufficient]
    let q be num;
    assume p = 4 * q + 3 [hyp2];
    thus jacobi (p - 1,p) = -- &1
    proof
      ODD p [fact] by MATCH_MP_TAC ODD_OF_3MOD4, hyp;
      -- (&1 :int) pow (2 * q + 1) = -- (&1 :int) [sufficient3] by REWRITE_TAC [INT_POW_NEG; INT_POW_ONE; EVEN_ADD; EVEN_MULT; ARITH];
      -- (&1 :int) pow (((4 * q + 3) - 1) DIV 2) = -- (&1 :int) [sufficient2] by ASM_REWRITE_TAC
        [ARITH_RULE `((4 * q + 3) - 1) DIV 2 = 2 * q + 1`], hyp, hyp2, fact, sufficient3;
    qed by ASM_SIMP_TAC [JACOBI_MINUS1], hyp, hyp2, fact, sufficient2;
  end;
qed by FIRST_ASSUM ((o) (X_CHOOSE_TAC `q:num`) (MATCH_MP CONG_3_MOD_4)), hyp, sufficient;
|miz}));;

let JACOBI_2_3MOD8 = Miz3_inline.prove
 (`!d:num. (d == 3) (mod 8) ==> jacobi(2, d) = -- &1`,
  ("@binding:Autoformalization/three_squares.ml:1164:4:JACOBI_2_3MOD8:0", {miz|forall d. (d == 3) (mod 8) ==> jacobi (2,d) = -- &1
proof
  let d be num;
  assume (d == 3) (mod 8) [hyp];
  now [sufficient]
    let q be num;
    assume d = 8 * q + 3 [hyp2];
    thus jacobi (2,d) = -- &1
    proof
      -- (&1 :int) pow (8 * q * q + 6 * q + 1) = -- (&1 :int) [sufficient4] by REWRITE_TAC [INT_POW_NEG; INT_POW_ONE; EVEN_ADD; EVEN_MULT; ARITH];
      -- (&1 :int) pow (((8 * q + 3) EXP 2 - 1) DIV 8) = -- (&1 :int) [sufficient3] by ASM_REWRITE_TAC
        [ARITH_RULE `((8 * q + 3) EXP 2 - 1) DIV 8 = 8*q*q + 6*q + 1`], hyp, hyp2, sufficient4;
      (if EVEN (8 * q + 3)
       then (&0 :int)
       else -- &1 pow (((8 * q + 3) EXP 2 - 1) DIV 8)) =
      -- &1 [sufficient2] by ASM_REWRITE_TAC [EVEN_ADD; EVEN_MULT; ARITH], hyp, hyp2, sufficient3;
    qed by ASM_SIMP_TAC [JACOBI_OF_2], hyp, hyp2, sufficient2;
  end;
qed by FIRST_ASSUM ((o) (X_CHOOSE_TAC `q:num`) (MATCH_MP CONG_3_MOD_8)), hyp, sufficient;
|miz}));;

let JACOBI_P_DPRIME = Miz3_inline.prove
 (`!p d':num.
     ((d' == 1) (mod 8) \/ (d' == 3) (mod 8)) /\
     (2 * p == d' - 1) (mod d')
     ==> jacobi(p, d') = &1`,
  ("@binding:Autoformalization/three_squares.ml:1174:4:JACOBI_P_DPRIME:0", {miz|!p d'. (((d' == 1) (mod 8) \/ (d' == 3) (mod 8)) /\ (2 * p == d' - 1) (mod d')
==> jacobi (p,d') = &1)
proof
  now [first]
    let p d' be num;
    assume (d' == 1) (mod 8) [hyp];
    assume (2 * p == d' - 1) (mod d') [hyp2];
    thus jacobi (p,d') = &1
    proof
      (d' == 1) (mod 4) [fact] by (FIRST_ASSUM
        ((o) ((o) ASSUME_TAC (MATCH_MP CONG_MOD_8_IMP_MOD_4))
           (check
              (fun th -> can (find_term (fun t -> t = `8`)) (concl th)))) THEN FIRST_ASSUM ACCEPT_TAC), hyp, hyp2;
      jacobi (2 * p,d') = jacobi (d' - 1,d') [fact2] by (FIRST_ASSUM
        ((o)
           ((o) ASSUME_TAC
              (MATCH_MP
                 (SPECL
                    [`2*p`; `d' - 1`; `d':num`]
                    JACOBI_CONG)))
           (check (fun th -> (concl th) = `(2*p == d' - 1) (mod d')`))) THEN FIRST_ASSUM ACCEPT_TAC), hyp, hyp2, fact;
      jacobi (2 * p,d') = jacobi (2,d') * jacobi (p,d')
      ==> jacobi (p,d') = &1 [sufficient] by (ASM_SIMP_TAC
        [JACOBI_M1_1MOD4; JACOBI_M1_3MOD4; JACOBI_2_1MOD8; JACOBI_2_3MOD8] THEN INT_ARITH_TAC), hyp, hyp2, fact, fact2;
    qed by MP_TAC
      (SPECL [`2`; `p:num`; `d':num`]
         JACOBI_LMUL), hyp, hyp2, fact, fact2, sufficient;
  end;
  now [second]
    let p d' be num;
    assume (d' == 3) (mod 8) [hyp3];
    assume (2 * p == d' - 1) (mod d') [hyp4];
    thus jacobi (p,d') = &1
    proof
      (d' == 3) (mod 4) [fact3] by (FIRST_ASSUM
        ((o) ((o) ASSUME_TAC (MATCH_MP CONG_MOD_8_IMP_MOD_4))
           (check
              (fun th -> can (find_term (fun t -> t = `8`)) (concl th)))) THEN FIRST_ASSUM ACCEPT_TAC), hyp3, hyp4;
      jacobi (2 * p,d') = jacobi (d' - 1,d') [fact4] by (FIRST_ASSUM
        ((o)
           ((o) ASSUME_TAC
              (MATCH_MP
                 (SPECL
                    [`2*p`; `d' - 1`; `d':num`]
                    JACOBI_CONG)))
           (check (fun th -> (concl th) = `(2*p == d' - 1) (mod d')`))) THEN FIRST_ASSUM ACCEPT_TAC), hyp3, hyp4, fact3;
      jacobi (2 * p,d') = jacobi (2,d') * jacobi (p,d')
      ==> jacobi (p,d') = &1 [sufficient2] by (ASM_SIMP_TAC
        [JACOBI_M1_1MOD4; JACOBI_M1_3MOD4; JACOBI_2_1MOD8; JACOBI_2_3MOD8] THEN INT_ARITH_TAC), hyp3, hyp4, fact3, fact4;
    qed by MP_TAC
      (SPECL [`2`; `p:num`; `d':num`]
         JACOBI_LMUL), hyp3, hyp4, fact3, fact4, sufficient2;
  end;
qed by REPEAT STRIP_TAC, first, second;
|miz}));;

let JACOBI_FLIP_1MOD4 = Miz3_inline.prove
 (`!p d':num.
     ODD p /\ ODD d' /\ coprime(p,d') /\ (p == 1) (mod 4)
     ==> jacobi(d', p) = jacobi(p, d')`,
  ("@binding:Autoformalization/three_squares.ml:1190:4:JACOBI_FLIP_1MOD4:0", {miz|!p d'. (ODD p /\ ODD d' /\ coprime (p,d') /\ (p == 1) (mod 4)
==> jacobi (d',p) = jacobi (p,d'))
proof
  let p d' be num;
  assume ODD p /\ ODD d' /\ coprime (p,d') /\ (p == 1) (mod 4) [hyp];
  ODD p [part] by MESON_TAC, hyp;
  ODD d' [part2] by MESON_TAC, hyp;
  coprime (p,d') [part3] by MESON_TAC, hyp;
  (p == 1) (mod 4) [part4] by MESON_TAC, hyp;
  now [sufficient3]
    let qp be num;
    assume p = 4 * qp + 1 [hyp2];
    thus jacobi (d',p) =
    -- &1 pow ((p - 1) DIV 2 * (d' - 1) DIV 2) * jacobi (p,d')
    ==> jacobi (d',p) = jacobi (p,d')
    proof
      (p - 1) DIV 2 = 2 * qp [first] by ASM_REWRITE_TAC [ARITH_RULE `((4 * qp + 1) - 1) DIV 2 = 2 * qp`], hyp2;
      jacobi (d',p) = -- &1 pow ((2 * qp) * (d' - 1) DIV 2) * jacobi (p,d')
      ==> jacobi (d',p) = jacobi (p,d') [second] by REWRITE_TAC [ARITH_RULE `(2 * qp) * m = 2 * (qp * m)`; INT_POW_NEG; EVEN_MULT; ARITH; INT_POW_ONE; INT_MUL_LID];
    qed by SUBGOAL_THEN `(p - 1) DIV 2 = 2 * qp` SUBST1_TAC, part, part2, part3, part4, hyp2, first, second;
  end;
  jacobi (d',p) =
  -- &1 pow ((p - 1) DIV 2 * (d' - 1) DIV 2) * jacobi (p,d')
  ==> jacobi (d',p) = jacobi (p,d') [sufficient2] by FIRST_ASSUM
    ((o) (X_CHOOSE_TAC `qp:num`) (MATCH_MP CONG_1_MOD_4)), part, part2, part3, part4, sufficient3;
  (ODD p /\ ODD d'
   ==> jacobi (d',p) =
       (if coprime (p,d')
        then -- &1 pow ((p - 1) DIV 2 * (d' - 1) DIV 2) * jacobi (p,d')
        else &0))
  ==> jacobi (d',p) = jacobi (p,d') [sufficient] by ASM_REWRITE_TAC [], part, part2, part3, part4, sufficient2;
qed by MP_TAC (SPECL [`p:num`; `d':num`] JACOBI_RECIPROCITY), part, part2, part3, part4, sufficient;
|miz}));;

let JACOBI_NEG_1MOD4 = Miz3_inline.prove
 (`!p d:num.
     ODD p /\ ODD d /\ coprime(p,d) /\
     (p == 1) (mod 4) /\ jacobi(p,d) = &1
     ==> jacobi(d * (p - 1),p) = &1`,
  ("@binding:Autoformalization/three_squares.ml:1204:4:JACOBI_NEG_1MOD4:0", {miz|!p d. (ODD p /\
ODD d /\
coprime (p,d) /\
(p == 1) (mod 4) /\
jacobi (p,d) = &1
==> jacobi (d * (p - 1),p) = &1)
proof
  let p d be num;
  assume ODD p /\
  ODD d /\
  coprime (p,d) /\
  (p == 1) (mod 4) /\
  jacobi (p,d) = &1 [hyp];
  jacobi (d,p) = jacobi (p,d) [first]
  proof
    ODD p /\ ODD d /\ coprime (p,d) /\ (p == 1) (mod 4) [sufficient4] by ASM_REWRITE_TAC [], hyp;
  qed by MATCH_MP_TAC JACOBI_FLIP_1MOD4, sufficient4;
  jacobi (d,p) = &1 [sufficient3] by SUBGOAL_THEN `jacobi(d,p) = jacobi(p,d)` SUBST1_TAC, hyp, first;
  jacobi (d,p) * &1 = &1 [sufficient2] by REWRITE_TAC [INT_MUL_RID], sufficient3;
  jacobi (d,p) * jacobi (p - 1,p) = &1 [sufficient] by ASM_SIMP_TAC [JACOBI_M1_1MOD4], hyp, sufficient2;
qed by REWRITE_TAC [JACOBI_LMUL], sufficient;
|miz}));;

let JACOBI_NEGATIVE_SQUARE = Miz3_inline.prove
 (`!p d:num.
     prime p /\ jacobi(d * (p - 1),p) = &1
     ==> ?x. (x EXP 2 + d == 0) (mod p)`,
  ("@binding:Autoformalization/three_squares.ml:1217:4:JACOBI_NEGATIVE_SQUARE:0", {miz|!p d.
    prime p /\ jacobi (d * (p - 1),p) = (int_of_num 1)
    ==> (?x. (x EXP 2 + d == 0) (num_mod p)) [1]
proof
  !d p.
      jacobi (d * (p - 1),p) = (int_of_num 1)
      ==> prime p
      ==> (?x. (x EXP 2 + d == 0) (num_mod p)) [2]
  proof
    let d p be num;
    assume jacobi (d * (p - 1),p) = (int_of_num 1) [3];
    assume prime p [4];
    num_divides p (d * (p - 1))
    ==> (int_of_num 1) =
    (if num_divides p (d * (p - 1))
     then (int_of_num 0)
     else if ?x. (x EXP 2 == d * (p - 1)) (num_mod p)
     then (int_of_num 1)
     else int_neg (int_of_num 1))
    ==> (?x. (x EXP 2 == d * (p - 1)) (num_mod p)) [5]
    proof
      assume num_divides p (d * (p - 1)) [6];
      (?x. (x EXP 2 == d * (p - 1)) (num_mod p))
      ==> (int_of_num 1) = (int_of_num 0)
      ==> (?x. (x EXP 2 == d * (p - 1)) (num_mod p)) [7]
      proof
        assume ?x. (x EXP 2 == d * (p - 1)) (num_mod p) [8];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,6,8;
      ~(?x. (x EXP 2 == d * (p - 1)) (num_mod p))
      ==> (int_of_num 1) = (int_of_num 0)
      ==> (?x. (x EXP 2 == d * (p - 1)) (num_mod p)) [9]
      proof
        assume ~(?x. (x EXP 2 == d * (p - 1)) (num_mod p)) [10];
        ~((int_of_num 1) = (int_of_num 0)) [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (INT_ARITH_TAC),4,3,6,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,6,10,11;
      (int_of_num 1) = (int_of_num 0)
      ==> (?x. (x EXP 2 == d * (p - 1)) (num_mod p)) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "?x:num. (x EXP 2 == d * (p - 1)) (mod p)")),4,3,6,7,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,6,12;
    ~num_divides p (d * (p - 1))
    ==> (int_of_num 1) =
    (if num_divides p (d * (p - 1))
     then (int_of_num 0)
     else if ?x. (x EXP 2 == d * (p - 1)) (num_mod p)
     then (int_of_num 1)
     else int_neg (int_of_num 1))
    ==> (?x. (x EXP 2 == d * (p - 1)) (num_mod p)) [13]
    proof
      assume ~num_divides p (d * (p - 1)) [14];
      (?x. (x EXP 2 == d * (p - 1)) (num_mod p))
      ==> (int_of_num 1) =
          (if ?x. (x EXP 2 == d * (p - 1)) (num_mod p)
           then (int_of_num 1)
           else int_neg (int_of_num 1))
      ==> (?x. (x EXP 2 == d * (p - 1)) (num_mod p)) [15]
      proof
        assume ?x. (x EXP 2 == d * (p - 1)) (num_mod p) [16];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,14,16;
      ~(?x. (x EXP 2 == d * (p - 1)) (num_mod p))
      ==> (int_of_num 1) =
          (if ?x. (x EXP 2 == d * (p - 1)) (num_mod p)
           then (int_of_num 1)
           else int_neg (int_of_num 1))
      ==> (?x. (x EXP 2 == d * (p - 1)) (num_mod p)) [17]
      proof
        assume ~(?x. (x EXP 2 == d * (p - 1)) (num_mod p)) [18];
        ~((int_of_num 1) = int_neg (int_of_num 1)) [19]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (INT_ARITH_TAC),4,3,14,18;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,14,18,19;
      (int_of_num 1) =
      (if ?x. (x EXP 2 == d * (p - 1)) (num_mod p)
       then (int_of_num 1)
       else int_neg (int_of_num 1))
      ==> (?x. (x EXP 2 == d * (p - 1)) (num_mod p)) [20]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "?x:num. (x EXP 2 == d * (p - 1)) (mod p)")),4,3,14,15,17;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,14,20;
    (int_of_num 1) =
    (if num_divides p (d * (p - 1))
     then (int_of_num 0)
     else if ?x. (x EXP 2 == d * (p - 1)) (num_mod p)
     then (int_of_num 1)
     else int_neg (int_of_num 1))
    ==> (?x. (x EXP 2 == d * (p - 1)) (num_mod p)) [21]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "p divides d * (p - 1)")),4,3,5,13;
    (prime p
    ==> jacobi (d * (p - 1),p) =
    (if num_divides p (d * (p - 1))
     then (int_of_num 0)
     else if ?x. (x EXP 2 == d * (p - 1)) (num_mod p)
     then (int_of_num 1)
     else int_neg (int_of_num 1)))
    ==> (?x. (x EXP 2 == d * (p - 1)) (num_mod p)) [22]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,3,21;
    ?x. (x EXP 2 == d * (p - 1)) (num_mod p) [23]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPECL [parse_term "d * (p - 1)"; parse_term "p:num"] JACOBI_PRIME)),4,3,22;
    !x.
    (x EXP 2 == d * (p - 1)) (num_mod p)
    ==> (?x. (x EXP 2 + d == 0) (num_mod p)) [24]
    proof
      let x be num;
      assume (x EXP 2 == d * (p - 1)) (num_mod p) [25];
      (x EXP 2 == d * (p - 1)) (num_mod p) /\ (d == d) (num_mod p) [26]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [CONG_REFL]),4,3,25;
      (x EXP 2 + d == d * (p - 1) + d) (num_mod p) [27]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC CONG_ADD),4,3,25,26;
      2 <= p ==> 1 <= p [28]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),4,3,25;
      (prime p ==> 2 <= p) ==> 1 <= p [29]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,25,28;
      1 <= p [30]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (SPEC (parse_term "p:num") PRIME_GE_2)),4,3,25,29;
      p - 1 + 1 = p [31]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC SUB_ADD),4,3,25,30;
      d * (p - 1 + 1) = d * p [32]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),4,3,25,31;
      d * (p - 1) + d * 1 = d * p [33]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM LEFT_ADD_DISTRIB]),4,3,25,32;
      d * (p - 1) + d = d * p [34] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV)
  [ARITH_RULE (parse_term "d = d * 1")]),4,3,25,33;
      num_divides p p [35]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [DIVIDES_REFL]),4,3,25;
      num_divides p (d * p) [36]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_LMUL),4,3,25,35;
      (d * p == 0) (num_mod p) [37]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [CONG_0_DIVIDES]),4,3,25,36;
      (d * (p - 1) + d == 0) (num_mod p) [38]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "d * (p - 1) + d = d * p:num") SUBST1_TAC),4,3,25,34,37;
      (x EXP 2 + d == d * (p - 1) + d) (num_mod p) /\
      (d * (p - 1) + d == 0) (num_mod p) [39]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,3,25,27,38;
      ?y. (x EXP 2 + d == y) (num_mod p) /\ (y == 0) (num_mod p) [40]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "d * (p - 1) + d:num")),4,3,25,39;
      (x EXP 2 + d == 0) (num_mod p) [41]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC CONG_TRANS),4,3,25,40;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "x:num")),4,3,25,41;
  qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "?x:num. (x EXP 2 == d * (p - 1)) (mod p)")
  STRIP_ASSUME_TAC),4,3,23,24;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let QR_MOD_P_1MOD4 = Miz3_inline.prove
 (`!p d:num.
     prime p /\ ODD d /\ coprime(p,d) /\
     (p == 1) (mod 4) /\ jacobi(p,d) = &1
     ==> ?x. (x EXP 2 + d == 0) (mod p)`,
  ("@binding:Autoformalization/three_squares.ml:1244:4:QR_MOD_P_1MOD4:0", {miz|!p d. (prime p /\
ODD d /\
coprime (p,d) /\
(p == 1) (mod 4) /\
jacobi (p,d) = &1
==> (exists x. (x EXP 2 + d == 0) (mod p)))
proof
  let p d be num;
  assume prime p /\
  ODD d /\
  coprime (p,d) /\
  (p == 1) (mod 4) /\
  jacobi (p,d) = &1 [hyp];
  ODD p [fact] by MATCH_MP_TAC ODD_OF_1MOD4, hyp;
  ODD p /\
  ODD d /\
  coprime (p,d) /\
  (p == 1) (mod 4) /\
  jacobi (p,d) = &1 [sufficient3] by ASM_REWRITE_TAC [], hyp, fact;
  jacobi (d * (p - 1),p) = &1 [sufficient2] by MATCH_MP_TAC JACOBI_NEG_1MOD4, sufficient3;
  prime p /\ jacobi (d * (p - 1),p) = &1 [sufficient] by ASM_REWRITE_TAC [], hyp, fact, sufficient2;
qed by MATCH_MP_TAC JACOBI_NEGATIVE_SQUARE, sufficient;
|miz}));;

let QR_MOD_P = Miz3_inline.prove
 (`!p d':num.
     prime p /\ ODD d' /\ coprime(p,d') /\
     (p == 1) (mod 4) /\
     ((d' == 1) (mod 8) \/ (d' == 3) (mod 8)) /\
     (2 * p == d' - 1) (mod d')
     ==> ?x. (x EXP 2 + d' == 0) (mod p)`,
  ("@binding:Autoformalization/three_squares.ml:1256:4:QR_MOD_P:0", {miz|!p d'. (prime p /\
ODD d' /\
coprime (p,d') /\
(p == 1) (mod 4) /\
((d' == 1) (mod 8) \/ (d' == 3) (mod 8)) /\
(2 * p == d' - 1) (mod d')
==> (exists x. (x EXP 2 + d' == 0) (mod p)))
proof
  now [first]
    let d' p be num;
    assume prime p [hyp];
    assume ODD d' [hyp2];
    assume coprime (p,d') [hyp3];
    assume (p == 1) (mod 4) [hyp4];
    assume (d' == 1) (mod 8) [hyp5];
    assume (2 * p == d' - 1) (mod d') [hyp6];
    thus exists x. (x EXP 2 + d' == 0) (mod p)
    proof
      prime p /\
      ODD d' /\
      coprime (p,d') /\
      (p == 1) (mod 4) /\
      jacobi (p,d') = &1 [sufficient] by ASM_SIMP_TAC [JACOBI_P_DPRIME], hyp, hyp2, hyp3, hyp4, hyp5, hyp6;
    qed by MATCH_MP_TAC QR_MOD_P_1MOD4, sufficient;
  end;
  now [second]
    let d' p be num;
    assume prime p [hyp7];
    assume ODD d' [hyp8];
    assume coprime (p,d') [hyp9];
    assume (p == 1) (mod 4) [hyp10];
    assume (d' == 3) (mod 8) [hyp11];
    assume (2 * p == d' - 1) (mod d') [hyp12];
    thus exists x. (x EXP 2 + d' == 0) (mod p)
    proof
      prime p /\
      ODD d' /\
      coprime (p,d') /\
      (p == 1) (mod 4) /\
      jacobi (p,d') = &1 [sufficient2] by ASM_SIMP_TAC [JACOBI_P_DPRIME], hyp7, hyp8, hyp9, hyp10, hyp11, hyp12;
    qed by MATCH_MP_TAC QR_MOD_P_1MOD4, sufficient2;
  end;
qed by REPEAT STRIP_TAC, first, second;
|miz}));;

let QR_LIFT_2P = Miz3_inline.prove
 (`!p d' x:num.
     ODD p /\ ODD d' /\ (x EXP 2 + d' == 0) (mod p)
     ==> ?z. (z EXP 2 + d' == 0) (mod (2 * p))`,
  ("@binding:Autoformalization/three_squares.ml:1267:4:QR_LIFT_2P:0", {miz|!p d' x.
    ODD p /\ ODD d' /\ (x EXP 2 + d' == 0) (num_mod p)
    ==> (?z. (z EXP 2 + d' == 0) (num_mod (2 * p))) [1]
proof
  !x d' p.
      (x EXP 2 + d' == 0) (num_mod p)
      ==> ODD d'
      ==> ODD p
      ==> (?z. (z EXP 2 + d' == 0) (num_mod (2 * p))) [2]
  proof
    let x d' p be num;
    assume (x EXP 2 + d' == 0) (num_mod p) [3];
    assume ODD d' [4];
    assume ODD p [5];
    ODD x ==> (?z. ODD z /\ (z == x) (num_mod p)) [6]
    proof
      assume ODD x [7];
      ODD x /\ (x == x) (num_mod p) [8]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [CONG_REFL]),5,4,3,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "x:num")),5,4,3,7,8;
    ~ODD x ==> (?z. ODD z /\ (z == x) (num_mod p)) [9]
    proof
      assume ~ODD x [10];
      ODD (x + p) /\ (x + p == x) (num_mod p) [11]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC
  [ODD_ADD; NUMBER_RULE (parse_term "!x p:num. (x + p == x) (mod p)")]),5,4,3,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "x + p:num")),5,4,3,10,11;
    ?z. ODD z /\ (z == x) (num_mod p) [12]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "ODD x")),5,4,3,6,9;
    !z.
    (z == x) (num_mod p)
    ==> ODD z
    ==> (?z. (z EXP 2 + d' == 0) (num_mod (2 * p))) [13]
    proof
      let z be num;
      assume (z == x) (num_mod p) [14];
      assume ODD z [15];
      ~ODD z = ~ODD d' [16]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,15,14;
      EVEN z = EVEN d' [17]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM NOT_ODD]),5,4,3,15,14,16;
      num_divides 2 (z EXP 2 + d') [18]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [DIVIDES_2; EVEN_ADD; EVEN_EXP; ARITH]),5,4,3,15,14,17;
      (z EXP 2 == x EXP 2) (num_mod p) [19]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [CONG_EXP]),5,4,3,15,14;
      (z EXP 2 == x EXP 2) (num_mod p) /\ (d' == d') (num_mod p) [20]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONG_REFL]),5,4,3,15,14,19;
      (z EXP 2 + d' == x EXP 2 + d') (num_mod p) [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONG_ADD),5,4,3,15,14,20;
      (z EXP 2 + d' == x EXP 2 + d') (num_mod p) /\
      (x EXP 2 + d' == 0) (num_mod p) [22]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,15,14,21;
      ?y. (z EXP 2 + d' == y) (num_mod p) /\ (y == 0) (num_mod p) [23]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "x EXP 2 + d'")),5,4,3,15,14,22;
      (z EXP 2 + d' == 0) (num_mod p) [24]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONG_TRANS),5,4,3,15,14,23;
      (z EXP 2 + d' == 0) (num_mod p) ==> num_divides p (z EXP 2 + d') [25]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [CONG_0_DIVIDES]),5,4,3,15,14;
      num_divides p (z EXP 2 + d') [26]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(z EXP 2 + d' == 0) (mod p)") MP_TAC),5,4,3,15,14,24,25;
      num_coprime (p,2) [27]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [COPRIME_2; GSYM NOT_EVEN; NOT_ODD]),5,4,3,15,14;
      num_coprime (2,p) [28]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COPRIME_SYM]),5,4,3,15,14,27;
      num_divides 2 (z EXP 2 + d') /\
      num_divides p (z EXP 2 + d') /\
      num_coprime (2,p) [29]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),5,4,3,15,14,18,26,28;
      num_divides (2 * p) (z EXP 2 + d') [30]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_MUL),5,4,3,15,14,29;
      (z EXP 2 + d' == 0) (num_mod (2 * p)) [31]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONG_0_DIVIDES]),5,4,3,15,14,30;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "z:num")),5,4,3,15,14,31;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?z. ODD z /\\ (z == x) (mod p)") STRIP_ASSUME_TAC),5,4,3,12,13;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let LEGENDRE_TAIL = Miz3_inline.prove
 (`!q d m x:num.
     (x EXP 2 + d == 0) (mod q) /\
     q + 1 = d * m /\
     1 < m /\ 1 <= d
     ==> ?u v w:int. u pow 2 + v pow 2 + w pow 2 = &m`,
  ("@binding:Autoformalization/three_squares.ml:1293:4:LEGENDRE_TAIL:0", {miz|!q d m x. ((x EXP 2 + d == 0) (mod q) /\ q + 1 = d * m /\ 1 < m /\ 1 <= d
==> (exists (u :int) v w. (u :int) pow 2 + v pow 2 + w pow 2 = &m))
proof
  let q d m x be num;
  assume (x EXP 2 + d == 0) (mod q) /\ q + 1 = d * m /\ 1 < m /\ 1 <= d [hyp];
  (x EXP 2 + d == 0) (mod q) [part] by MESON_TAC, hyp;
  q + 1 = d * m [part2] by MESON_TAC, hyp;
  1 < m [part3] by MESON_TAC, hyp;
  1 <= d [part4] by MESON_TAC, hyp;
  (&1 :int) < &m /\
  (&0 :int) < &d /\
  (exists x. (x pow 2 + &d == (&0 :int)) (mod (&d * &m - (&1 :int)))) [first]
  proof
    (&1 :int) < &m [branch] by (REWRITE_TAC [INT_OF_NUM_LT] THEN ASM_ARITH_TAC), part, part2, part3, part4;
    (&0 :int) < &d [branch2] by (REWRITE_TAC [INT_OF_NUM_LT] THEN ASM_ARITH_TAC), part, part2, part3, part4;
    exists x. (x pow 2 + &d == (&0 :int)) (mod (&d * &m - &1)) [branch3]
    proof
      take (&x :int);
      &d * &m - (&1 :int) = &q [first2] by (REWRITE_TAC
        [INT_OF_NUM_MUL;
        GSYM (ASSUME `q + 1 = d * m`);
        GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC), part, part2, part3, part4;
      (&x pow 2 + &d == (&0 :int)) (mod &q) [second]
      proof
        (x EXP 2 + d == 0) (mod q) ==> (&x pow 2 + &d == (&0 :int)) (mod &q) [sufficient2] by REWRITE_TAC [num_congruent; GSYM INT_OF_NUM_POW; GSYM INT_OF_NUM_ADD];
      qed by MATCH_MP_TAC, sufficient2, part;
    qed by SUBGOAL_THEN `&d * &m - &1:int = &q` SUBST1_TAC, part, part2, part3, part4, first2, second;
  qed by REPEAT CONJ_TAC, part, part2, part3, part4, branch, branch2, branch3;
  (exists (u :int) v w. (u :int) pow 2 + v pow 2 + w pow 2 = &m)
  ==> (exists (u :int) v w. (u :int) pow 2 + v pow 2 + w pow 2 = &m) [second2] by MESON_TAC [], part, part2, part3, part4;
  ((& :num->int)1 < (& :num->int)m /\
   (& :num->int)0 < (& :num->int)d /\
   (exists x.
        (x pow 2 + (& :num->int)d == (& :num->int)0)
        (mod ((& :num->int)d * (& :num->int)m - (& :num->int)1)))
   ==> (exists u v w. u pow 2 + v pow 2 + w pow 2 = (& :num->int)m))
  ==> (exists u v w. u pow 2 + v pow 2 + w pow 2 = (& :num->int)m) [sufficient] by ANTS_TAC, part, part2, part3, part4, first, second2;
qed by MP_TAC (SPECL [`&m:int`; `&d:int`] LEMMA_1_7_CONG), part, part2, part3, part4, sufficient;
|miz}));;

let LEGENDRE_TAIL_2P = Miz3_inline.prove
 (`!p d m:num.
     ODD p /\ ODD d /\
     (?x. (x EXP 2 + d == 0) (mod p)) /\
     2 * p + 1 = d * m /\
     1 < m
     ==> ?u v w:int. u pow 2 + v pow 2 + w pow 2 = &m`,
  ("@binding:Autoformalization/three_squares.ml:1315:4:LEGENDRE_TAIL_2P:0", {miz|!p d m. (ODD p /\
ODD d /\
(exists x. (x EXP 2 + d == 0) (mod p)) /\
2 * p + 1 = d * m /\
1 < m
==> (exists (u :int) v w. (u :int) pow 2 + v pow 2 + w pow 2 = &m))
proof
  now [sufficient]
    let x d p m be num;
    assume ODD p [hyp];
    assume ODD d [hyp2];
    assume (x EXP 2 + d == 0) (mod p) [hyp3];
    assume 2 * p + 1 = d * m [hyp4];
    assume 1 < m [hyp5];
    thus exists (u :int) v w. (u :int) pow 2 + v pow 2 + w pow 2 = &m
    proof
      (exists z. (z EXP 2 + d == 0) (mod (2 * p)))
      ==> (exists (u :int) v w. (u :int) pow 2 + v pow 2 + w pow 2 = &m) [sufficient3]
      proof
        assume exists z. (z EXP 2 + d == 0) (mod (2 * p)) [given];
        consider z such that (z EXP 2 + d == 0) (mod (2 * p)) [given_fact] by MESON_TAC, given;
        (exists m. d = SUC (2 * m)) ==> 1 <= d [sufficient6] by ARITH_TAC, hyp, hyp3, hyp4, hyp5, given_fact;
        1 <= d [sufficient5] by FIRST_X_ASSUM
          ((o) ((o) MP_TAC (REWRITE_RULE [ODD_EXISTS]))
             (check (fun th -> (concl th) = `ODD d`))), hyp, hyp2, hyp3, hyp4, hyp5, given_fact, sufficient6;
        (z EXP 2 + d == 0) (mod (2 * p)) /\
        2 * p + 1 = d * m /\
        1 < m /\
        1 <= d [sufficient4] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, given_fact, sufficient5;
      qed by MATCH_MP_TAC
        (SPECL
           [`2 * p`;
           `d:num`;
           `m:num`;
           `z:num`] LEGENDRE_TAIL), sufficient4;
      (ODD p /\ ODD d /\ (x EXP 2 + d == 0) (mod p)
       ==> (exists z. (z EXP 2 + d == 0) (mod (2 * p))))
      ==> (exists (u :int) v w. (u :int) pow 2 + v pow 2 + w pow 2 = &m) [sufficient2] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, sufficient3;
    qed by MP_TAC
      (SPECL [`p:num`; `d:num`; `x:num`]
         QR_LIFT_2P), hyp, hyp2, hyp3, hyp4, hyp5, sufficient2;
  end;
qed by REPEAT STRIP_TAC, sufficient;
|miz}));;

(* The remaining number theory (Dirichlet, the residue computation, the      *)
(* assembly of Lemma 1.9) is natural-number; only the explicitly &-coerced   *)
(* subterms touch the integers.                                              *)

(* ------------------------------------------------------------------------- *)
(* Dirichlet's theorem supplies the prime. For m = 8k+3 (the case needed for *)
(* Gauss's triangular theorem), choose a prime p = 4mj + (m-1)/2 = 4mj+4k+1  *)
(* (Dirichlet: the residue 4k+1 is coprime to the modulus 4m), and set d' =  *)
(* 8j+1. Then d'm - 1 = 2p, d' = 1 (mod 8), p = 1 (mod 4), and the           *)
(* reciprocity computation above makes -d' a quadratic residue mod 2p, so    *)
(* Lemma 1.7 represents m as a sum of three squares.                         *)
(* ------------------------------------------------------------------------- *)

let COPRIME_DIRICHLET = Miz3_inline.prove
 (`!a b c:num. ODD a /\ c * b = 2 * a + 1 ==> coprime(a,4 * b)`,
  ("@binding:Autoformalization/three_squares.ml:1345:4:COPRIME_DIRICHLET:0", {miz|forall a b c. ODD a /\ c * b = 2 * a + 1 ==> coprime (a,4 * b)
proof
  let a b c be num;
  assume ODD a /\ c * b = 2 * a + 1 [hyp];
  coprime (a,4) /\ coprime (a,b) [sufficient]
  proof
    thus coprime (a,4) by (REWRITE_TAC [ARITH_RULE `4 = 2 * 2`; COPRIME_RMUL; COPRIME_2] THEN ASM_REWRITE_TAC [GSYM NOT_EVEN]), hyp;
    thus coprime (a,b)
    proof
      a * c - b * 2 = 1 \/ b * c - a * 2 = 1 [sufficient3] by (DISJ2_TAC THEN ASM_ARITH_TAC), hyp;
      exists x y. a * x - b * y = 1 \/ b * x - a * y = 1 [sufficient2] by MAP_EVERY EXISTS_TAC [`c:num`; `2`], hyp, sufficient3;
    qed by REWRITE_TAC [COPRIME_BEZOUT], sufficient2;
  end;
qed by REWRITE_TAC [COPRIME_RMUL], sufficient;
|miz}));;

let DIRICHLET_PRIME_CONG = Miz3_inline.prove
 (`!m a:num. 1 < m /\ coprime(a,m)
            ==> ?p. prime p /\ (p == a) (mod m)`,
  ("@binding:Autoformalization/three_squares.ml:1353:4:DIRICHLET_PRIME_CONG:0", {miz|forall m a.
    1 < m /\ coprime (a,m) ==> (exists p. prime p /\ (p == a) (mod m))
proof
  let m a be num;
  assume 1 < m /\ coprime (a,m) [hyp];
  1 <= m /\ coprime (a,m) [first] by (ASM_REWRITE_TAC [] THEN ASM_ARITH_TAC), hyp;
  INFINITE {p | prime p /\ (p == a) (mod m)}
  ==> (exists p. prime p /\ (p == a) (mod m)) [second] by (DISCH_THEN ((o) MP_TAC (MATCH_MP INFINITE_NONEMPTY)) THEN REWRITE_TAC [GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM]), hyp;
  (1 <= m /\ coprime (a,m)
   ==> INFINITE {p | prime p /\ (p == a) (mod m)})
  ==> (exists p. prime p /\ (p == a) (mod m)) [sufficient] by ANTS_TAC, hyp, first, second;
qed by MP_TAC (SPECL [`m:num`; `a:num`] DIRICHLET), hyp, sufficient;
|miz}));;

let DIRICHLET_PRIME = Miz3_inline.prove
 (`!k:num. ?p. prime p /\ (p == 4 * k + 1) (mod (4 * (8 * k + 3)))`,
  ("@binding:Autoformalization/three_squares.ml:1362:4:DIRICHLET_PRIME:0", {miz|forall k. exists p. prime p /\ (p == 4 * k + 1) (mod (4 * (8 * k + 3)))
proof
  let k be num;
  1 < 4 * (8 * k + 3) /\ coprime (4 * k + 1,4 * (8 * k + 3)) [sufficient]
  proof
    thus 1 < 4 * (8 * k + 3) by ARITH_TAC;
    thus coprime (4 * k + 1,4 * (8 * k + 3))
    proof
      ODD (4 * k + 1) /\ 1 * (8 * k + 3) = 2 * (4 * k + 1) + 1 [sufficient2] by (REWRITE_TAC [ODD_ADD; ODD_MULT; ARITH] THEN ARITH_TAC);
    qed by MATCH_MP_TAC
      (SPECL [`4*k+1`; `8*k+3`; `1`]
         COPRIME_DIRICHLET), sufficient2;
  end;
qed by MATCH_MP_TAC DIRICHLET_PRIME_CONG, sufficient;
|miz}));;

let COPRIME_FROM_MULTP1 = (Miz3_inline.theorem "@binding:Autoformalization/three_squares.ml:1369:4:COPRIME_FROM_MULTP1:0" {miz|forall p c d m. prime p /\ c * p + 1 = d * m ==> coprime (p,d) by NUMBER_RULE;
|miz});;

(* ========================================================================= *)
(* Legendre/Gauss three squares for n = 3 (mod 8): every 8k+3 is a sum of    *)
(* three squares (Nathanson Lemma 1.9, c = 1 case), assembled from           *)
(* Dirichlet, quadratic reciprocity, the residue lift to mod 2p, and Lemma   *)
(* 1.7.                                                                      *)
(* ========================================================================= *)

let THREE_SQ_3MOD8 = Miz3_inline.prove
 (`!k:num. ?u v w:int. u pow 2 + v pow 2 + w pow 2 = &(8 * k + 3)`,
  ("@binding:Autoformalization/three_squares.ml:1379:4:THREE_SQ_3MOD8:0", {miz|!k. (exists (u :int) v w. (u :int) pow 2 + v pow 2 + w pow 2 = &(8 * k + 3))
proof
  let k be num;
  now [sufficient2]
    let p be num;
    assume prime p [hyp];
    assume (p == 4 * k + 1) (mod (4 * (8 * k + 3))) [hyp2];
    thus exists (u :int) v w. (u :int) pow 2 + v pow 2 + w pow 2 = &(8 * k + 3)
    proof
      exists j. p = 4 * (8 * k + 3) * j + 4 * k + 1 [first]
      proof
        4 * k + 1 < 4 * (8 * k + 3) [first2] by ARITH_TAC, hyp, hyp2;
        ((p == 4 * k + 1) (mod (4 * (8 * k + 3))) <=>
         (exists q. p = q * 4 * (8 * k + 3) + 4 * k + 1))
        ==> (exists j. p = 4 * (8 * k + 3) * j + 4 * k + 1) [second]
        proof
          forall q.
              p = q * 4 * (8 * k + 3) + 4 * k + 1
              ==> p = 4 * (8 * k + 3) * q + 4 * k + 1 [sufficient5] by ARITH_TAC, hyp, hyp2;
          (exists q. p = q * 4 * (8 * k + 3) + 4 * k + 1)
          ==> (exists j. p = 4 * (8 * k + 3) * j + 4 * k + 1) [sufficient4] by MATCH_MP_TAC MONO_EXISTS, sufficient5;
        qed by ASM_REWRITE_TAC [], hyp, hyp2, sufficient4;
        (4 * k + 1 < 4 * (8 * k + 3)
         ==> ((p == 4 * k + 1) (mod (4 * (8 * k + 3))) <=>
              (exists q. p = q * 4 * (8 * k + 3) + 4 * k + 1)))
        ==> (exists j. p = 4 * (8 * k + 3) * j + 4 * k + 1) [sufficient3] by ANTS_TAC, hyp, hyp2, first2, second;
      qed by MP_TAC
        (SPECL [`4*(8*k+3)`; `4*k+1`; `p:num`]
           CONG_CASE), hyp, hyp2, sufficient3;
      now [second2]
        let j be num;
        assume p = 4 * (8 * k + 3) * j + 4 * k + 1 [hyp3];
        thus exists (u :int) v w. (u :int) pow 2 + v pow 2 + w pow 2 = &(8 * k + 3)
        proof
          set d' = 8 * j + 1 [definition];
          8 * j + 1 = d' [fold] by SYM, definition;
          set m = 8 * k + 3 [definition2];
          8 * k + 3 = m [fold2] by SYM, definition2;
          (p == 4 * k + 1) (mod (4 * m)) [given2] by SUBS, fold2, hyp2;
          p = 4 * m * j + 4 * k + 1 [given3] by SUBS, fold2, hyp3;
          2 * p = d' * m - 1 /\ 2 * p + 1 = d' * m [first3]
          proof
            p = 4 * m * j + 4 * k + 1 ==> 2 * p = d' * m - 1 /\ 2 * p + 1 = d' * m [sufficient6] by (MAP_EVERY EXPAND_TAC ["d'"; "m"] THEN ARITH_TAC), hyp, given2, fold, fold2;
          qed by MATCH_MP_TAC, sufficient6, given3;
          now [second3]
            assume 2 * p = d' * m - 1 [hyp4];
            assume 2 * p + 1 = d' * m [hyp5];
            thus exists (u :int) v w. (u :int) pow 2 + v pow 2 + w pow 2 = &m
            proof
              (d' == 1) (mod 8) [fact]
              proof
                (8 * j + 1 == 1) (mod 8) [sufficient14] by (REWRITE_TAC [CONG; ARITH_RULE `8*j+1 = j*8+1`] THEN SIMP_TAC [MOD_MULT_ADD]), hyp, given2, given3, fold, fold2, hyp4, hyp5;
              qed by EXPAND_TAC "d'", hyp, given2, given3, fold, fold2, hyp4, hyp5, sufficient14;
              ODD d' [fact2] by (EXPAND_TAC "d'" THEN REWRITE_TAC [ODD_ADD; ODD_MULT; ARITH]), hyp, given2, given3, fold, fold2, hyp4, hyp5, fact;
              (p == 1) (mod 4) [fact3] by (ASM_REWRITE_TAC [CONG; ARITH_RULE `4*m*j+4*k+1 = (m*j+k)*4+1`] THEN SIMP_TAC [MOD_MULT_ADD]), hyp, given2, given3, fold, fold2, hyp4, hyp5, fact, fact2;
              ODD p [fact4] by ASM_REWRITE_TAC
                [ARITH_RULE `4*m*j+4*k+1 = 2*(2*m*j+2*k)+1`;
                ODD_ADD;
                ODD_MULT;
                ARITH], hyp, given2, given3, fold, fold2, hyp4, hyp5, fact, fact2, fact3;
              (2 * p == d' - 1) (mod d') [fact5]
              proof
                d' divides d' [sufficient13] by REWRITE_TAC [DIVIDES_REFL];
                d' divides d' * m [sufficient12] by MATCH_MP_TAC DIVIDES_RMUL, sufficient13;
                d' divides 2 * p + 1 [sufficient11] by REWRITE_TAC [ASSUME `2 * p + 1 = d' * m`], sufficient12;
                d' = 0 /\ 2 * p = 0 \/ d' divides 2 * p + 1 [sufficient10] by DISJ2_TAC, hyp, given2, given3, fold, fold2, hyp4, hyp5, fact, fact2, fact3, fact4, sufficient11;
              qed by REWRITE_TAC [CONG_MINUS1], sufficient10;
              coprime (p,d') [fact6]
              proof
                prime p /\ 2 * p + 1 = d' * m [sufficient9] by ASM_REWRITE_TAC [], hyp, given2, given3, fold, fold2, hyp4, hyp5, fact, fact2, fact3, fact4, fact5;
              qed by MATCH_MP_TAC
                (SPECL
                   [`p:num`;
                   `2`;
                   `d':num`;
                   `m:num`] COPRIME_FROM_MULTP1), sufficient9;
              1 < m [sufficient8] by (MAP_EVERY EXPAND_TAC ["d'"; "m"] THEN ARITH_TAC), hyp, given2, given3, fold, fold2, hyp4, hyp5, fact, fact2, fact3, fact4, fact5, fact6;
              ODD p /\
              ODD d' /\
              (exists x. (x EXP 2 + d' == 0) (mod p)) /\
              2 * p + 1 = d' * m /\
              1 < m [sufficient7] by ASM_SIMP_TAC [QR_MOD_P], hyp, given2, given3, fold, fold2, hyp4, hyp5, fact, fact2, fact3, fact4, fact5, fact6, sufficient8;
            qed by MATCH_MP_TAC
              (SPECL [`p:num`; `d':num`; `m:num`]
                 LEGENDRE_TAIL_2P), sufficient7;
          end;
          exists (u :int) v w. (u :int) pow 2 + v pow 2 + w pow 2 = &m [result] by SUBGOAL_THEN `2 * p = d' * m - 1 /\ 2 * p + 1 = d' * m`
            STRIP_ASSUME_TAC, hyp, given2, given3, fold, fold2, first3, second3;
        qed by SUBS, definition2, result;
      end;
    qed by SUBGOAL_THEN `?j. p = 4*(8*k+3)*j + (4*k+1)`
      (X_CHOOSE_TAC `j:num`), hyp, hyp2, first, second2;
  end;
  (exists p. prime p /\ (p == 4 * k + 1) (mod (4 * (8 * k + 3))))
  ==> (exists (u :int) v w.
           (u :int) pow 2 + v pow 2 + w pow 2 = &(8 * k + 3)) [sufficient] by DISCH_THEN (X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC), sufficient2;
qed by MP_TAC (SPEC `k:num` DIRICHLET_PRIME), sufficient;
|miz}));;

(* ========================================================================= *)
(* Supporting results for the full Legendre three-square theorem.            *)
(* (1) THREE_SQ_3MOD8_NUM: the natural-number form of THREE_SQ_3MOD8.        *)
(* (2) The easy "impossibility" direction: 4^a(8m+7) is never a sum of three *)
(*     squares (squares are 0,1,4 mod 8, so a sum of three is never 7 mod 8; *)
(*     and 4 | a sum of three squares forces all three even, giving          *)
(*     descent).                                                             *)
(* (3) THREE_SQ_DOUBLE: if n is a sum of three squares then so is 4n. These  *)
(* feed the strict iff (?u v w. u^2+v^2+w^2 = n) <=> ~(?a m. n=4^a(8m+7)).   *)
(* ========================================================================= *)

let THREE_SQ_INT_TO_NUM = Miz3_inline.prove
 (`!n:num.
     (?u v w:int. u pow 2 + v pow 2 + w pow 2 = &n)
     ==> (?x y z:num. x EXP 2 + y EXP 2 + z EXP 2 = n)`,
  ("@binding:Autoformalization/three_squares.ml:1436:4:THREE_SQ_INT_TO_NUM:0", {miz|!n.
    (?u v w.
         int_add (int_pow u 2) (int_add (int_pow v 2) (int_pow w 2)) =
         (int_of_num n))
    ==> (?x y z. x EXP 2 + y EXP 2 + z EXP 2 = n) [1]
proof
  let n be num;
  !u v w.
      int_add (int_pow u 2) (int_add (int_pow v 2) (int_pow w 2)) =
      (int_of_num n)
      ==> (?x y z. x EXP 2 + y EXP 2 + z EXP 2 = n) [2]
  proof
    let u v w be int;
    assume int_add (int_pow u 2) (int_add (int_pow v 2) (int_pow w 2)) =
           (int_of_num n) [3];
    int_add (int_pow (int_abs u) 2)
    (int_add (int_pow (int_abs v) 2) (int_pow (int_abs w) 2)) =
    (int_of_num n) [4]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_POW2_ABS]),3,3;
    int_add (int_pow (int_of_num (num_of_int (int_abs u))) 2)
    (int_add (int_pow (int_of_num (num_of_int (int_abs v))) 2)
    (int_pow (int_of_num (num_of_int (int_abs w))) 2)) =
    (int_of_num n) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [INT_OF_NUM_OF_INT; INT_ABS_POS]),3,4;
    num_of_int (int_abs u) EXP 2 +
    num_of_int (int_abs v) EXP 2 +
    num_of_int (int_abs w) EXP 2 =
    n [6]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_POW]),3,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "num_of_int(abs u)";
  parse_term "num_of_int(abs v)";
  parse_term "num_of_int(abs w)"]),3,6;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "u:int")
     (X_CHOOSE_THEN (parse_term "v:int") (X_CHOOSE_TAC (parse_term "w:int"))))),2;
|miz}));;

let THREE_SQ_3MOD8_NUM = Miz3_inline.prove
 (`!k:num. ?u v w:num. u EXP 2 + v EXP 2 + w EXP 2 = 8 * k + 3`,
  ("@binding:Autoformalization/three_squares.ml:1450:4:THREE_SQ_3MOD8_NUM:0", {miz|forall k. exists u v w. u EXP 2 + v EXP 2 + w EXP 2 = 8 * k + 3
proof
  let k be num;
  exists (u :int) v w. (u :int) pow 2 + v pow 2 + w pow 2 = &(8 * k + 3) [sufficient] by REWRITE_TAC [THREE_SQ_3MOD8];
qed by MATCH_MP_TAC THREE_SQ_INT_TO_NUM, sufficient;
|miz}));;

let SQUARE_MOD_8 = Miz3_inline.prove
 (`!n. (n EXP 2 == 0) (mod 8) \/
       (n EXP 2 == 1) (mod 8) \/
       (n EXP 2 == 4) (mod 8)`,
  ("@binding:Autoformalization/three_squares.ml:1455:4:SQUARE_MOD_8:0", {miz|!n. ((n EXP 2 == 0) (mod 8) \/
(n EXP 2 == 1) (mod 8) \/
(n EXP 2 == 4) (mod 8))
proof
  let n be num;
  7 EXP 2 MOD 8 = 0 MOD 8 \/
  7 EXP 2 MOD 8 = 1 MOD 8 \/
  7 EXP 2 MOD 8 = 4 MOD 8 [branch] by CONV_TAC NUM_REDUCE_CONV;
  6 EXP 2 MOD 8 = 0 MOD 8 \/
  6 EXP 2 MOD 8 = 1 MOD 8 \/
  6 EXP 2 MOD 8 = 4 MOD 8 [branch2] by CONV_TAC NUM_REDUCE_CONV;
  5 EXP 2 MOD 8 = 0 MOD 8 \/
  5 EXP 2 MOD 8 = 1 MOD 8 \/
  5 EXP 2 MOD 8 = 4 MOD 8 [branch3] by CONV_TAC NUM_REDUCE_CONV;
  4 EXP 2 MOD 8 = 0 MOD 8 \/
  4 EXP 2 MOD 8 = 1 MOD 8 \/
  4 EXP 2 MOD 8 = 4 MOD 8 [branch4] by CONV_TAC NUM_REDUCE_CONV;
  3 EXP 2 MOD 8 = 0 MOD 8 \/
  3 EXP 2 MOD 8 = 1 MOD 8 \/
  3 EXP 2 MOD 8 = 4 MOD 8 [branch5] by CONV_TAC NUM_REDUCE_CONV;
  2 EXP 2 MOD 8 = 0 MOD 8 \/
  2 EXP 2 MOD 8 = 1 MOD 8 \/
  2 EXP 2 MOD 8 = 4 MOD 8 [branch6] by CONV_TAC NUM_REDUCE_CONV;
  1 EXP 2 MOD 8 = 0 MOD 8 \/
  1 EXP 2 MOD 8 = 1 MOD 8 \/
  1 EXP 2 MOD 8 = 4 MOD 8 [branch7] by CONV_TAC NUM_REDUCE_CONV;
  0 EXP 2 MOD 8 = 0 MOD 8 \/
  0 EXP 2 MOD 8 = 1 MOD 8 \/
  0 EXP 2 MOD 8 = 4 MOD 8 [branch8] by CONV_TAC NUM_REDUCE_CONV;
  n MOD 8 = 7 \/
  n MOD 8 = 6 \/
  n MOD 8 = 5 \/
  n MOD 8 = 4 \/
  n MOD 8 = 3 \/
  n MOD 8 = 2 \/
  n MOD 8 = 1 \/
  n MOD 8 = 0
  ==> (n MOD 8) EXP 2 MOD 8 = 0 MOD 8 \/
      (n MOD 8) EXP 2 MOD 8 = 1 MOD 8 \/
      (n MOD 8) EXP 2 MOD 8 = 4 MOD 8 [sufficient6] by DISCH_THEN (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC), branch, branch2, branch3, branch4, branch5, branch6, branch7, branch8;
  n MOD 8 < 8
  ==> (n MOD 8) EXP 2 MOD 8 = 0 MOD 8 \/
      (n MOD 8) EXP 2 MOD 8 = 1 MOD 8 \/
      (n MOD 8) EXP 2 MOD 8 = 4 MOD 8 [sufficient5] by SIMP_TAC
    [LT;
    ARITH;
    ARITH_RULE `~(m = 0) ==> (n < m <=> n = m - 1 \/ n < m - 1)`], sufficient6;
  n = n DIV 8 * 8 + n MOD 8 /\ n MOD 8 < 8
  ==> (n MOD 8) EXP 2 MOD 8 = 0 MOD 8 \/
      (n MOD 8) EXP 2 MOD 8 = 1 MOD 8 \/
      (n MOD 8) EXP 2 MOD 8 = 4 MOD 8 [sufficient4] by DISCH_THEN ((o) MP_TAC CONJUNCT2), sufficient5;
  (~(8 = 0) ==> n = n DIV 8 * 8 + n MOD 8 /\ n MOD 8 < 8)
  ==> (n MOD 8) EXP 2 MOD 8 = 0 MOD 8 \/
      (n MOD 8) EXP 2 MOD 8 = 1 MOD 8 \/
      (n MOD 8) EXP 2 MOD 8 = 4 MOD 8 [sufficient3] by REWRITE_TAC [ARITH], sufficient4;
  (n MOD 8) EXP 2 MOD 8 = 0 MOD 8 \/
  (n MOD 8) EXP 2 MOD 8 = 1 MOD 8 \/
  (n MOD 8) EXP 2 MOD 8 = 4 MOD 8 [sufficient2] by MP_TAC (SPECL [`n:num`; `8`] DIVISION), sufficient3;
  n EXP 2 MOD 8 = 0 MOD 8 \/
  n EXP 2 MOD 8 = 1 MOD 8 \/
  n EXP 2 MOD 8 = 4 MOD 8 [sufficient] by ONCE_REWRITE_TAC [GSYM MOD_EXP_MOD], sufficient2;
qed by SIMP_TAC [CONG; ARITH_EQ], sufficient;
|miz}));;

let THREE_SQUARES_MOD_8 = Miz3_inline.prove
 (`!x y z. ~((x EXP 2 + y EXP 2 + z EXP 2 == 7) (mod 8))`,
  ("@binding:Autoformalization/three_squares.ml:1467:4:THREE_SQUARES_MOD_8:0", {miz|forall x y z. ~(x EXP 2 + y EXP 2 + z EXP 2 == 7) (mod 8)
proof
  let x y z be num;
  (0 + 0 + 0 == 7) (mod 8) ==> false [branch]
  proof
    ~(0 == 7) (mod 8) [sufficient3] by (CONV_TAC (RAND_CONV CONG_CONV) THEN REWRITE_TAC []);
  qed by CONV_TAC NUM_REDUCE_CONV, sufficient3;
  (0 + 0 + 1 == 7) (mod 8) ==> false [branch2]
  proof
    ~(1 == 7) (mod 8) [sufficient4] by (CONV_TAC (RAND_CONV CONG_CONV) THEN REWRITE_TAC []);
  qed by CONV_TAC NUM_REDUCE_CONV, sufficient4;
  (0 + 0 + 4 == 7) (mod 8) ==> false [branch3]
  proof
    ~(4 == 7) (mod 8) [sufficient5] by (CONV_TAC (RAND_CONV CONG_CONV) THEN REWRITE_TAC []);
  qed by CONV_TAC NUM_REDUCE_CONV, sufficient5;
  (0 + 1 + 0 == 7) (mod 8) ==> false [branch4]
  proof
    ~(1 == 7) (mod 8) [sufficient6] by (CONV_TAC (RAND_CONV CONG_CONV) THEN REWRITE_TAC []);
  qed by CONV_TAC NUM_REDUCE_CONV, sufficient6;
  (0 + 1 + 1 == 7) (mod 8) ==> false [branch5]
  proof
    ~(2 == 7) (mod 8) [sufficient7] by (CONV_TAC (RAND_CONV CONG_CONV) THEN REWRITE_TAC []);
  qed by CONV_TAC NUM_REDUCE_CONV, sufficient7;
  (0 + 1 + 4 == 7) (mod 8) ==> false [branch6]
  proof
    ~(5 == 7) (mod 8) [sufficient8] by (CONV_TAC (RAND_CONV CONG_CONV) THEN REWRITE_TAC []);
  qed by CONV_TAC NUM_REDUCE_CONV, sufficient8;
  (0 + 4 + 0 == 7) (mod 8) ==> false [branch7]
  proof
    ~(4 == 7) (mod 8) [sufficient9] by (CONV_TAC (RAND_CONV CONG_CONV) THEN REWRITE_TAC []);
  qed by CONV_TAC NUM_REDUCE_CONV, sufficient9;
  (0 + 4 + 1 == 7) (mod 8) ==> false [branch8]
  proof
    ~(5 == 7) (mod 8) [sufficient10] by (CONV_TAC (RAND_CONV CONG_CONV) THEN REWRITE_TAC []);
  qed by CONV_TAC NUM_REDUCE_CONV, sufficient10;
  (0 + 4 + 4 == 7) (mod 8) ==> false [branch9]
  proof
    ~(8 == 7) (mod 8) [sufficient11] by (CONV_TAC (RAND_CONV CONG_CONV) THEN REWRITE_TAC []);
  qed by CONV_TAC NUM_REDUCE_CONV, sufficient11;
  (1 + 0 + 0 == 7) (mod 8) ==> false [branch10]
  proof
    ~(1 == 7) (mod 8) [sufficient12] by (CONV_TAC (RAND_CONV CONG_CONV) THEN REWRITE_TAC []);
  qed by CONV_TAC NUM_REDUCE_CONV, sufficient12;
  (1 + 0 + 1 == 7) (mod 8) ==> false [branch11]
  proof
    ~(2 == 7) (mod 8) [sufficient13] by (CONV_TAC (RAND_CONV CONG_CONV) THEN REWRITE_TAC []);
  qed by CONV_TAC NUM_REDUCE_CONV, sufficient13;
  (1 + 0 + 4 == 7) (mod 8) ==> false [branch12]
  proof
    ~(5 == 7) (mod 8) [sufficient14] by (CONV_TAC (RAND_CONV CONG_CONV) THEN REWRITE_TAC []);
  qed by CONV_TAC NUM_REDUCE_CONV, sufficient14;
  (1 + 1 + 0 == 7) (mod 8) ==> false [branch13]
  proof
    ~(2 == 7) (mod 8) [sufficient15] by (CONV_TAC (RAND_CONV CONG_CONV) THEN REWRITE_TAC []);
  qed by CONV_TAC NUM_REDUCE_CONV, sufficient15;
  (1 + 1 + 1 == 7) (mod 8) ==> false [branch14]
  proof
    ~(3 == 7) (mod 8) [sufficient16] by (CONV_TAC (RAND_CONV CONG_CONV) THEN REWRITE_TAC []);
  qed by CONV_TAC NUM_REDUCE_CONV, sufficient16;
  (1 + 1 + 4 == 7) (mod 8) ==> false [branch15]
  proof
    ~(6 == 7) (mod 8) [sufficient17] by (CONV_TAC (RAND_CONV CONG_CONV) THEN REWRITE_TAC []);
  qed by CONV_TAC NUM_REDUCE_CONV, sufficient17;
  (1 + 4 + 0 == 7) (mod 8) ==> false [branch16]
  proof
    ~(5 == 7) (mod 8) [sufficient18] by (CONV_TAC (RAND_CONV CONG_CONV) THEN REWRITE_TAC []);
  qed by CONV_TAC NUM_REDUCE_CONV, sufficient18;
  (1 + 4 + 1 == 7) (mod 8) ==> false [branch17]
  proof
    ~(6 == 7) (mod 8) [sufficient19] by (CONV_TAC (RAND_CONV CONG_CONV) THEN REWRITE_TAC []);
  qed by CONV_TAC NUM_REDUCE_CONV, sufficient19;
  (1 + 4 + 4 == 7) (mod 8) ==> false [branch18]
  proof
    ~(9 == 7) (mod 8) [sufficient20] by (CONV_TAC (RAND_CONV CONG_CONV) THEN REWRITE_TAC []);
  qed by CONV_TAC NUM_REDUCE_CONV, sufficient20;
  (4 + 0 + 0 == 7) (mod 8) ==> false [branch19]
  proof
    ~(4 == 7) (mod 8) [sufficient21] by (CONV_TAC (RAND_CONV CONG_CONV) THEN REWRITE_TAC []);
  qed by CONV_TAC NUM_REDUCE_CONV, sufficient21;
  (4 + 0 + 1 == 7) (mod 8) ==> false [branch20]
  proof
    ~(5 == 7) (mod 8) [sufficient22] by (CONV_TAC (RAND_CONV CONG_CONV) THEN REWRITE_TAC []);
  qed by CONV_TAC NUM_REDUCE_CONV, sufficient22;
  (4 + 0 + 4 == 7) (mod 8) ==> false [branch21]
  proof
    ~(8 == 7) (mod 8) [sufficient23] by (CONV_TAC (RAND_CONV CONG_CONV) THEN REWRITE_TAC []);
  qed by CONV_TAC NUM_REDUCE_CONV, sufficient23;
  (4 + 1 + 0 == 7) (mod 8) ==> false [branch22]
  proof
    ~(5 == 7) (mod 8) [sufficient24] by (CONV_TAC (RAND_CONV CONG_CONV) THEN REWRITE_TAC []);
  qed by CONV_TAC NUM_REDUCE_CONV, sufficient24;
  (4 + 1 + 1 == 7) (mod 8) ==> false [branch23]
  proof
    ~(6 == 7) (mod 8) [sufficient25] by (CONV_TAC (RAND_CONV CONG_CONV) THEN REWRITE_TAC []);
  qed by CONV_TAC NUM_REDUCE_CONV, sufficient25;
  (4 + 1 + 4 == 7) (mod 8) ==> false [branch24]
  proof
    ~(9 == 7) (mod 8) [sufficient26] by (CONV_TAC (RAND_CONV CONG_CONV) THEN REWRITE_TAC []);
  qed by CONV_TAC NUM_REDUCE_CONV, sufficient26;
  (4 + 4 + 0 == 7) (mod 8) ==> false [branch25]
  proof
    ~(8 == 7) (mod 8) [sufficient27] by (CONV_TAC (RAND_CONV CONG_CONV) THEN REWRITE_TAC []);
  qed by CONV_TAC NUM_REDUCE_CONV, sufficient27;
  (4 + 4 + 1 == 7) (mod 8) ==> false [branch26]
  proof
    ~(9 == 7) (mod 8) [sufficient28] by (CONV_TAC (RAND_CONV CONG_CONV) THEN REWRITE_TAC []);
  qed by CONV_TAC NUM_REDUCE_CONV, sufficient28;
  (4 + 4 + 4 == 7) (mod 8) ==> false [branch27]
  proof
    ~(12 == 7) (mod 8) [sufficient29] by (CONV_TAC (RAND_CONV CONG_CONV) THEN REWRITE_TAC []);
  qed by CONV_TAC NUM_REDUCE_CONV, sufficient29;
  ~((x EXP 2 == 0) (mod 8) /\
    (y EXP 2 == 0) (mod 8) /\
    (z EXP 2 == 0) (mod 8) /\
    (x EXP 2 + y EXP 2 + z EXP 2 == 7) (mod 8) \/
    (x EXP 2 == 0) (mod 8) /\
    (y EXP 2 == 0) (mod 8) /\
    (z EXP 2 == 1) (mod 8) /\
    (x EXP 2 + y EXP 2 + z EXP 2 == 7) (mod 8) \/
    (x EXP 2 == 0) (mod 8) /\
    (y EXP 2 == 0) (mod 8) /\
    (z EXP 2 == 4) (mod 8) /\
    (x EXP 2 + y EXP 2 + z EXP 2 == 7) (mod 8) \/
    (x EXP 2 == 0) (mod 8) /\
    (y EXP 2 == 1) (mod 8) /\
    (z EXP 2 == 0) (mod 8) /\
    (x EXP 2 + y EXP 2 + z EXP 2 == 7) (mod 8) \/
    (x EXP 2 == 0) (mod 8) /\
    (y EXP 2 == 1) (mod 8) /\
    (z EXP 2 == 1) (mod 8) /\
    (x EXP 2 + y EXP 2 + z EXP 2 == 7) (mod 8) \/
    (x EXP 2 == 0) (mod 8) /\
    (y EXP 2 == 1) (mod 8) /\
    (z EXP 2 == 4) (mod 8) /\
    (x EXP 2 + y EXP 2 + z EXP 2 == 7) (mod 8) \/
    (x EXP 2 == 0) (mod 8) /\
    (y EXP 2 == 4) (mod 8) /\
    (z EXP 2 == 0) (mod 8) /\
    (x EXP 2 + y EXP 2 + z EXP 2 == 7) (mod 8) \/
    (x EXP 2 == 0) (mod 8) /\
    (y EXP 2 == 4) (mod 8) /\
    (z EXP 2 == 1) (mod 8) /\
    (x EXP 2 + y EXP 2 + z EXP 2 == 7) (mod 8) \/
    (x EXP 2 == 0) (mod 8) /\
    (y EXP 2 == 4) (mod 8) /\
    (z EXP 2 == 4) (mod 8) /\
    (x EXP 2 + y EXP 2 + z EXP 2 == 7) (mod 8) \/
    (x EXP 2 == 1) (mod 8) /\
    (y EXP 2 == 0) (mod 8) /\
    (z EXP 2 == 0) (mod 8) /\
    (x EXP 2 + y EXP 2 + z EXP 2 == 7) (mod 8) \/
    (x EXP 2 == 1) (mod 8) /\
    (y EXP 2 == 0) (mod 8) /\
    (z EXP 2 == 1) (mod 8) /\
    (x EXP 2 + y EXP 2 + z EXP 2 == 7) (mod 8) \/
    (x EXP 2 == 1) (mod 8) /\
    (y EXP 2 == 0) (mod 8) /\
    (z EXP 2 == 4) (mod 8) /\
    (x EXP 2 + y EXP 2 + z EXP 2 == 7) (mod 8) \/
    (x EXP 2 == 1) (mod 8) /\
    (y EXP 2 == 1) (mod 8) /\
    (z EXP 2 == 0) (mod 8) /\
    (x EXP 2 + y EXP 2 + z EXP 2 == 7) (mod 8) \/
    (x EXP 2 == 1) (mod 8) /\
    (y EXP 2 == 1) (mod 8) /\
    (z EXP 2 == 1) (mod 8) /\
    (x EXP 2 + y EXP 2 + z EXP 2 == 7) (mod 8) \/
    (x EXP 2 == 1) (mod 8) /\
    (y EXP 2 == 1) (mod 8) /\
    (z EXP 2 == 4) (mod 8) /\
    (x EXP 2 + y EXP 2 + z EXP 2 == 7) (mod 8) \/
    (x EXP 2 == 1) (mod 8) /\
    (y EXP 2 == 4) (mod 8) /\
    (z EXP 2 == 0) (mod 8) /\
    (x EXP 2 + y EXP 2 + z EXP 2 == 7) (mod 8) \/
    (x EXP 2 == 1) (mod 8) /\
    (y EXP 2 == 4) (mod 8) /\
    (z EXP 2 == 1) (mod 8) /\
    (x EXP 2 + y EXP 2 + z EXP 2 == 7) (mod 8) \/
    (x EXP 2 == 1) (mod 8) /\
    (y EXP 2 == 4) (mod 8) /\
    (z EXP 2 == 4) (mod 8) /\
    (x EXP 2 + y EXP 2 + z EXP 2 == 7) (mod 8) \/
    (x EXP 2 == 4) (mod 8) /\
    (y EXP 2 == 0) (mod 8) /\
    (z EXP 2 == 0) (mod 8) /\
    (x EXP 2 + y EXP 2 + z EXP 2 == 7) (mod 8) \/
    (x EXP 2 == 4) (mod 8) /\
    (y EXP 2 == 0) (mod 8) /\
    (z EXP 2 == 1) (mod 8) /\
    (x EXP 2 + y EXP 2 + z EXP 2 == 7) (mod 8) \/
    (x EXP 2 == 4) (mod 8) /\
    (y EXP 2 == 0) (mod 8) /\
    (z EXP 2 == 4) (mod 8) /\
    (x EXP 2 + y EXP 2 + z EXP 2 == 7) (mod 8) \/
    (x EXP 2 == 4) (mod 8) /\
    (y EXP 2 == 1) (mod 8) /\
    (z EXP 2 == 0) (mod 8) /\
    (x EXP 2 + y EXP 2 + z EXP 2 == 7) (mod 8) \/
    (x EXP 2 == 4) (mod 8) /\
    (y EXP 2 == 1) (mod 8) /\
    (z EXP 2 == 1) (mod 8) /\
    (x EXP 2 + y EXP 2 + z EXP 2 == 7) (mod 8) \/
    (x EXP 2 == 4) (mod 8) /\
    (y EXP 2 == 1) (mod 8) /\
    (z EXP 2 == 4) (mod 8) /\
    (x EXP 2 + y EXP 2 + z EXP 2 == 7) (mod 8) \/
    (x EXP 2 == 4) (mod 8) /\
    (y EXP 2 == 4) (mod 8) /\
    (z EXP 2 == 0) (mod 8) /\
    (x EXP 2 + y EXP 2 + z EXP 2 == 7) (mod 8) \/
    (x EXP 2 == 4) (mod 8) /\
    (y EXP 2 == 4) (mod 8) /\
    (z EXP 2 == 1) (mod 8) /\
    (x EXP 2 + y EXP 2 + z EXP 2 == 7) (mod 8) \/
    (x EXP 2 == 4) (mod 8) /\
    (y EXP 2 == 4) (mod 8) /\
    (z EXP 2 == 4) (mod 8) /\
    (x EXP 2 + y EXP 2 + z EXP 2 == 7) (mod 8)) [sufficient2] by DISCH_THEN
    (REPEAT_TCL DISJ_CASES_THEN
       ((o) MP_TAC
          (MATCH_MP
             (NUMBER_RULE
                `(x:num == a) (mod n) /\ (y == b) (mod n) /\ (z == c) (mod n) /\
      (x + y + z == d) (mod n)
      ==> (a + b + c == d) (mod n)`)))), branch, branch2, branch3, branch4, branch5, branch6, branch7, branch8, branch9, branch10, branch11, branch12, branch13, branch14, branch15, branch16, branch17, branch18, branch19, branch20, branch21, branch22, branch23, branch24, branch25, branch26, branch27;
  (x EXP 2 == 0) (mod 8) \/
  (x EXP 2 == 1) (mod 8) \/
  (x EXP 2 == 4) (mod 8)
  ==> (y EXP 2 == 0) (mod 8) \/
      (y EXP 2 == 1) (mod 8) \/
      (y EXP 2 == 4) (mod 8)
  ==> (z EXP 2 == 0) (mod 8) \/
      (z EXP 2 == 1) (mod 8) \/
      (z EXP 2 == 4) (mod 8)
  ==> ~(x EXP 2 + y EXP 2 + z EXP 2 == 7) (mod 8) [sufficient] by REWRITE_TAC
    [IMP_IMP;
    TAUT `a ==> ~b <=> ~(a /\ b)`;
    LEFT_OR_DISTRIB;
    RIGHT_OR_DISTRIB;
    GSYM DISJ_ASSOC;
    GSYM CONJ_ASSOC], sufficient2;
qed by MAP_EVERY ((o) MP_TAC (C SPEC SQUARE_MOD_8))
  [`z:num`; `y:num`; `x:num`], sufficient;
|miz}));;

let THREE_SQUARES_4_LEMMA = Miz3_inline.prove
 (`!x y z.
     4 divides (x EXP 2 + y EXP 2 + z EXP 2)
     ==> EVEN x /\ EVEN y /\ EVEN z`,
  ("@binding:Autoformalization/three_squares.ml:1481:4:THREE_SQUARES_4_LEMMA:0", {miz|forall x y z.
    4 divides x EXP 2 + y EXP 2 + z EXP 2
    ==> EVEN x /\ EVEN y /\ EVEN z
proof
  let x y z be num;
  now [branch]
    assume exists m. z = 2 * m [hyp];
    assume exists m. y = 2 * m [hyp2];
    assume exists m. x = 2 * m [hyp3];
    thus 4 divides x EXP 2 + y EXP 2 + z EXP 2
    ==> (exists m. x = 2 * m) /\
        (exists m. y = 2 * m) /\
        (exists m. z = 2 * m) by ASM_REWRITE_TAC [], hyp, hyp2, hyp3;
  end;
  now [branch2]
    assume exists m. z = 2 * m [hyp4];
    assume exists m. y = 2 * m [hyp5];
    assume exists m. x = SUC (2 * m) [hyp6];
    thus 4 divides x EXP 2 + y EXP 2 + z EXP 2
    ==> (exists m. x = 2 * m) /\
        (exists m. y = 2 * m) /\
        (exists m. z = 2 * m)
    proof
      now [sufficient5]
        let m m' m'' be num;
        thus ~(4 divides SUC (2 * m) EXP 2 + (2 * m') EXP 2 + (2 * m'') EXP 2)
        proof
          ~(4 divides 1) [sufficient7] by (CONV_TAC (RAND_CONV DIVIDES_CONV) THEN REWRITE_TAC []);
          ~(4 divides (4 * (m EXP 2 + m) + 1) + 4 * m' EXP 2 + 4 * m'' EXP 2) [sufficient6] by REWRITE_TAC
            [NUMBER_RULE `p:num divides (p * x + y) <=> p divides y`;
            NUMBER_RULE `p divides (1 + p * q) <=> p divides 1`;
            NUMBER_RULE `p divides (1 + p * q + r) <=> p divides (r + 1)`;
            GSYM ADD_ASSOC], sufficient7;
        qed by REWRITE_TAC
          [ARITH_RULE `SUC(2 * n) EXP 2 = 4 * (n EXP 2 + n) + 1`;
          ARITH_RULE `(2 * n) EXP 2 = 4 * n EXP 2`], sufficient6;
      end;
      ~(4 divides x EXP 2 + y EXP 2 + z EXP 2) [sufficient4] by REPEAT (FIRST_X_ASSUM (CHOOSE_THEN SUBST1_TAC)), hyp4, hyp5, hyp6, sufficient5;
      4 divides x EXP 2 + y EXP 2 + z EXP 2 ==> (exists m. x = 2 * m) [sufficient3] by MATCH_MP_TAC (TAUT `~p ==> p ==> q`), sufficient4;
    qed by ASM_REWRITE_TAC [], hyp4, hyp5, hyp6, sufficient3;
  end;
  now [branch3]
    assume exists m. z = 2 * m [hyp7];
    assume exists m. y = SUC (2 * m) [hyp8];
    assume exists m. x = 2 * m [hyp9];
    thus 4 divides x EXP 2 + y EXP 2 + z EXP 2
    ==> (exists m. x = 2 * m) /\
        (exists m. y = 2 * m) /\
        (exists m. z = 2 * m)
    proof
      now [sufficient10]
        let m m' m'' be num;
        thus ~(4 divides (2 * m) EXP 2 + SUC (2 * m') EXP 2 + (2 * m'') EXP 2)
        proof
          ~(4 divides 1) [sufficient12] by (CONV_TAC (RAND_CONV DIVIDES_CONV) THEN REWRITE_TAC []);
          ~(4 divides 4 * m EXP 2 + (4 * (m' EXP 2 + m') + 1) + 4 * m'' EXP 2) [sufficient11] by REWRITE_TAC
            [NUMBER_RULE `p:num divides (p * x + y) <=> p divides y`;
            NUMBER_RULE `p divides (1 + p * q) <=> p divides 1`;
            NUMBER_RULE `p divides (1 + p * q + r) <=> p divides (r + 1)`;
            GSYM ADD_ASSOC], sufficient12;
        qed by REWRITE_TAC
          [ARITH_RULE `SUC(2 * n) EXP 2 = 4 * (n EXP 2 + n) + 1`;
          ARITH_RULE `(2 * n) EXP 2 = 4 * n EXP 2`], sufficient11;
      end;
      ~(4 divides x EXP 2 + y EXP 2 + z EXP 2) [sufficient9] by REPEAT (FIRST_X_ASSUM (CHOOSE_THEN SUBST1_TAC)), hyp7, hyp8, hyp9, sufficient10;
      4 divides x EXP 2 + y EXP 2 + z EXP 2 ==> (exists m. y = 2 * m) [sufficient8] by MATCH_MP_TAC (TAUT `~p ==> p ==> q`), sufficient9;
    qed by ASM_REWRITE_TAC [], hyp7, hyp8, hyp9, sufficient8;
  end;
  now [branch4]
    assume exists m. z = 2 * m [hyp10];
    assume exists m. y = SUC (2 * m) [hyp11];
    assume exists m. x = SUC (2 * m) [hyp12];
    thus 4 divides x EXP 2 + y EXP 2 + z EXP 2
    ==> (exists m. x = 2 * m) /\
        (exists m. y = 2 * m) /\
        (exists m. z = 2 * m)
    proof
      now [sufficient15]
        let m m' m'' be num;
        thus ~(4 divides SUC (2 * m) EXP 2 + SUC (2 * m') EXP 2 + (2 * m'') EXP 2)
        proof
          ~(4 divides 2) [sufficient18] by (CONV_TAC (RAND_CONV DIVIDES_CONV) THEN REWRITE_TAC []);
          ~(4 divides 1 + 1) [sufficient17] by CONV_TAC NUM_REDUCE_CONV, sufficient18;
          ~(4 divides
            (4 * (m EXP 2 + m) + 1) + (4 * (m' EXP 2 + m') + 1) + 4 * m'' EXP 2) [sufficient16] by REWRITE_TAC
            [NUMBER_RULE `p:num divides (p * x + y) <=> p divides y`;
            NUMBER_RULE `p divides (1 + p * q) <=> p divides 1`;
            NUMBER_RULE `p divides (1 + p * q + r) <=> p divides (r + 1)`;
            GSYM ADD_ASSOC], sufficient17;
        qed by REWRITE_TAC
          [ARITH_RULE `SUC(2 * n) EXP 2 = 4 * (n EXP 2 + n) + 1`;
          ARITH_RULE `(2 * n) EXP 2 = 4 * n EXP 2`], sufficient16;
      end;
      ~(4 divides x EXP 2 + y EXP 2 + z EXP 2) [sufficient14] by REPEAT (FIRST_X_ASSUM (CHOOSE_THEN SUBST1_TAC)), hyp10, hyp11, hyp12, sufficient15;
      4 divides x EXP 2 + y EXP 2 + z EXP 2
      ==> (exists m. x = 2 * m) /\ (exists m. y = 2 * m) [sufficient13] by MATCH_MP_TAC (TAUT `~p ==> p ==> q`), sufficient14;
    qed by ASM_REWRITE_TAC [], hyp10, hyp11, hyp12, sufficient13;
  end;
  now [branch5]
    assume exists m. z = SUC (2 * m) [hyp13];
    assume exists m. y = 2 * m [hyp14];
    assume exists m. x = 2 * m [hyp15];
    thus 4 divides x EXP 2 + y EXP 2 + z EXP 2
    ==> (exists m. x = 2 * m) /\
        (exists m. y = 2 * m) /\
        (exists m. z = 2 * m)
    proof
      now [sufficient21]
        let m m' m'' be num;
        thus ~(4 divides (2 * m) EXP 2 + (2 * m') EXP 2 + SUC (2 * m'') EXP 2)
        proof
          ~(4 divides 1) [sufficient23] by (CONV_TAC (RAND_CONV DIVIDES_CONV) THEN REWRITE_TAC []);
          ~(4 divides 4 * m EXP 2 + 4 * m' EXP 2 + 4 * (m'' EXP 2 + m'') + 1) [sufficient22] by REWRITE_TAC
            [NUMBER_RULE `p:num divides (p * x + y) <=> p divides y`;
            NUMBER_RULE `p divides (1 + p * q) <=> p divides 1`;
            NUMBER_RULE `p divides (1 + p * q + r) <=> p divides (r + 1)`;
            GSYM ADD_ASSOC], sufficient23;
        qed by REWRITE_TAC
          [ARITH_RULE `SUC(2 * n) EXP 2 = 4 * (n EXP 2 + n) + 1`;
          ARITH_RULE `(2 * n) EXP 2 = 4 * n EXP 2`], sufficient22;
      end;
      ~(4 divides x EXP 2 + y EXP 2 + z EXP 2) [sufficient20] by REPEAT (FIRST_X_ASSUM (CHOOSE_THEN SUBST1_TAC)), hyp13, hyp14, hyp15, sufficient21;
      4 divides x EXP 2 + y EXP 2 + z EXP 2 ==> (exists m. z = 2 * m) [sufficient19] by MATCH_MP_TAC (TAUT `~p ==> p ==> q`), sufficient20;
    qed by ASM_REWRITE_TAC [], hyp13, hyp14, hyp15, sufficient19;
  end;
  now [branch6]
    assume exists m. z = SUC (2 * m) [hyp16];
    assume exists m. y = 2 * m [hyp17];
    assume exists m. x = SUC (2 * m) [hyp18];
    thus 4 divides x EXP 2 + y EXP 2 + z EXP 2
    ==> (exists m. x = 2 * m) /\
        (exists m. y = 2 * m) /\
        (exists m. z = 2 * m)
    proof
      now [sufficient26]
        let m m' m'' be num;
        thus ~(4 divides SUC (2 * m) EXP 2 + (2 * m') EXP 2 + SUC (2 * m'') EXP 2)
        proof
          ~(4 divides 2) [sufficient29] by (CONV_TAC (RAND_CONV DIVIDES_CONV) THEN REWRITE_TAC []);
          ~(4 divides 1 + 1) [sufficient28] by CONV_TAC NUM_REDUCE_CONV, sufficient29;
          ~(4 divides
            (4 * (m EXP 2 + m) + 1) + 4 * m' EXP 2 + 4 * (m'' EXP 2 + m'') + 1) [sufficient27] by REWRITE_TAC
            [NUMBER_RULE `p:num divides (p * x + y) <=> p divides y`;
            NUMBER_RULE `p divides (1 + p * q) <=> p divides 1`;
            NUMBER_RULE `p divides (1 + p * q + r) <=> p divides (r + 1)`;
            GSYM ADD_ASSOC], sufficient28;
        qed by REWRITE_TAC
          [ARITH_RULE `SUC(2 * n) EXP 2 = 4 * (n EXP 2 + n) + 1`;
          ARITH_RULE `(2 * n) EXP 2 = 4 * n EXP 2`], sufficient27;
      end;
      ~(4 divides x EXP 2 + y EXP 2 + z EXP 2) [sufficient25] by REPEAT (FIRST_X_ASSUM (CHOOSE_THEN SUBST1_TAC)), hyp16, hyp17, hyp18, sufficient26;
      4 divides x EXP 2 + y EXP 2 + z EXP 2
      ==> (exists m. x = 2 * m) /\ (exists m. z = 2 * m) [sufficient24] by MATCH_MP_TAC (TAUT `~p ==> p ==> q`), sufficient25;
    qed by ASM_REWRITE_TAC [], hyp16, hyp17, hyp18, sufficient24;
  end;
  now [branch7]
    assume exists m. z = SUC (2 * m) [hyp19];
    assume exists m. y = SUC (2 * m) [hyp20];
    assume exists m. x = 2 * m [hyp21];
    thus 4 divides x EXP 2 + y EXP 2 + z EXP 2
    ==> (exists m. x = 2 * m) /\
        (exists m. y = 2 * m) /\
        (exists m. z = 2 * m)
    proof
      now [sufficient32]
        let m m' m'' be num;
        thus ~(4 divides (2 * m) EXP 2 + SUC (2 * m') EXP 2 + SUC (2 * m'') EXP 2)
        proof
          ~(4 divides 2) [sufficient35] by (CONV_TAC (RAND_CONV DIVIDES_CONV) THEN REWRITE_TAC []);
          ~(4 divides 1 + 1) [sufficient34] by CONV_TAC NUM_REDUCE_CONV, sufficient35;
          ~(4 divides
            4 * m EXP 2 + (4 * (m' EXP 2 + m') + 1) + 4 * (m'' EXP 2 + m'') + 1) [sufficient33] by REWRITE_TAC
            [NUMBER_RULE `p:num divides (p * x + y) <=> p divides y`;
            NUMBER_RULE `p divides (1 + p * q) <=> p divides 1`;
            NUMBER_RULE `p divides (1 + p * q + r) <=> p divides (r + 1)`;
            GSYM ADD_ASSOC], sufficient34;
        qed by REWRITE_TAC
          [ARITH_RULE `SUC(2 * n) EXP 2 = 4 * (n EXP 2 + n) + 1`;
          ARITH_RULE `(2 * n) EXP 2 = 4 * n EXP 2`], sufficient33;
      end;
      ~(4 divides x EXP 2 + y EXP 2 + z EXP 2) [sufficient31] by REPEAT (FIRST_X_ASSUM (CHOOSE_THEN SUBST1_TAC)), hyp19, hyp20, hyp21, sufficient32;
      4 divides x EXP 2 + y EXP 2 + z EXP 2
      ==> (exists m. y = 2 * m) /\ (exists m. z = 2 * m) [sufficient30] by MATCH_MP_TAC (TAUT `~p ==> p ==> q`), sufficient31;
    qed by ASM_REWRITE_TAC [], hyp19, hyp20, hyp21, sufficient30;
  end;
  now [branch8]
    assume exists m. z = SUC (2 * m) [hyp22];
    assume exists m. y = SUC (2 * m) [hyp23];
    assume exists m. x = SUC (2 * m) [hyp24];
    thus 4 divides x EXP 2 + y EXP 2 + z EXP 2
    ==> (exists m. x = 2 * m) /\
        (exists m. y = 2 * m) /\
        (exists m. z = 2 * m)
    proof
      now [sufficient37]
        let m m' m'' be num;
        thus ~(4 divides
          SUC (2 * m) EXP 2 + SUC (2 * m') EXP 2 + SUC (2 * m'') EXP 2)
        proof
          ~(4 divides 3) [sufficient40] by (CONV_TAC (RAND_CONV DIVIDES_CONV) THEN REWRITE_TAC []);
          ~(4 divides 1 + 1 + 1) [sufficient39] by CONV_TAC NUM_REDUCE_CONV, sufficient40;
          ~(4 divides
            (4 * (m EXP 2 + m) + 1) +
            (4 * (m' EXP 2 + m') + 1) +
            4 * (m'' EXP 2 + m'') +
            1) [sufficient38] by REWRITE_TAC
            [NUMBER_RULE `p:num divides (p * x + y) <=> p divides y`;
            NUMBER_RULE `p divides (1 + p * q) <=> p divides 1`;
            NUMBER_RULE `p divides (1 + p * q + r) <=> p divides (r + 1)`;
            GSYM ADD_ASSOC], sufficient39;
        qed by REWRITE_TAC
          [ARITH_RULE `SUC(2 * n) EXP 2 = 4 * (n EXP 2 + n) + 1`;
          ARITH_RULE `(2 * n) EXP 2 = 4 * n EXP 2`], sufficient38;
      end;
      ~(4 divides x EXP 2 + y EXP 2 + z EXP 2) [sufficient36] by REPEAT (FIRST_X_ASSUM (CHOOSE_THEN SUBST1_TAC)), hyp22, hyp23, hyp24, sufficient37;
    qed by MATCH_MP_TAC (TAUT `~p ==> p ==> q`), sufficient36;
  end;
  (exists m. z = 2 * m) \/ (exists m. z = SUC (2 * m))
  ==> (exists m. y = 2 * m) \/ (exists m. y = SUC (2 * m))
  ==> (exists m. x = 2 * m) \/ (exists m. x = SUC (2 * m))
  ==> 4 divides x EXP 2 + y EXP 2 + z EXP 2
  ==> (exists m. x = 2 * m) /\
      (exists m. y = 2 * m) /\
      (exists m. z = 2 * m) [sufficient2] by REPEAT (DISCH_THEN DISJ_CASES_TAC), branch, branch2, branch3, branch4, branch5, branch6, branch7, branch8;
  EVEN z \/ ODD z
  ==> EVEN y \/ ODD y
  ==> EVEN x \/ ODD x
  ==> 4 divides x EXP 2 + y EXP 2 + z EXP 2
  ==> EVEN x /\ EVEN y /\ EVEN z [sufficient] by REWRITE_TAC [EVEN_EXISTS; ODD_EXISTS], sufficient2;
qed by MAP_EVERY ((o) MP_TAC (C SPEC EVEN_OR_ODD))
  [`x:num`; `y:num`; `z:num`], sufficient;
|miz}));;

let NOT_THREE_SQUARES = Miz3_inline.prove
 (`!a m x y z. ~(4 EXP a * (8 * m + 7) = x EXP 2 + y EXP 2 + z EXP 2)`,
  ("@binding:Autoformalization/three_squares.ml:1500:4:NOT_THREE_SQUARES:0", {miz|forall a m x y z.
    ~(4 EXP a * (8 * m + 7) = x EXP 2 + y EXP 2 + z EXP 2)
proof
  forall m x y z. ~(4 EXP 0 * (8 * m + 7) = x EXP 2 + y EXP 2 + z EXP 2) [base]
  proof
    let m x y z be num;
    (8 * m + 7 == x EXP 2 + y EXP 2 + z EXP 2) (mod 8)
    ==> (x EXP 2 + y EXP 2 + z EXP 2 == 7) (mod 8) [sufficient3] by (SPEC_TAC (`8`, `e:num`) THEN NUMBER_TAC);
    ~(x EXP 2 + y EXP 2 + z EXP 2 == 7) (mod 8)
    ==> (4 EXP 0 * (8 * m + 7) == x EXP 2 + y EXP 2 + z EXP 2) (mod 8)
    ==> false [sufficient2] by REWRITE_TAC [CONTRAPOS_THM; ARITH; MULT_CLAUSES], sufficient3;
    (4 EXP 0 * (8 * m + 7) == x EXP 2 + y EXP 2 + z EXP 2) (mod 8)
    ==> false [sufficient] by MP_TAC
      (SPECL [`x:num`; `y:num`; `z:num`]
         THREE_SQUARES_MOD_8), sufficient2;
  qed by DISCH_THEN ((o) ((o) MP_TAC (SPEC `8`)) (MATCH_MP EQ_IMP_CONG)), sufficient;
  now [step]
    let a be num;
    assume forall m x y z. ~(4 EXP a * (8 * m + 7) = x EXP 2 + y EXP 2 + z EXP 2) [hyp];
    thus forall m x y z.
        ~(4 EXP SUC a * (8 * m + 7) = x EXP 2 + y EXP 2 + z EXP 2)
    proof
      now [sufficient5]
        let m x y z be num;
        assume 4 * 4 EXP a * (8 * m + 7) = x EXP 2 + y EXP 2 + z EXP 2 [hyp2];
        thus false
        proof
          EVEN x /\ EVEN y /\ EVEN z [first]
          proof
            4 divides x EXP 2 + y EXP 2 + z EXP 2 [sufficient6] by ASM_MESON_TAC [divides], hyp, hyp2;
          qed by MATCH_MP_TAC THREE_SQUARES_4_LEMMA, sufficient6;
          EVEN x /\ EVEN y /\ EVEN z ==> false [second]
          proof
            now [sufficient8]
              let m''' m'' m' be num;
              assume x = 2 * m' [hyp3];
              assume y = 2 * m'' [hyp4];
              assume z = 2 * m''' [hyp5];
              thus false
              proof
                4 * 4 EXP a * (8 * m + 7) = x EXP 2 + y EXP 2 + z EXP 2 ==> false [sufficient9] by ASM_REWRITE_TAC [ARITH_RULE `(2 * x) EXP 2 = 4 * x EXP 2`; GSYM LEFT_ADD_DISTRIB; EQ_MULT_LCANCEL; ARITH], hyp, hyp3, hyp4, hyp5;
              qed by MATCH_MP_TAC, sufficient9, hyp2;
            end;
            ~((exists m. x = 2 * m) /\
              (exists m. y = 2 * m) /\
              (exists m. z = 2 * m)) [sufficient7] by STRIP_TAC, hyp, hyp2, sufficient8;
          qed by REWRITE_TAC [EVEN_EXISTS], sufficient7;
        qed by SUBGOAL_THEN `EVEN x /\ EVEN y /\ EVEN z` MP_TAC, hyp, hyp2, first, second;
      end;
      forall m x y z.
          ~(4 * 4 EXP a * (8 * m + 7) = x EXP 2 + y EXP 2 + z EXP 2) [sufficient4] by REPEAT STRIP_TAC, hyp, sufficient5;
    qed by REWRITE_TAC [EXP; GSYM MULT_ASSOC], sufficient4;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let THREE_SQ_DOUBLE = Miz3_inline.prove
 (`!n.
     (?x y z. x EXP 2 + y EXP 2 + z EXP 2 = n)
     ==> (?x y z. x EXP 2 + y EXP 2 + z EXP 2 = 4 * n)`,
  ("@binding:Autoformalization/three_squares.ml:1517:4:THREE_SQ_DOUBLE:0", {miz|!n. ((exists x y z. x EXP 2 + y EXP 2 + z EXP 2 = n)
==> (exists x y z. x EXP 2 + y EXP 2 + z EXP 2 = 4 * n))
proof
  let n be num;
  assume exists x y z. x EXP 2 + y EXP 2 + z EXP 2 = n [given];
  consider x y z such that x EXP 2 + y EXP 2 + z EXP 2 = n [given_fact] by MESON_TAC, given;
  4 * x EXP 2 + 4 * y EXP 2 + 4 * z EXP 2 = 4 * n [sufficient2] by (REWRITE_TAC [GSYM LEFT_ADD_DISTRIB] THEN ASM_REWRITE_TAC []), given_fact;
  (2 * x) EXP 2 + (2 * y) EXP 2 + (2 * z) EXP 2 = 4 * n [sufficient] by REWRITE_TAC [ARITH_RULE `(2 * m) EXP 2 = 4 * m EXP 2`], sufficient2;
qed by MAP_EVERY EXISTS_TAC
  [`2 * x`; `2 * y`; `2 * z`], given_fact, sufficient;
|miz}));;

(* ========================================================================= *)
(* The n = 2 (mod 4) case (Nathanson Lemma 1.8). Here d' = 4j+1 and the      *)
(* Dirichlet prime p = d'n - 1 directly (NO 2p lift), with p = 1 (mod 4); -d' *)
(* is a QR mod p by reciprocity (d' = 1 mod 4).                              *)
(* ========================================================================= *)

let ODD_PRED_EVEN = Miz3_inline.prove
 (`!n:num. 1 <= n /\ EVEN n ==> ODD(n - 1)`,
  ("@binding:Autoformalization/three_squares.ml:1534:4:ODD_PRED_EVEN:0", {miz|!n. 1 <= n /\ EVEN n ==> ODD (n - 1) [1]
proof
  !n. EVEN n ==> 1 <= n ==> ODD (n - 1) [2]
  proof
    let n be num;
    assume EVEN n [3];
    assume 1 <= n [4];
    n = 1 ==> 1 < n [5]
    proof
      assume n = 1 [6];
      EVEN n ==> 1 < n [7]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [ARITH]),4,6;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "EVEN n")),4,3,6,7;
    ~(n = 1) ==> 1 < n [8]
    proof
      assume ~(n = 1) [9];
    qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_ARITH_TAC),4,3,9;
    1 < n [10]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "n = 1")),4,3,5,8;
    1 < n /\ ~ODD n [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [GSYM NOT_EVEN]),4,3,10;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ODD_SUB; ARITH]),4,3,11;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let CONG_2_MOD_4 = Miz3_inline.prove
 (`!n:num. (n == 2) (mod 4) ==> ?t. n = 4 * t + 2`,
  ("@binding:Autoformalization/three_squares.ml:1542:4:CONG_2_MOD_4:0", {miz|forall n. (n == 2) (mod 4) ==> (exists t. n = 4 * t + 2) by MESON_TAC [CONG_CASE; MULT_SYM; ARITH_RULE `2 < 4`];
|miz}));;

let QR_MOD_P_18 = Miz3_inline.prove
 (`!p d':num.
     prime p /\ ODD d' /\ coprime(p,d') /\
     (p == 1) (mod 4) /\ (d' == 1) (mod 4) /\
     (p == d' - 1) (mod d')
     ==> ?x. (x EXP 2 + d' == 0) (mod p)`,
  ("@binding:Autoformalization/three_squares.ml:1546:4:QR_MOD_P_18:0", {miz|!p d'. (prime p /\
ODD d' /\
coprime (p,d') /\
(p == 1) (mod 4) /\
(d' == 1) (mod 4) /\
(p == d' - 1) (mod d')
==> (exists x. (x EXP 2 + d' == 0) (mod p)))
proof
  let p d' be num;
  assume prime p /\
  ODD d' /\
  coprime (p,d') /\
  (p == 1) (mod 4) /\
  (d' == 1) (mod 4) /\
  (p == d' - 1) (mod d') [hyp];
  exists y. jacobi (p,d') = y /\ y = &1 [sufficient3]
  proof
    take jacobi (d' - 1,d');
    thus jacobi (p,d') = jacobi (d' - 1,d') by MATCH_MP_TAC JACOBI_CONG, hyp;
    thus jacobi (d' - 1,d') = &1 by MATCH_MP_TAC JACOBI_M1_1MOD4, hyp;
  end;
  jacobi (p,d') = &1 [sufficient2] by MATCH_MP_TAC EQ_TRANS, sufficient3;
  prime p /\
  ODD d' /\
  coprime (p,d') /\
  (p == 1) (mod 4) /\
  jacobi (p,d') = &1 [sufficient] by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by MATCH_MP_TAC QR_MOD_P_1MOD4, sufficient;
|miz}));;

let COPRIME_DIRICHLET_18 = Miz3_inline.prove
 (`!n:num. 1 <= n /\ EVEN n ==> coprime(n - 1, 4 * n)`,
  ("@binding:Autoformalization/three_squares.ml:1559:4:COPRIME_DIRICHLET_18:0", {miz|forall n. 1 <= n /\ EVEN n ==> coprime (n - 1,4 * n)
proof
  let n be num;
  assume 1 <= n /\ EVEN n [hyp];
  coprime (n - 1,4) /\ coprime (n - 1,n) [sufficient]
  proof
    thus coprime (n - 1,4)
    proof
      coprime (2,n - 1) [sufficient5] by (REWRITE_TAC [COPRIME_2] THEN ASM_SIMP_TAC [ODD_PRED_EVEN]), hyp;
      coprime (n - 1,2) [sufficient4] by ONCE_REWRITE_TAC [COPRIME_SYM], sufficient5;
    qed by REWRITE_TAC [ARITH_RULE `4 = 2 * 2`; COPRIME_RMUL], sufficient4;
    thus coprime (n - 1,n)
    proof
      1 <= n ==> ~(n = 0) [sufficient3] by ARITH_TAC, hyp;
      ~(n = 0) [sufficient2] by MATCH_MP_TAC, sufficient3, hyp;
    qed by MATCH_MP_TAC COPRIME_MINUS1, sufficient2;
  end;
qed by REWRITE_TAC [COPRIME_RMUL], sufficient;
|miz}));;

let DIRICHLET_PRIME_18 = Miz3_inline.prove
 (`!n:num. 1 <= n /\ EVEN n ==> ?p. prime p /\ (p == n - 1) (mod (4 * n))`,
  ("@binding:Autoformalization/three_squares.ml:1568:4:DIRICHLET_PRIME_18:0", {miz|!n. (1 <= n /\ EVEN n ==> (exists p. prime p /\ (p == n - 1) (mod (4 * n))))
proof
  let n be num;
  assume 1 <= n /\ EVEN n [hyp];
  1 < 4 * n /\ coprime (n - 1,4 * n) [sufficient] by (ASM_SIMP_TAC [COPRIME_DIRICHLET_18] THEN ASM_ARITH_TAC), hyp;
qed by MATCH_MP_TAC DIRICHLET_PRIME_CONG, sufficient;
|miz}));;

let THREE_SQ_2MOD4 = Miz3_inline.prove
 (`!n:num.
     1 < n /\ (n == 2) (mod 4)
     ==> ?u v w:int. u pow 2 + v pow 2 + w pow 2 = &n`,
  ("@binding:Autoformalization/three_squares.ml:1573:4:THREE_SQ_2MOD4:0", {miz|!n. (1 < n /\ (n == 2) (mod 4)
==> (exists (u :int) v w. (u :int) pow 2 + v pow 2 + w pow 2 = &n))
proof
  let n be num;
  assume 1 < n /\ (n == 2) (mod 4) [hyp];
  1 < n [part] by MESON_TAC, hyp;
  (n == 2) (mod 4) [part2] by MESON_TAC, hyp;
  now [sufficient]
    let t be num;
    assume 1 < 4 * t + 2 [hyp2];
    assume (4 * t + 2 == 2) (mod 4) [hyp3];
    thus exists (u :int) v w. (u :int) pow 2 + v pow 2 + w pow 2 = &(4 * t + 2)
    proof
      1 <= 4 * t + 2 /\ EVEN (4 * t + 2) [first] by (REWRITE_TAC [EVEN_ADD; EVEN_MULT; ARITH] THEN ARITH_TAC), hyp2, hyp3;
      now [second]
        assume 1 <= 4 * t + 2 [hyp4];
        assume EVEN (4 * t + 2) [hyp5];
        thus exists (u :int) v w. (u :int) pow 2 + v pow 2 + w pow 2 = &(4 * t + 2)
        proof
          now [sufficient4]
            let p be num;
            assume prime p [hyp6];
            assume (p == (4 * t + 2) - 1) (mod (4 * (4 * t + 2))) [hyp7];
            thus exists (u :int) v w. (u :int) pow 2 + v pow 2 + w pow 2 = &(4 * t + 2)
            proof
              exists j. p = 4 * (4 * t + 2) * j + (4 * t + 2) - 1 [first2]
              proof
                (4 * t + 2) - 1 < 4 * (4 * t + 2) [first3] by ARITH_TAC, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
                ((p == (4 * t + 2) - 1) (mod (4 * (4 * t + 2))) <=>
                 (exists q. p = q * 4 * (4 * t + 2) + (4 * t + 2) - 1))
                ==> (exists j. p = 4 * (4 * t + 2) * j + (4 * t + 2) - 1) [second2]
                proof
                  forall q.
                      p = q * 4 * (4 * t + 2) + (4 * t + 2) - 1
                      ==> p = 4 * (4 * t + 2) * q + (4 * t + 2) - 1 [sufficient7] by ARITH_TAC, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
                  (exists q. p = q * 4 * (4 * t + 2) + (4 * t + 2) - 1)
                  ==> (exists j. p = 4 * (4 * t + 2) * j + (4 * t + 2) - 1) [sufficient6] by MATCH_MP_TAC MONO_EXISTS, sufficient7;
                qed by ASM_REWRITE_TAC [], hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient6;
                ((4 * t + 2) - 1 < 4 * (4 * t + 2)
                 ==> ((p == (4 * t + 2) - 1) (mod (4 * (4 * t + 2))) <=>
                      (exists q. p = q * 4 * (4 * t + 2) + (4 * t + 2) - 1)))
                ==> (exists j. p = 4 * (4 * t + 2) * j + (4 * t + 2) - 1) [sufficient5] by ANTS_TAC, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, first3, second2;
              qed by MP_TAC
                (SPECL [`4*(4*t+2)`; `(4*t+2)-1`; `p:num`]
                   CONG_CASE), hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient5;
              now [second3]
                let j be num;
                assume p = 4 * (4 * t + 2) * j + (4 * t + 2) - 1 [hyp8];
                thus exists (u :int) v w. (u :int) pow 2 + v pow 2 + w pow 2 = &(4 * t + 2)
                proof
                  set d' = 4 * j + 1 [definition];
                  4 * j + 1 = d' [fold] by SYM, definition;
                  p = d' * (4 * t + 2) - 1 [fact]
                  proof
                    p = 4 * (4 * t + 2) * j + (4 * t + 2) - 1
                    ==> p = (4 * j + 1) * (4 * t + 2) - 1 [sufficient22] by ARITH_TAC, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold;
                    p = (4 * j + 1) * (4 * t + 2) - 1 [sufficient21] by MATCH_MP_TAC, sufficient22, hyp8;
                  qed by EXPAND_TAC "d'", hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, fold, sufficient21;
                  ODD d' [fact2] by (EXPAND_TAC "d'" THEN REWRITE_TAC [ODD_ADD; ODD_MULT; ARITH]), hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, fold, fact;
                  (d' == 1) (mod 4) [fact3]
                  proof
                    (4 * j + 1 == 1) (mod 4) [sufficient20] by (REWRITE_TAC [CONG; ARITH_RULE `4*j+1 = j*4+1`] THEN SIMP_TAC [MOD_MULT_ADD]), hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, fold, fact, fact2;
                  qed by EXPAND_TAC "d'", hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, fold, fact, fact2, sufficient20;
                  (p == 1) (mod 4) [fact4]
                  proof
                    (((4 * t + 2) * j + t) * 4 + 1) MOD 4 = 1 MOD 4 [sufficient19] by SIMP_TAC [MOD_MULT_ADD];
                    (4 * (4 * t + 2) * j + (4 * t + 2) - 1 == 1) (mod 4) [sufficient18] by REWRITE_TAC
                      [CONG;
                      ARITH_RULE
                        `4 * (4 * t + 2) * j + (4 * t + 2) - 1 =
                            (((4*t+2)*j + t) * 4) + 1`], sufficient19;
                    p = 4 * (4 * t + 2) * j + (4 * t + 2) - 1 ==> (p == 1) (mod 4) [sufficient17] by DISCH_THEN SUBST1_TAC, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, fact, fact2, fact3, sufficient18;
                  qed by MATCH_MP_TAC, sufficient17, hyp8;
                  p + 1 = d' * (4 * t + 2) [fact5]
                  proof
                    1 <= d' * (4 * t + 2) [first5] by (EXPAND_TAC "d'" THEN ARITH_TAC), hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, fold, fact2, fact3, fact4;
                    1 <= d' * (4 * t + 2)
                    ==> p = d' * (4 * t + 2) - 1
                    ==> p + 1 = d' * (4 * t + 2) [second5] by ARITH_TAC, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, fold, fact2, fact3, fact4;
                    p = d' * (4 * t + 2) - 1 ==> p + 1 = d' * (4 * t + 2) [sufficient16] by SUBGOAL_THEN `1 <= d' * (4 * t + 2)` MP_TAC, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, fold, fact2, fact3, fact4, first5, second5;
                  qed by MATCH_MP_TAC, sufficient16, fact;
                  (p == d' - 1) (mod d') [fact6]
                  proof
                    d' divides d' [sufficient15] by REWRITE_TAC [DIVIDES_REFL];
                    d' divides d' * (4 * t + 2) [sufficient14] by MATCH_MP_TAC DIVIDES_RMUL, sufficient15;
                    d' divides p + 1 [sufficient13] by REWRITE_TAC [ASSUME `p + 1 = d' * (4 * t + 2)`], sufficient14;
                    d' = 0 /\ p = 0 \/ d' divides p + 1 [sufficient12] by DISJ2_TAC, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, fold, fact, fact2, fact3, fact4, fact5, sufficient13;
                  qed by REWRITE_TAC [CONG_MINUS1], sufficient12;
                  coprime (p,d') [fact7]
                  proof
                    prime p /\ 1 * p + 1 = d' * (4 * t + 2) [sufficient11]
                    proof
                      thus prime p by FIRST_ASSUM ACCEPT_TAC, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, fold, fact, fact2, fact3, fact4, fact5, fact6;
                      thus 1 * p + 1 = d' * (4 * t + 2) by (REWRITE_TAC [MULT_CLAUSES] THEN FIRST_ASSUM ACCEPT_TAC), hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, fold, fact, fact2, fact3, fact4, fact5, fact6;
                    end;
                  qed by MATCH_MP_TAC
                    (SPECL
                       [`p:num`;
                       `1`;
                       `d':num`;
                       `4*t+2`] COPRIME_FROM_MULTP1), sufficient11;
                  exists x. (x EXP 2 + d' == 0) (mod p) [first4]
                  proof
                    prime p /\
                    ODD d' /\
                    coprime (p,d') /\
                    (p == 1) (mod 4) /\
                    (d' == 1) (mod 4) /\
                    (p == d' - 1) (mod d') [sufficient8] by ASM_REWRITE_TAC [], hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, fold, fact, fact2, fact3, fact4, fact5, fact6, fact7;
                  qed by MATCH_MP_TAC QR_MOD_P_18, sufficient8;
                  now [second4]
                    let x be num;
                    assume (x EXP 2 + d' == 0) (mod p) [hyp9];
                    thus exists (u :int) v w. (u :int) pow 2 + v pow 2 + w pow 2 = &(4 * t + 2)
                    proof
                      1 <= d' [sufficient10] by (EXPAND_TAC "d'" THEN ARITH_TAC), hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, fold, fact, fact2, fact3, fact4, fact5, fact6, fact7, hyp9;
                      (x EXP 2 + d' == 0) (mod p) /\
                      p + 1 = d' * (4 * t + 2) /\
                      1 < 4 * t + 2 /\
                      1 <= d' [sufficient9] by ASM_REWRITE_TAC [], hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, fold, fact, fact2, fact3, fact4, fact5, fact6, fact7, hyp9, sufficient10;
                    qed by MATCH_MP_TAC
                      (SPECL
                         [`p:num`;
                         `d':num`;
                         `4 * t + 2`;
                         `x:num`] LEGENDRE_TAIL), sufficient9;
                  end;
                qed by SUBGOAL_THEN `?x. (x EXP 2 + d' == 0) (mod p)`
                  (X_CHOOSE_TAC `x:num`), hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, fold, fact, fact2, fact3, fact4, fact5, fact6, fact7, first4, second4;
              end;
            qed by SUBGOAL_THEN `?j. p = 4 * (4 * t + 2) * j + ((4 * t + 2) - 1)`
              (X_CHOOSE_TAC `j:num`), hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, first2, second3;
          end;
          (exists p. prime p /\ (p == (4 * t + 2) - 1) (mod (4 * (4 * t + 2))))
          ==> (exists (u :int) v w.
                   (u :int) pow 2 + v pow 2 + w pow 2 = &(4 * t + 2)) [sufficient3] by DISCH_THEN (X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC), hyp2, hyp3, hyp4, hyp5, sufficient4;
          (1 <= 4 * t + 2 /\ EVEN (4 * t + 2)
           ==> (exists p.
                    prime p /\ (p == (4 * t + 2) - 1) (mod (4 * (4 * t + 2)))))
          ==> (exists (u :int) v w.
                   (u :int) pow 2 + v pow 2 + w pow 2 = &(4 * t + 2)) [sufficient2] by ASM_REWRITE_TAC [], hyp2, hyp3, hyp4, hyp5, sufficient3;
        qed by MP_TAC (SPEC `4 * t + 2` DIRICHLET_PRIME_18), hyp2, hyp3, hyp4, hyp5, sufficient2;
      end;
    qed by SUBGOAL_THEN `1 <= 4 * t + 2 /\ EVEN(4 * t + 2)`
      STRIP_ASSUME_TAC, hyp2, hyp3, first, second;
  end;
qed by FIRST_ASSUM
  ((o) (X_CHOOSE_THEN `t:num` SUBST_ALL_TAC)
     (MATCH_MP CONG_2_MOD_4)), part, part2, sufficient;
|miz}));;

(* ========================================================================= *)
(* Legendre three squares for n = 1 (mod 8): every 8k+1 is a sum of three    *)
(* squares (Nathanson Lemma 1.9, c = 3 case). Mirrors the n = 3 (mod 8)      *)
(* assembly but with d' = 8j+3 (so d' = 3 (mod 8)) and the prime in the      *)
(* residue class 12k+1 (mod 4(8k+1)); the Jacobi computation flips sign      *)
(* twice (jacobi(-1,d') = jacobi(2,d') = -1 for d' = 3 (mod 8)), so          *)
(* jacobi(p,d') = 1 again and -d' is a quadratic residue mod p, lifted to    *)
(* mod 2p = d'(8k+1)-1.                                                      *)
(* ========================================================================= *)

let DIRICHLET_PRIME_1MOD8 = Miz3_inline.prove
 (`!k:num. ?p. prime p /\ (p == 12 * k + 1) (mod (4 * (8 * k + 1)))`,
  ("@binding:Autoformalization/three_squares.ml:1642:4:DIRICHLET_PRIME_1MOD8:0", {miz|!k. (exists p. prime p /\ (p == 12 * k + 1) (mod (4 * (8 * k + 1))))
proof
  let k be num;
  1 < 4 * (8 * k + 1) /\ coprime (12 * k + 1,4 * (8 * k + 1)) [sufficient]
  proof
    thus 1 < 4 * (8 * k + 1) by ARITH_TAC;
    thus coprime (12 * k + 1,4 * (8 * k + 1))
    proof
      ODD (12 * k + 1) /\ 3 * (8 * k + 1) = 2 * (12 * k + 1) + 1 [sufficient2] by (REWRITE_TAC [ODD_ADD; ODD_MULT; ARITH] THEN ARITH_TAC);
    qed by MATCH_MP_TAC
      (SPECL [`12*k+1`; `8*k+1`; `3`]
         COPRIME_DIRICHLET), sufficient2;
  end;
qed by MATCH_MP_TAC DIRICHLET_PRIME_CONG, sufficient;
|miz}));;

let THREE_SQ_1MOD8 = Miz3_inline.prove
 (`!k:num. ?u v w:int. u pow 2 + v pow 2 + w pow 2 = &(8 * k + 1)`,
  ("@binding:Autoformalization/three_squares.ml:1649:4:THREE_SQ_1MOD8:0", {miz|!k.
    ?u v w.
        int_add (int_pow u 2) (int_add (int_pow v 2) (int_pow w 2)) =
        (int_of_num (8 * k + 1)) [1]
proof
  let k be num;
  k = 0
  ==> (?u v w.
           int_add (int_pow u 2) (int_add (int_pow v 2) (int_pow w 2)) =
           (int_of_num (8 * k + 1))) [2]
  proof
    assume k = 0 [3];
    int_add (int_pow (int_of_num 1) 2)
    (int_add (int_pow (int_of_num 0) 2) (int_pow (int_of_num 0) 2)) =
    (int_of_num 1) [4]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC INT_REDUCE_CONV),3;
    int_add (int_pow (int_of_num 1) 2)
    (int_add (int_pow (int_of_num 0) 2) (int_pow (int_of_num 0) 2)) =
    (int_of_num (8 * 0 + 1)) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC NUM_REDUCE_CONV),3,4;
    ?u v w.
    int_add (int_pow u 2) (int_add (int_pow v 2) (int_pow w 2)) =
    (int_of_num (8 * 0 + 1)) [6] by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "&1:int"; parse_term "&0:int"; parse_term "&0:int"]),3,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,6;
  ~(k = 0)
  ==> (?u v w.
           int_add (int_pow u 2) (int_add (int_pow v 2) (int_pow w 2)) =
           (int_of_num (8 * k + 1))) [7]
  proof
    assume ~(k = 0) [8];
    !p.
    (p == 12 * k + 1) (num_mod (4 * (8 * k + 1)))
    ==> prime p
    ==> (?u v w.
       int_add (int_pow u 2) (int_add (int_pow v 2) (int_pow w 2)) =
       (int_of_num (8 * k + 1))) [9]
    proof
      let p be num;
      assume (p == 12 * k + 1) (num_mod (4 * (8 * k + 1))) [10];
      assume prime p [11];
      12 * k + 1 < 4 * (8 * k + 1) [12]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),8,11,10;
      !q.
          p = q * 4 * (8 * k + 1) + 12 * k + 1
          ==> p = 4 * (8 * k + 1) * q + 12 * k + 1 [13]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),8,11,10;
      (?q. p = q * 4 * (8 * k + 1) + 12 * k + 1)
      ==> (?j. p = 4 * (8 * k + 1) * j + 12 * k + 1) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),8,11,10,13;
      (p == 12 * k + 1) (num_mod (4 * (8 * k + 1))) =
      (?q. p = q * 4 * (8 * k + 1) + 12 * k + 1)
      ==> (?j. p = 4 * (8 * k + 1) * j + 12 * k + 1) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),8,11,10,14;
      (12 * k + 1 < 4 * (8 * k + 1)
       ==> (p == 12 * k + 1) (num_mod (4 * (8 * k + 1))) =
           (?q. p = q * 4 * (8 * k + 1) + 12 * k + 1))
      ==> (?j. p = 4 * (8 * k + 1) * j + 12 * k + 1) [16]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ANTS_TAC),8,11,10,12,15;
      ?j. p = 4 * (8 * k + 1) * j + 12 * k + 1 [17] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "4*(8*k+1)"; parse_term "12*k+1"; parse_term "p:num"]
     CONG_CASE)),8,11,10,16;
      !j.
          p = 4 * (8 * k + 1) * j + 12 * k + 1
          ==> (?u v w.
                   int_add (int_pow u 2)
                   (int_add (int_pow v 2) (int_pow w 2)) =
                   (int_of_num (8 * k + 1))) [18]
      proof
        let j be num;
        assume p = 4 * (8 * k + 1) * j + 12 * k + 1 [19];
        !d'.
            8 * j + 3 = d'
            ==> (?u v w.
                     int_add (int_pow u 2)
                     (int_add (int_pow v 2) (int_pow w 2)) =
                     (int_of_num (8 * k + 1))) [20]
        proof
          let d' be num;
          assume 8 * j + 3 = d' [21];
          !m.
              8 * k + 1 = m
              ==> 8 * j + 3 = d'
              ==> p = 4 * m * j + 12 * k + 1
              ==> (p == 12 * k + 1) (num_mod (4 * m))
              ==> (?u v w.
                       int_add (int_pow u 2)
                       (int_add (int_pow v 2) (int_pow w 2)) =
                       (int_of_num m)) [22]
          proof
            let m be num;
            assume 8 * k + 1 = m [23];
            assume 8 * j + 3 = d' [24];
            assume p = 4 * m * j + 12 * k + 1 [25];
            assume (p == 12 * k + 1) (num_mod (4 * m)) [26];
            p = 4 * (8 * k + 1) * j + 12 * k + 1
            ==> 2 * p = (8 * j + 3) * (8 * k + 1) - 1 /\
                2 * p + 1 = (8 * j + 3) * (8 * k + 1) [27]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ARITH_TAC),8,11,26,24,23;
            p = 4 * m * j + 12 * k + 1
            ==> 2 * p = d' * m - 1 /\ 2 * p + 1 = d' * m [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["d'"; "m"]),8,11,26,24,23,27;
            2 * p = d' * m - 1 /\ 2 * p + 1 = d' * m [29]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "p = 4 * m * j + 12 * k + 1")),8,11,26,25,24,23,28;
            2 * p + 1 = d' * m
            ==> 2 * p = d' * m - 1
            ==> (?u v w.
                     int_add (int_pow u 2)
                     (int_add (int_pow v 2) (int_pow w 2)) =
                     (int_of_num m)) [30]
            proof
              assume 2 * p + 1 = d' * m [31];
              assume 2 * p = d' * m - 1 [32];
              (j * 8 + 3) MOD 8 = 3 MOD 8 [33]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [MOD_MULT_ADD]),8,11,26,25,24,23,32,31;
              (8 * j + 3 == 3) (num_mod 8) [34]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONG; ARITH_RULE (parse_term "8*j+3 = j*8+3")]),8,11,26,25,24,23,32,31,33;
              (d' == 3) (num_mod 8) [35]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "d'"),8,11,26,25,24,23,32,31,34;
              (d' == 3) (num_mod 8)
              ==> (?u v w.
                       int_add (int_pow u 2)
                       (int_add (int_pow v 2) (int_pow w 2)) =
                       (int_of_num m)) [36]
              proof
                assume (d' == 3) (num_mod 8) [37];
                ODD (8 * j + 3) [38]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [ODD_ADD; ODD_MULT; ARITH]),8,11,26,25,24,23,32,31,37;
                ODD d' [39]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "d'"),8,11,26,25,24,23,32,31,37,38;
                ODD d'
                ==> (?u v w.
                         int_add (int_pow u 2)
                         (int_add (int_pow v 2) (int_pow w 2)) =
                         (int_of_num m)) [40]
                proof
                  assume ODD d' [41];
                  ((m * j + 3 * k) * 4 + 1) MOD 4 = 1 MOD 4 [42]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [MOD_MULT_ADD]),8,11,26,25,24,23,32,31,37,41;
                  (p == 1) (num_mod 4) [43]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [CONG; ARITH_RULE (parse_term "4*m*j+12*k+1 = (m*j+3*k)*4+1")]),8,11,26,25,24,23,32,31,37,41,42;
                  (p == 1) (num_mod 4)
                  ==> (?u v w.
                           int_add (int_pow u 2)
                           (int_add (int_pow v 2) (int_pow w 2)) =
                           (int_of_num m)) [44]
                  proof
                    assume (p == 1) (num_mod 4) [45];
                    ODD p [46]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ODD_OF_1MOD4]),8,11,26,25,24,23,32,31,37,41,45;
                    ODD p
                    ==> (?u v w.
                             int_add (int_pow u 2)
                             (int_add (int_pow v 2) (int_pow w 2)) =
                             (int_of_num m)) [47]
                    proof
                      assume ODD p [48];
                      num_divides d' d' [49]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [DIVIDES_REFL]),8,11,26,25,24,23,32,31,37,41,45,48;
                      num_divides d' (d' * m) [50]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_RMUL),8,11,26,25,24,23,32,31,37,41,45,48,49;
                      num_divides d' (2 * p + 1) [51]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ASSUME (parse_term "2 * p + 1 = d' * m")]),8,11,26,25,24,23,32,31,37,41,45,48,50;
                      d' = 0 /\ 2 * p = 0 \/ num_divides d' (2 * p + 1) [52]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC),8,11,26,25,24,23,32,31,37,41,45,48,51;
                      (2 * p == d' - 1) (num_mod d') [53]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONG_MINUS1]),8,11,26,25,24,23,32,31,37,41,45,48,52;
                      (2 * p == d' - 1) (num_mod d')
                      ==> (?u v w.
                               int_add (int_pow u 2)
                               (int_add (int_pow v 2) (int_pow w 2)) =
                               (int_of_num m)) [54]
                      proof
                        assume (2 * p == d' - 1) (num_mod d') [55];
                        prime p /\ 2 * p + 1 = d' * m [56]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,11,26,25,24,23,32,31,37,41,45,48,55;
                        num_coprime (p,d') [57]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SPECL
     [parse_term "p:num";
     parse_term "2";
     parse_term "d':num";
     parse_term "m:num"] COPRIME_FROM_MULTP1)),8,11,26,25,24,23,32,31,37,41,45,48,55,56;
                        num_coprime (p,d')
                        ==> (?u v w.
                                 int_add (int_pow u 2)
                                 (int_add (int_pow v 2) (int_pow w 2)) =
                                 (int_of_num m)) [58]
                        proof
                          assume num_coprime (p,d') [59];
                          1 < 8 * k + 1 [60]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),8,11,26,25,24,23,32,31,37,41,45,48,55,59;
                          1 < m [61]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["d'"; "m"]),8,11,26,25,24,23,32,31,37,41,45,48,55,59,60;
                          ODD p /\
                          ODD d' /\
                          (?x. (x EXP 2 + d' == 0) (num_mod p)) /\
                          2 * p + 1 = d' * m /\
                          1 < m [62]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [QR_MOD_P]),8,11,26,25,24,23,32,31,37,41,45,48,55,59,61;
                        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SPECL [parse_term "p:num"; parse_term "d':num"; parse_term "m:num"]
     LEGENDRE_TAIL_2P)),8,11,26,25,24,23,32,31,37,41,45,48,55,59,62;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "coprime(p:num,d')") ASSUME_TAC),8,11,26,25,24,23,32,31,37,41,45,48,55,57,58;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(2 * p == d' - 1) (mod d')") ASSUME_TAC),8,11,26,25,24,23,32,31,37,41,45,48,53,54;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "ODD p") ASSUME_TAC),8,11,26,25,24,23,32,31,37,41,45,46,47;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(p == 1) (mod 4)") ASSUME_TAC),8,11,26,25,24,23,32,31,37,41,43,44;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "ODD d'") ASSUME_TAC),8,11,26,25,24,23,32,31,37,39,40;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(d' == 3) (mod 8)") ASSUME_TAC),8,11,26,25,24,23,32,31,35,36;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "2 * p = d' * m - 1 /\\ 2 * p + 1 = d' * m")
  STRIP_ASSUME_TAC),8,11,26,25,24,23,29,30;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "m = 8*k+1")),8,11,10,19,21,22;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "d' = 8*j+3")),8,11,10,19,20;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?j. p = 4*(8*k+1)*j + (12*k+1)")
  (X_CHOOSE_TAC (parse_term "j:num"))),8,11,10,17,18;
    (?p. prime p /\ (p == 12 * k + 1) (num_mod (4 * (8 * k + 1))))
    ==> (?u v w.
    int_add (int_pow u 2) (int_add (int_pow v 2) (int_pow w 2)) =
    (int_of_num (8 * k + 1))) [63]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "p:num") STRIP_ASSUME_TAC)),8,9;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC (parse_term "k:num") DIRICHLET_PRIME_1MOD8)),8,63;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "k = 0")),2,7;
|miz}));;

(* ========================================================================= *)
(* Legendre three squares for n = 5 (mod 8): every 8k+5 is a sum of three    *)
(* squares (Nathanson Lemma 1.9, c = 3 case, p = 3 (mod 4) branch). Same d'  *)
(* = 8j+3 as the n = 1 (mod 8) case, but the prime sits in class 12k+7 (mod  *)
(* 4(8k+5)), so p = 3 (mod 4). Then jacobi(-1,p) = -1 and the reciprocity    *)
(* flip also contributes -1 (both (p-1)/2 and (d'-1)/2 odd), and the two     *)
(* signs cancel: jacobi(d'(p-1),p) = 1 again, so -d' is a quadratic residue  *)
(* mod p.                                                                    *)
(* ========================================================================= *)

let JACOBI_FLIP_3MOD4 = Miz3_inline.prove
 (`!p d':num.
     ODD p /\ ODD d' /\ coprime(p,d') /\
     (p == 3) (mod 4) /\ (d' == 3) (mod 8)
     ==> jacobi(d', p) = -- jacobi(p, d')`,
  ("@binding:Autoformalization/three_squares.ml:1707:4:JACOBI_FLIP_3MOD4:0", {miz|!p d'. (ODD p /\
ODD d' /\
coprime (p,d') /\
(p == 3) (mod 4) /\
(d' == 3) (mod 8)
==> jacobi (d',p) = --jacobi (p,d'))
proof
  let p d' be num;
  assume ODD p /\
  ODD d' /\
  coprime (p,d') /\
  (p == 3) (mod 4) /\
  (d' == 3) (mod 8) [hyp];
  ODD p [part] by MESON_TAC, hyp;
  ODD d' [part2] by MESON_TAC, hyp;
  coprime (p,d') [part3] by MESON_TAC, hyp;
  (p == 3) (mod 4) [part4] by MESON_TAC, hyp;
  (d' == 3) (mod 8) [part5] by MESON_TAC, hyp;
  now [sufficient3]
    let qp be num;
    assume p = 4 * qp + 3 [hyp2];
    thus jacobi (d',p) =
    -- &1 pow ((p - 1) DIV 2 * (d' - 1) DIV 2) * jacobi (p,d')
    ==> jacobi (d',p) = --jacobi (p,d')
    proof
      now [sufficient4]
        let qd be num;
        assume d' = 8 * qd + 3 [hyp3];
        thus jacobi (d',p) =
        -- &1 pow ((p - 1) DIV 2 * (d' - 1) DIV 2) * jacobi (p,d')
        ==> jacobi (d',p) = --jacobi (p,d')
        proof
          (p - 1) DIV 2 = 2 * qp + 1 [first] by ASM_REWRITE_TAC
            [ARITH_RULE `((4 * qp + 3) - 1) DIV 2 = 2 * qp + 1`], part, part2, part3, part4, part5, hyp2, hyp3;
          jacobi (d',p) =
          -- &1 pow ((2 * qp + 1) * (d' - 1) DIV 2) * jacobi (p,d')
          ==> jacobi (d',p) = --jacobi (p,d') [second]
          proof
            (d' - 1) DIV 2 = 4 * qd + 1 [first2] by ASM_REWRITE_TAC
              [ARITH_RULE `((8 * qd + 3) - 1) DIV 2 = 4 * qd + 1`], part, part2, part3, part4, part5, hyp2, hyp3;
            jacobi (d',p) = -- &1 pow ((2 * qp + 1) * (4 * qd + 1)) * jacobi (p,d')
            ==> jacobi (d',p) = --jacobi (p,d') [second2] by (REWRITE_TAC [INT_POW_NEG; INT_POW_ONE; EVEN_MULT; EVEN_ADD; ARITH] THEN INT_ARITH_TAC), part, part2, part3, part4, part5, hyp2, hyp3;
          qed by SUBGOAL_THEN `(d' - 1) DIV 2 = 4 * qd + 1` SUBST1_TAC, part, part2, part3, part4, part5, hyp2, hyp3, first2, second2;
        qed by SUBGOAL_THEN `(p - 1) DIV 2 = 2 * qp + 1` SUBST1_TAC, part, part2, part3, part4, part5, hyp2, hyp3, first, second;
      end;
    qed by FIRST_ASSUM
      ((o) (X_CHOOSE_TAC `qd:num`) (MATCH_MP CONG_3_MOD_8)), part, part2, part3, part4, part5, hyp2, sufficient4;
  end;
  jacobi (d',p) =
  -- &1 pow ((p - 1) DIV 2 * (d' - 1) DIV 2) * jacobi (p,d')
  ==> jacobi (d',p) = --jacobi (p,d') [sufficient2] by FIRST_ASSUM
    ((o) (X_CHOOSE_TAC `qp:num`) (MATCH_MP CONG_3_MOD_4)), part, part2, part3, part4, part5, sufficient3;
  (ODD p /\ ODD d'
   ==> jacobi (d',p) =
       (if coprime (p,d')
        then -- &1 pow ((p - 1) DIV 2 * (d' - 1) DIV 2) * jacobi (p,d')
        else &0))
  ==> jacobi (d',p) = --jacobi (p,d') [sufficient] by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, sufficient2;
qed by MP_TAC (SPECL [`p:num`; `d':num`] JACOBI_RECIPROCITY), part, part2, part3, part4, part5, sufficient;
|miz}));;

let JACOBI_NEG_3MOD4 = Miz3_inline.prove
 (`!p d:num.
     ODD p /\ ODD d /\ coprime(p,d) /\
     (p == 3) (mod 4) /\ (d == 3) (mod 8) /\
     jacobi(p,d) = &1
     ==> jacobi(d * (p - 1),p) = &1`,
  ("@binding:Autoformalization/three_squares.ml:1726:4:JACOBI_NEG_3MOD4:0", {miz|!p d. (ODD p /\
ODD d /\
coprime (p,d) /\
(p == 3) (mod 4) /\
(d == 3) (mod 8) /\
jacobi (p,d) = &1
==> jacobi (d * (p - 1),p) = &1)
proof
  let p d be num;
  assume ODD p /\
  ODD d /\
  coprime (p,d) /\
  (p == 3) (mod 4) /\
  (d == 3) (mod 8) /\
  jacobi (p,d) = &1 [hyp];
  jacobi (d,p) = --jacobi (p,d) [first]
  proof
    ODD p /\ ODD d /\ coprime (p,d) /\ (p == 3) (mod 4) /\ (d == 3) (mod 8) [sufficient3] by ASM_REWRITE_TAC [], hyp;
  qed by MATCH_MP_TAC JACOBI_FLIP_3MOD4, sufficient3;
  --jacobi (p,d) * -- &1 = &1 [second] by (ASM_REWRITE_TAC [] THEN INT_ARITH_TAC), hyp;
  jacobi (d,p) * -- &1 = &1 [sufficient2] by SUBGOAL_THEN `jacobi(d,p) = -- jacobi(p,d)` SUBST1_TAC, hyp, first, second;
  jacobi (d,p) * jacobi (p - 1,p) = &1 [sufficient] by ASM_SIMP_TAC [JACOBI_M1_3MOD4], hyp, sufficient2;
qed by REWRITE_TAC [JACOBI_LMUL], sufficient;
|miz}));;

let QR_MOD_P_5MOD8 = Miz3_inline.prove
 (`!p d':num.
     prime p /\ ODD d' /\ coprime(p,d') /\
     (p == 3) (mod 4) /\ (d' == 3) (mod 8) /\
     (2 * p == d' - 1) (mod d')
     ==> ?x. (x EXP 2 + d' == 0) (mod p)`,
  ("@binding:Autoformalization/three_squares.ml:1739:4:QR_MOD_P_5MOD8:0", {miz|!p d'. (prime p /\
ODD d' /\
coprime (p,d') /\
(p == 3) (mod 4) /\
(d' == 3) (mod 8) /\
(2 * p == d' - 1) (mod d')
==> (exists x. (x EXP 2 + d' == 0) (mod p)))
proof
  let p d' be num;
  assume prime p /\
  ODD d' /\
  coprime (p,d') /\
  (p == 3) (mod 4) /\
  (d' == 3) (mod 8) /\
  (2 * p == d' - 1) (mod d') [hyp];
  ODD p [fact] by MATCH_MP_TAC ODD_OF_3MOD4, hyp;
  ODD p /\
  ODD d' /\
  coprime (p,d') /\
  (p == 3) (mod 4) /\
  (d' == 3) (mod 8) /\
  jacobi (p,d') = &1 [sufficient3] by ASM_SIMP_TAC [JACOBI_P_DPRIME], hyp, fact;
  jacobi (d' * (p - 1),p) = &1 [sufficient2] by MATCH_MP_TAC JACOBI_NEG_3MOD4, sufficient3;
  prime p /\ jacobi (d' * (p - 1),p) = &1 [sufficient] by ASM_REWRITE_TAC [], hyp, fact, sufficient2;
qed by MATCH_MP_TAC JACOBI_NEGATIVE_SQUARE, sufficient;
|miz}));;

let DIRICHLET_PRIME_5MOD8 = Miz3_inline.prove
 (`!k:num. ?p. prime p /\ (p == 12 * k + 7) (mod (4 * (8 * k + 5)))`,
  ("@binding:Autoformalization/three_squares.ml:1754:4:DIRICHLET_PRIME_5MOD8:0", {miz|!k. (exists p. prime p /\ (p == 12 * k + 7) (mod (4 * (8 * k + 5))))
proof
  let k be num;
  1 < 4 * (8 * k + 5) /\ coprime (12 * k + 7,4 * (8 * k + 5)) [sufficient]
  proof
    thus 1 < 4 * (8 * k + 5) by ARITH_TAC;
    thus coprime (12 * k + 7,4 * (8 * k + 5))
    proof
      ODD (12 * k + 7) /\ 3 * (8 * k + 5) = 2 * (12 * k + 7) + 1 [sufficient2] by (REWRITE_TAC [ODD_ADD; ODD_MULT; ARITH] THEN ARITH_TAC);
    qed by MATCH_MP_TAC
      (SPECL [`12*k+7`; `8*k+5`; `3`]
         COPRIME_DIRICHLET), sufficient2;
  end;
qed by MATCH_MP_TAC DIRICHLET_PRIME_CONG, sufficient;
|miz}));;

let THREE_SQ_5MOD8 = Miz3_inline.prove
 (`!k:num. ?u v w:int. u pow 2 + v pow 2 + w pow 2 = &(8 * k + 5)`,
  ("@binding:Autoformalization/three_squares.ml:1761:4:THREE_SQ_5MOD8:0", {miz|!k. (exists (u :int) v w. (u :int) pow 2 + v pow 2 + w pow 2 = &(8 * k + 5))
proof
  let k be num;
  now [sufficient2]
    let p be num;
    assume prime p [hyp];
    assume (p == 12 * k + 7) (mod (4 * (8 * k + 5))) [hyp2];
    thus exists (u :int) v w. (u :int) pow 2 + v pow 2 + w pow 2 = &(8 * k + 5)
    proof
      exists j. p = 4 * (8 * k + 5) * j + 12 * k + 7 [first]
      proof
        12 * k + 7 < 4 * (8 * k + 5) [first2] by ARITH_TAC, hyp, hyp2;
        ((p == 12 * k + 7) (mod (4 * (8 * k + 5))) <=>
         (exists q. p = q * 4 * (8 * k + 5) + 12 * k + 7))
        ==> (exists j. p = 4 * (8 * k + 5) * j + 12 * k + 7) [second]
        proof
          forall q.
              p = q * 4 * (8 * k + 5) + 12 * k + 7
              ==> p = 4 * (8 * k + 5) * q + 12 * k + 7 [sufficient5] by ARITH_TAC, hyp, hyp2;
          (exists q. p = q * 4 * (8 * k + 5) + 12 * k + 7)
          ==> (exists j. p = 4 * (8 * k + 5) * j + 12 * k + 7) [sufficient4] by MATCH_MP_TAC MONO_EXISTS, sufficient5;
        qed by ASM_REWRITE_TAC [], hyp, hyp2, sufficient4;
        (12 * k + 7 < 4 * (8 * k + 5)
         ==> ((p == 12 * k + 7) (mod (4 * (8 * k + 5))) <=>
              (exists q. p = q * 4 * (8 * k + 5) + 12 * k + 7)))
        ==> (exists j. p = 4 * (8 * k + 5) * j + 12 * k + 7) [sufficient3] by ANTS_TAC, hyp, hyp2, first2, second;
      qed by MP_TAC
        (SPECL [`4*(8*k+5)`; `12*k+7`; `p:num`]
           CONG_CASE), hyp, hyp2, sufficient3;
      now [second2]
        let j be num;
        assume p = 4 * (8 * k + 5) * j + 12 * k + 7 [hyp3];
        thus exists (u :int) v w. (u :int) pow 2 + v pow 2 + w pow 2 = &(8 * k + 5)
        proof
          set d' = 8 * j + 3 [definition];
          8 * j + 3 = d' [fold] by SYM, definition;
          set m = 8 * k + 5 [definition2];
          8 * k + 5 = m [fold2] by SYM, definition2;
          (p == 12 * k + 7) (mod (4 * m)) [given2] by SUBS, fold2, hyp2;
          p = 4 * m * j + 12 * k + 7 [given3] by SUBS, fold2, hyp3;
          2 * p = d' * m - 1 /\ 2 * p + 1 = d' * m [first3]
          proof
            p = 4 * m * j + 12 * k + 7 ==> 2 * p = d' * m - 1 /\ 2 * p + 1 = d' * m [sufficient6] by (MAP_EVERY EXPAND_TAC ["d'"; "m"] THEN ARITH_TAC), hyp, given2, fold, fold2;
          qed by MATCH_MP_TAC, sufficient6, given3;
          now [second3]
            assume 2 * p = d' * m - 1 [hyp4];
            assume 2 * p + 1 = d' * m [hyp5];
            thus exists (u :int) v w. (u :int) pow 2 + v pow 2 + w pow 2 = &m
            proof
              (d' == 3) (mod 8) [fact]
              proof
                (8 * j + 3 == 3) (mod 8) [sufficient14] by (REWRITE_TAC [CONG; ARITH_RULE `8*j+3 = j*8+3`] THEN SIMP_TAC [MOD_MULT_ADD]), hyp, given2, given3, fold, fold2, hyp4, hyp5;
              qed by EXPAND_TAC "d'", hyp, given2, given3, fold, fold2, hyp4, hyp5, sufficient14;
              ODD d' [fact2] by (EXPAND_TAC "d'" THEN REWRITE_TAC [ODD_ADD; ODD_MULT; ARITH]), hyp, given2, given3, fold, fold2, hyp4, hyp5, fact;
              (p == 3) (mod 4) [fact3] by (ASM_REWRITE_TAC
                [CONG; ARITH_RULE `4*m*j+12*k+7 = (m*j+3*k+1)*4+3`] THEN SIMP_TAC [MOD_MULT_ADD]), hyp, given2, given3, fold, fold2, hyp4, hyp5, fact, fact2;
              ODD p [fact4] by ASM_MESON_TAC [ODD_OF_3MOD4], hyp, given2, given3, fold, fold2, hyp4, hyp5, fact, fact2, fact3;
              (2 * p == d' - 1) (mod d') [fact5]
              proof
                d' divides d' [sufficient13] by REWRITE_TAC [DIVIDES_REFL];
                d' divides d' * m [sufficient12] by MATCH_MP_TAC DIVIDES_RMUL, sufficient13;
                d' divides 2 * p + 1 [sufficient11] by REWRITE_TAC [ASSUME `2 * p + 1 = d' * m`], sufficient12;
                d' = 0 /\ 2 * p = 0 \/ d' divides 2 * p + 1 [sufficient10] by DISJ2_TAC, hyp, given2, given3, fold, fold2, hyp4, hyp5, fact, fact2, fact3, fact4, sufficient11;
              qed by REWRITE_TAC [CONG_MINUS1], sufficient10;
              coprime (p,d') [fact6]
              proof
                prime p /\ 2 * p + 1 = d' * m [sufficient9] by ASM_REWRITE_TAC [], hyp, given2, given3, fold, fold2, hyp4, hyp5, fact, fact2, fact3, fact4, fact5;
              qed by MATCH_MP_TAC
                (SPECL
                   [`p:num`;
                   `2`;
                   `d':num`;
                   `m:num`] COPRIME_FROM_MULTP1), sufficient9;
              1 < m [sufficient8] by (MAP_EVERY EXPAND_TAC ["d'"; "m"] THEN ARITH_TAC), hyp, given2, given3, fold, fold2, hyp4, hyp5, fact, fact2, fact3, fact4, fact5, fact6;
              ODD p /\
              ODD d' /\
              (exists x. (x EXP 2 + d' == 0) (mod p)) /\
              2 * p + 1 = d' * m /\
              1 < m [sufficient7] by ASM_SIMP_TAC [QR_MOD_P_5MOD8], hyp, given2, given3, fold, fold2, hyp4, hyp5, fact, fact2, fact3, fact4, fact5, fact6, sufficient8;
            qed by MATCH_MP_TAC
              (SPECL [`p:num`; `d':num`; `m:num`]
                 LEGENDRE_TAIL_2P), sufficient7;
          end;
          exists (u :int) v w. (u :int) pow 2 + v pow 2 + w pow 2 = &m [result] by SUBGOAL_THEN `2 * p = d' * m - 1 /\ 2 * p + 1 = d' * m`
            STRIP_ASSUME_TAC, hyp, given2, given3, fold, fold2, first3, second3;
        qed by SUBS, definition2, result;
      end;
    qed by SUBGOAL_THEN `?j. p = 4*(8*k+5)*j + (12*k+7)`
      (X_CHOOSE_TAC `j:num`), hyp, hyp2, first, second2;
  end;
  (exists p. prime p /\ (p == 12 * k + 7) (mod (4 * (8 * k + 5))))
  ==> (exists (u :int) v w.
           (u :int) pow 2 + v pow 2 + w pow 2 = &(8 * k + 5)) [sufficient] by DISCH_THEN (X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC), sufficient2;
qed by MP_TAC (SPEC `k:num` DIRICHLET_PRIME_5MOD8), sufficient;
|miz}));;

(* ========================================================================= *)
(* FINAL ASSEMBLY: the full Legendre three-square theorem (?x y z. x^2 + y^2 *)
(*   + z^2 = n) <=> ~(?a m. n = 4^a (8m+7)). Backward direction by complete  *)
(*   induction on n: if n is not of the excluded form then n MOD 8 in        *)
(*   {1,2,3,5,6} (handled by the residue cases above), or n MOD 8 in {0,4}   *)
(*   (so 4 | n; descend to n DIV 4, which is also not of the excluded form,  *)
(*   and lift by THREE_SQ_DOUBLE), the case n MOD 8 = 7 being excluded by    *)
(*   hypothesis. Forward direction is NOT_THREE_SQUARES.                     *)
(* ========================================================================= *)

let THREE_SQ_1MOD8_NUM = Miz3_inline.prove
 (`!k:num. ?x y z:num. x EXP 2 + y EXP 2 + z EXP 2 = 8 * k + 1`,
  ("@binding:Autoformalization/three_squares.ml:1815:4:THREE_SQ_1MOD8_NUM:0", {miz|forall k. exists x y z. x EXP 2 + y EXP 2 + z EXP 2 = 8 * k + 1
proof
  let k be num;
  exists (u :int) v w. (u :int) pow 2 + v pow 2 + w pow 2 = &(8 * k + 1) [sufficient] by REWRITE_TAC [THREE_SQ_1MOD8];
qed by MATCH_MP_TAC THREE_SQ_INT_TO_NUM, sufficient;
|miz}));;

let THREE_SQ_5MOD8_NUM = Miz3_inline.prove
 (`!k:num. ?x y z:num. x EXP 2 + y EXP 2 + z EXP 2 = 8 * k + 5`,
  ("@binding:Autoformalization/three_squares.ml:1820:4:THREE_SQ_5MOD8_NUM:0", {miz|forall k. exists x y z. x EXP 2 + y EXP 2 + z EXP 2 = 8 * k + 5
proof
  let k be num;
  exists (u :int) v w. (u :int) pow 2 + v pow 2 + w pow 2 = &(8 * k + 5) [sufficient] by REWRITE_TAC [THREE_SQ_5MOD8];
qed by MATCH_MP_TAC THREE_SQ_INT_TO_NUM, sufficient;
|miz}));;

let THREE_SQ_2MOD4_NUM = Miz3_inline.prove
 (`!n:num.
     1 < n /\ (n == 2) (mod 4)
     ==> ?x y z:num. x EXP 2 + y EXP 2 + z EXP 2 = n`,
  ("@binding:Autoformalization/three_squares.ml:1825:4:THREE_SQ_2MOD4_NUM:0", {miz|!n. (1 < n /\ (n == 2) (mod 4)
==> (exists x y z. x EXP 2 + y EXP 2 + z EXP 2 = n))
proof
  let n be num;
  assume 1 < n /\ (n == 2) (mod 4) [hyp];
  exists (u :int) v w. (u :int) pow 2 + v pow 2 + w pow 2 = &n [sufficient] by MATCH_MP_TAC THREE_SQ_2MOD4, hyp;
qed by MATCH_MP_TAC THREE_SQ_INT_TO_NUM, sufficient;
|miz}));;

let THREE_SQ_RESIDUE_NUM = Miz3_inline.prove
 (`!n:num.
     (n MOD 8 = 1 \/ n MOD 8 = 2 \/ n MOD 8 = 3 \/
      n MOD 8 = 5 \/ n MOD 8 = 6)
     ==> ?x y z:num. x EXP 2 + y EXP 2 + z EXP 2 = n`,
  ("@binding:Autoformalization/three_squares.ml:1832:4:THREE_SQ_RESIDUE_NUM:0", {miz|!n. (n MOD 8 = 1 \/ n MOD 8 = 2 \/ n MOD 8 = 3 \/ n MOD 8 = 5 \/ n MOD 8 = 6
==> (exists x y z. x EXP 2 + y EXP 2 + z EXP 2 = n))
proof
  let n be num;
  n DIV 8 * 8 + n MOD 8 = n
  ==> n MOD 8 = 1 \/
      n MOD 8 = 2 \/
      n MOD 8 = 3 \/
      n MOD 8 = 5 \/
      n MOD 8 = 6
  ==> (exists x y z. x EXP 2 + y EXP 2 + z EXP 2 = n) [sufficient]
  proof
    set k = n DIV 8 [definition];
    n DIV 8 = k [fold] by SYM, definition;
    now [branch]
      assume n MOD 8 = 1 [hyp];
      thus exists x y z. x EXP 2 + y EXP 2 + z EXP 2 = k * 8 + n MOD 8
      proof
        exists x y z. x EXP 2 + y EXP 2 + z EXP 2 = 8 * k + 1 [sufficient3] by REWRITE_TAC [THREE_SQ_1MOD8_NUM; THREE_SQ_3MOD8_NUM; THREE_SQ_5MOD8_NUM];
      qed by ASM_REWRITE_TAC [ARITH_RULE `k * 8 + r = 8 * k + r`], fold, hyp, sufficient3;
    end;
    now [branch2]
      assume n MOD 8 = 2 [hyp2];
      thus exists x y z. x EXP 2 + y EXP 2 + z EXP 2 = k * 8 + n MOD 8
      proof
        (8 * k + 2 == 2) (mod 4) [sufficient6] by (REWRITE_TAC [CONG; ARITH_RULE `8*k+2 = (2*k)*4+2`] THEN SIMP_TAC [MOD_MULT_ADD]), fold, hyp2;
        1 < 8 * k + 2 /\ (8 * k + 2 == 2) (mod 4) [sufficient5] by thenl_ CONJ_TAC [ARITH_TAC; ALL_TAC], fold, hyp2, sufficient6;
        exists x y z. x EXP 2 + y EXP 2 + z EXP 2 = 8 * k + 2 [sufficient4] by MATCH_MP_TAC THREE_SQ_2MOD4_NUM, sufficient5;
      qed by ASM_REWRITE_TAC [ARITH_RULE `k * 8 + r = 8 * k + r`], fold, hyp2, sufficient4;
    end;
    now [branch3]
      assume n MOD 8 = 3 [hyp3];
      thus exists x y z. x EXP 2 + y EXP 2 + z EXP 2 = k * 8 + n MOD 8
      proof
        exists x y z. x EXP 2 + y EXP 2 + z EXP 2 = 8 * k + 3 [sufficient7] by REWRITE_TAC [THREE_SQ_1MOD8_NUM; THREE_SQ_3MOD8_NUM; THREE_SQ_5MOD8_NUM];
      qed by ASM_REWRITE_TAC [ARITH_RULE `k * 8 + r = 8 * k + r`], fold, hyp3, sufficient7;
    end;
    now [branch4]
      assume n MOD 8 = 5 [hyp4];
      thus exists x y z. x EXP 2 + y EXP 2 + z EXP 2 = k * 8 + n MOD 8
      proof
        exists x y z. x EXP 2 + y EXP 2 + z EXP 2 = 8 * k + 5 [sufficient8] by REWRITE_TAC [THREE_SQ_1MOD8_NUM; THREE_SQ_3MOD8_NUM; THREE_SQ_5MOD8_NUM];
      qed by ASM_REWRITE_TAC [ARITH_RULE `k * 8 + r = 8 * k + r`], fold, hyp4, sufficient8;
    end;
    now [branch5]
      assume n MOD 8 = 6 [hyp5];
      thus exists x y z. x EXP 2 + y EXP 2 + z EXP 2 = k * 8 + n MOD 8
      proof
        (8 * k + 6 == 2) (mod 4) [sufficient11] by (REWRITE_TAC [CONG; ARITH_RULE `8*k+6 = (2*k+1)*4+2`] THEN SIMP_TAC [MOD_MULT_ADD]), fold, hyp5;
        1 < 8 * k + 6 /\ (8 * k + 6 == 2) (mod 4) [sufficient10] by thenl_ CONJ_TAC [ARITH_TAC; ALL_TAC], fold, hyp5, sufficient11;
        exists x y z. x EXP 2 + y EXP 2 + z EXP 2 = 8 * k + 6 [sufficient9] by MATCH_MP_TAC THREE_SQ_2MOD4_NUM, sufficient10;
      qed by ASM_REWRITE_TAC [ARITH_RULE `k * 8 + r = 8 * k + r`], fold, hyp5, sufficient9;
    end;
    n MOD 8 = 1 \/ n MOD 8 = 2 \/ n MOD 8 = 3 \/ n MOD 8 = 5 \/ n MOD 8 = 6
    ==> (exists x y z. x EXP 2 + y EXP 2 + z EXP 2 = k * 8 + n MOD 8) [sufficient2] by STRIP_TAC, fold, branch, branch2, branch3, branch4, branch5;
    k * 8 + n MOD 8 = n
    ==> n MOD 8 = 1 \/
        n MOD 8 = 2 \/
        n MOD 8 = 3 \/
        n MOD 8 = 5 \/
        n MOD 8 = 6
    ==> (exists x y z. x EXP 2 + y EXP 2 + z EXP 2 = n) [result] by DISCH_THEN
      (fun th -> GEN_REWRITE_TAC ((o) RAND_CONV ONCE_DEPTH_CONV) [SYM th]), fold, sufficient2;
  qed by SUBS, definition, result;
qed by MP_TAC (SPECL [`n:num`; `8`] (CONJUNCT1 DIVISION_SIMP)), sufficient;
|miz}));;

let MOD8_04_DIV4 = Miz3_inline.prove
 (`!n:num. (n MOD 8 = 0 \/ n MOD 8 = 4) ==> 4 divides n`,
  ("@binding:Autoformalization/three_squares.ml:1850:4:MOD8_04_DIV4:0", {miz|forall n. n MOD 8 = 0 \/ n MOD 8 = 4 ==> 4 divides n
proof
  let n be num;
  n MOD 4 = n MOD 8 MOD 4 [first] by REWRITE_TAC [ARITH_RULE `8 = 4 * 2`; MOD_MOD];
  n MOD 8 = 0 \/ n MOD 8 = 4 ==> n MOD 8 MOD 4 = 0 [second]
  proof
    now [first2]
      assume n MOD 8 = 0 [hyp];
      thus n MOD 8 MOD 4 = 0 by (ASM_REWRITE_TAC [] THEN CONV_TAC NUM_REDUCE_CONV), hyp;
    end;
    now [second2]
      assume n MOD 8 = 4 [hyp2];
      thus n MOD 8 MOD 4 = 0 by (ASM_REWRITE_TAC [] THEN CONV_TAC NUM_REDUCE_CONV), hyp2;
    end;
  qed by STRIP_TAC, first2, second2;
  n MOD 8 = 0 \/ n MOD 8 = 4 ==> n MOD 4 = 0 [sufficient] by SUBGOAL_THEN `n MOD 4 = n MOD 8 MOD 4` SUBST1_TAC, first, second;
qed by REWRITE_TAC [DIVIDES_MOD], sufficient;
|miz}));;

let DESCENT_NOT_FORM = Miz3_inline.prove
 (`!n:num.
     4 divides n /\ ~(?a m. n = 4 EXP a * (8 * m + 7))
     ==> ~(?a m. n DIV 4 = 4 EXP a * (8 * m + 7))`,
  ("@binding:Autoformalization/three_squares.ml:1857:4:DESCENT_NOT_FORM:0", {miz|!n.
    num_divides 4 n /\ ~(?a m. n = 4 EXP a * (8 * m + 7))
    ==> ~(?a m. n DIV 4 = 4 EXP a * (8 * m + 7)) [1]
proof
  let n be num;
  ~(?a m. n = 4 EXP a * (8 * m + 7))
  ==> num_divides 4 n
  ==> ~(?a m. n DIV 4 = 4 EXP a * (8 * m + 7)) [2]
  proof
    assume ~(?a m. n = 4 EXP a * (8 * m + 7)) [3];
    assume num_divides 4 n [4];
    !a m. ~(n DIV 4 = 4 EXP a * (8 * m + 7)) [5]
    proof
      let a m be num;
      n DIV 4 = 4 EXP a * (8 * m + 7) ==> F [6]
      proof
        assume n DIV 4 = 4 EXP a * (8 * m + 7) [7];
        !c. n = 4 * c ==> n = 4 * n DIV 4 [8]
        proof
          let c be num;
          assume n = 4 * c [9];
          (4 * c) DIV 4 = c [10]
            by MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC [DIV_MULT; ARITH]),4,9;
          (c * 4) DIV 4 = c [11]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "c * 4 = 4 * c")]),4,9,10;
          c * 4 = c * 4 [12] by MIZ3_HOL_CONTEXT [""; ""] (REFL_TAC),4,9;
          c * 4 = (c * 4) DIV 4 * 4 [13]
            by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "(c * 4) DIV 4 = c") SUBST1_TAC),4,9,11,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [ARITH_RULE (parse_term "4 * c = c * 4"); DIV_MULT; ARITH]),4,9,13;
        (?x. n = 4 * x) ==> n = 4 * n DIV 4 [14]
          by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "c:num"))),4,8;
        n = 4 * n DIV 4 [15]
          by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) MP_TAC (REWRITE_RULE [divides]))),4,14;
        n = 4 * 4 EXP a * (8 * m + 7) [16]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) SUBST1_TAC SYM)),4,7,15;
        n = 4 EXP SUC a * (8 * m + 7) [17]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXP; GSYM MULT_ASSOC]),4,7,16;
        ?a m. n = 4 EXP a * (8 * m + 7) [18]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "SUC a"; parse_term "m:num"]),4,7,17;
        ~(?a m. n = 4 EXP a * (8 * m + 7)) ==> F [19]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC []),4,7,18;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(?a m. n = 4 EXP a * (8 * m + 7))")),4,3,7,19;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),4,3,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NOT_EXISTS_THM]),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

let DIV4_LESS = Miz3_inline.prove
 (`!n:num. ~(n = 0) /\ 4 divides n ==> n DIV 4 < n`,
  ("@binding:Autoformalization/three_squares.ml:1875:4:DIV4_LESS:0", {miz|forall n. ~(n = 0) /\ 4 divides n ==> n DIV 4 < n
proof
  let n be num;
  assume ~(n = 0) /\ 4 divides n [hyp];
  ~(n = 0) [part] by MESON_TAC, hyp;
  4 divides n [part2] by MESON_TAC, hyp;
  exists x. n = 4 * x [fact] by REWRITE_RULE [divides], part2;
  now [sufficient2]
    let c be num;
    assume ~(4 * c = 0) [hyp2];
    assume 4 divides 4 * c [hyp3];
    thus (4 * c) DIV 4 < 4 * c
    proof
      (4 * c) DIV 4 = c [first] by SIMP_TAC [DIV_MULT; ARITH];
      c < 4 * c [second] by ASM_ARITH_TAC, hyp2;
    qed by SUBGOAL_THEN `(4 * c) DIV 4 = c` SUBST1_TAC, hyp2, hyp3, first, second;
  end;
  (exists x. n = 4 * x) ==> n DIV 4 < n [sufficient] by DISCH_THEN (X_CHOOSE_THEN `c:num` SUBST_ALL_TAC), part, part2, sufficient2;
qed by MATCH_MP_TAC, sufficient, fact;
|miz}));;

let MOD8_7_FORM = Miz3_inline.prove
 (`!n:num. n MOD 8 = 7 ==> ?a m. n = 4 EXP a * (8 * m + 7)`,
  ("@binding:Autoformalization/three_squares.ml:1883:4:MOD8_7_FORM:0", {miz|forall n. n MOD 8 = 7 ==> (exists a m. n = 4 EXP a * (8 * m + 7))
proof
  let n be num;
  assume n MOD 8 = 7 [hyp];
  n DIV 8 * 8 + n MOD 8 = n ==> n = 8 * n DIV 8 + 7 [sufficient3] by (ASM_REWRITE_TAC [] THEN ARITH_TAC), hyp;
  n = 8 * n DIV 8 + 7 [sufficient2] by MP_TAC (SPECL [`n:num`; `8`] (CONJUNCT1 DIVISION_SIMP)), hyp, sufficient3;
  n = 4 EXP 0 * (8 * n DIV 8 + 7) [sufficient] by REWRITE_TAC [EXP; MULT_CLAUSES], sufficient2;
qed by MAP_EVERY EXISTS_TAC [`0:num`; `n DIV 8`], hyp, sufficient;
|miz}));;

let THREE_SQ_NOT_FORM = Miz3_inline.prove
 (`!n:num.
     ~(?a m. n = 4 EXP a * (8 * m + 7))
     ==> ?x y z:num. x EXP 2 + y EXP 2 + z EXP 2 = n`,
  ("@binding:Autoformalization/three_squares.ml:1891:4:THREE_SQ_NOT_FORM:0", {miz|!n.
    ~(?a m. n = 4 EXP a * (8 * m + 7))
    ==> (?x y z. x EXP 2 + y EXP 2 + z EXP 2 = n) [1]
proof
  !n.
      (!m.
           m < n
           ==> ~(?a m'. m = 4 EXP a * (8 * m' + 7))
           ==> (?x y z. x EXP 2 + y EXP 2 + z EXP 2 = m))
      ==> ~(?a m. n = 4 EXP a * (8 * m + 7))
      ==> (?x y z. x EXP 2 + y EXP 2 + z EXP 2 = n) [2]
  proof
    let n be num;
    (!m.
    m < n
    ==> ~(?a m'. m = 4 EXP a * (8 * m' + 7))
    ==> (?x y z. x EXP 2 + y EXP 2 + z EXP 2 = m))
    ==> ~(?a m. n = 4 EXP a * (8 * m + 7))
    ==> (?x y z. x EXP 2 + y EXP 2 + z EXP 2 = n) [3]
    proof
      assume !m.
                 m < n
                 ==> ~(?a m'. m = 4 EXP a * (8 * m' + 7))
                 ==> (?x y z. x EXP 2 + y EXP 2 + z EXP 2 = m) [4];
      ~(?a m. n = 4 EXP a * (8 * m + 7))
      ==> (?x y z. x EXP 2 + y EXP 2 + z EXP 2 = n) [5]
      proof
        assume ~(?a m. n = 4 EXP a * (8 * m + 7)) [6];
        n = 0 ==> (?x y z. x EXP 2 + y EXP 2 + z EXP 2 = n) [7]
        proof
          assume n = 0 [8];
          0 EXP 2 + 0 EXP 2 + 0 EXP 2 = 0 [9]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC NUM_REDUCE_CONV),4,6,8;
          0 EXP 2 + 0 EXP 2 + 0 EXP 2 = n [10]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,6,8,9;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "0:num"; parse_term "0"; parse_term "0"]),4,6,8,10;
        ~(n = 0) ==> (?x y z. x EXP 2 + y EXP 2 + z EXP 2 = n) [11]
        proof
          assume ~(n = 0) [12];
          n MOD 8 = 1 \/
          n MOD 8 = 2 \/
          n MOD 8 = 3 \/
          n MOD 8 = 5 \/
          n MOD 8 = 6
          ==> (?x y z. x EXP 2 + y EXP 2 + z EXP 2 = n) [13]
          proof
            assume n MOD 8 = 1 \/
                   n MOD 8 = 2 \/
                   n MOD 8 = 3 \/
                   n MOD 8 = 5 \/
                   n MOD 8 = 6 [14];
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC THREE_SQ_RESIDUE_NUM),4,6,12,14,14;
          (n MOD 8 = 0 \/ n MOD 8 = 4) \/ n MOD 8 = 7
          ==> (?x y z. x EXP 2 + y EXP 2 + z EXP 2 = n) [15]
          proof
            assume (n MOD 8 = 0 \/ n MOD 8 = 4) \/ n MOD 8 = 7 [16];
            n MOD 8 = 0 \/ n MOD 8 = 4
            ==> (?x y z. x EXP 2 + y EXP 2 + z EXP 2 = n) [17]
            proof
              assume n MOD 8 = 0 \/ n MOD 8 = 4 [18];
              num_divides 4 n [19]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC MOD8_04_DIV4),4,6,12,18,18;
              num_divides 4 n
              ==> (?x y z. x EXP 2 + y EXP 2 + z EXP 2 = n) [20]
              proof
                assume num_divides 4 n [21];
                ~(n = 0) /\ num_divides 4 n [22]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),6,12,18,21;
                n DIV 4 < n [23]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC DIV4_LESS),6,12,18,21,22;
                num_divides 4 n /\ ~(?a m'. n = 4 EXP a * (8 * m' + 7)) [24]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),6,12,18,21;
                ~(?a m'. n DIV 4 = 4 EXP a * (8 * m' + 7)) [25]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC DESCENT_NOT_FORM),6,12,18,21,24;
                (~(?a m'. n DIV 4 = 4 EXP a * (8 * m' + 7))
                 ==> (?x y z. x EXP 2 + y EXP 2 + z EXP 2 = n DIV 4))
                ==> (?x y z. x EXP 2 + y EXP 2 + z EXP 2 = n DIV 4) [26]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),6,12,18,21,25;
                (n DIV 4 < n
                 ==> ~(?a m'. n DIV 4 = 4 EXP a * (8 * m' + 7))
                 ==> (?x y z. x EXP 2 + y EXP 2 + z EXP 2 = n DIV 4))
                ==> (?x y z. x EXP 2 + y EXP 2 + z EXP 2 = n DIV 4) [27]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ANTS_TAC),6,12,18,21,23,26;
                ?x y z. x EXP 2 + y EXP 2 + z EXP 2 = n DIV 4 [28]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "n DIV 4")))),4,6,12,18,21,27;
                !c. 4 * (4 * c) DIV 4 = 4 * c [29]
                proof
                  let c be num;
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (SIMP_TAC [DIV_MULT; ARITH]),4,6,12,18,21;
                4 * n DIV 4 = n [30] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "c:num") SUBST1_TAC)
     (REWRITE_RULE [divides]))),4,6,12,18,21,29;
                (?x y z. x EXP 2 + y EXP 2 + z EXP 2 = n)
                ==> (?x y z. x EXP 2 + y EXP 2 + z EXP 2 = n) [31]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC []),4,6,12,18,21;
                (?x y z. x EXP 2 + y EXP 2 + z EXP 2 = 4 * n DIV 4)
                ==> (?x y z. x EXP 2 + y EXP 2 + z EXP 2 = n) [32]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "4 * (n DIV 4) = n") SUBST1_TAC),4,6,12,18,21,30,31;
                (?x y z. x EXP 2 + y EXP 2 + z EXP 2 = n DIV 4)
                ==> (?x y z. x EXP 2 + y EXP 2 + z EXP 2 = n) [33]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP THREE_SQ_DOUBLE))),4,6,12,18,21,32;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?x y z:num. x EXP 2 + y EXP 2 + z EXP 2 = n DIV 4")
  MP_TAC),4,6,12,18,21,28,33;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "4 divides n") ASSUME_TAC),4,6,12,18,19,20;
            n MOD 8 = 7 ==> (?x y z. x EXP 2 + y EXP 2 + z EXP 2 = n) [34]
            proof
              assume n MOD 8 = 7 [35];
              (n MOD 8 = 7 ==> (?a m. n = 4 EXP a * (8 * m + 7)))
              ==> (?x y z. x EXP 2 + y EXP 2 + z EXP 2 = n) [36]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),4,6,12,35;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "n:num") MOD8_7_FORM)),4,6,12,35,36;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (FIRST_X_ASSUM DISJ_CASES_TAC),4,6,12,16,17,34;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (DISJ_CASES_TAC
  (ARITH_RULE
     (parse_term
        "(n MOD 8 = 1 \\/ n MOD 8 = 2 \\/ n MOD 8 = 3 \\/ n MOD 8 = 5\n     \\/ n MOD 8 = 6) \\/\n    (n MOD 8 = 0 \\/ n MOD 8 = 4) \\/ n MOD 8 = 7"))),4,6,12,13,15;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "n = 0")),4,6,7,11;
    qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC num_WF),2;
|miz}));;

let LEGENDRE_THREE_SQUARES = Miz3_inline.prove
 (`!n:num.
     (?x y z:num. x EXP 2 + y EXP 2 + z EXP 2 = n) <=>
     ~(?a m. n = 4 EXP a * (8 * m + 7))`,
  ("@binding:Autoformalization/three_squares.ml:1925:4:LEGENDRE_THREE_SQUARES:0", {miz|!n. ((exists x y z. x EXP 2 + y EXP 2 + z EXP 2 = n) <=>
~(exists a m. n = 4 EXP a * (8 * m + 7))) by MESON_TAC [NOT_THREE_SQUARES; THREE_SQ_NOT_FORM];
|miz}));;

(* ========================================================================= *)
(* Gauss's triangular number theorem: every natural number is a sum of three *)
(* triangular numbers. This is the corollary that 8n + 3 is a sum of three   *)
(* squares iff n = T_a + T_b + T_c. A number congruent to 3 mod 8 that is a  *)
(* sum of three squares has all three summands odd (squares are 0, 1, 4 mod  *)
(* 8, and only 1 + 1 + 1 = 3 mod 8), and 8 T_k + 1 = (2k+1)^2. Here we       *)
(* package the reduction (the corollary), which together with                *)
(* three-squares-for-(8n+3) yields the theorem.                              *)
(* ========================================================================= *)

let REM_8_CASES = Miz3_inline.prove
 (`!x:int. x rem &8 = &0 \/ x rem &8 = &1 \/ x rem &8 = &2 \/ x rem &8 = &3 \/
           x rem &8 = &4 \/ x rem &8 = &5 \/ x rem &8 = &6 \/ x rem &8 = &7`,
  ("@binding:Autoformalization/three_squares.ml:1941:4:REM_8_CASES:0", {miz|!x. (x rem &8 = &0 \/
x rem &8 = &1 \/
x rem &8 = &2 \/
x rem &8 = &3 \/
x rem &8 = &4 \/
x rem &8 = &5 \/
x rem &8 = &6 \/
x rem &8 = &7)
proof
  let x be int;
qed by (MP_TAC (SPECL [`x:int`; `&8:int`] INT_DIVISION) THEN INT_ARITH_TAC);
|miz}));;

let SQ_MOD_8 = Miz3_inline.prove
 (`!x:int.
     (x pow 2) rem &8 = &0 \/
     (x pow 2) rem &8 = &1 \/
     (x pow 2) rem &8 = &4`,
  ("@binding:Autoformalization/three_squares.ml:1947:4:SQ_MOD_8:0", {miz|!x. (x pow 2 rem &8 = &0 \/ x pow 2 rem &8 = &1 \/ x pow 2 rem &8 = &4)
proof
  let x be int;
  now [branch]
    assume x rem &8 = &0 [hyp];
    thus (x rem &8) pow 2 rem &8 = &0 \/
    (x rem &8) pow 2 rem &8 = &1 \/
    (x rem &8) pow 2 rem &8 = &4 by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), hyp;
  end;
  now [branch2]
    assume x rem &8 = &1 [hyp2];
    thus (x rem &8) pow 2 rem &8 = &0 \/
    (x rem &8) pow 2 rem &8 = &1 \/
    (x rem &8) pow 2 rem &8 = &4 by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), hyp2;
  end;
  now [branch3]
    assume x rem &8 = &2 [hyp3];
    thus (x rem &8) pow 2 rem &8 = &0 \/
    (x rem &8) pow 2 rem &8 = &1 \/
    (x rem &8) pow 2 rem &8 = &4 by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), hyp3;
  end;
  now [branch4]
    assume x rem &8 = &3 [hyp4];
    thus (x rem &8) pow 2 rem &8 = &0 \/
    (x rem &8) pow 2 rem &8 = &1 \/
    (x rem &8) pow 2 rem &8 = &4 by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), hyp4;
  end;
  now [branch5]
    assume x rem &8 = &4 [hyp5];
    thus (x rem &8) pow 2 rem &8 = &0 \/
    (x rem &8) pow 2 rem &8 = &1 \/
    (x rem &8) pow 2 rem &8 = &4 by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), hyp5;
  end;
  now [branch6]
    assume x rem &8 = &5 [hyp6];
    thus (x rem &8) pow 2 rem &8 = &0 \/
    (x rem &8) pow 2 rem &8 = &1 \/
    (x rem &8) pow 2 rem &8 = &4 by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), hyp6;
  end;
  now [branch7]
    assume x rem &8 = &6 [hyp7];
    thus (x rem &8) pow 2 rem &8 = &0 \/
    (x rem &8) pow 2 rem &8 = &1 \/
    (x rem &8) pow 2 rem &8 = &4 by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), hyp7;
  end;
  now [branch8]
    assume x rem &8 = &7 [hyp8];
    thus (x rem &8) pow 2 rem &8 = &0 \/
    (x rem &8) pow 2 rem &8 = &1 \/
    (x rem &8) pow 2 rem &8 = &4 by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), hyp8;
  end;
  x rem &8 = &0 \/
  x rem &8 = &1 \/
  x rem &8 = &2 \/
  x rem &8 = &3 \/
  x rem &8 = &4 \/
  x rem &8 = &5 \/
  x rem &8 = &6 \/
  x rem &8 = &7
  ==> (x rem &8) pow 2 rem &8 = &0 \/
      (x rem &8) pow 2 rem &8 = &1 \/
      (x rem &8) pow 2 rem &8 = &4 [sufficient2] by STRIP_TAC, branch, branch2, branch3, branch4, branch5, branch6, branch7, branch8;
  (x rem &8) pow 2 rem &8 = &0 \/
  (x rem &8) pow 2 rem &8 = &1 \/
  (x rem &8) pow 2 rem &8 = &4 [sufficient] by MP_TAC (SPEC `x:int` REM_8_CASES), sufficient2;
qed by ONCE_REWRITE_TAC [GSYM INT_POW_REM], sufficient;
|miz}));;

let ODD_SQ_MOD_8 = Miz3_inline.prove
 (`!x:int. (x pow 2 rem &8 = &1) <=> ~(&2 divides x)`,
  ("@binding:Autoformalization/three_squares.ml:1956:4:ODD_SQ_MOD_8:0", {miz|forall x. x pow 2 rem &8 = &1 <=> ~(&2 divides x)
proof
  let x be int;
  x rem &2 = x rem &8 rem &2 [first] by MESON_TAC
    [INT_REM_REM_MUL;
    INT_ARITH
      `(int_of_num:num->int)8 =
  (int_mul:int->int->int) ((int_of_num:num->int)2) ((int_of_num:num->int)4)`];
  (x rem &8) pow 2 rem &8 = &1 <=> ~(x rem &8 rem &2 = &0) [second]
  proof
    now [branch]
      assume x rem &8 = &0 [hyp];
      thus (x rem &8) pow 2 rem &8 = &1 <=> ~(x rem &8 rem &2 = &0) by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), hyp;
    end;
    now [branch2]
      assume x rem &8 = &1 [hyp2];
      thus (x rem &8) pow 2 rem &8 = &1 <=> ~(x rem &8 rem &2 = &0) by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), hyp2;
    end;
    now [branch3]
      assume x rem &8 = &2 [hyp3];
      thus (x rem &8) pow 2 rem &8 = &1 <=> ~(x rem &8 rem &2 = &0) by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), hyp3;
    end;
    now [branch4]
      assume x rem &8 = &3 [hyp4];
      thus (x rem &8) pow 2 rem &8 = &1 <=> ~(x rem &8 rem &2 = &0) by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), hyp4;
    end;
    now [branch5]
      assume x rem &8 = &4 [hyp5];
      thus (x rem &8) pow 2 rem &8 = &1 <=> ~(x rem &8 rem &2 = &0) by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), hyp5;
    end;
    now [branch6]
      assume x rem &8 = &5 [hyp6];
      thus (x rem &8) pow 2 rem &8 = &1 <=> ~(x rem &8 rem &2 = &0) by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), hyp6;
    end;
    now [branch7]
      assume x rem &8 = &6 [hyp7];
      thus (x rem &8) pow 2 rem &8 = &1 <=> ~(x rem &8 rem &2 = &0) by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), hyp7;
    end;
    now [branch8]
      assume x rem &8 = &7 [hyp8];
      thus (x rem &8) pow 2 rem &8 = &1 <=> ~(x rem &8 rem &2 = &0) by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), hyp8;
    end;
    x rem &8 = &0 \/
    x rem &8 = &1 \/
    x rem &8 = &2 \/
    x rem &8 = &3 \/
    x rem &8 = &4 \/
    x rem &8 = &5 \/
    x rem &8 = &6 \/
    x rem &8 = &7
    ==> ((x rem &8) pow 2 rem &8 = &1 <=> ~(x rem &8 rem &2 = &0)) [sufficient3] by STRIP_TAC, branch, branch2, branch3, branch4, branch5, branch6, branch7, branch8;
  qed by MP_TAC (SPEC `x:int` REM_8_CASES), sufficient3;
  (x rem &8) pow 2 rem &8 = &1 <=> ~(x rem &2 = &0) [sufficient2] by SUBGOAL_THEN `x rem &2 = (x rem &8) rem &2` SUBST1_TAC, first, second;
  (x rem &8) pow 2 rem &8 = &1 <=> ~(&2 divides x) [sufficient] by REWRITE_TAC [GSYM INT_REM_EQ_0], sufficient2;
qed by ONCE_REWRITE_TAC [GSYM INT_POW_REM], sufficient;
|miz}));;

let SUM3_MOD8_CORE = Miz3_inline.prove
 (`!pu pv pw:int.
     (pu = &0 \/ pu = &1 \/ pu = &4) /\
     (pv = &0 \/ pv = &1 \/ pv = &4) /\
     (pw = &0 \/ pw = &1 \/ pw = &4) /\
     (pu + pv + pw) rem &8 = &3
     ==> pu = &1 /\ pv = &1 /\ pw = &1`,
  ("@binding:Autoformalization/three_squares.ml:1965:4:SUM3_MOD8_CORE:0", {miz|!pu pv pw.
    (pu = (int_of_num 0) \/ pu = (int_of_num 1) \/ pu = (int_of_num 4)) /\
    (pv = (int_of_num 0) \/ pv = (int_of_num 1) \/ pv = (int_of_num 4)) /\
    (pw = (int_of_num 0) \/ pw = (int_of_num 1) \/ pw = (int_of_num 4)) /\
    int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
    ==> pu = (int_of_num 1) /\
        pv = (int_of_num 1) /\
        pw = (int_of_num 1) [1]
proof
  let pu pv pw be int;
  int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
  ==> pw = (int_of_num 0)
  ==> pv = (int_of_num 0)
  ==> pu = (int_of_num 0)
  ==> pu = (int_of_num 1) /\ pv = (int_of_num 1) /\ pw = (int_of_num 1) [2]
  proof
    assume int_add pu (int_add pv pw) rem (int_of_num 8) =
           (int_of_num 3) [3];
    assume pw = (int_of_num 0) [4];
    assume pv = (int_of_num 0) [5];
    assume pu = (int_of_num 0) [6];
    int_add (int_of_num 0) (int_add (int_of_num 0) (int_of_num 0)) rem
    (int_of_num 8) =
    (int_of_num 3)
    ==> (int_of_num 0) = (int_of_num 1) [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC INT_REDUCE_CONV),6,5,4;
    int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
    ==> (int_of_num 0) = (int_of_num 1) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,7;
    (int_of_num 0) = (int_of_num 1) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),6,5,4,3,8;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,9;
  int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
  ==> pw = (int_of_num 1)
  ==> pv = (int_of_num 0)
  ==> pu = (int_of_num 0)
  ==> pu = (int_of_num 1) /\ pv = (int_of_num 1) /\ pw = (int_of_num 1) [10]
  proof
    assume int_add pu (int_add pv pw) rem (int_of_num 8) =
           (int_of_num 3) [11];
    assume pw = (int_of_num 1) [12];
    assume pv = (int_of_num 0) [13];
    assume pu = (int_of_num 0) [14];
    int_add (int_of_num 0) (int_add (int_of_num 0) (int_of_num 1)) rem
    (int_of_num 8) =
    (int_of_num 3)
    ==> (int_of_num 0) = (int_of_num 1) [15]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC INT_REDUCE_CONV),14,13,12;
    int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
    ==> (int_of_num 0) = (int_of_num 1) [16]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),14,13,12,15;
    (int_of_num 0) = (int_of_num 1) [17]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),14,13,12,11,16;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),14,13,12,11,17;
  int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
  ==> pw = (int_of_num 4)
  ==> pv = (int_of_num 0)
  ==> pu = (int_of_num 0)
  ==> pu = (int_of_num 1) /\ pv = (int_of_num 1) /\ pw = (int_of_num 1) [18]
  proof
    assume int_add pu (int_add pv pw) rem (int_of_num 8) =
           (int_of_num 3) [19];
    assume pw = (int_of_num 4) [20];
    assume pv = (int_of_num 0) [21];
    assume pu = (int_of_num 0) [22];
    int_add (int_of_num 0) (int_add (int_of_num 0) (int_of_num 4)) rem
    (int_of_num 8) =
    (int_of_num 3)
    ==> (int_of_num 0) = (int_of_num 1) /\
    (int_of_num 0) = (int_of_num 1) /\
    (int_of_num 4) = (int_of_num 1) [23]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC INT_REDUCE_CONV),22,21,20;
    int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
    ==> (int_of_num 0) = (int_of_num 1) /\
    (int_of_num 0) = (int_of_num 1) /\
    (int_of_num 4) = (int_of_num 1) [24]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),22,21,20,23;
    (int_of_num 0) = (int_of_num 1) /\
    (int_of_num 0) = (int_of_num 1) /\
    (int_of_num 4) = (int_of_num 1) [25]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),22,21,20,19,24;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),22,21,20,19,25;
  int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
  ==> pw = (int_of_num 0)
  ==> pv = (int_of_num 1)
  ==> pu = (int_of_num 0)
  ==> pu = (int_of_num 1) /\ pv = (int_of_num 1) /\ pw = (int_of_num 1) [26]
  proof
    assume int_add pu (int_add pv pw) rem (int_of_num 8) =
           (int_of_num 3) [27];
    assume pw = (int_of_num 0) [28];
    assume pv = (int_of_num 1) [29];
    assume pu = (int_of_num 0) [30];
    int_add (int_of_num 0) (int_add (int_of_num 1) (int_of_num 0)) rem
    (int_of_num 8) =
    (int_of_num 3)
    ==> (int_of_num 0) = (int_of_num 1) [31]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC INT_REDUCE_CONV),30,29,28;
    int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
    ==> (int_of_num 0) = (int_of_num 1) [32]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),30,29,28,31;
    (int_of_num 0) = (int_of_num 1) [33]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),30,29,28,27,32;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),30,29,28,27,33;
  int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
  ==> pw = (int_of_num 1)
  ==> pv = (int_of_num 1)
  ==> pu = (int_of_num 0)
  ==> pu = (int_of_num 1) /\ pv = (int_of_num 1) /\ pw = (int_of_num 1) [34]
  proof
    assume int_add pu (int_add pv pw) rem (int_of_num 8) =
           (int_of_num 3) [35];
    assume pw = (int_of_num 1) [36];
    assume pv = (int_of_num 1) [37];
    assume pu = (int_of_num 0) [38];
    int_add (int_of_num 0) (int_add (int_of_num 1) (int_of_num 1)) rem
    (int_of_num 8) =
    (int_of_num 3)
    ==> (int_of_num 0) = (int_of_num 1) [39]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC INT_REDUCE_CONV),38,37,36;
    int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
    ==> (int_of_num 0) = (int_of_num 1) [40]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),38,37,36,39;
    (int_of_num 0) = (int_of_num 1) [41]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),38,37,36,35,40;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),38,37,36,35,41;
  int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
  ==> pw = (int_of_num 4)
  ==> pv = (int_of_num 1)
  ==> pu = (int_of_num 0)
  ==> pu = (int_of_num 1) /\ pv = (int_of_num 1) /\ pw = (int_of_num 1) [42]
  proof
    assume int_add pu (int_add pv pw) rem (int_of_num 8) =
           (int_of_num 3) [43];
    assume pw = (int_of_num 4) [44];
    assume pv = (int_of_num 1) [45];
    assume pu = (int_of_num 0) [46];
    int_add (int_of_num 0) (int_add (int_of_num 1) (int_of_num 4)) rem
    (int_of_num 8) =
    (int_of_num 3)
    ==> (int_of_num 0) = (int_of_num 1) /\ (int_of_num 4) = (int_of_num 1) [47]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC INT_REDUCE_CONV),46,45,44;
    int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
    ==> (int_of_num 0) = (int_of_num 1) /\ (int_of_num 4) = (int_of_num 1) [48]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),46,45,44,47;
    (int_of_num 0) = (int_of_num 1) /\ (int_of_num 4) = (int_of_num 1) [49]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),46,45,44,43,48;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),46,45,44,43,49;
  int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
  ==> pw = (int_of_num 0)
  ==> pv = (int_of_num 4)
  ==> pu = (int_of_num 0)
  ==> pu = (int_of_num 1) /\ pv = (int_of_num 1) /\ pw = (int_of_num 1) [50]
  proof
    assume int_add pu (int_add pv pw) rem (int_of_num 8) =
           (int_of_num 3) [51];
    assume pw = (int_of_num 0) [52];
    assume pv = (int_of_num 4) [53];
    assume pu = (int_of_num 0) [54];
    int_add (int_of_num 0) (int_add (int_of_num 4) (int_of_num 0)) rem
    (int_of_num 8) =
    (int_of_num 3)
    ==> (int_of_num 0) = (int_of_num 1) /\
    (int_of_num 4) = (int_of_num 1) /\
    (int_of_num 0) = (int_of_num 1) [55]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC INT_REDUCE_CONV),54,53,52;
    int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
    ==> (int_of_num 0) = (int_of_num 1) /\
    (int_of_num 4) = (int_of_num 1) /\
    (int_of_num 0) = (int_of_num 1) [56]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),54,53,52,55;
    (int_of_num 0) = (int_of_num 1) /\
    (int_of_num 4) = (int_of_num 1) /\
    (int_of_num 0) = (int_of_num 1) [57]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),54,53,52,51,56;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),54,53,52,51,57;
  int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
  ==> pw = (int_of_num 1)
  ==> pv = (int_of_num 4)
  ==> pu = (int_of_num 0)
  ==> pu = (int_of_num 1) /\ pv = (int_of_num 1) /\ pw = (int_of_num 1) [58]
  proof
    assume int_add pu (int_add pv pw) rem (int_of_num 8) =
           (int_of_num 3) [59];
    assume pw = (int_of_num 1) [60];
    assume pv = (int_of_num 4) [61];
    assume pu = (int_of_num 0) [62];
    int_add (int_of_num 0) (int_add (int_of_num 4) (int_of_num 1)) rem
    (int_of_num 8) =
    (int_of_num 3)
    ==> (int_of_num 0) = (int_of_num 1) /\ (int_of_num 4) = (int_of_num 1) [63]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC INT_REDUCE_CONV),62,61,60;
    int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
    ==> (int_of_num 0) = (int_of_num 1) /\ (int_of_num 4) = (int_of_num 1) [64]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),62,61,60,63;
    (int_of_num 0) = (int_of_num 1) /\ (int_of_num 4) = (int_of_num 1) [65]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),62,61,60,59,64;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),62,61,60,59,65;
  int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
  ==> pw = (int_of_num 4)
  ==> pv = (int_of_num 4)
  ==> pu = (int_of_num 0)
  ==> pu = (int_of_num 1) /\ pv = (int_of_num 1) /\ pw = (int_of_num 1) [66]
  proof
    assume int_add pu (int_add pv pw) rem (int_of_num 8) =
           (int_of_num 3) [67];
    assume pw = (int_of_num 4) [68];
    assume pv = (int_of_num 4) [69];
    assume pu = (int_of_num 0) [70];
    int_add (int_of_num 0) (int_add (int_of_num 4) (int_of_num 4)) rem
    (int_of_num 8) =
    (int_of_num 3)
    ==> (int_of_num 0) = (int_of_num 1) /\ (int_of_num 4) = (int_of_num 1) [71]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC INT_REDUCE_CONV),70,69,68;
    int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
    ==> (int_of_num 0) = (int_of_num 1) /\ (int_of_num 4) = (int_of_num 1) [72]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),70,69,68,71;
    (int_of_num 0) = (int_of_num 1) /\ (int_of_num 4) = (int_of_num 1) [73]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),70,69,68,67,72;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),70,69,68,67,73;
  int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
  ==> pw = (int_of_num 0)
  ==> pv = (int_of_num 0)
  ==> pu = (int_of_num 1)
  ==> pu = (int_of_num 1) /\ pv = (int_of_num 1) /\ pw = (int_of_num 1) [74]
  proof
    assume int_add pu (int_add pv pw) rem (int_of_num 8) =
           (int_of_num 3) [75];
    assume pw = (int_of_num 0) [76];
    assume pv = (int_of_num 0) [77];
    assume pu = (int_of_num 1) [78];
    int_add (int_of_num 1) (int_add (int_of_num 0) (int_of_num 0)) rem
    (int_of_num 8) =
    (int_of_num 3)
    ==> (int_of_num 0) = (int_of_num 1) [79]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC INT_REDUCE_CONV),78,77,76;
    int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
    ==> (int_of_num 0) = (int_of_num 1) [80]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),78,77,76,79;
    (int_of_num 0) = (int_of_num 1) [81]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),78,77,76,75,80;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),78,77,76,75,81;
  int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
  ==> pw = (int_of_num 1)
  ==> pv = (int_of_num 0)
  ==> pu = (int_of_num 1)
  ==> pu = (int_of_num 1) /\ pv = (int_of_num 1) /\ pw = (int_of_num 1) [82]
  proof
    assume int_add pu (int_add pv pw) rem (int_of_num 8) =
           (int_of_num 3) [83];
    assume pw = (int_of_num 1) [84];
    assume pv = (int_of_num 0) [85];
    assume pu = (int_of_num 1) [86];
    int_add (int_of_num 1) (int_add (int_of_num 0) (int_of_num 1)) rem
    (int_of_num 8) =
    (int_of_num 3)
    ==> (int_of_num 0) = (int_of_num 1) [87]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC INT_REDUCE_CONV),86,85,84;
    int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
    ==> (int_of_num 0) = (int_of_num 1) [88]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),86,85,84,87;
    (int_of_num 0) = (int_of_num 1) [89]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),86,85,84,83,88;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),86,85,84,83,89;
  int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
  ==> pw = (int_of_num 4)
  ==> pv = (int_of_num 0)
  ==> pu = (int_of_num 1)
  ==> pu = (int_of_num 1) /\ pv = (int_of_num 1) /\ pw = (int_of_num 1) [90]
  proof
    assume int_add pu (int_add pv pw) rem (int_of_num 8) =
           (int_of_num 3) [91];
    assume pw = (int_of_num 4) [92];
    assume pv = (int_of_num 0) [93];
    assume pu = (int_of_num 1) [94];
    int_add (int_of_num 1) (int_add (int_of_num 0) (int_of_num 4)) rem
    (int_of_num 8) =
    (int_of_num 3)
    ==> (int_of_num 0) = (int_of_num 1) /\ (int_of_num 4) = (int_of_num 1) [95]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC INT_REDUCE_CONV),94,93,92;
    int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
    ==> (int_of_num 0) = (int_of_num 1) /\ (int_of_num 4) = (int_of_num 1) [96]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),94,93,92,95;
    (int_of_num 0) = (int_of_num 1) /\ (int_of_num 4) = (int_of_num 1) [97]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),94,93,92,91,96;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),94,93,92,91,97;
  int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
  ==> pw = (int_of_num 0)
  ==> pv = (int_of_num 1)
  ==> pu = (int_of_num 1)
  ==> pu = (int_of_num 1) /\ pv = (int_of_num 1) /\ pw = (int_of_num 1) [98]
  proof
    assume int_add pu (int_add pv pw) rem (int_of_num 8) =
           (int_of_num 3) [99];
    assume pw = (int_of_num 0) [100];
    assume pv = (int_of_num 1) [101];
    assume pu = (int_of_num 1) [102];
    int_add (int_of_num 1) (int_add (int_of_num 1) (int_of_num 0)) rem
    (int_of_num 8) =
    (int_of_num 3)
    ==> (int_of_num 0) = (int_of_num 1) [103]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC INT_REDUCE_CONV),102,101,100;
    int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
    ==> (int_of_num 0) = (int_of_num 1) [104]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),102,101,100,103;
    (int_of_num 0) = (int_of_num 1) [105]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),102,101,100,99,104;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),102,101,100,99,105;
  int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
  ==> pw = (int_of_num 1)
  ==> pv = (int_of_num 1)
  ==> pu = (int_of_num 1)
  ==> pu = (int_of_num 1) /\ pv = (int_of_num 1) /\ pw = (int_of_num 1) [106]
  proof
    assume int_add pu (int_add pv pw) rem (int_of_num 8) =
           (int_of_num 3) [107];
    assume pw = (int_of_num 1) [108];
    assume pv = (int_of_num 1) [109];
    assume pu = (int_of_num 1) [110];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),110,109,108,107;
  int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
  ==> pw = (int_of_num 4)
  ==> pv = (int_of_num 1)
  ==> pu = (int_of_num 1)
  ==> pu = (int_of_num 1) /\ pv = (int_of_num 1) /\ pw = (int_of_num 1) [111]
  proof
    assume int_add pu (int_add pv pw) rem (int_of_num 8) =
           (int_of_num 3) [112];
    assume pw = (int_of_num 4) [113];
    assume pv = (int_of_num 1) [114];
    assume pu = (int_of_num 1) [115];
    int_add (int_of_num 1) (int_add (int_of_num 1) (int_of_num 4)) rem
    (int_of_num 8) =
    (int_of_num 3)
    ==> (int_of_num 4) = (int_of_num 1) [116]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC INT_REDUCE_CONV),115,114,113;
    int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
    ==> (int_of_num 4) = (int_of_num 1) [117]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),115,114,113,116;
    (int_of_num 4) = (int_of_num 1) [118]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),115,114,113,112,117;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),115,114,113,112,118;
  int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
  ==> pw = (int_of_num 0)
  ==> pv = (int_of_num 4)
  ==> pu = (int_of_num 1)
  ==> pu = (int_of_num 1) /\ pv = (int_of_num 1) /\ pw = (int_of_num 1) [119]
  proof
    assume int_add pu (int_add pv pw) rem (int_of_num 8) =
           (int_of_num 3) [120];
    assume pw = (int_of_num 0) [121];
    assume pv = (int_of_num 4) [122];
    assume pu = (int_of_num 1) [123];
    int_add (int_of_num 1) (int_add (int_of_num 4) (int_of_num 0)) rem
    (int_of_num 8) =
    (int_of_num 3)
    ==> (int_of_num 4) = (int_of_num 1) /\ (int_of_num 0) = (int_of_num 1) [124]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC INT_REDUCE_CONV),123,122,121;
    int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
    ==> (int_of_num 4) = (int_of_num 1) /\ (int_of_num 0) = (int_of_num 1) [125]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),123,122,121,124;
    (int_of_num 4) = (int_of_num 1) /\ (int_of_num 0) = (int_of_num 1) [126]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),123,122,121,120,125;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),123,122,121,120,126;
  int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
  ==> pw = (int_of_num 1)
  ==> pv = (int_of_num 4)
  ==> pu = (int_of_num 1)
  ==> pu = (int_of_num 1) /\ pv = (int_of_num 1) /\ pw = (int_of_num 1) [127]
  proof
    assume int_add pu (int_add pv pw) rem (int_of_num 8) =
           (int_of_num 3) [128];
    assume pw = (int_of_num 1) [129];
    assume pv = (int_of_num 4) [130];
    assume pu = (int_of_num 1) [131];
    int_add (int_of_num 1) (int_add (int_of_num 4) (int_of_num 1)) rem
    (int_of_num 8) =
    (int_of_num 3)
    ==> (int_of_num 4) = (int_of_num 1) [132]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC INT_REDUCE_CONV),131,130,129;
    int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
    ==> (int_of_num 4) = (int_of_num 1) [133]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),131,130,129,132;
    (int_of_num 4) = (int_of_num 1) [134]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),131,130,129,128,133;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),131,130,129,128,134;
  int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
  ==> pw = (int_of_num 4)
  ==> pv = (int_of_num 4)
  ==> pu = (int_of_num 1)
  ==> pu = (int_of_num 1) /\ pv = (int_of_num 1) /\ pw = (int_of_num 1) [135]
  proof
    assume int_add pu (int_add pv pw) rem (int_of_num 8) =
           (int_of_num 3) [136];
    assume pw = (int_of_num 4) [137];
    assume pv = (int_of_num 4) [138];
    assume pu = (int_of_num 1) [139];
    int_add (int_of_num 1) (int_add (int_of_num 4) (int_of_num 4)) rem
    (int_of_num 8) =
    (int_of_num 3)
    ==> (int_of_num 4) = (int_of_num 1) [140]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC INT_REDUCE_CONV),139,138,137;
    int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
    ==> (int_of_num 4) = (int_of_num 1) [141]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),139,138,137,140;
    (int_of_num 4) = (int_of_num 1) [142]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),139,138,137,136,141;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),139,138,137,136,142;
  int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
  ==> pw = (int_of_num 0)
  ==> pv = (int_of_num 0)
  ==> pu = (int_of_num 4)
  ==> pu = (int_of_num 1) /\ pv = (int_of_num 1) /\ pw = (int_of_num 1) [143]
  proof
    assume int_add pu (int_add pv pw) rem (int_of_num 8) =
           (int_of_num 3) [144];
    assume pw = (int_of_num 0) [145];
    assume pv = (int_of_num 0) [146];
    assume pu = (int_of_num 4) [147];
    int_add (int_of_num 4) (int_add (int_of_num 0) (int_of_num 0)) rem
    (int_of_num 8) =
    (int_of_num 3)
    ==> (int_of_num 4) = (int_of_num 1) /\ (int_of_num 0) = (int_of_num 1) [148]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC INT_REDUCE_CONV),147,146,145;
    int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
    ==> (int_of_num 4) = (int_of_num 1) /\ (int_of_num 0) = (int_of_num 1) [149]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),147,146,145,148;
    (int_of_num 4) = (int_of_num 1) /\ (int_of_num 0) = (int_of_num 1) [150]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),147,146,145,144,149;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),147,146,145,144,150;
  int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
  ==> pw = (int_of_num 1)
  ==> pv = (int_of_num 0)
  ==> pu = (int_of_num 4)
  ==> pu = (int_of_num 1) /\ pv = (int_of_num 1) /\ pw = (int_of_num 1) [151]
  proof
    assume int_add pu (int_add pv pw) rem (int_of_num 8) =
           (int_of_num 3) [152];
    assume pw = (int_of_num 1) [153];
    assume pv = (int_of_num 0) [154];
    assume pu = (int_of_num 4) [155];
    int_add (int_of_num 4) (int_add (int_of_num 0) (int_of_num 1)) rem
    (int_of_num 8) =
    (int_of_num 3)
    ==> (int_of_num 4) = (int_of_num 1) /\ (int_of_num 0) = (int_of_num 1) [156]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC INT_REDUCE_CONV),155,154,153;
    int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
    ==> (int_of_num 4) = (int_of_num 1) /\ (int_of_num 0) = (int_of_num 1) [157]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),155,154,153,156;
    (int_of_num 4) = (int_of_num 1) /\ (int_of_num 0) = (int_of_num 1) [158]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),155,154,153,152,157;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),155,154,153,152,158;
  int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
  ==> pw = (int_of_num 4)
  ==> pv = (int_of_num 0)
  ==> pu = (int_of_num 4)
  ==> pu = (int_of_num 1) /\ pv = (int_of_num 1) /\ pw = (int_of_num 1) [159]
  proof
    assume int_add pu (int_add pv pw) rem (int_of_num 8) =
           (int_of_num 3) [160];
    assume pw = (int_of_num 4) [161];
    assume pv = (int_of_num 0) [162];
    assume pu = (int_of_num 4) [163];
    int_add (int_of_num 4) (int_add (int_of_num 0) (int_of_num 4)) rem
    (int_of_num 8) =
    (int_of_num 3)
    ==> (int_of_num 4) = (int_of_num 1) /\
    (int_of_num 0) = (int_of_num 1) /\
    (int_of_num 4) = (int_of_num 1) [164]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC INT_REDUCE_CONV),163,162,161;
    int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
    ==> (int_of_num 4) = (int_of_num 1) /\
    (int_of_num 0) = (int_of_num 1) /\
    (int_of_num 4) = (int_of_num 1) [165]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),163,162,161,164;
    (int_of_num 4) = (int_of_num 1) /\
    (int_of_num 0) = (int_of_num 1) /\
    (int_of_num 4) = (int_of_num 1) [166]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),163,162,161,160,165;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),163,162,161,160,166;
  int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
  ==> pw = (int_of_num 0)
  ==> pv = (int_of_num 1)
  ==> pu = (int_of_num 4)
  ==> pu = (int_of_num 1) /\ pv = (int_of_num 1) /\ pw = (int_of_num 1) [167]
  proof
    assume int_add pu (int_add pv pw) rem (int_of_num 8) =
           (int_of_num 3) [168];
    assume pw = (int_of_num 0) [169];
    assume pv = (int_of_num 1) [170];
    assume pu = (int_of_num 4) [171];
    int_add (int_of_num 4) (int_add (int_of_num 1) (int_of_num 0)) rem
    (int_of_num 8) =
    (int_of_num 3)
    ==> (int_of_num 4) = (int_of_num 1) /\ (int_of_num 0) = (int_of_num 1) [172]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC INT_REDUCE_CONV),171,170,169;
    int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
    ==> (int_of_num 4) = (int_of_num 1) /\ (int_of_num 0) = (int_of_num 1) [173]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),171,170,169,172;
    (int_of_num 4) = (int_of_num 1) /\ (int_of_num 0) = (int_of_num 1) [174]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),171,170,169,168,173;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),171,170,169,168,174;
  int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
  ==> pw = (int_of_num 1)
  ==> pv = (int_of_num 1)
  ==> pu = (int_of_num 4)
  ==> pu = (int_of_num 1) /\ pv = (int_of_num 1) /\ pw = (int_of_num 1) [175]
  proof
    assume int_add pu (int_add pv pw) rem (int_of_num 8) =
           (int_of_num 3) [176];
    assume pw = (int_of_num 1) [177];
    assume pv = (int_of_num 1) [178];
    assume pu = (int_of_num 4) [179];
    int_add (int_of_num 4) (int_add (int_of_num 1) (int_of_num 1)) rem
    (int_of_num 8) =
    (int_of_num 3)
    ==> (int_of_num 4) = (int_of_num 1) [180]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC INT_REDUCE_CONV),179,178,177;
    int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
    ==> (int_of_num 4) = (int_of_num 1) [181]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),179,178,177,180;
    (int_of_num 4) = (int_of_num 1) [182]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),179,178,177,176,181;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),179,178,177,176,182;
  int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
  ==> pw = (int_of_num 4)
  ==> pv = (int_of_num 1)
  ==> pu = (int_of_num 4)
  ==> pu = (int_of_num 1) /\ pv = (int_of_num 1) /\ pw = (int_of_num 1) [183]
  proof
    assume int_add pu (int_add pv pw) rem (int_of_num 8) =
           (int_of_num 3) [184];
    assume pw = (int_of_num 4) [185];
    assume pv = (int_of_num 1) [186];
    assume pu = (int_of_num 4) [187];
    int_add (int_of_num 4) (int_add (int_of_num 1) (int_of_num 4)) rem
    (int_of_num 8) =
    (int_of_num 3)
    ==> (int_of_num 4) = (int_of_num 1) [188]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC INT_REDUCE_CONV),187,186,185;
    int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
    ==> (int_of_num 4) = (int_of_num 1) [189]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),187,186,185,188;
    (int_of_num 4) = (int_of_num 1) [190]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),187,186,185,184,189;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),187,186,185,184,190;
  int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
  ==> pw = (int_of_num 0)
  ==> pv = (int_of_num 4)
  ==> pu = (int_of_num 4)
  ==> pu = (int_of_num 1) /\ pv = (int_of_num 1) /\ pw = (int_of_num 1) [191]
  proof
    assume int_add pu (int_add pv pw) rem (int_of_num 8) =
           (int_of_num 3) [192];
    assume pw = (int_of_num 0) [193];
    assume pv = (int_of_num 4) [194];
    assume pu = (int_of_num 4) [195];
    int_add (int_of_num 4) (int_add (int_of_num 4) (int_of_num 0)) rem
    (int_of_num 8) =
    (int_of_num 3)
    ==> (int_of_num 4) = (int_of_num 1) /\
    (int_of_num 4) = (int_of_num 1) /\
    (int_of_num 0) = (int_of_num 1) [196]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC INT_REDUCE_CONV),195,194,193;
    int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
    ==> (int_of_num 4) = (int_of_num 1) /\
    (int_of_num 4) = (int_of_num 1) /\
    (int_of_num 0) = (int_of_num 1) [197]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),195,194,193,196;
    (int_of_num 4) = (int_of_num 1) /\
    (int_of_num 4) = (int_of_num 1) /\
    (int_of_num 0) = (int_of_num 1) [198]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),195,194,193,192,197;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),195,194,193,192,198;
  int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
  ==> pw = (int_of_num 1)
  ==> pv = (int_of_num 4)
  ==> pu = (int_of_num 4)
  ==> pu = (int_of_num 1) /\ pv = (int_of_num 1) /\ pw = (int_of_num 1) [199]
  proof
    assume int_add pu (int_add pv pw) rem (int_of_num 8) =
           (int_of_num 3) [200];
    assume pw = (int_of_num 1) [201];
    assume pv = (int_of_num 4) [202];
    assume pu = (int_of_num 4) [203];
    int_add (int_of_num 4) (int_add (int_of_num 4) (int_of_num 1)) rem
    (int_of_num 8) =
    (int_of_num 3)
    ==> (int_of_num 4) = (int_of_num 1) [204]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC INT_REDUCE_CONV),203,202,201;
    int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
    ==> (int_of_num 4) = (int_of_num 1) [205]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),203,202,201,204;
    (int_of_num 4) = (int_of_num 1) [206]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),203,202,201,200,205;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),203,202,201,200,206;
  int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
  ==> pw = (int_of_num 4)
  ==> pv = (int_of_num 4)
  ==> pu = (int_of_num 4)
  ==> pu = (int_of_num 1) /\ pv = (int_of_num 1) /\ pw = (int_of_num 1) [207]
  proof
    assume int_add pu (int_add pv pw) rem (int_of_num 8) =
           (int_of_num 3) [208];
    assume pw = (int_of_num 4) [209];
    assume pv = (int_of_num 4) [210];
    assume pu = (int_of_num 4) [211];
    int_add (int_of_num 4) (int_add (int_of_num 4) (int_of_num 4)) rem
    (int_of_num 8) =
    (int_of_num 3)
    ==> (int_of_num 4) = (int_of_num 1) [212]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC INT_REDUCE_CONV),211,210,209;
    int_add pu (int_add pv pw) rem (int_of_num 8) = (int_of_num 3)
    ==> (int_of_num 4) = (int_of_num 1) [213]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),211,210,209,212;
    (int_of_num 4) = (int_of_num 1) [214]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),211,210,209,208,213;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),211,210,209,208,214;
qed
  by MIZ3_HOL_BRANCHES [] 27 (STRIP_TAC),2,10,18,26,34,42,50,58,66,74,82,90,98,106,111,119,127,135,143,151,159,167,175,183,191,199,207;
|miz}));;

let THREE_SQ_ALL_ODD = Miz3_inline.prove
 (`!u v w n:int.
     u pow 2 + v pow 2 + w pow 2 = &8 * n + &3
     ==> ~(&2 divides u) /\ ~(&2 divides v) /\ ~(&2 divides w)`,
  ("@binding:Autoformalization/three_squares.ml:1976:4:THREE_SQ_ALL_ODD:0", {miz|forall u v w n.
    u pow 2 + v pow 2 + w pow 2 = &8 * n + &3
    ==> ~(&2 divides u) /\ ~(&2 divides v) /\ ~(&2 divides w)
proof
  let u v w n be int;
  assume u pow 2 + v pow 2 + w pow 2 = &8 * n + &3 [hyp];
  (u pow 2 rem &8 + v pow 2 rem &8 + w pow 2 rem &8) rem &8 =
  (u pow 2 + v pow 2 + w pow 2) rem &8 [first] by (CONV_TAC INT_REM_DOWN_CONV THEN REFL_TAC), hyp;
  (u pow 2 + v pow 2 + w pow 2) rem &8 = &3 [second]
  proof
    (&8 * n + &3) rem &8 = &3 [sufficient4] by (REWRITE_TAC [INT_REM_MUL_ADD] THEN CONV_TAC INT_REDUCE_CONV), hyp;
  qed by ASM_REWRITE_TAC [], hyp, sufficient4;
  (u pow 2 rem &8 + v pow 2 rem &8 + w pow 2 rem &8) rem &8 = &3 [sufficient3] by SUBGOAL_THEN
    `(u pow 2 rem &8 + v pow 2 rem &8 + w pow 2 rem &8) rem &8 =
      (u pow 2 + v pow 2 + w pow 2) rem &8`
    SUBST1_TAC, hyp, first, second;
  (u pow 2 rem &8 = &0 \/ u pow 2 rem &8 = &1 \/ u pow 2 rem &8 = &4) /\
  (v pow 2 rem &8 = &0 \/ v pow 2 rem &8 = &1 \/ v pow 2 rem &8 = &4) /\
  (w pow 2 rem &8 = &0 \/ w pow 2 rem &8 = &1 \/ w pow 2 rem &8 = &4) /\
  (u pow 2 rem &8 + v pow 2 rem &8 + w pow 2 rem &8) rem &8 = &3 [sufficient2] by REWRITE_TAC [SQ_MOD_8], sufficient3;
  u pow 2 rem &8 = &1 /\ v pow 2 rem &8 = &1 /\ w pow 2 rem &8 = &1 [sufficient] by MATCH_MP_TAC SUM3_MOD8_CORE, sufficient2;
qed by REWRITE_TAC [GSYM ODD_SQ_MOD_8], sufficient;
|miz}));;

(* An odd integer has the form 2a + 1; an integer triangular term a(a+1) is  *)
(* a natural triangular term k(k+1) (k = a or -a-1, whichever is             *)
(* nonnegative).                                                             *)

let INT_ODD_FORM = Miz3_inline.prove
 (`!u:int. ~(&2 divides u) ==> ?a. u = &2 * a + &1`,
  ("@binding:Autoformalization/three_squares.ml:1995:4:INT_ODD_FORM:0", {miz|forall u. ~(&2 divides u) ==> (exists a. u = &2 * a + &1)
proof
  let u be int;
  assume ~(&2 divides u) [hyp];
  take u div &2;
  u rem &2 = &1 [first] by ASM_REWRITE_TAC [INT_REM_2_DIVIDES], hyp;
  u = u div &2 * &2 + (&1 :int) /\
  &0 <= (&1 :int) /\
  (&1 :int) < abs (&2)
  ==> u = &2 * u div &2 + (&1 :int) [second] by INT_ARITH_TAC, hyp;
  u = u div &2 * &2 + u rem &2 /\ &0 <= u rem &2 /\ u rem &2 < abs (&2)
  ==> u = &2 * u div &2 + &1 [sufficient2] by SUBGOAL_THEN `u rem &2 = &1` SUBST1_TAC, hyp, first, second;
  (~((&2 :int) = &0)
   ==> u = u div (&2 :int) * (&2 :int) + u rem (&2 :int) /\
       &0 <= u rem (&2 :int) /\
       u rem (&2 :int) < abs (&2 :int))
  ==> u = (&2 :int) * u div (&2 :int) + &1 [sufficient] by REWRITE_TAC
    [INT_ARITH
       `~((int_of_num:num->int)2 = (int_of_num:num->int)0)`], sufficient2;
qed by MP_TAC (SPECL [`u:int`; `&2:int`] INT_DIVISION), hyp, sufficient;
|miz}));;

let INT_TRI_NAT = Miz3_inline.prove
 (`!a:int. ?k:num. a * (a + &1) = &(k * (k + 1))`,
  ("@binding:Autoformalization/three_squares.ml:2003:4:INT_TRI_NAT:0", {miz|!(a:int). (exists k. a * (a + &1) = &(k * (k + 1)))
proof
  let a be int;
  now [first]
    assume &0 <= a [hyp];
    thus exists k. a * (a + &1) = &(k * (k + 1))
    proof
      take num_of_int a;
      &(num_of_int a) = a [fact] by MATCH_MP_TAC INT_OF_NUM_OF_INT, hyp;
    qed by (REWRITE_TAC [GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_ADD] THEN ASM_REWRITE_TAC []), hyp, fact;
  end;
  now [second]
    assume a < &0 [hyp2];
    thus exists k. a * (a + &1) = &(k * (k + 1))
    proof
      take num_of_int (--a - &1);
      &(num_of_int (--a - &1)) = --a - &1 [fact2]
      proof
        &0 <= --a - &1 [sufficient2] by ASM_INT_ARITH_TAC, hyp2;
      qed by MATCH_MP_TAC INT_OF_NUM_OF_INT, sufficient2;
      a * (a + &1) =
      &(num_of_int (--a - &1)) * (&(num_of_int (--a - &1)) + &1) [sufficient] by (ASM_REWRITE_TAC [] THEN INT_ARITH_TAC), hyp2, fact2;
    qed by REWRITE_TAC [GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_ADD], sufficient;
  end;
qed by DISJ_CASES_TAC
  (INT_ARITH
     `(int_le:int->int->bool) ((int_of_num:num->int)0) (a:int) \/
(int_lt:int->int->bool) (a:int) ((int_of_num:num->int)0)`), first, second;
|miz}));;

let GAUSS_TRI_FROM_3SQ = Miz3_inline.prove
 (`!n.
     (?u v w:int. u pow 2 + v pow 2 + w pow 2 = &8 * &n + &3)
     ==> ?a b c:num. 2 * n = a * (a + 1) + b * (b + 1) + c * (c + 1)`,
  ("@binding:Autoformalization/three_squares.ml:2019:4:GAUSS_TRI_FROM_3SQ:0", {miz|!n.
    (?u v w.
         int_add (int_pow u 2) (int_add (int_pow v 2) (int_pow w 2)) =
         int_add (int_mul (int_of_num 8) (int_of_num n)) (int_of_num 3))
    ==> (?a b c. 2 * n = a * (a + 1) + b * (b + 1) + c * (c + 1)) [1]
proof
  let n be num;
  !u v w.
      int_add (int_pow u 2) (int_add (int_pow v 2) (int_pow w 2)) =
      int_add (int_mul (int_of_num 8) (int_of_num n)) (int_of_num 3)
      ==> (?a b c. 2 * n = a * (a + 1) + b * (b + 1) + c * (c + 1)) [2]
  proof
    let u v w be int;
    assume int_add (int_pow u 2) (int_add (int_pow v 2) (int_pow w 2)) =
           int_add (int_mul (int_of_num 8) (int_of_num n))
           (int_of_num 3) [3];
    ~int_divides (int_of_num 2) w
    ==> ~int_divides (int_of_num 2) v
    ==> ~int_divides (int_of_num 2) u
    ==> (?a b c. 2 * n = a * (a + 1) + b * (b + 1) + c * (c + 1)) [4]
    proof
      assume ~int_divides (int_of_num 2) w [5];
      assume ~int_divides (int_of_num 2) v [6];
      assume ~int_divides (int_of_num 2) u [7];
      !r.
          u = int_add (int_mul (int_of_num 2) r) (int_of_num 1)
          ==> (?a b c. 2 * n = a * (a + 1) + b * (b + 1) + c * (c + 1)) [8]
      proof
        let r be int;
        assume u = int_add (int_mul (int_of_num 2) r) (int_of_num 1) [9];
        !s.
            v = int_add (int_mul (int_of_num 2) s) (int_of_num 1)
            ==> (?a b c.
                     2 * n = a * (a + 1) + b * (b + 1) + c * (c + 1)) [10]
        proof
          let s be int;
          assume v = int_add (int_mul (int_of_num 2) s) (int_of_num 1) [11];
          !t.
              w = int_add (int_mul (int_of_num 2) t) (int_of_num 1)
              ==> (?a b c.
                       2 * n = a * (a + 1) + b * (b + 1) + c * (c + 1)) [12]
          proof
            let t be int;
            assume w =
                   int_add (int_mul (int_of_num 2) t) (int_of_num 1) [13];
            int_add
            (int_pow
             (int_add (int_mul (int_of_num 2) r) (int_of_num 1))
            2)
            (int_add
             (int_pow
              (int_add (int_mul (int_of_num 2) s) (int_of_num 1))
             2)
            (int_pow
             (int_add (int_mul (int_of_num 2) t) (int_of_num 1))
            2)) =
            int_add (int_mul (int_of_num 8) (int_of_num n))
            (int_of_num 3)
            ==> int_mul (int_of_num 2) (int_of_num n) =
                int_add (int_mul r (int_add r (int_of_num 1)))
                (int_add (int_mul s (int_add s (int_of_num 1)))
                (int_mul t (int_add t (int_of_num 1)))) [14]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (INT_ARITH_TAC),7,6,5,9,11,13;
            int_add (int_pow u 2) (int_add (int_pow v 2) (int_pow w 2)) =
            int_add (int_mul (int_of_num 8) (int_of_num n))
            (int_of_num 3)
            ==> int_mul (int_of_num 2) (int_of_num n) =
                int_add (int_mul r (int_add r (int_of_num 1)))
                (int_add (int_mul s (int_add s (int_of_num 1)))
                (int_mul t (int_add t (int_of_num 1)))) [15]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,9,11,13,14;
            int_mul (int_of_num 2) (int_of_num n) =
            int_add (int_mul r (int_add r (int_of_num 1)))
            (int_add (int_mul s (int_add s (int_of_num 1)))
            (int_mul t (int_add t (int_of_num 1)))) [16]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(int_add:int->int->int) ((int_pow:int->num->int) (u:int) 2)\n((int_add:int->int->int) ((int_pow:int->num->int) (v:int) 2)\n((int_pow:int->num->int) (w:int) 2)) =\n(int_add:int->int->int)\n((int_mul:int->int->int) ((int_of_num:num->int)8)\n((int_of_num:num->int)(n:num)))\n((int_of_num:num->int)3)")),3,7,6,5,9,11,13,15;
            int_mul (int_of_num 2) (int_of_num n) =
            int_add (int_mul r (int_add r (int_of_num 1)))
            (int_add (int_mul s (int_add s (int_of_num 1)))
            (int_mul t (int_add t (int_of_num 1))))
            ==> (?a b c.
                     2 * n = a * (a + 1) + b * (b + 1) + c * (c + 1)) [17]
            proof
              assume int_mul (int_of_num 2) (int_of_num n) =
                     int_add (int_mul r (int_add r (int_of_num 1)))
                     (int_add (int_mul s (int_add s (int_of_num 1)))
                     (int_mul t (int_add t (int_of_num 1)))) [18];
              !a.
                  int_mul r (int_add r (int_of_num 1)) =
                  (int_of_num (a * (a + 1)))
                  ==> (?a b c.
                           2 * n =
                           a * (a + 1) + b * (b + 1) + c * (c + 1)) [19]
              proof
                let a be num;
                assume int_mul r (int_add r (int_of_num 1)) =
                       (int_of_num (a * (a + 1))) [20];
                !b.
                    int_mul s (int_add s (int_of_num 1)) =
                    (int_of_num (b * (b + 1)))
                    ==> (?a b c.
                             2 * n =
                             a * (a + 1) + b * (b + 1) + c * (c + 1)) [21]
                proof
                  let b be num;
                  assume int_mul s (int_add s (int_of_num 1)) =
                         (int_of_num (b * (b + 1))) [22];
                  !c.
                      int_mul t (int_add t (int_of_num 1)) =
                      (int_of_num (c * (c + 1)))
                      ==> (?a b c.
                               2 * n =
                               a * (a + 1) + b * (b + 1) + c * (c + 1)) [23]
                  proof
                    let c be num;
                    assume int_mul t (int_add t (int_of_num 1)) =
                           (int_of_num (c * (c + 1))) [24];
                    int_mul (int_of_num 2) (int_of_num n) =
                    int_add (int_mul r (int_add r (int_of_num 1)))
                    (int_add (int_mul s (int_add s (int_of_num 1)))
                    (int_mul t (int_add t (int_of_num 1))))
                    ==> 2 * n = a * (a + 1) + b * (b + 1) + c * (c + 1) [25]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [INT_OF_NUM_CLAUSES]),3,7,6,5,9,11,13,20,22,24;
                    2 * n = a * (a + 1) + b * (b + 1) + c * (c + 1) [26]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(int_mul:int->int->int) ((int_of_num:num->int)2)\n((int_of_num:num->int)(n:num)) =\n(int_add:int->int->int)\n((int_mul:int->int->int) (r:int)\n((int_add:int->int->int) (r:int) ((int_of_num:num->int)1)))\n((int_add:int->int->int)\n ((int_mul:int->int->int) (s:int)\n ((int_add:int->int->int) (s:int) ((int_of_num:num->int)1)))\n((int_mul:int->int->int) (t:int)\n((int_add:int->int->int) (t:int) ((int_of_num:num->int)1))))")),3,7,6,5,9,11,13,18,20,22,24,25;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "a:num"; parse_term "b:num"; parse_term "c:num"]),3,7,6,5,9,11,13,18,20,22,24,26;
                  (?k.
                       int_mul t (int_add t (int_of_num 1)) =
                       (int_of_num (k * (k + 1))))
                  ==> (?a b c.
                           2 * n =
                           a * (a + 1) + b * (b + 1) + c * (c + 1)) [27]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "c:num"))),3,7,6,5,9,11,13,18,20,22,23;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "t:int") INT_TRI_NAT)),3,7,6,5,9,11,13,18,20,22,27;
                (?k.
                     int_mul s (int_add s (int_of_num 1)) =
                     (int_of_num (k * (k + 1))))
                ==> (?a b c.
                         2 * n =
                         a * (a + 1) + b * (b + 1) + c * (c + 1)) [28]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "b:num"))),3,7,6,5,9,11,13,18,20,21;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "s:int") INT_TRI_NAT)),3,7,6,5,9,11,13,18,20,28;
              (?k.
                   int_mul r (int_add r (int_of_num 1)) =
                   (int_of_num (k * (k + 1))))
              ==> (?a b c.
                       2 * n = a * (a + 1) + b * (b + 1) + c * (c + 1)) [29]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "a:num"))),3,7,6,5,9,11,13,18,19;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "r:int") INT_TRI_NAT)),3,7,6,5,9,11,13,18,29;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(int_mul:int->int->int) ((int_of_num:num->int)2)\n((int_of_num:num->int)(n:num)) =\n(int_add:int->int->int)\n((int_mul:int->int->int) (r:int)\n((int_add:int->int->int) (r:int) ((int_of_num:num->int)1)))\n((int_add:int->int->int)\n ((int_mul:int->int->int) (s:int)\n ((int_add:int->int->int) (s:int) ((int_of_num:num->int)1)))\n((int_mul:int->int->int) (t:int)\n((int_add:int->int->int) (t:int) ((int_of_num:num->int)1))))")
  ASSUME_TAC),3,7,6,5,9,11,13,16,17;
          (?a. w = int_add (int_mul (int_of_num 2) a) (int_of_num 1))
          ==> (?a b c. 2 * n = a * (a + 1) + b * (b + 1) + c * (c + 1)) [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "t:int"))),3,7,6,5,9,11,12;
          (~int_divides (int_of_num 2) w
           ==> (?a.
                    w =
                    int_add (int_mul (int_of_num 2) a) (int_of_num 1)))
          ==> (?a b c. 2 * n = a * (a + 1) + b * (b + 1) + c * (c + 1)) [31]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,7,6,5,9,11,30;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "w:int") INT_ODD_FORM)),3,7,6,5,9,11,31;
        (?a. v = int_add (int_mul (int_of_num 2) a) (int_of_num 1))
        ==> (?a b c. 2 * n = a * (a + 1) + b * (b + 1) + c * (c + 1)) [32]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "s:int"))),3,7,6,5,9,10;
        (~int_divides (int_of_num 2) v
         ==> (?a.
                  v = int_add (int_mul (int_of_num 2) a) (int_of_num 1)))
        ==> (?a b c. 2 * n = a * (a + 1) + b * (b + 1) + c * (c + 1)) [33]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,7,6,5,9,32;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "v:int") INT_ODD_FORM)),3,7,6,5,9,33;
      (?a. u = int_add (int_mul (int_of_num 2) a) (int_of_num 1))
      ==> (?a b c. 2 * n = a * (a + 1) + b * (b + 1) + c * (c + 1)) [34]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "r:int"))),3,7,6,5,8;
      (~int_divides (int_of_num 2) u
       ==> (?a. u = int_add (int_mul (int_of_num 2) a) (int_of_num 1)))
      ==> (?a b c. 2 * n = a * (a + 1) + b * (b + 1) + c * (c + 1)) [35]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,7,6,5,34;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "u:int") INT_ODD_FORM)),3,7,6,5,35;
    ~int_divides (int_of_num 2) u /\
    ~int_divides (int_of_num 2) v /\
    ~int_divides (int_of_num 2) w
    ==> (?a b c. 2 * n = a * (a + 1) + b * (b + 1) + c * (c + 1)) [36]
      by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),3,4;
    (int_add (int_pow u 2) (int_add (int_pow v 2) (int_pow w 2)) =
    int_add (int_mul (int_of_num 8) (int_of_num n)) (int_of_num 3)
    ==> ~int_divides (int_of_num 2) u /\
    ~int_divides (int_of_num 2) v /\
    ~int_divides (int_of_num 2) w)
    ==> (?a b c. 2 * n = a * (a + 1) + b * (b + 1) + c * (c + 1)) [37]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,36;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (SPECL
     [parse_term "u:int";
     parse_term "v:int";
     parse_term "w:int";
     parse_term "&n:int"] THREE_SQ_ALL_ODD)),3,37;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "u:int")
     (X_CHOOSE_THEN (parse_term "v:int") (X_CHOOSE_TAC (parse_term "w:int"))))),2;
|miz}));;

let GAUSS_TRIANGULAR = Miz3_inline.prove
 (`!n:num. ?a b c. 2 * n = a * (a + 1) + b * (b + 1) + c * (c + 1)`,
  ("@binding:Autoformalization/three_squares.ml:2048:4:GAUSS_TRIANGULAR:0", {miz|forall n. exists a b c. 2 * n = a * (a + 1) + b * (b + 1) + c * (c + 1)
proof
  let n be num;
  exists u v w. u pow 2 + v pow 2 + w pow 2 = (&8 :int) * &n + &3 [sufficient] by REWRITE_TAC [INT_OF_NUM_CLAUSES; THREE_SQ_3MOD8];
qed by MATCH_MP_TAC GAUSS_TRI_FROM_3SQ, sufficient;
|miz}));;

let triangular = new_definition
 `triangular t <=> ?k. t = (k * (k + 1)) DIV 2`;;

let GAUSS_TRIANGULAR_SUM = Miz3_inline.prove
 (`!n:num.
     ?a b c. triangular a /\ triangular b /\ triangular c /\
             n = a + b + c`,
  ("@binding:Autoformalization/three_squares.ml:2056:4:GAUSS_TRIANGULAR_SUM:0", {miz|!n. (exists a b c.
    triangular a /\ triangular b /\ triangular c /\ n = a + b + c)
proof
  let n be num;
  (exists a b c. 2 * n = a * (a + 1) + b * (b + 1) + c * (c + 1))
  ==> (exists a b c.
           triangular a /\ triangular b /\ triangular c /\ n = a + b + c) [sufficient]
  proof
    assume exists a b c. 2 * n = a * (a + 1) + b * (b + 1) + c * (c + 1) [given];
    consider a b c such that 2 * n = a * (a + 1) + b * (b + 1) + c * (c + 1) [given_fact] by MESON_TAC, given;
    EVEN (a * (a + 1)) /\ EVEN (b * (b + 1)) /\ EVEN (c * (c + 1)) [first] by (REWRITE_TAC [EVEN_MULT; EVEN_ADD; ARITH; GSYM NOT_EVEN] THEN MESON_TAC []), given_fact;
    EVEN (a * (a + 1)) /\ EVEN (b * (b + 1)) /\ EVEN (c * (c + 1))
    ==> (exists a b c.
             triangular a /\ triangular b /\ triangular c /\ n = a + b + c) [second]
    proof
      (exists m. a * (a + 1) = 2 * m) /\
      (exists m. b * (b + 1) = 2 * m) /\
      (exists m. c * (c + 1) = 2 * m)
      ==> (exists a b c.
               triangular a /\ triangular b /\ triangular c /\ n = a + b + c) [sufficient2]
      proof
        assume (exists m. a * (a + 1) = 2 * m) /\
        (exists m. b * (b + 1) = 2 * m) /\
        (exists m. c * (c + 1) = 2 * m) [given2];
        consider ka such that a * (a + 1) = 2 * ka [given_fact2] by MESON_TAC, given2;
        consider kb such that b * (b + 1) = 2 * kb [given_fact3] by MESON_TAC, given2;
        consider kc such that c * (c + 1) = 2 * kc [given_fact4] by MESON_TAC, given2;
        exists k. ka = (k * (k + 1)) DIV 2 [branch]
        proof
          take a;
        qed by ASM_REWRITE_TAC [ARITH_RULE `(2 * x) DIV 2 = x`], given_fact2;
        exists k. kb = (k * (k + 1)) DIV 2 [branch2]
        proof
          take b;
        qed by ASM_REWRITE_TAC [ARITH_RULE `(2 * x) DIV 2 = x`], given_fact3;
        exists k. kc = (k * (k + 1)) DIV 2 [branch3]
        proof
          take c;
        qed by ASM_REWRITE_TAC [ARITH_RULE `(2 * x) DIV 2 = x`], given_fact4;
        n = ka + kb + kc [branch4]
        proof
          2 * n = a * (a + 1) + b * (b + 1) + c * (c + 1) ==> n = ka + kb + kc [sufficient5] by (ASM_REWRITE_TAC [] THEN ARITH_TAC), given_fact2, given_fact3, given_fact4;
        qed by MATCH_MP_TAC, sufficient5, given_fact;
        (exists k. ka = (k * (k + 1)) DIV 2) /\
        (exists k. kb = (k * (k + 1)) DIV 2) /\
        (exists k. kc = (k * (k + 1)) DIV 2) /\
        n = ka + kb + kc [sufficient4] by REPEAT CONJ_TAC, given_fact, given_fact2, given_fact3, given_fact4, branch, branch2, branch3, branch4;
        triangular ka /\ triangular kb /\ triangular kc /\ n = ka + kb + kc [sufficient3] by REWRITE_TAC [triangular], sufficient4;
      qed by MAP_EVERY EXISTS_TAC
        [`ka:num`; `kb:num`; `kc:num`], given_fact, given_fact2, given_fact3, given_fact4, sufficient3;
    qed by REWRITE_TAC [EVEN_EXISTS], sufficient2;
  qed by SUBGOAL_THEN
    `EVEN(a * (a + 1)) /\ EVEN(b * (b + 1)) /\ EVEN(c * (c + 1))`
    MP_TAC, given_fact, first, second;
qed by MP_TAC (SPEC `n:num` GAUSS_TRIANGULAR), sufficient;
|miz}));;

(* Restore the real overload priority established by 100/dirichlet.ml.       *)

prioritize_real();;

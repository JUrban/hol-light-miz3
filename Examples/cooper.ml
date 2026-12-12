(* ========================================================================= *)
(* Implementation of Cooper's algorithm via proforma theorems.               *)
(* ========================================================================= *)

prioritize_int();;

(* ------------------------------------------------------------------------- *)
(* Basic syntax on integer terms.                                            *)
(* ------------------------------------------------------------------------- *)

let dest_mul = dest_binop `(*)`;;
let dest_add = dest_binop `(+)`;;

(* ------------------------------------------------------------------------- *)
(* Divisibility.                                                             *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("divides",(12,"right"));;

let divides = new_definition
  `a divides b <=> ?x. b = a * x`;;

(* ------------------------------------------------------------------------- *)
(* Trivial lemmas about integers.                                            *)
(* ------------------------------------------------------------------------- *)

let INT_DOWN2 = Miz3_inline.prove
 (`!a b. ?c. !x. x < c ==> x < a /\ x < b`,
  ("@binding:Examples/cooper.ml:27:4:INT_DOWN2:0", {miz|forall a b. exists c. forall x. x < c ==> x < a /\ x < b by MESON_TAC [INT_LE_TOTAL; INT_LET_TRANS];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Trivial lemmas about divisibility.                                        *)
(* ------------------------------------------------------------------------- *)

let DIVIDES_ADD = Miz3_inline.prove
 (`!d a b. d divides a /\ d divides b ==> d divides (a + b)`,
  ("@binding:Examples/cooper.ml:35:4:DIVIDES_ADD:0", {miz|forall d a b. d divides a /\ d divides b ==> d divides a + b by MESON_TAC [divides; INT_ADD_LDISTRIB];
|miz}));;

let DIVIDES_SUB = Miz3_inline.prove
 (`!d a b. d divides a /\ d divides b ==> d divides (a - b)`,
  ("@binding:Examples/cooper.ml:39:4:DIVIDES_SUB:0", {miz|forall d a b. d divides a /\ d divides b ==> d divides a - b by MESON_TAC [divides; INT_SUB_LDISTRIB];
|miz}));;

let DIVIDES_ADD_REVR = Miz3_inline.prove
 (`!d a b. d divides a /\ d divides (a + b) ==> d divides b`,
  ("@binding:Examples/cooper.ml:43:4:DIVIDES_ADD_REVR:0", {miz|forall d a b. d divides a /\ d divides a + b ==> d divides b by MESON_TAC [DIVIDES_SUB; INT_ARITH `(a + b) - a = b`];
|miz}));;

let DIVIDES_ADD_REVL = Miz3_inline.prove
 (`!d a b. d divides b /\ d divides (a + b) ==> d divides a`,
  ("@binding:Examples/cooper.ml:47:4:DIVIDES_ADD_REVL:0", {miz|forall d a b. d divides b /\ d divides a + b ==> d divides a by MESON_TAC [DIVIDES_SUB; INT_ARITH `(a + b) - b = a`];
|miz}));;

let DIVIDES_LMUL = Miz3_inline.prove
 (`!d a x. d divides a ==> d divides (x * a)`,
  ("@binding:Examples/cooper.ml:51:4:DIVIDES_LMUL:0", {miz|forall d a x. d divides a ==> d divides x * a by ASM_MESON_TAC [divides; INT_ARITH `a * b * c = b * a * c`];
|miz}));;

let DIVIDES_RNEG = Miz3_inline.prove
 (`!d a. d divides (--a) <=> d divides a`,
  ("@binding:Examples/cooper.ml:55:4:DIVIDES_RNEG:0", {miz|forall d a. d divides --a <=> d divides a by (REWRITE_TAC [divides] THEN MESON_TAC [INT_MUL_RNEG; INT_NEG_NEG]);
|miz}));;

let DIVIDES_LNEG = Miz3_inline.prove
 (`!d a. (--d) divides a <=> d divides a`,
  ("@binding:Examples/cooper.ml:59:4:DIVIDES_LNEG:0", {miz|forall d a. --d divides a <=> d divides a by (REWRITE_TAC [divides] THEN MESON_TAC [INT_MUL_RNEG; INT_MUL_LNEG; INT_NEG_NEG]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* More specialized lemmas (see footnotes on p4 and p5).                     *)
(* ------------------------------------------------------------------------- *)

let INT_DOWN_MUL_LT = Miz3_inline.prove
 (`!x y d. &0 < d ==> ?c. x + c * d < y`,
  ("@binding:Examples/cooper.ml:68:4:INT_DOWN_MUL_LT:0", {miz|forall x y d. &0 < d ==> (exists c. x + c * d < y) by MESON_TAC
  [INT_ARCH;
  INT_LT_REFL;
  INT_ARITH `x - y < c * d <=> x + --c * d < y`];
|miz}));;

let INT_MOD_LEMMA = Miz3_inline.prove
 (`!d x. &0 < d ==> ?c. &1 <= x + c * d /\ x + c * d <= d`,
  ("@binding:Examples/cooper.ml:73:4:INT_MOD_LEMMA:0", {miz|!d x.
    int_lt (int_of_num 0) d
    ==> (?c.
             int_le (int_of_num 1) (int_add x (int_mul c d)) /\
             int_le (int_add x (int_mul c d)) d) [1]
proof
  !x d.
      int_lt (int_of_num 0) d
      ==> (?c.
               int_le (int_of_num 1) (int_add x (int_mul c d)) /\
               int_le (int_add x (int_mul c d)) d) [2]
  proof
    let x d be int;
    assume int_lt (int_of_num 0) d [3];
    !c0.
    int_lt (int_add x (int_mul c0 d)) (int_of_num 0)
    ==> (?c.
       int_le (int_of_num 1) (int_add x (int_mul c d)) /\
       int_le (int_add x (int_mul c d)) d) [4]
    proof
      let c0 be int;
      assume int_lt (int_add x (int_mul c0 d)) (int_of_num 0) [5];
      ?c1. int_lt (int_neg (int_add x (int_mul c0 d))) (int_mul c1 d) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [INT_ARCH; INT_ARITH (parse_term "&0 < d ==> ~(d = &0)")]),3,5;
      !c1.
          int_lt (int_neg (int_add x (int_mul c0 d))) (int_mul c1 d)
          ==> int_le (int_of_num 0) c1 /\
              int_lt (int_neg (int_add x (int_mul c0 d)))
              (int_mul c1 d) [7]
      proof
        let c1 be int;
        (int_lt (int_of_num 0) (int_neg c1)
         ==> int_lt (int_of_num 0) (int_neg (int_mul c1 d))) /\
        int_lt (int_add x (int_mul c0 d)) (int_of_num 0) [8]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [GSYM INT_MUL_LNEG; INT_LT_MUL]),3,5;
        int_lt (int_neg (int_add x (int_mul c0 d))) (int_mul c1 d)
        ==> int_le (int_of_num 0) c1 [9]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (INT_ARITH
     (parse_term
        "(&0 < --c1 ==> &0 < --cd) /\\ xcod < &0\n       ==> --xcod < cd ==> &0 <= c1"))),3,5,8;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC []),3,5,9;
      (?c1. int_lt (int_neg (int_add x (int_mul c0 d))) (int_mul c1 d))
      ==> (?c1.
               int_le (int_of_num 0) c1 /\
               int_lt (int_neg (int_add x (int_mul c0 d)))
               (int_mul c1 d)) [10]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),3,5,7;
      ?c1.
          int_le (int_of_num 0) c1 /\
          int_lt (int_neg (int_add x (int_mul c0 d))) (int_mul c1 d) [11]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "?c1. --(x + c0 * d) < c1 * d") MP_TAC),3,5,6,10;
      !n.
          (!m.
               m < n
               ==> ~int_le (int_of_num 1)
                    (int_add x (int_mul (int_add c0 (int_of_num m)) d)))
          ==> int_le (int_of_num 1)
              (int_add x (int_mul (int_add c0 (int_of_num n)) d))
          ==> (?c.
                   ~(int_le (int_of_num 1) (int_add x (int_mul c d))
                     ==> ~int_le (int_add x (int_mul c d)) d)) [12]
      proof
        let n be num;
        assume !m.
                   m < n
                   ==> ~int_le (int_of_num 1)
                        (int_add x
                        (int_mul (int_add c0 (int_of_num m)) d)) [13];
        assume int_le (int_of_num 1)
               (int_add x (int_mul (int_add c0 (int_of_num n)) d)) [14];
        int_lt (int_add x (int_mul c0 d)) (int_of_num 0) /\
        int_lt (int_of_num 0) d
        ==> int_le (int_of_num 1) (int_add x (int_mul c0 d))
        ==> int_le (int_add x (int_mul c0 d)) d [15] from INT_ARITH_TAC;
        int_le (int_of_num 1) (int_add x (int_mul c0 d))
        ==> int_le (int_add x (int_mul c0 d)) d [16]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),3,5,15;
        int_le (int_of_num 1)
        (int_add x (int_mul (int_add c0 (int_of_num 0)) d))
        ==> (0 - 1 < 0
             ==> ~int_le (int_of_num 1)
                  (int_add x
                  (int_mul (int_add c0 (int_of_num (0 - 1))) d)))
        ==> int_le (int_add x (int_mul (int_add c0 (int_of_num 0)) d))
            d [17]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SUB_0; LT_REFL; INT_ADD_RID]),3,5,16;
        !n.
            (int_le (int_of_num 1)
             (int_add x (int_mul (int_add c0 (int_of_num n)) d))
             ==> (n - 1 < n
                  ==> ~int_le (int_of_num 1)
                       (int_add x
                       (int_mul (int_add c0 (int_of_num (n - 1))) d)))
             ==> int_le
                 (int_add x (int_mul (int_add c0 (int_of_num n)) d))
                 d)
            ==> int_le (int_of_num 1)
                (int_add x
                (int_mul (int_add c0 (int_of_num (SUC n))) d))
            ==> (SUC n - 1 < SUC n
                 ==> ~int_le (int_of_num 1)
                      (int_add x
                      (int_mul (int_add c0 (int_of_num (SUC n - 1))) d)))
            ==> int_le
                (int_add x
                (int_mul (int_add c0 (int_of_num (SUC n))) d))
                d [18]
        proof
          let n be num;
          assume int_le (int_of_num 1)
                 (int_add x (int_mul (int_add c0 (int_of_num n)) d))
                 ==> (n - 1 < n
                      ==> ~int_le (int_of_num 1)
                           (int_add x
                           (int_mul (int_add c0 (int_of_num (n - 1)))
                           d)))
                 ==> int_le
                     (int_add x
                     (int_mul (int_add c0 (int_of_num n)) d))
                     d [19];
          int_le (int_of_num 1)
          (int_add x
          (int_mul (int_add c0 (int_add (int_of_num n) (int_of_num 1)))
          d))
          ==> ~int_le (int_of_num 1)
               (int_add x (int_mul (int_add c0 (int_of_num n)) d))
          ==> int_le
              (int_add x
              (int_mul
               (int_add c0 (int_add (int_of_num n) (int_of_num 1)))
              d))
              d [20]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (INT_ARITH_TAC),3,5,19;
          int_le (int_of_num 1)
          (int_add x (int_mul (int_add c0 (int_of_num (SUC n))) d))
          ==> (n < SUC n
               ==> ~int_le (int_of_num 1)
                    (int_add x (int_mul (int_add c0 (int_of_num n)) d)))
          ==> int_le
              (int_add x (int_mul (int_add c0 (int_of_num (SUC n))) d))
              d [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM INT_OF_NUM_SUC; LT]),3,5,19,20;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "SUC n - 1 = n")]),3,5,19,21;
        !n.
            int_le (int_of_num 1)
            (int_add x (int_mul (int_add c0 (int_of_num n)) d))
            ==> (n - 1 < n
                 ==> ~int_le (int_of_num 1)
                      (int_add x
                      (int_mul (int_add c0 (int_of_num (n - 1))) d)))
            ==> int_le
                (int_add x (int_mul (int_add c0 (int_of_num n)) d))
                d [22]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (INDUCT_TAC),3,5,17,18;
        int_le (int_of_num 1)
        (int_add x (int_mul (int_add c0 (int_of_num n)) d))
        ==> (n - 1 < n
             ==> ~int_le (int_of_num 1)
                  (int_add x
                  (int_mul (int_add c0 (int_of_num (n - 1))) d)))
        ==> int_le (int_add x (int_mul (int_add c0 (int_of_num n)) d))
            d [23]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),3,5,22;
        (n - 1 < n
         ==> ~int_le (int_of_num 1)
              (int_add x (int_mul (int_add c0 (int_of_num (n - 1))) d)))
        ==> int_le (int_add x (int_mul (int_add c0 (int_of_num n)) d))
            d [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "&1 <= x + (c0 + &n) * d")),3,5,14,23;
        int_le (int_add x (int_mul (int_add c0 (int_of_num n)) d)) d [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "n - 1")))),3,5,14,13,24;
        ~(int_le (int_of_num 1)
          (int_add x (int_mul (int_add c0 (int_of_num n)) d))
          ==> ~int_le
               (int_add x (int_mul (int_add c0 (int_of_num n)) d))
               d) [26]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,5,14,13,25;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "c0 + &n")),3,5,14,13,26;
      (?n.
           int_le (int_of_num 1)
           (int_add x (int_mul (int_add c0 (int_of_num n)) d)) /\
           (!m.
                m < n
                ==> ~int_le (int_of_num 1)
                     (int_add x
                     (int_mul (int_add c0 (int_of_num m)) d))))
      ==> (?c.
               ~(int_le (int_of_num 1) (int_add x (int_mul c d))
                 ==> ~int_le (int_add x (int_mul c d)) d)) [27]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "n:num") STRIP_ASSUME_TAC)),3,5,12;
      (?n.
           int_lt (int_neg (int_add x (int_mul c0 d)))
           (int_mul (int_of_num n) d) /\
           (!m.
                m < n
                ==> ~int_lt (int_neg (int_add x (int_mul c0 d)))
                     (int_mul (int_of_num m) d)))
      ==> (?c.
               ~(int_le (int_of_num 1) (int_add x (int_mul c d))
                 ==> ~int_le (int_add x (int_mul c d)) d)) [28]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [INT_ARITH (parse_term "--(x + a * d) < b * d <=> &1 <= x + (a + b) * d")]),3,5,27;
      (?n.
           int_lt (int_neg (int_add x (int_mul c0 d)))
           (int_mul (int_of_num n) d))
      ==> (?c.
               ~(int_le (int_of_num 1) (int_add x (int_mul c d))
                 ==> ~int_le (int_add x (int_mul c d)) d)) [29]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [num_WOP]),3,5,28;
      ~(!n.
            ~int_lt (int_neg (int_add x (int_mul c0 d)))
             (int_mul (int_of_num n) d))
      ==> ~(!c.
                int_le (int_of_num 1) (int_add x (int_mul c d))
                ==> ~int_le (int_add x (int_mul c d)) d) [30]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NOT_FORALL_THM]),3,5,29;
      ~(!c1.
            int_le (int_of_num 0) c1
            ==> ~int_lt (int_neg (int_add x (int_mul c0 d)))
                 (int_mul c1 d))
      ==> ~(!c.
                int_le (int_of_num 1) (int_add x (int_mul c d))
                ==> ~int_le (int_add x (int_mul c d)) d) [31]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM INT_FORALL_POS]),3,5,30;
      (?c1.
           int_le (int_of_num 0) c1 /\
           int_lt (int_neg (int_add x (int_mul c0 d))) (int_mul c1 d))
      ==> (?c.
               int_le (int_of_num 1) (int_add x (int_mul c d)) /\
               int_le (int_add x (int_mul c d)) d) [32]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [TAUT (parse_term "a /\\ b <=> ~(a ==> ~b)"); GSYM NOT_FORALL_THM]),3,5,31;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "?c1. &0 <= c1 /\\ --(x + c0 * d) < c1 * d") MP_TAC),3,5,11,32;
    (?c. int_lt (int_add x (int_mul c d)) (int_of_num 0))
    ==> (?c.
    int_le (int_of_num 1) (int_add x (int_mul c d)) /\
    int_le (int_add x (int_mul c d)) d) [33]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "c0:int"))),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (SPECL [parse_term "x:int"; parse_term "&0"]))
     (MATCH_MP INT_DOWN_MUL_LT))),3,33;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Shadow for restricted class of formulas.                                  *)
(* ------------------------------------------------------------------------- *)

let cform_INDUCT,cform_RECURSION = define_type
  "cform = Lt int
         | Gt int
         | Eq int
         | Ne int
         | Divides int int
         | Ndivides int int
         | And cform cform
         | Or cform cform
         | Nox bool";;

(* ------------------------------------------------------------------------- *)
(* Interpretation of a cform.                                                *)
(* ------------------------------------------------------------------------- *)

let interp = new_recursive_definition cform_RECURSION
  `(interp x (Lt e) <=> x + e < &0) /\
   (interp x (Gt e) <=> x + e > &0) /\
   (interp x (Eq e) <=> (x + e = &0)) /\
   (interp x (Ne e) <=> ~(x + e = &0)) /\
   (interp x (Divides c e) <=> c divides (x + e)) /\
   (interp x (Ndivides c e) <=> ~(c divides (x + e))) /\
   (interp x (And p q) <=> interp x p /\ interp x q) /\
   (interp x (Or p q) <=> interp x p \/ interp x q) /\
   (interp x (Nox P) <=> P)`;;

(* ------------------------------------------------------------------------- *)
(* The "minus infinity" and "plus infinity" variants.                        *)
(* ------------------------------------------------------------------------- *)

let minusinf = new_recursive_definition cform_RECURSION
 `(minusinf (Lt e) = Nox T) /\
  (minusinf (Gt e) = Nox F) /\
  (minusinf (Eq e) = Nox F) /\
  (minusinf (Ne e) = Nox T) /\
  (minusinf (Divides c e) = Divides c e) /\
  (minusinf (Ndivides c e) = Ndivides c e) /\
  (minusinf (And p q) = And (minusinf p) (minusinf q)) /\
  (minusinf (Or p q) = Or (minusinf p) (minusinf q)) /\
  (minusinf (Nox P) = Nox P)`;;

let plusinf = new_recursive_definition cform_RECURSION
 `(plusinf (Lt e) = Nox F) /\
  (plusinf (Gt e) = Nox T) /\
  (plusinf (Eq e) = Nox F) /\
  (plusinf (Ne e) = Nox T) /\
  (plusinf (Divides c e) = Divides c e) /\
  (plusinf (Ndivides c e) = Ndivides c e) /\
  (plusinf (And p q) = And (plusinf p) (plusinf q)) /\
  (plusinf (Or p q) = Or (plusinf p) (plusinf q)) /\
  (plusinf (Nox P) = Nox P)`;;

(* ------------------------------------------------------------------------- *)
(* All the "dividing" things divide the given constant (e.g. their LCM).     *)
(* ------------------------------------------------------------------------- *)

let alldivide = new_recursive_definition cform_RECURSION
 `(alldivide d (Lt e) <=> T) /\
  (alldivide d (Gt e) <=> T) /\
  (alldivide d (Eq e) <=> T) /\
  (alldivide d (Ne e) <=> T) /\
  (alldivide d (Divides c e) <=> c divides d) /\
  (alldivide d (Ndivides c e) <=> c divides d) /\
  (alldivide d (And p q) <=> alldivide d p /\ alldivide d q) /\
  (alldivide d (Or p q) <=> alldivide d p /\ alldivide d q) /\
  (alldivide d (Nox P) <=> T)`;;

(* ------------------------------------------------------------------------- *)
(* A-sets and B-sets.                                                        *)
(* ------------------------------------------------------------------------- *)

let aset = new_recursive_definition cform_RECURSION
 `(aset (Lt e) = {(--e)}) /\
  (aset (Gt e) = {}) /\
  (aset (Eq e) = {(--e + &1)}) /\
  (aset (Ne e) = {(--e)}) /\
  (aset (Divides c e) = {}) /\
  (aset (Ndivides c e) = {}) /\
  (aset (And p q) = (aset p) UNION (aset q)) /\
  (aset (Or p q) = (aset p) UNION (aset q)) /\
  (aset (Nox P) = {})`;;

let bset = new_recursive_definition cform_RECURSION
 `(bset (Lt e) = {}) /\
  (bset (Gt e) = {(--e)}) /\
  (bset (Eq e) = {(--(e + &1))}) /\
  (bset (Ne e) = {(--e)}) /\
  (bset (Divides c e) = {}) /\
  (bset (Ndivides c e) = {}) /\
  (bset (And p q) = (bset p) UNION (bset q)) /\
  (bset (Or p q) = (bset p) UNION (bset q)) /\
  (bset (Nox P) = {})`;;

(* ------------------------------------------------------------------------- *)
(* The key minimality case analysis for the integers.                        *)
(* ------------------------------------------------------------------------- *)

let INT_EXISTS_CASES = Miz3_inline.prove
 (`(?x. P x) <=> (!y. ?x. x < y /\ P x) \/ (?x. P x /\ !y. y < x ==> ~P y)`,
  ("@binding:Examples/cooper.ml:200:4:INT_EXISTS_CASES:0", {miz|parameter P be int->bool;
(exists x. P x) <=>
(forall y. exists x. x < y /\ P x) \/
(exists x. P x /\ (forall y. y < x ==> ~P y))
proof
  (exists x. P x)
  ==> (forall y. exists x. x < y /\ P x) \/
      (exists x. P x /\ (forall y. y < x ==> ~P y)) [forward]
  proof
    assume exists x. P x [given];
    consider x such that P x [given_fact] by MESON_TAC, given;
    (forall x. P x ==> (exists y. y < x /\ P y))
    ==> (forall y. exists x. x < y /\ P x) [sufficient2]
    proof
      assume forall x. P x ==> (exists y. y < x /\ P y) [hyp];
      let y be int;
      now [first]
        assume x < y [hyp2];
        thus exists x. x < y /\ P x by ASM_MESON_TAC [], given_fact, hyp, hyp2;
      end;
      now [second]
        assume &0 <= x - y [hyp3];
        thus exists x. x < y /\ P x
        proof
          forall n. exists y. y < x - &n /\ P y [first2]
          proof
            exists y. y < x - &0 /\ P y [base]
            proof
              exists y. y < x /\ P y [sufficient3] by ASM_MESON_TAC
                [INT_ARITH `z < y /\ y < x - &n ==> z < x - (&n + &1)`], given_fact, hyp, hyp3;
            qed by REWRITE_TAC [INT_SUB_RZERO; GSYM INT_OF_NUM_SUC], sufficient3;
            now [step]
              let n be num;
              assume exists y. y < x - &n /\ P y [hyp4];
              thus exists y. y < x - &(SUC n) /\ P y
              proof
                exists y. y < x - (&n + &1) /\ P y [sufficient4] by ASM_MESON_TAC
                  [INT_ARITH `z < y /\ y < x - &n ==> z < x - (&n + &1)`], given_fact, hyp, hyp3, hyp4;
              qed by REWRITE_TAC [INT_SUB_RZERO; GSYM INT_OF_NUM_SUC], sufficient4;
            end;
          qed by INDUCT_TAC, base, step;
          (forall n. exists y. y < x - &n /\ P y) ==> (exists x. x < y /\ P x) [second2]
          proof
            (forall i. &0 <= i ==> (exists y. y < x - i /\ P y))
            ==> (exists x. x < y /\ P x) [sufficient5] by (DISCH_THEN ((o) MP_TAC (SPEC `x - y`)) THEN ASM_REWRITE_TAC [INT_ARITH `x - (x - y) = y`]), given_fact, hyp, hyp3;
          qed by REWRITE_TAC [INT_FORALL_POS], sufficient5;
        qed by SUBGOAL_THEN `!n. ?y. y < x - &n /\ P y` MP_TAC, given_fact, hyp, hyp3, first2, second2;
      end;
    qed by DISJ_CASES_TAC (INT_ARITH `x < y \/ &0 <= x - y`), given_fact, hyp, first, second;
    ~(exists x. P x /\ (forall y. y < x ==> ~P y))
    ==> (forall y. exists x. x < y /\ P x) [sufficient] by REWRITE_TAC
      [NOT_EXISTS_THM;
      TAUT `~(p /\ q) <=> p ==> ~q`;
      NOT_FORALL_THM;
      NOT_IMP], sufficient2;
  qed by MATCH_MP_TAC (TAUT `(~b ==> a) ==> a \/ b`), sufficient;
  (forall y. exists x. x < y /\ P x) \/
  (exists x. P x /\ (forall y. y < x ==> ~P y))
  ==> (exists x. P x) [backward] by MESON_TAC [];
qed by EQ_TAC, forward, backward;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Lemmas towards the main theorems (following my book).                     *)
(* ------------------------------------------------------------------------- *)

let MINUSINF_LEMMA = Miz3_inline.prove
 (`!p. ?y. !x. x < y ==> (interp x p <=> interp x (minusinf p))`,
  ("@binding:Examples/cooper.ml:223:4:MINUSINF_LEMMA:0", {miz|!p. (exists y. forall x. x < y ==> (interp x p <=> interp x (minusinf p))) by then_
  (then_
     (then_
        (then_
           (then_
              (then_
                 (then_
                    (then_
                       (thenl_
                          (then_
                             (then_
                                (then_ (MATCH_MP_TAC cform_INDUCT)
                                   (REWRITE_TAC [interp; minusinf]))
                                (MATCH_MP_TAC
                                   (TAUT
                                      `(a /\ b /\ c /\ d) /\ (e /\ f) ==> a /\ b /\ c /\ d /\ e /\ f`)))
                             CONJ_TAC)
                          [MESON_TAC
                             [INT_ARITH `x < --a ==> x + a < &0`;
                             INT_GT;
                             INT_LT_ANTISYM;
                             INT_LT_REFL];
                          ALL_TAC]) CONJ_TAC) (REPEAT GEN_TAC))
                 (REWRITE_TAC
                    [LEFT_AND_EXISTS_THM;
                    RIGHT_AND_EXISTS_THM;
                    LEFT_IMP_EXISTS_THM]))
              (MAP_EVERY X_GEN_TAC [`a:int`; `b:int`]))
           STRIP_TAC)
        (MP_TAC (SPECL [`a:int`; `b:int`] INT_DOWN2)))
     (MATCH_MP_TAC MONO_EXISTS)) (ASM_SIMP_TAC []);
|miz}));;

let MINUSINF_REPEATS = Miz3_inline.prove
 (`!p c d x. alldivide d p
             ==> (interp x (minusinf p) <=> interp (x + c * d) (minusinf p))`,
  ("@binding:Examples/cooper.ml:240:4:MINUSINF_REPEATS:0", {miz|forall p c d x.
    alldivide d p
    ==> (interp x (minusinf p) <=> interp (x + c * d) (minusinf p))
proof
  (forall a0 a1 c d x.
       a0 divides d
       ==> (a0 divides (x + c * d) + a1 <=> a0 divides x + a1)) /\
  (forall a0 a1 c d x.
       a0 divides d
       ==> (~(a0 divides (x + c * d) + a1) <=> ~(a0 divides x + a1))) [sufficient3] by (ONCE_REWRITE_TAC [INT_ARITH `(x + d) + y = (x + y) + d`] THEN MESON_TAC [DIVIDES_LMUL; DIVIDES_ADD_REVL; DIVIDES_ADD]);
  (forall a c d x.
       alldivide d (Lt a)
       ==> (interp (x + c * d) (minusinf (Lt a)) <=>
            interp x (minusinf (Lt a)))) /\
  (forall a c d x.
       alldivide d (Gt a)
       ==> (interp (x + c * d) (minusinf (Gt a)) <=>
            interp x (minusinf (Gt a)))) /\
  (forall a c d x.
       alldivide d (Eq a)
       ==> (interp (x + c * d) (minusinf (Eq a)) <=>
            interp x (minusinf (Eq a)))) /\
  (forall a c d x.
       alldivide d (Ne a)
       ==> (interp (x + c * d) (minusinf (Ne a)) <=>
            interp x (minusinf (Ne a)))) /\
  (forall a0 a1 c d x.
       alldivide d (Divides a0 a1)
       ==> (interp (x + c * d) (minusinf (Divides a0 a1)) <=>
            interp x (minusinf (Divides a0 a1)))) /\
  (forall a0 a1 c d x.
       alldivide d (Ndivides a0 a1)
       ==> (interp (x + c * d) (minusinf (Ndivides a0 a1)) <=>
            interp x (minusinf (Ndivides a0 a1)))) /\
  (forall a0 a1.
       (forall c d x.
            alldivide d a0
            ==> (interp (x + c * d) (minusinf a0) <=>
                 interp x (minusinf a0))) /\
       (forall c d x.
            alldivide d a1
            ==> (interp (x + c * d) (minusinf a1) <=>
                 interp x (minusinf a1)))
       ==> (forall c d x.
                alldivide d (And a0 a1)
                ==> (interp (x + c * d) (minusinf (And a0 a1)) <=>
                     interp x (minusinf (And a0 a1))))) /\
  (forall a0 a1.
       (forall c d x.
            alldivide d a0
            ==> (interp (x + c * d) (minusinf a0) <=>
                 interp x (minusinf a0))) /\
       (forall c d x.
            alldivide d a1
            ==> (interp (x + c * d) (minusinf a1) <=>
                 interp x (minusinf a1)))
       ==> (forall c d x.
                alldivide d (Or a0 a1)
                ==> (interp (x + c * d) (minusinf (Or a0 a1)) <=>
                     interp x (minusinf (Or a0 a1))))) /\
  (forall a c d x.
       alldivide d (Nox a)
       ==> (interp (x + c * d) (minusinf (Nox a)) <=>
            interp x (minusinf (Nox a)))) [sufficient2] by SIMP_TAC [interp; minusinf; alldivide], sufficient3;
  forall p c d x.
      alldivide d p
      ==> (interp (x + c * d) (minusinf p) <=> interp x (minusinf p)) [sufficient] by MATCH_MP_TAC cform_INDUCT, sufficient2;
qed by CONV_TAC (ONCE_DEPTH_CONV SYM_CONV), sufficient;
|miz}));;

let NOMINIMAL_EQUIV = Miz3_inline.prove
 (`alldivide d p /\ &0 < d
   ==> ((!y. ?x. x < y /\ interp x p) <=>
        ?j. &1 <= j /\ j <= d /\ interp j (minusinf p))`,
  ("@binding:Examples/cooper.ml:248:4:NOMINIMAL_EQUIV:0", {miz|parameter d be int;
parameter p be cform;
alldivide d p /\ &0 < d
==> ((forall y. exists x. x < y /\ interp x p) <=>
     (exists j. &1 <= j /\ j <= d /\ interp j (minusinf p))) by ASM_MESON_TAC
  [MINUSINF_LEMMA;
  MINUSINF_REPEATS;
  INT_DOWN_MUL_LT;
  INT_DOWN2;
  INT_MOD_LEMMA];
|miz}));;

let BDISJ_REPEATS_LEMMA = Miz3_inline.prove
 (`!d p. alldivide d p /\ &0 < d
         ==> !x. interp x p /\ ~(interp (x - d) p)
                 ==> ?j b. &1 <= j /\ j <= d /\ b IN bset p /\ (x = b + j)`,
  ("@binding:Examples/cooper.ml:255:4:BDISJ_REPEATS_LEMMA:0", {miz|!d p. (alldivide d p /\ &0 < d
==> (forall x.
         interp x p /\ ~interp (x - d) p
         ==> (exists j b.
                  &1 <= j /\ j <= d /\ b IN bset p /\ x = b + j))) by then_
  (then_
     (then_
        (thenl_
           (then_
              (thenl_
                 (then_
                    (then_
                       (then_
                          (then_
                             (then_
                                (then_
                                   (then_ GEN_TAC
                                      (ONCE_REWRITE_TAC
                                         [TAUT
                                            `a /\ b ==> c <=> b ==> a ==> c`]))
                                   (REWRITE_TAC [RIGHT_FORALL_IMP_THM]))
                                DISCH_TAC) (MATCH_MP_TAC cform_INDUCT))
                          (REWRITE_TAC
                             [interp; alldivide; bset; NOT_IN_EMPTY]))
                       (MATCH_MP_TAC
                          (TAUT
                             `(a /\ b /\ c /\ d /\ e /\ f) /\ g /\ h
                     ==> a /\ b /\ c /\ d /\ e /\ f /\ g /\ h`)))
                    CONJ_TAC)
                 [ALL_TAC;
                 SIMP_TAC
                   [TAUT `~a \/ a`;
                   TAUT
                     `(a \/ b) /\ c <=> a /\ c \/ b /\ c`;
                   TAUT
                     `a /\ (b \/ c) <=> a /\ b \/ a /\ c`;
                   TAUT
                     `a \/ b ==> c <=> (a ==> c) /\ (b ==> c)`;
                   DE_MORGAN_THM;
                   IN_UNION;
                   EXISTS_OR_THM;
                   FORALL_AND_THM]]) (REPEAT STRIP_TAC))
           [ALL_TAC;
           MAP_EVERY EXISTS_TAC [`x + a`; `--a`];
           MAP_EVERY EXISTS_TAC [`&1`; `--a - &1`];
           MAP_EVERY EXISTS_TAC [`d:int`; `--a`];
           ASM_MESON_TAC
             [INT_ARITH `(x - y) + z = (x + z) - y`;
             DIVIDES_SUB];
           ASM_MESON_TAC
             [INT_ARITH `(x - y) + z = (x + z) - y`;
             INT_ARITH `(x - y) + y = x`;
             DIVIDES_ADD]]) (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))))
     (REWRITE_TAC [IN_SING])) INT_ARITH_TAC;
|miz}));;

let MAINTHM_B = Miz3_inline.prove
 (`!p d. alldivide d p /\ &0 < d
         ==> ((?x. interp x p) <=>
              ?j. &1 <= j /\ j <= d /\
                  (interp j (minusinf p) \/
                   ?b. b IN bset p /\ interp (b + j) p))`,
  ("@binding:Examples/cooper.ml:283:4:MAINTHM_B:0", {miz|!p d. (alldivide d p /\ &0 < d
==> ((exists x. interp x p) <=>
     (exists j.
          &1 <= j /\
          j <= d /\
          (interp j (minusinf p) \/
           (exists b. b IN bset p /\ interp (b + j) p)))))
proof
  let p be cform;
  let d be int;
  assume alldivide d p /\ &0 < d [hyp];
  exists a1 a2.
      ((exists x. interp x p) <=> a1 \/ a2) /\
      (a1 <=> (exists j. &1 <= j /\ j <= d /\ interp j (minusinf p))) /\
      (a2
       ==> (exists j.
                &1 <= j /\
                j <= d /\
                (exists b. b IN bset p /\ interp (b + j) p))) /\
      ((exists j.
            &1 <= j /\
            j <= d /\
            (exists b. b IN bset p /\ interp (b + j) p))
       ==> (exists x. interp x p)) [sufficient2]
  proof
    take forall y. exists x. x < y /\ interp x p;
    take exists x. interp x p /\ (forall y. y < x ==> ~interp y p);
    (exists x. interp x p) <=>
    (forall y. exists x. x < y /\ interp x p) \/
    (exists x. interp x p /\ (forall y. y < x ==> ~interp y p)) [branch] by REWRITE_TAC [GSYM INT_EXISTS_CASES];
    (forall y. exists x. x < y /\ interp x p) <=>
    (exists j. &1 <= j /\ j <= d /\ interp j (minusinf p)) [branch2] by ASM_MESON_TAC [NOMINIMAL_EQUIV], hyp;
    (exists x. interp x p /\ (forall y. y < x ==> ~interp y p))
    ==> (exists j.
             &1 <= j /\
             j <= d /\
             (exists b. b IN bset p /\ interp (b + j) p)) [branch3]
    proof
      now [sufficient3]
        let x be int;
        assume interp x p [hyp2];
        thus (x - d < x ==> ~interp (x - d) p)
        ==> (exists j.
                 &1 <= j /\
                 j <= d /\
                 (exists b. b IN bset p /\ interp (b + j) p))
        proof
          ~interp (x - d) p
          ==> (exists j.
                   &1 <= j /\
                   j <= d /\
                   (exists b. b IN bset p /\ interp (b + j) p)) [sufficient4]
          proof
            assume ~interp (x - d) p [hyp3];
            (forall x.
                 interp x p /\ ~interp (x - d) p
                 ==> (exists j b. &1 <= j /\ j <= d /\ b IN bset p /\ x = b + j))
            ==> (exists j.
                     &1 <= j /\
                     j <= d /\
                     (exists b. b IN bset p /\ interp (b + j) p)) [sufficient6] by (DISCH_THEN ((o) MP_TAC (SPEC `x:int`)) THEN ASM_MESON_TAC []), hyp, hyp2, hyp3;
            (alldivide d p /\ &0 < d
             ==> (forall x.
                      interp x p /\ ~interp (x - d) p
                      ==> (exists j b.
                               &1 <= j /\ j <= d /\ b IN bset p /\ x = b + j)))
            ==> (exists j.
                     &1 <= j /\
                     j <= d /\
                     (exists b. b IN bset p /\ interp (b + j) p)) [sufficient5] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, sufficient6;
          qed by MP_TAC (SPECL [`d:int`; `p:cform`] BDISJ_REPEATS_LEMMA), hyp, hyp2, hyp3, sufficient5;
        qed by ASM_SIMP_TAC [INT_ARITH `&0 < d ==> x - d < x`], hyp, hyp2, sufficient4;
      end;
    qed by DISCH_THEN
      (X_CHOOSE_THEN `x:int`
         (CONJUNCTS_THEN2 ASSUME_TAC ((o) MP_TAC (SPEC `x - d`)))), hyp, sufficient3;
    (exists j.
         &1 <= j /\ j <= d /\ (exists b. b IN bset p /\ interp (b + j) p))
    ==> (exists x. interp x p) [branch4] by MESON_TAC [], hyp;
  qed by REPEAT CONJ_TAC, hyp, branch, branch2, branch3, branch4;
  (exists x. interp x p) <=>
  (exists j. &1 <= j /\ j <= d /\ interp j (minusinf p)) \/
  (exists j.
       &1 <= j /\ j <= d /\ (exists b. b IN bset p /\ interp (b + j) p)) [sufficient] by MATCH_MP_TAC
    (TAUT
       `!a1 a2. (a <=> a1 \/ a2) /\ (a1 <=> b) /\ (a2 ==> c) /\ (c ==> a)
              ==> (a <=> b \/ c)`), sufficient2;
qed by REWRITE_TAC
  [TAUT `a /\ (b \/ c) <=> a /\ b \/ a /\ c`;
  EXISTS_OR_THM], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Deduce the other one by a symmetry argument rather than a similar proof.  *)
(* ------------------------------------------------------------------------- *)

let mirror = new_recursive_definition cform_RECURSION
 `(mirror (Lt e) = Gt(--e)) /\
  (mirror (Gt e) = Lt(--e)) /\
  (mirror (Eq e) = Eq(--e)) /\
  (mirror (Ne e) = Ne(--e)) /\
  (mirror (Divides c e) = Divides c (--e)) /\
  (mirror (Ndivides c e) = Ndivides c (--e)) /\
  (mirror (And p q) = And (mirror p) (mirror q)) /\
  (mirror (Or p q) = Or (mirror p) (mirror q)) /\
  (mirror (Nox P) = Nox P)`;;

let INTERP_MIRROR_LEMMA = Miz3_inline.prove
 (`!p x. interp (--x) (mirror p) <=> interp x p`,
  ("@binding:Examples/cooper.ml:324:4:INTERP_MIRROR_LEMMA:0", {miz|forall p x. interp (--x) (mirror p) <=> interp x p
proof
  (forall a x. --x + --a > &0 <=> x + a < &0) /\
  (forall a x. --x + --a < &0 <=> x + a > &0) /\
  (forall a x. --x + --a = &0 <=> x + a = &0) /\
  (forall a x. ~(--x + --a = &0) <=> ~(x + a = &0)) /\
  (forall a0 a1 x. a0 divides --x + --a1 <=> a0 divides x + a1) /\
  (forall a0 a1 x. ~(a0 divides --x + --a1) <=> ~(a0 divides x + a1)) [sufficient2] by (REWRITE_TAC [GSYM INT_NEG_ADD; DIVIDES_RNEG] THEN INT_ARITH_TAC);
  (forall a x. interp (--x) (mirror (Lt a)) <=> interp x (Lt a)) /\
  (forall a x. interp (--x) (mirror (Gt a)) <=> interp x (Gt a)) /\
  (forall a x. interp (--x) (mirror (Eq a)) <=> interp x (Eq a)) /\
  (forall a x. interp (--x) (mirror (Ne a)) <=> interp x (Ne a)) /\
  (forall a0 a1 x.
       interp (--x) (mirror (Divides a0 a1)) <=> interp x (Divides a0 a1)) /\
  (forall a0 a1 x.
       interp (--x) (mirror (Ndivides a0 a1)) <=>
       interp x (Ndivides a0 a1)) /\
  (forall a0 a1.
       (forall x. interp (--x) (mirror a0) <=> interp x a0) /\
       (forall x. interp (--x) (mirror a1) <=> interp x a1)
       ==> (forall x.
                interp (--x) (mirror (And a0 a1)) <=>
                interp x (And a0 a1))) /\
  (forall a0 a1.
       (forall x. interp (--x) (mirror a0) <=> interp x a0) /\
       (forall x. interp (--x) (mirror a1) <=> interp x a1)
       ==> (forall x.
                interp (--x) (mirror (Or a0 a1)) <=> interp x (Or a0 a1))) /\
  (forall a x. interp (--x) (mirror (Nox a)) <=> interp x (Nox a)) [sufficient] by SIMP_TAC [mirror; interp], sufficient2;
qed by MATCH_MP_TAC cform_INDUCT, sufficient;
|miz}));;

let INTERP_MIRROR = Miz3_inline.prove
 (`!p x. interp x (mirror p) <=> interp (--x) p`,
  ("@binding:Examples/cooper.ml:329:4:INTERP_MIRROR:0", {miz|forall p x. interp x (mirror p) <=> interp (--x) p by MESON_TAC [INTERP_MIRROR_LEMMA; INT_NEG_NEG];
|miz}));;

let BSET_MIRROR = Miz3_inline.prove
 (`!p. bset(mirror p) = IMAGE (--) (aset p)`,
  ("@binding:Examples/cooper.ml:333:4:BSET_MIRROR:0", {miz|forall p. bset (mirror p) = IMAGE (--) (aset p)
proof
  (forall a. bset (mirror (Lt a)) = IMAGE (--) (aset (Lt a))) /\
  (forall a. bset (mirror (Gt a)) = IMAGE (--) (aset (Gt a))) /\
  (forall a. bset (mirror (Eq a)) = IMAGE (--) (aset (Eq a))) /\
  (forall a. bset (mirror (Ne a)) = IMAGE (--) (aset (Ne a))) /\
  (forall a0 a1.
       bset (mirror (Divides a0 a1)) = IMAGE (--) (aset (Divides a0 a1))) /\
  (forall a0 a1.
       bset (mirror (Ndivides a0 a1)) =
       IMAGE (--) (aset (Ndivides a0 a1))) /\
  (forall a0 a1.
       bset (mirror a0) = IMAGE (--) (aset a0) /\
       bset (mirror a1) = IMAGE (--) (aset a1)
       ==> bset (mirror (And a0 a1)) = IMAGE (--) (aset (And a0 a1))) /\
  (forall a0 a1.
       bset (mirror a0) = IMAGE (--) (aset a0) /\
       bset (mirror a1) = IMAGE (--) (aset a1)
       ==> bset (mirror (Or a0 a1)) = IMAGE (--) (aset (Or a0 a1))) /\
  (forall a. bset (mirror (Nox a)) = IMAGE (--) (aset (Nox a))) [sufficient] by (SIMP_TAC [mirror; aset; bset] THEN REWRITE_TAC [IMAGE_CLAUSES; IMAGE_UNION]);
qed by MATCH_MP_TAC cform_INDUCT, sufficient;
|miz}));;

let MINUSINF_MIRROR = Miz3_inline.prove
 (`!p. minusinf (mirror p) = mirror (plusinf p)`,
  ("@binding:Examples/cooper.ml:339:4:MINUSINF_MIRROR:0", {miz|forall p. minusinf (mirror p) = mirror (plusinf p)
proof
  (forall a. minusinf (mirror (Lt a)) = mirror (plusinf (Lt a))) /\
  (forall a. minusinf (mirror (Gt a)) = mirror (plusinf (Gt a))) /\
  (forall a. minusinf (mirror (Eq a)) = mirror (plusinf (Eq a))) /\
  (forall a. minusinf (mirror (Ne a)) = mirror (plusinf (Ne a))) /\
  (forall a0 a1.
       minusinf (mirror (Divides a0 a1)) =
       mirror (plusinf (Divides a0 a1))) /\
  (forall a0 a1.
       minusinf (mirror (Ndivides a0 a1)) =
       mirror (plusinf (Ndivides a0 a1))) /\
  (forall a0 a1.
       minusinf (mirror a0) = mirror (plusinf a0) /\
       minusinf (mirror a1) = mirror (plusinf a1)
       ==> minusinf (mirror (And a0 a1)) = mirror (plusinf (And a0 a1))) /\
  (forall a0 a1.
       minusinf (mirror a0) = mirror (plusinf a0) /\
       minusinf (mirror a1) = mirror (plusinf a1)
       ==> minusinf (mirror (Or a0 a1)) = mirror (plusinf (Or a0 a1))) /\
  (forall a. minusinf (mirror (Nox a)) = mirror (plusinf (Nox a))) [sufficient] by SIMP_TAC [plusinf; minusinf; mirror];
qed by MATCH_MP_TAC cform_INDUCT, sufficient;
|miz}));;

let PLUSINF_MIRROR = Miz3_inline.prove
 (`!p. plusinf p = mirror(minusinf (mirror p))`,
  ("@binding:Examples/cooper.ml:343:4:PLUSINF_MIRROR:0", {miz|forall p. plusinf p = mirror (minusinf (mirror p))
proof
  (forall a. plusinf (Lt a) = mirror (minusinf (mirror (Lt a)))) /\
  (forall a. plusinf (Gt a) = mirror (minusinf (mirror (Gt a)))) /\
  (forall a. plusinf (Eq a) = mirror (minusinf (mirror (Eq a)))) /\
  (forall a. plusinf (Ne a) = mirror (minusinf (mirror (Ne a)))) /\
  (forall a0 a1.
       plusinf (Divides a0 a1) =
       mirror (minusinf (mirror (Divides a0 a1)))) /\
  (forall a0 a1.
       plusinf (Ndivides a0 a1) =
       mirror (minusinf (mirror (Ndivides a0 a1)))) /\
  (forall a0 a1.
       plusinf a0 = mirror (minusinf (mirror a0)) /\
       plusinf a1 = mirror (minusinf (mirror a1))
       ==> plusinf (And a0 a1) = mirror (minusinf (mirror (And a0 a1)))) /\
  (forall a0 a1.
       plusinf a0 = mirror (minusinf (mirror a0)) /\
       plusinf a1 = mirror (minusinf (mirror a1))
       ==> plusinf (Or a0 a1) = mirror (minusinf (mirror (Or a0 a1)))) /\
  (forall a. plusinf (Nox a) = mirror (minusinf (mirror (Nox a)))) [sufficient] by SIMP_TAC [plusinf; minusinf; mirror; INT_NEG_NEG];
qed by MATCH_MP_TAC cform_INDUCT, sufficient;
|miz}));;

let ALLDIVIDE_MIRROR = Miz3_inline.prove
 (`!p d. alldivide d (mirror p) = alldivide d p`,
  ("@binding:Examples/cooper.ml:348:4:ALLDIVIDE_MIRROR:0", {miz|forall p d. alldivide d (mirror p) <=> alldivide d p
proof
  (forall a d. alldivide d (mirror (Lt a)) <=> alldivide d (Lt a)) /\
  (forall a d. alldivide d (mirror (Gt a)) <=> alldivide d (Gt a)) /\
  (forall a d. alldivide d (mirror (Eq a)) <=> alldivide d (Eq a)) /\
  (forall a d. alldivide d (mirror (Ne a)) <=> alldivide d (Ne a)) /\
  (forall a0 a1 d.
       alldivide d (mirror (Divides a0 a1)) <=>
       alldivide d (Divides a0 a1)) /\
  (forall a0 a1 d.
       alldivide d (mirror (Ndivides a0 a1)) <=>
       alldivide d (Ndivides a0 a1)) /\
  (forall a0 a1.
       (forall d. alldivide d (mirror a0) <=> alldivide d a0) /\
       (forall d. alldivide d (mirror a1) <=> alldivide d a1)
       ==> (forall d.
                alldivide d (mirror (And a0 a1)) <=>
                alldivide d (And a0 a1))) /\
  (forall a0 a1.
       (forall d. alldivide d (mirror a0) <=> alldivide d a0) /\
       (forall d. alldivide d (mirror a1) <=> alldivide d a1)
       ==> (forall d.
                alldivide d (mirror (Or a0 a1)) <=>
                alldivide d (Or a0 a1))) /\
  (forall a d. alldivide d (mirror (Nox a)) <=> alldivide d (Nox a)) [sufficient] by SIMP_TAC [mirror; alldivide];
qed by MATCH_MP_TAC cform_INDUCT, sufficient;
|miz}));;

let EXISTS_NEG = Miz3_inline.prove
 (`(?x. P(--x)) <=> (?x. P(x))`,
  ("@binding:Examples/cooper.ml:352:4:EXISTS_NEG:0", {miz|parameter P be int->bool;
(exists x. P (--x)) <=> (exists x. P x) by MESON_TAC [INT_NEG_NEG];
|miz}));;

let FORALL_NEG = Miz3_inline.prove
 (`(!x. P(--x)) <=> (!x. P x)`,
  ("@binding:Examples/cooper.ml:356:4:FORALL_NEG:0", {miz|parameter P be int->bool;
(forall x. P (--x)) <=> (forall x. P x) by MESON_TAC [INT_NEG_NEG];
|miz}));;

let EXISTS_MOD_IMP = Miz3_inline.prove
 (`!P d. (!c x. P(x + c * d) <=> P(x)) /\ (?j. &1 <= j /\ j <= d /\ P(--j))
         ==> ?j. &1 <= j /\ j <= d /\ P(j)`,
  ("@binding:Examples/cooper.ml:360:4:EXISTS_MOD_IMP:0", {miz|forall P d.
    (forall c x. P (x + c * d) <=> P x) /\
    (exists j. &1 <= j /\ j <= d /\ P (--j))
    ==> (exists j. &1 <= j /\ j <= d /\ P j) by thenl_ (then_ (REPEAT STRIP_TAC) (ASM_CASES_TAC `d:int = j`))
  [then_
     (then_
        (FIRST_X_ASSUM
           ((o) MP_TAC (SPECL [`--(&2)`; `d:int`])))
        (ASM_REWRITE_TAC [INT_ARITH `d + --(&2) * d = --d`]))
     (ASM_MESON_TAC [INT_LE_REFL]);
  then_
    (then_
       (then_
          (then_
             (then_
                (then_
                   (FIRST_X_ASSUM
                      ((o) MP_TAC (SPECL [`&1`; `--j`])))
                   (ASM_REWRITE_TAC
                      [INT_ARITH `--j + &1 * d = d - j`]))
                DISCH_TAC) (EXISTS_TAC `d - j`))
          (ASM_REWRITE_TAC []))
       (MAP_EVERY UNDISCH_TAC
          [`&1 <= j`;
          `j <= d`;
          `~(d:int = j)`])) INT_ARITH_TAC];
|miz}));;

let EXISTS_MOD_EQ = Miz3_inline.prove
 (`!P d. (!c x. P(x + c * d) <=> P(x))
         ==> ((?j. &1 <= j /\ j <= d /\ P(--j)) <=>
              (?j. &1 <= j /\ j <= d /\ P(j)))`,
  ("@binding:Examples/cooper.ml:373:4:EXISTS_MOD_EQ:0", {miz|forall P d.
    (forall c x. P (x + c * d) <=> P x)
    ==> ((exists j. &1 <= j /\ j <= d /\ P (--j)) <=>
         (exists j. &1 <= j /\ j <= d /\ P j))
proof
  let P be int->bool;
  let d be int;
  assume forall c x. P (x + c * d) <=> P x [hyp];
  (exists j. &1 <= j /\ j <= d /\ P (--j))
  ==> (exists j. &1 <= j /\ j <= d /\ P j) [forward]
  proof
    (forall d.
         (forall c x. P (x + c * d) <=> P x) /\
         (exists j. &1 <= j /\ j <= d /\ P (--j))
         ==> (exists j. &1 <= j /\ j <= d /\ P j))
    ==> (exists j. &1 <= j /\ j <= d /\ P (--j))
    ==> (exists j. &1 <= j /\ j <= d /\ P j) [sufficient] by (DISCH_THEN ((o) MP_TAC (SPEC `d:int`)) THEN ASM_REWRITE_TAC [INT_NEG_NEG]), hyp;
  qed by MP_TAC (SPEC `P:int->bool` EXISTS_MOD_IMP), hyp, sufficient;
  (exists j. &1 <= j /\ j <= d /\ P j)
  ==> (exists j. &1 <= j /\ j <= d /\ P (--j)) [backward]
  proof
    ((forall c x. (\x. P (--x)) (x + c * d) <=> (\x. P (--x)) x) /\
     (exists j. &1 <= j /\ j <= d /\ (\x. P (--x)) (--j))
     ==> (exists j. &1 <= j /\ j <= d /\ (\x. P (--x)) j))
    ==> (exists j. &1 <= j /\ j <= d /\ P j)
    ==> (exists j. &1 <= j /\ j <= d /\ P (--j)) [sufficient3] by ASM_REWRITE_TAC [INT_NEG_NEG; INT_ARITH `--(x + c * d) = --x + --c * d`; FORALL_NEG], hyp;
    (forall d.
         (forall c x. (\x. P (--x)) (x + c * d) <=> (\x. P (--x)) x) /\
         (exists j. &1 <= j /\ j <= d /\ (\x. P (--x)) (--j))
         ==> (exists j. &1 <= j /\ j <= d /\ (\x. P (--x)) j))
    ==> (exists j. &1 <= j /\ j <= d /\ P j)
    ==> (exists j. &1 <= j /\ j <= d /\ P (--j)) [sufficient2] by DISCH_THEN ((o) MP_TAC (SPEC `d:int`)), hyp, sufficient3;
  qed by MP_TAC (SPEC `\x. P(--x):bool` EXISTS_MOD_IMP), hyp, sufficient2;
qed by EQ_TAC, forward, backward;
|miz}));;

let MAINTHM_A = Miz3_inline.prove
 (`!p d. alldivide d p /\ &0 < d
         ==> ((?x. interp x p) <=>
              ?j. &1 <= j /\ j <= d /\
                  (interp j (plusinf p) \/
                   ?a. a IN aset p /\ interp (a - j) p))`,
  ("@binding:Examples/cooper.ml:384:4:MAINTHM_A:0", {miz|!p d. (alldivide d p /\ &0 < d
==> ((exists x. interp x p) <=>
     (exists j.
          &1 <= j /\
          j <= d /\
          (interp j (plusinf p) \/
           (exists a. a IN aset p /\ interp (a - j) p)))))
proof
  let p be cform;
  let d be int;
  assume alldivide d p /\ &0 < d [hyp];
  alldivide d p [part] by MESON_TAC, hyp;
  &0 < d [part2] by MESON_TAC, hyp;
  (exists j. &1 <= j /\ j <= d /\ interp j (minusinf (mirror p))) <=>
  (exists j. &1 <= j /\ j <= d /\ interp j (plusinf p)) [first]
  proof
    forall q.
        alldivide d q
        ==> ((exists j. &1 <= j /\ j <= d /\ interp j (minusinf q)) <=>
             (exists j. &1 <= j /\ j <= d /\ interp (--j) (minusinf q))) [sufficient10]
    proof
      let q be cform;
      assume alldivide d q [hyp2];
      forall c x. interp x (minusinf q) <=> interp (x + c * d) (minusinf q) [sufficient11] by ASM_SIMP_TAC [GSYM MINUSINF_REPEATS], hyp2;
    qed by MATCH_MP_TAC (GSYM EXISTS_MOD_EQ), sufficient11;
    forall q.
        alldivide d q
        ==> ((exists j. &1 <= j /\ j <= d /\ interp j (minusinf q)) <=>
             (exists j.
                  &1 <= j /\ j <= d /\ interp j (mirror (minusinf q)))) [sufficient9] by REWRITE_TAC [INTERP_MIRROR], sufficient10;
    alldivide d (mirror p)
    ==> ((exists j. &1 <= j /\ j <= d /\ interp j (minusinf (mirror p))) <=>
         (exists j.
              &1 <= j /\ j <= d /\ interp j (mirror (minusinf (mirror p))))) [sufficient8] by SPEC_TAC (`mirror p`, `q:cform`), part, part2, sufficient9;
    (exists j. &1 <= j /\ j <= d /\ interp j (minusinf (mirror p))) <=>
    (exists j.
         &1 <= j /\ j <= d /\ interp j (mirror (minusinf (mirror p)))) [sufficient7] by FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [GSYM ALLDIVIDE_MIRROR])), part, part2, sufficient8;
  qed by REWRITE_TAC [PLUSINF_MIRROR], sufficient7;
  (exists j.
       &1 <= j /\
       j <= d /\
       (exists b. b IN bset (mirror p) /\ interp (b + j) (mirror p))) <=>
  (exists j.
       &1 <= j /\ j <= d /\ (exists a. a IN aset p /\ interp (a - j) p)) [second]
  proof
    (exists j.
         &1 <= j /\
         j <= d /\
         (exists b. b IN IMAGE (--) (aset p) /\ interp (--(b + j)) p)) <=>
    (exists j.
         &1 <= j /\ j <= d /\ (exists a. a IN aset p /\ interp (a - j) p)) [sufficient12] by (REWRITE_TAC [INT_ARITH `--(b + j) = --b - j`; IN_IMAGE] THEN MESON_TAC [INT_NEG_NEG]), part, part2;
  qed by REWRITE_TAC [INTERP_MIRROR; MINUSINF_MIRROR; BSET_MIRROR], sufficient12;
  (exists j. &1 <= j /\ j <= d /\ interp j (minusinf (mirror p))) \/
  (exists j.
       &1 <= j /\
       j <= d /\
       (exists b. b IN bset (mirror p) /\ interp (b + j) (mirror p))) <=>
  (exists j. &1 <= j /\ j <= d /\ interp j (plusinf p)) \/
  (exists j.
       &1 <= j /\ j <= d /\ (exists a. a IN aset p /\ interp (a - j) p)) [sufficient6] by BINOP_TAC, part, part2, first, second;
  (exists j.
       &1 <= j /\
       j <= d /\
       (interp j (minusinf (mirror p)) \/
        (exists b. b IN bset (mirror p) /\ interp (b + j) (mirror p)))) <=>
  (exists j.
       &1 <= j /\
       j <= d /\
       (interp j (plusinf p) \/
        (exists a. a IN aset p /\ interp (a - j) p))) [sufficient5] by REWRITE_TAC
    [TAUT `a /\ (b \/ c) <=> a /\ b \/ a /\ c`;
    TAUT `(a \/ b) /\ c <=> a /\ c \/ b /\ c`;
    EXISTS_OR_THM], sufficient6;
  ((exists x. interp x (mirror p)) <=>
   (exists j.
        &1 <= j /\
        j <= d /\
        (interp j (minusinf (mirror p)) \/
         (exists b. b IN bset (mirror p) /\ interp (b + j) (mirror p)))))
  ==> ((exists x. interp x (mirror p)) <=>
       (exists j.
            &1 <= j /\
            j <= d /\
            (interp j (plusinf p) \/
             (exists a. a IN aset p /\ interp (a - j) p)))) [sufficient4] by DISCH_THEN SUBST1_TAC, part, part2, sufficient5;
  (alldivide d (mirror p) /\ &0 < d
   ==> ((exists x. interp x (mirror p)) <=>
        (exists j.
             &1 <= j /\
             j <= d /\
             (interp j (minusinf (mirror p)) \/
              (exists b.
                   b IN bset (mirror p) /\ interp (b + j) (mirror p))))))
  ==> ((exists x. interp x (mirror p)) <=>
       (exists j.
            &1 <= j /\
            j <= d /\
            (interp j (plusinf p) \/
             (exists a. a IN aset p /\ interp (a - j) p)))) [sufficient3] by ASM_REWRITE_TAC [ALLDIVIDE_MIRROR], part, part2, sufficient4;
  (exists x. interp x (mirror p)) <=>
  (exists j.
       &1 <= j /\
       j <= d /\
       (interp j (plusinf p) \/
        (exists a. a IN aset p /\ interp (a - j) p))) [sufficient2] by MP_TAC (SPECL [`mirror p`; `d:int`] MAINTHM_B), part, part2, sufficient3;
  (exists x. interp (--x) p) <=>
  (exists j.
       &1 <= j /\
       j <= d /\
       (interp j (plusinf p) \/
        (exists a. a IN aset p /\ interp (a - j) p))) [sufficient] by REWRITE_TAC [GSYM INTERP_MIRROR], sufficient2;
qed by GEN_REWRITE_TAC LAND_CONV [GSYM EXISTS_NEG], part, part2, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Proforma for elimination of coefficient of main variable.                 *)
(* ------------------------------------------------------------------------- *)

let EXISTS_MULTIPLE_THM_1 = Miz3_inline.prove
 (`(?x. P(&1 * x)) <=> ?x. P(x)`,
  ("@binding:Examples/cooper.ml:411:4:EXISTS_MULTIPLE_THM_1:0", {miz|parameter P be int->bool;
(exists x. P (&1 * x)) <=> (exists x. P x) by REWRITE_TAC [INT_MUL_LID];
|miz}));;

let EXISTS_MULTIPLE_THM = Miz3_inline.prove
 (`(?x. P(c * x)) <=> ?x. c divides x /\ P(x)`,
  ("@binding:Examples/cooper.ml:415:4:EXISTS_MULTIPLE_THM:0", {miz|parameter c be int;
parameter P be int->bool;
(exists x. P (c * x)) <=> (exists x. c divides x /\ P x) by MESON_TAC [divides];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Ordering of variables determined by a list, *with* trivial default.       *)
(* ------------------------------------------------------------------------- *)

let rec earlier vars x y =
  match vars with
    z::ovs -> if z = y then false
              else if z = x then true
              else earlier ovs x y
  | [] -> x < y;;

(* ------------------------------------------------------------------------- *)
(* Conversion of integer constant to ML rational number.                     *)
(* This is a tweaked copy of the real-type versions in "real.ml".            *)
(* ------------------------------------------------------------------------- *)

let is_num_const =
  let ptm = `&` in
  fun tm -> try let l,r = dest_comb tm in
                l = ptm && is_numeral r
            with Failure _ -> false;;

let mk_num_const,dest_num_const =
  let ptm = `&` in
  (fun n -> mk_comb(ptm,mk_numeral n)),
  (fun tm -> let l,r = dest_comb tm in
             if l = ptm then dest_numeral r
             else failwith "dest_num_const");;

let is_int_const =
  let ptm = `(--)` in
  fun tm ->
    is_num_const tm ||
    try let l,r = dest_comb tm in
        l = ptm && is_num_const r
    with Failure _ -> false;;

let mk_int_const,dest_int_const =
  let ptm = `(--)` in
  (fun n -> if n </ num 0 then mk_comb(ptm,mk_num_const(minus_num n))
            else mk_num_const n),
  (fun tm -> if try rator tm = ptm with Failure _ -> false then
               minus_num (dest_num_const(rand tm))
             else dest_num_const tm);;

(* ------------------------------------------------------------------------- *)
(* Similar tweaks of all the REAL_INT_..._CONV arith convs in real.ml        *)
(* ------------------------------------------------------------------------- *)

let INT_LE_CONV,INT_LT_CONV,
    INT_GE_CONV,INT_GT_CONV,INT_EQ_CONV =
  let tth =
    TAUT `(F /\ F <=> F) /\ (F /\ T <=> F) /\
          (T /\ F <=> F) /\ (T /\ T <=> T)` in
  let nth = TAUT `(~T <=> F) /\ (~F <=> T)` in
  let NUM2_EQ_CONV =
    COMB2_CONV (RAND_CONV NUM_EQ_CONV) NUM_EQ_CONV THENC
    GEN_REWRITE_CONV I [tth] in
  let NUM2_NE_CONV =
    RAND_CONV NUM2_EQ_CONV THENC
    GEN_REWRITE_CONV I [nth] in
  let [pth_le1; pth_le2a; pth_le2b; pth_le3] = (CONJUNCTS o prove)
   (`(--(&m) <= &n <=> T) /\
     (&m <= &n <=> m <= n) /\
     (--(&m) <= --(&n) <=> n <= m) /\
     (&m <= --(&n) <=> (m = 0) /\ (n = 0))`,
    REWRITE_TAC[INT_LE_NEG2] THEN
    REWRITE_TAC[INT_LE_LNEG; INT_LE_RNEG] THEN
    REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_LE; LE_0] THEN
    REWRITE_TAC[LE; ADD_EQ_0]) in
  let INT_LE_CONV = FIRST_CONV
   [GEN_REWRITE_CONV I [pth_le1];
    GEN_REWRITE_CONV I [pth_le2a; pth_le2b] THENC NUM_LE_CONV;
    GEN_REWRITE_CONV I [pth_le3] THENC NUM2_EQ_CONV] in
  let [pth_lt1; pth_lt2a; pth_lt2b; pth_lt3] = (CONJUNCTS o prove)
   (`(&m < --(&n) <=> F) /\
     (&m < &n <=> m < n) /\
     (--(&m) < --(&n) <=> n < m) /\
     (--(&m) < &n <=> ~((m = 0) /\ (n = 0)))`,
    REWRITE_TAC[pth_le1; pth_le2a; pth_le2b; pth_le3;
                GSYM NOT_LE; GSYM INT_NOT_LE] THEN
    CONV_TAC TAUT) in
  let INT_LT_CONV = FIRST_CONV
   [GEN_REWRITE_CONV I [pth_lt1];
    GEN_REWRITE_CONV I [pth_lt2a; pth_lt2b] THENC NUM_LT_CONV;
    GEN_REWRITE_CONV I [pth_lt3] THENC NUM2_NE_CONV] in
  let [pth_ge1; pth_ge2a; pth_ge2b; pth_ge3] = (CONJUNCTS o prove)
   (`(&m >= --(&n) <=> T) /\
     (&m >= &n <=> n <= m) /\
     (--(&m) >= --(&n) <=> m <= n) /\
     (--(&m) >= &n <=> (m = 0) /\ (n = 0))`,
    REWRITE_TAC[pth_le1; pth_le2a; pth_le2b; pth_le3; INT_GE] THEN
    CONV_TAC TAUT) in
  let INT_GE_CONV = FIRST_CONV
   [GEN_REWRITE_CONV I [pth_ge1];
    GEN_REWRITE_CONV I [pth_ge2a; pth_ge2b] THENC NUM_LE_CONV;
    GEN_REWRITE_CONV I [pth_ge3] THENC NUM2_EQ_CONV] in
  let [pth_gt1; pth_gt2a; pth_gt2b; pth_gt3] = (CONJUNCTS o prove)
   (`(--(&m) > &n <=> F) /\
     (&m > &n <=> n < m) /\
     (--(&m) > --(&n) <=> m < n) /\
     (&m > --(&n) <=> ~((m = 0) /\ (n = 0)))`,
    REWRITE_TAC[pth_lt1; pth_lt2a; pth_lt2b; pth_lt3; INT_GT] THEN
    CONV_TAC TAUT) in
  let INT_GT_CONV = FIRST_CONV
   [GEN_REWRITE_CONV I [pth_gt1];
    GEN_REWRITE_CONV I [pth_gt2a; pth_gt2b] THENC NUM_LT_CONV;
    GEN_REWRITE_CONV I [pth_gt3] THENC NUM2_NE_CONV] in
  let [pth_eq1a; pth_eq1b; pth_eq2a; pth_eq2b] = (CONJUNCTS o prove)
   (`((&m = &n) <=> (m = n)) /\
     ((--(&m) = --(&n)) <=> (m = n)) /\
     ((--(&m) = &n) <=> (m = 0) /\ (n = 0)) /\
     ((&m = --(&n)) <=> (m = 0) /\ (n = 0))`,
    REWRITE_TAC[GSYM INT_LE_ANTISYM; GSYM LE_ANTISYM] THEN
    REWRITE_TAC[pth_le1; pth_le2a; pth_le2b; pth_le3; LE; LE_0] THEN
    CONV_TAC TAUT) in
  let INT_EQ_CONV = FIRST_CONV
   [GEN_REWRITE_CONV I [pth_eq1a; pth_eq1b] THENC NUM_EQ_CONV;
    GEN_REWRITE_CONV I [pth_eq2a; pth_eq2b] THENC NUM2_EQ_CONV] in
  INT_LE_CONV,INT_LT_CONV,
  INT_GE_CONV,INT_GT_CONV,INT_EQ_CONV;;

let INT_NEG_CONV =
  let pth = Miz3_inline.prove
   (`(--(&0) = &0) /\
     (--(--(&x)) = &x)`,
    ("@binding:Examples/cooper.ml:542:12:__miz3_local_22631:0", {miz|parameter x be num;
-- &0 = &0 /\ -- -- &x = &x by REWRITE_TAC [INT_NEG_NEG; INT_NEG_0];
|miz})) in
  GEN_REWRITE_CONV I [pth];;

let INT_MUL_CONV =
  let pth0 = Miz3_inline.prove
   (`(&0 * &x = &0) /\
     (&0 * --(&x) = &0) /\
     (&x * &0 = &0) /\
     (--(&x) * &0 = &0)`,
    ("@binding:Examples/cooper.ml:549:13:__miz3_local_22790:0", {miz|parameter x be num;
&0 * &x = &0 /\ &0 * -- &x = &0 /\ &x * &0 = &0 /\ -- &x * &0 = &0 by REWRITE_TAC [INT_MUL_LZERO; INT_MUL_RZERO];
|miz}))
  and pth1,pth2 = (CONJ_PAIR o prove)
   (`((&m * &n = &(m * n)) /\
      (--(&m) * --(&n) = &(m * n))) /\
     ((--(&m) * &n = --(&(m * n))) /\
      (&m * --(&n) = --(&(m * n))))`,
    REWRITE_TAC[INT_MUL_LNEG; INT_MUL_RNEG; INT_NEG_NEG] THEN
    REWRITE_TAC[INT_OF_NUM_MUL]) in
  FIRST_CONV
   [GEN_REWRITE_CONV I [pth0];
    GEN_REWRITE_CONV I [pth1] THENC RAND_CONV NUM_MULT_CONV;
    GEN_REWRITE_CONV I [pth2] THENC RAND_CONV(RAND_CONV NUM_MULT_CONV)];;

let INT_ADD_CONV =
  let neg_tm = `(--)` in
  let amp_tm = `&` in
  let add_tm = `(+)` in
  let dest = dest_binop `(+)` in
  let m_tm = `m:num` and n_tm = `n:num` in
  let pth0 = Miz3_inline.prove
   (`(--(&m) + &m = &0) /\
     (&m + --(&m) = &0)`,
    ("@binding:Examples/cooper.ml:573:13:__miz3_local_23582:0", {miz|parameter m be num;
-- &m + &m = &0 /\ &m + -- &m = &0 by REWRITE_TAC [INT_ADD_LINV; INT_ADD_RINV];
|miz})) in
  let [pth1; pth2; pth3; pth4; pth5; pth6] = (CONJUNCTS o prove)
   (`(--(&m) + --(&n) = --(&(m + n))) /\
     (--(&m) + &(m + n) = &n) /\
     (--(&(m + n)) + &m = --(&n)) /\
     (&(m + n) + --(&m) = &n) /\
     (&m + --(&(m + n)) = --(&n)) /\
     (&m + &n = &(m + n))`,
    REWRITE_TAC[GSYM INT_OF_NUM_ADD; INT_NEG_ADD] THEN
    REWRITE_TAC[INT_ADD_ASSOC; INT_ADD_LINV; INT_ADD_LID] THEN
    REWRITE_TAC[INT_ADD_RINV; INT_ADD_LID] THEN
    ONCE_REWRITE_TAC[INT_ADD_SYM] THEN
    REWRITE_TAC[INT_ADD_ASSOC; INT_ADD_LINV; INT_ADD_LID] THEN
    REWRITE_TAC[INT_ADD_RINV; INT_ADD_LID]) in
  GEN_REWRITE_CONV I [pth0] ORELSEC
  (fun tm ->
    try let l,r = dest tm in
        if rator l = neg_tm then
          if rator r = neg_tm then
            let th1 = INST [rand(rand l),m_tm; rand(rand r),n_tm] pth1 in
            let tm1 = rand(rand(rand(concl th1))) in
            let th2 = AP_TERM neg_tm (AP_TERM amp_tm (NUM_ADD_CONV tm1)) in
            TRANS th1 th2
          else
            let m = rand(rand l) and n = rand r in
            let m' = dest_numeral m and n' = dest_numeral n in
            if m' <=/ n' then
              let p = mk_numeral (n' -/ m') in
              let th1 = INST [m,m_tm; p,n_tm] pth2 in
              let th2 = NUM_ADD_CONV (rand(rand(lhand(concl th1)))) in
              let th3 = AP_TERM (rator tm) (AP_TERM amp_tm (SYM th2)) in
              TRANS th3 th1
            else
              let p = mk_numeral (m' -/ n') in
              let th1 = INST [n,m_tm; p,n_tm] pth3 in
              let th2 = NUM_ADD_CONV (rand(rand(lhand(lhand(concl th1))))) in
              let th3 = AP_TERM neg_tm (AP_TERM amp_tm (SYM th2)) in
              let th4 = AP_THM (AP_TERM add_tm th3) (rand tm) in
              TRANS th4 th1
        else
          if rator r = neg_tm then
            let m = rand l and n = rand(rand r) in
            let m' = dest_numeral m and n' = dest_numeral n in
            if n' <=/ m' then
              let p = mk_numeral (m' -/ n') in
              let th1 = INST [n,m_tm; p,n_tm] pth4 in
              let th2 = NUM_ADD_CONV (rand(lhand(lhand(concl th1)))) in
              let th3 = AP_TERM add_tm (AP_TERM amp_tm (SYM th2)) in
              let th4 = AP_THM th3 (rand tm) in
              TRANS th4 th1
            else
             let p = mk_numeral (n' -/ m') in
             let th1 = INST [m,m_tm; p,n_tm] pth5 in
             let th2 = NUM_ADD_CONV (rand(rand(rand(lhand(concl th1))))) in
             let th3 = AP_TERM neg_tm (AP_TERM amp_tm (SYM th2)) in
             let th4 = AP_TERM (rator tm) th3 in
             TRANS th4 th1
          else
            let th1 = INST [rand l,m_tm; rand r,n_tm] pth6 in
            let tm1 = rand(rand(concl th1)) in
            let th2 = AP_TERM amp_tm (NUM_ADD_CONV tm1) in
            TRANS th1 th2
    with Failure _ -> failwith "INT_ADD_CONV");;

let INT_SUB_CONV =
  GEN_REWRITE_CONV I [INT_SUB] THENC
  TRY_CONV(RAND_CONV INT_NEG_CONV) THENC
  INT_ADD_CONV;;

let INT_POW_CONV =
  let n = `n:num` and x = `x:num` in
  let pth1,pth2 = (CONJ_PAIR o prove)
   (`(&x pow n = &(x EXP n)) /\
     ((--(&x)) pow n = if EVEN n then &(x EXP n) else --(&(x EXP n)))`,
    REWRITE_TAC[INT_OF_NUM_POW; INT_POW_NEG]) in
  let tth = Miz3_inline.prove
   (`((if T then x:int else y) = x) /\ ((if F then x:int else y) = y)`,
    ("@binding:Examples/cooper.ml:651:12:__miz3_local_26922:0", {miz|parameter x y be int;
(if true then x else y) = x /\ (if false then x else y) = y by REWRITE_TAC [];
|miz})) in
  let neg_tm = `(--)` in
  (GEN_REWRITE_CONV I [pth1] THENC RAND_CONV NUM_EXP_CONV) ORELSEC
  (GEN_REWRITE_CONV I [pth2] THENC
   RATOR_CONV(RATOR_CONV(RAND_CONV NUM_EVEN_CONV)) THENC
   GEN_REWRITE_CONV I [tth] THENC
   (fun tm -> if rator tm = neg_tm then RAND_CONV(RAND_CONV NUM_EXP_CONV) tm
              else RAND_CONV NUM_EXP_CONV  tm));;

(* ------------------------------------------------------------------------- *)
(* Handy utility functions for int arithmetic terms.                         *)
(* ------------------------------------------------------------------------- *)

let dest_add = dest_binop `(+)`;;
let dest_mul = dest_binop `(*)`;;
let dest_pow = dest_binop `(pow)`;;
let dest_sub = dest_binop `(-)`;;

let is_add = is_binop `(+)`;;
let is_mul = is_binop `(*)`;;
let is_pow = is_binop `(pow)`;;
let is_sub = is_binop `(-)`;;

(* ------------------------------------------------------------------------- *)
(* Instantiate the normalizer.                                               *)
(* ------------------------------------------------------------------------- *)

let POLYNOMIAL_NORMALIZERS =
  let sth = Miz3_inline.prove
   (`(!x y z. x + (y + z) = (x + y) + z) /\
     (!x y. x + y = y + x) /\
     (!x. &0 + x = x) /\
     (!x y z. x * (y * z) = (x * y) * z) /\
     (!x y. x * y = y * x) /\
     (!x. &1 * x = x) /\
     (!x. &0 * x = &0) /\
     (!x y z. x * (y + z) = x * y + x * z) /\
     (!x. x pow 0 = &1) /\
     (!x n. x pow (SUC n) = x * x pow n)`,
    ("@binding:Examples/cooper.ml:681:12:__miz3_local_28153:0", {miz|(forall x y z. x + y + z = (x + y) + z) /\
(forall x y. x + y = y + x) /\
(forall x. &0 + x = x) /\
(forall x y z. x * y * z = (x * y) * z) /\
(forall x y. x * y = y * x) /\
(forall x. &1 * x = x) /\
(forall x. &0 * x = &0) /\
(forall x y z. x * (y + z) = x * y + x * z) /\
(forall x. x pow 0 = &1) /\
(forall x n. x pow SUC n = x * x pow n) by (REWRITE_TAC [INT_POW] THEN INT_ARITH_TAC);
|miz}))
  and rth = Miz3_inline.prove
   (`(!x. --x = --(&1) * x) /\
     (!x y. x - y = x + --(&1) * y)`,
    ("@binding:Examples/cooper.ml:693:12:__miz3_local_28556:0", {miz|(forall x. --x = -- &1 * x) /\ (forall x y. x - y = x + -- &1 * y) by INT_ARITH_TAC;
|miz}))
  and is_semiring_constant = is_int_const
  and SEMIRING_ADD_CONV = INT_ADD_CONV
  and SEMIRING_MUL_CONV = INT_MUL_CONV
  and SEMIRING_POW_CONV = INT_POW_CONV in
  let NORMALIZERS =
   SEMIRING_NORMALIZERS_CONV sth rth
    (is_semiring_constant,
     SEMIRING_ADD_CONV,SEMIRING_MUL_CONV,SEMIRING_POW_CONV) in
  fun vars -> NORMALIZERS(earlier vars);;

let POLYNOMIAL_NEG_CONV vars =
  let cnv,_,_,_,_,_ = POLYNOMIAL_NORMALIZERS vars in cnv;;

let POLYNOMIAL_ADD_CONV vars =
  let _,cnv,_,_,_,_ = POLYNOMIAL_NORMALIZERS vars in cnv;;

let POLYNOMIAL_SUB_CONV vars =
  let _,_,cnv,_,_,_ = POLYNOMIAL_NORMALIZERS vars in cnv;;

let POLYNOMIAL_MUL_CONV vars =
  let _,_,_,cnv,_,_ = POLYNOMIAL_NORMALIZERS vars in cnv;;

let POLYNOMIAL_POW_CONV vars =
  let _,_,_,_,cnv,_ = POLYNOMIAL_NORMALIZERS vars in cnv;;

let POLYNOMIAL_CONV vars =
  let _,_,_,_,_,cnv = POLYNOMIAL_NORMALIZERS vars in cnv;;

(* ------------------------------------------------------------------------- *)
(* Slight variants of these functions for procedure below.                   *)
(* ------------------------------------------------------------------------- *)

let LINEAR_CMUL =
  let mul_tm = `(*)` in
  fun vars n tm ->
    POLYNOMIAL_MUL_CONV vars (mk_comb(mk_comb(mul_tm,mk_int_const n),tm));;

(* ------------------------------------------------------------------------- *)
(* Linearize a formula, dealing with non-strict inequalities.                *)
(* ------------------------------------------------------------------------- *)

let LINEARIZE_CONV =
  let rew_conv = GEN_REWRITE_CONV I
    [CONJ (REFL `c divides e`)
          (INT_ARITH
              `(s < t <=> &0 < t - s) /\
               (~(s < t) <=> &0 < (s + &1) - t) /\
               (s > t <=> &0 < s - t) /\
               (~(s > t) <=> &0 < (t + &1) - s) /\
               (s <= t <=> &0 < (t + &1) - s) /\
               (~(s <= t) <=> &0 < s - t) /\
               (s >= t <=> &0 < (s + &1) - t) /\
               (~(s >= t) <=> &0 < t - s) /\
               ((s = t) <=> (&0 = s - t))`)]
  and true_tm = `T` and false_tm = `F` in
  let rec conv vars tm =
    try (rew_conv THENC RAND_CONV(POLYNOMIAL_CONV vars)) tm with Failure _ ->
    if is_exists tm || is_forall tm then
      let x = bndvar(rand tm) in BINDER_CONV (conv (x::vars)) tm
    else if is_neg tm then
      RAND_CONV (conv vars) tm
    else if is_conj tm || is_disj tm || is_imp tm || is_iff tm then
      BINOP_CONV (conv vars) tm
    else if tm = true_tm || tm = false_tm then REFL tm
    else failwith "LINEARIZE_CONV: Unexpected term type" in
  conv;;

(* ------------------------------------------------------------------------- *)
(* Get the coefficient of x, assumed to be first term, if there at all.      *)
(* ------------------------------------------------------------------------- *)

let coefficient x tm =
  try let l,r = dest_add tm in
      if l = x then num 1 else
      let c,y = dest_mul l in
      if y = x then dest_int_const c else num 0
  with Failure _ -> try
      let c,y = dest_mul tm in
      if y = x then dest_int_const c else num 0
  with Failure _ -> num 1;;

(* ------------------------------------------------------------------------- *)
(* Find (always positive) LCM of all the multiples of x in formula tm.       *)
(* ------------------------------------------------------------------------- *)

let lcm_num x y = abs_num((x */ y) // gcd_num x y);;

let rec formlcm x tm =
  if is_neg tm then formlcm x (rand tm)
  else if is_conj tm || is_disj tm || is_imp tm || is_iff tm then
     lcm_num (formlcm x (lhand tm)) (formlcm x (rand tm))
  else if is_forall tm || is_exists tm then
     formlcm x (body(rand tm))
  else if not(mem x (frees tm)) then num 1
  else let c = coefficient x (rand tm) in
       if c =/ num 0 then num 1 else c;;

(* ------------------------------------------------------------------------- *)
(* Switch from "x [+ ...]" to "&1 * x [+ ...]" to suit later proforma.       *)
(* ------------------------------------------------------------------------- *)

let MULTIPLY_1_CONV =
  let conv_0 = REWR_CONV(INT_ARITH `x = &1 * x`)
  and conv_1 = REWR_CONV(INT_ARITH `x + a = &1 * x + a`) in
  fun vars tm ->
    let x = hd vars in
    if tm = x then conv_0 tm
    else if is_add tm && lhand tm = x then conv_1 tm
    else REFL tm;;

(* ------------------------------------------------------------------------- *)
(* Adjust all coefficients of x (head variable) to match l in formula tm.    *)
(* ------------------------------------------------------------------------- *)

let ADJUSTCOEFF_CONV =
  let op_eq = `(=):int->int->bool`
  and op_lt = `(<):int->int->bool`
  and op_gt = `(>):int->int->bool`
  and op_divides = `(divides):int->int->bool`
  and c_tm = `c:int`
  and d_tm = `d:int`
  and e_tm = `e:int` in
  let pth_divides = Miz3_inline.prove
   (`~(d = &0) ==> (c divides e <=> (d * c) divides (d * e))`,
    ("@binding:Examples/cooper.ml:819:20:__miz3_local_33459:0", {miz|parameter c d e be int;
~(d = &0) ==> (c divides e <=> d * c divides d * e) by SIMP_TAC [divides; GSYM INT_MUL_ASSOC; INT_EQ_MUL_LCANCEL];
|miz}))
  and pth_eq = Miz3_inline.prove
   (`~(d = &0) ==> ((&0 = e) <=> (&0 = d * e))`,
    ("@binding:Examples/cooper.ml:822:15:__miz3_local_33606:0", {miz|parameter d e be int;
~(d = &0) ==> (&0 = e <=> &0 = d * e)
proof
  assume ~(d = &0) [hyp];
qed by (CONV_TAC (BINOP_CONV SYM_CONV) THEN ASM_REWRITE_TAC [INT_ENTIRE]), hyp;
|miz}))
  and pth_lt_pos = Miz3_inline.prove
   (`&0 < d ==> (&0 < e <=> &0 < d * e)`,
    ("@binding:Examples/cooper.ml:826:19:__miz3_local_33767:0", {miz|parameter d e be int;
&0 < d ==> (&0 < e <=> &0 < d * e)
proof
  assume &0 < d [hyp];
  &0 < e <=> d * &0 < d * e [first] by ASM_SIMP_TAC [INT_LT_LMUL_EQ], hyp;
  d * &0 < d * e <=> &0 < d * e [second] by REWRITE_TAC [INT_MUL_RZERO];
qed by SUBGOAL_THEN `&0 < e <=> d * &0 < d * e` SUBST1_TAC, hyp, first, second;
|miz}))
  and pth_gt_pos = Miz3_inline.prove
   (`&0 < d ==> (&0 > e <=> &0 > d * e)`,
    ("@binding:Examples/cooper.ml:830:19:__miz3_local_33976:0", {miz|parameter d e be int;
&0 < d ==> (&0 > e <=> &0 > d * e)
proof
  assume &0 < d [hyp];
  e < &0 <=> d * e < d * &0 [first] by ASM_SIMP_TAC [INT_LT_LMUL_EQ], hyp;
  d * e < d * &0 <=> d * e < &0 [second] by REWRITE_TAC [INT_MUL_RZERO];
  e < &0 <=> d * e < &0 [sufficient] by SUBGOAL_THEN `e < &0 <=> d * e < d * &0` SUBST1_TAC, hyp, first, second;
qed by REWRITE_TAC [INT_GT], sufficient;
|miz}))
  and true_tm = `T` and false_tm = `F` in
  let pth_lt_neg = Miz3_inline.prove
   (`d < &0 ==> (&0 < e <=> &0 > d * e)`,
    ("@binding:Examples/cooper.ml:836:19:__miz3_local_34256:0", {miz|parameter d e be int;
d < &0 ==> (&0 < e <=> &0 > d * e) by exec_tactic "let pth_lt_pos =\n  Miz3_import_facts.get\n    \"@binding:Examples/cooper.ml:826:19:__miz3_local_33767:0\" in\nREWRITE_TAC\n  [INT_ARITH (parse_term \"&0 > d * e <=> &0 < --d * e\");\n  INT_ARITH (parse_term \"d < &0 <=> &0 < --d\");\n  pth_lt_pos]";
|miz}))
  and pth_gt_neg = Miz3_inline.prove
   (`d < &0 ==> (&0 > e <=> &0 < d * e)`,
    ("@binding:Examples/cooper.ml:840:19:__miz3_local_34442:0", {miz|parameter d e be int;
d < &0 ==> (&0 > e <=> &0 < d * e) by exec_tactic "let pth_gt_pos =\n  Miz3_import_facts.get\n    \"@binding:Examples/cooper.ml:830:19:__miz3_local_33976:0\" in\nREWRITE_TAC\n  [INT_ARITH (parse_term \"&0 < d * e <=> &0 > --d * e\");\n  INT_ARITH (parse_term \"d < &0 <=> &0 < --d\");\n  pth_gt_pos]";
|miz})) in
  let rec ADJUSTCOEFF_CONV vars l tm =
    if tm = true_tm || tm = false_tm then REFL tm
    else if is_exists tm || is_forall tm then
      BINDER_CONV (ADJUSTCOEFF_CONV vars l) tm
    else if is_neg tm then
      RAND_CONV (ADJUSTCOEFF_CONV vars l) tm
    else if is_conj tm || is_disj tm || is_imp tm || is_iff tm then
      BINOP_CONV (ADJUSTCOEFF_CONV vars l) tm
    else
      let lop,t = dest_comb tm in
      let op,z = dest_comb lop in
      let c = coefficient (hd vars) t in
      if c =/ num 0 then REFL tm else
      let th1 =
        if c =/ l then REFL tm else
        let m = l // c in
        let th0 = if op = op_eq then pth_eq
                  else if op = op_divides then pth_divides
                  else if op = op_lt then
                    if m >/ num 0 then pth_lt_pos else pth_lt_neg
                  else if op = op_gt then
                    if m >/ num 0 then pth_gt_pos else pth_gt_neg
                  else failwith "ADJUSTCOEFF_CONV: unknown predicate" in
        let th1 = INST [mk_int_const m,d_tm; z,c_tm; t,e_tm] th0 in
        let tm1 = lhand(concl th1) in
        let th2 = if is_neg tm1 then EQF_ELIM(INT_EQ_CONV(rand tm1))
                  else EQT_ELIM(INT_LT_CONV tm1) in
        let th3 = MP th1 th2 in
        if op = op_divides then
          let th3 = MP th1 th2 in
          let tm2 = rand(concl th3) in
          let l,r = dest_comb tm2 in
          let th4 = AP_TERM (rator l) (INT_MUL_CONV (rand l)) in
          let th5 = AP_THM th4 r in
          let tm3 = rator(rand(concl th5)) in
          let th6 = TRANS th5 (AP_TERM tm3 (LINEAR_CMUL vars m t)) in
          TRANS th3 th6
        else
          let tm2 = rator(rand(concl th3)) in
          TRANS th3 (AP_TERM tm2 (LINEAR_CMUL vars m t)) in
      if l =/ num 1 then
        CONV_RULE(funpow 2 RAND_CONV (MULTIPLY_1_CONV vars)) th1
      else th1 in
  ADJUSTCOEFF_CONV;;

(* ------------------------------------------------------------------------- *)
(* Now normalize all the x terms to have same coefficient and eliminate it.  *)
(* ------------------------------------------------------------------------- *)

let NORMALIZE_COEFF_CONV =
  let c_tm = `c:int`
  and pth = Miz3_inline.prove
   (`(?x. P(c * x)) <=> (?x. c divides x /\ P x)`,
    ("@binding:Examples/cooper.ml:895:12:__miz3_local_36798:0", {miz|parameter c be int;
parameter P be int->bool;
(exists x. P (c * x)) <=> (exists x. c divides x /\ P x) by REWRITE_TAC [GSYM EXISTS_MULTIPLE_THM];
|miz})) in
  let NORMALIZE_COEFF_CONV vars tm =
    let x,bod = dest_exists tm in
    let l = formlcm x tm in
    let th1 = ADJUSTCOEFF_CONV (x::vars) l tm in
    let th2 = if l =/ num 1 then EXISTS_MULTIPLE_THM_1
              else INST [mk_int_const l,c_tm] pth in
    TRANS th1 (REWR_CONV th2 (rand(concl th1))) in
  NORMALIZE_COEFF_CONV;;

(* ------------------------------------------------------------------------- *)
(* Convert to shadow syntax.                                                 *)
(* ------------------------------------------------------------------------- *)

let SHADOW_CONV =
  let pth_trivial = Miz3_inline.prove
   (`P = interp x (Nox P)`,
    ("@binding:Examples/cooper.ml:912:20:__miz3_local_37513:0", {miz|parameter x be int;
parameter P be bool;
P <=> interp x (Nox P) by REWRITE_TAC [interp];
|miz}))
  and pth_composite = Miz3_inline.prove
   (`(interp x p /\ interp x q <=> interp x (And p q)) /\
     (interp x p \/ interp x q <=> interp x (Or p q))`,
    ("@binding:Examples/cooper.ml:915:22:__miz3_local_37594:0", {miz|parameter x be int;
parameter p q be cform;
(interp x p /\ interp x q <=> interp x (And p q)) /\
(interp x p \/ interp x q <=> interp x (Or p q)) by REWRITE_TAC [interp];
|miz}))
  and pth_literal_nontrivial = Miz3_inline.prove
   (`(&0 > x + e <=> interp x (Lt e)) /\
     (&0 < x + e <=> interp x (Gt e)) /\
     ((&0 = x + e) <=> interp x (Eq e)) /\
     (~(&0 = x + e) <=> interp x (Ne e)) /\
     (c divides (x + e) <=> interp x (Divides c e)) /\
     (~(c divides (x + e)) <=> interp x (Ndivides c e))`,
    ("@binding:Examples/cooper.ml:919:31:__miz3_local_37770:0", {miz|parameter x c e be int;
(&0 > x + e <=> interp x (Lt e)) /\
(&0 < x + e <=> interp x (Gt e)) /\
(&0 = x + e <=> interp x (Eq e)) /\
(~(&0 = x + e) <=> interp x (Ne e)) /\
(c divides x + e <=> interp x (Divides c e)) /\
(~(c divides x + e) <=> interp x (Ndivides c e))
proof
  (&0 > x + e <=> x + e < &0) /\
  (&0 < x + e <=> x + e > &0) /\
  (&0 = x + e <=> x + e = &0) /\
  (~(&0 = x + e) <=> ~(x + e = &0)) [sufficient] by INT_ARITH_TAC;
qed by REWRITE_TAC [interp; INT_ADD_RID], sufficient;
|miz}))
  and  pth_literal_trivial = Miz3_inline.prove
   (`(&0 > x <=> interp x (Lt(&0))) /\
     (&0 < x <=> interp x (Gt(&0))) /\
     ((&0 = x) <=> interp x (Eq(&0))) /\
     (~(&0 = x) <=> interp x (Ne(&0))) /\
     (c divides x <=> interp x (Divides c (&0))) /\
     (~(c divides x) <=> interp x (Ndivides c (&0)))`,
    ("@binding:Examples/cooper.ml:927:29:__miz3_local_38144:0", {miz|parameter x c be int;
(&0 > x <=> interp x (Lt (&0))) /\
(&0 < x <=> interp x (Gt (&0))) /\
(&0 = x <=> interp x (Eq (&0))) /\
(~(&0 = x) <=> interp x (Ne (&0))) /\
(c divides x <=> interp x (Divides c (&0))) /\
(~(c divides x) <=> interp x (Ndivides c (&0)))
proof
  (&0 > x <=> x < &0) /\
  (&0 < x <=> x > &0) /\
  (&0 = x <=> x = &0) /\
  (~(&0 = x) <=> ~(x = &0)) [sufficient] by INT_ARITH_TAC;
qed by REWRITE_TAC [interp; INT_ADD_RID], sufficient;
|miz})) in
  let rewr_composite = GEN_REWRITE_CONV I [pth_composite]
  and rewr_literal = GEN_REWRITE_CONV I [pth_literal_nontrivial] ORELSEC
                     GEN_REWRITE_CONV I [pth_literal_trivial]
  and x_tm = `x:int` and p_tm = `P:bool` in
  let rec SHADOW_CONV x tm =
    if not (mem x (frees tm)) then
       INST [tm,p_tm; x,x_tm] pth_trivial
    else if is_conj tm || is_disj tm then
      let l,r = try dest_conj tm with Failure _ -> dest_disj tm in
      let thl = SHADOW_CONV x l and thr = SHADOW_CONV x r in
      let th1 = MK_COMB(AP_TERM (rator(rator tm)) thl,thr) in
      TRANS th1 (rewr_composite(rand(concl th1)))
    else rewr_literal tm in
  fun tm ->
    let x,bod = dest_exists tm in
    MK_EXISTS x (SHADOW_CONV x bod);;

(* ------------------------------------------------------------------------- *)
(* Get the LCM of the dividing things.                                       *)
(* ------------------------------------------------------------------------- *)

let dplcm =
  let divides_tm = `Divides`
  and ndivides_tm = `Ndivides`
  and and_tm = `And`
  and or_tm = `Or` in
  let rec dplcm tm =
    let hop,args = strip_comb tm in
    if hop = divides_tm || hop = ndivides_tm then dest_int_const (hd args)
    else if hop = and_tm || hop = or_tm
    then end_itlist lcm_num (map dplcm args)
    else num 1 in
  dplcm;;

(* ------------------------------------------------------------------------- *)
(* Conversion for true formulas "(--) &m divides (--) &n".                   *)
(* ------------------------------------------------------------------------- *)

let PROVE_DIVIDES_CONV_POS =
  let pth = Miz3_inline.prove
   (`(p * m = n) ==> &p divides &n`,
    ("@binding:Examples/cooper.ml:974:12:__miz3_local_40100:0", {miz|parameter m p n be num;
p * m = n ==> &p divides &n
proof
  exists x. &(p * m) = &p * x [sufficient2]
  proof
    take &m;
  qed by REWRITE_TAC [INT_OF_NUM_MUL];
  &p divides &(p * m) [sufficient] by REWRITE_TAC [divides], sufficient2;
qed by DISCH_THEN ((o) SUBST1_TAC SYM), sufficient;
|miz}))
  and m_tm = `m:num` and n_tm = `n:num` and p_tm = `p:num` in
  fun tm ->
    let n = rand(rand tm)
    and p = rand(lhand tm) in
    let m = mk_numeral(dest_numeral n // dest_numeral p) in
    let th1 = INST [m,m_tm; n,n_tm; p,p_tm] pth in
    EQT_INTRO(MP th1 (NUM_MULT_CONV (lhand(lhand(concl th1)))));;

let PROVE_DIVIDES_CONV =
  GEN_REWRITE_CONV REPEATC [DIVIDES_LNEG; DIVIDES_RNEG] THENC
  PROVE_DIVIDES_CONV_POS;;

(* ------------------------------------------------------------------------- *)
(* General version that works for positive and negative.                     *)
(* ------------------------------------------------------------------------- *)

let INT_DIVIDES_NUM = Miz3_inline.prove
 (`&p divides &n <=> ?m. (n = p * m)`,
  ("@binding:Examples/cooper.ml:995:4:INT_DIVIDES_NUM:0", {miz|parameter n p be num;
&p divides &n <=> (exists m. n = p * m)
proof
  (exists x. &n = &p * x) ==> (exists m. n = p * m) [forward]
  proof
    now [sufficient2]
      let x be int;
      thus &n = &p * x ==> (exists m. n = p * m)
      proof
        now [first]
          let q be num;
          thus &n = &p * &q ==> (exists m. n = p * m)
          proof
            &n = &p * &q ==> (exists m. n = p * m) [sufficient4] by (REWRITE_TAC [INT_OF_NUM_MUL; INT_OF_NUM_EQ] THEN MESON_TAC []);
            abs (&n) = abs (&p * &q) ==> (exists m. n = p * m) [sufficient3] by REWRITE_TAC [INT_ABS_MUL; INT_ABS_NUM; INT_ABS_NEG], sufficient4;
          qed by DISCH_THEN ((o) MP_TAC (AP_TERM `abs:int->int`)), sufficient3;
        end;
        now [second]
          let q be num;
          thus &n = &p * -- &q ==> (exists m. n = p * m)
          proof
            &n = &p * &q ==> (exists m. n = p * m) [sufficient6] by (REWRITE_TAC [INT_OF_NUM_MUL; INT_OF_NUM_EQ] THEN MESON_TAC []);
            abs (&n) = abs (&p * -- &q) ==> (exists m. n = p * m) [sufficient5] by REWRITE_TAC [INT_ABS_MUL; INT_ABS_NUM; INT_ABS_NEG], sufficient6;
          qed by DISCH_THEN ((o) MP_TAC (AP_TERM `abs:int->int`)), sufficient5;
        end;
      qed by DISJ_CASES_THEN (X_CHOOSE_THEN `q:num` SUBST1_TAC)
        (SPEC `x:int` INT_IMAGE), first, second;
    end;
  qed by DISCH_THEN (X_CHOOSE_THEN `x:int` MP_TAC), sufficient2;
  (exists m. n = p * m) ==> (exists x. &n = &p * x) [backward] by MESON_TAC [INT_OF_NUM_MUL];
  (exists x. &n = &p * x) <=> (exists m. n = p * m) [sufficient] by EQ_TAC, forward, backward;
qed by REWRITE_TAC [divides], sufficient;
|miz}));;

let INT_DIVIDES_POS_CONV =
  let pth = Miz3_inline.prove
   (`(&p divides &n) <=> (p = 0) /\ (n = 0) \/ ~(p = 0) /\ (n MOD p = 0)`,
    ("@binding:Examples/cooper.ml:1007:12:__miz3_local_41428:0", {miz|parameter n p be num;
&p divides &n <=> p = 0 /\ n = 0 \/ ~(p = 0) /\ n MOD p = 0 by thenl_
  (then_
     (then_
        (then_ (REWRITE_TAC [INT_DIVIDES_NUM])
           (ASM_CASES_TAC `p = 0`))
        (ASM_REWRITE_TAC [MULT_CLAUSES])) EQ_TAC)
  [ASM_MESON_TAC [MOD_MULT];
  then_
    (then_
       (then_ DISCH_TAC
          (FIRST_ASSUM
             ((o) ((o) MP_TAC (SPEC `n:num`))
                (MATCH_MP DIVISION)))) (ASM_REWRITE_TAC [ADD_CLAUSES]))
    (MESON_TAC [MULT_SYM])];
|miz})) in
  GEN_REWRITE_CONV I [pth] THENC NUM_REDUCE_CONV;;

let INT_DIVIDES_CONV =
  GEN_REWRITE_CONV REPEATC [DIVIDES_LNEG; DIVIDES_RNEG] THENC
  INT_DIVIDES_POS_CONV;;

(* ------------------------------------------------------------------------- *)
(* Conversion for "alldivide d p" (which should be true!)                    *)
(* ------------------------------------------------------------------------- *)

let ALLDIVIDE_CONV =
  let pth_atom = Miz3_inline.prove
   (`(alldivide d (Lt e) <=> T) /\
     (alldivide d (Gt e) <=> T) /\
     (alldivide d (Eq e) <=> T) /\
     (alldivide d (Ne e) <=> T) /\
     (alldivide d (Nox P) <=> T)`,
    ("@binding:Examples/cooper.ml:1026:17:__miz3_local_42251:0", {miz|parameter e d be int;
parameter P be bool;
(alldivide d (Lt e) <=> true) /\
(alldivide d (Gt e) <=> true) /\
(alldivide d (Eq e) <=> true) /\
(alldivide d (Ne e) <=> true) /\
(alldivide d (Nox P) <=> true) by REWRITE_TAC [alldivide];
|miz}))
  and pth_div = Miz3_inline.prove
    (`(alldivide d (Divides c e) <=> c divides d) /\
      (alldivide d (Ndivides c e) <=> c divides d)`,
     ("@binding:Examples/cooper.ml:1033:16:__miz3_local_42476:0", {miz|parameter e c d be int;
(alldivide d (Divides c e) <=> c divides d) /\
(alldivide d (Ndivides c e) <=> c divides d) by REWRITE_TAC [alldivide];
|miz}))
  and pth_comp = Miz3_inline.prove
   (`(alldivide d (And p q) <=> alldivide d p /\ alldivide d q) /\
     (alldivide d (Or p q) <=> alldivide d p /\ alldivide d q)`,
    ("@binding:Examples/cooper.ml:1037:17:__miz3_local_42634:0", {miz|parameter p q be cform;
parameter d be int;
(alldivide d (And p q) <=> alldivide d p /\ alldivide d q) /\
(alldivide d (Or p q) <=> alldivide d p /\ alldivide d q) by REWRITE_TAC [alldivide];
|miz}))
  and pth_taut = TAUT `(T /\ T <=> T)` in
  let basnet =
    itlist (fun th -> enter [] (lhand(concl th),REWR_CONV th))
           (CONJUNCTS pth_atom)
           (itlist (fun th -> enter [] (lhand(concl th),
                                        REWR_CONV th THENC PROVE_DIVIDES_CONV))
                   (CONJUNCTS pth_div) empty_net)
  and comp_rewr = GEN_REWRITE_CONV I [pth_comp] in
  let rec alldivide_conv tm =
    try tryfind (fun f -> f tm) (lookup tm basnet) with Failure _ ->
    let th = (comp_rewr THENC BINOP_CONV alldivide_conv) tm in
    TRANS th pth_taut in
  alldivide_conv;;

(* ------------------------------------------------------------------------- *)
(* Conversion for "?b. b IN bset p /\ P b";;                                 *)
(* ------------------------------------------------------------------------- *)

let EXISTS_IN_BSET_CONV =
  let pth_false = Miz3_inline.prove
   (`((?b. b IN bset (Lt e) /\ P b) <=> F) /\
     ((?b. b IN bset (Divides c e) /\ P b) <=> F) /\
     ((?b. b IN bset (Ndivides c e) /\ P b) <=> F) /\
     ((?b. b IN bset(Nox Q) /\ P b) <=> F)`,
    ("@binding:Examples/cooper.ml:1060:18:__miz3_local_43682:0", {miz|parameter c e be int;
parameter Q be bool;
parameter P be int->bool;
((exists b. b IN bset (Lt e) /\ P b) <=> false) /\
((exists b. b IN bset (Divides c e) /\ P b) <=> false) /\
((exists b. b IN bset (Ndivides c e) /\ P b) <=> false) /\
((exists b. b IN bset (Nox Q) /\ P b) <=> false) by REWRITE_TAC [bset; NOT_IN_EMPTY];
|miz}))
  and pth_neg = Miz3_inline.prove
   (`((?b. b IN bset (Gt e) /\ P b) <=> P(--e)) /\
     ((?b. b IN bset (Ne e) /\ P b) <=> P(--e))`,
    ("@binding:Examples/cooper.ml:1066:16:__miz3_local_43939:0", {miz|parameter P be int->bool;
parameter e be int;
((exists b. b IN bset (Gt e) /\ P b) <=> P (--e)) /\
((exists b. b IN bset (Ne e) /\ P b) <=> P (--e)) by REWRITE_TAC [bset; IN_SING; INT_MUL_LID; UNWIND_THM2];
|miz}))
  and pth_add = Miz3_inline.prove
   (`(?b. b IN bset (Eq e) /\ P b) <=> P(--(e + &1))`,
    ("@binding:Examples/cooper.ml:1070:16:__miz3_local_44120:0", {miz|parameter P be int->bool;
parameter e be int;
(exists b. b IN bset (Eq e) /\ P b) <=> P (--(e + &1)) by REWRITE_TAC [bset; IN_SING; INT_MUL_LID; UNWIND_THM2];
|miz}))
  and pth_comp = Miz3_inline.prove
   (`((?b. b IN bset (And p q) /\ P b) <=>
              (?b. b IN bset p /\ P b) \/
              (?b. b IN bset q /\ P b)) /\
     ((?b. b IN bset (Or p q) /\ P b) <=>
              (?b. b IN bset p /\ P b) \/
                   (?b. b IN bset q /\ P b))`,
    ("@binding:Examples/cooper.ml:1073:17:__miz3_local_44256:0", {miz|parameter p q be cform;
parameter P be int->bool;
((exists b. b IN bset (And p q) /\ P b) <=>
 (exists b. b IN bset p /\ P b) \/ (exists b. b IN bset q /\ P b)) /\
((exists b. b IN bset (Or p q) /\ P b) <=>
 (exists b. b IN bset p /\ P b) \/ (exists b. b IN bset q /\ P b)) by (REWRITE_TAC [bset; IN_UNION] THEN MESON_TAC []);
|miz}))
  and taut = TAUT `(F \/ P <=> P) /\ (P \/ F <=> P)` in
  let conv_neg vars =
    LAND_CONV(LAND_CONV(POLYNOMIAL_NEG_CONV vars))
  and conv_add vars =
    LAND_CONV(LAND_CONV(RAND_CONV(POLYNOMIAL_ADD_CONV vars) THENC
                        POLYNOMIAL_NEG_CONV vars))
  and conv_comp = GEN_REWRITE_CONV I [pth_comp] in
  let net1 =
    itlist (fun th -> enter [] (lhand(concl th),K (REWR_CONV th)))
           (CONJUNCTS pth_false) empty_net in
  let net2 =
    itlist (fun th -> enter [] (lhand(concl th),
        let cnv = K (REWR_CONV th) in fun v -> cnv v THENC conv_neg v))
           (CONJUNCTS pth_neg) net1 in
  let basnet =
    enter [] (lhand(concl pth_add),
        let cnv = K (REWR_CONV pth_add) in fun v -> cnv v THENC conv_add v)
            net2 in
  let rec baseconv vars tm =
    try tryfind (fun f -> f vars tm) (lookup tm basnet) with Failure _ ->
    (conv_comp THENC BINOP_CONV (baseconv vars)) tm in
  let finconv =
    GEN_REWRITE_CONV DEPTH_CONV [taut] THENC
    PURE_REWRITE_CONV [DISJ_ACI] in
  fun vars tm -> (baseconv vars THENC finconv) tm;;

(* ------------------------------------------------------------------------- *)
(* Naive conversion for "minusinf p".                                        *)
(* ------------------------------------------------------------------------- *)

let MINUSINF_CONV = GEN_REWRITE_CONV TOP_SWEEP_CONV [minusinf];;

(* ------------------------------------------------------------------------- *)
(* Conversion for "interp s p" where s is a canonical linear form.           *)
(* ------------------------------------------------------------------------- *)

let INTERP_CONV =
  let pth_trivial = Miz3_inline.prove
   (`interp x (Nox P) <=> P`,
    ("@binding:Examples/cooper.ml:1118:20:__miz3_local_46230:0", {miz|parameter x be int;
parameter P be bool;
interp x (Nox P) <=> P by REWRITE_TAC [interp];
|miz}))
  and pth_comp = Miz3_inline.prove
   (`(interp x (And p q) <=> interp x p /\ interp x q) /\
     (interp x (Or p q) <=> interp x p \/ interp x q)`,
    ("@binding:Examples/cooper.ml:1121:17:__miz3_local_46308:0", {miz|parameter p q be cform;
parameter x be int;
(interp x (And p q) <=> interp x p /\ interp x q) /\
(interp x (Or p q) <=> interp x p \/ interp x q) by REWRITE_TAC [interp];
|miz}))
  and pth_pos,pth_neg = (CONJ_PAIR o prove)
   (`((interp x (Lt e)         <=> &0 > x + e) /\
      (interp x (Gt e)         <=> &0 < x + e) /\
      (interp x (Eq e)         <=> (&0 = x + e)) /\
      (interp x (Divides c e)  <=> c divides (x + e))) /\
     ((interp x (Ne e)         <=> ~(&0 = x + e)) /\
      (interp x (Ndivides c e) <=> ~(c divides (x + e))))`,
    REWRITE_TAC[interp] THEN INT_ARITH_TAC) in
  let conv_pos vars = RAND_CONV(POLYNOMIAL_ADD_CONV vars)
  and conv_neg vars = RAND_CONV(RAND_CONV(POLYNOMIAL_ADD_CONV vars))
  and conv_comp = GEN_REWRITE_CONV I [pth_comp] in
  let net1 =
    itlist (fun th -> enter [] (lhand(concl th),K (REWR_CONV th)))
           (CONJUNCTS pth_trivial) empty_net in
  let net2 =
    itlist (fun th -> enter [] (lhand(concl th),
        let cnv = K (REWR_CONV th) in fun v -> cnv v THENC conv_pos v))
           (CONJUNCTS pth_pos) net1 in
  let basnet =
    itlist (fun th -> enter [] (lhand(concl th),
        let cnv = K (REWR_CONV th) in fun v -> cnv v THENC conv_neg v))
           (CONJUNCTS pth_neg) net2 in
  let rec baseconv vars tm =
    try tryfind (fun f -> f vars tm) (lookup tm basnet) with Failure _ ->
    (conv_comp THENC BINOP_CONV (baseconv vars)) tm in
  baseconv;;

(* ------------------------------------------------------------------------- *)
(* Expand `?j. &1 <= j /\ j <= &[n] /\ P[j]` cases.                          *)
(* ------------------------------------------------------------------------- *)

let EXPAND_INT_CASES_CONV =
  let pth_base = Miz3_inline.prove
   (`(?j. n <= j /\ j <= n /\ P(j)) <=> P(n)`,
    ("@binding:Examples/cooper.ml:1157:17:__miz3_local_47979:0", {miz|parameter P be int->bool;
parameter n be int;
(exists j. n <= j /\ j <= n /\ P j) <=> P n by MESON_TAC [INT_LE_ANTISYM];
|miz}))
  and pth_step = Miz3_inline.prove
   (`(?j. &1 <= j /\ j <= &(SUC n) /\ P(j)) <=>
     (?j. &1 <= j /\ j <= &n /\ P(j)) \/ P(&(SUC n))`,
    ("@binding:Examples/cooper.ml:1160:17:__miz3_local_48080:0", {miz|parameter P be int->bool;
parameter n be num;
(exists j. &1 <= j /\ j <= &(SUC n) /\ P j) <=>
(exists j. &1 <= j /\ j <= &n /\ P j) \/ P (&(SUC n))
proof
  (exists j. &1 <= j /\ (j = &n + &1 \/ j < &n + &1) /\ P j) <=>
  (exists j. &1 <= j /\ j <= &n /\ P j) \/ P (&n + &1) [sufficient2] by (REWRITE_TAC [INT_LT_DISCRETE; INT_LE_RADD] THEN MESON_TAC
    [INT_ARITH `&0 <= x ==> &1 <= x + &1`; INT_POS; INT_LE_REFL]);
  (exists j. &1 <= j /\ j <= &n + &1 /\ P j) <=>
  (exists j. &1 <= j /\ j <= &n /\ P j) \/ P (&n + &1) [sufficient] by REWRITE_TAC
    [INT_ARITH `x <= y + &1 <=> (x = y + &1) \/ x < y + &1`], sufficient2;
qed by REWRITE_TAC [GSYM INT_OF_NUM_SUC], sufficient;
|miz})) in
  let base_conv = REWR_CONV pth_base
  and step_conv =
   BINDER_CONV(RAND_CONV(LAND_CONV(funpow 2 RAND_CONV num_CONV))) THENC
   REWR_CONV pth_step THENC
   RAND_CONV(ONCE_DEPTH_CONV NUM_SUC_CONV) in
  let rec conv tm =
    try base_conv tm with Failure _ ->
    (step_conv THENC LAND_CONV conv) tm in
  conv;;

(* ------------------------------------------------------------------------- *)
(* Canonicalize "t + c" in all "interp (t + c) P"s assuming t is canonical.  *)
(* ------------------------------------------------------------------------- *)

let CANON_INTERP_ADD =
  let pat = `interp (t + c) P` in
  fun vars ->
    let net = net_of_conv pat (LAND_CONV(POLYNOMIAL_ADD_CONV vars))
              empty_net in
    ONCE_DEPTH_CONV(REWRITES_CONV net);;

(* ------------------------------------------------------------------------- *)
(* Conversion to evaluate constant expressions.                              *)
(* ------------------------------------------------------------------------- *)

let EVAL_CONSTANT_CONV =
  let net =
      itlist (uncurry net_of_conv)
       ([`x < y`,INT_LT_CONV;
         `x > y`,INT_GT_CONV;
         `x:int = y`,INT_EQ_CONV;
         `x divides y`,INT_DIVIDES_CONV] @
        map (fun t -> t,REWR_CONV(REWRITE_CONV[] t))
            [`~F`; `~T`; `a /\ T`; `T /\ a`; `a /\ F`; `F /\ a`;
             `a \/ T`; `T \/ a`; `a \/ F`; `F \/ a`])
      empty_net in
    DEPTH_CONV(REWRITES_CONV net);;

(* ------------------------------------------------------------------------- *)
(* Basic quantifier elimination conversion.                                  *)
(* ------------------------------------------------------------------------- *)

let BASIC_COOPER_CONV =
  let p_tm = `p:cform`
  and d_tm = `d:int` in
  let pth_B = SPECL [p_tm; d_tm] MAINTHM_B in
  fun vars tm ->
    let x,bod = dest_exists tm in
    let th1 = (NORMALIZE_COEFF_CONV vars THENC SHADOW_CONV) tm in
    let p = rand(snd(dest_exists(rand(concl th1)))) in
    let th2 = INST [p,p_tm; mk_int_const(dplcm p),d_tm] pth_B in
    let tm2a,tm2b = dest_conj(lhand(concl th2)) in
    let th3 =
      CONJ (EQT_ELIM(ALLDIVIDE_CONV tm2a)) (EQT_ELIM(INT_LT_CONV tm2b)) in
    let th4 = TRANS th1 (MP th2 th3) in
    let th5 = CONV_RULE(RAND_CONV(BINDER_CONV(funpow 2 RAND_CONV(LAND_CONV
                        MINUSINF_CONV)))) th4 in
    let th6 = CONV_RULE(RAND_CONV(BINDER_CONV(funpow 3 RAND_CONV
                        (EXISTS_IN_BSET_CONV vars)))) th5 in
    let th7 = CONV_RULE(RAND_CONV EXPAND_INT_CASES_CONV) th6 in
    let th8 = CONV_RULE(RAND_CONV(CANON_INTERP_ADD vars)) th7 in
    let th9 = CONV_RULE(RAND_CONV(ONCE_DEPTH_CONV(INTERP_CONV vars))) th8 in
    CONV_RULE(RAND_CONV EVAL_CONSTANT_CONV) th9;;

(* ------------------------------------------------------------------------- *)
(* NNF transformation that also eliminates negated inequalities.             *)
(* ------------------------------------------------------------------------- *)

let NNF_POSINEQ_CONV =
  let pth = Miz3_inline.prove
   (`(~(&0 < x) <=> &0 < &1 - x) /\
     (~(&0 > x) <=> &0 < &1 + x)`,
    ("@binding:Examples/cooper.ml:1236:12:__miz3_local_51435:0", {miz|parameter x be int;
(~(&0 < x) <=> &0 < &1 - x) /\ (~(&0 > x) <=> &0 < &1 + x)
proof
  (x <= &0 <=> &0 < &1 - x) /\ (&0 <= x <=> &0 < &1 + x) [sufficient] by (REWRITE_TAC [INT_LT_DISCRETE; INT_GT_DISCRETE] THEN INT_ARITH_TAC);
qed by REWRITE_TAC [INT_NOT_LT; INT_GT], sufficient;
|miz})) in
  let conv1 vars = REWR_CONV(CONJUNCT1 pth) THENC
                   RAND_CONV (POLYNOMIAL_SUB_CONV vars)
  and conv2 vars = REWR_CONV(CONJUNCT2 pth) THENC
                   RAND_CONV (POLYNOMIAL_ADD_CONV vars)
  and pat1 = `~(&0 < x)` and pat2 = `~(&0 > x)`
  and net = itlist (fun t -> net_of_conv (lhand t) (REWR_CONV(TAUT t)))
                   [`~(~ p) <=> p`; `~(p /\ q) <=> ~p \/ ~q`;
                    `~(p \/ q) <=> ~p /\ ~q`] empty_net in
  fun vars ->
   let net' = net_of_conv pat1 (conv1 vars)
               (net_of_conv pat2 (conv2 vars) net) in
   TOP_SWEEP_CONV(REWRITES_CONV net');;

(* ------------------------------------------------------------------------- *)
(* Overall function.                                                         *)
(* ------------------------------------------------------------------------- *)

let COOPER_CONV =
  let FORALL_ELIM_CONV = GEN_REWRITE_CONV I
   [Miz3_inline.prove(`(!x. P x) <=> ~(?x. ~(P x))`,("@binding:Examples/cooper.ml:1261:4:__miz3_local_52543:0", {miz|parameter P be ?147823->bool;
(forall x. P x) <=> ~(exists x. ~P x) by MESON_TAC [];
|miz}))]
  and not_tm = `(~)` in
  let rec conv vars tm =
    if is_conj tm || is_disj tm then
      let lop,r = dest_comb tm in
      let op,l = dest_comb lop in
      MK_COMB(AP_TERM op (conv vars l),conv vars r)
    else if is_neg tm then
      let l,r = dest_comb tm in
      AP_TERM l (conv vars r)
    else if is_exists tm then
      let x,bod = dest_exists tm in
      let th1 = MK_EXISTS x (conv (x::vars) bod) in
      TRANS th1 (BASIC_COOPER_CONV vars (rand(concl th1)))
    else if is_forall tm then
      let x,bod = dest_forall tm in
      let th1 = AP_TERM not_tm (conv (x::vars) bod) in
      let th2 = CONV_RULE(RAND_CONV (NNF_POSINEQ_CONV (x::vars))) th1 in
      let th3 = MK_EXISTS x th2 in
      let th4 = CONV_RULE(RAND_CONV (BASIC_COOPER_CONV vars)) th3 in
      let th5 = CONV_RULE(RAND_CONV (NNF_POSINEQ_CONV (x::vars)))
          (AP_TERM not_tm th4) in
      TRANS (FORALL_ELIM_CONV tm) th5
    else REFL tm in
  let init_CONV =
    PRESIMP_CONV THENC
    GEN_REWRITE_CONV ONCE_DEPTH_CONV
     [INT_ABS;
      INT_ARITH `max m n = if m <= n then n else m`;
      INT_ARITH `min m n = if m <= n then m else n`] THENC
    CONDS_ELIM_CONV THENC NNF_CONV in
  fun tm ->
    let vars = frees tm in
    let th1 = (init_CONV THENC LINEARIZE_CONV vars) tm in
    let th2 = TRANS th1 (conv vars (rand(concl th1))) in
    TRANS th2 (EVAL_CONSTANT_CONV(rand(concl th2)));;

(* ------------------------------------------------------------------------- *)
(* Examples from the book.                                                   *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1302:0:__miz3_expression_1302_0:0" {miz|(!x y.
     int_lt x y
     ==> int_lt (int_add (int_mul (int_of_num 2) x) (int_of_num 1))
         (int_mul (int_of_num 2) y)) =
T [1] by ACCEPT_TAC (time COOPER_CONV (parse_term "!x y. x < y ==> &2 * x + &1 < &2 * y"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1304:0:__miz3_expression_1304_0:0" {miz|(!x y.
     ~(int_add (int_mul (int_of_num 2) x) (int_of_num 1) =
       int_mul (int_of_num 2) y)) =
T [1] by ACCEPT_TAC (time COOPER_CONV (parse_term "!x y. ~(&2 * x + &1 = &2 * y)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1306:0:__miz3_expression_1306_0:0" {miz|(?x y.
     int_gt x (int_of_num 0) /\
     int_ge y (int_of_num 0) /\
     int_sub (int_mul (int_of_num 3) x) (int_mul (int_of_num 5) y) =
     (int_of_num 1)) =
T [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term "?x y. x > &0 /\\ y >= &0 /\\ (&3 * x - &5 * y = &1)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1309:0:__miz3_expression_1309_0:0" {miz|(?x y (z :?147966).
     int_sub (int_mul (int_of_num 4) x) (int_mul (int_of_num 6) y) =
     (int_of_num 1)) =
F [1] by MIZ3_HOL_RULE (time COOPER_CONV (parse_term "?x y z. &4 * x - &6 * y = &1"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1311:0:__miz3_expression_1311_0:0" {miz|parameter b a be int;
(!x. int_lt b x ==> int_le a x) =
int_lt (int_of_num 0)
(int_add b
(int_add (int_mul (int_neg (int_of_num 1)) a) (int_of_num 2))) [1] by ACCEPT_TAC (time COOPER_CONV (parse_term "!x. b < x ==> a <= x"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1313:0:__miz3_expression_1313_0:0" {miz|parameter a b be int;
(!x.
     int_lt a (int_mul (int_of_num 3) x)
     ==> int_lt b (int_mul (int_of_num 3) x)) =
(((~int_divides (int_of_num 3) (int_add a (int_of_num 1)) \/
   int_lt (int_of_num 0)
   (int_add a
   (int_add (int_mul (int_neg (int_of_num 1)) b) (int_of_num 1)))) /\
  (~int_divides (int_of_num 3) (int_add a (int_of_num 2)) \/
   int_lt (int_of_num 0)
   (int_add a
   (int_add (int_mul (int_neg (int_of_num 1)) b) (int_of_num 2))))) /\
 (~int_divides (int_of_num 3) (int_add a (int_of_num 3)) \/
  int_lt (int_of_num 0)
  (int_add a
  (int_add (int_mul (int_neg (int_of_num 1)) b) (int_of_num 3))))) [1] by ACCEPT_TAC (time COOPER_CONV (parse_term "!x. a < &3 * x ==> b < &3 * x"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1315:0:__miz3_expression_1315_0:0" {miz|(!x y.
     int_le x y
     ==> int_lt (int_add (int_mul (int_of_num 2) x) (int_of_num 1))
         (int_mul (int_of_num 2) y)) =
F [1] by ACCEPT_TAC (time COOPER_CONV (parse_term "!x y. x <= y ==> &2 * x + &1 < &2 * y"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1317:0:__miz3_expression_1317_0:0" {miz|parameter y be int;
((?d. y = int_mul (int_of_num 65) d)
 ==> (?d. y = int_mul (int_of_num 5) d)) =
(~int_divides (int_neg (int_of_num 65))
  (int_mul (int_neg (int_of_num 1)) y) \/
 int_divides (int_neg (int_of_num 5))
 (int_mul (int_neg (int_of_num 1)) y)) [1] by ACCEPT_TAC (time COOPER_CONV (parse_term "(?d. y = &65 * d) ==> (?d. y = &5 * d)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1319:0:__miz3_expression_1319_0:0" {miz|(!y.
     (?d. y = int_mul (int_of_num 65) d)
     ==> (?d. y = int_mul (int_of_num 5) d)) =
T [1] by ACCEPT_TAC (time COOPER_CONV (parse_term "!y. (?d. y = &65 * d) ==> (?d. y = &5 * d)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1321:0:__miz3_expression_1321_0:0" {miz|(!x y.
     ~(int_add (int_mul (int_of_num 2) x) (int_of_num 1) =
       int_mul (int_of_num 2) y)) =
T [1] by ACCEPT_TAC (time COOPER_CONV (parse_term "!x y. ~(&2 * x + &1 = &2 * y)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1323:0:__miz3_expression_1323_0:0" {miz|(!x y z.
     int_add (int_mul (int_of_num 2) x) (int_of_num 1) =
     int_mul (int_of_num 2) y
     ==> int_gt (int_add x (int_add y z)) (int_of_num 129)) =
T [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term "!x y z. (&2 * x + &1 = &2 * y) ==> x + y + z > &129"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1325:0:__miz3_expression_1325_0:0" {miz|parameter a b be int;
(!x. int_lt a x ==> int_lt b x) =
int_lt (int_of_num 0)
(int_add a
(int_add (int_mul (int_neg (int_of_num 1)) b) (int_of_num 1))) [1] by ACCEPT_TAC (time COOPER_CONV (parse_term "!x. a < x ==> b < x"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1327:0:__miz3_expression_1327_0:0" {miz|parameter a b be int;
(!x. int_le a x ==> int_lt b x) =
int_lt (int_of_num 0) (int_add a (int_mul (int_neg (int_of_num 1)) b)) [1] by ACCEPT_TAC (time COOPER_CONV (parse_term "!x. a <= x ==> b < x"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Formula examples from Cooper's paper.                                     *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1333:0:__miz3_expression_1333_0:0" {miz|(!a b.
     ?x.
         int_lt a (int_mul (int_of_num 20) x) /\
         int_lt (int_mul (int_of_num 20) x) b) =
F [1] by ACCEPT_TAC (time COOPER_CONV (parse_term "!a b. ?x. a < &20 * x /\\ &20 * x < b"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1335:0:__miz3_expression_1335_0:0" {miz|parameter a b be int;
(?x.
     int_lt a (int_mul (int_of_num 20) x) /\
     int_lt (int_mul (int_of_num 20) x) b) =
(((((((((((((((((((int_divides (int_of_num 20)
                   (int_add a (int_of_num 1)) /\
                   int_gt (int_of_num 0)
                   (int_add a
                   (int_add (int_mul (int_neg (int_of_num 1)) b)
                   (int_of_num 1))) \/
                   int_divides (int_of_num 20)
                   (int_add a (int_of_num 2)) /\
                   int_gt (int_of_num 0)
                   (int_add a
                   (int_add (int_mul (int_neg (int_of_num 1)) b)
                   (int_of_num 2)))) \/
                  int_divides (int_of_num 20)
                  (int_add a (int_of_num 3)) /\
                  int_gt (int_of_num 0)
                  (int_add a
                  (int_add (int_mul (int_neg (int_of_num 1)) b)
                  (int_of_num 3)))) \/
                 int_divides (int_of_num 20) (int_add a (int_of_num 4)) /\
                 int_gt (int_of_num 0)
                 (int_add a
                 (int_add (int_mul (int_neg (int_of_num 1)) b)
                 (int_of_num 4)))) \/
                int_divides (int_of_num 20) (int_add a (int_of_num 5)) /\
                int_gt (int_of_num 0)
                (int_add a
                (int_add (int_mul (int_neg (int_of_num 1)) b)
                (int_of_num 5)))) \/
               int_divides (int_of_num 20) (int_add a (int_of_num 6)) /\
               int_gt (int_of_num 0)
               (int_add a
               (int_add (int_mul (int_neg (int_of_num 1)) b)
               (int_of_num 6)))) \/
              int_divides (int_of_num 20) (int_add a (int_of_num 7)) /\
              int_gt (int_of_num 0)
              (int_add a
              (int_add (int_mul (int_neg (int_of_num 1)) b)
              (int_of_num 7)))) \/
             int_divides (int_of_num 20) (int_add a (int_of_num 8)) /\
             int_gt (int_of_num 0)
             (int_add a
             (int_add (int_mul (int_neg (int_of_num 1)) b)
             (int_of_num 8)))) \/
            int_divides (int_of_num 20) (int_add a (int_of_num 9)) /\
            int_gt (int_of_num 0)
            (int_add a
            (int_add (int_mul (int_neg (int_of_num 1)) b)
            (int_of_num 9)))) \/
           int_divides (int_of_num 20) (int_add a (int_of_num 10)) /\
           int_gt (int_of_num 0)
           (int_add a
           (int_add (int_mul (int_neg (int_of_num 1)) b)
           (int_of_num 10)))) \/
          int_divides (int_of_num 20) (int_add a (int_of_num 11)) /\
          int_gt (int_of_num 0)
          (int_add a
          (int_add (int_mul (int_neg (int_of_num 1)) b)
          (int_of_num 11)))) \/
         int_divides (int_of_num 20) (int_add a (int_of_num 12)) /\
         int_gt (int_of_num 0)
         (int_add a
         (int_add (int_mul (int_neg (int_of_num 1)) b) (int_of_num 12)))) \/
        int_divides (int_of_num 20) (int_add a (int_of_num 13)) /\
        int_gt (int_of_num 0)
        (int_add a
        (int_add (int_mul (int_neg (int_of_num 1)) b) (int_of_num 13)))) \/
       int_divides (int_of_num 20) (int_add a (int_of_num 14)) /\
       int_gt (int_of_num 0)
       (int_add a
       (int_add (int_mul (int_neg (int_of_num 1)) b) (int_of_num 14)))) \/
      int_divides (int_of_num 20) (int_add a (int_of_num 15)) /\
      int_gt (int_of_num 0)
      (int_add a
      (int_add (int_mul (int_neg (int_of_num 1)) b) (int_of_num 15)))) \/
     int_divides (int_of_num 20) (int_add a (int_of_num 16)) /\
     int_gt (int_of_num 0)
     (int_add a
     (int_add (int_mul (int_neg (int_of_num 1)) b) (int_of_num 16)))) \/
    int_divides (int_of_num 20) (int_add a (int_of_num 17)) /\
    int_gt (int_of_num 0)
    (int_add a
    (int_add (int_mul (int_neg (int_of_num 1)) b) (int_of_num 17)))) \/
   int_divides (int_of_num 20) (int_add a (int_of_num 18)) /\
   int_gt (int_of_num 0)
   (int_add a
   (int_add (int_mul (int_neg (int_of_num 1)) b) (int_of_num 18)))) \/
  int_divides (int_of_num 20) (int_add a (int_of_num 19)) /\
  int_gt (int_of_num 0)
  (int_add a
  (int_add (int_mul (int_neg (int_of_num 1)) b) (int_of_num 19)))) \/
 int_divides (int_of_num 20) (int_add a (int_of_num 20)) /\
 int_gt (int_of_num 0)
 (int_add a
 (int_add (int_mul (int_neg (int_of_num 1)) b) (int_of_num 20)))) [1] by ACCEPT_TAC (time COOPER_CONV (parse_term "?x. a < &20 * x /\\ &20 * x < b"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1337:0:__miz3_expression_1337_0:0" {miz|parameter a be int;
(!b.
     ?x.
         int_lt a (int_mul (int_of_num 20) x) /\
         int_lt (int_mul (int_of_num 20) x) b) =
F [1] by ACCEPT_TAC (time COOPER_CONV (parse_term "!b. ?x. a < &20 * x /\\ &20 * x < b"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1339:0:__miz3_expression_1339_0:0" {miz|(!a.
     ?b.
         int_lt a
         (int_add (int_mul (int_of_num 4) b)
         (int_mul (int_of_num 3) a)) \/
         ~int_lt a b /\ int_gt a (int_add b (int_of_num 1))) =
T [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term "!a. ?b. a < &4 * b + &3 * a \\/ (~(a < b) /\\ a > b + &1)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1341:0:__miz3_expression_1341_0:0" {miz|(?y.
     !x.
         int_gt (int_add x (int_mul (int_of_num 5) y)) (int_of_num 1) /\
         int_gt (int_sub (int_mul (int_of_num 13) x) y) (int_of_num 1) /\
         int_lt (int_add x (int_of_num 2)) (int_of_num 0)) =
F [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term "?y. !x. x + &5 * y > &1 /\\ &13 * x - y > &1 /\\ x + &2 < &0"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* More of my own.                                                           *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1347:0:__miz3_expression_1347_0:0" {miz|(!x y.
     int_ge x (int_of_num 0) /\ int_ge y (int_of_num 0)
     ==> int_lt
         (int_sub (int_mul (int_of_num 12) x)
         (int_mul (int_of_num 8) y))
         (int_of_num 0) \/
         int_gt
         (int_sub (int_mul (int_of_num 12) x)
         (int_mul (int_of_num 8) y))
         (int_of_num 2)) =
F [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term
     "!x y. x >= &0 /\\ y >= &0\n                  ==> &12 * x - &8 * y < &0 \\/ &12 * x - &8 * y > &2"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1350:0:__miz3_expression_1350_0:0" {miz|(?x y.
     int_add (int_mul (int_of_num 5) x) (int_mul (int_of_num 3) y) =
     (int_of_num 1)) =
T [1] by ACCEPT_TAC (time COOPER_CONV (parse_term "?x y. &5 * x + &3 * y = &1"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1352:0:__miz3_expression_1352_0:0" {miz|(?x y.
     int_add (int_mul (int_of_num 5) x) (int_mul (int_of_num 10) y) =
     (int_of_num 1)) =
F [1] by ACCEPT_TAC (time COOPER_CONV (parse_term "?x y. &5 * x + &10 * y = &1"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1354:0:__miz3_expression_1354_0:0" {miz|(?x y.
     int_ge x (int_of_num 0) /\
     int_ge y (int_of_num 0) /\
     int_sub (int_mul (int_of_num 5) x) (int_mul (int_of_num 6) y) =
     (int_of_num 1)) =
T [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term "?x y. x >= &0 /\\ y >= &0 /\\ (&5 * x - &6 * y = &1)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1356:0:__miz3_expression_1356_0:0" {miz|(?w x y z.
     int_add (int_mul (int_of_num 2) w)
     (int_add (int_mul (int_of_num 3) x)
     (int_add (int_mul (int_of_num 4) y) (int_mul (int_of_num 5) z))) =
     (int_of_num 1)) =
T [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term "?w x y z. &2 * w + &3 * x + &4 * y + &5 * z = &1"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1358:0:__miz3_expression_1358_0:0" {miz|(?x y.
     int_ge x (int_of_num 0) /\
     int_ge y (int_of_num 0) /\
     int_sub (int_mul (int_of_num 5) x) (int_mul (int_of_num 3) y) =
     (int_of_num 1)) =
T [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term "?x y. x >= &0 /\\ y >= &0 /\\ (&5 * x - &3 * y = &1)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1360:0:__miz3_expression_1360_0:0" {miz|(?x y.
     int_ge x (int_of_num 0) /\
     int_ge y (int_of_num 0) /\
     int_sub (int_mul (int_of_num 3) x) (int_mul (int_of_num 5) y) =
     (int_of_num 1)) =
T [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term "?x y. x >= &0 /\\ y >= &0 /\\ (&3 * x - &5 * y = &1)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1362:0:__miz3_expression_1362_0:0" {miz|(?x y.
     int_ge x (int_of_num 0) /\
     int_ge y (int_of_num 0) /\
     int_sub (int_mul (int_of_num 6) x) (int_mul (int_of_num 3) y) =
     (int_of_num 1)) =
F [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term "?x y. x >= &0 /\\ y >= &0 /\\ (&6 * x - &3 * y = &1)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1364:0:__miz3_expression_1364_0:0" {miz|(!x y.
     ~(x = (int_of_num 0))
     ==> int_lt (int_mul (int_of_num 5) y) (int_mul (int_of_num 6) x) \/
         int_gt (int_mul (int_of_num 5) y) (int_mul (int_of_num 6) x)) =
F [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term "!x y. ~(x = &0) ==> &5 * y < &6 * x \\/ &5 * y > &6 * x"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1366:0:__miz3_expression_1366_0:0" {miz|(!x y.
     ~int_divides (int_of_num 5) x /\ ~int_divides (int_of_num 6) y
     ==> ~(int_mul (int_of_num 6) x = int_mul (int_of_num 5) y)) =
T [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term
     "!x y. ~(&5 divides x) /\\ ~(&6 divides y) ==> ~(&6 * x = &5 * y)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1369:0:__miz3_expression_1369_0:0" {miz|(!x y.
     ~int_divides (int_of_num 5) x
     ==> ~(int_mul (int_of_num 6) x = int_mul (int_of_num 5) y)) =
T [1] by ACCEPT_TAC (time COOPER_CONV (parse_term "!x y. ~(&5 divides x) ==> ~(&6 * x = &5 * y)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1371:0:__miz3_expression_1371_0:0" {miz|(!x y. ~(int_mul (int_of_num 6) x = int_mul (int_of_num 5) y)) = F [1] by ACCEPT_TAC (time COOPER_CONV (parse_term "!x y. ~(&6 * x = &5 * y)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1373:0:__miz3_expression_1373_0:0" {miz|(!x y.
     int_mul (int_of_num 6) x = int_mul (int_of_num 5) y
     ==> (?d. y = int_mul (int_of_num 3) d)) =
T [1] by ACCEPT_TAC (time COOPER_CONV (parse_term "!x y. (&6 * x = &5 * y) ==> (?d. y = &3 * d)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1375:0:__miz3_expression_1375_0:0" {miz|parameter x y be int;
(int_mul (int_of_num 6) x = int_mul (int_of_num 5) y
 ==> (?d. y = int_mul (int_of_num 3) d)) =
(~((int_of_num 0) =
   int_add (int_mul (int_of_num 6) x)
   (int_mul (int_neg (int_of_num 5)) y)) \/
 int_divides (int_neg (int_of_num 3))
 (int_mul (int_neg (int_of_num 1)) y)) [1] by ACCEPT_TAC (time COOPER_CONV (parse_term "(&6 * x = &5 * y) ==> (?d. y = &3 * d)"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Positive variant of the Bezout theorem (see the exercise).                *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1381:0:__miz3_expression_1381_0:0" {miz|(!z.
     int_gt z (int_of_num 7)
     ==> (?x y.
              int_ge x (int_of_num 0) /\
              int_ge y (int_of_num 0) /\
              int_add (int_mul (int_of_num 3) x)
              (int_mul (int_of_num 5) y) =
              z)) =
T [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term
     "!z. z > &7 ==> ?x y. x >= &0 /\\ y >= &0 /\\ (&3 * x + &5 * y = z)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1384:0:__miz3_expression_1384_0:0" {miz|(!z.
     int_gt z (int_of_num 2)
     ==> (?x y.
              int_ge x (int_of_num 0) /\
              int_ge y (int_of_num 0) /\
              int_add (int_mul (int_of_num 3) x)
              (int_mul (int_of_num 5) y) =
              z)) =
F [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term
     "!z. z > &2 ==> ?x y. x >= &0 /\\ y >= &0 /\\ (&3 * x + &5 * y = z)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1387:0:__miz3_expression_1387_0:0" {miz|(!z.
     int_le z (int_of_num 7)
     ==> (?x y.
              int_ge x (int_of_num 0) /\
              int_ge y (int_of_num 0) /\
              int_add (int_mul (int_of_num 3) x)
              (int_mul (int_of_num 5) y) =
              z) =
         ~(?x y.
               int_ge x (int_of_num 0) /\
               int_ge y (int_of_num 0) /\
               int_add (int_mul (int_of_num 3) x)
               (int_mul (int_of_num 5) y) =
               int_sub (int_of_num 7) z)) =
T [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term
     "!z. z <= &7 ==>\n         ((?x y. x >= &0 /\\ y >= &0 /\\ (&3 * x + &5 * y = z)) <=>\n          ~(?x y. x >= &0 /\\ y >= &0 /\\ (&3 * x + &5 * y = &7 - z)))"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Basic result about congruences.                                           *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1395:0:__miz3_expression_1395_0:0" {miz|(!x.
     (~int_divides (int_of_num 2) x /\
      int_divides (int_of_num 3) (int_sub x (int_of_num 1))) =
     (int_divides (int_of_num 12) (int_sub x (int_of_num 1)) \/
      int_divides (int_of_num 12) (int_sub x (int_of_num 7)))) =
T [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term
     "!x. ~(&2 divides x) /\\ &3 divides (x - &1) <=>\n                      &12 divides (x - &1) \\/ &12 divides (x - &7)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1398:0:__miz3_expression_1398_0:0" {miz|(!x.
     (~(?m. x = int_mul (int_of_num 2) m) /\
      (?m. x = int_add (int_mul (int_of_num 3) m) (int_of_num 1))) =
     ((?m. x = int_add (int_mul (int_of_num 12) m) (int_of_num 1)) \/
      (?m. x = int_add (int_mul (int_of_num 12) m) (int_of_num 7)))) =
T [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term
     "!x. ~(?m. x = &2 * m) /\\ (?m. x = &3 * m + &1) <=>\n                     (?m. x = &12 * m + &1) \\/ (?m. x = &12 * m + &7)"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Something else.                                                           *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1405:0:__miz3_expression_1405_0:0" {miz|(!x.
     ~int_divides (int_of_num 2) x
     ==> int_divides (int_of_num 4) (int_sub x (int_of_num 1)) \/
         int_divides (int_of_num 8) (int_sub x (int_of_num 1)) \/
         int_divides (int_of_num 8) (int_sub x (int_of_num 3)) \/
         int_divides (int_of_num 6) (int_sub x (int_of_num 1)) \/
         int_divides (int_of_num 14) (int_sub x (int_of_num 1)) \/
         int_divides (int_of_num 14) (int_sub x (int_of_num 9)) \/
         int_divides (int_of_num 14) (int_sub x (int_of_num 11)) \/
         int_divides (int_of_num 24) (int_sub x (int_of_num 5)) \/
         int_divides (int_of_num 24) (int_sub x (int_of_num 11))) =
F [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term
     "!x. ~(&2 divides x)\n      ==> &4 divides (x - &1) \\/\n          &8 divides (x - &1) \\/\n          &8 divides (x - &3) \\/\n          &6 divides (x - &1) \\/\n          &14 divides (x - &1) \\/\n          &14 divides (x - &9) \\/\n          &14 divides (x - &11) \\/\n          &24 divides (x - &5) \\/\n          &24 divides (x - &11)"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Testing fix for an earlier version with negative result from formlcm.     *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1421:0:__miz3_expression_1421_0:0" {miz|(!a b v_1 v_2 v_3.
     int_add a (int_of_num 2) = b /\
     v_3 = int_add (int_sub b a) (int_of_num 1) /\
     v_2 = int_sub b (int_of_num 2) /\
     v_1 = (int_of_num 3)
     ==> F) =
F [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term
     "!a b v_1 v_2 v_3.\n    (a + &2 = b) /\\ (v_3 = b - a + &1) /\\ (v_2 = b - &2) /\\ (v_1 = &3) ==> F"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Inspired by the Collatz conjecture.                                       *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1429:0:__miz3_expression_1429_0:0" {miz|(?a b.
     ~(a = (int_of_num 1)) /\
     (int_mul (int_of_num 2) b = a \/
      int_mul (int_of_num 2) b =
      int_add (int_mul (int_of_num 3) a) (int_of_num 1)) /\
     a = b) =
T [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term
     "?a b. ~(a = &1) /\\ ((&2 * b = a) \\/ (&2 * b = &3 * a + &1)) /\\\n              (a = b)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1433:0:__miz3_expression_1433_0:0" {miz|(?a b.
     int_gt a (int_of_num 1) /\
     int_gt b (int_of_num 1) /\
     (int_mul (int_of_num 2) b = a \/
      int_mul (int_of_num 2) b =
      int_add (int_mul (int_of_num 3) a) (int_of_num 1)) /\
     a = b) =
F [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term
     "?a b. a > &1 /\\ b > &1 /\\\n             ((&2 * b = a) \\/ (&2 * b = &3 * a + &1)) /\\\n             (a = b)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1438:0:__miz3_expression_1438_0:0" {miz|parameter a be int;
(?b.
     int_gt a (int_of_num 1) /\
     int_gt b (int_of_num 1) /\
     (int_mul (int_of_num 2) b = a \/
      int_mul (int_of_num 2) b =
      int_add (int_mul (int_of_num 3) a) (int_of_num 1)) /\
     (int_mul (int_of_num 2) a = b \/
      int_mul (int_of_num 2) a =
      int_add (int_mul (int_of_num 3) b) (int_of_num 1))) =
(int_lt (int_of_num 0) (int_add a (int_neg (int_of_num 1))) /\
 ((((((int_divides (int_of_num 6)
       (int_add (int_mul (int_of_num 4) a) (int_neg (int_of_num 2))) /\
       int_lt (int_of_num 0)
       (int_add (int_mul (int_of_num 4) a) (int_neg (int_of_num 8))) /\
       ((int_of_num 0) = int_add a (int_neg (int_of_num 2)) \/
        (int_of_num 0) =
        int_add (int_mul (int_neg (int_of_num 5)) a)
        (int_neg (int_of_num 5))) \/
       int_divides (int_of_num 6) (int_mul (int_of_num 12) a) /\
       int_lt (int_of_num 0)
       (int_add (int_mul (int_of_num 12) a) (int_neg (int_of_num 6))) /\
       ((int_of_num 0) = int_mul (int_of_num 9) a \/
        (int_of_num 0) =
        int_add (int_mul (int_of_num 3) a) (int_neg (int_of_num 3))) \/
       int_divides (int_of_num 6)
       (int_add (int_mul (int_of_num 9) a) (int_of_num 3)) /\
       int_lt (int_of_num 0)
       (int_add (int_mul (int_of_num 9) a) (int_neg (int_of_num 3))) /\
       ((int_of_num 0) =
        int_add (int_mul (int_neg (int_of_num 3)) a) (int_of_num 3) \/
        (int_of_num 0) =
        int_add (int_mul (int_of_num 5) a) (int_of_num 5)) \/
       int_divides (int_of_num 6) (int_mul (int_of_num 3) a) /\
       int_lt (int_of_num 0)
       (int_add (int_mul (int_of_num 3) a) (int_neg (int_of_num 6))) /\
       ((int_of_num 0) = int_mul (int_neg (int_of_num 9)) a \/
        (int_of_num 0) =
        int_add (int_mul (int_neg (int_of_num 1)) a) (int_of_num 2))) \/
      int_divides (int_of_num 6)
      (int_add (int_mul (int_of_num 4) a) (int_neg (int_of_num 1))) /\
      int_lt (int_of_num 0)
      (int_add (int_mul (int_of_num 4) a) (int_neg (int_of_num 7))) /\
      ((int_of_num 0) = int_add a (int_neg (int_of_num 1)) \/
       (int_of_num 0) =
       int_add (int_mul (int_neg (int_of_num 5)) a)
       (int_neg (int_of_num 4))) /\
      (int_of_num 0) =
      int_add (int_mul (int_neg (int_of_num 8)) a)
      (int_neg (int_of_num 1)) \/
      int_divides (int_of_num 6)
      (int_add (int_mul (int_of_num 12) a) (int_of_num 1)) /\
      int_lt (int_of_num 0)
      (int_add (int_mul (int_of_num 12) a) (int_neg (int_of_num 5))) /\
      ((int_of_num 0) =
       int_add (int_mul (int_of_num 9) a) (int_of_num 1) \/
       (int_of_num 0) =
       int_add (int_mul (int_of_num 3) a) (int_neg (int_of_num 2))) /\
      (int_of_num 0) =
      int_add (int_mul (int_of_num 8) a) (int_of_num 3) \/
      int_divides (int_of_num 6)
      (int_add (int_mul (int_of_num 9) a) (int_of_num 4)) /\
      int_lt (int_of_num 0)
      (int_add (int_mul (int_of_num 9) a) (int_neg (int_of_num 2))) /\
      (int_of_num 0) =
      int_add (int_mul (int_of_num 6) a) (int_of_num 4) /\
      ((int_of_num 0) =
       int_add (int_mul (int_neg (int_of_num 3)) a) (int_of_num 4) \/
       (int_of_num 0) =
       int_add (int_mul (int_of_num 5) a) (int_of_num 6)) \/
      int_divides (int_of_num 6)
      (int_add (int_mul (int_of_num 3) a) (int_of_num 1)) /\
      int_lt (int_of_num 0)
      (int_add (int_mul (int_of_num 3) a) (int_neg (int_of_num 5))) /\
      (int_of_num 0) =
      int_add (int_mul (int_neg (int_of_num 6)) a)
      (int_neg (int_of_num 2)) /\
      ((int_of_num 0) =
       int_add (int_mul (int_neg (int_of_num 9)) a) (int_of_num 1) \/
       (int_of_num 0) =
       int_add (int_mul (int_neg (int_of_num 1)) a) (int_of_num 3))) \/
     int_divides (int_of_num 6) (int_mul (int_of_num 4) a) /\
     int_lt (int_of_num 0)
     (int_add (int_mul (int_of_num 4) a) (int_neg (int_of_num 6))) /\
     ((int_of_num 0) = a \/
      (int_of_num 0) =
      int_add (int_mul (int_neg (int_of_num 5)) a)
      (int_neg (int_of_num 3))) /\
     (int_of_num 0) = int_mul (int_neg (int_of_num 8)) a \/
     int_divides (int_of_num 6)
     (int_add (int_mul (int_of_num 12) a) (int_of_num 2)) /\
     int_lt (int_of_num 0)
     (int_add (int_mul (int_of_num 12) a) (int_neg (int_of_num 4))) /\
     ((int_of_num 0) =
      int_add (int_mul (int_of_num 9) a) (int_of_num 2) \/
      (int_of_num 0) =
      int_add (int_mul (int_of_num 3) a) (int_neg (int_of_num 1))) /\
     (int_of_num 0) = int_add (int_mul (int_of_num 8) a) (int_of_num 4) \/
     int_divides (int_of_num 6)
     (int_add (int_mul (int_of_num 9) a) (int_of_num 5)) /\
     int_lt (int_of_num 0)
     (int_add (int_mul (int_of_num 9) a) (int_neg (int_of_num 1))) /\
     (int_of_num 0) = int_add (int_mul (int_of_num 6) a) (int_of_num 5) /\
     ((int_of_num 0) =
      int_add (int_mul (int_neg (int_of_num 3)) a) (int_of_num 5) \/
      (int_of_num 0) =
      int_add (int_mul (int_of_num 5) a) (int_of_num 7)) \/
     int_divides (int_of_num 6)
     (int_add (int_mul (int_of_num 3) a) (int_of_num 2)) /\
     int_lt (int_of_num 0)
     (int_add (int_mul (int_of_num 3) a) (int_neg (int_of_num 4))) /\
     (int_of_num 0) =
     int_add (int_mul (int_neg (int_of_num 6)) a)
     (int_neg (int_of_num 1)) /\
     ((int_of_num 0) =
      int_add (int_mul (int_neg (int_of_num 9)) a) (int_of_num 2) \/
      (int_of_num 0) =
      int_add (int_mul (int_neg (int_of_num 1)) a) (int_of_num 4))) \/
    int_divides (int_of_num 6)
    (int_add (int_mul (int_of_num 4) a) (int_of_num 1)) /\
    int_lt (int_of_num 0)
    (int_add (int_mul (int_of_num 4) a) (int_neg (int_of_num 5))) /\
    ((int_of_num 0) = int_add a (int_of_num 1) \/
     (int_of_num 0) =
     int_add (int_mul (int_neg (int_of_num 5)) a)
     (int_neg (int_of_num 2))) /\
    (int_of_num 0) =
    int_add (int_mul (int_neg (int_of_num 8)) a) (int_of_num 1) \/
    int_divides (int_of_num 6)
    (int_add (int_mul (int_of_num 12) a) (int_of_num 3)) /\
    int_lt (int_of_num 0)
    (int_add (int_mul (int_of_num 12) a) (int_neg (int_of_num 3))) /\
    ((int_of_num 0) = int_add (int_mul (int_of_num 9) a) (int_of_num 3) \/
     (int_of_num 0) = int_mul (int_of_num 3) a) /\
    (int_of_num 0) = int_add (int_mul (int_of_num 8) a) (int_of_num 5) \/
    int_divides (int_of_num 6)
    (int_add (int_mul (int_of_num 9) a) (int_of_num 6)) /\
    int_lt (int_of_num 0) (int_mul (int_of_num 9) a) /\
    (int_of_num 0) = int_add (int_mul (int_of_num 6) a) (int_of_num 6) /\
    ((int_of_num 0) =
     int_add (int_mul (int_neg (int_of_num 3)) a) (int_of_num 6) \/
     (int_of_num 0) = int_add (int_mul (int_of_num 5) a) (int_of_num 8)) \/
    int_divides (int_of_num 6)
    (int_add (int_mul (int_of_num 3) a) (int_of_num 3)) /\
    int_lt (int_of_num 0)
    (int_add (int_mul (int_of_num 3) a) (int_neg (int_of_num 3))) /\
    (int_of_num 0) = int_mul (int_neg (int_of_num 6)) a /\
    ((int_of_num 0) =
     int_add (int_mul (int_neg (int_of_num 9)) a) (int_of_num 3) \/
     (int_of_num 0) =
     int_add (int_mul (int_neg (int_of_num 1)) a) (int_of_num 5))) \/
   int_divides (int_of_num 6)
   (int_add (int_mul (int_of_num 4) a) (int_of_num 2)) /\
   int_lt (int_of_num 0)
   (int_add (int_mul (int_of_num 4) a) (int_neg (int_of_num 4))) /\
   ((int_of_num 0) = int_add a (int_of_num 2) \/
    (int_of_num 0) =
    int_add (int_mul (int_neg (int_of_num 5)) a)
    (int_neg (int_of_num 1))) /\
   (int_of_num 0) =
   int_add (int_mul (int_neg (int_of_num 8)) a) (int_of_num 2) \/
   int_divides (int_of_num 6)
   (int_add (int_mul (int_of_num 12) a) (int_of_num 4)) /\
   int_lt (int_of_num 0)
   (int_add (int_mul (int_of_num 12) a) (int_neg (int_of_num 2))) /\
   ((int_of_num 0) = int_add (int_mul (int_of_num 9) a) (int_of_num 4) \/
    (int_of_num 0) = int_add (int_mul (int_of_num 3) a) (int_of_num 1)) /\
   (int_of_num 0) = int_add (int_mul (int_of_num 8) a) (int_of_num 6) \/
   int_divides (int_of_num 6)
   (int_add (int_mul (int_of_num 9) a) (int_of_num 7)) /\
   int_lt (int_of_num 0)
   (int_add (int_mul (int_of_num 9) a) (int_of_num 1)) /\
   (int_of_num 0) = int_add (int_mul (int_of_num 6) a) (int_of_num 7) /\
   ((int_of_num 0) =
    int_add (int_mul (int_neg (int_of_num 3)) a) (int_of_num 7) \/
    (int_of_num 0) = int_add (int_mul (int_of_num 5) a) (int_of_num 9)) \/
   int_divides (int_of_num 6)
   (int_add (int_mul (int_of_num 3) a) (int_of_num 4)) /\
   int_lt (int_of_num 0)
   (int_add (int_mul (int_of_num 3) a) (int_neg (int_of_num 2))) /\
   (int_of_num 0) =
   int_add (int_mul (int_neg (int_of_num 6)) a) (int_of_num 1) /\
   ((int_of_num 0) =
    int_add (int_mul (int_neg (int_of_num 9)) a) (int_of_num 4) \/
    (int_of_num 0) =
    int_add (int_mul (int_neg (int_of_num 1)) a) (int_of_num 6))) \/
  ((int_of_num 0) =
   int_add (int_mul (int_neg (int_of_num 3)) a) (int_of_num 12) \/
   (int_of_num 0) =
   int_add (int_mul (int_neg (int_of_num 9)) a) (int_of_num 9)) /\
  ((int_of_num 0) =
   int_add (int_mul (int_neg (int_of_num 12)) a) (int_of_num 12) \/
   (int_of_num 0) =
   int_add (int_mul (int_neg (int_of_num 4)) a) (int_of_num 14)) \/
  int_divides (int_of_num 6)
  (int_add (int_mul (int_of_num 4) a) (int_of_num 3)) /\
  int_lt (int_of_num 0)
  (int_add (int_mul (int_of_num 4) a) (int_neg (int_of_num 3))) /\
  ((int_of_num 0) = int_add a (int_of_num 3) \/
   (int_of_num 0) = int_mul (int_neg (int_of_num 5)) a) /\
  (int_of_num 0) =
  int_add (int_mul (int_neg (int_of_num 8)) a) (int_of_num 3) \/
  int_divides (int_of_num 6)
  (int_add (int_mul (int_of_num 12) a) (int_of_num 5)) /\
  int_lt (int_of_num 0)
  (int_add (int_mul (int_of_num 12) a) (int_neg (int_of_num 1))) /\
  ((int_of_num 0) = int_add (int_mul (int_of_num 9) a) (int_of_num 5) \/
   (int_of_num 0) = int_add (int_mul (int_of_num 3) a) (int_of_num 2)) /\
  (int_of_num 0) = int_add (int_mul (int_of_num 8) a) (int_of_num 7) \/
  int_divides (int_of_num 6)
  (int_add (int_mul (int_of_num 9) a) (int_of_num 8)) /\
  int_lt (int_of_num 0)
  (int_add (int_mul (int_of_num 9) a) (int_of_num 2)) /\
  (int_of_num 0) = int_add (int_mul (int_of_num 6) a) (int_of_num 8) /\
  ((int_of_num 0) =
   int_add (int_mul (int_neg (int_of_num 3)) a) (int_of_num 8) \/
   (int_of_num 0) = int_add (int_mul (int_of_num 5) a) (int_of_num 10)) \/
  int_divides (int_of_num 6)
  (int_add (int_mul (int_of_num 3) a) (int_of_num 5)) /\
  int_lt (int_of_num 0)
  (int_add (int_mul (int_of_num 3) a) (int_neg (int_of_num 1))) /\
  (int_of_num 0) =
  int_add (int_mul (int_neg (int_of_num 6)) a) (int_of_num 2) /\
  ((int_of_num 0) =
   int_add (int_mul (int_neg (int_of_num 9)) a) (int_of_num 5) \/
   (int_of_num 0) =
   int_add (int_mul (int_neg (int_of_num 1)) a) (int_of_num 7)))) [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term
     "?b. a > &1 /\\ b > &1 /\\\n      ((&2 * b = a) \\/ (&2 * b = &3 * a + &1)) /\\\n      ((&2 * a = b) \\/ (&2 * a = &3 * b + &1))"));
|miz});;

(*************** These seem to take a long time

time COOPER_CONV
 `?a b. a > &1 /\ b > &1 /\
             ((&2 * b = a) \/ (&2 * b = &3 * a + &1)) /\
             ((&2 * a = b) \/ (&2 * a = &3 * b + &1))`;;

let fm = (dnf ** parse)
 `((2 * b = a) \/ (2 * b = &3 * a + 1)) /\
  ((2 * c = b) \/ (2 * c = &3 * b + 1)) /\
  ((2 * d = c) \/ (2 * d = &3 * c + 1)) /\
  ((2 * e = d) \/ (2 * e = &3 * d + 1)) /\
  ((2 * f = e) \/ (2 * f = &3 * e + 1)) /\
  (f = a)`;;

let fms =
  map (itlist (fun x p -> Exists(x,And(Atom(R(`>`,[Var x; Fn(`1`,[])])),p)))
              [`b`; `c`; `d`; `e`; `f`])
      (disjuncts fm);;

let fm = el &15 fms;;
integer_qelim fm;;

******************)

(* ------------------------------------------------------------------------- *)
(* More old examples.                                                        *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1472:0:__miz3_expression_1472_0:0" {miz|parameter y z be int;
(?x.
     int_lt (int_add (int_mul (int_of_num 5) x) (int_add x x)) x \/
     y = int_sub (int_of_num 7) x /\
     int_lt (int_add (int_of_num 33) z) x /\
     int_le (int_add x (int_of_num 1)) (int_mul (int_of_num 2) y) \/
     int_divides (int_of_num 3) (int_add (int_mul (int_of_num 4) x) z) /\
     int_add x (int_add y z) = int_mul (int_of_num 7) z) =
T [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term
     "?x. &5 * x + x + x < x \\/\n      (y = &7 - x) /\\ &33 + z < x /\\ x + &1 <= &2 * y \\/\n      &3 divides &4 * x + z /\\ (x + y + z = &7 * z)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1477:0:__miz3_expression_1477_0:0" {miz|parameter y z be int;
(?x.
     int_lt (int_add (int_mul (int_of_num 5) x) (int_add x x)) x \/
     y = int_sub (int_of_num 7) x /\
     int_lt (int_add (int_of_num 33) z) x /\
     int_le (int_add x (int_of_num 1)) (int_mul (int_of_num 2) y) \/
     int_divides (int_of_num 3) (int_add (int_mul (int_of_num 4) x) z) /\
     int_add x (int_add y z) = int_mul (int_of_num 7) z) =
T [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term
     "?x. &5 * x + x + x < x \\/\n      (y = &7 - x) /\\\n      &33 + z < x /\\\n      x + &1 <= &2 * y \\/\n      &3 divides (&4 * x + z) /\\\n      (x + y + z = &7 * z)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1485:0:__miz3_expression_1485_0:0" {miz|parameter y z be int;
(?x.
     int_lt (int_add (int_mul (int_of_num 5) x) (int_add x x)) x \/
     y = int_sub (int_of_num 7) x /\
     int_lt (int_add (int_of_num 33) z) x /\
     int_le (int_add x (int_of_num 1)) (int_mul (int_of_num 2) y) \/
     int_divides (int_of_num 3) (int_add (int_mul (int_of_num 4) x) z) /\
     int_add x (int_add y z) = int_mul (int_of_num 7) z) =
T [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term
     "?x. &5 * x + x + x < x \\/\n      (y = &7 - x) /\\\n      &33 + z < x /\\\n      x + &1 <= &2 * y \\/\n      &3 divides (&4 * x + z) /\\\n      (x + y + z = &7 * z)"));
|miz});;

(**** This also seems very slow; one quantifier less maybe?

time COOPER_CONV
 `?z y x. &5 * x + x + x < x \/
          (y = &7 - x) /\
          &33 + z < x /\
          x + &1 <= &2 * y \/
          &3 divides (&4 * x + z) /\
          (x + y + z = &7 * z)`;;

time COOPER_CONV
 `?y x. &5 * x + x + x < x \/
        (y = &7 - x) /\
        &33 + z < x /\
        x + &1 <= &2 * y \/
        &3 divides (&4 * x + z) /\
        (x + y + z = &7 * z)`;;

*****)

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1513:0:__miz3_expression_1513_0:0" {miz|parameter y z be int;
(?x.
     int_lt (int_add x (int_of_num 1)) (int_mul (int_of_num 2) y) /\
     int_divides (int_of_num 3) (int_add (int_mul (int_of_num 4) x) z) /\
     int_add (int_mul (int_of_num 6) x) (int_add y z) =
     int_mul (int_of_num 7) z) =
(int_divides (int_of_num 12)
 (int_add (int_mul (int_neg (int_of_num 2)) y)
 (int_mul (int_of_num 12) z)) /\
 int_gt (int_of_num 0)
 (int_add (int_mul (int_neg (int_of_num 26)) y)
 (int_add (int_mul (int_of_num 12) z) (int_of_num 12))) /\
 int_divides (int_of_num 9)
 (int_add (int_mul (int_neg (int_of_num 2)) y)
 (int_mul (int_of_num 15) z))) [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term
     "?x. x + &1 < &2 * y /\\\n          &3 divides (&4 * x + z) /\\\n          (&6 * x + y + z = &7 * z)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1518:0:__miz3_expression_1518_0:0" {miz|parameter y z be int;
(?x.
     int_lt (int_add (int_mul (int_of_num 5) x) (int_add x x)) x \/
     y = int_sub (int_of_num 7) x /\
     int_lt (int_add (int_of_num 33) z) x /\
     int_lt (int_add x (int_of_num 1)) (int_mul (int_of_num 2) y) \/
     int_divides (int_of_num 3) (int_add (int_mul (int_of_num 4) x) z) /\
     int_add x (int_add y z) = int_mul (int_of_num 7) z) =
T [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term
     "?x. &5 * x + x + x < x \\/\n          (y = &7 - x) /\\\n          &33 + z < x /\\\n          x + &1 < &2 * y \\/\n          &3 divides (&4 * x + z) /\\\n          (x + y + z = &7 * z)"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Stamp problem.                                                            *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1530:0:__miz3_expression_1530_0:0" {miz|(!x.
     int_ge x (int_of_num 8)
     ==> (?u v.
              int_ge u (int_of_num 0) /\
              int_ge v (int_of_num 0) /\
              x =
              int_add (int_mul (int_of_num 3) u)
              (int_mul (int_of_num 5) v))) =
T [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term
     "!x. x >= &8 ==> ?u v. u >= &0 /\\ v >= &0 /\\\n                                         (x = &3 * u + &5 * v)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1533:0:__miz3_expression_1533_0:0" {miz|(!x.
     int_ge x (int_of_num 10)
     ==> (?u v.
              int_ge u (int_of_num 0) /\
              int_ge v (int_of_num 0) /\
              x =
              int_add (int_mul (int_of_num 3) u)
              (int_mul (int_of_num 7) v))) =
F [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term
     "!x. x >= &10 ==> ?u v. u >= &0 /\\ v >= &0 /\\\n                                         (x = &3 * u + &7 * v)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1536:0:__miz3_expression_1536_0:0" {miz|(!x.
     int_ge x (int_of_num 30)
     ==> (?u v.
              int_ge u (int_of_num 0) /\
              int_ge v (int_of_num 0) /\
              x =
              int_add (int_mul (int_of_num 3) u)
              (int_mul (int_of_num 7) v))) =
T [1] by ACCEPT_TAC (time COOPER_CONV
  (parse_term
     "!x. x >= &30 ==> ?u v. u >= &0 /\\ v >= &0 /\\\n                                         (x = &3 * u + &7 * v)"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Decision procedures in the style of INT_ARITH and ARITH_RULE.             *)
(*                                                                           *)
(* Really I should locate the free alien subterms.                           *)
(* ------------------------------------------------------------------------- *)

let INT_COOPER tm =
  let fvs = frees tm in
  let tm' = list_mk_forall(fvs,tm) in
  SPECL fvs (EQT_ELIM(COOPER_CONV tm'));;

let COOPER_RULE tm =
  let fvs = frees tm in
  let tm' = list_mk_forall(fvs,tm) in
  let th = (NUM_TO_INT_CONV THENC COOPER_CONV) tm' in
  SPECL fvs (EQT_ELIM th);;

(* ------------------------------------------------------------------------- *)
(* Examples.                                                                 *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1560:0:__miz3_expression_1560_0:0" {miz|parameter x be int;
abs x < &1 ==> x = &0 by INT_COOPER;
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1562:0:__miz3_expression_1562_0:0" {miz|parameter n be num;
ODD n ==> 2 * n DIV 2 < n by COOPER_RULE;
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1564:0:__miz3_expression_1564_0:0" {miz|forall n. EVEN n ==> 2 * n DIV 2 = n by COOPER_RULE;
|miz});;

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1566:0:__miz3_expression_1566_0:0" {miz|forall n. ODD n <=> 2 * n DIV 2 < n by COOPER_RULE;
|miz});;

(**** This seems quite slow (maybe not very) as well
time COOPER_RULE `n DIV 3 <= n DIV 2`;;
 ****)

(*** This one too?
time COOPER_RULE `!x. ?y. if EVEN x then x = 2 * y else x = 2 * (y - 1) + 1`;;
 ***)

(Miz3_inline.theorem "@binding:Examples/cooper.ml:1576:0:__miz3_expression_1576_0:0" {miz|forall n. n >= 8 ==> (exists a b. n = 3 * a + 5 * b) by COOPER_RULE;
|miz});;

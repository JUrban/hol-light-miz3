(* ========================================================================= *)
(* Integer congruences.                                                      *)
(* ========================================================================= *)

prioritize_int();;

(* ------------------------------------------------------------------------- *)
(* Combined rewrite, for later proofs.                                       *)
(* ------------------------------------------------------------------------- *)

let CONG = Miz3_inline.prove
 (`(x == y) (mod n) <=> ?q. x - y = q * n`,
  ("@binding:Examples/cong.ml:11:4:CONG:0", {miz|parameter x y n be int;
((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int)) =
(?(q:int).
     (int_sub:int->int->int) (x:int) (y:int) =
     (int_mul:int->int->int) (q:int) (n:int)) [1]
proof
  (?(d:int).
       (int_sub:int->int->int) (x:int) (y:int) =
       (int_mul:int->int->int) (n:int) (d:int)) =
  (?(q:int).
       (int_sub:int->int->int) (x:int) (y:int) =
       (int_mul:int->int->int) (q:int) (n:int)) [2]
    by MESON_TAC [INT_MUL_SYM];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_congruent; int_divides]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Trivial consequences.                                                     *)
(* ------------------------------------------------------------------------- *)

let CONG_MOD_0 = Miz3_inline.prove
 (`(x == y) (mod (&0)) <=> (x = y)`,
  ("@binding:Examples/cong.ml:19:4:CONG_MOD_0:0", {miz|parameter x y be int;
((x:int) == (y:int))
((int_mod:int->int->int->bool) ((int_of_num:num->int)0)) =
(x:int) =
(y:int) [1] by INTEGER_TAC;
|miz}));;

let CONG_MOD_1 = Miz3_inline.prove
 (`(x == y) (mod (&1))`,
  ("@binding:Examples/cong.ml:23:4:CONG_MOD_1:0", {miz|parameter x y be int;
((x:int) == (y:int))
((int_mod:int->int->int->bool) ((int_of_num:num->int)1)) [1] by INTEGER_TAC;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Congruence is an equivalence relation.                                    *)
(* ------------------------------------------------------------------------- *)

let CONG_REFL = Miz3_inline.prove
 (`!n x. (x == x) (mod n)`,
  ("@binding:Examples/cong.ml:31:4:CONG_REFL:0", {miz|!(n:int) (x:int).
    ((x:int) == (x:int)) ((int_mod:int->int->int->bool) (n:int)) [1] by INTEGER_TAC;
|miz}));;

let CONG_SYM = Miz3_inline.prove
 (`!n x y. (x == y) (mod n) ==> (y == x) (mod n)`,
  ("@binding:Examples/cong.ml:35:4:CONG_SYM:0", {miz|!(n:int) (x:int) (y:int).
    ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int))
    ==> ((y:int) == (x:int)) ((int_mod:int->int->int->bool) (n:int)) [1] by INTEGER_TAC;
|miz}));;

let CONG_TRANS = Miz3_inline.prove
 (`!n x y z. (x == y) (mod n) /\ (y == z) (mod n) ==> (x == z) (mod n)`,
  ("@binding:Examples/cong.ml:39:4:CONG_TRANS:0", {miz|!(n:int) (x:int) (y:int) (z:int).
    ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int)) /\
    ((y:int) == (z:int)) ((int_mod:int->int->int->bool) (n:int))
    ==> ((x:int) == (z:int)) ((int_mod:int->int->int->bool) (n:int)) [1] by INTEGER_TAC;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Congruences are indeed congruences.                                       *)
(* ------------------------------------------------------------------------- *)

let CONG_ADD = Miz3_inline.prove
 (`!n x1 x2 y1 y2.
    (x1 == x2) (mod n) /\ (y1 == y2) (mod n) ==> (x1 + y1 == x2 + y2) (mod n)`,
  ("@binding:Examples/cong.ml:47:4:CONG_ADD:0", {miz|!(n:int) (x1:int) (x2:int) (y1:int) (y2:int).
    ((x1:int) == (x2:int)) ((int_mod:int->int->int->bool) (n:int)) /\
    ((y1:int) == (y2:int)) ((int_mod:int->int->int->bool) (n:int))
    ==> ((int_add:int->int->int) (x1:int) (y1:int) ==
         (int_add:int->int->int) (x2:int) (y2:int))
        ((int_mod:int->int->int->bool) (n:int)) [1] by INTEGER_TAC;
|miz}));;

let CONG_NEG = Miz3_inline.prove
 (`!n x1 x2. (x1 == x2) (mod n) ==> (--x1 == --x2) (mod n)`,
  ("@binding:Examples/cong.ml:52:4:CONG_NEG:0", {miz|!(n:int) (x1:int) (x2:int).
    ((x1:int) == (x2:int)) ((int_mod:int->int->int->bool) (n:int))
    ==> ((int_neg:int->int) (x1:int) == (int_neg:int->int) (x2:int))
        ((int_mod:int->int->int->bool) (n:int)) [1] by INTEGER_TAC;
|miz}));;

let CONG_SUB = Miz3_inline.prove
 (`!n x1 x2 y1 y2.
    (x1 == x2) (mod n) /\ (y1 == y2) (mod n) ==> (x1 - y1 == x2 - y2) (mod n)`,
  ("@binding:Examples/cong.ml:56:4:CONG_SUB:0", {miz|!(n:int) (x1:int) (x2:int) (y1:int) (y2:int).
    ((x1:int) == (x2:int)) ((int_mod:int->int->int->bool) (n:int)) /\
    ((y1:int) == (y2:int)) ((int_mod:int->int->int->bool) (n:int))
    ==> ((int_sub:int->int->int) (x1:int) (y1:int) ==
         (int_sub:int->int->int) (x2:int) (y2:int))
        ((int_mod:int->int->int->bool) (n:int)) [1] by INTEGER_TAC;
|miz}));;

let CONG_MUL = Miz3_inline.prove
 (`!n x1 x2 y1 y2.
    (x1 == x2) (mod n) /\ (y1 == y2) (mod n) ==> (x1 * y1 == x2 * y2) (mod n)`,
  ("@binding:Examples/cong.ml:61:4:CONG_MUL:0", {miz|!(n:int) (x1:int) (x2:int) (y1:int) (y2:int).
    ((x1:int) == (x2:int)) ((int_mod:int->int->int->bool) (n:int)) /\
    ((y1:int) == (y2:int)) ((int_mod:int->int->int->bool) (n:int))
    ==> ((int_mul:int->int->int) (x1:int) (y1:int) ==
         (int_mul:int->int->int) (x2:int) (y2:int))
        ((int_mod:int->int->int->bool) (n:int)) [1] by INTEGER_TAC;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Various other trivial properties of congruences.                          *)
(* ------------------------------------------------------------------------- *)

let CONG_MOD_NEG = Miz3_inline.prove
 (`!x y n. (x == y) (mod (--n)) <=> (x == y) (mod n)`,
  ("@binding:Examples/cong.ml:70:4:CONG_MOD_NEG:0", {miz|!(x:int) (y:int) (n:int).
    ((x:int) == (y:int))
    ((int_mod:int->int->int->bool) ((int_neg:int->int) (n:int))) =
    ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int)) [1] by INTEGER_TAC;
|miz}));;

let CONG_MOD_ABS = Miz3_inline.prove
 (`!x y n. (x == y) (mod (abs n)) <=> (x == y) (mod n)`,
  ("@binding:Examples/cong.ml:74:4:CONG_MOD_ABS:0", {miz|!(x:int) (y:int) (n:int).
    ((x:int) == (y:int))
    ((int_mod:int->int->int->bool) ((int_abs:int->int) (n:int))) =
    ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int)) [1]
proof
  let x y n be int;
  (int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
  ==> ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int)) =
      ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int)) [2]
  proof
    assume (int_le:int->int->bool) ((int_of_num:num->int)0) (n:int) [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [CONG_MOD_NEG]),3;
  ~(int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
  ==> ((x:int) == (y:int))
      ((int_mod:int->int->int->bool) ((int_neg:int->int) (n:int))) =
      ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int)) [4]
  proof
    assume ~(int_le:int->int->bool) ((int_of_num:num->int)0) (n:int) [5];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [CONG_MOD_NEG]),5;
  ((x:int) == (y:int))
  ((int_mod:int->int->int->bool)
  (if (int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
   then (n:int)
   else (int_neg:int->int) (n:int))) =
  ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int)) [6]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_ABS]),6;
|miz}));;

let CONG_MULTIPLE = Miz3_inline.prove
 (`!m n. (m * n == &0) (mod n)`,
  ("@binding:Examples/cong.ml:79:4:CONG_MULTIPLE:0", {miz|!(m:int) (n:int).
    ((int_mul:int->int->int) (m:int) (n:int) == (int_of_num:num->int)0)
    ((int_mod:int->int->int->bool) (n:int)) [1] by INTEGER_TAC;
|miz}));;

let CONG_SELF = Miz3_inline.prove
 (`!n. (n == &0) (mod n)`,
  ("@binding:Examples/cong.ml:83:4:CONG_SELF:0", {miz|!(n:int).
    ((n:int) == (int_of_num:num->int)0)
    ((int_mod:int->int->int->bool) (n:int)) [1] by INTEGER_TAC;
|miz}));;

let CONG_SELF_ABS = Miz3_inline.prove
 (`!n. (abs(n) == &0) (mod n)`,
  ("@binding:Examples/cong.ml:87:4:CONG_SELF_ABS:0", {miz|!(n:int).
    ((int_abs:int->int) (n:int) == (int_of_num:num->int)0)
    ((int_mod:int->int->int->bool) (n:int)) [1]
proof
  !(n:int).
      ((int_abs:int->int) (n:int) == (int_of_num:num->int)0)
      ((int_mod:int->int->int->bool) ((int_abs:int->int) (n:int))) [2]
    by REWRITE_TAC [CONG_SELF];
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM CONG_MOD_ABS]),2;
|miz}));;

let CONG_MOD_1 = Miz3_inline.prove
 (`(x == y) (mod &1)`,
  ("@binding:Examples/cong.ml:91:4:CONG_MOD_1:0", {miz|parameter x y be int;
((x:int) == (y:int))
((int_mod:int->int->int->bool) ((int_of_num:num->int)1)) [1] by INTEGER_TAC;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Can choose a representative, either positive or with minimal magnitude.   *)
(* ------------------------------------------------------------------------- *)

let CONG_REP_POS_POS = Miz3_inline.prove
 (`!n x. &0 <= x /\ ~(n = &0)
         ==> ?y. &0 <= y /\ y < abs(n) /\ (x == y) (mod n)`,
  ("@binding:Examples/cong.ml:99:4:CONG_REP_POS_POS:0", {miz|!(n:int) (x:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
    ~((n:int) = (int_of_num:num->int)0)
    ==> (?(y:int).
             (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int) /\
             (int_lt:int->int->bool) (y:int)
             ((int_abs:int->int) (n:int)) /\
             ((x:int) == (y:int))
             ((int_mod:int->int->int->bool) (n:int))) [1]
proof
  !(k:num) (n:int).
      ~((n:int) = (int_of_num:num->int)0)
      ==> (?(y:int).
               (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int) /\
               (int_lt:int->int->bool) (y:int)
               ((int_abs:int->int) (n:int)) /\
               ((int_of_num:num->int)(k:num) == (y:int))
               ((int_mod:int->int->int->bool) (n:int))) [2]
  proof
    let k be num;
    let n be int;
    !(n:num).
        ~((int_of_num:num->int)(n:num) = (int_of_num:num->int)0)
        ==> (?(y:int).
                 (int_le:int->int->bool) ((int_of_num:num->int)0)
                 (y:int) /\
                 (int_lt:int->int->bool) (y:int)
                 ((int_of_num:num->int)(n:num)) /\
                 ((int_of_num:num->int)(k:num) == (y:int))
                 ((int_mod:int->int->int->bool)
                 ((int_of_num:num->int)(n:num)))) [3]
    proof
      let n be num;
      ~((n:num) = 0)
      ==> (?(y:int).
               (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int) /\
               (int_lt:int->int->bool) (y:int)
               ((int_of_num:num->int)(n:num)) /\
               ((int_of_num:num->int)(k:num) == (y:int))
               ((int_mod:int->int->int->bool)
               ((int_of_num:num->int)(n:num)))) [4]
      proof
        assume ~((n:num) = 0) [5];
        (k:num) = (k:num) DIV (n:num) * (n:num) + (k:num) MOD (n:num) [6]
          by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [DIVISION]),5;
        (int_of_num:num->int)(k:num) =
        (int_add:int->int->int)
        ((int_mul:int->int->int)
         ((int_of_num:num->int)((k:num) DIV (n:num)))
        ((int_of_num:num->int)(n:num)))
        ((int_of_num:num->int)((k:num) MOD (n:num))) [7]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_OF_NUM_MUL; INT_OF_NUM_ADD; INT_OF_NUM_EQ]),5,6;
        (int_sub:int->int->int) ((int_of_num:num->int)(k:num))
        ((int_of_num:num->int)((k:num) MOD (n:num))) =
        (int_mul:int->int->int)
        ((int_of_num:num->int)((k:num) DIV (n:num)))
        ((int_of_num:num->int)(n:num)) [8]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_ARITH (parse_term "(x - y = z) <=> (x = z + y)")]),5,7;
        ?(q:int).
            (int_sub:int->int->int) ((int_of_num:num->int)(k:num))
            ((int_of_num:num->int)((k:num) MOD (n:num))) =
            (int_mul:int->int->int) (q:int)
            ((int_of_num:num->int)(n:num)) [9]
          by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "&(k DIV n)")),5,8;
        0 <= (k:num) MOD (n:num) /\
        (k:num) MOD (n:num) < (n:num) /\
        (?(q:int).
             (int_sub:int->int->int) ((int_of_num:num->int)(k:num))
             ((int_of_num:num->int)((k:num) MOD (n:num))) =
             (int_mul:int->int->int) (q:int)
             ((int_of_num:num->int)(n:num))) [10]
          by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [DIVISION; LE_0]),5,9;
        (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((int_of_num:num->int)((k:num) MOD (n:num))) /\
        (int_lt:int->int->bool)
        ((int_of_num:num->int)((k:num) MOD (n:num)))
        ((int_of_num:num->int)(n:num)) /\
        ((int_of_num:num->int)(k:num) ==
         (int_of_num:num->int)((k:num) MOD (n:num)))
        ((int_mod:int->int->int->bool) ((int_of_num:num->int)(n:num))) [11]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [CONG; INT_OF_NUM_LE; INT_OF_NUM_LT]),5,10;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "&(k MOD n)")),5,11;
    qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_OF_NUM_EQ]),4;
    !(n:int).
        (int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
        ==> ~((n:int) = (int_of_num:num->int)0)
        ==> (?(y:int).
                 (int_le:int->int->bool) ((int_of_num:num->int)0)
                 (y:int) /\
                 (int_lt:int->int->bool) (y:int) (n:int) /\
                 ((int_of_num:num->int)(k:num) == (y:int))
                 ((int_mod:int->int->int->bool) (n:int))) [12]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM INT_FORALL_POS]),3;
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_abs:int->int) (n:int))
    ==> ~((int_abs:int->int) (n:int) = (int_of_num:num->int)0)
    ==> (?(y:int).
             (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int) /\
             (int_lt:int->int->bool) (y:int)
             ((int_abs:int->int) (n:int)) /\
             ((int_of_num:num->int)(k:num) == (y:int))
             ((int_mod:int->int->int->bool)
             ((int_abs:int->int) (n:int)))) [13]
      by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "abs n"), (parse_term "n:int"))),12;
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_abs:int->int) (n:int))
    ==> ~((n:int) = (int_of_num:num->int)0)
    ==> (?(y:int).
             (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int) /\
             (int_lt:int->int->bool) (y:int)
             ((int_abs:int->int) (n:int)) /\
             ((int_of_num:num->int)(k:num) == (y:int))
             ((int_mod:int->int->int->bool)
             ((int_abs:int->int) (n:int)))) [14]
      by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [INT_ARITH (parse_term "(n = &0) <=> (abs n = &0)")]),13;
    ~((n:int) = (int_of_num:num->int)0)
    ==> (?(y:int).
             (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int) /\
             (int_lt:int->int->bool) (y:int)
             ((int_abs:int->int) (n:int)) /\
             ((int_of_num:num->int)(k:num) == (y:int))
             ((int_mod:int->int->int->bool)
             ((int_abs:int->int) (n:int)))) [15]
      by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPEC (parse_term "n:int") INT_ABS_POS)),14;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM CONG_MOD_ABS]),15;
  !(n:int) (n':num).
      ~((n:int) = (int_of_num:num->int)0)
      ==> (?(y:int).
               (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int) /\
               (int_lt:int->int->bool) (y:int)
               ((int_abs:int->int) (n:int)) /\
               ((int_of_num:num->int)(n':num) == (y:int))
               ((int_mod:int->int->int->bool) (n:int))) [16]
    by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "n:int"; parse_term "k:num"]),2;
  !(n:int) (x:int).
      (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int)
      ==> ~((n:int) = (int_of_num:num->int)0)
      ==> (?(y:int).
               (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int) /\
               (int_lt:int->int->bool) (y:int)
               ((int_abs:int->int) (n:int)) /\
               ((x:int) == (y:int))
               ((int_mod:int->int->int->bool) (n:int))) [17]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM INT_FORALL_POS]),16;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ]),17;
|miz}));;

let CONG_REP_POS = Miz3_inline.prove
 (`!n x. ~(n = &0) ==> ?y. &0 <= y /\ y < abs(n) /\ (x == y) (mod n)`,
  ("@binding:Examples/cong.ml:117:4:CONG_REP_POS:0", {miz|!(n:int) (x:int).
    ~((n:int) = (int_of_num:num->int)0)
    ==> (?(y:int).
             (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int) /\
             (int_lt:int->int->bool) (y:int)
             ((int_abs:int->int) (n:int)) /\
             ((x:int) == (y:int))
             ((int_mod:int->int->int->bool) (n:int))) [1]
proof
  !(x:int) (n:int).
      ~((n:int) = (int_of_num:num->int)0)
      ==> (?(y:int).
               (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int) /\
               (int_lt:int->int->bool) (y:int)
               ((int_abs:int->int) (n:int)) /\
               ((x:int) == (y:int))
               ((int_mod:int->int->int->bool) (n:int))) [2]
  proof
    let x n be int;
    assume ~((n:int) = (int_of_num:num->int)0) [3];
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int)
    ==> (?(y:int).
             (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int) /\
             (int_lt:int->int->bool) (y:int)
             ((int_abs:int->int) (n:int)) /\
             ((x:int) == (y:int))
             ((int_mod:int->int->int->bool) (n:int))) [4]
    proof
      assume (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) [5];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [CONG_REP_POS_POS]),3,5;
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_neg:int->int) (x:int))
    ==> (?(y:int).
             (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int) /\
             (int_lt:int->int->bool) (y:int)
             ((int_abs:int->int) (n:int)) /\
             ((x:int) == (y:int))
             ((int_mod:int->int->int->bool) (n:int))) [6]
    proof
      assume (int_le:int->int->bool) ((int_of_num:num->int)0)
             ((int_neg:int->int) (x:int)) [7];
      !(y:int).
          ((int_neg:int->int) (x:int) == (y:int))
          ((int_mod:int->int->int->bool) (n:int))
          ==> (int_lt:int->int->bool) (y:int)
              ((int_abs:int->int) (n:int))
          ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int)
          ==> (?(y':int).
                   (int_le:int->int->bool) ((int_of_num:num->int)0)
                   (y':int) /\
                   (int_lt:int->int->bool) (y':int)
                   ((int_abs:int->int) (n:int)) /\
                   ((x:int) == (y':int))
                   ((int_mod:int->int->int->bool) (n:int))) [8]
      proof
        let y be int;
        assume ((int_neg:int->int) (x:int) == (y:int))
               ((int_mod:int->int->int->bool) (n:int)) [9];
        assume (int_lt:int->int->bool) (y:int)
               ((int_abs:int->int) (n:int)) [10];
        assume (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int) [11];
        (y:int) = (int_of_num:num->int)0
        ==> (?(y':int).
                 (int_le:int->int->bool) ((int_of_num:num->int)0)
                 (y':int) /\
                 (int_lt:int->int->bool) (y':int)
                 ((int_abs:int->int) (n:int)) /\
                 ((x:int) == (y':int))
                 ((int_mod:int->int->int->bool) (n:int))) [12]
        proof
          assume (y:int) = (int_of_num:num->int)0 [13];
          ((int_neg:int->int) ((int_neg:int->int) (x:int)) ==
           (int_neg:int->int) (y:int))
          ((int_mod:int->int->int->bool) (n:int))
          ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int) /\
              (int_lt:int->int->bool) (y:int)
              ((int_abs:int->int) (n:int)) /\
              ((x:int) == (y:int))
              ((int_mod:int->int->int->bool) (n:int)) [14]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [INT_NEG_0; INT_NEG_NEG]),3,7,11,10,9,13;
          (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int) /\
          (int_lt:int->int->bool) (y:int) ((int_abs:int->int) (n:int)) /\
          ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int)) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP CONG_NEG))),3,7,11,10,9,13,14;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "y:int")),3,7,11,10,9,13,15;
        ~((y:int) = (int_of_num:num->int)0)
        ==> (?(y':int).
                 (int_le:int->int->bool) ((int_of_num:num->int)0)
                 (y':int) /\
                 (int_lt:int->int->bool) (y':int)
                 ((int_abs:int->int) (n:int)) /\
                 ((x:int) == (y':int))
                 ((int_mod:int->int->int->bool) (n:int))) [16]
        proof
          assume ~((y:int) = (int_of_num:num->int)0) [17];
          ((int_add:int->int->int) ((int_abs:int->int) (n:int))
           ((int_neg:int->int) (y:int)) ==
           (x:int))
          ((int_mod:int->int->int->bool) (n:int))
          ==> ((x:int) ==
               (int_sub:int->int->int) ((int_abs:int->int) (n:int))
               (y:int))
              ((int_mod:int->int->int->bool) (n:int)) [18]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (MESON_TAC [INT_ARITH (parse_term "x + --y = x - y"); CONG_SYM]),3,7,11,10,9,17;
          ((int_add:int->int->int) ((int_abs:int->int) (n:int))
           ((int_neg:int->int) (y:int)) ==
           (int_add:int->int->int) ((int_of_num:num->int)0)
           ((int_neg:int->int) ((int_neg:int->int) (x:int))))
          ((int_mod:int->int->int->bool) (n:int))
          ==> ((x:int) ==
               (int_sub:int->int->int) ((int_abs:int->int) (n:int))
               (y:int))
              ((int_mod:int->int->int->bool) (n:int)) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INT_NEG_NEG; INT_ADD_LID]),3,7,11,10,9,17,18;
          ((int_abs:int->int) (n:int) == (int_of_num:num->int)0)
          ((int_mod:int->int->int->bool) (n:int)) /\
          ((int_neg:int->int) (y:int) ==
           (int_neg:int->int) ((int_neg:int->int) (x:int)))
          ((int_mod:int->int->int->bool) (n:int))
          ==> ((x:int) ==
               (int_sub:int->int->int) ((int_abs:int->int) (n:int))
               (y:int))
              ((int_mod:int->int->int->bool) (n:int)) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP CONG_ADD))),3,7,11,10,9,17,19;
          ((int_abs:int->int) (n:int) == (int_of_num:num->int)0)
          ((int_mod:int->int->int->bool) ((int_abs:int->int) (n:int))) /\
          ((int_neg:int->int) (y:int) ==
           (int_neg:int->int) ((int_neg:int->int) (x:int)))
          ((int_mod:int->int->int->bool) (n:int))
          ==> ((x:int) ==
               (int_sub:int->int->int) ((int_abs:int->int) (n:int))
               (y:int))
              ((int_mod:int->int->int->bool) (n:int)) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONG_MOD_ABS]),3,7,11,10,9,17,20;
          ((int_neg:int->int) (y:int) ==
           (int_neg:int->int) ((int_neg:int->int) (x:int)))
          ((int_mod:int->int->int->bool) (n:int))
          ==> ((x:int) ==
               (int_sub:int->int->int) ((int_abs:int->int) (n:int))
               (y:int))
              ((int_mod:int->int->int->bool) (n:int)) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (CONJ (SPEC (parse_term "abs n") CONG_SELF)))),3,7,11,10,9,17,21;
          ((int_neg:int->int) ((int_neg:int->int) (x:int)) ==
           (int_neg:int->int) (y:int))
          ((int_mod:int->int->int->bool) (n:int))
          ==> ((x:int) ==
               (int_sub:int->int->int) ((int_abs:int->int) (n:int))
               (y:int))
              ((int_mod:int->int->int->bool) (n:int)) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP CONG_SYM))),3,7,11,10,9,17,22;
          ((x:int) ==
           (int_sub:int->int->int) ((int_abs:int->int) (n:int)) (y:int))
          ((int_mod:int->int->int->bool) (n:int)) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP CONG_NEG))),3,7,11,10,9,17,23;
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          ((int_sub:int->int->int) ((int_abs:int->int) (n:int))
          (y:int)) /\
          (int_lt:int->int->bool)
          ((int_sub:int->int->int) ((int_abs:int->int) (n:int))
          (y:int))
          ((int_abs:int->int) (n:int)) /\
          ((x:int) ==
           (int_sub:int->int->int) ((int_abs:int->int) (n:int)) (y:int))
          ((int_mod:int->int->int->bool) (n:int)) [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [INT_ARITH (parse_term "y < abs(n) ==> &0 <= abs(n) - y");
  INT_ARITH (parse_term "&0 <= y /\\ ~(y = &0) ==> abs(n) - y < abs(n)")]),3,7,11,10,9,17,24;
          ?(y:int).
              (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int) /\
              (int_lt:int->int->bool) (y:int)
              ((int_abs:int->int) (n:int)) /\
              ((x:int) == (y:int))
              ((int_mod:int->int->int->bool) (n:int)) [26]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "abs(n) - y")),3,7,11,10,9,17,25;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ALL_TAC),3,7,11,10,9,17,26;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "y = &0")),3,7,11,10,9,12,16;
      (?(y:int).
           (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int) /\
           (int_lt:int->int->bool) (y:int) ((int_abs:int->int) (n:int)) /\
           ((int_neg:int->int) (x:int) == (y:int))
           ((int_mod:int->int->int->bool) (n:int)))
      ==> (?(y:int).
               (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int) /\
               (int_lt:int->int->bool) (y:int)
               ((int_abs:int->int) (n:int)) /\
               ((x:int) == (y:int))
               ((int_mod:int->int->int->bool) (n:int))) [27]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "y:int") STRIP_ASSUME_TAC)),3,7,8;
      ((int_le:int->int->bool) ((int_of_num:num->int)0)
       ((int_neg:int->int) (x:int)) /\
       ~((n:int) = (int_of_num:num->int)0)
       ==> (?(y:int).
                (int_le:int->int->bool) ((int_of_num:num->int)0)
                (y:int) /\
                (int_lt:int->int->bool) (y:int)
                ((int_abs:int->int) (n:int)) /\
                ((int_neg:int->int) (x:int) == (y:int))
                ((int_mod:int->int->int->bool) (n:int))))
      ==> (?(y:int).
               (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int) /\
               (int_lt:int->int->bool) (y:int)
               ((int_abs:int->int) (n:int)) /\
               ((x:int) == (y:int))
               ((int_mod:int->int->int->bool) (n:int))) [28]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,7,27;
      ?(y:int).
          (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int) /\
          (int_lt:int->int->bool) (y:int) ((int_abs:int->int) (n:int)) /\
          ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int)) [29]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPECL [parse_term "n:int"; parse_term "--x"] CONG_REP_POS_POS)),3,7,28;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [CONG_REP_POS_POS]),3,7,29;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (DISJ_CASES_TAC (INT_ARITH (parse_term "&0 <= x \\/ &0 <= --x"))),3,4,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let CONG_REP_MIN = Miz3_inline.prove
 (`!n x. ~(n = &0)
         ==> ?y. --(abs n) <= &2 * y /\ &2 * y < abs n /\ (x == y) (mod n)`,
  ("@binding:Examples/cong.ml:141:4:CONG_REP_MIN:0", {miz|!(n:int) (x:int).
    ~((n:int) = (int_of_num:num->int)0)
    ==> (?(y:int).
             (int_le:int->int->bool)
             ((int_neg:int->int) ((int_abs:int->int) (n:int)))
             ((int_mul:int->int->int) ((int_of_num:num->int)2) (y:int)) /\
             (int_lt:int->int->bool)
             ((int_mul:int->int->int) ((int_of_num:num->int)2) (y:int))
             ((int_abs:int->int) (n:int)) /\
             ((x:int) == (y:int))
             ((int_mod:int->int->int->bool) (n:int))) [1]
proof
  !(x:int) (n:int).
      ~((n:int) = (int_of_num:num->int)0)
      ==> (?(y:int).
               (int_le:int->int->bool)
               ((int_neg:int->int) ((int_abs:int->int) (n:int)))
               ((int_mul:int->int->int) ((int_of_num:num->int)2)
               (y:int)) /\
               (int_lt:int->int->bool)
               ((int_mul:int->int->int) ((int_of_num:num->int)2)
               (y:int))
               ((int_abs:int->int) (n:int)) /\
               ((x:int) == (y:int))
               ((int_mod:int->int->int->bool) (n:int))) [2]
  proof
    let x n be int;
    assume ~((n:int) = (int_of_num:num->int)0) [3];
    !(y:int).
        ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int))
        ==> (int_lt:int->int->bool) (y:int)
            ((int_abs:int->int) (n:int))
        ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int)
        ==> (?(y':int).
                 (int_le:int->int->bool)
                 ((int_neg:int->int) ((int_abs:int->int) (n:int)))
                 ((int_mul:int->int->int) ((int_of_num:num->int)2)
                 (y':int)) /\
                 (int_lt:int->int->bool)
                 ((int_mul:int->int->int) ((int_of_num:num->int)2)
                 (y':int))
                 ((int_abs:int->int) (n:int)) /\
                 ((x:int) == (y':int))
                 ((int_mod:int->int->int->bool) (n:int))) [4]
    proof
      let y be int;
      assume ((x:int) == (y:int))
             ((int_mod:int->int->int->bool) (n:int)) [5];
      assume (int_lt:int->int->bool) (y:int)
             ((int_abs:int->int) (n:int)) [6];
      assume (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int) [7];
      (int_lt:int->int->bool)
      ((int_mul:int->int->int) ((int_of_num:num->int)2) (y:int))
      ((int_abs:int->int) (n:int))
      ==> (int_le:int->int->bool)
          ((int_neg:int->int) ((int_abs:int->int) (n:int)))
          ((int_mul:int->int->int) ((int_of_num:num->int)2) (y:int))
      ==> (?(y':int).
               (int_le:int->int->bool)
               ((int_neg:int->int) ((int_abs:int->int) (n:int)))
               ((int_mul:int->int->int) ((int_of_num:num->int)2)
               (y':int)) /\
               (int_lt:int->int->bool)
               ((int_mul:int->int->int) ((int_of_num:num->int)2)
               (y':int))
               ((int_abs:int->int) (n:int)) /\
               ((x:int) == (y':int))
               ((int_mod:int->int->int->bool) (n:int))) [8]
      proof
        assume (int_lt:int->int->bool)
               ((int_mul:int->int->int) ((int_of_num:num->int)2)
               (y:int))
               ((int_abs:int->int) (n:int)) [9];
        assume (int_le:int->int->bool)
               ((int_neg:int->int) ((int_abs:int->int) (n:int)))
               ((int_mul:int->int->int) ((int_of_num:num->int)2)
               (y:int)) [10];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [CONG_REP_POS; INT_LT_IMP_LE]),3,7,6,5,10,9;
      (int_lt:int->int->bool)
      ((int_mul:int->int->int) ((int_of_num:num->int)2)
      ((int_sub:int->int->int) (y:int) ((int_abs:int->int) (n:int))))
      ((int_abs:int->int) (n:int))
      ==> (int_le:int->int->bool)
          ((int_neg:int->int) ((int_abs:int->int) (n:int)))
          ((int_mul:int->int->int) ((int_of_num:num->int)2)
          ((int_sub:int->int->int) (y:int)
          ((int_abs:int->int) (n:int))))
      ==> (?(y':int).
               (int_le:int->int->bool)
               ((int_neg:int->int) ((int_abs:int->int) (n:int)))
               ((int_mul:int->int->int) ((int_of_num:num->int)2)
               (y':int)) /\
               (int_lt:int->int->bool)
               ((int_mul:int->int->int) ((int_of_num:num->int)2)
               (y':int))
               ((int_abs:int->int) (n:int)) /\
               ((x:int) == (y':int))
               ((int_mod:int->int->int->bool) (n:int))) [11]
      proof
        assume (int_lt:int->int->bool)
               ((int_mul:int->int->int) ((int_of_num:num->int)2)
               ((int_sub:int->int->int) (y:int)
               ((int_abs:int->int) (n:int))))
               ((int_abs:int->int) (n:int)) [12];
        assume (int_le:int->int->bool)
               ((int_neg:int->int) ((int_abs:int->int) (n:int)))
               ((int_mul:int->int->int) ((int_of_num:num->int)2)
               ((int_sub:int->int->int) (y:int)
               ((int_abs:int->int) (n:int)))) [13];
        ((int_sub:int->int->int) (x:int) ((int_of_num:num->int)0) ==
         (int_sub:int->int->int) (y:int) ((int_abs:int->int) (n:int)))
        ((int_mod:int->int->int->bool) (n:int))
        ==> ((x:int) ==
             (int_sub:int->int->int) (y:int)
             ((int_abs:int->int) (n:int)))
            ((int_mod:int->int->int->bool) (n:int)) [14]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [INT_ARITH (parse_term "x - &0 = x")]),3,7,6,13,12;
        ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int)) /\
        ((int_of_num:num->int)0 == (int_abs:int->int) (n:int))
        ((int_mod:int->int->int->bool) (n:int))
        ==> ((x:int) ==
             (int_sub:int->int->int) (y:int)
             ((int_abs:int->int) (n:int)))
            ((int_mod:int->int->int->bool) (n:int)) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP CONG_SUB))),3,7,6,13,12,14;
        ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int))
        ==> ((int_of_num:num->int)0 == (int_abs:int->int) (n:int))
            ((int_mod:int->int->int->bool) (n:int))
        ==> ((x:int) ==
             (int_sub:int->int->int) (y:int)
             ((int_abs:int->int) (n:int)))
            ((int_mod:int->int->int->bool) (n:int)) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMP_IMP]),3,7,6,13,12,15;
        ((int_of_num:num->int)0 == (int_abs:int->int) (n:int))
        ((int_mod:int->int->int->bool) (n:int))
        ==> ((x:int) ==
             (int_sub:int->int->int) (y:int)
             ((int_abs:int->int) (n:int)))
            ((int_mod:int->int->int->bool) (n:int)) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(x == y) (mod n)")),3,7,6,5,13,12,16;
        ((int_abs:int->int) (n:int) == (int_of_num:num->int)0)
        ((int_mod:int->int->int->bool) (n:int))
        ==> ((x:int) ==
             (int_sub:int->int->int) (y:int)
             ((int_abs:int->int) (n:int)))
            ((int_mod:int->int->int->bool) (n:int)) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP CONG_SYM))),3,7,6,5,13,12,17;
        ((x:int) ==
         (int_sub:int->int->int) (y:int) ((int_abs:int->int) (n:int)))
        ((int_mod:int->int->int->bool) (n:int)) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "n:int") CONG_SELF_ABS)),3,7,6,5,13,12,18;
        (int_le:int->int->bool)
        ((int_neg:int->int) ((int_abs:int->int) (n:int)))
        ((int_mul:int->int->int) ((int_of_num:num->int)2)
        ((int_sub:int->int->int) (y:int) ((int_abs:int->int) (n:int)))) /\
        (int_lt:int->int->bool)
        ((int_mul:int->int->int) ((int_of_num:num->int)2)
        ((int_sub:int->int->int) (y:int) ((int_abs:int->int) (n:int))))
        ((int_abs:int->int) (n:int)) /\
        ((x:int) ==
         (int_sub:int->int->int) (y:int) ((int_abs:int->int) (n:int)))
        ((int_mod:int->int->int->bool) (n:int)) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,7,6,5,13,12,19;
        ?(y:int).
            (int_le:int->int->bool)
            ((int_neg:int->int) ((int_abs:int->int) (n:int)))
            ((int_mul:int->int->int) ((int_of_num:num->int)2) (y:int)) /\
            (int_lt:int->int->bool)
            ((int_mul:int->int->int) ((int_of_num:num->int)2) (y:int))
            ((int_abs:int->int) (n:int)) /\
            ((x:int) == (y:int))
            ((int_mod:int->int->int->bool) (n:int)) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "y - abs(n)")),3,7,6,5,13,12,20;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ALL_TAC),3,7,6,5,13,12,21;
      (int_le:int->int->bool)
      ((int_neg:int->int) ((int_abs:int->int) (n:int)))
      ((int_mul:int->int->int) ((int_of_num:num->int)2) (y:int)) /\
      (int_lt:int->int->bool)
      ((int_mul:int->int->int) ((int_of_num:num->int)2) (y:int))
      ((int_abs:int->int) (n:int)) \/
      (int_le:int->int->bool)
      ((int_neg:int->int) ((int_abs:int->int) (n:int)))
      ((int_mul:int->int->int) ((int_of_num:num->int)2)
      ((int_sub:int->int->int) (y:int) ((int_abs:int->int) (n:int)))) /\
      (int_lt:int->int->bool)
      ((int_mul:int->int->int) ((int_of_num:num->int)2)
      ((int_sub:int->int->int) (y:int) ((int_abs:int->int) (n:int))))
      ((int_abs:int->int) (n:int))
      ==> (?(y':int).
               (int_le:int->int->bool)
               ((int_neg:int->int) ((int_abs:int->int) (n:int)))
               ((int_mul:int->int->int) ((int_of_num:num->int)2)
               (y':int)) /\
               (int_lt:int->int->bool)
               ((int_mul:int->int->int) ((int_of_num:num->int)2)
               (y':int))
               ((int_abs:int->int) (n:int)) /\
               ((x:int) == (y':int))
               ((int_mod:int->int->int->bool) (n:int))) [22]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (STRIP_TAC),3,7,6,5,8,11;
      ((int_le:int->int->bool) ((int_of_num:num->int)0) (y:int) /\
       (int_lt:int->int->bool) (y:int) ((int_abs:int->int) (n:int))
       ==> (int_le:int->int->bool)
           ((int_neg:int->int) ((int_abs:int->int) (n:int)))
           ((int_mul:int->int->int) ((int_of_num:num->int)2) (y:int)) /\
           (int_lt:int->int->bool)
           ((int_mul:int->int->int) ((int_of_num:num->int)2) (y:int))
           ((int_abs:int->int) (n:int)) \/
           (int_le:int->int->bool)
           ((int_neg:int->int) ((int_abs:int->int) (n:int)))
           ((int_mul:int->int->int) ((int_of_num:num->int)2)
           ((int_sub:int->int->int) (y:int)
           ((int_abs:int->int) (n:int)))) /\
           (int_lt:int->int->bool)
           ((int_mul:int->int->int) ((int_of_num:num->int)2)
           ((int_sub:int->int->int) (y:int)
           ((int_abs:int->int) (n:int))))
           ((int_abs:int->int) (n:int)))
      ==> (?(y':int).
               (int_le:int->int->bool)
               ((int_neg:int->int) ((int_abs:int->int) (n:int)))
               ((int_mul:int->int->int) ((int_of_num:num->int)2)
               (y':int)) /\
               (int_lt:int->int->bool)
               ((int_mul:int->int->int) ((int_of_num:num->int)2)
               (y':int))
               ((int_abs:int->int) (n:int)) /\
               ((x:int) == (y':int))
               ((int_mod:int->int->int->bool) (n:int))) [23]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,7,6,5,22;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (INT_ARITH
     (parse_term
        "&0 <= y /\\ y < abs n\n    ==> --(abs n) <= &2 * y /\\ &2 * y < abs(n) \\/\n        --(abs n) <= &2 * (y - abs(n)) /\\ &2 * (y - abs(n)) < abs(n)"))),3,7,6,5,23;
    (!(x':int).
         ?(y:int).
             (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int) /\
             (int_lt:int->int->bool) (y:int)
             ((int_abs:int->int) (n:int)) /\
             ((x':int) == (y:int))
             ((int_mod:int->int->int->bool) (n:int)))
    ==> (?(y:int).
             (int_le:int->int->bool)
             ((int_neg:int->int) ((int_abs:int->int) (n:int)))
             ((int_mul:int->int->int) ((int_of_num:num->int)2) (y:int)) /\
             (int_lt:int->int->bool)
             ((int_mul:int->int->int) ((int_of_num:num->int)2) (y:int))
             ((int_abs:int->int) (n:int)) /\
             ((x:int) == (y:int))
             ((int_mod:int->int->int->bool) (n:int))) [24] by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  ((o) (X_CHOOSE_THEN (parse_term "y:int") STRIP_ASSUME_TAC)
     (SPEC (parse_term "x:int")))),3,4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP CONG_REP_POS))),3,24;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let CONG_REP_MIN_ABS = Miz3_inline.prove
 (`!n x. ~(n = &0) ==> ?y. &2 * abs(y) <= abs(n) /\ (x == y) (mod n)`,
  ("@binding:Examples/cong.ml:160:4:CONG_REP_MIN_ABS:0", {miz|!(n:int) (x:int).
    ~((n:int) = (int_of_num:num->int)0)
    ==> (?(y:int).
             (int_le:int->int->bool)
             ((int_mul:int->int->int) ((int_of_num:num->int)2)
             ((int_abs:int->int) (y:int)))
             ((int_abs:int->int) (n:int)) /\
             ((x:int) == (y:int))
             ((int_mod:int->int->int->bool) (n:int))) [1]
proof
  !(x:int) (n:int).
      ~((n:int) = (int_of_num:num->int)0)
      ==> (?(y:int).
               (int_le:int->int->bool)
               ((int_mul:int->int->int) ((int_of_num:num->int)2)
               ((int_abs:int->int) (y:int)))
               ((int_abs:int->int) (n:int)) /\
               ((x:int) == (y:int))
               ((int_mod:int->int->int->bool) (n:int))) [2]
  proof
    let x n be int;
    !(y:int).
    (int_le:int->int->bool)
    ((int_neg:int->int) ((int_abs:int->int) (n:int)))
    ((int_mul:int->int->int) ((int_of_num:num->int)2) (y:int)) /\
    (int_lt:int->int->bool)
    ((int_mul:int->int->int) ((int_of_num:num->int)2) (y:int))
    ((int_abs:int->int) (n:int)) /\
    ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int))
    ==> (int_le:int->int->bool)
        ((int_mul:int->int->int) ((int_of_num:num->int)2)
        ((int_abs:int->int) (y:int)))
        ((int_abs:int->int) (n:int)) [3] by INT_ARITH_TAC;
    !(y:int).
        (int_le:int->int->bool)
        ((int_neg:int->int) ((int_abs:int->int) (n:int)))
        ((int_mul:int->int->int) ((int_of_num:num->int)2) (y:int)) /\
        (int_lt:int->int->bool)
        ((int_mul:int->int->int) ((int_of_num:num->int)2) (y:int))
        ((int_abs:int->int) (n:int)) /\
        ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int))
        ==> (int_le:int->int->bool)
            ((int_mul:int->int->int) ((int_of_num:num->int)2)
            ((int_abs:int->int) (y:int)))
            ((int_abs:int->int) (n:int)) /\
            ((x:int) == (y:int))
            ((int_mod:int->int->int->bool) (n:int)) [4]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC []),3;
    (?(y:int).
         (int_le:int->int->bool)
         ((int_neg:int->int) ((int_abs:int->int) (n:int)))
         ((int_mul:int->int->int) ((int_of_num:num->int)2) (y:int)) /\
         (int_lt:int->int->bool)
         ((int_mul:int->int->int) ((int_of_num:num->int)2) (y:int))
         ((int_abs:int->int) (n:int)) /\
         ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int)))
    ==> (?(y:int).
             (int_le:int->int->bool)
             ((int_mul:int->int->int) ((int_of_num:num->int)2)
             ((int_abs:int->int) (y:int)))
             ((int_abs:int->int) (n:int)) /\
             ((x:int) == (y:int))
             ((int_mod:int->int->int->bool) (n:int))) [5]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MONO_EXISTS),4;
    (!(x':int).
         ?(y:int).
             (int_le:int->int->bool)
             ((int_neg:int->int) ((int_abs:int->int) (n:int)))
             ((int_mul:int->int->int) ((int_of_num:num->int)2) (y:int)) /\
             (int_lt:int->int->bool)
             ((int_mul:int->int->int) ((int_of_num:num->int)2) (y:int))
             ((int_abs:int->int) (n:int)) /\
             ((x':int) == (y:int))
             ((int_mod:int->int->int->bool) (n:int)))
    ==> (?(y:int).
             (int_le:int->int->bool)
             ((int_mul:int->int->int) ((int_of_num:num->int)2)
             ((int_abs:int->int) (y:int)))
             ((int_abs:int->int) (n:int)) /\
             ((x:int) == (y:int))
             ((int_mod:int->int->int->bool) (n:int))) [6]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "x:int")))),5;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP CONG_REP_MIN))),6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

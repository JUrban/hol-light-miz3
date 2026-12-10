(* ========================================================================= *)
(* Basic divisibility notions over the integers.                             *)
(*                                                                           *)
(* This is similar to stuff in Library/prime.ml etc. for natural numbers.    *)
(* ========================================================================= *)

prioritize_int();;

(* ------------------------------------------------------------------------- *)
(* Basic properties of divisibility.                                         *)
(* ------------------------------------------------------------------------- *)

let INT_DIVIDES_REFL = (Miz3_inline.theorem "@binding:Library/integer.ml:13:4:INT_DIVIDES_REFL:0" {miz|!(d:int). (int_divides:int->int->bool) (d:int) (d:int) [1] by ACCEPT_TAC (INTEGER_RULE (parse_term "!d. d divides d"));
|miz});;

let INT_DIVIDES_TRANS = (Miz3_inline.theorem "@binding:Library/integer.ml:16:4:INT_DIVIDES_TRANS:0" {miz|!(x:int) (y:int) (z:int).
    (int_divides:int->int->bool) (x:int) (y:int) /\
    (int_divides:int->int->bool) (y:int) (z:int)
    ==> (int_divides:int->int->bool) (x:int) (z:int) [1] by ACCEPT_TAC (INTEGER_RULE
  (parse_term "!x y z. x divides y /\\ y divides z ==> x divides z"));
|miz});;

let INT_DIVIDES_ADD = (Miz3_inline.theorem "@binding:Library/integer.ml:19:4:INT_DIVIDES_ADD:0" {miz|!(d:int) (a:int) (b:int).
    (int_divides:int->int->bool) (d:int) (a:int) /\
    (int_divides:int->int->bool) (d:int) (b:int)
    ==> (int_divides:int->int->bool) (d:int)
        ((int_add:int->int->int) (a:int) (b:int)) [1] by ACCEPT_TAC (INTEGER_RULE
  (parse_term "!d a b. d divides a /\\ d divides b ==> d divides (a + b)"));
|miz});;

let INT_DIVIDES_SUB = (Miz3_inline.theorem "@binding:Library/integer.ml:22:4:INT_DIVIDES_SUB:0" {miz|!(d:int) (a:int) (b:int).
    (int_divides:int->int->bool) (d:int) (a:int) /\
    (int_divides:int->int->bool) (d:int) (b:int)
    ==> (int_divides:int->int->bool) (d:int)
        ((int_sub:int->int->int) (a:int) (b:int)) [1] by ACCEPT_TAC (INTEGER_RULE
  (parse_term "!d a b. d divides a /\\ d divides b ==> d divides (a - b)"));
|miz});;

let INT_DIVIDES_0 = (Miz3_inline.theorem "@binding:Library/integer.ml:25:4:INT_DIVIDES_0:0" {miz|!(d:int). (int_divides:int->int->bool) (d:int) ((int_of_num:num->int)0) [1] by ACCEPT_TAC (INTEGER_RULE (parse_term "!d. d divides &0"));
|miz});;

let INT_DIVIDES_ZERO = (Miz3_inline.theorem "@binding:Library/integer.ml:28:4:INT_DIVIDES_ZERO:0" {miz|!(x:int).
    (int_divides:int->int->bool) ((int_of_num:num->int)0) (x:int) =
    (x:int) =
    (int_of_num:num->int)0 [1] by ACCEPT_TAC (INTEGER_RULE (parse_term "!x. &0 divides x <=> x = &0"));
|miz});;

let INT_DIVIDES_LNEG = (Miz3_inline.theorem "@binding:Library/integer.ml:31:4:INT_DIVIDES_LNEG:0" {miz|!(d:int) (x:int).
    (int_divides:int->int->bool) ((int_neg:int->int) (d:int)) (x:int) =
    (int_divides:int->int->bool) (d:int) (x:int) [1] by ACCEPT_TAC (INTEGER_RULE (parse_term "!d x. (--d) divides x <=> d divides x"));
|miz});;

let INT_DIVIDES_RNEG = (Miz3_inline.theorem "@binding:Library/integer.ml:34:4:INT_DIVIDES_RNEG:0" {miz|!(d:int) (x:int).
    (int_divides:int->int->bool) (d:int) ((int_neg:int->int) (x:int)) =
    (int_divides:int->int->bool) (d:int) (x:int) [1] by ACCEPT_TAC (INTEGER_RULE (parse_term "!d x. d divides (--x) <=> d divides x"));
|miz});;

let INT_DIVIDES_RMUL = (Miz3_inline.theorem "@binding:Library/integer.ml:37:4:INT_DIVIDES_RMUL:0" {miz|!(d:int) (x:int) (y:int).
    (int_divides:int->int->bool) (d:int) (x:int)
    ==> (int_divides:int->int->bool) (d:int)
        ((int_mul:int->int->int) (x:int) (y:int)) [1] by ACCEPT_TAC (INTEGER_RULE (parse_term "!d x y. d divides x ==> d divides (x * y)"));
|miz});;

let INT_DIVIDES_LMUL = (Miz3_inline.theorem "@binding:Library/integer.ml:40:4:INT_DIVIDES_LMUL:0" {miz|!(d:int) (x:int) (y:int).
    (int_divides:int->int->bool) (d:int) (y:int)
    ==> (int_divides:int->int->bool) (d:int)
        ((int_mul:int->int->int) (x:int) (y:int)) [1] by ACCEPT_TAC (INTEGER_RULE (parse_term "!d x y. d divides y ==> d divides (x * y)"));
|miz});;

let INT_DIVIDES_1 = (Miz3_inline.theorem "@binding:Library/integer.ml:43:4:INT_DIVIDES_1:0" {miz|!(x:int). (int_divides:int->int->bool) ((int_of_num:num->int)1) (x:int) [1] by ACCEPT_TAC (INTEGER_RULE (parse_term "!x. &1 divides x"));
|miz});;

let INT_DIVIDES_ADD_REVR = (Miz3_inline.theorem "@binding:Library/integer.ml:46:4:INT_DIVIDES_ADD_REVR:0" {miz|!(d:int) (a:int) (b:int).
    (int_divides:int->int->bool) (d:int) (a:int) /\
    (int_divides:int->int->bool) (d:int)
    ((int_add:int->int->int) (a:int) (b:int))
    ==> (int_divides:int->int->bool) (d:int) (b:int) [1] by ACCEPT_TAC (INTEGER_RULE
  (parse_term "!d a b. d divides a /\\ d divides (a + b) ==> d divides b"));
|miz});;

let INT_DIVIDES_ADD_REVL = (Miz3_inline.theorem "@binding:Library/integer.ml:49:4:INT_DIVIDES_ADD_REVL:0" {miz|!(d:int) (a:int) (b:int).
    (int_divides:int->int->bool) (d:int) (b:int) /\
    (int_divides:int->int->bool) (d:int)
    ((int_add:int->int->int) (a:int) (b:int))
    ==> (int_divides:int->int->bool) (d:int) (a:int) [1] by ACCEPT_TAC (INTEGER_RULE
  (parse_term "!d a b. d divides b /\\ d divides (a + b) ==> d divides a"));
|miz});;

let INT_DIVIDES_MUL_L = (Miz3_inline.theorem "@binding:Library/integer.ml:52:4:INT_DIVIDES_MUL_L:0" {miz|!(a:int) (b:int) (c:int).
    (int_divides:int->int->bool) (a:int) (b:int)
    ==> (int_divides:int->int->bool)
        ((int_mul:int->int->int) (c:int) (a:int))
        ((int_mul:int->int->int) (c:int) (b:int)) [1] by ACCEPT_TAC (INTEGER_RULE (parse_term "!a b c. a divides b ==> (c * a) divides (c * b)"));
|miz});;

let INT_DIVIDES_MUL_R = (Miz3_inline.theorem "@binding:Library/integer.ml:55:4:INT_DIVIDES_MUL_R:0" {miz|!(a:int) (b:int) (c:int).
    (int_divides:int->int->bool) (a:int) (b:int)
    ==> (int_divides:int->int->bool)
        ((int_mul:int->int->int) (a:int) (c:int))
        ((int_mul:int->int->int) (b:int) (c:int)) [1] by ACCEPT_TAC (INTEGER_RULE (parse_term "!a b c. a divides b ==> (a * c) divides (b * c)"));
|miz});;

let INT_DIVIDES_LMUL2 = (Miz3_inline.theorem "@binding:Library/integer.ml:58:4:INT_DIVIDES_LMUL2:0" {miz|!(d:int) (a:int) (x:int).
    (int_divides:int->int->bool)
    ((int_mul:int->int->int) (x:int) (d:int))
    (a:int)
    ==> (int_divides:int->int->bool) (d:int) (a:int) [1] by ACCEPT_TAC (INTEGER_RULE (parse_term "!d a x. (x * d) divides a ==> d divides a"));
|miz});;

let INT_DIVIDES_RMUL2 = (Miz3_inline.theorem "@binding:Library/integer.ml:61:4:INT_DIVIDES_RMUL2:0" {miz|!(d:int) (a:int) (x:int).
    (int_divides:int->int->bool)
    ((int_mul:int->int->int) (d:int) (x:int))
    (a:int)
    ==> (int_divides:int->int->bool) (d:int) (a:int) [1] by ACCEPT_TAC (INTEGER_RULE (parse_term "!d a x. (d * x) divides a ==> d divides a"));
|miz});;

let INT_DIVIDES_CMUL2 = (Miz3_inline.theorem "@binding:Library/integer.ml:64:4:INT_DIVIDES_CMUL2:0" {miz|!(a:int) (b:int) (c:int).
    (int_divides:int->int->bool)
    ((int_mul:int->int->int) (c:int) (a:int))
    ((int_mul:int->int->int) (c:int) (b:int)) /\
    ~((c:int) = (int_of_num:num->int)0)
    ==> (int_divides:int->int->bool) (a:int) (b:int) [1] by ACCEPT_TAC (INTEGER_RULE
  (parse_term "!a b c. (c * a) divides (c * b) /\\ ~(c = &0) ==> a divides b"));
|miz});;

let INT_DIVIDES_LMUL2_EQ = (Miz3_inline.theorem "@binding:Library/integer.ml:67:4:INT_DIVIDES_LMUL2_EQ:0" {miz|!(a:int) (b:int) (c:int).
    ~((c:int) = (int_of_num:num->int)0)
    ==> (int_divides:int->int->bool)
        ((int_mul:int->int->int) (c:int) (a:int))
        ((int_mul:int->int->int) (c:int) (b:int)) =
        (int_divides:int->int->bool) (a:int) (b:int) [1] by ACCEPT_TAC (INTEGER_RULE
  (parse_term
     "!a b c. ~(c = &0) ==> ((c * a) divides (c * b) <=> a divides b)"));
|miz});;

let INT_DIVIDES_RMUL2_EQ = (Miz3_inline.theorem "@binding:Library/integer.ml:70:4:INT_DIVIDES_RMUL2_EQ:0" {miz|!(a:int) (b:int) (c:int).
    ~((c:int) = (int_of_num:num->int)0)
    ==> (int_divides:int->int->bool)
        ((int_mul:int->int->int) (a:int) (c:int))
        ((int_mul:int->int->int) (b:int) (c:int)) =
        (int_divides:int->int->bool) (a:int) (b:int) [1] by ACCEPT_TAC (INTEGER_RULE
  (parse_term
     "!a b c. ~(c = &0) ==> ((a * c) divides (b * c) <=> a divides b)"));
|miz});;

let INT_DIVIDES_MUL2 = (Miz3_inline.theorem "@binding:Library/integer.ml:73:4:INT_DIVIDES_MUL2:0" {miz|!(a:int) (b:int) (c:int) (d:int).
    (int_divides:int->int->bool) (a:int) (b:int) /\
    (int_divides:int->int->bool) (c:int) (d:int)
    ==> (int_divides:int->int->bool)
        ((int_mul:int->int->int) (a:int) (c:int))
        ((int_mul:int->int->int) (b:int) (d:int)) [1] by ACCEPT_TAC (INTEGER_RULE
  (parse_term
     "!a b c d. a divides b /\\ c divides d ==> (a * c) divides (b * d)"));
|miz});;

let INT_DIVIDES_POW = Miz3_inline.prove
 (`!x y n. x divides y ==> (x pow n) divides (y pow n)`,
  ("@binding:Library/integer.ml:76:4:INT_DIVIDES_POW:0", {miz|!(x:int) (y:int) (n:num).
    (int_divides:int->int->bool) (x:int) (y:int)
    ==> (int_divides:int->int->bool)
        ((int_pow:int->num->int) (x:int) (n:num))
        ((int_pow:int->num->int) (y:int) (n:num)) [1]
proof
  !(x:int) (y:int) (n:num).
      (?(x':int). (y:int) = (int_mul:int->int->int) (x:int) (x':int))
      ==> (?(x':int).
               (int_pow:int->num->int) (y:int) (n:num) =
               (int_mul:int->int->int)
               ((int_pow:int->num->int) (x:int) (n:num))
               (x':int)) [2] by MESON_TAC [INT_POW_MUL];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_divides]),2;
|miz}));;

let INT_DIVIDES_POW2 = Miz3_inline.prove
 (`!n x y. ~(n = 0) /\ (x pow n) divides y ==> x divides y`,
  ("@binding:Library/integer.ml:80:4:INT_DIVIDES_POW2:0", {miz|!(n:num) (x:int) (y:int).
    ~((n:num) = 0) /\
    (int_divides:int->int->bool)
    ((int_pow:int->num->int) (x:int) (n:num))
    (y:int)
    ==> (int_divides:int->int->bool) (x:int) (y:int) [1]
proof
  !(x:int) (y:int).
      ~(0 = 0) /\
      (int_divides:int->int->bool) ((int_pow:int->num->int) (x:int) 0)
      (y:int)
      ==> (int_divides:int->int->bool) (x:int) (y:int) [2]
    by REWRITE_TAC [NOT_SUC; INT_POW];
  !(n:num).
      (!(x:int) (y:int).
           ~((n:num) = 0) /\
           (int_divides:int->int->bool)
           ((int_pow:int->num->int) (x:int) (n:num))
           (y:int)
           ==> (int_divides:int->int->bool) (x:int) (y:int))
      ==> (!(x:int) (y:int).
               ~((SUC:num->num) (n:num) = 0) /\
               (int_divides:int->int->bool)
               ((int_pow:int->num->int) (x:int)
               ((SUC:num->num) (n:num)))
               (y:int)
               ==> (int_divides:int->int->bool) (x:int) (y:int)) [3]
  proof
    let n be num;
    assume !(x:int) (y:int).
               ~((n:num) = 0) /\
               (int_divides:int->int->bool)
               ((int_pow:int->num->int) (x:int) (n:num))
               (y:int)
               ==> (int_divides:int->int->bool) (x:int) (y:int) [4];
    !(x:int) (y:int).
        (int_divides:int->int->bool)
        ((int_mul:int->int->int) (x:int)
        ((int_pow:int->num->int) (x:int) (n:num)))
        (y:int)
        ==> (int_divides:int->int->bool) (x:int) (y:int) [5]
      by MIZ3_HOL_CONTEXT [""] (INTEGER_TAC),4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NOT_SUC; INT_POW]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let INT_DIVIDES_RPOW = Miz3_inline.prove
 (`!x y n. x divides y /\ ~(n = 0) ==> x divides (y pow n)`,
  ("@binding:Library/integer.ml:84:4:INT_DIVIDES_RPOW:0", {miz|!(x:int) (y:int) (n:num).
    (int_divides:int->int->bool) (x:int) (y:int) /\ ~((n:num) = 0)
    ==> (int_divides:int->int->bool) (x:int)
        ((int_pow:int->num->int) (y:int) (n:num)) [1]
proof
  let x be int;
  !(y:int) (n:num).
      (int_divides:int->int->bool) (x:int) (y:int) /\ ~((n:num) = 0)
      ==> (int_divides:int->int->bool) (x:int)
          ((int_pow:int->num->int) (y:int) (n:num)) [2]
  proof
    let y be int;
    (int_divides:int->int->bool) (x:int) (y:int) /\ ~(0 = 0)
    ==> (int_divides:int->int->bool) (x:int)
        ((int_pow:int->num->int) (y:int) 0) [3]
      by SIMP_TAC [INT_DIVIDES_RMUL; INT_POW];
    !(n:num).
        ((int_divides:int->int->bool) (x:int) (y:int) /\ ~((n:num) = 0)
         ==> (int_divides:int->int->bool) (x:int)
             ((int_pow:int->num->int) (y:int) (n:num)))
        ==> (int_divides:int->int->bool) (x:int) (y:int) /\
            ~((SUC:num->num) (n:num) = 0)
        ==> (int_divides:int->int->bool) (x:int)
            ((int_pow:int->num->int) (y:int) ((SUC:num->num) (n:num))) [4]
    proof
      let n be num;
      assume (int_divides:int->int->bool) (x:int) (y:int) /\
             ~((n:num) = 0)
             ==> (int_divides:int->int->bool) (x:int)
                 ((int_pow:int->num->int) (y:int) (n:num)) [5];
    qed
      by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [INT_DIVIDES_RMUL; INT_POW]),5;
  qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let INT_DIVIDES_RPOW_SUC = Miz3_inline.prove
 (`!x y n. x divides y ==> x divides (y pow (SUC n))`,
  ("@binding:Library/integer.ml:89:4:INT_DIVIDES_RPOW_SUC:0", {miz|!(x:int) (y:int) (n:num).
    (int_divides:int->int->bool) (x:int) (y:int)
    ==> (int_divides:int->int->bool) (x:int)
        ((int_pow:int->num->int) (y:int) ((SUC:num->num) (n:num))) [1] by SIMP_TAC [INT_DIVIDES_RPOW; NOT_SUC];
|miz}));;

let INT_DIVIDES_POW_LE_IMP = Miz3_inline.prove
 (`!(p:int) m n. m <= n ==> p pow m divides p pow n`,
  ("@binding:Library/integer.ml:93:4:INT_DIVIDES_POW_LE_IMP:0", {miz|!(p:int) (m:num) (n:num).
    (m:num) <= (n:num)
    ==> (int_divides:int->int->bool)
        ((int_pow:int->num->int) (p:int) (m:num))
        ((int_pow:int->num->int) (p:int) (n:num)) [1]
proof
  !(p:int) (m:num) (n:num) (d:num).
      (n:num) = (m:num) + (d:num)
      ==> (int_divides:int->int->bool)
          ((int_pow:int->num->int) (p:int) (m:num))
          ((int_mul:int->int->int)
           ((int_pow:int->num->int) (p:int) (m:num))
          ((int_pow:int->num->int) (p:int) (d:num))) [2]
    by CONV_TAC INTEGER_RULE;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [LE_EXISTS; INT_POW_ADD; LEFT_IMP_EXISTS_THM]),2;
|miz}));;

let INT_DIVIDES_ANTISYM_DIVISORS = Miz3_inline.prove
 (`!a b:int. a divides b /\ b divides a <=> !d. d divides a <=> d divides b`,
  ("@binding:Library/integer.ml:98:4:INT_DIVIDES_ANTISYM_DIVISORS:0", {miz|!(a:int) (b:int).
    ((int_divides:int->int->bool) (a:int) (b:int) /\
     (int_divides:int->int->bool) (b:int) (a:int)) =
    (!(d:int).
         (int_divides:int->int->bool) (d:int) (a:int) =
         (int_divides:int->int->bool) (d:int) (b:int)) [1] by MESON_TAC [INT_DIVIDES_REFL; INT_DIVIDES_TRANS];
|miz}));;

let INT_DIVIDES_ANTISYM_MULTIPLES = Miz3_inline.prove
 (`!a b. a divides b /\ b divides a <=> !d. a divides d <=> b divides d`,
  ("@binding:Library/integer.ml:102:4:INT_DIVIDES_ANTISYM_MULTIPLES:0", {miz|!(a:int) (b:int).
    ((int_divides:int->int->bool) (a:int) (b:int) /\
     (int_divides:int->int->bool) (b:int) (a:int)) =
    (!(d:int).
         (int_divides:int->int->bool) (a:int) (d:int) =
         (int_divides:int->int->bool) (b:int) (d:int)) [1] by MESON_TAC [INT_DIVIDES_REFL; INT_DIVIDES_TRANS];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now carefully distinguish signs.                                          *)
(* ------------------------------------------------------------------------- *)

let INT_DIVIDES_ONE_POS = Miz3_inline.prove
 (`!x. &0 <= x ==> (x divides &1 <=> x = &1)`,
  ("@binding:Library/integer.ml:110:4:INT_DIVIDES_ONE_POS:0", {miz|!(x:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int)
    ==> (int_divides:int->int->bool) (x:int) ((int_of_num:num->int)1) =
        (x:int) =
        (int_of_num:num->int)1 [1]
proof
  let x be int;
  assume (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) [2];
  !(x':int).
      (int_abs:int->int) ((int_mul:int->int->int) (x:int) (x':int)) =
      (int_abs:int->int) ((int_of_num:num->int)1)
      ==> (x:int) = (int_of_num:num->int)1 [3]
  proof
    let x' be int;
    (int_abs:int->int) (x:int) = (int_of_num:num->int)1 /\
    (int_abs:int->int) (x':int) = (int_of_num:num->int)1
    ==> (x:int) = (int_of_num:num->int)1 [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [INT_ABS]),2;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [INT_ABS_NUM; INT_ABS_MUL_1]),2,4;
  (?(x':int).
       (int_of_num:num->int)1 =
       (int_mul:int->int->int) (x:int) (x':int))
  ==> (x:int) = (int_of_num:num->int)1 [5]
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CHOOSE_THEN ((o) ((o) MP_TAC (AP_TERM (parse_term "abs"))) SYM))),2,3;
  (int_divides:int->int->bool) (x:int) ((int_of_num:num->int)1)
  ==> (x:int) = (int_of_num:num->int)1 [6]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [int_divides]),2,5;
  (x:int) = (int_of_num:num->int)1
  ==> (int_divides:int->int->bool) (x:int) ((int_of_num:num->int)1) [7]
    by MIZ3_HOL_CONTEXT [""] (INTEGER_TAC),2;
qed by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),2,6,7;
|miz}));;

let INT_DIVIDES_ONE_ABS = Miz3_inline.prove
 (`!d. d divides &1 <=> abs(d) = &1`,
  ("@binding:Library/integer.ml:117:4:INT_DIVIDES_ONE_ABS:0", {miz|!(d:int).
    (int_divides:int->int->bool) (d:int) ((int_of_num:num->int)1) =
    (int_abs:int->int) (d:int) =
    (int_of_num:num->int)1 [1] by MESON_TAC [INT_DIVIDES_LABS; INT_DIVIDES_ONE_POS; INT_ABS_POS];
|miz}));;

let INT_DIVIDES_ONE = Miz3_inline.prove
 (`!d. d divides &1 <=> d = &1 \/ d = -- &1`,
  ("@binding:Library/integer.ml:121:4:INT_DIVIDES_ONE:0", {miz|!(d:int).
    (int_divides:int->int->bool) (d:int) ((int_of_num:num->int)1) =
    ((d:int) = (int_of_num:num->int)1 \/
     (d:int) = (int_neg:int->int) ((int_of_num:num->int)1)) [1]
proof
  !(d:int).
      ((int_abs:int->int) (d:int) = (int_of_num:num->int)1) =
      ((d:int) = (int_of_num:num->int)1 \/
       (d:int) = (int_neg:int->int) ((int_of_num:num->int)1)) [2]
    by INT_ARITH_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_DIVIDES_ONE_ABS]),2;
|miz}));;

let INT_DIVIDES_ANTISYM_ASSOCIATED = Miz3_inline.prove
 (`!x y. x divides y /\ y divides x <=> ?u. u divides &1 /\ x = y * u`,
  ("@binding:Library/integer.ml:125:4:INT_DIVIDES_ANTISYM_ASSOCIATED:0", {miz|!(x:int) (y:int).
    ((int_divides:int->int->bool) (x:int) (y:int) /\
     (int_divides:int->int->bool) (y:int) (x:int)) =
    (?(u:int).
         (int_divides:int->int->bool) (u:int) ((int_of_num:num->int)1) /\
         (x:int) = (int_mul:int->int->int) (y:int) (u:int)) [1]
proof
  let x y be int;
  (x:int) = (int_of_num:num->int)0
  ==> (int_divides:int->int->bool) (x:int) (y:int) /\
      (int_divides:int->int->bool) (y:int) (x:int)
  ==> (?(u:int).
           (int_divides:int->int->bool) (u:int)
           ((int_of_num:num->int)1) /\
           (x:int) = (int_mul:int->int->int) (y:int) (u:int)) [2]
  proof
    assume (x:int) = (int_of_num:num->int)0 [3];
    (y:int) = (int_of_num:num->int)0 /\
    (int_divides:int->int->bool) (y:int) ((int_of_num:num->int)0)
    ==> (?(u:int).
             (int_divides:int->int->bool) (u:int)
             ((int_of_num:num->int)1)) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC
  [int_divides;
  INT_DIVIDES_REFL;
  INTEGER_RULE
    (parse_term "y = x * d /\\ x = y * e /\\ ~(y = &0) ==> d divides &1")]),3;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [INT_DIVIDES_ZERO; INT_MUL_LZERO]),3,4;
  ~((x:int) = (int_of_num:num->int)0)
  ==> (int_divides:int->int->bool) (x:int) (y:int) /\
      (int_divides:int->int->bool) (y:int) (x:int)
  ==> (?(u:int).
           (int_divides:int->int->bool) (u:int)
           ((int_of_num:num->int)1) /\
           (x:int) = (int_mul:int->int->int) (y:int) (u:int)) [5]
  proof
    assume ~((x:int) = (int_of_num:num->int)0) [6];
    (int_divides:int->int->bool) (x:int) (y:int) /\
    (int_divides:int->int->bool) (y:int) (x:int)
    ==> (?(u:int).
             (int_divides:int->int->bool) (u:int)
             ((int_of_num:num->int)1) /\
             (x:int) = (int_mul:int->int->int) (y:int) (u:int)) [7]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC
  [int_divides;
  INT_DIVIDES_REFL;
  INTEGER_RULE
    (parse_term "y = x * d /\\ x = y * e /\\ ~(y = &0) ==> d divides &1")]),6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [INT_DIVIDES_ZERO; INT_MUL_LZERO]),6,7;
  (int_divides:int->int->bool) (x:int) (y:int) /\
  (int_divides:int->int->bool) (y:int) (x:int)
  ==> (?(u:int).
           (int_divides:int->int->bool) (u:int)
           ((int_of_num:num->int)1) /\
           (x:int) = (int_mul:int->int->int) (y:int) (u:int)) [8]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "x = &0")),2,5;
  (?(u:int).
       (int_divides:int->int->bool) (u:int) ((int_of_num:num->int)1) /\
       (x:int) = (int_mul:int->int->int) (y:int) (u:int))
  ==> (int_divides:int->int->bool) (x:int) (y:int) /\
      (int_divides:int->int->bool) (y:int) (x:int) [9] by INTEGER_TAC;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),8,9;
|miz}));;

let INT_DIVIDES_ANTISYM = Miz3_inline.prove
 (`!x y. x divides y /\ y divides x <=> x = y \/ x = --y`,
  ("@binding:Library/integer.ml:132:4:INT_DIVIDES_ANTISYM:0", {miz|!(x:int) (y:int).
    ((int_divides:int->int->bool) (x:int) (y:int) /\
     (int_divides:int->int->bool) (y:int) (x:int)) =
    ((x:int) = (y:int) \/ (x:int) = (int_neg:int->int) (y:int)) [1]
proof
  !(x:int) (y:int).
      ((x:int) =
       (int_mul:int->int->int) (y:int) ((int_of_num:num->int)1) \/
       (x:int) =
       (int_mul:int->int->int) (y:int)
       ((int_neg:int->int) ((int_of_num:num->int)1))) =
      ((x:int) = (y:int) \/ (x:int) = (int_neg:int->int) (y:int)) [2]
    by INT_ARITH_TAC;
  !(x:int) (y:int).
      (?(u:int).
           ((u:int) = (int_of_num:num->int)1 \/
            (u:int) = (int_neg:int->int) ((int_of_num:num->int)1)) /\
           (x:int) = (int_mul:int->int->int) (y:int) (u:int)) =
      ((x:int) = (y:int) \/ (x:int) = (int_neg:int->int) (y:int)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_OR_DISTRIB; EXISTS_OR_THM; UNWIND_THM2]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_DIVIDES_ANTISYM_ASSOCIATED; INT_DIVIDES_ONE]),3;
|miz}));;

let INT_DIVIDES_ANTISYM_ABS = Miz3_inline.prove
 (`!x y. x divides y /\ y divides x <=> abs(x) = abs(y)`,
  ("@binding:Library/integer.ml:138:4:INT_DIVIDES_ANTISYM_ABS:0", {miz|!(x:int) (y:int).
    ((int_divides:int->int->bool) (x:int) (y:int) /\
     (int_divides:int->int->bool) (y:int) (x:int)) =
    (int_abs:int->int) (x:int) =
    (int_abs:int->int) (y:int) [1]
proof
  !(x:int) (y:int).
      ((x:int) = (y:int) \/ (x:int) = (int_neg:int->int) (y:int)) =
      (int_abs:int->int) (x:int) =
      (int_abs:int->int) (y:int) [2] by INT_ARITH_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_DIVIDES_ANTISYM]),2;
|miz}));;

let INT_DIVIDES_ANTISYM_POS = Miz3_inline.prove
 (`!x y. &0 <= x /\ &0 <= y ==> (x divides y /\ y divides x <=> x = y)`,
  ("@binding:Library/integer.ml:142:4:INT_DIVIDES_ANTISYM_POS:0", {miz|!(x:int) (y:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int)
    ==> ((int_divides:int->int->bool) (x:int) (y:int) /\
         (int_divides:int->int->bool) (y:int) (x:int)) =
        (x:int) =
        (y:int) [1]
proof
  !(x:int) (y:int).
      (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
      (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int)
      ==> ((int_abs:int->int) (x:int) = (int_abs:int->int) (y:int)) =
          (x:int) =
          (y:int) [2] by INT_ARITH_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_DIVIDES_ANTISYM_ABS]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Lemmas about GCDs.                                                        *)
(* ------------------------------------------------------------------------- *)

let INT_GCD_POS = Miz3_inline.prove
 (`!a b. &0 <= gcd(a,b)`,
  ("@binding:Library/integer.ml:150:4:INT_GCD_POS:0", {miz|!(a:int) (b:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_gcd:int#int->int) ((a:int),(b:int))) [1] by REWRITE_TAC [int_gcd];
|miz}));;

let INT_ABS_GCD = Miz3_inline.prove
 (`!a b. abs(gcd(a,b)) = gcd(a,b)`,
  ("@binding:Library/integer.ml:154:4:INT_ABS_GCD:0", {miz|!(a:int) (b:int).
    (int_abs:int->int) ((int_gcd:int#int->int) ((a:int),(b:int))) =
    (int_gcd:int#int->int) ((a:int),(b:int)) [1] by REWRITE_TAC [INT_ABS; INT_GCD_POS];
|miz}));;

let INT_GCD_DIVIDES = Miz3_inline.prove
 (`!a b. gcd(a,b) divides a /\ gcd(a,b) divides b`,
  ("@binding:Library/integer.ml:158:4:INT_GCD_DIVIDES:0", {miz|!(a:int) (b:int).
    (int_divides:int->int->bool)
    ((int_gcd:int#int->int) ((a:int),(b:int)))
    (a:int) /\
    (int_divides:int->int->bool)
    ((int_gcd:int#int->int) ((a:int),(b:int)))
    (b:int) [1] by INTEGER_TAC;
|miz}));;

let INT_COPRIME_GCD = Miz3_inline.prove
 (`!a b. coprime(a,b) <=> gcd(a,b) = &1`,
  ("@binding:Library/integer.ml:162:4:INT_COPRIME_GCD:0", {miz|!(a:int) (b:int).
    (int_coprime:int#int->bool) ((a:int),(b:int)) =
    (int_gcd:int#int->int) ((a:int),(b:int)) =
    (int_of_num:num->int)1 [1]
proof
  !(a:int) (b:int).
      (int_coprime:int#int->bool) ((a:int),(b:int)) =
      (int_divides:int->int->bool)
      ((int_gcd:int#int->int) ((a:int),(b:int)))
      ((int_of_num:num->int)1) [2] by INTEGER_TAC;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [GSYM INT_DIVIDES_ONE_POS; INT_GCD_POS]),2;
|miz}));;

let INT_GCD_BEZOUT = Miz3_inline.prove
 (`!a b. ?x y. gcd(a,b) = a * x + b * y`,
  ("@binding:Library/integer.ml:166:4:INT_GCD_BEZOUT:0", {miz|!(a:int) (b:int).
    ?(x:int) (y:int).
        (int_gcd:int#int->int) ((a:int),(b:int)) =
        (int_add:int->int->int)
        ((int_mul:int->int->int) (a:int) (x:int))
        ((int_mul:int->int->int) (b:int) (y:int)) [1] by INTEGER_TAC;
|miz}));;

let INT_DIVIDES_GCD = Miz3_inline.prove
 (`!a b d. d divides gcd(a,b) <=> d divides a /\ d divides b`,
  ("@binding:Library/integer.ml:170:4:INT_DIVIDES_GCD:0", {miz|!(a:int) (b:int) (d:int).
    (int_divides:int->int->bool) (d:int)
    ((int_gcd:int#int->int) ((a:int),(b:int))) =
    ((int_divides:int->int->bool) (d:int) (a:int) /\
     (int_divides:int->int->bool) (d:int) (b:int)) [1] by INTEGER_TAC;
|miz}));;

let INT_GCD = (Miz3_inline.theorem "@binding:Library/integer.ml:174:4:INT_GCD:0" {miz|!(a:int) (b:int).
    ((int_divides:int->int->bool)
     ((int_gcd:int#int->int) ((a:int),(b:int)))
     (a:int) /\
     (int_divides:int->int->bool)
     ((int_gcd:int#int->int) ((a:int),(b:int)))
     (b:int)) /\
    (!(e:int).
         (int_divides:int->int->bool) (e:int) (a:int) /\
         (int_divides:int->int->bool) (e:int) (b:int)
         ==> (int_divides:int->int->bool) (e:int)
             ((int_gcd:int#int->int) ((a:int),(b:int)))) [1] by ACCEPT_TAC (INTEGER_RULE
  (parse_term
     "!a b. (gcd(a,b) divides a /\\ gcd(a,b) divides b) /\\\n         (!e. e divides a /\\ e divides b ==> e divides gcd(a,b))"));
|miz});;

let INT_GCD_UNIQUE = Miz3_inline.prove
 (`!a b d. gcd(a,b) = d <=> &0 <= d /\ d divides a /\ d divides b /\
                            !e. e divides a /\ e divides b ==> e divides d`,
  ("@binding:Library/integer.ml:178:4:INT_GCD_UNIQUE:0", {miz|!(a:int) (b:int) (d:int).
    ((int_gcd:int#int->int) ((a:int),(b:int)) = (d:int)) =
    ((int_le:int->int->bool) ((int_of_num:num->int)0) (d:int) /\
     (int_divides:int->int->bool) (d:int) (a:int) /\
     (int_divides:int->int->bool) (d:int) (b:int) /\
     (!(e:int).
          (int_divides:int->int->bool) (e:int) (a:int) /\
          (int_divides:int->int->bool) (e:int) (b:int)
          ==> (int_divides:int->int->bool) (e:int) (d:int))) [1]
proof
  let a b d be int;
  (int_gcd:int#int->int) ((a:int),(b:int)) = (d:int)
  ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (d:int) /\
      (int_divides:int->int->bool) (d:int) (a:int) /\
      (int_divides:int->int->bool) (d:int) (b:int) /\
      (!(e:int).
           (int_divides:int->int->bool) (e:int) (a:int) /\
           (int_divides:int->int->bool) (e:int) (b:int)
           ==> (int_divides:int->int->bool) (e:int) (d:int)) [2]
    by MESON_TAC [INT_GCD; INT_GCD_POS];
  (!(e:int).
       (int_divides:int->int->bool) (e:int) (a:int) /\
       (int_divides:int->int->bool) (e:int) (b:int)
       ==> (int_divides:int->int->bool) (e:int) (d:int))
  ==> (int_divides:int->int->bool) (d:int) (b:int)
  ==> (int_divides:int->int->bool) (d:int) (a:int)
  ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (d:int)
  ==> (int_divides:int->int->bool)
      ((int_gcd:int#int->int) ((a:int),(b:int)))
      (d:int) [3]
  proof
    assume !(e:int).
               (int_divides:int->int->bool) (e:int) (a:int) /\
               (int_divides:int->int->bool) (e:int) (b:int)
               ==> (int_divides:int->int->bool) (e:int) (d:int) [4];
    assume (int_divides:int->int->bool) (d:int) (b:int) [5];
    assume (int_divides:int->int->bool) (d:int) (a:int) [6];
    assume (int_le:int->int->bool) ((int_of_num:num->int)0) (d:int) [7];
    (int_divides:int->int->bool)
    ((int_gcd:int#int->int) ((a:int),(b:int)))
    (a:int) /\
    (int_divides:int->int->bool)
    ((int_gcd:int#int->int) ((a:int),(b:int)))
    (b:int) [8] by MIZ3_HOL_CONTEXT [""; ""; ""] (INTEGER_TAC),7,6,5;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),7,6,5,4,8;
  (int_le:int->int->bool) ((int_of_num:num->int)0) (d:int) /\
  (int_divides:int->int->bool) (d:int) (a:int) /\
  (int_divides:int->int->bool) (d:int) (b:int) /\
  (!(e:int).
       (int_divides:int->int->bool) (e:int) (a:int) /\
       (int_divides:int->int->bool) (e:int) (b:int)
       ==> (int_divides:int->int->bool) (e:int) (d:int))
  ==> (int_divides:int->int->bool)
      ((int_gcd:int#int->int) ((a:int),(b:int)))
      (d:int) [9] by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),3;
  (int_le:int->int->bool) ((int_of_num:num->int)0) (d:int) /\
  (int_divides:int->int->bool) (d:int) (a:int) /\
  (int_divides:int->int->bool) (d:int) (b:int) /\
  (!(e:int).
       (int_divides:int->int->bool) (e:int) (a:int) /\
       (int_divides:int->int->bool) (e:int) (b:int)
       ==> (int_divides:int->int->bool) (e:int) (d:int))
  ==> (int_gcd:int#int->int) ((a:int),(b:int)) = (d:int) [10]
    by MIZ3_HOL_BRANCHES [] 1 (ASM_SIMP_TAC [INT_GCD_POS; GSYM INT_DIVIDES_ANTISYM_POS; INT_DIVIDES_GCD]),9;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,10;
|miz}));;

let INT_GCD_UNIQUE_ABS = Miz3_inline.prove
 (`!a b d. gcd(a,b) = abs(d) <=>
           d divides a /\ d divides b /\
           !e. e divides a /\ e divides b ==> e divides d`,
  ("@binding:Library/integer.ml:186:4:INT_GCD_UNIQUE_ABS:0", {miz|!(a:int) (b:int) (d:int).
    ((int_gcd:int#int->int) ((a:int),(b:int)) =
     (int_abs:int->int) (d:int)) =
    ((int_divides:int->int->bool) (d:int) (a:int) /\
     (int_divides:int->int->bool) (d:int) (b:int) /\
     (!(e:int).
          (int_divides:int->int->bool) (e:int) (a:int) /\
          (int_divides:int->int->bool) (e:int) (b:int)
          ==> (int_divides:int->int->bool) (e:int) (d:int))) [1] by REWRITE_TAC [INT_GCD_UNIQUE; INT_ABS_POS; INT_DIVIDES_ABS];
|miz}));;

let INT_GCD_REFL = Miz3_inline.prove
 (`!a. gcd(a,a) = abs(a)`,
  ("@binding:Library/integer.ml:192:4:INT_GCD_REFL:0", {miz|!(a:int).
    (int_gcd:int#int->int) ((a:int),(a:int)) =
    (int_abs:int->int) (a:int) [1]
proof
  !(a:int). (int_divides:int->int->bool) (a:int) (a:int) [2]
    by INTEGER_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_GCD_UNIQUE_ABS]),2;
|miz}));;

let INT_GCD_SYM = Miz3_inline.prove
 (`!a b. gcd(a,b) = gcd(b,a)`,
  ("@binding:Library/integer.ml:196:4:INT_GCD_SYM:0", {miz|!(a:int) (b:int).
    (int_gcd:int#int->int) ((a:int),(b:int)) =
    (int_gcd:int#int->int) ((b:int),(a:int)) [1]
proof
  !(a:int) (b:int).
      (int_divides:int->int->bool)
      ((int_gcd:int#int->int) ((a:int),(b:int)))
      ((int_gcd:int#int->int) ((b:int),(a:int))) /\
      (int_divides:int->int->bool)
      ((int_gcd:int#int->int) ((b:int),(a:int)))
      ((int_gcd:int#int->int) ((a:int),(b:int))) [2] by INTEGER_TAC;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [INT_GCD_POS; GSYM INT_DIVIDES_ANTISYM_POS]),2;
|miz}));;

let INT_GCD_ASSOC = Miz3_inline.prove
 (`!a b c. gcd(a,gcd(b,c)) = gcd(gcd(a,b),c)`,
  ("@binding:Library/integer.ml:200:4:INT_GCD_ASSOC:0", {miz|!(a:int) (b:int) (c:int).
    (int_gcd:int#int->int)
    ((a:int),(int_gcd:int#int->int) ((b:int),(c:int))) =
    (int_gcd:int#int->int)
    ((int_gcd:int#int->int) ((a:int),(b:int)),(c:int)) [1]
proof
  !(a:int) (b:int) (c:int).
      (int_divides:int->int->bool)
      ((int_gcd:int#int->int)
      ((a:int),(int_gcd:int#int->int) ((b:int),(c:int))))
      ((int_gcd:int#int->int)
      ((int_gcd:int#int->int) ((a:int),(b:int)),(c:int))) /\
      (int_divides:int->int->bool)
      ((int_gcd:int#int->int)
      ((int_gcd:int#int->int) ((a:int),(b:int)),(c:int)))
      ((int_gcd:int#int->int)
      ((a:int),(int_gcd:int#int->int) ((b:int),(c:int)))) [2]
    by INTEGER_TAC;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [INT_GCD_POS; GSYM INT_DIVIDES_ANTISYM_POS]),2;
|miz}));;

let INT_GCD_1 = Miz3_inline.prove
 (`!a. gcd(a,&1) = &1 /\ gcd(&1,a) = &1`,
  ("@binding:Library/integer.ml:204:4:INT_GCD_1:0", {miz|!(a:int).
    (int_gcd:int#int->int) ((a:int),(int_of_num:num->int)1) =
    (int_of_num:num->int)1 /\
    (int_gcd:int#int->int) ((int_of_num:num->int)1,(a:int)) =
    (int_of_num:num->int)1 [1] by SIMP_TAC [INT_GCD_UNIQUE; INT_POS; INT_DIVIDES_1];
|miz}));;

let INT_GCD_0 = Miz3_inline.prove
 (`!a. gcd(a,&0) = abs(a) /\ gcd(&0,a) = abs(a)`,
  ("@binding:Library/integer.ml:208:4:INT_GCD_0:0", {miz|!(a:int).
    (int_gcd:int#int->int) ((a:int),(int_of_num:num->int)0) =
    (int_abs:int->int) (a:int) /\
    (int_gcd:int#int->int) ((int_of_num:num->int)0,(a:int)) =
    (int_abs:int->int) (a:int) [1]
proof
  !(a:int).
      ((int_divides:int->int->bool) (a:int) (a:int) /\
       (int_divides:int->int->bool) (a:int) ((int_of_num:num->int)0)) /\
      (int_divides:int->int->bool) (a:int) ((int_of_num:num->int)0) /\
      (int_divides:int->int->bool) (a:int) (a:int) [2] by INTEGER_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [INT_GCD_UNIQUE_ABS]),2;
|miz}));;

let INT_GCD_EQ_0 = Miz3_inline.prove
 (`!a b. gcd(a,b) = &0 <=> a = &0 /\ b = &0`,
  ("@binding:Library/integer.ml:212:4:INT_GCD_EQ_0:0", {miz|!(a:int) (b:int).
    ((int_gcd:int#int->int) ((a:int),(b:int)) = (int_of_num:num->int)0) =
    ((a:int) = (int_of_num:num->int)0 /\
     (b:int) = (int_of_num:num->int)0) [1] by INTEGER_TAC;
|miz}));;

let INT_GCD_ABS = Miz3_inline.prove
 (`!a b. gcd(abs(a),b) = gcd(a,b) /\ gcd(a,abs(b)) = gcd(a,b)`,
  ("@binding:Library/integer.ml:216:4:INT_GCD_ABS:0", {miz|!(a:int) (b:int).
    (int_gcd:int#int->int) ((int_abs:int->int) (a:int),(b:int)) =
    (int_gcd:int#int->int) ((a:int),(b:int)) /\
    (int_gcd:int#int->int) ((a:int),(int_abs:int->int) (b:int)) =
    (int_gcd:int#int->int) ((a:int),(b:int)) [1] by REWRITE_TAC [INT_GCD_UNIQUE; INT_DIVIDES_ABS; INT_GCD_POS; INT_GCD];
|miz}));;

let INT_GCD_MULTIPLE =
 (`!a b. gcd(a,a * b) = abs(a) /\ gcd(b,a * b) = abs(b)`,
  REWRITE_TAC[INT_GCD_UNIQUE_ABS] THEN INTEGER_TAC);;

let INT_GCD_ADD = Miz3_inline.prove
 (`(!a b. gcd(a + b,b) = gcd(a,b)) /\
   (!a b. gcd(b + a,b) = gcd(a,b)) /\
   (!a b. gcd(a,a + b) = gcd(a,b)) /\
   (!a b. gcd(a,b + a) = gcd(a,b))`,
  ("@binding:Library/integer.ml:224:4:INT_GCD_ADD:0", {miz|(!(a:int) (b:int).
     (int_gcd:int#int->int)
     ((int_add:int->int->int) (a:int) (b:int),(b:int)) =
     (int_gcd:int#int->int) ((a:int),(b:int))) /\
(!(a:int) (b:int).
     (int_gcd:int#int->int)
     ((int_add:int->int->int) (b:int) (a:int),(b:int)) =
     (int_gcd:int#int->int) ((a:int),(b:int))) /\
(!(a:int) (b:int).
     (int_gcd:int#int->int)
     ((a:int),(int_add:int->int->int) (a:int) (b:int)) =
     (int_gcd:int#int->int) ((a:int),(b:int))) /\
(!(a:int) (b:int).
     (int_gcd:int#int->int)
     ((a:int),(int_add:int->int->int) (b:int) (a:int)) =
     (int_gcd:int#int->int) ((a:int),(b:int))) [1]
proof
  (!(a:int) (b:int).
       (int_divides:int->int->bool)
       ((int_gcd:int#int->int) ((a:int),(b:int)))
       ((int_add:int->int->int) (a:int) (b:int)) /\
       (int_divides:int->int->bool)
       ((int_gcd:int#int->int) ((a:int),(b:int)))
       (b:int) /\
       (!(e:int).
            (int_divides:int->int->bool) (e:int)
            ((int_add:int->int->int) (a:int) (b:int)) /\
            (int_divides:int->int->bool) (e:int) (b:int)
            ==> (int_divides:int->int->bool) (e:int)
                ((int_gcd:int#int->int) ((a:int),(b:int))))) /\
  (!(a:int) (b:int).
       (int_divides:int->int->bool)
       ((int_gcd:int#int->int) ((a:int),(b:int)))
       ((int_add:int->int->int) (b:int) (a:int)) /\
       (int_divides:int->int->bool)
       ((int_gcd:int#int->int) ((a:int),(b:int)))
       (b:int) /\
       (!(e:int).
            (int_divides:int->int->bool) (e:int)
            ((int_add:int->int->int) (b:int) (a:int)) /\
            (int_divides:int->int->bool) (e:int) (b:int)
            ==> (int_divides:int->int->bool) (e:int)
                ((int_gcd:int#int->int) ((a:int),(b:int))))) /\
  (!(a:int) (b:int).
       (int_divides:int->int->bool)
       ((int_gcd:int#int->int) ((a:int),(b:int)))
       (a:int) /\
       (int_divides:int->int->bool)
       ((int_gcd:int#int->int) ((a:int),(b:int)))
       ((int_add:int->int->int) (a:int) (b:int)) /\
       (!(e:int).
            (int_divides:int->int->bool) (e:int) (a:int) /\
            (int_divides:int->int->bool) (e:int)
            ((int_add:int->int->int) (a:int) (b:int))
            ==> (int_divides:int->int->bool) (e:int)
                ((int_gcd:int#int->int) ((a:int),(b:int))))) /\
  (!(a:int) (b:int).
       (int_divides:int->int->bool)
       ((int_gcd:int#int->int) ((a:int),(b:int)))
       (a:int) /\
       (int_divides:int->int->bool)
       ((int_gcd:int#int->int) ((a:int),(b:int)))
       ((int_add:int->int->int) (b:int) (a:int)) /\
       (!(e:int).
            (int_divides:int->int->bool) (e:int) (a:int) /\
            (int_divides:int->int->bool) (e:int)
            ((int_add:int->int->int) (b:int) (a:int))
            ==> (int_divides:int->int->bool) (e:int)
                ((int_gcd:int#int->int) ((a:int),(b:int))))) [2]
    by INTEGER_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [INT_GCD_UNIQUE; INT_GCD_POS]),2;
|miz}));;

let INT_GCD_SUB = Miz3_inline.prove
 (`(!a b. gcd(a - b,b) = gcd(a,b)) /\
   (!a b. gcd(b - a,b) = gcd(a,b)) /\
   (!a b. gcd(a,a - b) = gcd(a,b)) /\
   (!a b. gcd(a,b - a) = gcd(a,b))`,
  ("@binding:Library/integer.ml:231:4:INT_GCD_SUB:0", {miz|(!(a:int) (b:int).
     (int_gcd:int#int->int)
     ((int_sub:int->int->int) (a:int) (b:int),(b:int)) =
     (int_gcd:int#int->int) ((a:int),(b:int))) /\
(!(a:int) (b:int).
     (int_gcd:int#int->int)
     ((int_sub:int->int->int) (b:int) (a:int),(b:int)) =
     (int_gcd:int#int->int) ((a:int),(b:int))) /\
(!(a:int) (b:int).
     (int_gcd:int#int->int)
     ((a:int),(int_sub:int->int->int) (a:int) (b:int)) =
     (int_gcd:int#int->int) ((a:int),(b:int))) /\
(!(a:int) (b:int).
     (int_gcd:int#int->int)
     ((a:int),(int_sub:int->int->int) (b:int) (a:int)) =
     (int_gcd:int#int->int) ((a:int),(b:int))) [1]
proof
  (!(a:int) (b:int).
       (int_divides:int->int->bool)
       ((int_gcd:int#int->int) ((a:int),(b:int)))
       ((int_sub:int->int->int) (a:int) (b:int)) /\
       (int_divides:int->int->bool)
       ((int_gcd:int#int->int) ((a:int),(b:int)))
       (b:int) /\
       (!(e:int).
            (int_divides:int->int->bool) (e:int)
            ((int_sub:int->int->int) (a:int) (b:int)) /\
            (int_divides:int->int->bool) (e:int) (b:int)
            ==> (int_divides:int->int->bool) (e:int)
                ((int_gcd:int#int->int) ((a:int),(b:int))))) /\
  (!(a:int) (b:int).
       (int_divides:int->int->bool)
       ((int_gcd:int#int->int) ((a:int),(b:int)))
       ((int_sub:int->int->int) (b:int) (a:int)) /\
       (int_divides:int->int->bool)
       ((int_gcd:int#int->int) ((a:int),(b:int)))
       (b:int) /\
       (!(e:int).
            (int_divides:int->int->bool) (e:int)
            ((int_sub:int->int->int) (b:int) (a:int)) /\
            (int_divides:int->int->bool) (e:int) (b:int)
            ==> (int_divides:int->int->bool) (e:int)
                ((int_gcd:int#int->int) ((a:int),(b:int))))) /\
  (!(a:int) (b:int).
       (int_divides:int->int->bool)
       ((int_gcd:int#int->int) ((a:int),(b:int)))
       (a:int) /\
       (int_divides:int->int->bool)
       ((int_gcd:int#int->int) ((a:int),(b:int)))
       ((int_sub:int->int->int) (a:int) (b:int)) /\
       (!(e:int).
            (int_divides:int->int->bool) (e:int) (a:int) /\
            (int_divides:int->int->bool) (e:int)
            ((int_sub:int->int->int) (a:int) (b:int))
            ==> (int_divides:int->int->bool) (e:int)
                ((int_gcd:int#int->int) ((a:int),(b:int))))) /\
  (!(a:int) (b:int).
       (int_divides:int->int->bool)
       ((int_gcd:int#int->int) ((a:int),(b:int)))
       (a:int) /\
       (int_divides:int->int->bool)
       ((int_gcd:int#int->int) ((a:int),(b:int)))
       ((int_sub:int->int->int) (b:int) (a:int)) /\
       (!(e:int).
            (int_divides:int->int->bool) (e:int) (a:int) /\
            (int_divides:int->int->bool) (e:int)
            ((int_sub:int->int->int) (b:int) (a:int))
            ==> (int_divides:int->int->bool) (e:int)
                ((int_gcd:int#int->int) ((a:int),(b:int))))) [2]
    by INTEGER_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [INT_GCD_UNIQUE; INT_GCD_POS]),2;
|miz}));;

let INT_DIVIDES_GCD_LEFT = Miz3_inline.prove
 (`!m n:int. m divides n <=> gcd(m,n) = abs m`,
  ("@binding:Library/integer.ml:238:4:INT_DIVIDES_GCD_LEFT:0", {miz|!(m:int) (n:int).
    (int_divides:int->int->bool) (m:int) (n:int) =
    (int_gcd:int#int->int) ((m:int),(n:int)) =
    (int_abs:int->int) (m:int) [1] by SIMP_TAC [INT_GCD_UNIQUE; INT_ABS_POS; INT_DIVIDES_ABS; INT_DIVIDES_REFL];
|miz}));;

let INT_DIVIDES_GCD_RIGHT = Miz3_inline.prove
 (`!m n:int. n divides m <=> gcd(m,n) = abs n`,
  ("@binding:Library/integer.ml:243:4:INT_DIVIDES_GCD_RIGHT:0", {miz|!(m:int) (n:int).
    (int_divides:int->int->bool) (n:int) (m:int) =
    (int_gcd:int#int->int) ((m:int),(n:int)) =
    (int_abs:int->int) (n:int) [1] by SIMP_TAC [INT_GCD_UNIQUE; INT_ABS_POS; INT_DIVIDES_ABS; INT_DIVIDES_REFL];
|miz}));;

let INT_GCD_EQ = Miz3_inline.prove
 (`!x y u v:int.
        (!d. d divides x /\ d divides y <=> d divides u /\ d divides v)
        ==> gcd(x,y) = gcd(u,v)`,
  ("@binding:Library/integer.ml:248:4:INT_GCD_EQ:0", {miz|!(x:int) (y:int) (u:int) (v:int).
    (!(d:int).
         ((int_divides:int->int->bool) (d:int) (x:int) /\
          (int_divides:int->int->bool) (d:int) (y:int)) =
         ((int_divides:int->int->bool) (d:int) (u:int) /\
          (int_divides:int->int->bool) (d:int) (v:int)))
    ==> (int_gcd:int#int->int) ((x:int),(y:int)) =
        (int_gcd:int#int->int) ((u:int),(v:int)) [1]
proof
  let x y u v be int;
  assume !(d:int).
             ((int_divides:int->int->bool) (d:int) (x:int) /\
              (int_divides:int->int->bool) (d:int) (y:int)) =
             ((int_divides:int->int->bool) (d:int) (u:int) /\
              (int_divides:int->int->bool) (d:int) (v:int)) [2];
  (int_divides:int->int->bool)
  ((int_gcd:int#int->int) ((x:int),(y:int)))
  (x:int) /\
  (int_divides:int->int->bool)
  ((int_gcd:int#int->int) ((x:int),(y:int)))
  (y:int) [3] by REWRITE_TAC [INT_GCD_DIVIDES];
  (int_divides:int->int->bool)
  ((int_gcd:int#int->int) ((x:int),(y:int)))
  (u:int) /\
  (int_divides:int->int->bool)
  ((int_gcd:int#int->int) ((x:int),(y:int)))
  (v:int) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM (fun th -> REWRITE_TAC [GSYM th])),2,3;
  (int_divides:int->int->bool)
  ((int_gcd:int#int->int) ((x:int),(y:int)))
  ((int_gcd:int#int->int) ((u:int),(v:int))) /\
  (int_divides:int->int->bool)
  ((int_gcd:int#int->int) ((u:int),(v:int)))
  ((int_gcd:int#int->int) ((x:int),(y:int))) [5]
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_DIVIDES_GCD; INT_GCD_DIVIDES]),2,4;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [GSYM INT_DIVIDES_ANTISYM_POS; INT_GCD_POS]),2,5;
|miz}));;

let INT_GCD_LNEG = Miz3_inline.prove
 (`!a b:int. gcd(--a,b) = gcd(a,b)`,
  ("@binding:Library/integer.ml:258:4:INT_GCD_LNEG:0", {miz|!(a:int) (b:int).
    (int_gcd:int#int->int) ((int_neg:int->int) (a:int),(b:int)) =
    (int_gcd:int#int->int) ((a:int),(b:int)) [1]
proof
  let a b be int;
  !(d:int).
      ((int_divides:int->int->bool) (d:int)
       ((int_neg:int->int) (a:int)) /\
       (int_divides:int->int->bool) (d:int) (b:int)) =
      ((int_divides:int->int->bool) (d:int) (a:int) /\
       (int_divides:int->int->bool) (d:int) (b:int)) [2] by INTEGER_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC INT_GCD_EQ),2;
|miz}));;

let INT_GCD_RNEG = Miz3_inline.prove
 (`!a b:int. gcd(a,--b) = gcd(a,b)`,
  ("@binding:Library/integer.ml:262:4:INT_GCD_RNEG:0", {miz|!(a:int) (b:int).
    (int_gcd:int#int->int) ((a:int),(int_neg:int->int) (b:int)) =
    (int_gcd:int#int->int) ((a:int),(b:int)) [1]
proof
  let a b be int;
  !(d:int).
      ((int_divides:int->int->bool) (d:int) (a:int) /\
       (int_divides:int->int->bool) (d:int)
       ((int_neg:int->int) (b:int))) =
      ((int_divides:int->int->bool) (d:int) (a:int) /\
       (int_divides:int->int->bool) (d:int) (b:int)) [2] by INTEGER_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC INT_GCD_EQ),2;
|miz}));;

let INT_GCD_NEG = Miz3_inline.prove
 (`(!a b. gcd(--a,b) = gcd(a,b)) /\
   (!a b. gcd(a,--b) = gcd(a,b))`,
  ("@binding:Library/integer.ml:266:4:INT_GCD_NEG:0", {miz|(!(a:int) (b:int).
     (int_gcd:int#int->int) ((int_neg:int->int) (a:int),(b:int)) =
     (int_gcd:int#int->int) ((a:int),(b:int))) /\
(!(a:int) (b:int).
     (int_gcd:int#int->int) ((a:int),(int_neg:int->int) (b:int)) =
     (int_gcd:int#int->int) ((a:int),(b:int))) [1] by REWRITE_TAC [INT_GCD_LNEG; INT_GCD_RNEG];
|miz}));;

let INT_GCD_LABS = Miz3_inline.prove
 (`!a b. gcd(abs a,b) = gcd(a,b)`,
  ("@binding:Library/integer.ml:271:4:INT_GCD_LABS:0", {miz|!(a:int) (b:int).
    (int_gcd:int#int->int) ((int_abs:int->int) (a:int),(b:int)) =
    (int_gcd:int#int->int) ((a:int),(b:int)) [1]
proof
  !(a:int) (b:int).
      (int_gcd:int#int->int)
      ((if (int_le:int->int->bool) ((int_of_num:num->int)0) (a:int)
        then (a:int)
        else (int_neg:int->int) (a:int)),
       (b:int)) =
      (int_gcd:int#int->int) ((a:int),(b:int)) [2]
    by MESON_TAC [INT_GCD_LNEG];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_ABS]),2;
|miz}));;

let INT_GCD_RABS = Miz3_inline.prove
 (`!a b. gcd(a,abs b) = gcd(a,b)`,
  ("@binding:Library/integer.ml:275:4:INT_GCD_RABS:0", {miz|!(a:int) (b:int).
    (int_gcd:int#int->int) ((a:int),(int_abs:int->int) (b:int)) =
    (int_gcd:int#int->int) ((a:int),(b:int)) [1]
proof
  !(a:int) (b:int).
      (int_gcd:int#int->int)
      ((a:int),
       (if (int_le:int->int->bool) ((int_of_num:num->int)0) (b:int)
        then (b:int)
        else (int_neg:int->int) (b:int))) =
      (int_gcd:int#int->int) ((a:int),(b:int)) [2]
    by MESON_TAC [INT_GCD_RNEG];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_ABS]),2;
|miz}));;

let INT_GCD_ABS = Miz3_inline.prove
 (`(!a b. gcd(abs a,b) = gcd(a,b)) /\
   (!a b. gcd(a,abs b) = gcd(a,b))`,
  ("@binding:Library/integer.ml:279:4:INT_GCD_ABS:0", {miz|(!(a:int) (b:int).
     (int_gcd:int#int->int) ((int_abs:int->int) (a:int),(b:int)) =
     (int_gcd:int#int->int) ((a:int),(b:int))) /\
(!(a:int) (b:int).
     (int_gcd:int#int->int) ((a:int),(int_abs:int->int) (b:int)) =
     (int_gcd:int#int->int) ((a:int),(b:int))) [1] by REWRITE_TAC [INT_GCD_LABS; INT_GCD_RABS];
|miz}));;

let INT_GCD_LMUL = Miz3_inline.prove
 (`!a b c:int. gcd(c * a,c * b) = abs c * gcd(a,b)`,
  ("@binding:Library/integer.ml:284:4:INT_GCD_LMUL:0", {miz|!(a:int) (b:int) (c:int).
    (int_gcd:int#int->int)
    ((int_mul:int->int->int) (c:int) (a:int),
     (int_mul:int->int->int) (c:int) (b:int)) =
    (int_mul:int->int->int) ((int_abs:int->int) (c:int))
    ((int_gcd:int#int->int) ((a:int),(b:int))) [1]
proof
  !(a:int) (b:int) (c:int).
      (int_divides:int->int->bool)
      ((int_gcd:int#int->int)
      ((int_mul:int->int->int) (c:int) (a:int),
       (int_mul:int->int->int) (c:int) (b:int)))
      ((int_mul:int->int->int) (c:int)
      ((int_gcd:int#int->int) ((a:int),(b:int)))) /\
      (int_divides:int->int->bool)
      ((int_mul:int->int->int) (c:int)
      ((int_gcd:int#int->int) ((a:int),(b:int))))
      ((int_gcd:int#int->int)
      ((int_mul:int->int->int) (c:int) (a:int),
       (int_mul:int->int->int) (c:int) (b:int))) [2]
    by CONV_TAC INTEGER_RULE;
  !(a:int) (b:int) (c:int).
      (int_abs:int->int)
      ((int_gcd:int#int->int)
      ((int_mul:int->int->int) (c:int) (a:int),
       (int_mul:int->int->int) (c:int) (b:int))) =
      (int_abs:int->int)
      ((int_mul:int->int->int) (c:int)
      ((int_gcd:int#int->int) ((a:int),(b:int)))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM INT_DIVIDES_ANTISYM_ABS]),2;
  !(a:int) (b:int) (c:int).
      (int_abs:int->int)
      ((int_gcd:int#int->int)
      ((int_mul:int->int->int) (c:int) (a:int),
       (int_mul:int->int->int) (c:int) (b:int))) =
      (int_mul:int->int->int) ((int_abs:int->int) (c:int))
      ((int_abs:int->int) ((int_gcd:int#int->int) ((a:int),(b:int)))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM INT_ABS_MUL]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM INT_ABS_GCD]),4;
|miz}));;

let INT_GCD_RMUL = Miz3_inline.prove
 (`!a b c:int. gcd(a * c,b * c) = gcd(a,b) * abs c`,
  ("@binding:Library/integer.ml:289:4:INT_GCD_RMUL:0", {miz|!(a:int) (b:int) (c:int).
    (int_gcd:int#int->int)
    ((int_mul:int->int->int) (a:int) (c:int),
     (int_mul:int->int->int) (b:int) (c:int)) =
    (int_mul:int->int->int) ((int_gcd:int#int->int) ((a:int),(b:int)))
    ((int_abs:int->int) (c:int)) [1]
proof
  !(a:int) (b:int) (c:int).
      (int_gcd:int#int->int)
      ((int_mul:int->int->int) (c:int) (a:int),
       (int_mul:int->int->int) (c:int) (b:int)) =
      (int_mul:int->int->int) ((int_abs:int->int) (c:int))
      ((int_gcd:int#int->int) ((a:int),(b:int))) [2]
    by REWRITE_TAC [INT_GCD_LMUL];
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [INT_MUL_SYM]),2;
|miz}));;

let INT_GCD_COPRIME_LMUL = Miz3_inline.prove
 (`!a b c:int. coprime(a,b) ==> gcd(a * b,c) = gcd(a,c) * gcd(b,c)`,
  ("@binding:Library/integer.ml:293:4:INT_GCD_COPRIME_LMUL:0", {miz|!(a:int) (b:int) (c:int).
    (int_coprime:int#int->bool) ((a:int),(b:int))
    ==> (int_gcd:int#int->int)
        ((int_mul:int->int->int) (a:int) (b:int),(c:int)) =
        (int_mul:int->int->int)
        ((int_gcd:int#int->int) ((a:int),(c:int)))
        ((int_gcd:int#int->int) ((b:int),(c:int))) [1]
proof
  !(a:int) (b:int) (c:int).
      (int_coprime:int#int->bool) ((a:int),(b:int))
      ==> (int_divides:int->int->bool)
          ((int_gcd:int#int->int)
          ((int_mul:int->int->int) (a:int) (b:int),(c:int)))
          ((int_mul:int->int->int)
           ((int_gcd:int#int->int) ((a:int),(c:int)))
          ((int_gcd:int#int->int) ((b:int),(c:int)))) /\
          (int_divides:int->int->bool)
          ((int_mul:int->int->int)
           ((int_gcd:int#int->int) ((a:int),(c:int)))
          ((int_gcd:int#int->int) ((b:int),(c:int))))
          ((int_gcd:int#int->int)
          ((int_mul:int->int->int) (a:int) (b:int),(c:int))) [2]
    by CONV_TAC INTEGER_RULE;
  !(a:int) (b:int) (c:int).
      (int_coprime:int#int->bool) ((a:int),(b:int))
      ==> (int_abs:int->int)
          ((int_gcd:int#int->int)
          ((int_mul:int->int->int) (a:int) (b:int),(c:int))) =
          (int_abs:int->int)
          ((int_mul:int->int->int)
           ((int_gcd:int#int->int) ((a:int),(c:int)))
          ((int_gcd:int#int->int) ((b:int),(c:int)))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM INT_DIVIDES_ANTISYM_ABS]),2;
  !(a:int) (b:int) (c:int).
      (int_coprime:int#int->bool) ((a:int),(b:int))
      ==> (int_abs:int->int)
          ((int_gcd:int#int->int)
          ((int_mul:int->int->int) (a:int) (b:int),(c:int))) =
          (int_mul:int->int->int)
          ((int_abs:int->int)
          ((int_gcd:int#int->int) ((a:int),(c:int))))
          ((int_abs:int->int)
          ((int_gcd:int#int->int) ((b:int),(c:int)))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM INT_ABS_MUL]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM INT_ABS_GCD]),4;
|miz}));;

let INT_GCD_COPRIME_RMUL = Miz3_inline.prove
 (`!a b c:int. coprime(b,c) ==> gcd(a, b * c) = gcd(a,b) * gcd(a,c)`,
  ("@binding:Library/integer.ml:298:4:INT_GCD_COPRIME_RMUL:0", {miz|!(a:int) (b:int) (c:int).
    (int_coprime:int#int->bool) ((b:int),(c:int))
    ==> (int_gcd:int#int->int)
        ((a:int),(int_mul:int->int->int) (b:int) (c:int)) =
        (int_mul:int->int->int)
        ((int_gcd:int#int->int) ((a:int),(b:int)))
        ((int_gcd:int#int->int) ((a:int),(c:int))) [1]
proof
  !(a:int) (b:int) (c:int).
      (int_coprime:int#int->bool) ((b:int),(c:int))
      ==> (int_gcd:int#int->int)
          ((int_mul:int->int->int) (b:int) (c:int),(a:int)) =
          (int_mul:int->int->int)
          ((int_gcd:int#int->int) ((b:int),(a:int)))
          ((int_gcd:int#int->int) ((c:int),(a:int))) [2]
    by REWRITE_TAC [INT_GCD_COPRIME_LMUL];
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [INT_GCD_SYM]),2;
|miz}));;

let INT_GCD_COPRIME_DIVIDES_LMUL = Miz3_inline.prove
 (`!a b c:int. coprime(a,b) /\ a divides c
                ==> gcd(a * b,c) = abs a * gcd(b,c)`,
  ("@binding:Library/integer.ml:302:4:INT_GCD_COPRIME_DIVIDES_LMUL:0", {miz|!(a:int) (b:int) (c:int).
    (int_coprime:int#int->bool) ((a:int),(b:int)) /\
    (int_divides:int->int->bool) (a:int) (c:int)
    ==> (int_gcd:int#int->int)
        ((int_mul:int->int->int) (a:int) (b:int),(c:int)) =
        (int_mul:int->int->int) ((int_abs:int->int) (a:int))
        ((int_gcd:int#int->int) ((b:int),(c:int))) [1]
proof
  !(a:int) (b:int) (c:int).
      (int_coprime:int#int->bool) ((a:int),(b:int)) /\
      (int_divides:int->int->bool) (a:int) (c:int)
      ==> (int_divides:int->int->bool)
          ((int_gcd:int#int->int)
          ((int_mul:int->int->int) (a:int) (b:int),(c:int)))
          ((int_mul:int->int->int) (a:int)
          ((int_gcd:int#int->int) ((b:int),(c:int)))) /\
          (int_divides:int->int->bool)
          ((int_mul:int->int->int) (a:int)
          ((int_gcd:int#int->int) ((b:int),(c:int))))
          ((int_gcd:int#int->int)
          ((int_mul:int->int->int) (a:int) (b:int),(c:int))) [2]
    by CONV_TAC INTEGER_RULE;
  !(a:int) (b:int) (c:int).
      (int_coprime:int#int->bool) ((a:int),(b:int)) /\
      (int_divides:int->int->bool) (a:int) (c:int)
      ==> (int_abs:int->int)
          ((int_gcd:int#int->int)
          ((int_mul:int->int->int) (a:int) (b:int),(c:int))) =
          (int_abs:int->int)
          ((int_mul:int->int->int) (a:int)
          ((int_gcd:int#int->int) ((b:int),(c:int)))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM INT_DIVIDES_ANTISYM_ABS]),2;
  !(a:int) (b:int) (c:int).
      (int_coprime:int#int->bool) ((a:int),(b:int)) /\
      (int_divides:int->int->bool) (a:int) (c:int)
      ==> (int_abs:int->int)
          ((int_gcd:int#int->int)
          ((int_mul:int->int->int) (a:int) (b:int),(c:int))) =
          (int_mul:int->int->int) ((int_abs:int->int) (a:int))
          ((int_abs:int->int)
          ((int_gcd:int#int->int) ((b:int),(c:int)))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM INT_ABS_MUL]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM INT_ABS_GCD]),4;
|miz}));;

let INT_GCD_COPRIME_DIVIDES_RMUL = Miz3_inline.prove
 (`!a b c:int. coprime(b,c) /\ b divides a
               ==> gcd(a,b * c) = abs b * gcd(a,c)`,
 ("@binding:Library/integer.ml:308:4:INT_GCD_COPRIME_DIVIDES_RMUL:0", {miz|!(a:int) (b:int) (c:int).
    (int_coprime:int#int->bool) ((b:int),(c:int)) /\
    (int_divides:int->int->bool) (b:int) (a:int)
    ==> (int_gcd:int#int->int)
        ((a:int),(int_mul:int->int->int) (b:int) (c:int)) =
        (int_mul:int->int->int) ((int_abs:int->int) (b:int))
        ((int_gcd:int#int->int) ((a:int),(c:int))) [1]
proof
  !(a:int) (b:int) (c:int).
      (int_coprime:int#int->bool) ((b:int),(c:int)) /\
      (int_divides:int->int->bool) (b:int) (a:int)
      ==> (int_gcd:int#int->int)
          ((int_mul:int->int->int) (b:int) (c:int),(a:int)) =
          (int_mul:int->int->int) ((int_abs:int->int) (b:int))
          ((int_gcd:int#int->int) ((c:int),(a:int))) [2]
    by REWRITE_TAC [INT_GCD_COPRIME_DIVIDES_LMUL];
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [INT_GCD_SYM]),2;
|miz}));;

let INT_GCD_COPRIME_EXISTS = Miz3_inline.prove
 (`!a b. ?a' b'. a = a' * gcd(a,b) /\ b = b' * gcd(a,b) /\ coprime(a',b')`,
  ("@binding:Library/integer.ml:314:4:INT_GCD_COPRIME_EXISTS:0", {miz|!(a:int) (b:int).
    ?(a':int) (b':int).
        (a:int) =
        (int_mul:int->int->int) (a':int)
        ((int_gcd:int#int->int) ((a:int),(b:int))) /\
        (b:int) =
        (int_mul:int->int->int) (b':int)
        ((int_gcd:int#int->int) ((a:int),(b:int))) /\
        (int_coprime:int#int->bool) ((a':int),(b':int)) [1]
proof
  let a b be int;
  (int_gcd:int#int->int) ((a:int),(b:int)) = (int_of_num:num->int)0
  ==> (?(a':int) (b':int).
           (a:int) =
           (int_mul:int->int->int) (a':int)
           ((int_gcd:int#int->int) ((a:int),(b:int))) /\
           (b:int) =
           (int_mul:int->int->int) (b':int)
           ((int_gcd:int#int->int) ((a:int),(b:int))) /\
           (int_coprime:int#int->bool) ((a':int),(b':int))) [2]
  proof
    assume (int_gcd:int#int->int) ((a:int),(b:int)) =
           (int_of_num:num->int)0 [3];
    (a:int) = (int_of_num:num->int)0 /\
    (b:int) = (int_of_num:num->int)0
    ==> (?(a':int) (b':int).
             (a:int) =
             (int_mul:int->int->int) (a':int)
             ((int_gcd:int#int->int) ((a:int),(b:int))) /\
             (b:int) =
             (int_mul:int->int->int) (b':int)
             ((int_gcd:int#int->int) ((a:int),(b:int))) /\
             (int_coprime:int#int->bool) ((a':int),(b':int))) [4]
    proof
      assume (a:int) = (int_of_num:num->int)0 /\
             (b:int) = (int_of_num:num->int)0 [5];
      (int_coprime:int#int->bool)
      ((int_of_num:num->int)1,(int_of_num:num->int)1) [6]
        by MIZ3_HOL_CONTEXT [""] (CONV_TAC INTEGER_RULE),5;
      (int_of_num:num->int)0 =
      (int_mul:int->int->int) ((int_of_num:num->int)1)
      ((int_abs:int->int) ((int_of_num:num->int)0)) /\
      (int_of_num:num->int)0 =
      (int_mul:int->int->int) ((int_of_num:num->int)1)
      ((int_abs:int->int) ((int_of_num:num->int)0)) /\
      (int_coprime:int#int->bool)
      ((int_of_num:num->int)1,(int_of_num:num->int)1) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC INT_REDUCE_CONV),5,6;
      (a:int) =
      (int_mul:int->int->int) ((int_of_num:num->int)1)
      ((int_gcd:int#int->int) ((a:int),(b:int))) /\
      (b:int) =
      (int_mul:int->int->int) ((int_of_num:num->int)1)
      ((int_gcd:int#int->int) ((a:int),(b:int))) /\
      (int_coprime:int#int->bool)
      ((int_of_num:num->int)1,(int_of_num:num->int)1) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_GCD_0]),5,7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT (EXISTS_TAC (parse_term "&1:int"))),5,8;
    ?(a':int) (b':int).
        (a:int) =
        (int_mul:int->int->int) (a':int)
        ((int_gcd:int#int->int) ((a:int),(b:int))) /\
        (b:int) =
        (int_mul:int->int->int) (b':int)
        ((int_gcd:int#int->int) ((a:int),(b:int))) /\
        (int_coprime:int#int->bool) ((a':int),(b':int)) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [INT_GCD_EQ_0])),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),3,9;
  ~((int_gcd:int#int->int) ((a:int),(b:int)) = (int_of_num:num->int)0)
  ==> (?(a':int) (b':int).
           (a:int) =
           (int_mul:int->int->int) (a':int)
           ((int_gcd:int#int->int) ((a:int),(b:int))) /\
           (b:int) =
           (int_mul:int->int->int) (b':int)
           ((int_gcd:int#int->int) ((a:int),(b:int))) /\
           (int_coprime:int#int->bool) ((a':int),(b':int))) [10]
  proof
    assume ~((int_gcd:int#int->int) ((a:int),(b:int)) =
             (int_of_num:num->int)0) [11];
    ~((int_gcd:int#int->int) ((a:int),(b:int)) =
      (int_of_num:num->int)0)
    ==> (?(a':int) (b':int).
             (a:int) =
             (int_mul:int->int->int) (a':int)
             ((int_gcd:int#int->int) ((a:int),(b:int))) /\
             (b:int) =
             (int_mul:int->int->int) (b':int)
             ((int_gcd:int#int->int) ((a:int),(b:int))) /\
             (int_coprime:int#int->bool) ((a':int),(b':int))) [12]
      by CONV_TAC INTEGER_RULE;
  qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),11,12;
qed
  by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "gcd(a,b):int = &0")),2,10;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Lemmas about lcms.                                                        *)
(* ------------------------------------------------------------------------- *)

let INT_ABS_LCM = Miz3_inline.prove
 (`!a b. abs(lcm(a,b)) = lcm(a,b)`,
  ("@binding:Library/integer.ml:326:4:INT_ABS_LCM:0", {miz|!(a:int) (b:int).
    (int_abs:int->int) ((int_lcm:int#int->int) ((a:int),(b:int))) =
    (int_lcm:int#int->int) ((a:int),(b:int)) [1] by REWRITE_TAC [INT_ABS; INT_LCM_POS];
|miz}));;

let INT_LCM_EQ_0 = Miz3_inline.prove
 (`!m n. lcm(m,n) = &0 <=> m = &0 \/ n = &0`,
  ("@binding:Library/integer.ml:330:4:INT_LCM_EQ_0:0", {miz|!(m:int) (n:int).
    ((int_lcm:int#int->int) ((m:int),(n:int)) = (int_of_num:num->int)0) =
    ((m:int) = (int_of_num:num->int)0 \/
     (n:int) = (int_of_num:num->int)0) [1]
proof
  !(m:int) (n:int).
      (int_divides:int->int->bool)
      ((int_mul:int->int->int) ((int_of_num:num->int)0)
      ((int_gcd:int#int->int) ((m:int),(n:int))))
      ((int_mul:int->int->int) (m:int) (n:int)) =
      ((int_divides:int->int->bool) ((int_of_num:num->int)0) (m:int) \/
       (int_divides:int->int->bool) ((int_of_num:num->int)0) (n:int)) [2]
    by INTEGER_TAC;
  !(m:int) (n:int).
      (int_divides:int->int->bool) ((int_of_num:num->int)0)
      ((int_lcm:int#int->int) ((m:int),(n:int))) =
      ((int_divides:int->int->bool) ((int_of_num:num->int)0) (m:int) \/
       (int_divides:int->int->bool) ((int_of_num:num->int)0) (n:int)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_DIVIDES_LCM_GCD]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INTEGER_RULE (parse_term "n:int = &0 <=> &0 divides n")]),3;
|miz}));;

let INT_DIVIDES_LCM = Miz3_inline.prove
 (`!m n r. r divides m \/ r divides n ==> r divides lcm(m,n)`,
  ("@binding:Library/integer.ml:335:4:INT_DIVIDES_LCM:0", {miz|!(m:int) (n:int) (r:int).
    (int_divides:int->int->bool) (r:int) (m:int) \/
    (int_divides:int->int->bool) (r:int) (n:int)
    ==> (int_divides:int->int->bool) (r:int)
        ((int_lcm:int#int->int) ((m:int),(n:int))) [1]
proof
  !(m:int) (n:int) (r:int).
      (int_divides:int->int->bool) (r:int) (m:int) \/
      (int_divides:int->int->bool) (r:int) (n:int)
      ==> (int_divides:int->int->bool)
          ((int_mul:int->int->int) (r:int)
          ((int_gcd:int#int->int) ((m:int),(n:int))))
          ((int_mul:int->int->int) (m:int) (n:int)) [2] by INTEGER_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_DIVIDES_LCM_GCD]),2;
|miz}));;

let INT_LCM_0 = Miz3_inline.prove
 (`(!n. lcm(&0,n) = &0) /\ (!n. lcm(n,&0) = &0)`,
  ("@binding:Library/integer.ml:339:4:INT_LCM_0:0", {miz|(!(n:int).
     (int_lcm:int#int->int) ((int_of_num:num->int)0,(n:int)) =
     (int_of_num:num->int)0) /\
(!(n:int).
     (int_lcm:int#int->int) ((n:int),(int_of_num:num->int)0) =
     (int_of_num:num->int)0) [1] by REWRITE_TAC [INT_LCM_EQ_0];
|miz}));;

let INT_LCM_1 = Miz3_inline.prove
 (`(!n. lcm(&1,n) = abs n) /\ (!n. lcm(n,&1) = abs n)`,
  ("@binding:Library/integer.ml:343:4:INT_LCM_1:0", {miz|(!(n:int).
     (int_lcm:int#int->int) ((int_of_num:num->int)1,(n:int)) =
     (int_abs:int->int) (n:int)) /\
(!(n:int).
     (int_lcm:int#int->int) ((n:int),(int_of_num:num->int)1) =
     (int_abs:int->int) (n:int)) [1]
proof
  !(n:int).
      (if (n:int) = (int_of_num:num->int)0
       then (int_of_num:num->int)0
       else (int_abs:int->int) (n:int) div (int_of_num:num->int)1) =
      (int_abs:int->int) (n:int) [2]
  proof
    let n be int;
    (n:int) = (int_of_num:num->int)0
    ==> (int_of_num:num->int)0 = (int_abs:int->int) (n:int) [3]
    proof
      assume (n:int) = (int_of_num:num->int)0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_DIV_1; INT_ABS_NUM]),4;
    ~((n:int) = (int_of_num:num->int)0)
    ==> (int_abs:int->int) (n:int) div (int_of_num:num->int)1 =
        (int_abs:int->int) (n:int) [5]
    proof
      assume ~((n:int) = (int_of_num:num->int)0) [6];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_DIV_1; INT_ABS_NUM]),6;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,5;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [int_lcm; INT_MUL_LID; INT_MUL_RID; INT_GCD_1]),2;
|miz}));;

let INT_LCM_UNIQUE_ABS = Miz3_inline.prove
 (`!a b m.
        lcm(a,b) = abs m <=>
        a divides m /\
        b divides m /\
        (!n. a divides n /\ b divides n  ==> m divides n)`,
  ("@binding:Library/integer.ml:349:4:INT_LCM_UNIQUE_ABS:0", {miz|!(a:int) (b:int) (m:int).
    ((int_lcm:int#int->int) ((a:int),(b:int)) =
     (int_abs:int->int) (m:int)) =
    ((int_divides:int->int->bool) (a:int) (m:int) /\
     (int_divides:int->int->bool) (b:int) (m:int) /\
     (!(n:int).
          (int_divides:int->int->bool) (a:int) (n:int) /\
          (int_divides:int->int->bool) (b:int) (n:int)
          ==> (int_divides:int->int->bool) (m:int) (n:int))) [1]
proof
  let a b m be int;
  (!(d:int).
       ((int_divides:int->int->bool) (a:int) (d:int) /\
        (int_divides:int->int->bool) (b:int) (d:int)) =
       (int_divides:int->int->bool) (m:int) (d:int)) =
  ((int_divides:int->int->bool) (a:int) (m:int) /\
   (int_divides:int->int->bool) (b:int) (m:int) /\
   (!(n:int).
        (int_divides:int->int->bool) (a:int) (n:int) /\
        (int_divides:int->int->bool) (b:int) (n:int)
        ==> (int_divides:int->int->bool) (m:int) (n:int))) [2]
    by MESON_TAC [INT_DIVIDES_REFL; INT_DIVIDES_TRANS];
  (!(d:int).
       (int_divides:int->int->bool)
       ((int_lcm:int#int->int) ((a:int),(b:int)))
       (d:int) =
       (int_divides:int->int->bool) (m:int) (d:int)) =
  ((int_divides:int->int->bool) (a:int) (m:int) /\
   (int_divides:int->int->bool) (b:int) (m:int) /\
   (!(n:int).
        (int_divides:int->int->bool) (a:int) (n:int) /\
        (int_divides:int->int->bool) (b:int) (n:int)
        ==> (int_divides:int->int->bool) (m:int) (n:int))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_LCM_DIVIDES]),2;
  ((int_abs:int->int) ((int_lcm:int#int->int) ((a:int),(b:int))) =
   (int_abs:int->int) (m:int)) =
  ((int_divides:int->int->bool) (a:int) (m:int) /\
   (int_divides:int->int->bool) (b:int) (m:int) /\
   (!(n:int).
        (int_divides:int->int->bool) (a:int) (n:int) /\
        (int_divides:int->int->bool) (b:int) (n:int)
        ==> (int_divides:int->int->bool) (m:int) (n:int))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM INT_DIVIDES_ANTISYM_ABS; INT_DIVIDES_ANTISYM_MULTIPLES]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM INT_ABS_LCM]),4;
|miz}));;

let INT_LCM_UNIQUE = Miz3_inline.prove
 (`!a b m.
        lcm(a,b) = m <=>
        &0 <= m /\
        a divides m /\
        b divides m /\
        (!n. a divides n /\ b divides n ==> m divides n)`,
  ("@binding:Library/integer.ml:360:4:INT_LCM_UNIQUE:0", {miz|!(a:int) (b:int) (m:int).
    ((int_lcm:int#int->int) ((a:int),(b:int)) = (m:int)) =
    ((int_le:int->int->bool) ((int_of_num:num->int)0) (m:int) /\
     (int_divides:int->int->bool) (a:int) (m:int) /\
     (int_divides:int->int->bool) (b:int) (m:int) /\
     (!(n:int).
          (int_divides:int->int->bool) (a:int) (n:int) /\
          (int_divides:int->int->bool) (b:int) (n:int)
          ==> (int_divides:int->int->bool) (m:int) (n:int))) [1]
proof
  let a b m be int;
  (int_le:int->int->bool) ((int_of_num:num->int)0)
  ((int_lcm:int#int->int) ((a:int),(b:int)))
  ==> ((int_lcm:int#int->int) ((a:int),(b:int)) = (m:int)) =
      ((int_le:int->int->bool) ((int_of_num:num->int)0) (m:int) /\
       (int_lcm:int#int->int) ((a:int),(b:int)) =
       (int_abs:int->int) (m:int)) [2] by INT_ARITH_TAC;
  ((int_lcm:int#int->int) ((a:int),(b:int)) = (m:int)) =
  ((int_le:int->int->bool) ((int_of_num:num->int)0) (m:int) /\
   (int_lcm:int#int->int) ((a:int),(b:int)) =
   (int_abs:int->int) (m:int)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPECL [parse_term "a:int"; parse_term "b:int"] INT_LCM_POS)),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM INT_LCM_UNIQUE_ABS]),3;
|miz}));;

let INT_LCM_EQ = Miz3_inline.prove
 (`!x y u v.
        (!m. x divides m /\ y divides m <=> u divides m /\ v divides m)
        ==> lcm(x,y) = lcm(u,v)`,
  ("@binding:Library/integer.ml:370:4:INT_LCM_EQ:0", {miz|!(x:int) (y:int) (u:int) (v:int).
    (!(m:int).
         ((int_divides:int->int->bool) (x:int) (m:int) /\
          (int_divides:int->int->bool) (y:int) (m:int)) =
         ((int_divides:int->int->bool) (u:int) (m:int) /\
          (int_divides:int->int->bool) (v:int) (m:int)))
    ==> (int_lcm:int#int->int) ((x:int),(y:int)) =
        (int_lcm:int#int->int) ((u:int),(v:int)) [1]
proof
  let x y u v be int;
  assume !(m:int).
             ((int_divides:int->int->bool) (x:int) (m:int) /\
              (int_divides:int->int->bool) (y:int) (m:int)) =
             ((int_divides:int->int->bool) (u:int) (m:int) /\
              (int_divides:int->int->bool) (v:int) (m:int)) [2];
  !(d:int).
      (int_divides:int->int->bool)
      ((int_lcm:int#int->int) ((x:int),(y:int)))
      (d:int) =
      (int_divides:int->int->bool)
      ((int_lcm:int#int->int) ((u:int),(v:int)))
      (d:int) [3]
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_LCM_DIVIDES]),2;
  (int_abs:int->int) ((int_lcm:int#int->int) ((x:int),(y:int))) =
  (int_abs:int->int) ((int_lcm:int#int->int) ((u:int),(v:int))) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM INT_DIVIDES_ANTISYM_ABS; INT_DIVIDES_ANTISYM_MULTIPLES]),2,3;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [GSYM INT_ABS_LCM]),2,4;
|miz}));;

let INT_LCM_REFL = Miz3_inline.prove
 (`!n. lcm(n,n) = abs n`,
  ("@binding:Library/integer.ml:378:4:INT_LCM_REFL:0", {miz|!(n:int).
    (int_lcm:int#int->int) ((n:int),(n:int)) =
    (int_abs:int->int) (n:int) [1]
proof
  !(n:int).
      (if (n:int) = (int_of_num:num->int)0
       then (int_of_num:num->int)0
       else (int_abs:int->int)
            ((int_mul:int->int->int) (n:int) (n:int)) div
            (int_abs:int->int) (n:int)) =
      (int_abs:int->int) (n:int) [2]
  proof
    let n be int;
    (n:int) = (int_of_num:num->int)0
    ==> (int_of_num:num->int)0 = (int_abs:int->int) (n:int) [3]
    proof
      assume (n:int) = (int_of_num:num->int)0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_ABS_NUM; INT_ABS_MUL]),4;
    ~((n:int) = (int_of_num:num->int)0)
    ==> (int_abs:int->int) ((int_mul:int->int->int) (n:int) (n:int)) div
        (int_abs:int->int) (n:int) =
        (int_abs:int->int) (n:int) [5]
    proof
      assume ~((n:int) = (int_of_num:num->int)0) [6];
      (int_mul:int->int->int) ((int_abs:int->int) (n:int))
      ((int_abs:int->int) (n:int)) div
      (int_abs:int->int) (n:int) =
      (int_abs:int->int) (n:int) [7]
        by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [INT_DIV_MUL; INT_ABS_ZERO]),6;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_ABS_NUM; INT_ABS_MUL]),6,7;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,5;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_lcm; INT_GCD_REFL; INT_ENTIRE]),2;
|miz}));;

let INT_LCM_SYM = Miz3_inline.prove
 (`!m n. lcm(m,n) = lcm(n,m)`,
  ("@binding:Library/integer.ml:385:4:INT_LCM_SYM:0", {miz|!(m:int) (n:int).
    (int_lcm:int#int->int) ((m:int),(n:int)) =
    (int_lcm:int#int->int) ((n:int),(m:int)) [1] by REWRITE_TAC [int_lcm; INT_GCD_SYM; INT_MUL_SYM];
|miz}));;

let INT_LCM_ASSOC = Miz3_inline.prove
 (`!m n p. lcm(m,lcm(n,p)) = lcm(lcm(m,n),p)`,
  ("@binding:Library/integer.ml:389:4:INT_LCM_ASSOC:0", {miz|!(m:int) (n:int) (p:int).
    (int_lcm:int#int->int)
    ((m:int),(int_lcm:int#int->int) ((n:int),(p:int))) =
    (int_lcm:int#int->int)
    ((int_lcm:int#int->int) ((m:int),(n:int)),(p:int)) [1]
proof
  let m n p be int;
  !(d:int).
      ((int_divides:int->int->bool) (m:int) (d:int) /\
       (int_divides:int->int->bool) (n:int) (d:int) /\
       (int_divides:int->int->bool) (p:int) (d:int)) =
      (((int_divides:int->int->bool) (m:int) (d:int) /\
        (int_divides:int->int->bool) (n:int) (d:int)) /\
       (int_divides:int->int->bool) (p:int) (d:int)) [2]
    by REWRITE_TAC [CONJ_ASSOC];
  !(d:int).
      (int_divides:int->int->bool)
      ((int_lcm:int#int->int)
      ((m:int),(int_lcm:int#int->int) ((n:int),(p:int))))
      (d:int) =
      (int_divides:int->int->bool)
      ((int_lcm:int#int->int)
      ((int_lcm:int#int->int) ((m:int),(n:int)),(p:int)))
      (d:int) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_LCM_DIVIDES]),2;
  (int_abs:int->int)
  ((int_lcm:int#int->int)
  ((m:int),(int_lcm:int#int->int) ((n:int),(p:int)))) =
  (int_abs:int->int)
  ((int_lcm:int#int->int)
  ((int_lcm:int#int->int) ((m:int),(n:int)),(p:int))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM INT_DIVIDES_ANTISYM_ABS; INT_DIVIDES_ANTISYM_MULTIPLES]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM INT_ABS_LCM]),4;
|miz}));;

let INT_LCM_LNEG = Miz3_inline.prove
 (`!a b:int. lcm(--a,b) = lcm(a,b)`,
  ("@binding:Library/integer.ml:395:4:INT_LCM_LNEG:0", {miz|!(a:int) (b:int).
    (int_lcm:int#int->int) ((int_neg:int->int) (a:int),(b:int)) =
    (int_lcm:int#int->int) ((a:int),(b:int)) [1] by SIMP_TAC [int_lcm; INT_MUL_LNEG; INT_ABS_NEG; INT_GCD_LNEG; INT_NEG_EQ_0];
|miz}));;

let INT_LCM_RNEG = Miz3_inline.prove
 (`!a b:int. lcm(a,--b) = lcm(a,b)`,
  ("@binding:Library/integer.ml:399:4:INT_LCM_RNEG:0", {miz|!(a:int) (b:int).
    (int_lcm:int#int->int) ((a:int),(int_neg:int->int) (b:int)) =
    (int_lcm:int#int->int) ((a:int),(b:int)) [1] by SIMP_TAC [int_lcm; INT_MUL_RNEG; INT_ABS_NEG; INT_GCD_RNEG; INT_NEG_EQ_0];
|miz}));;

let INT_LCM_NEG = Miz3_inline.prove
 (`(!a b. lcm(--a,b) = lcm(a,b)) /\
   (!a b. lcm(a,--b) = lcm(a,b))`,
  ("@binding:Library/integer.ml:403:4:INT_LCM_NEG:0", {miz|(!(a:int) (b:int).
     (int_lcm:int#int->int) ((int_neg:int->int) (a:int),(b:int)) =
     (int_lcm:int#int->int) ((a:int),(b:int))) /\
(!(a:int) (b:int).
     (int_lcm:int#int->int) ((a:int),(int_neg:int->int) (b:int)) =
     (int_lcm:int#int->int) ((a:int),(b:int))) [1] by REWRITE_TAC [INT_LCM_LNEG; INT_LCM_RNEG];
|miz}));;

let INT_LCM_LABS = Miz3_inline.prove
 (`!a b. lcm(abs a,b) = lcm(a,b)`,
  ("@binding:Library/integer.ml:408:4:INT_LCM_LABS:0", {miz|!(a:int) (b:int).
    (int_lcm:int#int->int) ((int_abs:int->int) (a:int),(b:int)) =
    (int_lcm:int#int->int) ((a:int),(b:int)) [1]
proof
  !(a:int) (b:int).
      (int_lcm:int#int->int)
      ((if (int_le:int->int->bool) ((int_of_num:num->int)0) (a:int)
        then (a:int)
        else (int_neg:int->int) (a:int)),
       (b:int)) =
      (int_lcm:int#int->int) ((a:int),(b:int)) [2]
    by MESON_TAC [INT_LCM_LNEG];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_ABS]),2;
|miz}));;

let INT_LCM_RABS = Miz3_inline.prove
 (`!a b. lcm(a,abs b) = lcm(a,b)`,
  ("@binding:Library/integer.ml:412:4:INT_LCM_RABS:0", {miz|!(a:int) (b:int).
    (int_lcm:int#int->int) ((a:int),(int_abs:int->int) (b:int)) =
    (int_lcm:int#int->int) ((a:int),(b:int)) [1]
proof
  !(a:int) (b:int).
      (int_lcm:int#int->int)
      ((a:int),
       (if (int_le:int->int->bool) ((int_of_num:num->int)0) (b:int)
        then (b:int)
        else (int_neg:int->int) (b:int))) =
      (int_lcm:int#int->int) ((a:int),(b:int)) [2]
    by MESON_TAC [INT_LCM_RNEG];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_ABS]),2;
|miz}));;

let INT_LCM_ABS = Miz3_inline.prove
 (`(!a b. lcm(abs a,b) = lcm(a,b)) /\
   (!a b. lcm(a,abs b) = lcm(a,b))`,
  ("@binding:Library/integer.ml:416:4:INT_LCM_ABS:0", {miz|(!(a:int) (b:int).
     (int_lcm:int#int->int) ((int_abs:int->int) (a:int),(b:int)) =
     (int_lcm:int#int->int) ((a:int),(b:int))) /\
(!(a:int) (b:int).
     (int_lcm:int#int->int) ((a:int),(int_abs:int->int) (b:int)) =
     (int_lcm:int#int->int) ((a:int),(b:int))) [1] by REWRITE_TAC [INT_LCM_LABS; INT_LCM_RABS];
|miz}));;

let INT_LCM_LMUL = Miz3_inline.prove
 (`!a b c:int. lcm(c * a,c * b) = abs c * lcm(a,b)`,
  ("@binding:Library/integer.ml:421:4:INT_LCM_LMUL:0", {miz|!(a:int) (b:int) (c:int).
    (int_lcm:int#int->int)
    ((int_mul:int->int->int) (c:int) (a:int),
     (int_mul:int->int->int) (c:int) (b:int)) =
    (int_mul:int->int->int) ((int_abs:int->int) (c:int))
    ((int_lcm:int#int->int) ((a:int),(b:int))) [1]
proof
  !(c:int) (a:int) (b:int).
      (int_lcm:int#int->int)
      ((int_mul:int->int->int) (c:int) (a:int),
       (int_mul:int->int->int) (c:int) (b:int)) =
      (int_mul:int->int->int) ((int_abs:int->int) (c:int))
      ((int_lcm:int#int->int) ((a:int),(b:int))) [2]
  proof
    let c a b be int;
    (c:int) = (int_of_num:num->int)0
    ==> (b:int) = (int_of_num:num->int)0
    ==> (a:int) = (int_of_num:num->int)0
    ==> (int_lcm:int#int->int)
        ((int_mul:int->int->int) (c:int) (a:int),
         (int_mul:int->int->int) (c:int) (b:int)) =
        (int_mul:int->int->int) ((int_abs:int->int) (c:int))
        ((int_lcm:int#int->int) ((a:int),(b:int))) [3]
    proof
      assume (c:int) = (int_of_num:num->int)0 [4];
      assume (b:int) = (int_of_num:num->int)0 [5];
      assume (a:int) = (int_of_num:num->int)0 [6];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [INT_MUL_LZERO; INT_MUL_RZERO; INT_ABS_NUM; INT_LCM_0]),6,5,4;
    ~((c:int) = (int_of_num:num->int)0)
    ==> (b:int) = (int_of_num:num->int)0
    ==> (a:int) = (int_of_num:num->int)0
    ==> (int_lcm:int#int->int)
        ((int_mul:int->int->int) (c:int) (a:int),
         (int_mul:int->int->int) (c:int) (b:int)) =
        (int_mul:int->int->int) ((int_abs:int->int) (c:int))
        ((int_lcm:int#int->int) ((a:int),(b:int))) [7]
    proof
      assume ~((c:int) = (int_of_num:num->int)0) [8];
      assume (b:int) = (int_of_num:num->int)0 [9];
      assume (a:int) = (int_of_num:num->int)0 [10];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [INT_MUL_LZERO; INT_MUL_RZERO; INT_ABS_NUM; INT_LCM_0]),10,9,8;
    (c:int) = (int_of_num:num->int)0
    ==> ~((b:int) = (int_of_num:num->int)0)
    ==> (a:int) = (int_of_num:num->int)0
    ==> (int_lcm:int#int->int)
        ((int_mul:int->int->int) (c:int) (a:int),
         (int_mul:int->int->int) (c:int) (b:int)) =
        (int_mul:int->int->int) ((int_abs:int->int) (c:int))
        ((int_lcm:int#int->int) ((a:int),(b:int))) [11]
    proof
      assume (c:int) = (int_of_num:num->int)0 [12];
      assume ~((b:int) = (int_of_num:num->int)0) [13];
      assume (a:int) = (int_of_num:num->int)0 [14];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [INT_MUL_LZERO; INT_MUL_RZERO; INT_ABS_NUM; INT_LCM_0]),14,13,12;
    ~((c:int) = (int_of_num:num->int)0)
    ==> ~((b:int) = (int_of_num:num->int)0)
    ==> (a:int) = (int_of_num:num->int)0
    ==> (int_lcm:int#int->int)
        ((int_mul:int->int->int) (c:int) (a:int),
         (int_mul:int->int->int) (c:int) (b:int)) =
        (int_mul:int->int->int) ((int_abs:int->int) (c:int))
        ((int_lcm:int#int->int) ((a:int),(b:int))) [15]
    proof
      assume ~((c:int) = (int_of_num:num->int)0) [16];
      assume ~((b:int) = (int_of_num:num->int)0) [17];
      assume (a:int) = (int_of_num:num->int)0 [18];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [INT_MUL_LZERO; INT_MUL_RZERO; INT_ABS_NUM; INT_LCM_0]),18,17,16;
    (c:int) = (int_of_num:num->int)0
    ==> (b:int) = (int_of_num:num->int)0
    ==> ~((a:int) = (int_of_num:num->int)0)
    ==> (int_lcm:int#int->int)
        ((int_mul:int->int->int) (c:int) (a:int),
         (int_mul:int->int->int) (c:int) (b:int)) =
        (int_mul:int->int->int) ((int_abs:int->int) (c:int))
        ((int_lcm:int#int->int) ((a:int),(b:int))) [19]
    proof
      assume (c:int) = (int_of_num:num->int)0 [20];
      assume (b:int) = (int_of_num:num->int)0 [21];
      assume ~((a:int) = (int_of_num:num->int)0) [22];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [INT_MUL_LZERO; INT_MUL_RZERO; INT_ABS_NUM; INT_LCM_0]),22,21,20;
    ~((c:int) = (int_of_num:num->int)0)
    ==> (b:int) = (int_of_num:num->int)0
    ==> ~((a:int) = (int_of_num:num->int)0)
    ==> (int_lcm:int#int->int)
        ((int_mul:int->int->int) (c:int) (a:int),
         (int_mul:int->int->int) (c:int) (b:int)) =
        (int_mul:int->int->int) ((int_abs:int->int) (c:int))
        ((int_lcm:int#int->int) ((a:int),(b:int))) [23]
    proof
      assume ~((c:int) = (int_of_num:num->int)0) [24];
      assume (b:int) = (int_of_num:num->int)0 [25];
      assume ~((a:int) = (int_of_num:num->int)0) [26];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [INT_MUL_LZERO; INT_MUL_RZERO; INT_ABS_NUM; INT_LCM_0]),26,25,24;
    (c:int) = (int_of_num:num->int)0
    ==> ~((b:int) = (int_of_num:num->int)0)
    ==> ~((a:int) = (int_of_num:num->int)0)
    ==> (int_lcm:int#int->int)
        ((int_mul:int->int->int) (c:int) (a:int),
         (int_mul:int->int->int) (c:int) (b:int)) =
        (int_mul:int->int->int) ((int_abs:int->int) (c:int))
        ((int_lcm:int#int->int) ((a:int),(b:int))) [27]
    proof
      assume (c:int) = (int_of_num:num->int)0 [28];
      assume ~((b:int) = (int_of_num:num->int)0) [29];
      assume ~((a:int) = (int_of_num:num->int)0) [30];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [INT_MUL_LZERO; INT_MUL_RZERO; INT_ABS_NUM; INT_LCM_0]),30,29,28;
    ~((c:int) = (int_of_num:num->int)0)
    ==> ~((b:int) = (int_of_num:num->int)0)
    ==> ~((a:int) = (int_of_num:num->int)0)
    ==> (int_lcm:int#int->int)
        ((int_mul:int->int->int) (c:int) (a:int),
         (int_mul:int->int->int) (c:int) (b:int)) =
        (int_mul:int->int->int) ((int_abs:int->int) (c:int))
        ((int_lcm:int#int->int) ((a:int),(b:int))) [31]
    proof
      assume ~((c:int) = (int_of_num:num->int)0) [32];
      assume ~((b:int) = (int_of_num:num->int)0) [33];
      assume ~((a:int) = (int_of_num:num->int)0) [34];
      (int_abs:int->int)
      ((int_mul:int->int->int) (c:int)
      ((int_mul:int->int->int) (c:int)
      ((int_mul:int->int->int) (a:int) (b:int)))) =
      (int_mul:int->int->int) ((int_abs:int->int) (c:int))
      ((int_mul:int->int->int) ((int_abs:int->int) (c:int))
      ((int_abs:int->int) ((int_mul:int->int->int) (a:int) (b:int)))) [35]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [INT_ABS_MUL; INT_MUL_AC]),34,33,32;
      (int_abs:int->int)
      ((int_mul:int->int->int)
       ((int_mul:int->int->int) (c:int) (a:int))
      ((int_mul:int->int->int) (c:int) (b:int))) =
      (int_mul:int->int->int)
      ((int_mul:int->int->int) ((int_abs:int->int) (c:int))
      ((int_lcm:int#int->int) ((a:int),(b:int))))
      ((int_gcd:int#int->int)
      ((int_mul:int->int->int) (c:int) (a:int),
       (int_mul:int->int->int) (c:int) (b:int))) [36]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC
  [INT_GCD_LMUL;
  INT_MUL_LCM_GCD;
  INT_ARITH (parse_term "(x * a) * x * b:int = x * x * a * b")]),34,33,32,35;
      ~((int_gcd:int#int->int)
        ((int_mul:int->int->int) (c:int) (a:int),
         (int_mul:int->int->int) (c:int) (b:int)) =
        (int_of_num:num->int)0) /\
      (int_mul:int->int->int)
      ((int_lcm:int#int->int)
      ((int_mul:int->int->int) (c:int) (a:int),
       (int_mul:int->int->int) (c:int) (b:int)))
      ((int_gcd:int#int->int)
      ((int_mul:int->int->int) (c:int) (a:int),
       (int_mul:int->int->int) (c:int) (b:int))) =
      (int_mul:int->int->int)
      ((int_mul:int->int->int) ((int_abs:int->int) (c:int))
      ((int_lcm:int#int->int) ((a:int),(b:int))))
      ((int_gcd:int#int->int)
      ((int_mul:int->int->int) (c:int) (a:int),
       (int_mul:int->int->int) (c:int) (b:int))) [37]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [INT_GCD_EQ_0; INT_ENTIRE; INT_MUL_LCM_GCD]),34,33,32,36;
      ?(x:int).
          ~((x:int) = (int_of_num:num->int)0) /\
          (int_mul:int->int->int)
          ((int_lcm:int#int->int)
          ((int_mul:int->int->int) (c:int) (a:int),
           (int_mul:int->int->int) (c:int) (b:int)))
          (x:int) =
          (int_mul:int->int->int)
          ((int_mul:int->int->int) ((int_abs:int->int) (c:int))
          ((int_lcm:int#int->int) ((a:int),(b:int))))
          (x:int) [38]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "gcd(c * a:int,c * b)")),34,33,32,37;
      (int_lcm:int#int->int)
      ((int_mul:int->int->int) (c:int) (a:int),
       (int_mul:int->int->int) (c:int) (b:int)) =
      (int_mul:int->int->int) ((int_abs:int->int) (c:int))
      ((int_lcm:int#int->int) ((a:int),(b:int))) [39]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (INT_RING (parse_term "!x:int. ~(x = &0) /\\ a * x = b * x ==> a = b"))),34,33,32,38;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [INT_MUL_LZERO; INT_MUL_RZERO; INT_ABS_NUM; INT_LCM_0]),34,33,32,39;
  qed
    by MIZ3_HOL_BRANCHES [] 8 (MAP_EVERY ASM_CASES_TAC
  [parse_term "a:int = &0"; parse_term "b:int = &0"; parse_term "c:int = &0"]),3,7,11,15,19,23,27,31;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let INT_LCM_RMUL = Miz3_inline.prove
 (`!a b c:int. lcm(a * c,b * c) = lcm(a,b) * abs c`,
  ("@binding:Library/integer.ml:433:4:INT_LCM_RMUL:0", {miz|!(a:int) (b:int) (c:int).
    (int_lcm:int#int->int)
    ((int_mul:int->int->int) (a:int) (c:int),
     (int_mul:int->int->int) (b:int) (c:int)) =
    (int_mul:int->int->int) ((int_lcm:int#int->int) ((a:int),(b:int)))
    ((int_abs:int->int) (c:int)) [1]
proof
  !(a:int) (b:int) (c:int).
      (int_lcm:int#int->int)
      ((int_mul:int->int->int) (c:int) (a:int),
       (int_mul:int->int->int) (c:int) (b:int)) =
      (int_mul:int->int->int) ((int_abs:int->int) (c:int))
      ((int_lcm:int#int->int) ((a:int),(b:int))) [2]
    by REWRITE_TAC [INT_LCM_LMUL];
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [INT_MUL_SYM]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* More lemmas about coprimality.                                            *)
(* ------------------------------------------------------------------------- *)

let INT_COPRIME = Miz3_inline.prove
 (`!a b. coprime(a,b) <=> !d. d divides a /\ d divides b ==> d divides &1`,
  ("@binding:Library/integer.ml:441:4:INT_COPRIME:0", {miz|!(a:int) (b:int).
    (int_coprime:int#int->bool) ((a:int),(b:int)) =
    (!(d:int).
         (int_divides:int->int->bool) (d:int) (a:int) /\
         (int_divides:int->int->bool) (d:int) (b:int)
         ==> (int_divides:int->int->bool) (d:int)
             ((int_of_num:num->int)1)) [1] by REWRITE_TAC [INT_COPRIME_GCD; INT_GCD_UNIQUE; INT_POS; INT_DIVIDES_1];
|miz}));;

let INT_COPRIME_ALT = Miz3_inline.prove
 (`!a b. coprime(a,b) <=> !d. d divides a /\ d divides b <=> d divides &1`,
  ("@binding:Library/integer.ml:445:4:INT_COPRIME_ALT:0", {miz|!(a:int) (b:int).
    (int_coprime:int#int->bool) ((a:int),(b:int)) =
    (!(d:int).
         ((int_divides:int->int->bool) (d:int) (a:int) /\
          (int_divides:int->int->bool) (d:int) (b:int)) =
         (int_divides:int->int->bool) (d:int) ((int_of_num:num->int)1)) [1] by MESON_TAC [INT_DIVIDES_1; INT_DIVIDES_TRANS; INT_COPRIME];
|miz}));;

let INT_COPRIME_SYM = Miz3_inline.prove
 (`!a b. coprime(a,b) <=> coprime(b,a)`,
  ("@binding:Library/integer.ml:449:4:INT_COPRIME_SYM:0", {miz|!(a:int) (b:int).
    (int_coprime:int#int->bool) ((a:int),(b:int)) =
    (int_coprime:int#int->bool) ((b:int),(a:int)) [1] by INTEGER_TAC;
|miz}));;

let INT_COPRIME_DIVPROD = Miz3_inline.prove
 (`!d a b. d divides (a * b) /\ coprime(d,a) ==> d divides b`,
  ("@binding:Library/integer.ml:453:4:INT_COPRIME_DIVPROD:0", {miz|!(d:int) (a:int) (b:int).
    (int_divides:int->int->bool) (d:int)
    ((int_mul:int->int->int) (a:int) (b:int)) /\
    (int_coprime:int#int->bool) ((d:int),(a:int))
    ==> (int_divides:int->int->bool) (d:int) (b:int) [1] by INTEGER_TAC;
|miz}));;

let INT_COPRIME_1 = Miz3_inline.prove
 (`!a. coprime(a,&1) /\ coprime(&1,a)`,
  ("@binding:Library/integer.ml:457:4:INT_COPRIME_1:0", {miz|!(a:int).
    (int_coprime:int#int->bool) ((a:int),(int_of_num:num->int)1) /\
    (int_coprime:int#int->bool) ((int_of_num:num->int)1,(a:int)) [1] by INTEGER_TAC;
|miz}));;

let INT_GCD_COPRIME = Miz3_inline.prove
 (`!a b a' b'. ~(gcd(a,b) = &0) /\ a = a' * gcd(a,b) /\ b = b' * gcd(a,b)
               ==> coprime(a',b')`,
  ("@binding:Library/integer.ml:461:4:INT_GCD_COPRIME:0", {miz|!(a:int) (b:int) (a':int) (b':int).
    ~((int_gcd:int#int->int) ((a:int),(b:int)) =
      (int_of_num:num->int)0) /\
    (a:int) =
    (int_mul:int->int->int) (a':int)
    ((int_gcd:int#int->int) ((a:int),(b:int))) /\
    (b:int) =
    (int_mul:int->int->int) (b':int)
    ((int_gcd:int#int->int) ((a:int),(b:int)))
    ==> (int_coprime:int#int->bool) ((a':int),(b':int)) [1] by INTEGER_TAC;
|miz}));;

let INT_COPRIME_0 = Miz3_inline.prove
 (`(!a. coprime(a,&0) <=> a divides &1) /\
   (!a. coprime(&0,a) <=> a divides &1)`,
  ("@binding:Library/integer.ml:466:4:INT_COPRIME_0:0", {miz|(!(a:int).
     (int_coprime:int#int->bool) ((a:int),(int_of_num:num->int)0) =
     (int_divides:int->int->bool) (a:int) ((int_of_num:num->int)1)) /\
(!(a:int).
     (int_coprime:int#int->bool) ((int_of_num:num->int)0,(a:int)) =
     (int_divides:int->int->bool) (a:int) ((int_of_num:num->int)1)) [1] by INTEGER_TAC;
|miz}));;

let INT_COPRIME_MUL = Miz3_inline.prove
 (`!d a b. coprime(d,a) /\ coprime(d,b) ==> coprime(d,a * b)`,
  ("@binding:Library/integer.ml:471:4:INT_COPRIME_MUL:0", {miz|!(d:int) (a:int) (b:int).
    (int_coprime:int#int->bool) ((d:int),(a:int)) /\
    (int_coprime:int#int->bool) ((d:int),(b:int))
    ==> (int_coprime:int#int->bool)
        ((d:int),(int_mul:int->int->int) (a:int) (b:int)) [1] by INTEGER_TAC;
|miz}));;

let INT_COPRIME_LMUL2 = Miz3_inline.prove
 (`!d a b. coprime(d,a * b) ==> coprime(d,b)`,
  ("@binding:Library/integer.ml:475:4:INT_COPRIME_LMUL2:0", {miz|!(d:int) (a:int) (b:int).
    (int_coprime:int#int->bool)
    ((d:int),(int_mul:int->int->int) (a:int) (b:int))
    ==> (int_coprime:int#int->bool) ((d:int),(b:int)) [1] by INTEGER_TAC;
|miz}));;

let INT_COPRIME_RMUL2 = Miz3_inline.prove
 (`!d a b.  coprime(d,a * b) ==> coprime(d,a)`,
  ("@binding:Library/integer.ml:479:4:INT_COPRIME_RMUL2:0", {miz|!(d:int) (a:int) (b:int).
    (int_coprime:int#int->bool)
    ((d:int),(int_mul:int->int->int) (a:int) (b:int))
    ==> (int_coprime:int#int->bool) ((d:int),(a:int)) [1] by INTEGER_TAC;
|miz}));;

let INT_COPRIME_LMUL = Miz3_inline.prove
 (`!d a b. coprime(a * b,d) <=> coprime(a,d) /\ coprime(b,d)`,
  ("@binding:Library/integer.ml:483:4:INT_COPRIME_LMUL:0", {miz|!(d:int) (a:int) (b:int).
    (int_coprime:int#int->bool)
    ((int_mul:int->int->int) (a:int) (b:int),(d:int)) =
    ((int_coprime:int#int->bool) ((a:int),(d:int)) /\
     (int_coprime:int#int->bool) ((b:int),(d:int))) [1] by INTEGER_TAC;
|miz}));;

let INT_COPRIME_RMUL = Miz3_inline.prove
 (`!d a b. coprime(d,a * b) <=> coprime(d,a) /\ coprime(d,b)`,
  ("@binding:Library/integer.ml:487:4:INT_COPRIME_RMUL:0", {miz|!(d:int) (a:int) (b:int).
    (int_coprime:int#int->bool)
    ((d:int),(int_mul:int->int->int) (a:int) (b:int)) =
    ((int_coprime:int#int->bool) ((d:int),(a:int)) /\
     (int_coprime:int#int->bool) ((d:int),(b:int))) [1] by INTEGER_TAC;
|miz}));;

let INT_COPRIME_REFL = Miz3_inline.prove
 (`!n. coprime(n,n) <=> n divides &1`,
  ("@binding:Library/integer.ml:491:4:INT_COPRIME_REFL:0", {miz|!(n:int).
    (int_coprime:int#int->bool) ((n:int),(n:int)) =
    (int_divides:int->int->bool) (n:int) ((int_of_num:num->int)1) [1] by INTEGER_TAC;
|miz}));;

let INT_COPRIME_PLUS1 = Miz3_inline.prove
 (`!n. coprime(n + &1,n) /\ coprime(n,n + &1)`,
  ("@binding:Library/integer.ml:495:4:INT_COPRIME_PLUS1:0", {miz|!(n:int).
    (int_coprime:int#int->bool)
    ((int_add:int->int->int) (n:int) ((int_of_num:num->int)1),(n:int)) /\
    (int_coprime:int#int->bool)
    ((n:int),(int_add:int->int->int) (n:int) ((int_of_num:num->int)1)) [1] by INTEGER_TAC;
|miz}));;

let INT_COPRIME_MINUS1 = Miz3_inline.prove
 (`!n. coprime(n - &1,n) /\ coprime(n,n - &1)`,
  ("@binding:Library/integer.ml:499:4:INT_COPRIME_MINUS1:0", {miz|!(n:int).
    (int_coprime:int#int->bool)
    ((int_sub:int->int->int) (n:int) ((int_of_num:num->int)1),(n:int)) /\
    (int_coprime:int#int->bool)
    ((n:int),(int_sub:int->int->int) (n:int) ((int_of_num:num->int)1)) [1] by INTEGER_TAC;
|miz}));;

let INT_COPRIME_RPOW = Miz3_inline.prove
 (`!m n k. coprime(m,n pow k) <=> coprime(m,n) \/ k = 0`,
  ("@binding:Library/integer.ml:503:4:INT_COPRIME_RPOW:0", {miz|!(m:int) (n:int) (k:num).
    (int_coprime:int#int->bool)
    ((m:int),(int_pow:int->num->int) (n:int) (k:num)) =
    ((int_coprime:int#int->bool) ((m:int),(n:int)) \/ (k:num) = 0) [1]
proof
  let m be int;
  !(n:int) (k:num).
      (int_coprime:int#int->bool)
      ((m:int),(int_pow:int->num->int) (n:int) (k:num)) =
      ((int_coprime:int#int->bool) ((m:int),(n:int)) \/ (k:num) = 0) [2]
  proof
    let n be int;
    (int_coprime:int#int->bool)
    ((m:int),(int_pow:int->num->int) (n:int) 0) =
    ((int_coprime:int#int->bool) ((m:int),(n:int)) \/ 0 = 0) [3]
      by ASM_SIMP_TAC [INT_POW; INT_COPRIME_1; INT_COPRIME_RMUL; NOT_SUC];
    !(k:num).
        (int_coprime:int#int->bool)
        ((m:int),(int_pow:int->num->int) (n:int) (k:num)) =
        ((int_coprime:int#int->bool) ((m:int),(n:int)) \/ (k:num) = 0)
        ==> (int_coprime:int#int->bool)
            ((m:int),
             (int_pow:int->num->int) (n:int) ((SUC:num->num) (k:num))) =
            ((int_coprime:int#int->bool) ((m:int),(n:int)) \/
             (SUC:num->num) (k:num) = 0) [4]
    proof
      let k be num;
      assume (int_coprime:int#int->bool)
             ((m:int),(int_pow:int->num->int) (n:int) (k:num)) =
             ((int_coprime:int#int->bool) ((m:int),(n:int)) \/
              (k:num) = 0) [5];
      ((int_coprime:int#int->bool) ((m:int),(n:int)) /\
       ((int_coprime:int#int->bool) ((m:int),(n:int)) \/ (k:num) = 0)) =
      (int_coprime:int#int->bool) ((m:int),(n:int)) [6]
        by MIZ3_HOL_CONTEXT [""] (CONV_TAC TAUT),5;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [INT_POW; INT_COPRIME_1; INT_COPRIME_RMUL; NOT_SUC]),5,6;
  qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let INT_COPRIME_LPOW = Miz3_inline.prove
 (`!m n k. coprime(m pow k,n) <=> coprime(m,n) \/ k = 0`,
  ("@binding:Library/integer.ml:509:4:INT_COPRIME_LPOW:0", {miz|!(m:int) (n:int) (k:num).
    (int_coprime:int#int->bool)
    ((int_pow:int->num->int) (m:int) (k:num),(n:int)) =
    ((int_coprime:int#int->bool) ((m:int),(n:int)) \/ (k:num) = 0) [1]
proof
  !(m:int) (n:int) (k:num).
      (int_coprime:int#int->bool)
      ((n:int),(int_pow:int->num->int) (m:int) (k:num)) =
      ((int_coprime:int#int->bool) ((n:int),(m:int)) \/ (k:num) = 0) [2]
    by REWRITE_TAC [INT_COPRIME_RPOW];
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [INT_COPRIME_SYM]),2;
|miz}));;

let INT_COPRIME_POW2 = Miz3_inline.prove
 (`!m n k. coprime(m pow k,n pow k) <=> coprime(m,n) \/ k = 0`,
  ("@binding:Library/integer.ml:513:4:INT_COPRIME_POW2:0", {miz|!(m:int) (n:int) (k:num).
    (int_coprime:int#int->bool)
    ((int_pow:int->num->int) (m:int) (k:num),
     (int_pow:int->num->int) (n:int) (k:num)) =
    ((int_coprime:int#int->bool) ((m:int),(n:int)) \/ (k:num) = 0) [1] by REWRITE_TAC [INT_COPRIME_RPOW; INT_COPRIME_LPOW; DISJ_ACI];
|miz}));;

let INT_COPRIME_POW = Miz3_inline.prove
 (`!n a d. coprime(d,a) ==> coprime(d,a pow n)`,
  ("@binding:Library/integer.ml:517:4:INT_COPRIME_POW:0", {miz|!(n:num) (a:int) (d:int).
    (int_coprime:int#int->bool) ((d:int),(a:int))
    ==> (int_coprime:int#int->bool)
        ((d:int),(int_pow:int->num->int) (a:int) (n:num)) [1] by SIMP_TAC [INT_COPRIME_RPOW];
|miz}));;

let INT_COPRIME_POW_IMP = Miz3_inline.prove
 (`!n a b. coprime(a,b) ==> coprime(a pow n,b pow n)`,
  ("@binding:Library/integer.ml:521:4:INT_COPRIME_POW_IMP:0", {miz|!(n:num) (a:int) (b:int).
    (int_coprime:int#int->bool) ((a:int),(b:int))
    ==> (int_coprime:int#int->bool)
        ((int_pow:int->num->int) (a:int) (n:num),
         (int_pow:int->num->int) (b:int) (n:num)) [1] by MESON_TAC [INT_COPRIME_POW; INT_COPRIME_SYM];
|miz}));;

let INT_GCD_POW = Miz3_inline.prove
 (`!(a:int) b n. gcd(a pow n,b pow n) = gcd(a,b) pow n`,
  ("@binding:Library/integer.ml:525:4:INT_GCD_POW:0", {miz|!(a:int) (b:int) (n:num).
    (int_gcd:int#int->int)
    ((int_pow:int->num->int) (a:int) (n:num),
     (int_pow:int->num->int) (b:int) (n:num)) =
    (int_pow:int->num->int) ((int_gcd:int#int->int) ((a:int),(b:int)))
    (n:num) [1]
proof
  let a b be int;
  let n be num;
  !(a':int) (b':int).
      (a:int) =
      (int_mul:int->int->int) (a':int)
      ((int_gcd:int#int->int) ((a:int),(b:int))) /\
      (b:int) =
      (int_mul:int->int->int) (b':int)
      ((int_gcd:int#int->int) ((a:int),(b:int))) /\
      (int_coprime:int#int->bool) ((a':int),(b':int))
      ==> (int_gcd:int#int->int)
          ((int_pow:int->num->int) (a:int) (n:num),
           (int_pow:int->num->int) (b:int) (n:num)) =
          (int_pow:int->num->int)
          ((int_gcd:int#int->int) ((a:int),(b:int)))
          (n:num) [2]
  proof
    let a' b' be int;
    (int_coprime:int#int->bool) ((a':int),(b':int))
    ==> (b:int) =
        (int_mul:int->int->int) (b':int)
        ((int_gcd:int#int->int) ((a:int),(b:int)))
    ==> (a:int) =
        (int_mul:int->int->int) (a':int)
        ((int_gcd:int#int->int) ((a:int),(b:int)))
    ==> (int_gcd:int#int->int)
        ((int_pow:int->num->int) (a:int) (n:num),
         (int_pow:int->num->int) (b:int) (n:num)) =
        (int_pow:int->num->int)
        ((int_gcd:int#int->int) ((a:int),(b:int)))
        (n:num) [3]
    proof
      assume (int_coprime:int#int->bool) ((a':int),(b':int)) [4];
      assume (b:int) =
             (int_mul:int->int->int) (b':int)
             ((int_gcd:int#int->int) ((a:int),(b:int))) [5];
      assume (a:int) =
             (int_mul:int->int->int) (a':int)
             ((int_gcd:int#int->int) ((a:int),(b:int))) [6];
      (int_mul:int->int->int)
      ((int_gcd:int#int->int)
      ((int_pow:int->num->int) (a':int) (n:num),
       (int_pow:int->num->int) (b':int) (n:num)))
      ((int_pow:int->num->int)
       ((int_abs:int->int) ((int_gcd:int#int->int) ((a:int),(b:int))))
      (n:num)) =
      (int_mul:int->int->int)
      ((int_pow:int->num->int)
       ((int_gcd:int#int->int) ((a':int),(b':int)))
      (n:num))
      ((int_pow:int->num->int)
       ((int_abs:int->int) ((int_gcd:int#int->int) ((a:int),(b:int))))
      (n:num)) [7] by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC
  [fst (EQ_IMP_RULE (SPEC_ALL INT_COPRIME_GCD));
  INT_COPRIME_POW2;
  INT_POW_ONE]),6,5,4;
      (int_gcd:int#int->int)
      ((int_pow:int->num->int)
       ((int_mul:int->int->int) (a':int)
       ((int_gcd:int#int->int) ((a:int),(b:int))))
       (n:num),
       (int_pow:int->num->int)
       ((int_mul:int->int->int) (b':int)
       ((int_gcd:int#int->int) ((a:int),(b:int))))
       (n:num)) =
      (int_pow:int->num->int)
      ((int_gcd:int#int->int)
      ((int_mul:int->int->int) (a':int)
       ((int_gcd:int#int->int) ((a:int),(b:int))),
       (int_mul:int->int->int) (b':int)
       ((int_gcd:int#int->int) ((a:int),(b:int)))))
      (n:num) [8]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INT_POW_MUL; INT_GCD_RMUL; INT_ABS_POW]),6,5,4,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_ASM_REWRITE_TAC []),6,5,4,8;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  (?(a':int) (b':int).
       (a:int) =
       (int_mul:int->int->int) (a':int)
       ((int_gcd:int#int->int) ((a:int),(b:int))) /\
       (b:int) =
       (int_mul:int->int->int) (b':int)
       ((int_gcd:int#int->int) ((a:int),(b:int))) /\
       (int_coprime:int#int->bool) ((a':int),(b':int)))
  ==> (int_gcd:int#int->int)
      ((int_pow:int->num->int) (a:int) (n:num),
       (int_pow:int->num->int) (b:int) (n:num)) =
      (int_pow:int->num->int)
      ((int_gcd:int#int->int) ((a:int),(b:int)))
      (n:num) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MP_TAC
  (SPECL [parse_term "a:int"; parse_term "b:int"] INT_GCD_COPRIME_EXISTS)),9;
|miz}));;

let INT_LCM_POW = Miz3_inline.prove
 (`!(a:int) b n. lcm(a pow n,b pow n) = lcm(a,b) pow n`,
  ("@binding:Library/integer.ml:536:4:INT_LCM_POW:0", {miz|!(a:int) (b:int) (n:num).
    (int_lcm:int#int->int)
    ((int_pow:int->num->int) (a:int) (n:num),
     (int_pow:int->num->int) (b:int) (n:num)) =
    (int_pow:int->num->int) ((int_lcm:int#int->int) ((a:int),(b:int)))
    (n:num) [1]
proof
  let a b be int;
  let n be num;
  (n:num) = 0
  ==> (int_lcm:int#int->int)
      ((int_pow:int->num->int) (a:int) (n:num),
       (int_pow:int->num->int) (b:int) (n:num)) =
      (int_pow:int->num->int)
      ((int_lcm:int#int->int) ((a:int),(b:int)))
      (n:num) [2]
  proof
    assume (n:num) = 0 [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_POW; INT_LCM_1; INT_POW_ONE; INT_ABS_NUM]),3;
  ~((n:num) = 0)
  ==> (int_lcm:int#int->int)
      ((int_pow:int->num->int) (a:int) (n:num),
       (int_pow:int->num->int) (b:int) (n:num)) =
      (int_pow:int->num->int)
      ((int_lcm:int#int->int) ((a:int),(b:int)))
      (n:num) [4]
  proof
    assume ~((n:num) = 0) [5];
    (b:int) = (int_of_num:num->int)0
    ==> (a:int) = (int_of_num:num->int)0
    ==> (int_lcm:int#int->int)
        ((int_pow:int->num->int) (a:int) (n:num),
         (int_pow:int->num->int) (b:int) (n:num)) =
        (int_pow:int->num->int)
        ((int_lcm:int#int->int) ((a:int),(b:int)))
        (n:num) [6]
    proof
      assume (b:int) = (int_of_num:num->int)0 [7];
      assume (a:int) = (int_of_num:num->int)0 [8];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [INT_POW_ZERO; INT_LCM_0]),5,8,7;
    ~((b:int) = (int_of_num:num->int)0)
    ==> (a:int) = (int_of_num:num->int)0
    ==> (int_lcm:int#int->int)
        ((int_pow:int->num->int) (a:int) (n:num),
         (int_pow:int->num->int) (b:int) (n:num)) =
        (int_pow:int->num->int)
        ((int_lcm:int#int->int) ((a:int),(b:int)))
        (n:num) [9]
    proof
      assume ~((b:int) = (int_of_num:num->int)0) [10];
      assume (a:int) = (int_of_num:num->int)0 [11];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [INT_POW_ZERO; INT_LCM_0]),5,11,10;
    (b:int) = (int_of_num:num->int)0
    ==> ~((a:int) = (int_of_num:num->int)0)
    ==> (int_lcm:int#int->int)
        ((int_pow:int->num->int) (a:int) (n:num),
         (int_pow:int->num->int) (b:int) (n:num)) =
        (int_pow:int->num->int)
        ((int_lcm:int#int->int) ((a:int),(b:int)))
        (n:num) [12]
    proof
      assume (b:int) = (int_of_num:num->int)0 [13];
      assume ~((a:int) = (int_of_num:num->int)0) [14];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [INT_POW_ZERO; INT_LCM_0]),5,14,13;
    ~((b:int) = (int_of_num:num->int)0)
    ==> ~((a:int) = (int_of_num:num->int)0)
    ==> (int_lcm:int#int->int)
        ((int_pow:int->num->int) (a:int) (n:num),
         (int_pow:int->num->int) (b:int) (n:num)) =
        (int_pow:int->num->int)
        ((int_lcm:int#int->int) ((a:int),(b:int)))
        (n:num) [15]
    proof
      assume ~((b:int) = (int_of_num:num->int)0) [16];
      assume ~((a:int) = (int_of_num:num->int)0) [17];
      (int_abs:int->int)
      ((int_pow:int->num->int)
       ((int_mul:int->int->int) (a:int) (b:int))
      (n:num)) =
      (int_pow:int->num->int)
      ((int_mul:int->int->int)
       ((int_lcm:int#int->int) ((a:int),(b:int)))
      ((int_gcd:int#int->int) ((a:int),(b:int))))
      (n:num) [18]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [INT_MUL_LCM_GCD; INT_ABS_POW]),5,17,16;
      (int_abs:int->int)
      ((int_mul:int->int->int)
       ((int_pow:int->num->int) (a:int) (n:num))
      ((int_pow:int->num->int) (b:int) (n:num))) =
      (int_mul:int->int->int)
      ((int_pow:int->num->int)
       ((int_lcm:int#int->int) ((a:int),(b:int)))
      (n:num))
      ((int_gcd:int#int->int)
      ((int_pow:int->num->int) (a:int) (n:num),
       (int_pow:int->num->int) (b:int) (n:num))) [19]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INT_GCD_POW; GSYM INT_POW_MUL]),5,17,16,18;
      ~((int_gcd:int#int->int)
        ((int_pow:int->num->int) (a:int) (n:num),
         (int_pow:int->num->int) (b:int) (n:num)) =
        (int_of_num:num->int)0) /\
      (int_mul:int->int->int)
      ((int_lcm:int#int->int)
      ((int_pow:int->num->int) (a:int) (n:num),
       (int_pow:int->num->int) (b:int) (n:num)))
      ((int_gcd:int#int->int)
      ((int_pow:int->num->int) (a:int) (n:num),
       (int_pow:int->num->int) (b:int) (n:num))) =
      (int_mul:int->int->int)
      ((int_pow:int->num->int)
       ((int_lcm:int#int->int) ((a:int),(b:int)))
      (n:num))
      ((int_gcd:int#int->int)
      ((int_pow:int->num->int) (a:int) (n:num),
       (int_pow:int->num->int) (b:int) (n:num))) [20]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [INT_GCD_EQ_0; INT_POW_EQ_0; INT_MUL_LCM_GCD]),5,17,16,19;
      ?(x:int).
          ~((x:int) = (int_of_num:num->int)0) /\
          (int_mul:int->int->int)
          ((int_lcm:int#int->int)
          ((int_pow:int->num->int) (a:int) (n:num),
           (int_pow:int->num->int) (b:int) (n:num)))
          (x:int) =
          (int_mul:int->int->int)
          ((int_pow:int->num->int)
           ((int_lcm:int#int->int) ((a:int),(b:int)))
          (n:num))
          (x:int) [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "gcd((a:int) pow n,b pow n)")),5,17,16,20;
      (int_lcm:int#int->int)
      ((int_pow:int->num->int) (a:int) (n:num),
       (int_pow:int->num->int) (b:int) (n:num)) =
      (int_pow:int->num->int)
      ((int_lcm:int#int->int) ((a:int),(b:int)))
      (n:num) [22]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (INT_RING (parse_term "!x:int. ~(x = &0) /\\ a * x = b * x ==> a = b"))),5,17,16,21;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [INT_POW_ZERO; INT_LCM_0]),5,17,16,22;
    (int_lcm:int#int->int)
    ((int_pow:int->num->int) (a:int) (n:num),
     (int_pow:int->num->int) (b:int) (n:num)) =
    (int_pow:int->num->int) ((int_lcm:int#int->int) ((a:int),(b:int)))
    (n:num) [23]
      by MIZ3_HOL_BRANCHES [""] 4 (MAP_EVERY ASM_CASES_TAC [parse_term "a:int = &0"; parse_term "b:int = &0"]),5,6,9,12,15;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_POW; INT_LCM_1; INT_POW_ONE; INT_ABS_NUM]),5,23;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),2,4;
|miz}));;

let INT_DIVISION_DECOMP = Miz3_inline.prove
 (`!a b c. a divides (b * c)
           ==> ?b' c'. (a = b' * c') /\ b' divides b /\ c' divides c`,
  ("@binding:Library/integer.ml:548:4:INT_DIVISION_DECOMP:0", {miz|!(a:int) (b:int) (c:int).
    (int_divides:int->int->bool) (a:int)
    ((int_mul:int->int->int) (b:int) (c:int))
    ==> (?(b':int) (c':int).
             (a:int) = (int_mul:int->int->int) (b':int) (c':int) /\
             (int_divides:int->int->bool) (b':int) (b:int) /\
             (int_divides:int->int->bool) (c':int) (c:int)) [1]
proof
  let a b c be int;
  assume (int_divides:int->int->bool) (a:int)
         ((int_mul:int->int->int) (b:int) (c:int)) [2];
  (int_gcd:int#int->int) ((a:int),(b:int)) = (int_of_num:num->int)0
  ==> (?(c':int).
           (a:int) =
           (int_mul:int->int->int)
           ((int_gcd:int#int->int) ((a:int),(b:int)))
           (c':int) /\
           (int_divides:int->int->bool)
           ((int_gcd:int#int->int) ((a:int),(b:int)))
           (b:int) /\
           (int_divides:int->int->bool) (c':int) (c:int)) [3]
  proof
    assume (int_gcd:int#int->int) ((a:int),(b:int)) =
           (int_of_num:num->int)0 [4];
    (int_divides:int->int->bool) (a:int)
    ((int_mul:int->int->int) (b:int) (c:int))
    ==> (a:int) = (int_of_num:num->int)0 /\
        (b:int) = (int_of_num:num->int)0
    ==> (?(c':int).
             (int_divides:int->int->bool) ((int_of_num:num->int)0)
             ((int_of_num:num->int)0) /\
             (int_divides:int->int->bool) (c':int) (c:int)) [5]
      by MESON_TAC [INT_DIVIDES_REFL];
    (int_divides:int->int->bool) (a:int)
    ((int_mul:int->int->int) (b:int) (c:int))
    ==> (a:int) = (int_of_num:num->int)0 /\
        (b:int) = (int_of_num:num->int)0
    ==> (?(c':int).
             (int_of_num:num->int)0 =
             (int_mul:int->int->int) ((int_of_num:num->int)0) (c':int) /\
             (int_divides:int->int->bool) ((int_of_num:num->int)0)
             ((int_of_num:num->int)0) /\
             (int_divides:int->int->bool) (c':int) (c:int)) [6]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_MUL_LZERO]),5;
    (int_divides:int->int->bool) (a:int)
    ((int_mul:int->int->int) (b:int) (c:int))
    ==> (int_gcd:int#int->int) ((a:int),(b:int)) =
        (int_of_num:num->int)0
    ==> (?(c':int).
             (a:int) =
             (int_mul:int->int->int)
             ((int_gcd:int#int->int) ((a:int),(b:int)))
             (c':int) /\
             (int_divides:int->int->bool)
             ((int_gcd:int#int->int) ((a:int),(b:int)))
             (b:int) /\
             (int_divides:int->int->bool) (c':int) (c:int)) [7]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [INT_GCD_EQ_0; INT_GCD_0; INT_ABS_NUM]),6;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),2,4,7;
  ~((int_gcd:int#int->int) ((a:int),(b:int)) = (int_of_num:num->int)0)
  ==> (?(c':int).
           (a:int) =
           (int_mul:int->int->int)
           ((int_gcd:int#int->int) ((a:int),(b:int)))
           (c':int) /\
           (int_divides:int->int->bool)
           ((int_gcd:int#int->int) ((a:int),(b:int)))
           (b:int) /\
           (int_divides:int->int->bool) (c':int) (c:int)) [8]
  proof
    assume ~((int_gcd:int#int->int) ((a:int),(b:int)) =
             (int_of_num:num->int)0) [9];
    (int_divides:int->int->bool) (a:int)
    ((int_mul:int->int->int) (b:int) (c:int))
    ==> ~((int_gcd:int#int->int) ((a:int),(b:int)) =
          (int_of_num:num->int)0)
    ==> (?(c':int).
             (a:int) =
             (int_mul:int->int->int)
             ((int_gcd:int#int->int) ((a:int),(b:int)))
             (c':int) /\
             (int_divides:int->int->bool)
             ((int_gcd:int#int->int) ((a:int),(b:int)))
             (b:int) /\
             (int_divides:int->int->bool) (c':int) (c:int)) [10]
      by INTEGER_TAC;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),2,9,10;
  ?(c':int).
      (a:int) =
      (int_mul:int->int->int)
      ((int_gcd:int#int->int) ((a:int),(b:int)))
      (c':int) /\
      (int_divides:int->int->bool)
      ((int_gcd:int#int->int) ((a:int),(b:int)))
      (b:int) /\
      (int_divides:int->int->bool) (c':int) (c:int) [11]
    by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "gcd(a,b) = &0")),2,3,8;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "gcd(a,b)")),2,11;
|miz}));;

let INT_DIVIDES_MUL = Miz3_inline.prove
 (`!m n r. m divides r /\ n divides r /\ coprime(m,n) ==> (m * n) divides r`,
  ("@binding:Library/integer.ml:556:4:INT_DIVIDES_MUL:0", {miz|!(m:int) (n:int) (r:int).
    (int_divides:int->int->bool) (m:int) (r:int) /\
    (int_divides:int->int->bool) (n:int) (r:int) /\
    (int_coprime:int#int->bool) ((m:int),(n:int))
    ==> (int_divides:int->int->bool)
        ((int_mul:int->int->int) (m:int) (n:int))
        (r:int) [1] by INTEGER_TAC;
|miz}));;

let INT_CHINESE_REMAINDER = Miz3_inline.prove
 (`!a b u v. coprime(a,b) /\ ~(a = &0) /\ ~(b = &0)
             ==> ?x q1 q2. (x = u + q1 * a) /\ (x = v + q2 * b)`,
  ("@binding:Library/integer.ml:560:4:INT_CHINESE_REMAINDER:0", {miz|!(a:int) (b:int) (u:int) (v:int).
    (int_coprime:int#int->bool) ((a:int),(b:int)) /\
    ~((a:int) = (int_of_num:num->int)0) /\
    ~((b:int) = (int_of_num:num->int)0)
    ==> (?(x:int) (q1:int) (q2:int).
             (x:int) =
             (int_add:int->int->int) (u:int)
             ((int_mul:int->int->int) (q1:int) (a:int)) /\
             (x:int) =
             (int_add:int->int->int) (v:int)
             ((int_mul:int->int->int) (q2:int) (b:int))) [1] by INTEGER_TAC;
|miz}));;

let INT_CHINESE_REMAINDER_USUAL = Miz3_inline.prove
 (`!a b u v. coprime(a,b) ==> ?x. (x == u) (mod a) /\ (x == v) (mod b)`,
  ("@binding:Library/integer.ml:565:4:INT_CHINESE_REMAINDER_USUAL:0", {miz|!(a:int) (b:int) (u:int) (v:int).
    (int_coprime:int#int->bool) ((a:int),(b:int))
    ==> (?(x:int).
             ((x:int) == (u:int))
             ((int_mod:int->int->int->bool) (a:int)) /\
             ((x:int) == (v:int))
             ((int_mod:int->int->int->bool) (b:int))) [1] by INTEGER_TAC;
|miz}));;

let INT_COPRIME_DIVISORS = Miz3_inline.prove
 (`!a b d e. d divides a /\ e divides b /\ coprime(a,b) ==> coprime(d,e)`,
  ("@binding:Library/integer.ml:569:4:INT_COPRIME_DIVISORS:0", {miz|!(a:int) (b:int) (d:int) (e:int).
    (int_divides:int->int->bool) (d:int) (a:int) /\
    (int_divides:int->int->bool) (e:int) (b:int) /\
    (int_coprime:int#int->bool) ((a:int),(b:int))
    ==> (int_coprime:int#int->bool) ((d:int),(e:int)) [1] by INTEGER_TAC;
|miz}));;

let INT_COPRIME_LNEG = Miz3_inline.prove
 (`!a b. coprime(--a,b) <=> coprime(a,b)`,
  ("@binding:Library/integer.ml:573:4:INT_COPRIME_LNEG:0", {miz|!(a:int) (b:int).
    (int_coprime:int#int->bool) ((int_neg:int->int) (a:int),(b:int)) =
    (int_coprime:int#int->bool) ((a:int),(b:int)) [1] by INTEGER_TAC;
|miz}));;

let INT_COPRIME_RNEG = Miz3_inline.prove
 (`!a b. coprime(a,--b) <=> coprime(a,b)`,
  ("@binding:Library/integer.ml:577:4:INT_COPRIME_RNEG:0", {miz|!(a:int) (b:int).
    (int_coprime:int#int->bool) ((a:int),(int_neg:int->int) (b:int)) =
    (int_coprime:int#int->bool) ((a:int),(b:int)) [1] by INTEGER_TAC;
|miz}));;

let INT_COPRIME_NEG = Miz3_inline.prove
 (`(!a b. coprime(--a,b) <=> coprime(a,b)) /\
   (!a b. coprime(a,--b) <=> coprime(a,b))`,
  ("@binding:Library/integer.ml:581:4:INT_COPRIME_NEG:0", {miz|(!(a:int) (b:int).
     (int_coprime:int#int->bool) ((int_neg:int->int) (a:int),(b:int)) =
     (int_coprime:int#int->bool) ((a:int),(b:int))) /\
(!(a:int) (b:int).
     (int_coprime:int#int->bool) ((a:int),(int_neg:int->int) (b:int)) =
     (int_coprime:int#int->bool) ((a:int),(b:int))) [1] by INTEGER_TAC;
|miz}));;

let INT_COPRIME_LABS = Miz3_inline.prove
 (`!a b. coprime(abs a,b) <=> coprime(a,b)`,
  ("@binding:Library/integer.ml:586:4:INT_COPRIME_LABS:0", {miz|!(a:int) (b:int).
    (int_coprime:int#int->bool) ((int_abs:int->int) (a:int),(b:int)) =
    (int_coprime:int#int->bool) ((a:int),(b:int)) [1]
proof
  !(a:int) (b:int).
      (int_coprime:int#int->bool)
      ((if (int_le:int->int->bool) ((int_of_num:num->int)0) (a:int)
        then (a:int)
        else (int_neg:int->int) (a:int)),
       (b:int)) =
      (int_coprime:int#int->bool) ((a:int),(b:int)) [2]
    by MESON_TAC [INT_COPRIME_LNEG];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_ABS]),2;
|miz}));;

let INT_COPRIME_RABS = Miz3_inline.prove
 (`!a b. coprime(a,abs b) <=> coprime(a,b)`,
  ("@binding:Library/integer.ml:590:4:INT_COPRIME_RABS:0", {miz|!(a:int) (b:int).
    (int_coprime:int#int->bool) ((a:int),(int_abs:int->int) (b:int)) =
    (int_coprime:int#int->bool) ((a:int),(b:int)) [1]
proof
  !(a:int) (b:int).
      (int_coprime:int#int->bool)
      ((a:int),
       (if (int_le:int->int->bool) ((int_of_num:num->int)0) (b:int)
        then (b:int)
        else (int_neg:int->int) (b:int))) =
      (int_coprime:int#int->bool) ((a:int),(b:int)) [2]
    by MESON_TAC [INT_COPRIME_RNEG];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_ABS]),2;
|miz}));;

let INT_COPRIME_ABS = Miz3_inline.prove
 (`(!a b. coprime(abs a,b) <=> coprime(a,b)) /\
   (!a b. coprime(a,abs b) <=> coprime(a,b))`,
  ("@binding:Library/integer.ml:594:4:INT_COPRIME_ABS:0", {miz|(!(a:int) (b:int).
     (int_coprime:int#int->bool) ((int_abs:int->int) (a:int),(b:int)) =
     (int_coprime:int#int->bool) ((a:int),(b:int))) /\
(!(a:int) (b:int).
     (int_coprime:int#int->bool) ((a:int),(int_abs:int->int) (b:int)) =
     (int_coprime:int#int->bool) ((a:int),(b:int))) [1] by REWRITE_TAC [INT_COPRIME_LABS; INT_COPRIME_RABS];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* More lemmas about congruences.                                            *)
(* ------------------------------------------------------------------------- *)

let INT_CONG_MOD_0 = Miz3_inline.prove
 (`!x y. (x == y) (mod &0) <=> (x = y)`,
  ("@binding:Library/integer.ml:603:4:INT_CONG_MOD_0:0", {miz|!(x:int) (y:int).
    ((x:int) == (y:int))
    ((int_mod:int->int->int->bool) ((int_of_num:num->int)0)) =
    (x:int) =
    (y:int) [1] by INTEGER_TAC;
|miz}));;

let INT_CONG_MOD_1 = Miz3_inline.prove
 (`!x y. (x == y) (mod &1)`,
  ("@binding:Library/integer.ml:607:4:INT_CONG_MOD_1:0", {miz|!(x:int) (y:int).
    ((x:int) == (y:int))
    ((int_mod:int->int->int->bool) ((int_of_num:num->int)1)) [1] by INTEGER_TAC;
|miz}));;

let INT_CONG = Miz3_inline.prove
 (`!x y n. (x == y) (mod n) <=> n divides (x - y)`,
  ("@binding:Library/integer.ml:611:4:INT_CONG:0", {miz|!(x:int) (y:int) (n:int).
    ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int)) =
    (int_divides:int->int->bool) (n:int)
    ((int_sub:int->int->int) (x:int) (y:int)) [1] by INTEGER_TAC;
|miz}));;

let INT_CONG_MOD_ABS = Miz3_inline.prove
 (`!a b n:int. (a == b) (mod (abs n)) <=> (a == b) (mod n)`,
  ("@binding:Library/integer.ml:615:4:INT_CONG_MOD_ABS:0", {miz|!(a:int) (b:int) (n:int).
    ((a:int) == (b:int))
    ((int_mod:int->int->int->bool) ((int_abs:int->int) (n:int))) =
    ((a:int) == (b:int)) ((int_mod:int->int->int->bool) (n:int)) [1] by REWRITE_TAC [INT_CONG; INT_DIVIDES_LABS];
|miz}));;

let INT_CONG_MUL_LCANCEL = Miz3_inline.prove
 (`!a n x y. coprime(a,n) /\ (a * x == a * y) (mod n) ==> (x == y) (mod n)`,
  ("@binding:Library/integer.ml:619:4:INT_CONG_MUL_LCANCEL:0", {miz|!(a:int) (n:int) (x:int) (y:int).
    (int_coprime:int#int->bool) ((a:int),(n:int)) /\
    ((int_mul:int->int->int) (a:int) (x:int) ==
     (int_mul:int->int->int) (a:int) (y:int))
    ((int_mod:int->int->int->bool) (n:int))
    ==> ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int)) [1] by INTEGER_TAC;
|miz}));;

let INT_CONG_MUL_RCANCEL = Miz3_inline.prove
 (`!a n x y. coprime(a,n) /\ (x * a == y * a) (mod n) ==> (x == y) (mod n)`,
  ("@binding:Library/integer.ml:623:4:INT_CONG_MUL_RCANCEL:0", {miz|!(a:int) (n:int) (x:int) (y:int).
    (int_coprime:int#int->bool) ((a:int),(n:int)) /\
    ((int_mul:int->int->int) (x:int) (a:int) ==
     (int_mul:int->int->int) (y:int) (a:int))
    ((int_mod:int->int->int->bool) (n:int))
    ==> ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int)) [1] by INTEGER_TAC;
|miz}));;

let INT_CONG_MULT_LCANCEL_ALL = (Miz3_inline.theorem "@binding:Library/integer.ml:627:4:INT_CONG_MULT_LCANCEL_ALL:0" {miz|!(a:int) (x:int) (y:int) (n:int).
    ((int_mul:int->int->int) (a:int) (x:int) ==
     (int_mul:int->int->int) (a:int) (y:int))
    ((int_mod:int->int->int->bool)
    ((int_mul:int->int->int) (a:int) (n:int))) =
    ((a:int) = (int_of_num:num->int)0 \/
     ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int))) [1] by ACCEPT_TAC (INTEGER_RULE
  (parse_term
     "!a x y n:int.\n      (a * x == a * y) (mod (a * n)) <=> a = &0 \\/ (x == y) (mod n)"));
|miz});;

let INT_CONG_LMUL = (Miz3_inline.theorem "@binding:Library/integer.ml:631:4:INT_CONG_LMUL:0" {miz|!(a:int) (x:int) (y:int) (n:int).
    ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int))
    ==> ((int_mul:int->int->int) (a:int) (x:int) ==
         (int_mul:int->int->int) (a:int) (y:int))
        ((int_mod:int->int->int->bool) (n:int)) [1] by ACCEPT_TAC (INTEGER_RULE
  (parse_term "!a x y n:int. (x == y) (mod n) ==> (a * x == a * y) (mod n)"));
|miz});;

let INT_CONG_RMUL = (Miz3_inline.theorem "@binding:Library/integer.ml:634:4:INT_CONG_RMUL:0" {miz|!(x:int) (y:int) (a:int) (n:int).
    ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int))
    ==> ((int_mul:int->int->int) (x:int) (a:int) ==
         (int_mul:int->int->int) (y:int) (a:int))
        ((int_mod:int->int->int->bool) (n:int)) [1] by ACCEPT_TAC (INTEGER_RULE
  (parse_term "!x y a n:int. (x == y) (mod n) ==> (x * a == y * a) (mod n)"));
|miz});;

let INT_CONG_REFL = Miz3_inline.prove
 (`!x n. (x == x) (mod n)`,
  ("@binding:Library/integer.ml:637:4:INT_CONG_REFL:0", {miz|!(x:int) (n:int).
    ((x:int) == (x:int)) ((int_mod:int->int->int->bool) (n:int)) [1] by INTEGER_TAC;
|miz}));;

let INT_EQ_IMP_CONG = Miz3_inline.prove
 (`!a b n. a = b ==> (a == b) (mod n)`,
  ("@binding:Library/integer.ml:641:4:INT_EQ_IMP_CONG:0", {miz|!(a:int) (b:int) (n:int).
    (a:int) = (b:int)
    ==> ((a:int) == (b:int)) ((int_mod:int->int->int->bool) (n:int)) [1] by INTEGER_TAC;
|miz}));;

let INT_CONG_SYM = Miz3_inline.prove
 (`!x y n. (x == y) (mod n) <=> (y == x) (mod n)`,
  ("@binding:Library/integer.ml:645:4:INT_CONG_SYM:0", {miz|!(x:int) (y:int) (n:int).
    ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int)) =
    ((y:int) == (x:int)) ((int_mod:int->int->int->bool) (n:int)) [1] by INTEGER_TAC;
|miz}));;

let INT_CONG_TRANS = Miz3_inline.prove
 (`!x y z n. (x == y) (mod n) /\ (y == z) (mod n) ==> (x == z) (mod n)`,
  ("@binding:Library/integer.ml:649:4:INT_CONG_TRANS:0", {miz|!(x:int) (y:int) (z:int) (n:int).
    ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int)) /\
    ((y:int) == (z:int)) ((int_mod:int->int->int->bool) (n:int))
    ==> ((x:int) == (z:int)) ((int_mod:int->int->int->bool) (n:int)) [1] by INTEGER_TAC;
|miz}));;

let INT_CONG_ADD = Miz3_inline.prove
 (`!x x' y y'.
     (x == x') (mod n) /\ (y == y') (mod n) ==> (x + y == x' + y') (mod n)`,
  ("@binding:Library/integer.ml:653:4:INT_CONG_ADD:0", {miz|parameter n be int;
!(x:int) (x':int) (y:int) (y':int).
    ((x:int) == (x':int)) ((int_mod:int->int->int->bool) (n:int)) /\
    ((y:int) == (y':int)) ((int_mod:int->int->int->bool) (n:int))
    ==> ((int_add:int->int->int) (x:int) (y:int) ==
         (int_add:int->int->int) (x':int) (y':int))
        ((int_mod:int->int->int->bool) (n:int)) [1] by INTEGER_TAC;
|miz}));;

let INT_CONG_SUB = Miz3_inline.prove
 (`!x x' y y'.
     (x == x') (mod n) /\ (y == y') (mod n) ==> (x - y == x' - y') (mod n)`,
  ("@binding:Library/integer.ml:658:4:INT_CONG_SUB:0", {miz|parameter n be int;
!(x:int) (x':int) (y:int) (y':int).
    ((x:int) == (x':int)) ((int_mod:int->int->int->bool) (n:int)) /\
    ((y:int) == (y':int)) ((int_mod:int->int->int->bool) (n:int))
    ==> ((int_sub:int->int->int) (x:int) (y:int) ==
         (int_sub:int->int->int) (x':int) (y':int))
        ((int_mod:int->int->int->bool) (n:int)) [1] by INTEGER_TAC;
|miz}));;

let INT_CONG_MUL = Miz3_inline.prove
 (`!x x' y y'.
     (x == x') (mod n) /\ (y == y') (mod n) ==> (x * y == x' * y') (mod n)`,
  ("@binding:Library/integer.ml:663:4:INT_CONG_MUL:0", {miz|parameter n be int;
!(x:int) (x':int) (y:int) (y':int).
    ((x:int) == (x':int)) ((int_mod:int->int->int->bool) (n:int)) /\
    ((y:int) == (y':int)) ((int_mod:int->int->int->bool) (n:int))
    ==> ((int_mul:int->int->int) (x:int) (y:int) ==
         (int_mul:int->int->int) (x':int) (y':int))
        ((int_mod:int->int->int->bool) (n:int)) [1] by INTEGER_TAC;
|miz}));;

let INT_CONG_POW = Miz3_inline.prove
 (`!n k x y. (x == y) (mod n) ==> (x pow k == y pow k) (mod n)`,
  ("@binding:Library/integer.ml:668:4:INT_CONG_POW:0", {miz|!(n:int) (k:num) (x:int) (y:int).
    ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int))
    ==> ((int_pow:int->num->int) (x:int) (k:num) ==
         (int_pow:int->num->int) (y:int) (k:num))
        ((int_mod:int->int->int->bool) (n:int)) [1]
proof
  let n be int;
  !(x:int) (y:int).
      ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int))
      ==> ((int_pow:int->num->int) (x:int) 0 ==
           (int_pow:int->num->int) (y:int) 0)
          ((int_mod:int->int->int->bool) (n:int)) [2]
    by ASM_SIMP_TAC [INT_CONG_MUL; INT_POW; INT_CONG_REFL];
  !(k:num).
      (!(x:int) (y:int).
           ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int))
           ==> ((int_pow:int->num->int) (x:int) (k:num) ==
                (int_pow:int->num->int) (y:int) (k:num))
               ((int_mod:int->int->int->bool) (n:int)))
      ==> (!(x:int) (y:int).
               ((x:int) == (y:int))
               ((int_mod:int->int->int->bool) (n:int))
               ==> ((int_pow:int->num->int) (x:int)
                    ((SUC:num->num) (k:num)) ==
                    (int_pow:int->num->int) (y:int)
                    ((SUC:num->num) (k:num)))
                   ((int_mod:int->int->int->bool) (n:int))) [3]
  proof
    let k be num;
    assume !(x:int) (y:int).
               ((x:int) == (y:int))
               ((int_mod:int->int->int->bool) (n:int))
               ==> ((int_pow:int->num->int) (x:int) (k:num) ==
                    (int_pow:int->num->int) (y:int) (k:num))
                   ((int_mod:int->int->int->bool) (n:int)) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [INT_CONG_MUL; INT_POW; INT_CONG_REFL]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let INT_CONG_MUL_1 = Miz3_inline.prove
 (`!n x y:int.
        (x == &1) (mod n) /\ (y == &1) (mod n)
        ==> (x * y == &1) (mod n)`,
  ("@binding:Library/integer.ml:673:4:INT_CONG_MUL_1:0", {miz|!(n:int) (x:int) (y:int).
    ((x:int) == (int_of_num:num->int)1)
    ((int_mod:int->int->int->bool) (n:int)) /\
    ((y:int) == (int_of_num:num->int)1)
    ((int_mod:int->int->int->bool) (n:int))
    ==> ((int_mul:int->int->int) (x:int) (y:int) ==
         (int_of_num:num->int)1)
        ((int_mod:int->int->int->bool) (n:int)) [1] by MESON_TAC [INT_CONG_MUL; INT_MUL_LID];
|miz}));;

let INT_CONG_POW_1 = Miz3_inline.prove
 (`!a k n:int. (a == &1) (mod n) ==> (a pow k == &1) (mod n)`,
  ("@binding:Library/integer.ml:679:4:INT_CONG_POW_1:0", {miz|!(a:int) (k:num) (n:int).
    ((a:int) == (int_of_num:num->int)1)
    ((int_mod:int->int->int->bool) (n:int))
    ==> ((int_pow:int->num->int) (a:int) (k:num) ==
         (int_of_num:num->int)1)
        ((int_mod:int->int->int->bool) (n:int)) [1] by MESON_TAC [INT_CONG_POW; INT_POW_ONE];
|miz}));;

let INT_CONG_MUL_LCANCEL_EQ = Miz3_inline.prove
 (`!a n x y. coprime(a,n) ==> ((a * x == a * y) (mod n) <=> (x == y) (mod n))`,
  ("@binding:Library/integer.ml:683:4:INT_CONG_MUL_LCANCEL_EQ:0", {miz|!(a:int) (n:int) (x:int) (y:int).
    (int_coprime:int#int->bool) ((a:int),(n:int))
    ==> ((int_mul:int->int->int) (a:int) (x:int) ==
         (int_mul:int->int->int) (a:int) (y:int))
        ((int_mod:int->int->int->bool) (n:int)) =
        ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int)) [1] by INTEGER_TAC;
|miz}));;

let INT_CONG_MUL_RCANCEL_EQ = Miz3_inline.prove
 (`!a n x y. coprime(a,n) ==> ((x * a == y * a) (mod n) <=> (x == y) (mod n))`,
  ("@binding:Library/integer.ml:687:4:INT_CONG_MUL_RCANCEL_EQ:0", {miz|!(a:int) (n:int) (x:int) (y:int).
    (int_coprime:int#int->bool) ((a:int),(n:int))
    ==> ((int_mul:int->int->int) (x:int) (a:int) ==
         (int_mul:int->int->int) (y:int) (a:int))
        ((int_mod:int->int->int->bool) (n:int)) =
        ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int)) [1] by INTEGER_TAC;
|miz}));;

let INT_CONG_ADD_LCANCEL_EQ = Miz3_inline.prove
 (`!a n x y. (a + x == a + y) (mod n) <=> (x == y) (mod n)`,
  ("@binding:Library/integer.ml:691:4:INT_CONG_ADD_LCANCEL_EQ:0", {miz|!(a:int) (n:int) (x:int) (y:int).
    ((int_add:int->int->int) (a:int) (x:int) ==
     (int_add:int->int->int) (a:int) (y:int))
    ((int_mod:int->int->int->bool) (n:int)) =
    ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int)) [1] by INTEGER_TAC;
|miz}));;

let INT_CONG_ADD_RCANCEL_EQ = Miz3_inline.prove
 (`!a n x y. (x + a == y + a) (mod n) <=> (x == y) (mod n)`,
  ("@binding:Library/integer.ml:695:4:INT_CONG_ADD_RCANCEL_EQ:0", {miz|!(a:int) (n:int) (x:int) (y:int).
    ((int_add:int->int->int) (x:int) (a:int) ==
     (int_add:int->int->int) (y:int) (a:int))
    ((int_mod:int->int->int->bool) (n:int)) =
    ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int)) [1] by INTEGER_TAC;
|miz}));;

let INT_CONG_ADD_RCANCEL = Miz3_inline.prove
 (`!a n x y. (x + a == y + a) (mod n) ==> (x == y) (mod n)`,
  ("@binding:Library/integer.ml:699:4:INT_CONG_ADD_RCANCEL:0", {miz|!(a:int) (n:int) (x:int) (y:int).
    ((int_add:int->int->int) (x:int) (a:int) ==
     (int_add:int->int->int) (y:int) (a:int))
    ((int_mod:int->int->int->bool) (n:int))
    ==> ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int)) [1] by INTEGER_TAC;
|miz}));;

let INT_CONG_ADD_LCANCEL = Miz3_inline.prove
 (`!a n x y. (a + x == a + y) (mod n) ==> (x == y) (mod n)`,
  ("@binding:Library/integer.ml:703:4:INT_CONG_ADD_LCANCEL:0", {miz|!(a:int) (n:int) (x:int) (y:int).
    ((int_add:int->int->int) (a:int) (x:int) ==
     (int_add:int->int->int) (a:int) (y:int))
    ((int_mod:int->int->int->bool) (n:int))
    ==> ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int)) [1] by INTEGER_TAC;
|miz}));;

let INT_CONG_ADD_LCANCEL_EQ_0 = Miz3_inline.prove
 (`!a n x y. (a + x == a) (mod n) <=> (x == &0) (mod n)`,
  ("@binding:Library/integer.ml:707:4:INT_CONG_ADD_LCANCEL_EQ_0:0", {miz|!(a:int) (n:int) (x:int) (y:?148340).
    ((int_add:int->int->int) (a:int) (x:int) == (a:int))
    ((int_mod:int->int->int->bool) (n:int)) =
    ((x:int) == (int_of_num:num->int)0)
    ((int_mod:int->int->int->bool) (n:int)) [1] by INTEGER_TAC;
|miz}));;

let INT_CONG_ADD_RCANCEL_EQ_0 = Miz3_inline.prove
 (`!a n x y. (x + a == a) (mod n) <=> (x == &0) (mod n)`,
  ("@binding:Library/integer.ml:711:4:INT_CONG_ADD_RCANCEL_EQ_0:0", {miz|!(a:int) (n:int) (x:int) (y:?148376).
    ((int_add:int->int->int) (x:int) (a:int) == (a:int))
    ((int_mod:int->int->int->bool) (n:int)) =
    ((x:int) == (int_of_num:num->int)0)
    ((int_mod:int->int->int->bool) (n:int)) [1] by INTEGER_TAC;
|miz}));;

let INT_CONG_INT_DIVIDES_MODULUS = Miz3_inline.prove
 (`!x y m n. (x == y) (mod m) /\ n divides m ==> (x == y) (mod n)`,
  ("@binding:Library/integer.ml:715:4:INT_CONG_INT_DIVIDES_MODULUS:0", {miz|!(x:int) (y:int) (m:int) (n:int).
    ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (m:int)) /\
    (int_divides:int->int->bool) (n:int) (m:int)
    ==> ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int)) [1] by INTEGER_TAC;
|miz}));;

let INT_CONG_0_DIVIDES = Miz3_inline.prove
 (`!n x. (x == &0) (mod n) <=> n divides x`,
  ("@binding:Library/integer.ml:719:4:INT_CONG_0_DIVIDES:0", {miz|!(n:int) (x:int).
    ((x:int) == (int_of_num:num->int)0)
    ((int_mod:int->int->int->bool) (n:int)) =
    (int_divides:int->int->bool) (n:int) (x:int) [1] by INTEGER_TAC;
|miz}));;

let INT_CONG_1_DIVIDES = Miz3_inline.prove
 (`!n x. (x == &1) (mod n) ==> n divides (x - &1)`,
  ("@binding:Library/integer.ml:723:4:INT_CONG_1_DIVIDES:0", {miz|!(n:int) (x:int).
    ((x:int) == (int_of_num:num->int)1)
    ((int_mod:int->int->int->bool) (n:int))
    ==> (int_divides:int->int->bool) (n:int)
        ((int_sub:int->int->int) (x:int) ((int_of_num:num->int)1)) [1] by INTEGER_TAC;
|miz}));;

let INT_CONG_DIVIDES = Miz3_inline.prove
 (`!x y n. (x == y) (mod n) ==> (n divides x <=> n divides y)`,
  ("@binding:Library/integer.ml:727:4:INT_CONG_DIVIDES:0", {miz|!(x:int) (y:int) (n:int).
    ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int))
    ==> (int_divides:int->int->bool) (n:int) (x:int) =
        (int_divides:int->int->bool) (n:int) (y:int) [1] by INTEGER_TAC;
|miz}));;

let INT_CONG_COPRIME = Miz3_inline.prove
 (`!x y n. (x == y) (mod n) ==> (coprime(n,x) <=> coprime(n,y))`,
  ("@binding:Library/integer.ml:731:4:INT_CONG_COPRIME:0", {miz|!(x:int) (y:int) (n:int).
    ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int))
    ==> (int_coprime:int#int->bool) ((n:int),(x:int)) =
        (int_coprime:int#int->bool) ((n:int),(y:int)) [1] by INTEGER_TAC;
|miz}));;

let INT_COPRIME_RREM = Miz3_inline.prove
 (`!m n. coprime(m,n rem m) <=> coprime(m,n)`,
  ("@binding:Library/integer.ml:735:4:INT_COPRIME_RREM:0", {miz|!(m:int) (n:int).
    (int_coprime:int#int->bool) ((m:int),(n:int) rem (m:int)) =
    (int_coprime:int#int->bool) ((m:int),(n:int)) [1] by MESON_TAC [INT_CONG_COPRIME; INT_CONG_RREM; INT_CONG_REFL];
|miz}));;

let INT_COPRIME_LREM = Miz3_inline.prove
 (`!a b. coprime(a rem n,n) <=> coprime(a,n)`,
  ("@binding:Library/integer.ml:739:4:INT_COPRIME_LREM:0", {miz|parameter n be int;
!(a:int) (b:?148578).
    (int_coprime:int#int->bool) ((a:int) rem (n:int),(n:int)) =
    (int_coprime:int#int->bool) ((a:int),(n:int)) [1] by MESON_TAC [INT_COPRIME_RREM; INT_COPRIME_SYM];
|miz}));;

let INT_CONG_GCD_RIGHT = Miz3_inline.prove
 (`!x y n. (x == y) (mod n) ==> gcd(n,x) = gcd(n,y)`,
  ("@binding:Library/integer.ml:743:4:INT_CONG_GCD_RIGHT:0", {miz|!(x:int) (y:int) (n:int).
    ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int))
    ==> (int_gcd:int#int->int) ((n:int),(x:int)) =
        (int_gcd:int#int->int) ((n:int),(y:int)) [1]
proof
  !(x:int) (y:int) (n:int).
      ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int))
      ==> (int_divides:int->int->bool)
          ((int_gcd:int#int->int) ((n:int),(y:int)))
          (n:int) /\
          (int_divides:int->int->bool)
          ((int_gcd:int#int->int) ((n:int),(y:int)))
          (x:int) /\
          (!(e:int).
               (int_divides:int->int->bool) (e:int) (n:int) /\
               (int_divides:int->int->bool) (e:int) (x:int)
               ==> (int_divides:int->int->bool) (e:int)
                   ((int_gcd:int#int->int) ((n:int),(y:int)))) [2]
    by INTEGER_TAC;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_GCD_UNIQUE; INT_GCD_POS]),2;
|miz}));;

let INT_CONG_GCD_LEFT = Miz3_inline.prove
 (`!x y n. (x == y) (mod n) ==> gcd(x,n) = gcd(y,n)`,
  ("@binding:Library/integer.ml:747:4:INT_CONG_GCD_LEFT:0", {miz|!(x:int) (y:int) (n:int).
    ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int))
    ==> (int_gcd:int#int->int) ((x:int),(n:int)) =
        (int_gcd:int#int->int) ((y:int),(n:int)) [1]
proof
  !(x:int) (y:int) (n:int).
      ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int))
      ==> (int_divides:int->int->bool)
          ((int_gcd:int#int->int) ((y:int),(n:int)))
          (x:int) /\
          (int_divides:int->int->bool)
          ((int_gcd:int#int->int) ((y:int),(n:int)))
          (n:int) /\
          (!(e:int).
               (int_divides:int->int->bool) (e:int) (x:int) /\
               (int_divides:int->int->bool) (e:int) (n:int)
               ==> (int_divides:int->int->bool) (e:int)
                   ((int_gcd:int#int->int) ((y:int),(n:int)))) [2]
    by INTEGER_TAC;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_GCD_UNIQUE; INT_GCD_POS]),2;
|miz}));;

let INT_CONG_TO_1 = Miz3_inline.prove
 (`!a n. (a == &1) (mod n) <=> ?m. a = &1 + m * n`,
  ("@binding:Library/integer.ml:751:4:INT_CONG_TO_1:0", {miz|!(a:int) (n:int).
    ((a:int) == (int_of_num:num->int)1)
    ((int_mod:int->int->int->bool) (n:int)) =
    (?(m:int).
         (a:int) =
         (int_add:int->int->int) ((int_of_num:num->int)1)
         ((int_mul:int->int->int) (m:int) (n:int))) [1] by INTEGER_TAC;
|miz}));;

let INT_CONG_SOLVE = Miz3_inline.prove
 (`!a b n. coprime(a,n) ==> ?x. (a * x == b) (mod n)`,
  ("@binding:Library/integer.ml:755:4:INT_CONG_SOLVE:0", {miz|!(a:int) (b:int) (n:int).
    (int_coprime:int#int->bool) ((a:int),(n:int))
    ==> (?(x:int).
             ((int_mul:int->int->int) (a:int) (x:int) == (b:int))
             ((int_mod:int->int->int->bool) (n:int))) [1] by INTEGER_TAC;
|miz}));;

let INT_CONG_SOLVE_EQ = Miz3_inline.prove
 (`!n a b:int. (?x. (a * x == b) (mod n)) <=> gcd(a,n) divides b`,
  ("@binding:Library/integer.ml:759:4:INT_CONG_SOLVE_EQ:0", {miz|!(n:int) (a:int) (b:int).
    (?(x:int).
         ((int_mul:int->int->int) (a:int) (x:int) == (b:int))
         ((int_mod:int->int->int->bool) (n:int))) =
    (int_divides:int->int->bool)
    ((int_gcd:int#int->int) ((a:int),(n:int)))
    (b:int) [1] by INTEGER_TAC;
|miz}));;

let INT_CONG_SOLVE_UNIQUE = Miz3_inline.prove
 (`!a b n. coprime(a,n)
           ==> !x y. (a * x == b) (mod n) /\ (a * y == b) (mod n)
                     ==> (x == y) (mod n)`,
  ("@binding:Library/integer.ml:763:4:INT_CONG_SOLVE_UNIQUE:0", {miz|!(a:int) (b:int) (n:int).
    (int_coprime:int#int->bool) ((a:int),(n:int))
    ==> (!(x:int) (y:int).
             ((int_mul:int->int->int) (a:int) (x:int) == (b:int))
             ((int_mod:int->int->int->bool) (n:int)) /\
             ((int_mul:int->int->int) (a:int) (y:int) == (b:int))
             ((int_mod:int->int->int->bool) (n:int))
             ==> ((x:int) == (y:int))
                 ((int_mod:int->int->int->bool) (n:int))) [1] by INTEGER_TAC;
|miz}));;

let INT_CONG_CHINESE = Miz3_inline.prove
 (`coprime(a,b) /\ (x == y) (mod a) /\ (x == y) (mod b)
   ==> (x == y) (mod (a * b))`,
  ("@binding:Library/integer.ml:769:4:INT_CONG_CHINESE:0", {miz|parameter x y a b be int;
(int_coprime:int#int->bool) ((a:int),(b:int)) /\
((x:int) == (y:int)) ((int_mod:int->int->int->bool) (a:int)) /\
((x:int) == (y:int)) ((int_mod:int->int->int->bool) (b:int))
==> ((x:int) == (y:int))
    ((int_mod:int->int->int->bool)
    ((int_mul:int->int->int) (a:int) (b:int))) [1] by INTEGER_TAC;
|miz}));;

let INT_CHINESE_REMAINDER_COPRIME = Miz3_inline.prove
 (`!a b m n.
        coprime(a,b) /\ ~(a = &0) /\ ~(b = &0) /\ coprime(m,a) /\ coprime(n,b)
        ==> ?x. coprime(x,a * b) /\
                (x == m) (mod a) /\ (x == n) (mod b)`,
  ("@binding:Library/integer.ml:774:4:INT_CHINESE_REMAINDER_COPRIME:0", {miz|!(a:int) (b:int) (m:int) (n:int).
    (int_coprime:int#int->bool) ((a:int),(b:int)) /\
    ~((a:int) = (int_of_num:num->int)0) /\
    ~((b:int) = (int_of_num:num->int)0) /\
    (int_coprime:int#int->bool) ((m:int),(a:int)) /\
    (int_coprime:int#int->bool) ((n:int),(b:int))
    ==> (?(x:int).
             (int_coprime:int#int->bool)
             ((x:int),(int_mul:int->int->int) (a:int) (b:int)) /\
             ((x:int) == (m:int))
             ((int_mod:int->int->int->bool) (a:int)) /\
             ((x:int) == (n:int))
             ((int_mod:int->int->int->bool) (b:int))) [1] by INTEGER_TAC;
|miz}));;

let INT_CHINESE_REMAINDER_COPRIME_UNIQUE = Miz3_inline.prove
 (`!a b m n x y.
        coprime(a,b) /\
        (x == m) (mod a) /\ (x == n) (mod b) /\
        (y == m) (mod a) /\ (y == n) (mod b)
        ==> (x == y) (mod (a * b))`,
  ("@binding:Library/integer.ml:781:4:INT_CHINESE_REMAINDER_COPRIME_UNIQUE:0", {miz|!(a:int) (b:int) (m:int) (n:int) (x:int) (y:int).
    (int_coprime:int#int->bool) ((a:int),(b:int)) /\
    ((x:int) == (m:int)) ((int_mod:int->int->int->bool) (a:int)) /\
    ((x:int) == (n:int)) ((int_mod:int->int->int->bool) (b:int)) /\
    ((y:int) == (m:int)) ((int_mod:int->int->int->bool) (a:int)) /\
    ((y:int) == (n:int)) ((int_mod:int->int->int->bool) (b:int))
    ==> ((x:int) == (y:int))
        ((int_mod:int->int->int->bool)
        ((int_mul:int->int->int) (a:int) (b:int))) [1] by INTEGER_TAC;
|miz}));;

let SOLVABLE_GCD = Miz3_inline.prove
 (`!a b n. gcd(a,n) divides b ==> ?x. (a * x == b) (mod n)`,
  ("@binding:Library/integer.ml:789:4:SOLVABLE_GCD:0", {miz|!(a:int) (b:int) (n:int).
    (int_divides:int->int->bool)
    ((int_gcd:int#int->int) ((a:int),(n:int)))
    (b:int)
    ==> (?(x:int).
             ((int_mul:int->int->int) (a:int) (x:int) == (b:int))
             ((int_mod:int->int->int->bool) (n:int))) [1] by INTEGER_TAC;
|miz}));;

let INT_LINEAR_CONG_POS = Miz3_inline.prove
 (`!n a x:int. ~(n = &0) ==> ?y. &0 <= y /\ (a * x == a * y) (mod n)`,
  ("@binding:Library/integer.ml:793:4:INT_LINEAR_CONG_POS:0", {miz|!(n:int) (a:int) (x:int).
    ~((n:int) = (int_of_num:num->int)0)
    ==> (?(y:int).
             (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int) /\
             ((int_mul:int->int->int) (a:int) (x:int) ==
              (int_mul:int->int->int) (a:int) (y:int))
             ((int_mod:int->int->int->bool) (n:int))) [1]
proof
  !(x:int) (a:int) (n:int).
      ~((n:int) = (int_of_num:num->int)0)
      ==> (?(y:int).
               (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int) /\
               ((int_mul:int->int->int) (a:int) (x:int) ==
                (int_mul:int->int->int) (a:int) (y:int))
               ((int_mod:int->int->int->bool) (n:int))) [2]
  proof
    let x a n be int;
    assume ~((n:int) = (int_of_num:num->int)0) [3];
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_abs:int->int) (x:int)) /\
    (int_le:int->int->bool) ((int_of_num:num->int)1)
    ((int_abs:int->int) (n:int)) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_INT_ARITH_TAC),3;
    (int_le:int->int->bool)
    ((int_mul:int->int->int) ((int_abs:int->int) (x:int))
    ((int_of_num:num->int)1))
    ((int_mul:int->int->int) ((int_abs:int->int) (x:int))
    ((int_abs:int->int) (n:int))) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INT_LE_LMUL),3,4;
    (int_le:int->int->bool)
    ((int_mul:int->int->int) ((int_abs:int->int) (x:int))
    ((int_of_num:num->int)1))
    ((int_abs:int->int) ((int_mul:int->int->int) (x:int) (n:int))) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_ABS_MUL]),3,5;
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_add:int->int->int) (x:int)
    ((int_abs:int->int) ((int_mul:int->int->int) (x:int) (n:int)))) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (INT_ARITH (parse_term "abs(x:int) * &1 <= y ==> &0 <= x + y"))),3,6;
    (int_divides:int->int->bool) (n:int)
    ((int_mul:int->int->int) (x:int) (n:int)) [8]
      by MIZ3_HOL_CONTEXT [""] (INTEGER_TAC),3;
    (int_divides:int->int->bool) (n:int)
    ((int_abs:int->int) ((int_mul:int->int->int) (x:int) (n:int))) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_DIVIDES_RABS]),3,8;
    ((int_mul:int->int->int) (a:int) (x:int) ==
     (int_mul:int->int->int) (a:int)
     ((int_add:int->int->int) (x:int)
     ((int_abs:int->int) ((int_mul:int->int->int) (x:int) (n:int)))))
    ((int_mod:int->int->int->bool) (n:int)) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC
  (INTEGER_RULE
     (parse_term "n divides y ==> (a * x:int == a * (x + y)) (mod n)"))),3,9;
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_add:int->int->int) (x:int)
    ((int_abs:int->int) ((int_mul:int->int->int) (x:int) (n:int)))) /\
    ((int_mul:int->int->int) (a:int) (x:int) ==
     (int_mul:int->int->int) (a:int)
     ((int_add:int->int->int) (x:int)
     ((int_abs:int->int) ((int_mul:int->int->int) (x:int) (n:int)))))
    ((int_mod:int->int->int->bool) (n:int)) [11]
      by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),3,7,10;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "x + abs(x * n):int")),3,11;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let INT_CONG_SOLVE_POS = Miz3_inline.prove
 (`!a b n:int.
        coprime(a,n) /\ ~(n = &0 /\ abs a = &1)
        ==> ?x. &0 <= x /\ (a * x == b) (mod n)`,
  ("@binding:Library/integer.ml:803:4:INT_CONG_SOLVE_POS:0", {miz|!(a:int) (b:int) (n:int).
    (int_coprime:int#int->bool) ((a:int),(n:int)) /\
    ~((n:int) = (int_of_num:num->int)0 /\
      (int_abs:int->int) (a:int) = (int_of_num:num->int)1)
    ==> (?(x:int).
             (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
             ((int_mul:int->int->int) (a:int) (x:int) == (b:int))
             ((int_mod:int->int->int->bool) (n:int))) [1]
proof
  let a b n be int;
  (n:int) = (int_of_num:num->int)0
  ==> (int_coprime:int#int->bool) ((a:int),(n:int)) /\
      ~((n:int) = (int_of_num:num->int)0 /\
        (int_abs:int->int) (a:int) = (int_of_num:num->int)1)
  ==> (?(x:int).
           (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
           ((int_mul:int->int->int) (a:int) (x:int) == (b:int))
           ((int_mod:int->int->int->bool) (n:int))) [2]
  proof
    assume (n:int) = (int_of_num:num->int)0 [3];
    ((a:int) = (int_of_num:num->int)1 \/
     (a:int) = (int_neg:int->int) ((int_of_num:num->int)1)) /\
    ~((int_abs:int->int) (a:int) = (int_of_num:num->int)1)
    ==> (?(x:int).
             (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
             ((int_mul:int->int->int) (a:int) (x:int) == (b:int))
             ((int_mod:int->int->int->bool) ((int_of_num:num->int)0))) [4]
      by MIZ3_HOL_CONTEXT [""] (INT_ARITH_TAC),3;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_COPRIME_0; INT_DIVIDES_ONE]),3,4;
  ~((n:int) = (int_of_num:num->int)0)
  ==> (int_coprime:int#int->bool) ((a:int),(n:int)) /\
      ~((n:int) = (int_of_num:num->int)0 /\
        (int_abs:int->int) (a:int) = (int_of_num:num->int)1)
  ==> (?(x:int).
           (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
           ((int_mul:int->int->int) (a:int) (x:int) == (b:int))
           ((int_mod:int->int->int->bool) (n:int))) [5]
  proof
    assume ~((n:int) = (int_of_num:num->int)0) [6];
    (int_coprime:int#int->bool) ((a:int),(n:int))
    ==> (?(x:int).
             (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
             ((int_mul:int->int->int) (a:int) (x:int) == (b:int))
             ((int_mod:int->int->int->bool) (n:int))) [7] by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC
  [INT_LINEAR_CONG_POS; INT_CONG_SOLVE; INT_CONG_TRANS; INT_CONG_SYM]),6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_COPRIME_0; INT_DIVIDES_ONE]),6,7;
qed
  by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n:int = &0")),2,5;
|miz}));;

let INT_CONG_IMP_EQ = Miz3_inline.prove
 (`!x y n:int. abs(x - y) < n /\ (x == y) (mod n) ==> x = y`,
  ("@binding:Library/integer.ml:813:4:INT_CONG_IMP_EQ:0", {miz|!(x:int) (y:int) (n:int).
    (int_lt:int->int->bool)
    ((int_abs:int->int) ((int_sub:int->int->int) (x:int) (y:int)))
    (n:int) /\
    ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int))
    ==> (x:int) = (y:int) [1]
proof
  !(n:int) (x:int) (y:int).
      (int_lt:int->int->bool)
      ((int_abs:int->int) ((int_sub:int->int->int) (x:int) (y:int)))
      (n:int) /\
      ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int))
      ==> (x:int) = (y:int) [2]
  proof
    let n x y be int;
    (int_lt:int->int->bool)
    ((int_abs:int->int) ((int_sub:int->int->int) (x:int) (y:int)))
    (n:int)
    ==> ((x:int) == (y:int)) ((int_mod:int->int->int->bool) (n:int))
    ==> (x:int) = (y:int) [3]
    proof
      assume (int_lt:int->int->bool)
             ((int_abs:int->int)
             ((int_sub:int->int->int) (x:int) (y:int)))
             (n:int) [4];
      !(q:int).
          (int_lt:int->int->bool)
          ((int_abs:int->int)
          ((int_mul:int->int->int) (n:int) (q:int)))
          (n:int)
          ==> (int_mul:int->int->int) (n:int) (q:int) =
              (int_of_num:num->int)0 [5]
      proof
        let q be int;
        assume (int_lt:int->int->bool)
               ((int_abs:int->int)
               ((int_mul:int->int->int) (n:int) (q:int)))
               (n:int) [6];
        ~((q:int) = (int_of_num:num->int)0)
        ==> ~((n:int) = (int_of_num:num->int)0)
        ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
            ((int_mul:int->int->int) ((int_abs:int->int) (n:int))
            ((int_sub:int->int->int) ((int_abs:int->int) (q:int))
            ((int_of_num:num->int)1))) [7]
        proof
          assume ~((q:int) = (int_of_num:num->int)0) [8];
          assume ~((n:int) = (int_of_num:num->int)0) [9];
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          ((int_abs:int->int) (n:int)) /\
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          ((int_sub:int->int->int) ((int_abs:int->int) (q:int))
          ((int_of_num:num->int)1)) [10]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_INT_ARITH_TAC),9,8;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC INT_LE_MUL),9,8,10;
        ~((n:int) = (int_of_num:num->int)0) /\
        ~((q:int) = (int_of_num:num->int)0)
        ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
            ((int_mul:int->int->int) ((int_abs:int->int) (n:int))
            ((int_sub:int->int->int) ((int_abs:int->int) (q:int))
            ((int_of_num:num->int)1))) [11]
          by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),7;
        ~((n:int) = (int_of_num:num->int)0 \/
          (q:int) = (int_of_num:num->int)0)
        ==> ~ ~(int_le:int->int->bool) ((int_of_num:num->int)0)
               ((int_mul:int->int->int) ((int_abs:int->int) (n:int))
               ((int_sub:int->int->int) ((int_abs:int->int) (q:int))
               ((int_of_num:num->int)1))) [12]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [DE_MORGAN_THM]),11;
        ~(int_le:int->int->bool) ((int_of_num:num->int)0)
         ((int_mul:int->int->int) ((int_abs:int->int) (n:int))
         ((int_sub:int->int->int) ((int_abs:int->int) (q:int))
         ((int_of_num:num->int)1)))
        ==> (n:int) = (int_of_num:num->int)0 \/
            (q:int) = (int_of_num:num->int)0 [13]
          by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM]),12;
        (int_lt:int->int->bool)
        ((int_mul:int->int->int) ((int_abs:int->int) (n:int))
        ((int_abs:int->int) (q:int)))
        ((int_mul:int->int->int) ((int_abs:int->int) (n:int))
        ((int_of_num:num->int)1))
        ==> (n:int) = (int_of_num:num->int)0 \/
            (q:int) = (int_of_num:num->int)0 [14]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [INT_ARITH
     (parse_term "abs n * (q:int) < abs n * &1 <=> ~(&0 <= abs n * (q - &1))")]),13;
        (int_lt:int->int->bool)
        ((int_abs:int->int) ((int_mul:int->int->int) (n:int) (q:int)))
        ((int_mul:int->int->int) ((int_abs:int->int) (n:int))
        ((int_of_num:num->int)1))
        ==> (int_mul:int->int->int) (n:int) (q:int) =
            (int_of_num:num->int)0 [15]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_ABS_MUL; INT_ENTIRE]),14;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (MATCH_MP
        (ARITH_RULE (parse_term "abs(n * q) < n ==> abs(n * q) < abs n * &1"))))),6,15;
      (?(d:int).
           (int_sub:int->int->int) (x:int) (y:int) =
           (int_mul:int->int->int) (n:int) (d:int))
      ==> (int_sub:int->int->int) (x:int) (y:int) =
          (int_of_num:num->int)0 [16]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "q:int") SUBST_ALL_TAC)),4,5;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [int_congruent; GSYM INT_SUB_0]),4,16;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let INT_CONG_DIV = Miz3_inline.prove
 (`!m n a b.
        ~(m = &0) /\ (a == m * b) (mod (m * n)) ==> (a div m == b) (mod n)`,
  ("@binding:Library/integer.ml:827:4:INT_CONG_DIV:0", {miz|!(m:int) (n:int) (a:int) (b:int).
    ~((m:int) = (int_of_num:num->int)0) /\
    ((a:int) == (int_mul:int->int->int) (m:int) (b:int))
    ((int_mod:int->int->int->bool)
    ((int_mul:int->int->int) (m:int) (n:int)))
    ==> ((a:int) div (m:int) == (b:int))
        ((int_mod:int->int->int->bool) (n:int)) [1] by METIS_TAC [INT_CONG_DIV2; INT_DIV_MUL; INT_LT_LE];
|miz}));;

let INT_CONG_DIV_COPRIME = Miz3_inline.prove
 (`!m n a b:int.
        coprime(m,n) /\ m divides a /\ (a == m * b) (mod n)
        ==> (a div m == b) (mod n)`,
  ("@binding:Library/integer.ml:832:4:INT_CONG_DIV_COPRIME:0", {miz|!(m:int) (n:int) (a:int) (b:int).
    (int_coprime:int#int->bool) ((m:int),(n:int)) /\
    (int_divides:int->int->bool) (m:int) (a:int) /\
    ((a:int) == (int_mul:int->int->int) (m:int) (b:int))
    ((int_mod:int->int->int->bool) (n:int))
    ==> ((a:int) div (m:int) == (b:int))
        ((int_mod:int->int->int->bool) (n:int)) [1]
proof
  !(a:int) (m:int) (b:int) (n:int).
      (int_coprime:int#int->bool) ((m:int),(n:int)) /\
      (int_divides:int->int->bool) (m:int) (a:int) /\
      ((a:int) == (int_mul:int->int->int) (m:int) (b:int))
      ((int_mod:int->int->int->bool) (n:int))
      ==> ((a:int) div (m:int) == (b:int))
          ((int_mod:int->int->int->bool) (n:int)) [2]
  proof
    let a m b n be int;
    (m:int) = (int_of_num:num->int)0
    ==> (int_coprime:int#int->bool) ((m:int),(n:int)) /\
        (int_divides:int->int->bool) (m:int) (a:int) /\
        ((a:int) == (int_mul:int->int->int) (m:int) (b:int))
        ((int_mod:int->int->int->bool) (n:int))
    ==> ((a:int) div (m:int) == (b:int))
        ((int_mod:int->int->int->bool) (n:int)) [3]
    proof
      assume (m:int) = (int_of_num:num->int)0 [4];
      (int_divides:int->int->bool) (n:int) ((int_of_num:num->int)1) /\
      (int_divides:int->int->bool) ((int_of_num:num->int)0) (a:int) /\
      ((a:int) ==
       (int_mul:int->int->int) ((int_of_num:num->int)0) (b:int))
      ((int_mod:int->int->int->bool) (n:int))
      ==> ((a:int) div (int_of_num:num->int)0 == (b:int))
          ((int_mod:int->int->int->bool) (n:int)) [5]
        by MIZ3_HOL_CONTEXT [""] (INTEGER_TAC),4;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [INT_COPRIME_0; INT_CONG_MOD_1]),4,5;
    ~((m:int) = (int_of_num:num->int)0)
    ==> (int_coprime:int#int->bool) ((m:int),(n:int)) /\
        (int_divides:int->int->bool) (m:int) (a:int) /\
        ((a:int) == (int_mul:int->int->int) (m:int) (b:int))
        ((int_mod:int->int->int->bool) (n:int))
    ==> ((a:int) div (m:int) == (b:int))
        ((int_mod:int->int->int->bool) (n:int)) [6]
    proof
      assume ~((m:int) = (int_of_num:num->int)0) [7];
      ((a:int) == (int_mul:int->int->int) (m:int) (b:int))
      ((int_mod:int->int->int->bool) (n:int))
      ==> (int_divides:int->int->bool) (m:int) (a:int)
      ==> (int_coprime:int#int->bool) ((m:int),(n:int))
      ==> ((a:int) div (m:int) == (b:int))
          ((int_mod:int->int->int->bool) (n:int)) [8]
      proof
        assume ((a:int) == (int_mul:int->int->int) (m:int) (b:int))
               ((int_mod:int->int->int->bool) (n:int)) [9];
        assume (int_divides:int->int->bool) (m:int) (a:int) [10];
        assume (int_coprime:int#int->bool) ((m:int),(n:int)) [11];
        ~((m:int) = (int_of_num:num->int)0)
        ==> (int_coprime:int#int->bool) ((m:int),(n:int))
        ==> (int_divides:int->int->bool) (m:int) (a:int)
        ==> ((a:int) == (int_mul:int->int->int) (m:int) (b:int))
            ((int_mod:int->int->int->bool) (n:int))
        ==> ~((m:int) = (int_of_num:num->int)0) /\
            ((a:int) == (int_mul:int->int->int) (m:int) (b:int))
            ((int_mod:int->int->int->bool)
            ((int_mul:int->int->int) (m:int) (n:int))) [12]
          by CONV_TAC INTEGER_RULE;
        ~((m:int) = (int_of_num:num->int)0) /\
        ((a:int) == (int_mul:int->int->int) (m:int) (b:int))
        ((int_mod:int->int->int->bool)
        ((int_mul:int->int->int) (m:int) (n:int))) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),7,11,10,9,12;
        ((a:int) div (m:int) == (b:int))
        ((int_mod:int->int->int->bool) (n:int)) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC INT_CONG_DIV),7,11,10,9,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,11,10,9,14;
      (int_coprime:int#int->bool) ((m:int),(n:int)) /\
      (int_divides:int->int->bool) (m:int) (a:int) /\
      ((a:int) == (int_mul:int->int->int) (m:int) (b:int))
      ((int_mod:int->int->int->bool) (n:int))
      ==> ((a:int) div (m:int) == (b:int))
          ((int_mod:int->int->int->bool) (n:int)) [15]
        by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),7,8;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [INT_COPRIME_0; INT_CONG_MOD_1]),7,15;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "m:int = &0")),3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A stronger form of the CRT.                                               *)
(* ------------------------------------------------------------------------- *)

let INT_CRT_STRONG = Miz3_inline.prove
 (`!a1 a2 n1 n2:int.
        (a1 == a2) (mod (gcd(n1,n2)))
        ==> ?x. (x == a1) (mod n1) /\ (x == a2) (mod n2)`,
  ("@binding:Library/integer.ml:846:4:INT_CRT_STRONG:0", {miz|!(a1:int) (a2:int) (n1:int) (n2:int).
    ((a1:int) == (a2:int))
    ((int_mod:int->int->int->bool)
    ((int_gcd:int#int->int) ((n1:int),(n2:int))))
    ==> (?(x:int).
             ((x:int) == (a1:int))
             ((int_mod:int->int->int->bool) (n1:int)) /\
             ((x:int) == (a2:int))
             ((int_mod:int->int->int->bool) (n2:int))) [1] by INTEGER_TAC;
|miz}));;

let INT_CRT_STRONG_IFF = Miz3_inline.prove
 (`!a1 a2 n1 n2:int.
        (?x. (x == a1) (mod n1) /\ (x == a2) (mod n2)) <=>
        (a1 == a2) (mod (gcd(n1,n2)))`,
  ("@binding:Library/integer.ml:852:4:INT_CRT_STRONG_IFF:0", {miz|!(a1:int) (a2:int) (n1:int) (n2:int).
    (?(x:int).
         ((x:int) == (a1:int)) ((int_mod:int->int->int->bool) (n1:int)) /\
         ((x:int) == (a2:int)) ((int_mod:int->int->int->bool) (n2:int))) =
    ((a1:int) == (a2:int))
    ((int_mod:int->int->int->bool)
    ((int_gcd:int#int->int) ((n1:int),(n2:int)))) [1] by INTEGER_TAC;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Other miscellaneous lemmas.                                               *)
(* ------------------------------------------------------------------------- *)

let EVEN_SQUARE_MOD4 = Miz3_inline.prove
 (`((&2 * n) pow 2 == &0) (mod &4)`,
  ("@binding:Library/integer.ml:862:4:EVEN_SQUARE_MOD4:0", {miz|parameter n be int;
((int_pow:int->num->int)
 ((int_mul:int->int->int) ((int_of_num:num->int)2) (n:int))
 2 ==
 (int_of_num:num->int)0)
((int_mod:int->int->int->bool) ((int_of_num:num->int)4)) [1] by INTEGER_TAC;
|miz}));;

let ODD_SQUARE_MOD4 = Miz3_inline.prove
 (`((&2 * n + &1) pow 2 == &1) (mod &4)`,
  ("@binding:Library/integer.ml:866:4:ODD_SQUARE_MOD4:0", {miz|parameter n be int;
((int_pow:int->num->int)
 ((int_add:int->int->int)
  ((int_mul:int->int->int) ((int_of_num:num->int)2) (n:int))
 ((int_of_num:num->int)1))
 2 ==
 (int_of_num:num->int)1)
((int_mod:int->int->int->bool) ((int_of_num:num->int)4)) [1] by INTEGER_TAC;
|miz}));;

let INT_DIVIDES_LE = Miz3_inline.prove
 (`!x y. x divides y ==> abs(x) <= abs(y) \/ y = &0`,
  ("@binding:Library/integer.ml:870:4:INT_DIVIDES_LE:0", {miz|!(x:int) (y:int).
    (int_divides:int->int->bool) (x:int) (y:int)
    ==> (int_le:int->int->bool) ((int_abs:int->int) (x:int))
        ((int_abs:int->int) (y:int)) \/
        (y:int) = (int_of_num:num->int)0 [1]
proof
  !(z:int) (x:int) (y:int).
      (y:int) = (int_mul:int->int->int) (x:int) (z:int)
      ==> (int_le:int->int->bool) ((int_abs:int->int) (x:int))
          ((int_abs:int->int) (y:int)) \/
          (y:int) = (int_of_num:num->int)0 [2]
  proof
    let z x y be int;
    (x:int) = (int_of_num:num->int)0
    ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((int_mul:int->int->int) ((int_abs:int->int) (x:int))
        ((int_sub:int->int->int) ((int_abs:int->int) (z:int))
        ((int_of_num:num->int)1))) \/
        (x:int) = (int_of_num:num->int)0 \/
        (z:int) = (int_of_num:num->int)0 [3]
    proof
      assume (x:int) = (int_of_num:num->int)0 [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),4;
    ~((x:int) = (int_of_num:num->int)0)
    ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((int_mul:int->int->int) ((int_abs:int->int) (x:int))
        ((int_sub:int->int->int) ((int_abs:int->int) (z:int))
        ((int_of_num:num->int)1))) \/
        (x:int) = (int_of_num:num->int)0 \/
        (z:int) = (int_of_num:num->int)0 [5]
    proof
      assume ~((x:int) = (int_of_num:num->int)0) [6];
      (z:int) = (int_of_num:num->int)0
      ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
          ((int_mul:int->int->int) ((int_abs:int->int) (x:int))
          ((int_sub:int->int->int) ((int_abs:int->int) (z:int))
          ((int_of_num:num->int)1))) \/
          (z:int) = (int_of_num:num->int)0 [7]
      proof
        assume (z:int) = (int_of_num:num->int)0 [8];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),6,8;
      ~((z:int) = (int_of_num:num->int)0)
      ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
          ((int_mul:int->int->int) ((int_abs:int->int) (x:int))
          ((int_sub:int->int->int) ((int_abs:int->int) (z:int))
          ((int_of_num:num->int)1))) \/
          (z:int) = (int_of_num:num->int)0 [9]
      proof
        assume ~((z:int) = (int_of_num:num->int)0) [10];
        (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((int_abs:int->int) (x:int)) /\
        (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((int_sub:int->int->int) ((int_abs:int->int) (z:int))
        ((int_of_num:num->int)1)) [11]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_INT_ARITH_TAC),6,10;
        (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((int_mul:int->int->int) ((int_abs:int->int) (x:int))
        ((int_sub:int->int->int) ((int_abs:int->int) (z:int))
        ((int_of_num:num->int)1))) [12]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC INT_LE_MUL),6,10,11;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),6,10,12;
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((int_mul:int->int->int) ((int_abs:int->int) (x:int))
      ((int_sub:int->int->int) ((int_abs:int->int) (z:int))
      ((int_of_num:num->int)1))) \/
      (z:int) = (int_of_num:num->int)0 [13]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "z = &0")),6,7,9;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),6,13;
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_mul:int->int->int) ((int_abs:int->int) (x:int))
    ((int_sub:int->int->int) ((int_abs:int->int) (z:int))
    ((int_of_num:num->int)1))) \/
    (x:int) = (int_of_num:num->int)0 \/
    (z:int) = (int_of_num:num->int)0 [14]
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "x = &0")),3,5;
    (int_le:int->int->bool) ((int_abs:int->int) (x:int))
    ((int_mul:int->int->int) ((int_abs:int->int) (x:int))
    ((int_abs:int->int) (z:int))) \/
    (x:int) = (int_of_num:num->int)0 \/
    (z:int) = (int_of_num:num->int)0 [15]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_ARITH (parse_term "x <= x * z <=> &0 <= x * (z - &1)")]),14;
    (int_le:int->int->bool) ((int_abs:int->int) (x:int))
    ((int_abs:int->int) ((int_mul:int->int->int) (x:int) (z:int))) \/
    (int_mul:int->int->int) (x:int) (z:int) = (int_of_num:num->int)0 [16]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_ABS_MUL; INT_ENTIRE]),15;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN SUBST1_TAC),16;
  !(x:int) (y:int) (x':int).
      (y:int) = (int_mul:int->int->int) (x:int) (x':int)
      ==> (int_le:int->int->bool) ((int_abs:int->int) (x:int))
          ((int_abs:int->int) (y:int)) \/
          (y:int) = (int_of_num:num->int)0 [17] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "x:int"; parse_term "y:int"; parse_term "z:int"]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_divides; LEFT_IMP_EXISTS_THM]),17;
|miz}));;

let INT_DIVIDES_POW_LE = Miz3_inline.prove
 (`!p m n. &2 <= abs p ==> ((p pow m) divides (p pow n) <=> m <= n)`,
  ("@binding:Library/integer.ml:880:4:INT_DIVIDES_POW_LE:0", {miz|!(p:int) (m:num) (n:num).
    (int_le:int->int->bool) ((int_of_num:num->int)2)
    ((int_abs:int->int) (p:int))
    ==> (int_divides:int->int->bool)
        ((int_pow:int->num->int) (p:int) (m:num))
        ((int_pow:int->num->int) (p:int) (n:num)) =
        ((m:num) <= (n:num)) [1]
proof
  let p be int;
  let m n be num;
  assume (int_le:int->int->bool) ((int_of_num:num->int)2)
         ((int_abs:int->int) (p:int)) [2];
  (n:num) < (m:num)
  ==> (int_lt:int->int->bool)
      ((int_pow:int->num->int) ((int_abs:int->int) (p:int)) (n:num))
      ((int_pow:int->num->int) ((int_abs:int->int) (p:int)) (m:num)) [3]
    by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [INT_POW_MONO_LT; ARITH_RULE (parse_term "&2 <= x ==> &1 < x")]),2;
  ~((m:num) <= (n:num))
  ==> ~(int_le:int->int->bool)
       ((int_abs:int->int) ((int_pow:int->num->int) (p:int) (m:num)))
       ((int_abs:int->int) ((int_pow:int->num->int) (p:int) (n:num))) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_NOT_LE; NOT_LE; INT_ABS_POW]),2,3;
  (int_le:int->int->bool)
  ((int_abs:int->int) ((int_pow:int->num->int) (p:int) (m:num)))
  ((int_abs:int->int) ((int_pow:int->num->int) (p:int) (n:num)))
  ==> (m:num) <= (n:num) [5]
    by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM]),2,4;
  (int_le:int->int->bool)
  ((int_abs:int->int) ((int_pow:int->num->int) (p:int) (m:num)))
  ((int_abs:int->int) ((int_pow:int->num->int) (p:int) (n:num))) \/
  (int_pow:int->num->int) (p:int) (n:num) = (int_of_num:num->int)0
  ==> (m:num) <= (n:num) [6]
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC
  [INT_POW_EQ_0; INT_ARITH (parse_term "&2 <= abs p ==> ~(p = &0)")]),2,5;
  (int_divides:int->int->bool)
  ((int_pow:int->num->int) (p:int) (m:num))
  ((int_pow:int->num->int) (p:int) (n:num))
  ==> (m:num) <= (n:num) [7]
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP INT_DIVIDES_LE))),2,6;
  !(d:num).
      (n:num) = (m:num) + (d:num)
      ==> (int_divides:int->int->bool)
          ((int_pow:int->num->int) (p:int) (m:num))
          ((int_mul:int->int->int)
           ((int_pow:int->num->int) (p:int) (m:num))
          ((int_pow:int->num->int) (p:int) (d:num))) [8]
    by MIZ3_HOL_CONTEXT [""] (INTEGER_TAC),2;
  (m:num) <= (n:num)
  ==> (int_divides:int->int->bool)
      ((int_pow:int->num->int) (p:int) (m:num))
      ((int_pow:int->num->int) (p:int) (n:num)) [9]
    by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [LE_EXISTS; LEFT_IMP_EXISTS_THM; INT_POW_ADD]),2,8;
qed by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),2,7,9;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Integer primality / irreducibility.                                       *)
(* ------------------------------------------------------------------------- *)

let int_prime = new_definition
 `int_prime p <=> abs(p) > &1 /\
                  !x. x divides p ==> abs(x) = &1 \/ abs(x) = abs(p)`;;

let INT_PRIME_NEG = Miz3_inline.prove
 (`!p. int_prime(--p) <=> int_prime p`,
  ("@binding:Library/integer.ml:898:4:INT_PRIME_NEG:0", {miz|!(p:int).
    (int_prime:int->bool) ((int_neg:int->int) (p:int)) =
    (int_prime:int->bool) (p:int) [1] by REWRITE_TAC [int_prime; INT_DIVIDES_RNEG; INT_ABS_NEG];
|miz}));;

let INT_PRIME_ABS = Miz3_inline.prove
 (`!p. int_prime(abs p) <=> int_prime p`,
  ("@binding:Library/integer.ml:902:4:INT_PRIME_ABS:0", {miz|!(p:int).
    (int_prime:int->bool) ((int_abs:int->int) (p:int)) =
    (int_prime:int->bool) (p:int) [1]
proof
  let p be int;
  (int_le:int->int->bool) ((int_of_num:num->int)0) (p:int)
  ==> (int_prime:int->bool) (p:int) = (int_prime:int->bool) (p:int) [2]
  proof
    assume (int_le:int->int->bool) ((int_of_num:num->int)0) (p:int) [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_PRIME_NEG]),3;
  ~(int_le:int->int->bool) ((int_of_num:num->int)0) (p:int)
  ==> (int_prime:int->bool) ((int_neg:int->int) (p:int)) =
      (int_prime:int->bool) (p:int) [4]
  proof
    assume ~(int_le:int->int->bool) ((int_of_num:num->int)0) (p:int) [5];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_PRIME_NEG]),5;
  (int_prime:int->bool)
  (if (int_le:int->int->bool) ((int_of_num:num->int)0) (p:int)
   then (p:int)
   else (int_neg:int->int) (p:int)) =
  (int_prime:int->bool) (p:int) [6]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_ABS]),6;
|miz}));;

let INT_PRIME_GE_2 = Miz3_inline.prove
 (`!p. int_prime p ==> &2 <= abs(p)`,
  ("@binding:Library/integer.ml:907:4:INT_PRIME_GE_2:0", {miz|!(p:int).
    (int_prime:int->bool) (p:int)
    ==> (int_le:int->int->bool) ((int_of_num:num->int)2)
        ((int_abs:int->int) (p:int)) [1]
proof
  !(p:int).
      (int_gt:int->int->bool) ((int_abs:int->int) (p:int))
      ((int_of_num:num->int)1) /\
      (!(x:int).
           (int_divides:int->int->bool) (x:int) (p:int)
           ==> (int_abs:int->int) (x:int) = (int_of_num:num->int)1 \/
               (int_abs:int->int) (x:int) = (int_abs:int->int) (p:int))
      ==> (int_le:int->int->bool) ((int_of_num:num->int)2)
          ((int_abs:int->int) (p:int)) [2] by INT_ARITH_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_prime]),2;
|miz}));;

let INT_PRIME_0 = Miz3_inline.prove
 (`~(int_prime(&0))`,
  ("@binding:Library/integer.ml:911:4:INT_PRIME_0:0", {miz|~(int_prime:int->bool) ((int_of_num:num->int)0) [1]
proof
  ~((int_gt:int->int->bool)
    ((int_abs:int->int) ((int_of_num:num->int)0))
    ((int_of_num:num->int)1) /\
    (!(x:int).
         (int_divides:int->int->bool) (x:int) ((int_of_num:num->int)0)
         ==> (int_abs:int->int) (x:int) = (int_of_num:num->int)1 \/
             (int_abs:int->int) (x:int) =
             (int_abs:int->int) ((int_of_num:num->int)0))) [2]
    by INT_ARITH_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_prime]),2;
|miz}));;

let INT_PRIME_1 = Miz3_inline.prove
 (`~(int_prime(&1))`,
  ("@binding:Library/integer.ml:915:4:INT_PRIME_1:0", {miz|~(int_prime:int->bool) ((int_of_num:num->int)1) [1]
proof
  ~((int_gt:int->int->bool)
    ((int_abs:int->int) ((int_of_num:num->int)1))
    ((int_of_num:num->int)1) /\
    (!(x:int).
         (int_divides:int->int->bool) (x:int) ((int_of_num:num->int)1)
         ==> (int_abs:int->int) (x:int) = (int_of_num:num->int)1 \/
             (int_abs:int->int) (x:int) =
             (int_abs:int->int) ((int_of_num:num->int)1))) [2]
    by INT_ARITH_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_prime]),2;
|miz}));;

let INT_PRIME_2 = Miz3_inline.prove
 (`int_prime(&2)`,
  ("@binding:Library/integer.ml:919:4:INT_PRIME_2:0", {miz|(int_prime:int->bool) ((int_of_num:num->int)2) [1]
proof
  !(x:int).
      (int_divides:int->int->bool) (x:int) ((int_of_num:num->int)2)
      ==> (int_abs:int->int) (x:int) = (int_of_num:num->int)1 \/
          (int_abs:int->int) (x:int) = (int_of_num:num->int)2 [2]
  proof
    let x be int;
    (x:int) = (int_of_num:num->int)0
    ==> (int_divides:int->int->bool) (x:int) ((int_of_num:num->int)2)
    ==> (int_abs:int->int) (x:int) = (int_of_num:num->int)1 \/
        (int_abs:int->int) (x:int) = (int_of_num:num->int)2 [3]
    proof
      assume (x:int) = (int_of_num:num->int)0 [4];
      (int_of_num:num->int)2 = (int_of_num:num->int)0
      ==> (int_abs:int->int) ((int_of_num:num->int)0) =
          (int_of_num:num->int)1 \/
          (int_abs:int->int) ((int_of_num:num->int)0) =
          (int_of_num:num->int)2 [5]
        by MIZ3_HOL_CONTEXT [""] (CONV_TAC INT_REDUCE_CONV),4;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_DIVIDES_ZERO]),4,5;
    ~((x:int) = (int_of_num:num->int)0)
    ==> (int_divides:int->int->bool) (x:int) ((int_of_num:num->int)2)
    ==> (int_abs:int->int) (x:int) = (int_of_num:num->int)1 \/
        (int_abs:int->int) (x:int) = (int_of_num:num->int)2 [6]
    proof
      assume ~((x:int) = (int_of_num:num->int)0) [7];
      (int_le:int->int->bool) ((int_abs:int->int) (x:int))
      ((int_abs:int->int) ((int_of_num:num->int)2)) \/
      (int_of_num:num->int)2 = (int_of_num:num->int)0
      ==> (int_abs:int->int) (x:int) = (int_of_num:num->int)1 \/
          (int_abs:int->int) (x:int) = (int_of_num:num->int)2 [8]
        by MIZ3_HOL_CONTEXT [""] (ASM_INT_ARITH_TAC),7;
      (int_divides:int->int->bool) (x:int) ((int_of_num:num->int)2)
      ==> (int_abs:int->int) (x:int) = (int_of_num:num->int)1 \/
          (int_abs:int->int) (x:int) = (int_of_num:num->int)2 [9]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP INT_DIVIDES_LE))),7,8;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_DIVIDES_ZERO]),7,9;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "x = &0")),3,6;
  (int_gt:int->int->bool) ((int_abs:int->int) ((int_of_num:num->int)2))
  ((int_of_num:num->int)1) /\
  (!(x:int).
       (int_divides:int->int->bool) (x:int) ((int_of_num:num->int)2)
       ==> (int_abs:int->int) (x:int) = (int_of_num:num->int)1 \/
           (int_abs:int->int) (x:int) =
           (int_abs:int->int) ((int_of_num:num->int)2)) [10]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC INT_REDUCE_CONV),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_prime]),10;
|miz}));;

let INT_PRIME_FACTOR = Miz3_inline.prove
 (`!x. ~(abs x = &1) ==> ?p. int_prime p /\ p divides x`,
  ("@binding:Library/integer.ml:927:4:INT_PRIME_FACTOR:0", {miz|!(x:int).
    ~((int_abs:int->int) (x:int) = (int_of_num:num->int)1)
    ==> (?(p:int).
             (int_prime:int->bool) (p:int) /\
             (int_divides:int->int->bool) (p:int) (x:int)) [1]
proof
  !(x:int).
      (!(y:int).
           (int_lt:int->int->bool) ((int_abs:int->int) (y:int))
           ((int_abs:int->int) (x:int))
           ==> ~((int_abs:int->int) (y:int) = (int_of_num:num->int)1)
           ==> (?(p:int).
                    (int_prime:int->bool) (p:int) /\
                    (int_divides:int->int->bool) (p:int) (y:int)))
      ==> ~((int_abs:int->int) (x:int) = (int_of_num:num->int)1)
      ==> (?(p:int).
               (int_prime:int->bool) (p:int) /\
               (int_divides:int->int->bool) (p:int) (x:int)) [2]
  proof
    let x be int;
    ~((int_abs:int->int) (x:int) = (int_of_num:num->int)1)
    ==> (!(y:int).
             (int_lt:int->int->bool) ((int_abs:int->int) (y:int))
             ((int_abs:int->int) (x:int))
             ==> ~((int_abs:int->int) (y:int) = (int_of_num:num->int)1)
             ==> (?(p:int).
                      (int_prime:int->bool) (p:int) /\
                      (int_divides:int->int->bool) (p:int) (y:int)))
    ==> (?(p:int).
             (int_prime:int->bool) (p:int) /\
             (int_divides:int->int->bool) (p:int) (x:int)) [3]
    proof
      assume ~((int_abs:int->int) (x:int) = (int_of_num:num->int)1) [4];
      assume !(y:int).
                 (int_lt:int->int->bool) ((int_abs:int->int) (y:int))
                 ((int_abs:int->int) (x:int))
                 ==> ~((int_abs:int->int) (y:int) =
                       (int_of_num:num->int)1)
                 ==> (?(p:int).
                          (int_prime:int->bool) (p:int) /\
                          (int_divides:int->int->bool) (p:int) (y:int)) [5];
      (int_prime:int->bool) (x:int)
      ==> (?(p:int).
               (int_prime:int->bool) (p:int) /\
               (int_divides:int->int->bool) (p:int) (x:int)) [6]
      proof
        assume (int_prime:int->bool) (x:int) [7];
        (!(y:int).
             (int_lt:int->int->bool) ((int_abs:int->int) (y:int))
             ((int_abs:int->int) (x:int))
             ==> ~((int_abs:int->int) (y:int) = (int_of_num:num->int)1)
             ==> (?(p:int).
                      (int_prime:int->bool) (p:int) /\
                      (int_divides:int->int->bool) (p:int) (y:int)))
        ==> ~((int_abs:int->int) (x:int) = (int_of_num:num->int)1)
        ==> (int_prime:int->bool) (x:int)
        ==> (int_divides:int->int->bool) (x:int) (x:int) [8]
          by INTEGER_TAC;
        (int_divides:int->int->bool) (x:int) (x:int) [9]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),5,4,7,8;
        (int_prime:int->bool) (x:int) /\
        (int_divides:int->int->bool) (x:int) (x:int) [10]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,7,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "x:int")),5,4,7,10;
      ~(int_prime:int->bool) (x:int)
      ==> (?(p:int).
               (int_prime:int->bool) (p:int) /\
               (int_divides:int->int->bool) (p:int) (x:int)) [11]
      proof
        assume ~(int_prime:int->bool) (x:int) [12];
        (x:int) = (int_of_num:num->int)0
        ==> (?(p:int).
                 (int_prime:int->bool) (p:int) /\
                 (int_divides:int->int->bool) (p:int) (x:int)) [13]
        proof
          assume (x:int) = (int_of_num:num->int)0 [14];
          (int_prime:int->bool) ((int_of_num:num->int)2) /\
          (int_divides:int->int->bool) ((int_of_num:num->int)2)
          ((int_of_num:num->int)0) [15]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [INT_PRIME_2; INT_DIVIDES_0]),5,4,12,14;
          ?(p:int).
              (int_prime:int->bool) (p:int) /\
              (int_divides:int->int->bool) (p:int)
              ((int_of_num:num->int)0) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&2")),5,4,12,14,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,12,14,16;
        ~((x:int) = (int_of_num:num->int)0)
        ==> (?(p:int).
                 (int_prime:int->bool) (p:int) /\
                 (int_divides:int->int->bool) (p:int) (x:int)) [17]
        proof
          assume ~((x:int) = (int_of_num:num->int)0) [18];
          !(y:int).
              ~((int_abs:int->int) (y:int) =
                (int_abs:int->int) (x:int))
              ==> ~((int_abs:int->int) (y:int) =
                    (int_of_num:num->int)1)
              ==> (int_divides:int->int->bool) (y:int) (x:int)
              ==> (?(p:int).
                       (int_prime:int->bool) (p:int) /\
                       (int_divides:int->int->bool) (p:int) (x:int)) [19]
          proof
            let y be int;
            assume ~((int_abs:int->int) (y:int) =
                     (int_abs:int->int) (x:int)) [20];
            assume ~((int_abs:int->int) (y:int) =
                     (int_of_num:num->int)1) [21];
            assume (int_divides:int->int->bool) (y:int) (x:int) [22];
            (int_le:int->int->bool) ((int_abs:int->int) (y:int))
            ((int_abs:int->int) (x:int)) \/
            (x:int) = (int_of_num:num->int)0
            ==> (int_lt:int->int->bool) ((int_abs:int->int) (y:int))
                ((int_abs:int->int) (x:int)) [23]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_INT_ARITH_TAC),4,18,21,20;
            (int_lt:int->int->bool) ((int_abs:int->int) (y:int))
            ((int_abs:int->int) (x:int)) [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (MATCH_MP INT_DIVIDES_LE))),4,18,22,21,20,23;
            !(p:int).
                (int_prime:int->bool) (p:int) /\
                (int_divides:int->int->bool) (p:int) (y:int)
                ==> (int_prime:int->bool) (p:int) /\
                    (int_divides:int->int->bool) (p:int) (x:int) [25]
            proof
              let p be int;
              (int_divides:int->int->bool) (y:int) (x:int)
              ==> (int_prime:int->bool) (p:int) /\
                  (int_divides:int->int->bool) (p:int) (y:int)
              ==> (int_divides:int->int->bool) (p:int) (x:int) [26]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (INTEGER_TAC),4,18,21,20;
              (int_prime:int->bool) (p:int) /\
              (int_divides:int->int->bool) (p:int) (y:int)
              ==> (int_divides:int->int->bool) (p:int) (x:int) [27]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "y divides x")),4,18,22,21,20,26;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC []),4,18,22,21,20,27;
            (?(p:int).
                 (int_prime:int->bool) (p:int) /\
                 (int_divides:int->int->bool) (p:int) (y:int))
            ==> (?(p:int).
                     (int_prime:int->bool) (p:int) /\
                     (int_divides:int->int->bool) (p:int) (x:int)) [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),4,18,22,21,20,25;
            ((int_lt:int->int->bool) ((int_abs:int->int) (y:int))
             ((int_abs:int->int) (x:int))
             ==> (?(p:int).
                      (int_prime:int->bool) (p:int) /\
                      (int_divides:int->int->bool) (p:int) (y:int)))
            ==> (?(p:int).
                     (int_prime:int->bool) (p:int) /\
                     (int_divides:int->int->bool) (p:int) (x:int)) [29]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ANTS_TAC),4,18,22,21,20,24,28;
            ((int_lt:int->int->bool) ((int_abs:int->int) (y:int))
             ((int_abs:int->int) (x:int))
             ==> ~((int_abs:int->int) (y:int) = (int_of_num:num->int)1)
             ==> (?(p:int).
                      (int_prime:int->bool) (p:int) /\
                      (int_divides:int->int->bool) (p:int) (y:int)))
            ==> (?(p:int).
                     (int_prime:int->bool) (p:int) /\
                     (int_divides:int->int->bool) (p:int) (x:int)) [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,18,22,21,20,29;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "y:int")))),5,4,18,22,21,20,30;
          (?(x':int).
               (int_divides:int->int->bool) (x':int) (x:int) /\
               ~((int_abs:int->int) (x':int) = (int_of_num:num->int)1) /\
               ~((int_abs:int->int) (x':int) =
                 (int_abs:int->int) (x:int)))
          ==> (?(p:int).
                   (int_prime:int->bool) (p:int) /\
                   (int_divides:int->int->bool) (p:int) (x:int)) [31]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "y:int") STRIP_ASSUME_TAC)),5,4,18,19;
          ~(!(x':int).
                (int_divides:int->int->bool) (x':int) (x:int)
                ==> (int_abs:int->int) (x':int) =
                    (int_of_num:num->int)1 \/
                    (int_abs:int->int) (x':int) =
                    (int_abs:int->int) (x:int))
          ==> (?(p:int).
                   (int_prime:int->bool) (p:int) /\
                   (int_divides:int->int->bool) (p:int) (x:int)) [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [NOT_FORALL_THM; NOT_IMP; DE_MORGAN_THM]),5,4,18,31;
          ~((int_gt:int->int->bool) ((int_abs:int->int) (x:int))
            ((int_of_num:num->int)1) /\
            (!(x':int).
                 (int_divides:int->int->bool) (x':int) (x:int)
                 ==> (int_abs:int->int) (x':int) =
                     (int_of_num:num->int)1 \/
                     (int_abs:int->int) (x':int) =
                     (int_abs:int->int) (x:int)))
          ==> (?(p:int).
                   (int_prime:int->bool) (p:int) /\
                   (int_divides:int->int->bool) (p:int) (x:int)) [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC
  [INT_ARITH (parse_term "~(x = &0) /\\ ~(abs x = &1) ==> abs x > &1")]),5,4,18,32;
          ?(p:int).
              (int_prime:int->bool) (p:int) /\
              (int_divides:int->int->bool) (p:int) (x:int) [34]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [int_prime]))),5,4,12,18,33;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,12,18,34;
        ?(p:int).
            (int_prime:int->bool) (p:int) /\
            (int_divides:int->int->bool) (p:int) (x:int) [35]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "x = &0")),5,4,12,13,17;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),5,4,12,35;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "int_prime x")),5,4,6,11;
  qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),3;
  (!(x:int).
       (int_le:int->int->bool) ((int_of_num:num->int)0)
       ((int_abs:int->int) (x:int))) /\
  (!(x:int).
       (!(y:int).
            (int_lt:int->int->bool) ((int_abs:int->int) (y:int))
            ((int_abs:int->int) (x:int))
            ==> ~((int_abs:int->int) (y:int) = (int_of_num:num->int)1)
            ==> (?(p:int).
                     (int_prime:int->bool) (p:int) /\
                     (int_divides:int->int->bool) (p:int) (y:int)))
       ==> ~((int_abs:int->int) (x:int) = (int_of_num:num->int)1)
       ==> (?(p:int).
                (int_prime:int->bool) (p:int) /\
                (int_divides:int->int->bool) (p:int) (x:int))) [36]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_ABS_POS]),2;
  ?(m:int->int).
      (!(x:int).
           (int_le:int->int->bool) ((int_of_num:num->int)0)
           ((m:int->int) (x:int))) /\
      (!(x:int).
           (!(y:int).
                (int_lt:int->int->bool) ((m:int->int) (y:int))
                ((m:int->int) (x:int))
                ==> ~((int_abs:int->int) (y:int) =
                      (int_of_num:num->int)1)
                ==> (?(p:int).
                         (int_prime:int->bool) (p:int) /\
                         (int_divides:int->int->bool) (p:int) (y:int)))
           ==> ~((int_abs:int->int) (x:int) = (int_of_num:num->int)1)
           ==> (?(p:int).
                    (int_prime:int->bool) (p:int) /\
                    (int_divides:int->int->bool) (p:int) (x:int))) [37]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "abs")),36;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC WF_INT_MEASURE),37;
|miz}));;

let INT_PRIME_FACTOR_LT = Miz3_inline.prove
 (`!n m p. int_prime(p) /\ ~(n = &0) /\ n = p * m ==> abs m < abs n`,
  ("@binding:Library/integer.ml:948:4:INT_PRIME_FACTOR_LT:0", {miz|!(n:int) (m:int) (p:int).
    (int_prime:int->bool) (p:int) /\
    ~((n:int) = (int_of_num:num->int)0) /\
    (n:int) = (int_mul:int->int->int) (p:int) (m:int)
    ==> (int_lt:int->int->bool) ((int_abs:int->int) (m:int))
        ((int_abs:int->int) (n:int)) [1]
proof
  !(p:int) (m:int) (n:int).
      (n:int) = (int_mul:int->int->int) (p:int) (m:int)
      ==> ~((n:int) = (int_of_num:num->int)0)
      ==> (int_prime:int->bool) (p:int)
      ==> (int_lt:int->int->bool) ((int_abs:int->int) (m:int))
          ((int_abs:int->int) (n:int)) [2]
  proof
    let p m n be int;
    assume (n:int) = (int_mul:int->int->int) (p:int) (m:int) [3];
    assume ~((n:int) = (int_of_num:num->int)0) [4];
    assume (int_prime:int->bool) (p:int) [5];
    (m:int) = (int_of_num:num->int)0
    ==> ~((n:int) = (int_of_num:num->int)0)
    ==> (int_lt:int->int->bool) ((int_of_num:num->int)0)
        ((int_abs:int->int) (m:int)) /\
        (int_lt:int->int->bool) ((int_of_num:num->int)0)
        ((int_sub:int->int->int) ((int_abs:int->int) (p:int))
        ((int_of_num:num->int)1)) [6]
    proof
      assume (m:int) = (int_of_num:num->int)0 [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [INT_MUL_RZERO]),5,3,7;
    ~((m:int) = (int_of_num:num->int)0)
    ==> ~((n:int) = (int_of_num:num->int)0)
    ==> (int_lt:int->int->bool) ((int_of_num:num->int)0)
        ((int_abs:int->int) (m:int)) /\
        (int_lt:int->int->bool) ((int_of_num:num->int)0)
        ((int_sub:int->int->int) ((int_abs:int->int) (p:int))
        ((int_of_num:num->int)1)) [8]
    proof
      assume ~((m:int) = (int_of_num:num->int)0) [9];
      (int_lt:int->int->bool) ((int_of_num:num->int)0)
      ((int_abs:int->int) (m:int)) [10]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_INT_ARITH_TAC),5,3,9;
      (int_le:int->int->bool) ((int_of_num:num->int)2)
      ((int_abs:int->int) (p:int))
      ==> (int_lt:int->int->bool) ((int_of_num:num->int)0)
          ((int_sub:int->int->int) ((int_abs:int->int) (p:int))
          ((int_of_num:num->int)1)) [11]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (INT_ARITH_TAC),5,3,9;
      (int_lt:int->int->bool) ((int_of_num:num->int)0)
      ((int_sub:int->int->int) ((int_abs:int->int) (p:int))
      ((int_of_num:num->int)1)) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP INT_PRIME_GE_2))),5,3,9,11;
      (int_lt:int->int->bool) ((int_of_num:num->int)0)
      ((int_abs:int->int) (m:int)) /\
      (int_lt:int->int->bool) ((int_of_num:num->int)0)
      ((int_sub:int->int->int) ((int_abs:int->int) (p:int))
      ((int_of_num:num->int)1)) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),5,3,9,10,12;
      ~((int_mul:int->int->int) (p:int) (m:int) =
        (int_of_num:num->int)0)
      ==> (int_lt:int->int->bool) ((int_of_num:num->int)0)
          ((int_abs:int->int) (m:int)) /\
          (int_lt:int->int->bool) ((int_of_num:num->int)0)
          ((int_sub:int->int->int) ((int_abs:int->int) (p:int))
          ((int_of_num:num->int)1)) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),5,3,9,13;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [INT_MUL_RZERO]),5,3,9,14;
    ~((n:int) = (int_of_num:num->int)0)
    ==> (int_lt:int->int->bool) ((int_of_num:num->int)0)
        ((int_abs:int->int) (m:int)) /\
        (int_lt:int->int->bool) ((int_of_num:num->int)0)
        ((int_sub:int->int->int) ((int_abs:int->int) (p:int))
        ((int_of_num:num->int)1)) [15]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "m = &0")),5,3,6,8;
    (int_lt:int->int->bool) ((int_of_num:num->int)0)
    ((int_abs:int->int) (m:int)) /\
    (int_lt:int->int->bool) ((int_of_num:num->int)0)
    ((int_sub:int->int->int) ((int_abs:int->int) (p:int))
    ((int_of_num:num->int)1)) [16]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(n = &0)")),5,4,3,15;
    (int_lt:int->int->bool) ((int_of_num:num->int)0)
    ((int_mul:int->int->int) ((int_abs:int->int) (m:int))
    ((int_sub:int->int->int) ((int_abs:int->int) (p:int))
    ((int_of_num:num->int)1))) [17]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC INT_LT_MUL),5,4,3,16;
    (int_lt:int->int->bool) ((int_abs:int->int) (m:int))
    ((int_mul:int->int->int) ((int_abs:int->int) (p:int))
    ((int_abs:int->int) (m:int))) [18]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (INT_ARITH (parse_term "&0 < m * (p - &1) ==> m < p * m"))),5,4,3,17;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [INT_ABS_MUL]),5,4,3,18;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let INT_PRIME_FACTOR_INDUCT = Miz3_inline.prove
 (`!P. P(&0) /\ P(&1) /\ P(-- &1) /\
       (!p n. int_prime p /\ ~(n = &0) /\ P n ==> P(p * n))
       ==> !n. P n`,
  ("@binding:Library/integer.ml:958:4:INT_PRIME_FACTOR_INDUCT:0", {miz|!(P:int->bool).
    (P:int->bool) ((int_of_num:num->int)0) /\
    (P:int->bool) ((int_of_num:num->int)1) /\
    (P:int->bool) ((int_neg:int->int) ((int_of_num:num->int)1)) /\
    (!(p:int) (n:int).
         (int_prime:int->bool) (p:int) /\
         ~((n:int) = (int_of_num:num->int)0) /\
         (P:int->bool) (n:int)
         ==> (P:int->bool) ((int_mul:int->int->int) (p:int) (n:int)))
    ==> (!(n:int). (P:int->bool) (n:int)) [1]
proof
  let P be int->bool;
  (!(p:int) (n:int).
       (int_prime:int->bool) (p:int) /\
       ~((n:int) = (int_of_num:num->int)0) /\
       (P:int->bool) (n:int)
       ==> (P:int->bool) ((int_mul:int->int->int) (p:int) (n:int)))
  ==> (P:int->bool) ((int_neg:int->int) ((int_of_num:num->int)1))
  ==> (P:int->bool) ((int_of_num:num->int)1)
  ==> (P:int->bool) ((int_of_num:num->int)0)
  ==> (!(n:int). (P:int->bool) (n:int)) [2]
  proof
    assume !(p:int) (n:int).
               (int_prime:int->bool) (p:int) /\
               ~((n:int) = (int_of_num:num->int)0) /\
               (P:int->bool) (n:int)
               ==> (P:int->bool)
                   ((int_mul:int->int->int) (p:int) (n:int)) [3];
    assume (P:int->bool) ((int_neg:int->int) ((int_of_num:num->int)1)) [4];
    assume (P:int->bool) ((int_of_num:num->int)1) [5];
    assume (P:int->bool) ((int_of_num:num->int)0) [6];
    !(n:int).
        (!(y:int).
             (int_lt:int->int->bool) ((int_abs:int->int) (y:int))
             ((int_abs:int->int) (n:int))
             ==> (P:int->bool) (y:int))
        ==> (P:int->bool) (n:int) [7]
    proof
      let n be int;
      (!(y:int).
           (int_lt:int->int->bool) ((int_abs:int->int) (y:int))
           ((int_abs:int->int) (n:int))
           ==> (P:int->bool) (y:int))
      ==> (P:int->bool) (n:int) [8]
      proof
        assume !(y:int).
                   (int_lt:int->int->bool) ((int_abs:int->int) (y:int))
                   ((int_abs:int->int) (n:int))
                   ==> (P:int->bool) (y:int) [9];
        (n:int) = (int_of_num:num->int)0 ==> (P:int->bool) (n:int) [10]
        proof
          assume (n:int) = (int_of_num:num->int)0 [11];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,9,11;
        ~((n:int) = (int_of_num:num->int)0) ==> (P:int->bool) (n:int) [12]
        proof
          assume ~((n:int) = (int_of_num:num->int)0) [13];
          (int_abs:int->int) (n:int) = (int_of_num:num->int)1
          ==> (P:int->bool) (n:int) [14]
          proof
            assume (int_abs:int->int) (n:int) = (int_of_num:num->int)1 [15];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [INT_ARITH (parse_term "abs x = &a <=> x = &a \\/ x = -- &a")]),6,5,4,3,9,13,15;
          ~((int_abs:int->int) (n:int) = (int_of_num:num->int)1)
          ==> (P:int->bool) (n:int) [16]
          proof
            assume ~((int_abs:int->int) (n:int) =
                     (int_of_num:num->int)1) [17];
            !(p:int).
                (int_divides:int->int->bool) (p:int) (n:int)
                ==> (int_prime:int->bool) (p:int)
                ==> (P:int->bool) (n:int) [18]
            proof
              let p be int;
              assume (int_divides:int->int->bool) (p:int) (n:int) [19];
              assume (int_prime:int->bool) (p:int) [20];
              !(d:int).
                  (int_prime:int->bool) (p:int)
                  ==> ~((int_abs:int->int)
                        ((int_mul:int->int->int) (p:int) (d:int)) =
                        (int_of_num:num->int)1)
                  ==> ~((int_mul:int->int->int) (p:int) (d:int) =
                        (int_of_num:num->int)0)
                  ==> (!(y:int).
                           (int_lt:int->int->bool)
                           ((int_abs:int->int) (y:int))
                           ((int_abs:int->int)
                           ((int_mul:int->int->int) (p:int) (d:int)))
                           ==> (P:int->bool) (y:int))
                  ==> (P:int->bool)
                      ((int_mul:int->int->int) (p:int) (d:int)) [21]
              proof
                let d be int;
                assume (int_prime:int->bool) (p:int) [22];
                assume ~((int_abs:int->int)
                         ((int_mul:int->int->int) (p:int) (d:int)) =
                         (int_of_num:num->int)1) [23];
                assume ~((int_mul:int->int->int) (p:int) (d:int) =
                         (int_of_num:num->int)0) [24];
                assume !(y:int).
                           (int_lt:int->int->bool)
                           ((int_abs:int->int) (y:int))
                           ((int_abs:int->int)
                           ((int_mul:int->int->int) (p:int) (d:int)))
                           ==> (P:int->bool) (y:int) [25];
                (int_prime:int->bool) (p:int)
                ==> ~((int_abs:int->int)
                      ((int_mul:int->int->int) (p:int) (d:int)) =
                      (int_of_num:num->int)1)
                ==> ~((p:int) = (int_of_num:num->int)0) /\
                    ~((d:int) = (int_of_num:num->int)0)
                ==> ((int_prime:int->bool) (p:int) /\
                     ~((d:int) = (int_of_num:num->int)0) /\
                     (P:int->bool) (d:int)
                     ==> (P:int->bool)
                         ((int_mul:int->int->int) (p:int) (d:int)))
                ==> (P:int->bool)
                    ((int_mul:int->int->int) (p:int) (d:int)) [26]
                proof
                  assume (int_prime:int->bool) (p:int) [27];
                  assume ~((int_abs:int->int)
                           ((int_mul:int->int->int) (p:int) (d:int)) =
                           (int_of_num:num->int)1) [28];
                  assume ~((p:int) = (int_of_num:num->int)0) /\
                         ~((d:int) = (int_of_num:num->int)0) [29];
                  (int_lt:int->int->bool) ((int_abs:int->int) (d:int))
                  ((int_abs:int->int)
                  ((int_mul:int->int->int) (p:int) (d:int))) [30]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [INT_PRIME_FACTOR_LT; INT_ENTIRE]),6,5,4,29,28,27;
                  (P:int->bool) (d:int) [31]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),6,5,4,25,29,28,27,30;
                  (int_prime:int->bool) (p:int) /\
                  ~((d:int) = (int_of_num:num->int)0) /\
                  (P:int->bool) (d:int) [32]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,25,29,28,27,31;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),6,5,4,25,29,28,27,32;
                ((int_prime:int->bool) (p:int) /\
                 ~((d:int) = (int_of_num:num->int)0) /\
                 (P:int->bool) (d:int)
                 ==> (P:int->bool)
                     ((int_mul:int->int->int) (p:int) (d:int)))
                ==> (P:int->bool)
                    ((int_mul:int->int->int) (p:int) (d:int)) [33]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [INT_ENTIRE; DE_MORGAN_THM])),6,5,4,25,24,23,22,26;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPECL [parse_term "p:int"; parse_term "d:int"]))),6,5,4,3,25,24,23,22,33;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "d:int") SUBST_ALL_TAC)
     (GEN_REWRITE_RULE I [int_divides]))),6,5,4,3,9,13,17,20,19,21;
            (P:int->bool) (n:int) [34] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "p:int") STRIP_ASSUME_TAC)
     (MATCH_MP INT_PRIME_FACTOR))),6,5,4,3,9,13,17,18;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),6,5,4,3,9,13,17,34;
          (P:int->bool) (n:int) [35]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "abs n = &1")),6,5,4,3,9,13,14,16;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,9,13,35;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "n = &0")),6,5,4,3,9,10,12;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_TAC),6,5,4,3,8;
    (!(n:int).
         (int_le:int->int->bool) ((int_of_num:num->int)0)
         ((int_abs:int->int) (n:int))) /\
    (!(n:int).
         (!(y:int).
              (int_lt:int->int->bool) ((int_abs:int->int) (y:int))
              ((int_abs:int->int) (n:int))
              ==> (P:int->bool) (y:int))
         ==> (P:int->bool) (n:int)) [36]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [INT_ABS_POS]),6,5,4,3,7;
    ?(m:int->int).
        (!(n:int).
             (int_le:int->int->bool) ((int_of_num:num->int)0)
             ((m:int->int) (n:int))) /\
        (!(n:int).
             (!(y:int).
                  (int_lt:int->int->bool) ((m:int->int) (y:int))
                  ((m:int->int) (n:int))
                  ==> (P:int->bool) (y:int))
             ==> (P:int->bool) (n:int)) [37]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "abs")),6,5,4,3,36;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC WF_INT_MEASURE),6,5,4,3,37;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Infinitude.                                                               *)
(* ------------------------------------------------------------------------- *)

let INT_DIVIDES_FACT = Miz3_inline.prove
 (`!n x. &1 <= abs(x) /\ abs(x) <= &n ==> x divides &(FACT n)`,
  ("@binding:Library/integer.ml:983:4:INT_DIVIDES_FACT:0", {miz|!(n:num) (x:int).
    (int_le:int->int->bool) ((int_of_num:num->int)1)
    ((int_abs:int->int) (x:int)) /\
    (int_le:int->int->bool) ((int_abs:int->int) (x:int))
    ((int_of_num:num->int)(n:num))
    ==> (int_divides:int->int->bool) (x:int)
        ((int_of_num:num->int)((FACT:num->num) (n:num))) [1]
proof
  !(x:int).
      (int_le:int->int->bool) ((int_of_num:num->int)1)
      ((int_abs:int->int) (x:int)) /\
      (int_le:int->int->bool) ((int_abs:int->int) (x:int))
      ((int_of_num:num->int)0)
      ==> (int_divides:int->int->bool) (x:int)
          ((int_of_num:num->int)((FACT:num->num) 0)) [2]
    by INT_ARITH_TAC;
  !(n:num).
      (!(x:int).
           (int_le:int->int->bool) ((int_of_num:num->int)1)
           ((int_abs:int->int) (x:int)) /\
           (int_le:int->int->bool) ((int_abs:int->int) (x:int))
           ((int_of_num:num->int)(n:num))
           ==> (int_divides:int->int->bool) (x:int)
               ((int_of_num:num->int)((FACT:num->num) (n:num))))
      ==> (!(x:int).
               (int_le:int->int->bool) ((int_of_num:num->int)1)
               ((int_abs:int->int) (x:int)) /\
               (int_le:int->int->bool) ((int_abs:int->int) (x:int))
               ((int_of_num:num->int)((SUC:num->num) (n:num)))
               ==> (int_divides:int->int->bool) (x:int)
                   ((int_of_num:num->int)((FACT:num->num)
                                         ((SUC:num->num) (n:num))))) [3]
  proof
    let n be num;
    assume !(x:int).
               (int_le:int->int->bool) ((int_of_num:num->int)1)
               ((int_abs:int->int) (x:int)) /\
               (int_le:int->int->bool) ((int_abs:int->int) (x:int))
               ((int_of_num:num->int)(n:num))
               ==> (int_divides:int->int->bool) (x:int)
                   ((int_of_num:num->int)((FACT:num->num) (n:num))) [4];
    !(x:int).
        (int_abs:int->int) (x:int) =
        (int_of_num:num->int)((SUC:num->num) (n:num))
        ==> (int_le:int->int->bool) ((int_of_num:num->int)1)
            ((int_abs:int->int) (x:int))
        ==> (int_divides:int->int->bool) (x:int)
            ((int_mul:int->int->int)
             ((int_of_num:num->int)((SUC:num->num) (n:num)))
            ((int_of_num:num->int)((FACT:num->num) (n:num)))) [5]
    proof
      let x be int;
      assume (int_abs:int->int) (x:int) =
             (int_of_num:num->int)((SUC:num->num) (n:num)) [6];
      assume (int_le:int->int->bool) ((int_of_num:num->int)1)
             ((int_abs:int->int) (x:int)) [7];
      (int_divides:int->int->bool) (x:int)
      ((int_of_num:num->int)((SUC:num->num) (n:num))) [8]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [INT_DIVIDES_LABS; INT_DIVIDES_REFL]),4,7,6;
      (int_divides:int->int->bool) (x:int)
      ((int_mul:int->int->int)
       ((int_of_num:num->int)((SUC:num->num) (n:num)))
      ((int_of_num:num->int)((FACT:num->num) (n:num)))) [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC INT_DIVIDES_RMUL),4,7,6,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [INT_DIVIDES_LMUL]),4,7,6,9;
    !(x:int).
        (int_le:int->int->bool) ((int_abs:int->int) (x:int))
        ((int_of_num:num->int)(n:num))
        ==> (int_le:int->int->bool) ((int_of_num:num->int)1)
            ((int_abs:int->int) (x:int))
        ==> (int_divides:int->int->bool) (x:int)
            ((int_mul:int->int->int)
             ((int_of_num:num->int)((SUC:num->num) (n:num)))
            ((int_of_num:num->int)((FACT:num->num) (n:num)))) [10]
    proof
      let x be int;
      assume (int_le:int->int->bool) ((int_abs:int->int) (x:int))
             ((int_of_num:num->int)(n:num)) [11];
      assume (int_le:int->int->bool) ((int_of_num:num->int)1)
             ((int_abs:int->int) (x:int)) [12];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [INT_DIVIDES_LMUL]),4,12,11;
    !(x:int).
        (int_le:int->int->bool) ((int_of_num:num->int)1)
        ((int_abs:int->int) (x:int)) /\
        ((int_abs:int->int) (x:int) =
         (int_of_num:num->int)((SUC:num->num) (n:num)) \/
         (int_le:int->int->bool) ((int_abs:int->int) (x:int))
         ((int_of_num:num->int)(n:num)))
        ==> (int_divides:int->int->bool) (x:int)
            ((int_mul:int->int->int)
             ((int_of_num:num->int)((SUC:num->num) (n:num)))
            ((int_of_num:num->int)((FACT:num->num) (n:num)))) [13]
      by MIZ3_HOL_BRANCHES [""] 2 (REPEAT STRIP_TAC),4,5,10;
    !(x:int).
        (int_le:int->int->bool) ((int_of_num:num->int)1)
        ((int_abs:int->int) (x:int)) /\
        ((int_abs:int->int) (x:int) =
         (int_add:int->int->int) ((int_of_num:num->int)(n:num))
         ((int_of_num:num->int)1) \/
         (int_le:int->int->bool) ((int_abs:int->int) (x:int))
         ((int_of_num:num->int)(n:num)))
        ==> (int_divides:int->int->bool) (x:int)
            ((int_of_num:num->int)((SUC:num->num) (n:num) *
                                   (FACT:num->num) (n:num))) [14]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_OF_NUM_SUC; GSYM INT_OF_NUM_MUL]),4,13;
    !(x:int).
        (int_le:int->int->bool) ((int_of_num:num->int)1)
        ((int_abs:int->int) (x:int)) /\
        ((int_abs:int->int) (x:int) =
         (int_of_num:num->int)((SUC:num->num) (n:num)) \/
         (int_lt:int->int->bool) ((int_abs:int->int) (x:int))
         ((int_of_num:num->int)((SUC:num->num) (n:num))))
        ==> (int_divides:int->int->bool) (x:int)
            ((int_of_num:num->int)((SUC:num->num) (n:num) *
                                   (FACT:num->num) (n:num))) [15]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [GSYM INT_OF_NUM_SUC; INT_ARITH (parse_term "x < &m + &1 <=> x <= &m")]),4,14;
    !(x:int).
        (int_le:int->int->bool) ((int_of_num:num->int)1)
        ((int_abs:int->int) (x:int)) /\
        (int_le:int->int->bool) ((int_abs:int->int) (x:int))
        ((int_of_num:num->int)((SUC:num->num) (n:num)))
        ==> (int_divides:int->int->bool) (x:int)
            ((int_of_num:num->int)((FACT:num->num)
                                  ((SUC:num->num) (n:num)))) [16]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FACT; INT_ARITH (parse_term "x <= &n <=> x = &n \\/ x < &n")]),4,15;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),4,16;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let INT_EUCLID_BOUND = Miz3_inline.prove
 (`!n. ?p. int_prime(p) /\ &n < p /\ p <= &(FACT n) + &1`,
  ("@binding:Library/integer.ml:993:4:INT_EUCLID_BOUND:0", {miz|!(n:num).
    ?(p:int).
        (int_prime:int->bool) (p:int) /\
        (int_lt:int->int->bool) ((int_of_num:num->int)(n:num)) (p:int) /\
        (int_le:int->int->bool) (p:int)
        ((int_add:int->int->int)
         ((int_of_num:num->int)((FACT:num->num) (n:num)))
        ((int_of_num:num->int)1)) [1]
proof
  let n be num;
  !(p:int).
      (int_divides:int->int->bool) (p:int)
      ((int_add:int->int->int)
       ((int_of_num:num->int)((FACT:num->num) (n:num)))
      ((int_of_num:num->int)1))
      ==> (int_prime:int->bool) (p:int)
      ==> (?(p:int).
               (int_prime:int->bool) (p:int) /\
               (int_lt:int->int->bool) ((int_of_num:num->int)(n:num))
               (p:int) /\
               (int_le:int->int->bool) (p:int)
               ((int_add:int->int->int)
                ((int_of_num:num->int)((FACT:num->num) (n:num)))
               ((int_of_num:num->int)1))) [2]
  proof
    let p be int;
    assume (int_divides:int->int->bool) (p:int)
           ((int_add:int->int->int)
            ((int_of_num:num->int)((FACT:num->num) (n:num)))
           ((int_of_num:num->int)1)) [3];
    assume (int_prime:int->bool) (p:int) [4];
    (int_le:int->int->bool) ((int_abs:int->int) (p:int))
    ((int_of_num:num->int)(n:num))
    ==> (F:bool) [5]
    proof
      assume (int_le:int->int->bool) ((int_abs:int->int) (p:int))
             ((int_of_num:num->int)(n:num)) [6];
      (int_divides:int->int->bool) (p:int)
      ((int_of_num:num->int)((FACT:num->num) (n:num)))
      ==> (F:bool) [7]
      proof
        assume (int_divides:int->int->bool) (p:int)
               ((int_of_num:num->int)((FACT:num->num) (n:num))) [8];
        (int_prime:int->bool) (p:int)
        ==> (int_divides:int->int->bool) (p:int)
            ((int_add:int->int->int)
             ((int_of_num:num->int)((FACT:num->num) (n:num)))
            ((int_of_num:num->int)1))
        ==> (int_le:int->int->bool) ((int_abs:int->int) (p:int))
            ((int_of_num:num->int)(n:num))
        ==> (int_divides:int->int->bool) (p:int)
            ((int_of_num:num->int)((FACT:num->num) (n:num)))
        ==> (int_divides:int->int->bool) (p:int)
            ((int_of_num:num->int)1) [9] by INTEGER_TAC;
        (int_divides:int->int->bool) (p:int) ((int_of_num:num->int)1) [10]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),4,3,6,8,9;
        ~((p:int) = (int_of_num:num->int)1 \/
          (p:int) = (int_neg:int->int) ((int_of_num:num->int)1)) [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [INT_PRIME_NEG; INT_PRIME_1]),4,3,6,8;
        (int_divides:int->int->bool) (p:int) ((int_of_num:num->int)1)
        ==> (F:bool) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [INT_DIVIDES_ONE]),4,3,6,8,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "p divides &1") MP_TAC),4,3,6,8,10,12;
      ~(int_divides:int->int->bool) (p:int)
       ((int_of_num:num->int)((FACT:num->num) (n:num))) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),4,3,6,7;
      ((int_le:int->int->bool) ((int_of_num:num->int)1)
       ((int_abs:int->int) (p:int)) /\
       (int_le:int->int->bool) ((int_abs:int->int) (p:int))
       ((int_of_num:num->int)(n:num))
       ==> (int_divides:int->int->bool) (p:int)
           ((int_of_num:num->int)((FACT:num->num) (n:num))))
      ==> (F:bool) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [INT_PRIME_GE_2; INT_ARITH (parse_term "&2 <= p ==> &1 <= p")]),4,3,6,13;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (SPECL [parse_term "n:num"; parse_term "p:int"] INT_DIVIDES_FACT)),4,3,6,14;
    ~(int_le:int->int->bool) ((int_abs:int->int) (p:int))
     ((int_of_num:num->int)(n:num)) [15]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),4,3,5;
    (int_lt:int->int->bool) ((int_of_num:num->int)(n:num))
    ((int_abs:int->int) (p:int)) [16]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM INT_NOT_LE]),4,3,15;
    (int_le:int->int->bool) ((int_abs:int->int) (p:int))
    ((int_abs:int->int)
    ((int_add:int->int->int)
     ((int_of_num:num->int)((FACT:num->num) (n:num)))
    ((int_of_num:num->int)1))) \/
    (int_add:int->int->int)
    ((int_of_num:num->int)((FACT:num->num) (n:num)))
    ((int_of_num:num->int)1) =
    (int_of_num:num->int)0
    ==> (int_le:int->int->bool) ((int_abs:int->int) (p:int))
        ((int_add:int->int->int)
         ((int_of_num:num->int)((FACT:num->num) (n:num)))
        ((int_of_num:num->int)1)) [17]
      by MIZ3_HOL_CONTEXT [""; ""] (INT_ARITH_TAC),4,3;
    (int_le:int->int->bool) ((int_abs:int->int) (p:int))
    ((int_add:int->int->int)
     ((int_of_num:num->int)((FACT:num->num) (n:num)))
    ((int_of_num:num->int)1)) [18]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP INT_DIVIDES_LE))),4,3,17;
    (int_lt:int->int->bool) ((int_of_num:num->int)(n:num))
    ((int_abs:int->int) (p:int)) /\
    (int_le:int->int->bool) ((int_abs:int->int) (p:int))
    ((int_add:int->int->int)
     ((int_of_num:num->int)((FACT:num->num) (n:num)))
    ((int_of_num:num->int)1)) [19]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,16,18;
    (int_prime:int->bool) ((int_abs:int->int) (p:int)) /\
    (int_lt:int->int->bool) ((int_of_num:num->int)(n:num))
    ((int_abs:int->int) (p:int)) /\
    (int_le:int->int->bool) ((int_abs:int->int) (p:int))
    ((int_add:int->int->int)
     ((int_of_num:num->int)((FACT:num->num) (n:num)))
    ((int_of_num:num->int)1)) [20]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [INT_PRIME_ABS]),4,3,19;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "abs p")),4,3,20;
  (?(p:int).
       (int_prime:int->bool) (p:int) /\
       (int_divides:int->int->bool) (p:int)
       ((int_add:int->int->int)
        ((int_of_num:num->int)((FACT:num->num) (n:num)))
       ((int_of_num:num->int)1)))
  ==> (?(p:int).
           (int_prime:int->bool) (p:int) /\
           (int_lt:int->int->bool) ((int_of_num:num->int)(n:num))
           (p:int) /\
           (int_le:int->int->bool) (p:int)
           ((int_add:int->int->int)
            ((int_of_num:num->int)((FACT:num->num) (n:num)))
           ((int_of_num:num->int)1))) [21]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "p:int") STRIP_ASSUME_TAC)),2;
  (~((FACT:num->num) (n:num) + 1 = 1)
   ==> (?(p:int).
            (int_prime:int->bool) (p:int) /\
            (int_divides:int->int->bool) (p:int)
            ((int_of_num:num->int)((FACT:num->num) (n:num) + 1))))
  ==> (?(p:int).
           (int_prime:int->bool) (p:int) /\
           (int_lt:int->int->bool) ((int_of_num:num->int)(n:num))
           (p:int) /\
           (int_le:int->int->bool) (p:int)
           ((int_of_num:num->int)((FACT:num->num) (n:num) + 1))) [22]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EQ_ADD_RCANCEL_0; FACT_NZ; GSYM INT_OF_NUM_ADD]),21;
  (~((int_abs:int->int)
     ((int_add:int->int->int)
      ((int_of_num:num->int)((FACT:num->num) (n:num)))
     ((int_of_num:num->int)1)) =
     (int_of_num:num->int)1)
   ==> (?(p:int).
            (int_prime:int->bool) (p:int) /\
            (int_divides:int->int->bool) (p:int)
            ((int_add:int->int->int)
             ((int_of_num:num->int)((FACT:num->num) (n:num)))
            ((int_of_num:num->int)1))))
  ==> (?(p:int).
           (int_prime:int->bool) (p:int) /\
           (int_lt:int->int->bool) ((int_of_num:num->int)(n:num))
           (p:int) /\
           (int_le:int->int->bool) (p:int)
           ((int_add:int->int->int)
            ((int_of_num:num->int)((FACT:num->num) (n:num)))
           ((int_of_num:num->int)1))) [23]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_OF_NUM_ADD; INT_ABS_NUM; INT_OF_NUM_EQ]),22;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPEC (parse_term "&(FACT n) + &1") INT_PRIME_FACTOR)),23;
|miz}));;

let INT_EUCLID = Miz3_inline.prove
 (`!n. ?p. int_prime(p) /\ p > n`,
  ("@binding:Library/integer.ml:1012:4:INT_EUCLID:0", {miz|!(n:int).
    ?(p:int).
        (int_prime:int->bool) (p:int) /\
        (int_gt:int->int->bool) (p:int) (n:int) [1]
proof
  !(n:int).
      (?(n':num). (n:int) = (int_of_num:num->int)(n':num)) \/
      (?(n':num).
           (n:int) = (int_neg:int->int) ((int_of_num:num->int)(n':num)))
      ==> (?(p:int).
               (int_prime:int->bool) (p:int) /\
               (int_gt:int->int->bool) (p:int) (n:int)) [2]
  proof
    let n be int;
    !(m:num).
        (?(p:int).
             (int_prime:int->bool) (p:int) /\
             (int_lt:int->int->bool) ((int_of_num:num->int)(m:num))
             (p:int) /\
             (int_le:int->int->bool) (p:int)
             ((int_add:int->int->int)
              ((int_of_num:num->int)((FACT:num->num) (m:num)))
             ((int_of_num:num->int)1)))
        ==> (n:int) = (int_of_num:num->int)(m:num) \/
            (n:int) = (int_neg:int->int) ((int_of_num:num->int)(m:num))
        ==> (?(p:int).
                 (int_prime:int->bool) (p:int) /\
                 (int_lt:int->int->bool) (n:int) (p:int)) [3]
    proof
      let m be num;
      (n:int) = (int_of_num:num->int)(m:num) \/
      (n:int) = (int_neg:int->int) ((int_of_num:num->int)(m:num))
      ==> (?(p:int).
               (int_prime:int->bool) (p:int) /\
               (int_lt:int->int->bool) ((int_of_num:num->int)(m:num))
               (p:int) /\
               (int_le:int->int->bool) (p:int)
               ((int_add:int->int->int)
                ((int_of_num:num->int)((FACT:num->num) (m:num)))
               ((int_of_num:num->int)1)))
      ==> (?(p:int).
               (int_prime:int->bool) (p:int) /\
               (int_lt:int->int->bool) (n:int) (p:int)) [4]
      proof
        assume (n:int) = (int_of_num:num->int)(m:num) \/
               (n:int) =
               (int_neg:int->int) ((int_of_num:num->int)(m:num)) [5];
        !(p:int).
            (int_prime:int->bool) (p:int) /\
            (int_lt:int->int->bool) ((int_of_num:num->int)(m:num))
            (p:int) /\
            (int_le:int->int->bool) (p:int)
            ((int_add:int->int->int)
             ((int_of_num:num->int)((FACT:num->num) (m:num)))
            ((int_of_num:num->int)1))
            ==> (int_lt:int->int->bool) ((int_of_num:num->int)(m:num))
                (p:int) [6] by INT_ARITH_TAC;
        !(p:int).
            (int_prime:int->bool) (p:int) /\
            (int_lt:int->int->bool) ((int_of_num:num->int)(m:num))
            (p:int) /\
            (int_le:int->int->bool) (p:int)
            ((int_add:int->int->int)
             ((int_of_num:num->int)((FACT:num->num) (m:num)))
            ((int_of_num:num->int)1))
            ==> (int_lt:int->int->bool)
                ((int_neg:int->int) ((int_of_num:num->int)(m:num)))
                (p:int) [7] by INT_ARITH_TAC;
        !(p:int).
            (int_prime:int->bool) (p:int) /\
            (int_lt:int->int->bool) ((int_of_num:num->int)(m:num))
            (p:int) /\
            (int_le:int->int->bool) (p:int)
            ((int_add:int->int->int)
             ((int_of_num:num->int)((FACT:num->num) (m:num)))
            ((int_of_num:num->int)1))
            ==> (int_lt:int->int->bool) (n:int) (p:int) [8]
          by MIZ3_HOL_BRANCHES [""] 2 (FIRST_X_ASSUM (DISJ_CASES_THEN SUBST1_TAC)),5,6,7;
        !(p:int).
            (int_prime:int->bool) (p:int) /\
            (int_lt:int->int->bool) ((int_of_num:num->int)(m:num))
            (p:int) /\
            (int_le:int->int->bool) (p:int)
            ((int_add:int->int->int)
             ((int_of_num:num->int)((FACT:num->num) (m:num)))
            ((int_of_num:num->int)1))
            ==> (int_prime:int->bool) (p:int) /\
                (int_lt:int->int->bool) (n:int) (p:int) [9]
          by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC []),5,8;
      qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_EXISTS),5,9;
    qed
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (fun th -> then_ DISCH_TAC (MP_TAC th))),4;
    !(n':num).
        (?(p:int).
             (int_prime:int->bool) (p:int) /\
             (int_lt:int->int->bool) ((int_of_num:num->int)(n':num))
             (p:int) /\
             (int_le:int->int->bool) (p:int)
             ((int_add:int->int->int)
              ((int_of_num:num->int)((FACT:num->num) (n':num)))
             ((int_of_num:num->int)1)))
        ==> (n:int) = (int_of_num:num->int)(n':num) \/
            (n:int) =
            (int_neg:int->int) ((int_of_num:num->int)(n':num))
        ==> (?(p:int).
                 (int_prime:int->bool) (p:int) /\
                 (int_lt:int->int->bool) (n:int) (p:int)) [10]
      by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "m:num")),3;
    (!(n:num).
         ?(p:int).
             (int_prime:int->bool) (p:int) /\
             (int_lt:int->int->bool) ((int_of_num:num->int)(n:num))
             (p:int) /\
             (int_le:int->int->bool) (p:int)
             ((int_add:int->int->int)
              ((int_of_num:num->int)((FACT:num->num) (n:num)))
             ((int_of_num:num->int)1)))
    ==> (!(n':num).
             (n:int) = (int_of_num:num->int)(n':num) \/
             (n:int) =
             (int_neg:int->int) ((int_of_num:num->int)(n':num))
             ==> (?(p:int).
                      (int_prime:int->bool) (p:int) /\
                      (int_lt:int->int->bool) (n:int) (p:int))) [11]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MONO_FORALL),10;
    !(n':num).
        (n:int) = (int_of_num:num->int)(n':num) \/
        (n:int) = (int_neg:int->int) ((int_of_num:num->int)(n':num))
        ==> (?(p:int).
                 (int_prime:int->bool) (p:int) /\
                 (int_lt:int->int->bool) (n:int) (p:int)) [12]
      by MIZ3_HOL_BRANCHES [] 1 (MP_TAC INT_EUCLID_BOUND),11;
    (?(n':num). (n:int) = (int_of_num:num->int)(n':num)) \/
    (?(n':num).
         (n:int) = (int_neg:int->int) ((int_of_num:num->int)(n':num)))
    ==> (?(p:int).
             (int_prime:int->bool) (p:int) /\
             (int_lt:int->int->bool) (n:int) (p:int)) [13]
      by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [OR_EXISTS_THM; LEFT_IMP_EXISTS_THM]),12;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_GT]),13;
  (!(x:int).
       (?(n:num). (x:int) = (int_of_num:num->int)(n:num)) \/
       (?(n:num).
            (x:int) = (int_neg:int->int) ((int_of_num:num->int)(n:num))))
  ==> (!(n:int).
           ?(p:int).
               (int_prime:int->bool) (p:int) /\
               (int_gt:int->int->bool) (p:int) (n:int)) [14]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MONO_FORALL),2;
qed by MIZ3_HOL_BRANCHES [] 1 (MP_TAC INT_IMAGE),14;
|miz}));;

let INT_PRIMES_INFINITE = Miz3_inline.prove
 (`INFINITE {p | int_prime p}`,
  ("@binding:Library/integer.ml:1022:4:INT_PRIMES_INFINITE:0", {miz|(INFINITE:(int->bool)->bool) {(p:int) | (int_prime:int->bool) (p:int)} [1]
proof
  !(n:num).
      (?(p:int).
           (int_prime:int->bool) (p:int) /\
           (int_lt:int->int->bool) ((int_of_num:num->int)(n:num))
           (p:int) /\
           (int_le:int->int->bool) (p:int)
           ((int_add:int->int->int)
            ((int_of_num:num->int)((FACT:num->num) (n:num)))
           ((int_of_num:num->int)1)))
      ==> (?(i:int).
               (int_le:int->int->bool) ((int_of_num:num->int)0) (i:int) /\
               (int_prime:int->bool) (i:int) /\
               (int_lt:int->int->bool) ((int_of_num:num->int)(n:num))
               (i:int)) [2]
  proof
    let n be num;
    !(p:int).
        (int_prime:int->bool) (p:int) /\
        (int_lt:int->int->bool) ((int_of_num:num->int)(n:num)) (p:int) /\
        (int_le:int->int->bool) (p:int)
        ((int_add:int->int->int)
         ((int_of_num:num->int)((FACT:num->num) (n:num)))
        ((int_of_num:num->int)1))
        ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (p:int) /\
            (int_prime:int->bool) (p:int) /\
            (int_lt:int->int->bool) ((int_of_num:num->int)(n:num))
            (p:int) [3]
    proof
      let p be int;
      (int_prime:int->bool) (p:int) /\
      (int_lt:int->int->bool) ((int_of_num:num->int)(n:num)) (p:int) /\
      (int_le:int->int->bool) (p:int)
      ((int_add:int->int->int)
       ((int_of_num:num->int)((FACT:num->num) (n:num)))
      ((int_of_num:num->int)1))
      ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (p:int) [4]
        by INT_ARITH_TAC;
    qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC []),4;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MONO_EXISTS),3;
  (!(n:num).
       ?(p:int).
           (int_prime:int->bool) (p:int) /\
           (int_lt:int->int->bool) ((int_of_num:num->int)(n:num))
           (p:int) /\
           (int_le:int->int->bool) (p:int)
           ((int_add:int->int->int)
            ((int_of_num:num->int)((FACT:num->num) (n:num)))
           ((int_of_num:num->int)1)))
  ==> (!(a:num).
           ?(i:int).
               (int_le:int->int->bool) ((int_of_num:num->int)0) (i:int) /\
               (int_prime:int->bool) (i:int) /\
               (int_lt:int->int->bool) ((int_of_num:num->int)(a:num))
               (i:int)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MONO_FORALL),2;
  !(a:num).
      ?(i:int).
          (int_le:int->int->bool) ((int_of_num:num->int)0) (i:int) /\
          (int_prime:int->bool) (i:int) /\
          (int_lt:int->int->bool) ((int_of_num:num->int)(a:num))
          (i:int) [6]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC INT_EUCLID_BOUND),5;
  !(a:num).
      ?(x:num).
          (int_prime:int->bool) ((int_of_num:num->int)(x:num)) /\
          (a:num) < (x:num) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM INT_OF_NUM_LT; INT_EXISTS_POS]),6;
  ~(?(a:num).
        !(x:num).
            (int_prime:int->bool) ((int_of_num:num->int)(x:num))
            ==> (x:num) <= (a:num)) [8]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_EXISTS_THM; NOT_FORALL_THM; NOT_IMP; NOT_LE]),7;
  ~(FINITE:(num->bool)->bool)
   {(n:num) | (int_prime:int->bool) ((int_of_num:num->int)(n:num))} [9]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [num_FINITE; IN_ELIM_THM]),8;
  (INFINITE:(num->bool)->bool)
  {(n:num) | (int_prime:int->bool) ((int_of_num:num->int)(n:num))} [10]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INFINITE; CONTRAPOS_THM]),9;
  ((((==>) :bool->bool->bool)
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        (((!) :(num->bool)->bool)
         (\(x :num).
          (((!) :(num->bool)->bool)
           (\(y :num).
            ((((==>) :bool->bool->bool)
              ((((=) :int->int->bool)
                ((int_of_num :num->int) (x :num)))
               ((int_of_num :num->int) (y :num))))
             ((((=) :num->num->bool) (x :num)) (y :num))))))))
       ((FINITE :(int->bool)->bool)
        ((GSPEC :(int->bool)->int->bool)
         (\(v :int).
          (((?) :(int->bool)->bool)
           (\(p :int).
            ((((SETSPEC :int->bool->int->bool) (v :int))
              ((int_prime :int->bool) (p :int))) (p :int)))))))))
     ((FINITE :(num->bool)->bool)
      ((GSPEC :(num->bool)->num->bool)
       (\(v :num).
        (((?) :(num->bool)->bool)
         (\(x :num).
          ((((SETSPEC :num->bool->num->bool) (v :num))
            ((((IN) :int->(int->bool)->bool)
              ((int_of_num :num->int) (x :num)))
             ((GSPEC :(int->bool)->int->bool)
              (\(v :int).
               (((?) :(int->bool)->bool)
                (\(p :int).
                 ((((SETSPEC :int->bool->int->bool) (v :int))
                   ((int_prime :int->bool) (p :int))) (p :int))))))))
           (x :num)))))))))
   ((((==>) :bool->bool->bool)
     ((FINITE :(int->bool)->bool)
      ((GSPEC :(int->bool)->int->bool)
       (\(v :int).
        (((?) :(int->bool)->bool)
         (\(p :int).
          ((((SETSPEC :int->bool->int->bool) (v :int))
            ((int_prime :int->bool) (p :int))) (p :int))))))))
    ((FINITE :(num->bool)->bool)
     ((GSPEC :(num->bool)->num->bool)
      (\(v :num).
       (((?) :(num->bool)->bool)
        (\(n :num).
         ((((SETSPEC :num->bool->num->bool) (v :num))
           ((int_prime :int->bool) ((int_of_num :num->int) (n :num))))
          (n :num))))))))) [11]
    by REWRITE_TAC [INT_OF_NUM_EQ; IN_ELIM_THM];
  (FINITE:(int->bool)->bool) {(p:int) | (int_prime:int->bool) (p:int)}
  ==> (FINITE:(num->bool)->bool)
      {(n:num) | (int_prime:int->bool) ((int_of_num:num->int)(n:num))} [12]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC
  (ISPECL [parse_term "&"; parse_term "{p | int_prime p}"] FINITE_IMAGE_INJ)),11;
  (INFINITE:(num->bool)->bool)
  {(n:num) | (int_prime:int->bool) ((int_of_num:num->int)(n:num))}
  ==> (INFINITE:(int->bool)->bool)
      {(p:int) | (int_prime:int->bool) (p:int)} [13]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INFINITE; CONTRAPOS_THM]),12;
qed
  by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN (parse_term "INFINITE {n | int_prime(&n)}") MP_TAC),10,13;
|miz}));;

let INT_COPRIME_PRIME = Miz3_inline.prove
 (`!p a b. coprime(a,b) ==> ~(int_prime(p) /\ p divides a /\ p divides b)`,
  ("@binding:Library/integer.ml:1036:4:INT_COPRIME_PRIME:0", {miz|!(p:int) (a:int) (b:int).
    (int_coprime:int#int->bool) ((a:int),(b:int))
    ==> ~((int_prime:int->bool) (p:int) /\
          (int_divides:int->int->bool) (p:int) (a:int) /\
          (int_divides:int->int->bool) (p:int) (b:int)) [1]
proof
  !(p:int) (a:int) (b:int).
      (!(d:int).
           (int_divides:int->int->bool) (d:int) (a:int) /\
           (int_divides:int->int->bool) (d:int) (b:int)
           ==> (int_divides:int->int->bool) (d:int)
               ((int_of_num:num->int)1))
      ==> ~((int_prime:int->bool) (p:int) /\
            (int_divides:int->int->bool) (p:int) (a:int) /\
            (int_divides:int->int->bool) (p:int) (b:int)) [2]
    by MESON_TAC [INT_DIVIDES_ONE; INT_PRIME_NEG; INT_PRIME_1];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_COPRIME]),2;
|miz}));;

let INT_COPRIME_PRIME_EQ = Miz3_inline.prove
 (`!a b. coprime(a,b) <=> !p. ~(int_prime(p) /\ p divides a /\ p divides b)`,
  ("@binding:Library/integer.ml:1041:4:INT_COPRIME_PRIME_EQ:0", {miz|!(a:int) (b:int).
    (int_coprime:int#int->bool) ((a:int),(b:int)) =
    (!(p:int).
         ~((int_prime:int->bool) (p:int) /\
           (int_divides:int->int->bool) (p:int) (a:int) /\
           (int_divides:int->int->bool) (p:int) (b:int))) [1]
proof
  let a b be int;
  (int_coprime:int#int->bool) ((a:int),(b:int))
  ==> (!(p:int).
           ~((int_prime:int->bool) (p:int) /\
             (int_divides:int->int->bool) (p:int) (a:int) /\
             (int_divides:int->int->bool) (p:int) (b:int))) [2]
    by MESON_TAC [INT_COPRIME_PRIME];
  !(d:int).
      ~((int_abs:int->int) (d:int) = (int_of_num:num->int)1)
      ==> (int_divides:int->int->bool) (d:int) (b:int)
      ==> (int_divides:int->int->bool) (d:int) (a:int)
      ==> (?(p:int).
               (int_prime:int->bool) (p:int) /\
               (int_divides:int->int->bool) (p:int) (a:int) /\
               (int_divides:int->int->bool) (p:int) (b:int)) [3]
  proof
    let d be int;
    assume ~((int_abs:int->int) (d:int) = (int_of_num:num->int)1) [4];
    assume (int_divides:int->int->bool) (d:int) (b:int) [5];
    assume (int_divides:int->int->bool) (d:int) (a:int) [6];
    !(p:int).
        (int_prime:int->bool) (p:int) /\
        (int_divides:int->int->bool) (p:int) (d:int)
        ==> (?(p:int).
                 (int_prime:int->bool) (p:int) /\
                 (int_divides:int->int->bool) (p:int) (a:int) /\
                 (int_divides:int->int->bool) (p:int) (b:int)) [7]
    proof
      let p be int;
      assume (int_prime:int->bool) (p:int) /\
             (int_divides:int->int->bool) (p:int) (d:int) [8];
      (int_prime:int->bool) (p:int) /\
      (int_divides:int->int->bool) (p:int) (a:int) /\
      (int_divides:int->int->bool) (p:int) (b:int) [9]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [INT_DIVIDES_TRANS]),6,5,4,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p:int")),6,5,4,8,9;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM
  ((o) (X_CHOOSE_TAC (parse_term "p:int")) (MATCH_MP INT_PRIME_FACTOR))),6,5,4,7;
  (?(d:int).
       ((int_divides:int->int->bool) (d:int) (a:int) /\
        (int_divides:int->int->bool) (d:int) (b:int)) /\
       ~((int_abs:int->int) (d:int) = (int_of_num:num->int)1))
  ==> (?(p:int).
           (int_prime:int->bool) (p:int) /\
           (int_divides:int->int->bool) (p:int) (a:int) /\
           (int_divides:int->int->bool) (p:int) (b:int)) [10]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:int") STRIP_ASSUME_TAC)),3;
  (?(d:int).
       ~((int_divides:int->int->bool) (d:int) (a:int) /\
         (int_divides:int->int->bool) (d:int) (b:int)
         ==> (int_abs:int->int) (d:int) = (int_of_num:num->int)1))
  ==> (?(p:int).
           ~ ~((int_prime:int->bool) (p:int) /\
               (int_divides:int->int->bool) (p:int) (a:int) /\
               (int_divides:int->int->bool) (p:int) (b:int))) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_IMP]),10;
  ~(!(d:int).
        (int_divides:int->int->bool) (d:int) (a:int) /\
        (int_divides:int->int->bool) (d:int) (b:int)
        ==> (int_abs:int->int) (d:int) = (int_of_num:num->int)1)
  ==> ~(!(p:int).
            ~((int_prime:int->bool) (p:int) /\
              (int_divides:int->int->bool) (p:int) (a:int) /\
              (int_divides:int->int->bool) (p:int) (b:int))) [12]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [NOT_FORALL_THM]),11;
  ~(int_coprime:int#int->bool) ((a:int),(b:int))
  ==> ~(!(p:int).
            ~((int_prime:int->bool) (p:int) /\
              (int_divides:int->int->bool) (p:int) (a:int) /\
              (int_divides:int->int->bool) (p:int) (b:int))) [13]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_COPRIME; INT_DIVIDES_ONE_ABS]),12;
  (!(p:int).
       ~((int_prime:int->bool) (p:int) /\
         (int_divides:int->int->bool) (p:int) (a:int) /\
         (int_divides:int->int->bool) (p:int) (b:int)))
  ==> (int_coprime:int#int->bool) ((a:int),(b:int)) [14]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM]),13;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,14;
|miz}));;

let INT_PRIME_COPRIME = Miz3_inline.prove
 (`!x p. int_prime(p) ==> p divides x \/ coprime(p,x)`,
  ("@binding:Library/integer.ml:1051:4:INT_PRIME_COPRIME:0", {miz|!(x:int) (p:int).
    (int_prime:int->bool) (p:int)
    ==> (int_divides:int->int->bool) (p:int) (x:int) \/
        (int_coprime:int#int->bool) ((p:int),(x:int)) [1]
proof
  !(p:int) (x:int).
      (int_prime:int->bool) (p:int)
      ==> (int_divides:int->int->bool) (p:int) (x:int) \/
          (int_coprime:int#int->bool) ((p:int),(x:int)) [2]
  proof
    let p x be int;
    assume (int_prime:int->bool) (p:int) [3];
    !(d:int).
        ~((int_abs:int->int) (d:int) = (int_of_num:num->int)1)
        ==> (int_divides:int->int->bool) (d:int) (x:int)
        ==> (int_divides:int->int->bool) (d:int) (p:int)
        ==> (int_divides:int->int->bool) (p:int) (x:int) [4]
    proof
      let d be int;
      assume ~((int_abs:int->int) (d:int) = (int_of_num:num->int)1) [5];
      assume (int_divides:int->int->bool) (d:int) (x:int) [6];
      assume (int_divides:int->int->bool) (d:int) (p:int) [7];
      (int_abs:int->int) (d:int) = (int_abs:int->int) (p:int)
      ==> (int_divides:int->int->bool) (p:int) (x:int) [8]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [INT_DIVIDES_TRANS; INT_DIVIDES_LABS; INT_DIVIDES_RABS]),7,6,5;
      ((int_divides:int->int->bool) (d:int) (p:int)
       ==> (int_abs:int->int) (d:int) = (int_of_num:num->int)1 \/
           (int_abs:int->int) (d:int) = (int_abs:int->int) (p:int))
      ==> (int_divides:int->int->bool) (p:int) (x:int) [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,8;
      (int_gt:int->int->bool) ((int_abs:int->int) (p:int))
      ((int_of_num:num->int)1) /\
      (!(x:int).
           (int_divides:int->int->bool) (x:int) (p:int)
           ==> (int_abs:int->int) (x:int) = (int_of_num:num->int)1 \/
               (int_abs:int->int) (x:int) = (int_abs:int->int) (p:int))
      ==> (int_divides:int->int->bool) (p:int) (x:int) [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) ((o) MP_TAC (SPEC (parse_term "d:int"))) CONJUNCT2)),7,6,5,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [int_prime]))),3,7,6,5,10;
    (?(d:int).
         ((int_divides:int->int->bool) (d:int) (p:int) /\
          (int_divides:int->int->bool) (d:int) (x:int)) /\
         ~((int_abs:int->int) (d:int) = (int_of_num:num->int)1))
    ==> (int_divides:int->int->bool) (p:int) (x:int) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:int") STRIP_ASSUME_TAC)),3,4;
    ~(!(d:int).
          (int_divides:int->int->bool) (d:int) (p:int) /\
          (int_divides:int->int->bool) (d:int) (x:int)
          ==> (int_divides:int->int->bool) (d:int)
              ((int_of_num:num->int)1))
    ==> (int_divides:int->int->bool) (p:int) (x:int) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NOT_FORALL_THM; NOT_IMP; INT_DIVIDES_ONE_ABS]),3,11;
    (int_divides:int->int->bool) (p:int) (x:int) \/
    (!(d:int).
         (int_divides:int->int->bool) (d:int) (p:int) /\
         (int_divides:int->int->bool) (d:int) (x:int)
         ==> (int_divides:int->int->bool) (d:int)
             ((int_of_num:num->int)1)) [13]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (TAUT (parse_term "(~b ==> a) ==> a \\/ b"))),3,12;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_COPRIME]),3,13;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let INT_PRIME_COPRIME_EQ = Miz3_inline.prove
 (`!p n. int_prime p ==> (coprime(p,n) <=> ~(p divides n))`,
  ("@binding:Library/integer.ml:1061:4:INT_PRIME_COPRIME_EQ:0", {miz|!(p:int) (n:int).
    (int_prime:int->bool) (p:int)
    ==> (int_coprime:int#int->bool) ((p:int),(n:int)) =
        ~(int_divides:int->int->bool) (p:int) (n:int) [1]
proof
  let p n be int;
  assume (int_prime:int->bool) (p:int) [2];
  ~((!(d:int).
         (int_divides:int->int->bool) (d:int) (p:int) /\
         (int_divides:int->int->bool) (d:int) (n:int)
         ==> (int_abs:int->int) (d:int) = (int_of_num:num->int)1) /\
    (int_divides:int->int->bool) (p:int) (n:int)) [3]
    by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [INT_DIVIDES_REFL; INT_PRIME_1; INT_PRIME_ABS]),2;
  ((int_divides:int->int->bool) (p:int) (n:int) \/
   (int_coprime:int#int->bool) ((p:int),(n:int))) /\
  ~((int_coprime:int#int->bool) ((p:int),(n:int)) /\
    (int_divides:int->int->bool) (p:int) (n:int)) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [INT_PRIME_COPRIME; INT_COPRIME; INT_DIVIDES_ONE_ABS]),2,3;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (TAUT (parse_term "(b \\/ a) /\\ ~(a /\\ b) ==> (a <=> ~b)"))),2,4;
|miz}));;

let INT_COPRIME_PRIMEPOW = Miz3_inline.prove
 (`!p k m. int_prime p /\ ~(k = 0)
           ==> (coprime(m,p pow k) <=> ~(p divides m))`,
  ("@binding:Library/integer.ml:1068:4:INT_COPRIME_PRIMEPOW:0", {miz|!(p:int) (k:num) (m:int).
    (int_prime:int->bool) (p:int) /\ ~((k:num) = 0)
    ==> (int_coprime:int#int->bool)
        ((m:int),(int_pow:int->num->int) (p:int) (k:num)) =
        ~(int_divides:int->int->bool) (p:int) (m:int) [1]
proof
  !(p:int) (k:num) (m:int).
      (int_prime:int->bool) (p:int) /\ ~((k:num) = 0)
      ==> (int_coprime:int#int->bool) ((p:int),(m:int)) =
          ~(int_divides:int->int->bool) (p:int) (m:int) [2]
    by SIMP_TAC [INT_PRIME_COPRIME_EQ];
  !(p:int) (k:num) (m:int).
      (int_prime:int->bool) (p:int) /\ ~((k:num) = 0)
      ==> (int_coprime:int#int->bool) ((m:int),(p:int)) =
          ~(int_divides:int->int->bool) (p:int) (m:int) [3]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [INT_COPRIME_SYM]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [INT_COPRIME_RPOW]),3;
|miz}));;

let INT_COPRIME_BEZOUT = Miz3_inline.prove
 (`!a b. coprime(a,b) <=> ?x y. a * x + b * y = &1`,
  ("@binding:Library/integer.ml:1074:4:INT_COPRIME_BEZOUT:0", {miz|!(a:int) (b:int).
    (int_coprime:int#int->bool) ((a:int),(b:int)) =
    (?(x:int) (y:int).
         (int_add:int->int->int)
         ((int_mul:int->int->int) (a:int) (x:int))
         ((int_mul:int->int->int) (b:int) (y:int)) =
         (int_of_num:num->int)1) [1] by INTEGER_TAC;
|miz}));;

let INT_COPRIME_BEZOUT_ALT = Miz3_inline.prove
 (`!a b. coprime(a,b) ==> ?x y. a * x = b * y + &1`,
  ("@binding:Library/integer.ml:1078:4:INT_COPRIME_BEZOUT_ALT:0", {miz|!(a:int) (b:int).
    (int_coprime:int#int->bool) ((a:int),(b:int))
    ==> (?(x:int) (y:int).
             (int_mul:int->int->int) (a:int) (x:int) =
             (int_add:int->int->int)
             ((int_mul:int->int->int) (b:int) (y:int))
             ((int_of_num:num->int)1)) [1] by INTEGER_TAC;
|miz}));;

let INT_BEZOUT_PRIME = Miz3_inline.prove
 (`!a p. int_prime p /\ ~(p divides a) ==> ?x y. a * x = p * y + &1`,
  ("@binding:Library/integer.ml:1082:4:INT_BEZOUT_PRIME:0", {miz|!(a:int) (p:int).
    (int_prime:int->bool) (p:int) /\
    ~(int_divides:int->int->bool) (p:int) (a:int)
    ==> (?(x:int) (y:int).
             (int_mul:int->int->int) (a:int) (x:int) =
             (int_add:int->int->int)
             ((int_mul:int->int->int) (p:int) (y:int))
             ((int_of_num:num->int)1)) [1] by MESON_TAC [INT_COPRIME_BEZOUT_ALT; INT_COPRIME_SYM; INT_PRIME_COPRIME_EQ];
|miz}));;

let INT_PRIME_DIVPROD = Miz3_inline.prove
 (`!p a b. int_prime(p) /\ p divides (a * b) ==> p divides a \/ p divides b`,
  ("@binding:Library/integer.ml:1086:4:INT_PRIME_DIVPROD:0", {miz|!(p:int) (a:int) (b:int).
    (int_prime:int->bool) (p:int) /\
    (int_divides:int->int->bool) (p:int)
    ((int_mul:int->int->int) (a:int) (b:int))
    ==> (int_divides:int->int->bool) (p:int) (a:int) \/
        (int_divides:int->int->bool) (p:int) (b:int) [1]
proof
  !(p:int) (a:int) (b:int).
      (int_prime:int->bool) (p:int)
      ==> (int_coprime:int#int->bool) ((p:int),(a:int)) /\
          (int_coprime:int#int->bool) ((p:int),(b:int))
      ==> (int_coprime:int#int->bool)
          ((p:int),(int_mul:int->int->int) (a:int) (b:int)) [2]
    by INTEGER_TAC;
  !(p:int) (a:int) (b:int).
      (int_prime:int->bool) (p:int)
      ==> ~(int_divides:int->int->bool) (p:int) (a:int) /\
          ~(int_divides:int->int->bool) (p:int) (b:int)
      ==> ~(int_divides:int->int->bool) (p:int)
           ((int_mul:int->int->int) (a:int) (b:int)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [GSYM INT_PRIME_COPRIME_EQ]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC
  [TAUT (parse_term "a /\\ b ==> c \\/ d <=> a ==> (~c /\\ ~d ==> ~b)")]),3;
|miz}));;

let INT_PRIME_DIVPROD_EQ = Miz3_inline.prove
 (`!p a b. int_prime(p)
           ==> (p divides (a * b) <=> p divides a \/ p divides b)`,
  ("@binding:Library/integer.ml:1091:4:INT_PRIME_DIVPROD_EQ:0", {miz|!(p:int) (a:int) (b:int).
    (int_prime:int->bool) (p:int)
    ==> (int_divides:int->int->bool) (p:int)
        ((int_mul:int->int->int) (a:int) (b:int)) =
        ((int_divides:int->int->bool) (p:int) (a:int) \/
         (int_divides:int->int->bool) (p:int) (b:int)) [1] by MESON_TAC [INT_PRIME_DIVPROD; INT_DIVIDES_LMUL; INT_DIVIDES_RMUL];
|miz}));;

let INT_PRIME_DIVPOW = Miz3_inline.prove
 (`!n p x. int_prime(p) /\ p divides (x pow n) ==> p divides x`,
  ("@binding:Library/integer.ml:1096:4:INT_PRIME_DIVPOW:0", {miz|!(n:num) (p:int) (x:int).
    (int_prime:int->bool) (p:int) /\
    (int_divides:int->int->bool) (p:int)
    ((int_pow:int->num->int) (x:int) (n:num))
    ==> (int_divides:int->int->bool) (p:int) (x:int) [1]
proof
  let n be num;
  let p x be int;
  (int_prime:int->bool) (p:int)
  ==> (int_divides:int->int->bool) (p:int)
      ((int_pow:int->num->int) (x:int) (n:num))
  ==> (int_divides:int->int->bool) (p:int) (x:int) [2]
  proof
    assume (int_prime:int->bool) (p:int) [3];
    ~(int_divides:int->int->bool) (p:int) (x:int)
    ==> ~(int_divides:int->int->bool) (p:int)
         ((int_pow:int->num->int) (x:int) (n:num)) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [GSYM INT_PRIME_COPRIME_EQ; INT_COPRIME_POW]),3;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM]),3,4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),2;
|miz}));;

let INT_PRIME_DIVPOW_N = Miz3_inline.prove
 (`!n p x. int_prime p /\ p divides (x pow n) ==> (p pow n) divides (x pow n)`,
  ("@binding:Library/integer.ml:1102:4:INT_PRIME_DIVPOW_N:0", {miz|!(n:num) (p:int) (x:int).
    (int_prime:int->bool) (p:int) /\
    (int_divides:int->int->bool) (p:int)
    ((int_pow:int->num->int) (x:int) (n:num))
    ==> (int_divides:int->int->bool)
        ((int_pow:int->num->int) (p:int) (n:num))
        ((int_pow:int->num->int) (x:int) (n:num)) [1] by MESON_TAC [INT_PRIME_DIVPOW; INT_DIVIDES_POW];
|miz}));;

let INT_COPRIME_SOS = Miz3_inline.prove
 (`!x y. coprime(x,y) ==> coprime(x * y,x pow 2 + y pow 2)`,
  ("@binding:Library/integer.ml:1106:4:INT_COPRIME_SOS:0", {miz|!(x:int) (y:int).
    (int_coprime:int#int->bool) ((x:int),(y:int))
    ==> (int_coprime:int#int->bool)
        ((int_mul:int->int->int) (x:int) (y:int),
         (int_add:int->int->int) ((int_pow:int->num->int) (x:int) 2)
         ((int_pow:int->num->int) (y:int) 2)) [1] by INTEGER_TAC;
|miz}));;

let INT_PRIME_IMP_NZ = Miz3_inline.prove
 (`!p. int_prime p ==> ~(p = &0)`,
  ("@binding:Library/integer.ml:1110:4:INT_PRIME_IMP_NZ:0", {miz|!(p:int).
    (int_prime:int->bool) (p:int)
    ==> ~((p:int) = (int_of_num:num->int)0) [1]
proof
  let p be int;
  (int_le:int->int->bool) ((int_of_num:num->int)2)
  ((int_abs:int->int) (p:int))
  ==> ~((p:int) = (int_of_num:num->int)0) [2] by INT_ARITH_TAC;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP INT_PRIME_GE_2))),2;
|miz}));;

let INT_DISTINCT_PRIME_COPRIME = Miz3_inline.prove
 (`!p q. int_prime p /\ int_prime q /\ ~(abs p = abs q) ==> coprime(p,q)`,
  ("@binding:Library/integer.ml:1115:4:INT_DISTINCT_PRIME_COPRIME:0", {miz|!(p:int) (q:int).
    (int_prime:int->bool) (p:int) /\
    (int_prime:int->bool) (q:int) /\
    ~((int_abs:int->int) (p:int) = (int_abs:int->int) (q:int))
    ==> (int_coprime:int#int->bool) ((p:int),(q:int)) [1]
proof
  !(p:int) (q:int).
      (int_prime:int->bool) (p:int) /\
      (int_prime:int->bool) (q:int) /\
      ~((int_divides:int->int->bool) (p:int) (q:int) /\
        (int_divides:int->int->bool) (q:int) (p:int))
      ==> (int_coprime:int#int->bool) ((p:int),(q:int)) [2]
    by MESON_TAC [INT_COPRIME_SYM; INT_PRIME_COPRIME_EQ];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM INT_DIVIDES_ANTISYM_ABS]),2;
|miz}));;

let INT_PRIME_COPRIME_LT = Miz3_inline.prove
 (`!x p. int_prime p /\ &0 < abs x /\ abs x < abs p ==> coprime(x,p)`,
  ("@binding:Library/integer.ml:1120:4:INT_PRIME_COPRIME_LT:0", {miz|!(x:int) (p:int).
    (int_prime:int->bool) (p:int) /\
    (int_lt:int->int->bool) ((int_of_num:num->int)0)
    ((int_abs:int->int) (x:int)) /\
    (int_lt:int->int->bool) ((int_abs:int->int) (x:int))
    ((int_abs:int->int) (p:int))
    ==> (int_coprime:int#int->bool) ((x:int),(p:int)) [1]
proof
  !(p:int) (x:int).
      (int_prime:int->bool) (p:int) /\
      (int_lt:int->int->bool) ((int_of_num:num->int)0)
      ((int_abs:int->int) (x:int)) /\
      (int_lt:int->int->bool) ((int_abs:int->int) (x:int))
      ((int_abs:int->int) (p:int))
      ==> ~(int_divides:int->int->bool) (p:int) (x:int) [2]
  proof
    let p x be int;
    (int_lt:int->int->bool) ((int_abs:int->int) (x:int))
    ((int_abs:int->int) (p:int))
    ==> (int_lt:int->int->bool) ((int_of_num:num->int)0)
        ((int_abs:int->int) (x:int))
    ==> (int_prime:int->bool) (p:int)
    ==> ~(int_divides:int->int->bool) (p:int) (x:int) [3]
    proof
      assume (int_lt:int->int->bool) ((int_abs:int->int) (x:int))
             ((int_abs:int->int) (p:int)) [4];
      assume (int_lt:int->int->bool) ((int_of_num:num->int)0)
             ((int_abs:int->int) (x:int)) [5];
      assume (int_prime:int->bool) (p:int) [6];
      (int_le:int->int->bool) ((int_abs:int->int) (p:int))
      ((int_abs:int->int) (x:int)) \/
      (x:int) = (int_of_num:num->int)0
      ==> (F:bool) [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_INT_ARITH_TAC),6,5,4;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP INT_DIVIDES_LE))),6,5,4,7;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  !(x:int) (p:int).
      (int_prime:int->bool) (p:int) /\
      (int_lt:int->int->bool) ((int_of_num:num->int)0)
      ((int_abs:int->int) (x:int)) /\
      (int_lt:int->int->bool) ((int_abs:int->int) (x:int))
      ((int_abs:int->int) (p:int))
      ==> ~(int_divides:int->int->bool) (p:int) (x:int) [8]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
  !(x:int) (p:int).
      (int_prime:int->bool) (p:int) /\
      (int_lt:int->int->bool) ((int_of_num:num->int)0)
      ((int_abs:int->int) (x:int)) /\
      (int_lt:int->int->bool) ((int_abs:int->int) (x:int))
      ((int_abs:int->int) (p:int))
      ==> (int_coprime:int#int->bool) ((p:int),(x:int)) [9]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [INT_PRIME_COPRIME_EQ]),8;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [INT_COPRIME_SYM]),9;
|miz}));;

let INT_DIVIDES_PRIME_PRIME = Miz3_inline.prove
 (`!p q. int_prime p /\ int_prime q  ==> (p divides q <=> abs p = abs q)`,
  ("@binding:Library/integer.ml:1126:4:INT_DIVIDES_PRIME_PRIME:0", {miz|!(p:int) (q:int).
    (int_prime:int->bool) (p:int) /\ (int_prime:int->bool) (q:int)
    ==> (int_divides:int->int->bool) (p:int) (q:int) =
        (int_abs:int->int) (p:int) =
        (int_abs:int->int) (q:int) [1]
proof
  !(p:int) (q:int).
      (int_prime:int->bool) (q:int)
      ==> (int_prime:int->bool) (p:int)
      ==> (int_divides:int->int->bool) (p:int) (q:int) =
          (int_abs:int->int) (p:int) =
          (int_abs:int->int) (q:int) [2]
  proof
    let p q be int;
    assume (int_prime:int->bool) (q:int) [3];
    assume (int_prime:int->bool) (p:int) [4];
    ~((int_abs:int->int) (p:int) = (int_abs:int->int) (q:int))
    ==> ~(int_divides:int->int->bool) (p:int) (q:int) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [GSYM INT_PRIME_COPRIME_EQ; INT_DISTINCT_PRIME_COPRIME]),4,3;
    (int_divides:int->int->bool) (p:int) (q:int)
    ==> (int_abs:int->int) (p:int) = (int_abs:int->int) (q:int) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM]),4,3,5;
    (int_abs:int->int) (p:int) = (int_abs:int->int) (q:int)
    ==> (int_divides:int->int->bool) (p:int) (q:int) [7]
      by MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC [GSYM INT_DIVIDES_ANTISYM_ABS]),4,3;
  qed by MIZ3_HOL_BRANCHES [""; ""] 2 (EQ_TAC),4,3,6,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let INT_COPRIME_POW_DIVPROD = Miz3_inline.prove
 (`!d a b. (d pow n) divides (a * b) /\ coprime(d,a) ==> (d pow n) divides b`,
  ("@binding:Library/integer.ml:1133:4:INT_COPRIME_POW_DIVPROD:0", {miz|parameter n be num;
!(d:int) (a:int) (b:int).
    (int_divides:int->int->bool)
    ((int_pow:int->num->int) (d:int) (n:num))
    ((int_mul:int->int->int) (a:int) (b:int)) /\
    (int_coprime:int#int->bool) ((d:int),(a:int))
    ==> (int_divides:int->int->bool)
        ((int_pow:int->num->int) (d:int) (n:num))
        (b:int) [1] by MESON_TAC [INT_COPRIME_DIVPROD; INT_COPRIME_POW; INT_COPRIME_SYM];
|miz}));;

let INT_PRIME_COPRIME_CASES = Miz3_inline.prove
 (`!p a b. int_prime p /\ coprime(a,b) ==> coprime(p,a) \/ coprime(p,b)`,
  ("@binding:Library/integer.ml:1137:4:INT_PRIME_COPRIME_CASES:0", {miz|!(p:int) (a:int) (b:int).
    (int_prime:int->bool) (p:int) /\
    (int_coprime:int#int->bool) ((a:int),(b:int))
    ==> (int_coprime:int#int->bool) ((p:int),(a:int)) \/
        (int_coprime:int#int->bool) ((p:int),(b:int)) [1] by MESON_TAC [INT_COPRIME_PRIME; INT_PRIME_COPRIME_EQ];
|miz}));;

let INT_PRIME_DIVPROD_POW = Miz3_inline.prove
 (`!n p a b. int_prime(p) /\ coprime(a,b) /\ (p pow n) divides (a * b)
             ==> (p pow n) divides a \/ (p pow n) divides b`,
  ("@binding:Library/integer.ml:1141:4:INT_PRIME_DIVPROD_POW:0", {miz|!(n:num) (p:int) (a:int) (b:int).
    (int_prime:int->bool) (p:int) /\
    (int_coprime:int#int->bool) ((a:int),(b:int)) /\
    (int_divides:int->int->bool)
    ((int_pow:int->num->int) (p:int) (n:num))
    ((int_mul:int->int->int) (a:int) (b:int))
    ==> (int_divides:int->int->bool)
        ((int_pow:int->num->int) (p:int) (n:num))
        (a:int) \/
        (int_divides:int->int->bool)
        ((int_pow:int->num->int) (p:int) (n:num))
        (b:int) [1] by MESON_TAC [INT_COPRIME_POW_DIVPROD; INT_PRIME_COPRIME_CASES; INT_MUL_SYM];
|miz}));;

let INT_DIVIDES_POW2_REV = Miz3_inline.prove
 (`!n a b. (a pow n) divides (b pow n) /\ ~(n = 0) ==> a divides b`,
  ("@binding:Library/integer.ml:1146:4:INT_DIVIDES_POW2_REV:0", {miz|!(n:num) (a:int) (b:int).
    (int_divides:int->int->bool)
    ((int_pow:int->num->int) (a:int) (n:num))
    ((int_pow:int->num->int) (b:int) (n:num)) /\
    ~((n:num) = 0)
    ==> (int_divides:int->int->bool) (a:int) (b:int) [1]
proof
  let n be num;
  let a b be int;
  (int_gcd:int#int->int) ((a:int),(b:int)) = (int_of_num:num->int)0
  ==> (int_divides:int->int->bool)
      ((int_pow:int->num->int) (a:int) (n:num))
      ((int_pow:int->num->int) (b:int) (n:num)) /\
      ~((n:num) = 0)
  ==> (int_divides:int->int->bool) (a:int) (b:int) [2]
  proof
    assume (int_gcd:int#int->int) ((a:int),(b:int)) =
           (int_of_num:num->int)0 [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [INT_GCD_EQ_0; INT_DIVIDES_REFL]),3;
  ~((int_gcd:int#int->int) ((a:int),(b:int)) = (int_of_num:num->int)0)
  ==> (int_divides:int->int->bool)
      ((int_pow:int->num->int) (a:int) (n:num))
      ((int_pow:int->num->int) (b:int) (n:num)) /\
      ~((n:num) = 0)
  ==> (int_divides:int->int->bool) (a:int) (b:int) [4]
  proof
    assume ~((int_gcd:int#int->int) ((a:int),(b:int)) =
             (int_of_num:num->int)0) [5];
    !(b':int) (a':int).
        (int_coprime:int#int->bool) ((a':int),(b':int))
        ==> (b:int) =
            (int_mul:int->int->int) (b':int)
            ((int_gcd:int#int->int) ((a:int),(b:int)))
        ==> (a:int) =
            (int_mul:int->int->int) (a':int)
            ((int_gcd:int#int->int) ((a:int),(b:int)))
        ==> (int_divides:int->int->bool)
            ((int_pow:int->num->int) (a:int) (n:num))
            ((int_pow:int->num->int) (b:int) (n:num)) /\
            ~((n:num) = 0)
        ==> (int_divides:int->int->bool) (a:int) (b:int) [6]
    proof
      let b' a' be int;
      assume (int_coprime:int#int->bool) ((a':int),(b':int)) [7];
      assume (b:int) =
             (int_mul:int->int->int) (b':int)
             ((int_gcd:int#int->int) ((a:int),(b:int))) [8];
      assume (a:int) =
             (int_mul:int->int->int) (a':int)
             ((int_gcd:int#int->int) ((a:int),(b:int))) [9];
      ~((n:num) = 0)
      ==> (int_divides:int->int->bool)
          ((int_pow:int->num->int) (a:int) (n:num))
          ((int_pow:int->num->int) (b:int) (n:num))
      ==> (int_divides:int->int->bool) (a:int) (b:int) [10]
      proof
        assume ~((n:num) = 0) [11];
        (int_divides:int->int->bool)
        ((int_pow:int->num->int) (a':int) (n:num))
        ((int_of_num:num->int)1)
        ==> (int_divides:int->int->bool) (a':int) (b':int) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [INT_DIVIDES_POW2; INT_DIVIDES_TRANS; INT_DIVIDES_1]),5,9,8,7,11;
        ((int_coprime:int#int->bool)
         ((int_pow:int->num->int) (a':int) (n:num),
          (int_pow:int->num->int) (b':int) (n:num))
         ==> (int_divides:int->int->bool)
             ((int_pow:int->num->int) (a':int) (n:num))
             ((int_of_num:num->int)1))
        ==> (int_divides:int->int->bool) (a':int) (b':int) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [INT_COPRIME_POW2]),5,9,8,7,11,12;
        (int_divides:int->int->bool)
        ((int_pow:int->num->int) (a':int) (n:num))
        ((int_pow:int->num->int) (b':int) (n:num))
        ==> (int_divides:int->int->bool) (a':int) (b':int) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP
        (INTEGER_RULE
           (parse_term "a divides b ==> coprime(a,b) ==> a divides &1"))))),5,9,8,7,11,13;
        (int_divides:int->int->bool)
        ((int_mul:int->int->int)
         ((int_pow:int->num->int) (a':int) (n:num))
        ((int_pow:int->num->int)
         ((int_gcd:int#int->int) ((a:int),(b:int)))
        (n:num)))
        ((int_mul:int->int->int)
         ((int_pow:int->num->int) (b':int) (n:num))
        ((int_pow:int->num->int)
         ((int_gcd:int#int->int) ((a:int),(b:int)))
        (n:num)))
        ==> (int_divides:int->int->bool)
            ((int_mul:int->int->int) (a':int)
            ((int_gcd:int#int->int) ((a:int),(b:int))))
            ((int_mul:int->int->int) (b':int)
            ((int_gcd:int#int->int) ((a:int),(b:int)))) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [INT_POW_EQ_0; INT_DIVIDES_RMUL2_EQ]),5,9,8,7,11,14;
        (int_divides:int->int->bool)
        ((int_pow:int->num->int)
         ((int_mul:int->int->int) (a':int)
         ((int_gcd:int#int->int) ((a:int),(b:int))))
        (n:num))
        ((int_pow:int->num->int)
         ((int_mul:int->int->int) (b':int)
         ((int_gcd:int#int->int) ((a:int),(b:int))))
        (n:num))
        ==> (int_divides:int->int->bool)
            ((int_mul:int->int->int) (a':int)
            ((int_gcd:int#int->int) ((a:int),(b:int))))
            ((int_mul:int->int->int) (b':int)
            ((int_gcd:int#int->int) ((a:int),(b:int)))) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [INT_POW_MUL]),5,9,8,7,11,15;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_ASM_REWRITE_TAC []),5,9,8,7,11,16;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)),5,9,8,7,10;
    (?(a':int) (b':int).
         (a:int) =
         (int_mul:int->int->int) (a':int)
         ((int_gcd:int#int->int) ((a:int),(b:int))) /\
         (b:int) =
         (int_mul:int->int->int) (b':int)
         ((int_gcd:int#int->int) ((a:int),(b:int))) /\
         (int_coprime:int#int->bool) ((a':int),(b':int)))
    ==> (int_divides:int->int->bool)
        ((int_pow:int->num->int) (a:int) (n:num))
        ((int_pow:int->num->int) (b:int) (n:num)) /\
        ~((n:num) = 0)
    ==> (int_divides:int->int->bool) (a:int) (b:int) [17]
      by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),5,6;
    (int_divides:int->int->bool)
    ((int_pow:int->num->int) (a:int) (n:num))
    ((int_pow:int->num->int) (b:int) (n:num)) /\
    ~((n:num) = 0)
    ==> (int_divides:int->int->bool) (a:int) (b:int) [18]
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (SPECL [parse_term "a:int"; parse_term "b:int"] INT_GCD_COPRIME_EXISTS)),5,17;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),5,18;
qed
  by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "gcd(a,b) = &0")),2,4;
|miz}));;

let INT_DIVIDES_POW2_EQ = Miz3_inline.prove
 (`!n a b. ~(n = 0) ==> ((a pow n) divides (b pow n) <=> a divides b)`,
  ("@binding:Library/integer.ml:1159:4:INT_DIVIDES_POW2_EQ:0", {miz|!(n:num) (a:int) (b:int).
    ~((n:num) = 0)
    ==> (int_divides:int->int->bool)
        ((int_pow:int->num->int) (a:int) (n:num))
        ((int_pow:int->num->int) (b:int) (n:num)) =
        (int_divides:int->int->bool) (a:int) (b:int) [1] by MESON_TAC [INT_DIVIDES_POW2_REV; INT_DIVIDES_POW];
|miz}));;

let INT_POW_MUL_EXISTS = Miz3_inline.prove
 (`!m n p k. ~(m = &0) /\ m pow k * n = p pow k ==> ?q. n = q pow k`,
  ("@binding:Library/integer.ml:1163:4:INT_POW_MUL_EXISTS:0", {miz|!(m:int) (n:int) (p:int) (k:num).
    ~((m:int) = (int_of_num:num->int)0) /\
    (int_mul:int->int->int) ((int_pow:int->num->int) (m:int) (k:num))
    (n:int) =
    (int_pow:int->num->int) (p:int) (k:num)
    ==> (?(q:int). (n:int) = (int_pow:int->num->int) (q:int) (k:num)) [1]
proof
  !(m:int) (p:int) (n:int) (k:num).
      ~((m:int) = (int_of_num:num->int)0) /\
      (int_mul:int->int->int) ((int_pow:int->num->int) (m:int) (k:num))
      (n:int) =
      (int_pow:int->num->int) (p:int) (k:num)
      ==> (?(q:int). (n:int) = (int_pow:int->num->int) (q:int) (k:num)) [2]
  proof
    let m p n be int;
    let k be num;
    (k:num) = 0
    ==> ~((m:int) = (int_of_num:num->int)0) /\
        (int_mul:int->int->int)
        ((int_pow:int->num->int) (m:int) (k:num))
        (n:int) =
        (int_pow:int->num->int) (p:int) (k:num)
    ==> (?(q:int). (n:int) = (int_pow:int->num->int) (q:int) (k:num)) [3]
    proof
      assume (k:num) = 0 [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [INT_POW; INT_MUL_LID]),4;
    ~((k:num) = 0)
    ==> ~((m:int) = (int_of_num:num->int)0) /\
        (int_mul:int->int->int)
        ((int_pow:int->num->int) (m:int) (k:num))
        (n:int) =
        (int_pow:int->num->int) (p:int) (k:num)
    ==> (?(q:int). (n:int) = (int_pow:int->num->int) (q:int) (k:num)) [5]
    proof
      assume ~((k:num) = 0) [6];
      (int_mul:int->int->int) ((int_pow:int->num->int) (m:int) (k:num))
      (n:int) =
      (int_pow:int->num->int) (p:int) (k:num)
      ==> ~((m:int) = (int_of_num:num->int)0)
      ==> (?(q:int). (n:int) = (int_pow:int->num->int) (q:int) (k:num)) [7]
      proof
        assume (int_mul:int->int->int)
               ((int_pow:int->num->int) (m:int) (k:num))
               (n:int) =
               (int_pow:int->num->int) (p:int) (k:num) [8];
        assume ~((m:int) = (int_of_num:num->int)0) [9];
        (int_divides:int->int->bool)
        ((int_pow:int->num->int) (m:int) (k:num))
        ((int_pow:int->num->int) (p:int) (k:num)) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [int_divides; INT_MUL_SYM]),6,9,8;
        !(x:int).
            (int_mul:int->int->int)
            ((int_pow:int->num->int) (m:int) (k:num))
            (n:int) =
            (int_pow:int->num->int)
            ((int_mul:int->int->int) (m:int) (x:int))
            (k:num)
            ==> (?(q:int).
                     (n:int) = (int_pow:int->num->int) (q:int) (k:num)) [11]
        proof
          let x be int;
          assume (int_mul:int->int->int)
                 ((int_pow:int->num->int) (m:int) (k:num))
                 (n:int) =
                 (int_pow:int->num->int)
                 ((int_mul:int->int->int) (m:int) (x:int))
                 (k:num) [12];
          (int_pow:int->num->int) (x:int) (k:num) = (n:int)
          ==> (?(q:int).
                   (n:int) = (int_pow:int->num->int) (q:int) (k:num)) [13]
            by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),6,9;
          (int_pow:int->num->int)
          ((int_mul:int->int->int) (m:int) (x:int))
          (k:num) =
          (int_mul:int->int->int)
          ((int_pow:int->num->int) (m:int) (k:num))
          (n:int)
          ==> (?(q:int).
                   (n:int) = (int_pow:int->num->int) (q:int) (k:num)) [14]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [INT_POW_MUL; INT_EQ_MUL_LCANCEL; INT_POW_EQ_0]),6,9,13;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC SYM)),6,9,12,14;
        (?(x:int). (p:int) = (int_mul:int->int->int) (m:int) (x:int))
        ==> (?(q:int).
                 (n:int) = (int_pow:int->num->int) (q:int) (k:num)) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (CHOOSE_THEN SUBST_ALL_TAC)),6,9,8,11;
        (int_divides:int->int->bool) (m:int) (p:int)
        ==> (?(q:int).
                 (n:int) = (int_pow:int->num->int) (q:int) (k:num)) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [int_divides]),6,9,8,15;
        ((int_divides:int->int->bool)
         ((int_pow:int->num->int) (m:int) (k:num))
         ((int_pow:int->num->int) (p:int) (k:num))
         ==> (int_divides:int->int->bool) (m:int) (p:int))
        ==> (?(q:int).
                 (n:int) = (int_pow:int->num->int) (q:int) (k:num)) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ANTS_TAC),6,9,8,10,16;
        ((int_divides:int->int->bool)
         ((int_pow:int->num->int) (m:int) (k:num))
         ((int_pow:int->num->int) (p:int) (k:num)) /\
         ~((k:num) = 0)
         ==> (int_divides:int->int->bool) (m:int) (p:int))
        ==> (?(q:int).
                 (n:int) = (int_pow:int->num->int) (q:int) (k:num)) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),6,9,8,17;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "k:num"; parse_term "m:int"; parse_term "p:int"]
     INT_DIVIDES_POW2_REV)),6,9,8,18;
      ~((m:int) = (int_of_num:num->int)0) /\
      (int_mul:int->int->int) ((int_pow:int->num->int) (m:int) (k:num))
      (n:int) =
      (int_pow:int->num->int) (p:int) (k:num)
      ==> (?(q:int). (n:int) = (int_pow:int->num->int) (q:int) (k:num)) [19]
        by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),6,7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [INT_POW; INT_MUL_LID]),6,19;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "k = 0")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let INT_COPRIME_POW_ABS = Miz3_inline.prove
 (`!n a b c. coprime(a,b) /\ a * b = c pow n
             ==> ?r s. abs a = r pow n /\ abs b = s pow n`,
  ("@binding:Library/integer.ml:1175:4:INT_COPRIME_POW_ABS:0", {miz|!(n:num) (a:int) (b:int) (c:int).
    (int_coprime:int#int->bool) ((a:int),(b:int)) /\
    (int_mul:int->int->int) (a:int) (b:int) =
    (int_pow:int->num->int) (c:int) (n:num)
    ==> (?(r:int) (s:int).
             (int_abs:int->int) (a:int) =
             (int_pow:int->num->int) (r:int) (n:num) /\
             (int_abs:int->int) (b:int) =
             (int_pow:int->num->int) (s:int) (n:num)) [1]
proof
  let n be num;
  (n:num) = 0
  ==> (!(c:int) (a:int) (b:int).
           (int_coprime:int#int->bool) ((a:int),(b:int)) /\
           (int_mul:int->int->int) (a:int) (b:int) =
           (int_pow:int->num->int) (c:int) (n:num)
           ==> (?(r:int) (s:int).
                    (int_abs:int->int) (a:int) =
                    (int_pow:int->num->int) (r:int) (n:num) /\
                    (int_abs:int->int) (b:int) =
                    (int_pow:int->num->int) (s:int) (n:num))) [2]
  proof
    assume (n:num) = 0 [3];
    !(a:int) (b:int).
        (int_coprime:int#int->bool) ((a:int),(b:int)) /\
        (int_mul:int->int->int) (a:int) (b:int) =
        (int_of_num:num->int)1
        ==> (int_abs:int->int) (a:int) = (int_of_num:num->int)1 /\
            (int_abs:int->int) (b:int) = (int_of_num:num->int)1 [4]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC [INT_ABS_MUL_1; INT_ABS_NUM]),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_POW]),3,4;
  ~((n:num) = 0)
  ==> (!(c:int) (a:int) (b:int).
           (int_coprime:int#int->bool) ((a:int),(b:int)) /\
           (int_mul:int->int->int) (a:int) (b:int) =
           (int_pow:int->num->int) (c:int) (n:num)
           ==> (?(r:int) (s:int).
                    (int_abs:int->int) (a:int) =
                    (int_pow:int->num->int) (r:int) (n:num) /\
                    (int_abs:int->int) (b:int) =
                    (int_pow:int->num->int) (s:int) (n:num))) [5]
  proof
    assume ~((n:num) = 0) [6];
    !(a:int) (b:int).
        (int_coprime:int#int->bool) ((a:int),(b:int)) /\
        (int_mul:int->int->int) (a:int) (b:int) =
        (int_pow:int->num->int) ((int_of_num:num->int)0) (n:num)
        ==> (?(r:int) (s:int).
                 (int_abs:int->int) (a:int) =
                 (int_pow:int->num->int) (r:int) (n:num) /\
                 (int_abs:int->int) (b:int) =
                 (int_pow:int->num->int) (s:int) (n:num)) [7]
    proof
      let a b be int;
      (a:int) = (int_of_num:num->int)0
      ==> (int_coprime:int#int->bool) ((a:int),(b:int))
      ==> (?(r:int) (s:int).
               (int_abs:int->int) (a:int) =
               (int_pow:int->num->int) (r:int) (n:num) /\
               (int_abs:int->int) (b:int) =
               (int_pow:int->num->int) (s:int) (n:num)) [8]
      proof
        assume (a:int) = (int_of_num:num->int)0 [9];
        (int_abs:int->int) (b:int) = (int_of_num:num->int)1
        ==> (?(r:int) (s:int).
                 (int_of_num:num->int)0 =
                 (int_pow:int->num->int) (r:int) (n:num) /\
                 (int_of_num:num->int)1 =
                 (int_pow:int->num->int) (s:int) (n:num)) [10]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [INT_POW_ONE; INT_POW_ZERO]),6,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [INT_COPRIME_0; INT_DIVIDES_ONE_ABS; INT_ABS_NUM]),6,9,10;
      (b:int) = (int_of_num:num->int)0
      ==> (int_coprime:int#int->bool) ((a:int),(b:int))
      ==> (?(r:int) (s:int).
               (int_abs:int->int) (a:int) =
               (int_pow:int->num->int) (r:int) (n:num) /\
               (int_abs:int->int) (b:int) =
               (int_pow:int->num->int) (s:int) (n:num)) [11]
      proof
        assume (b:int) = (int_of_num:num->int)0 [12];
        (int_abs:int->int) (a:int) = (int_of_num:num->int)1
        ==> (?(r:int) (s:int).
                 (int_of_num:num->int)1 =
                 (int_pow:int->num->int) (r:int) (n:num) /\
                 (int_of_num:num->int)0 =
                 (int_pow:int->num->int) (s:int) (n:num)) [13]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [INT_POW_ONE; INT_POW_ZERO]),6,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [INT_COPRIME_0; INT_DIVIDES_ONE_ABS; INT_ABS_NUM]),6,12,13;
      (int_coprime:int#int->bool) ((a:int),(b:int)) /\
      ((a:int) = (int_of_num:num->int)0 \/
       (b:int) = (int_of_num:num->int)0)
      ==> (?(r:int) (s:int).
               (int_abs:int->int) (a:int) =
               (int_pow:int->num->int) (r:int) (n:num) /\
               (int_abs:int->int) (b:int) =
               (int_pow:int->num->int) (s:int) (n:num)) [14]
        by MIZ3_HOL_BRANCHES [""] 2 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC DISJ_CASES_TAC)),6,8,11;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_POW_ZERO; INT_ENTIRE]),6,14;
    !(a:int) (b:int).
        (int_mul:int->int->int) (a:int) (b:int) =
        (int_pow:int->num->int) ((int_of_num:num->int)1) (n:num)
        ==> (int_coprime:int#int->bool) ((a:int),(b:int))
        ==> (?(r:int) (s:int).
                 (int_abs:int->int) (a:int) =
                 (int_pow:int->num->int) (r:int) (n:num) /\
                 (int_abs:int->int) (b:int) =
                 (int_pow:int->num->int) (s:int) (n:num)) [15]
    proof
      let a b be int;
      assume (int_mul:int->int->int) (a:int) (b:int) =
             (int_pow:int->num->int) ((int_of_num:num->int)1) (n:num) [16];
      assume (int_coprime:int#int->bool) ((a:int),(b:int)) [17];
      (int_abs:int->int) (a:int) = (int_of_num:num->int)1 /\
      (int_abs:int->int) (b:int) = (int_of_num:num->int)1
      ==> (?(r:int) (s:int).
               (int_of_num:num->int)1 =
               (int_pow:int->num->int) (r:int) (n:num) /\
               (int_of_num:num->int)1 =
               (int_pow:int->num->int) (s:int) (n:num)) [18]
        by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [INT_POW_ONE]),6,17;
      (int_abs:int->int) ((int_mul:int->int->int) (a:int) (b:int)) =
      (int_abs:int->int)
      ((int_pow:int->num->int) ((int_of_num:num->int)1) (n:num))
      ==> (?(r:int) (s:int).
               (int_abs:int->int) (a:int) =
               (int_pow:int->num->int) (r:int) (n:num) /\
               (int_abs:int->int) (b:int) =
               (int_pow:int->num->int) (s:int) (n:num)) [19]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [INT_POW_ONE; INT_ABS_NUM; INT_ABS_MUL_1]),6,17,18;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (AP_TERM (parse_term "abs:int->int")))),6,17,16,19;
    !(a:int) (b:int).
        (int_coprime:int#int->bool) ((a:int),(b:int)) /\
        (int_mul:int->int->int) (a:int) (b:int) =
        (int_pow:int->num->int) ((int_of_num:num->int)1) (n:num)
        ==> (?(r:int) (s:int).
                 (int_abs:int->int) (a:int) =
                 (int_pow:int->num->int) (r:int) (n:num) /\
                 (int_abs:int->int) (b:int) =
                 (int_pow:int->num->int) (s:int) (n:num)) [20]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),6,15;
    !(a:int) (b:int).
        (int_mul:int->int->int) (a:int) (b:int) =
        (int_pow:int->num->int)
        ((int_neg:int->int) ((int_of_num:num->int)1))
        (n:num)
        ==> (int_coprime:int#int->bool) ((a:int),(b:int))
        ==> (?(r:int) (s:int).
                 (int_abs:int->int) (a:int) =
                 (int_pow:int->num->int) (r:int) (n:num) /\
                 (int_abs:int->int) (b:int) =
                 (int_pow:int->num->int) (s:int) (n:num)) [21]
    proof
      let a b be int;
      assume (int_mul:int->int->int) (a:int) (b:int) =
             (int_pow:int->num->int)
             ((int_neg:int->int) ((int_of_num:num->int)1))
             (n:num) [22];
      assume (int_coprime:int#int->bool) ((a:int),(b:int)) [23];
      (int_abs:int->int) (a:int) = (int_of_num:num->int)1 /\
      (int_abs:int->int) (b:int) = (int_of_num:num->int)1
      ==> (?(r:int) (s:int).
               (int_of_num:num->int)1 =
               (int_pow:int->num->int) (r:int) (n:num) /\
               (int_of_num:num->int)1 =
               (int_pow:int->num->int) (s:int) (n:num)) [24]
        by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [INT_POW_ONE]),6,23;
      (int_abs:int->int) ((int_mul:int->int->int) (a:int) (b:int)) =
      (int_abs:int->int)
      ((int_pow:int->num->int)
       ((int_neg:int->int) ((int_of_num:num->int)1))
      (n:num))
      ==> (?(r:int) (s:int).
               (int_abs:int->int) (a:int) =
               (int_pow:int->num->int) (r:int) (n:num) /\
               (int_abs:int->int) (b:int) =
               (int_pow:int->num->int) (s:int) (n:num)) [25]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [INT_POW_ONE; INT_ABS_POW; INT_ABS_NEG; INT_ABS_NUM; INT_ABS_MUL_1]),6,23,24;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (AP_TERM (parse_term "abs:int->int")))),6,23,22,25;
    !(a:int) (b:int).
        (int_coprime:int#int->bool) ((a:int),(b:int)) /\
        (int_mul:int->int->int) (a:int) (b:int) =
        (int_pow:int->num->int)
        ((int_neg:int->int) ((int_of_num:num->int)1))
        (n:num)
        ==> (?(r:int) (s:int).
                 (int_abs:int->int) (a:int) =
                 (int_pow:int->num->int) (r:int) (n:num) /\
                 (int_abs:int->int) (b:int) =
                 (int_pow:int->num->int) (s:int) (n:num)) [26]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),6,21;
    !(c:int) (p:int) (a:int) (b:int).
        (int_mul:int->int->int) (a:int) (b:int) =
        (int_mul:int->int->int)
        ((int_pow:int->num->int) (p:int) (n:num))
        ((int_pow:int->num->int) (c:int) (n:num))
        ==> (int_coprime:int#int->bool) ((a:int),(b:int))
        ==> (!(a:int) (b:int).
                 (int_coprime:int#int->bool) ((a:int),(b:int)) /\
                 (int_mul:int->int->int) (a:int) (b:int) =
                 (int_pow:int->num->int) (c:int) (n:num)
                 ==> (?(r:int) (s:int).
                          (int_abs:int->int) (a:int) =
                          (int_pow:int->num->int) (r:int) (n:num) /\
                          (int_abs:int->int) (b:int) =
                          (int_pow:int->num->int) (s:int) (n:num)))
        ==> ~((c:int) = (int_of_num:num->int)0)
        ==> (int_prime:int->bool) (p:int)
        ==> (?(r:int) (s:int).
                 (int_abs:int->int) (a:int) =
                 (int_pow:int->num->int) (r:int) (n:num) /\
                 (int_abs:int->int) (b:int) =
                 (int_pow:int->num->int) (s:int) (n:num)) [27]
    proof
      let c p a b be int;
      assume (int_mul:int->int->int) (a:int) (b:int) =
             (int_mul:int->int->int)
             ((int_pow:int->num->int) (p:int) (n:num))
             ((int_pow:int->num->int) (c:int) (n:num)) [28];
      assume (int_coprime:int#int->bool) ((a:int),(b:int)) [29];
      assume !(a:int) (b:int).
                 (int_coprime:int#int->bool) ((a:int),(b:int)) /\
                 (int_mul:int->int->int) (a:int) (b:int) =
                 (int_pow:int->num->int) (c:int) (n:num)
                 ==> (?(r:int) (s:int).
                          (int_abs:int->int) (a:int) =
                          (int_pow:int->num->int) (r:int) (n:num) /\
                          (int_abs:int->int) (b:int) =
                          (int_pow:int->num->int) (s:int) (n:num)) [30];
      assume ~((c:int) = (int_of_num:num->int)0) [31];
      assume (int_prime:int->bool) (p:int) [32];
      (int_divides:int->int->bool)
      ((int_pow:int->num->int) (p:int) (n:num))
      (a:int) \/
      (int_divides:int->int->bool)
      ((int_pow:int->num->int) (p:int) (n:num))
      (b:int) [33]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [INT_PRIME_DIVPROD_POW; int_divides]),6,32,31,30,29,28;
      !(d:int).
          (int_mul:int->int->int)
          ((int_mul:int->int->int)
           ((int_pow:int->num->int) (p:int) (n:num))
          (d:int))
          (b:int) =
          (int_mul:int->int->int)
          ((int_pow:int->num->int) (p:int) (n:num))
          ((int_pow:int->num->int) (c:int) (n:num))
          ==> (int_coprime:int#int->bool)
              ((int_mul:int->int->int)
               ((int_pow:int->num->int) (p:int) (n:num))
               (d:int),
               (b:int))
          ==> (?(r:int) (s:int).
                   (int_abs:int->int)
                   ((int_mul:int->int->int)
                    ((int_pow:int->num->int) (p:int) (n:num))
                   (d:int)) =
                   (int_pow:int->num->int) (r:int) (n:num) /\
                   (int_abs:int->int) (b:int) =
                   (int_pow:int->num->int) (s:int) (n:num)) [34]
      proof
        let d be int;
        assume (int_mul:int->int->int)
               ((int_mul:int->int->int)
                ((int_pow:int->num->int) (p:int) (n:num))
               (d:int))
               (b:int) =
               (int_mul:int->int->int)
               ((int_pow:int->num->int) (p:int) (n:num))
               ((int_pow:int->num->int) (c:int) (n:num)) [35];
        assume (int_coprime:int#int->bool)
               ((int_mul:int->int->int)
                ((int_pow:int->num->int) (p:int) (n:num))
                (d:int),
                (b:int)) [36];
        (int_coprime:int#int->bool) ((b:int),(d:int))
        ==> (int_coprime:int#int->bool) ((b:int),(p:int))
        ==> (?(r:int) (s:int).
                 (int_abs:int->int)
                 ((int_mul:int->int->int)
                  ((int_pow:int->num->int) (p:int) (n:num))
                 (d:int)) =
                 (int_pow:int->num->int) (r:int) (n:num) /\
                 (int_abs:int->int) (b:int) =
                 (int_pow:int->num->int) (s:int) (n:num)) [37]
        proof
          assume (int_coprime:int#int->bool) ((b:int),(d:int)) [38];
          assume (int_coprime:int#int->bool) ((b:int),(p:int)) [39];
          ((int_mul:int->int->int) (b:int) (d:int) =
           (int_pow:int->num->int) (c:int) (n:num)
           ==> (?(r:int) (s:int).
                    (int_abs:int->int) (b:int) =
                    (int_pow:int->num->int) (r:int) (n:num) /\
                    (int_abs:int->int) (d:int) =
                    (int_pow:int->num->int) (s:int) (n:num)))
          ==> (?(r:int) (s:int).
                   (int_abs:int->int)
                   ((int_mul:int->int->int)
                    ((int_pow:int->num->int) (p:int) (n:num))
                   (d:int)) =
                   (int_pow:int->num->int) (r:int) (n:num) /\
                   (int_abs:int->int) (b:int) =
                   (int_pow:int->num->int) (s:int) (n:num)) [40] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (thenl_ ANTS_TAC
  [then_
     (then_
        (then_
           (then_
              (MATCH_MP_TAC
                 (INT_RING
                    (parse_term "!p. ~(p = &0) /\\ a * p = b * p ==> a = b")))
              (EXISTS_TAC (parse_term "p pow n")))
           (ASM_SIMP_TAC [INT_POW_EQ_0; INT_PRIME_IMP_NZ]))
        (FIRST_X_ASSUM ((o) MP_TAC SYM))) (CONV_TAC INT_RING);
  then_
    (then_ STRIP_TAC
       (ASM_REWRITE_TAC [INT_ABS_POW; GSYM INT_POW_MUL; INT_ABS_MUL]))
    (MESON_TAC [])]),6,32,31,35,39,38;
          ((int_coprime:int#int->bool) ((b:int),(d:int)) /\
           (int_mul:int->int->int) (b:int) (d:int) =
           (int_pow:int->num->int) (c:int) (n:num)
           ==> (?(r:int) (s:int).
                    (int_abs:int->int) (b:int) =
                    (int_pow:int->num->int) (r:int) (n:num) /\
                    (int_abs:int->int) (d:int) =
                    (int_pow:int->num->int) (s:int) (n:num)))
          ==> (?(r:int) (s:int).
                   (int_abs:int->int)
                   ((int_mul:int->int->int)
                    ((int_pow:int->num->int) (p:int) (n:num))
                   (d:int)) =
                   (int_pow:int->num->int) (r:int) (n:num) /\
                   (int_abs:int->int) (b:int) =
                   (int_pow:int->num->int) (s:int) (n:num)) [41]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,32,31,35,39,38,40;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPECL [parse_term "b:int"; parse_term "d:int"]))),6,32,31,30,35,39,38,41;
        (int_coprime:int#int->bool) ((b:int),(p:int)) /\
        (int_coprime:int#int->bool) ((b:int),(d:int))
        ==> (?(r:int) (s:int).
                 (int_abs:int->int)
                 ((int_mul:int->int->int)
                  ((int_pow:int->num->int) (p:int) (n:num))
                 (d:int)) =
                 (int_pow:int->num->int) (r:int) (n:num) /\
                 (int_abs:int->int) (b:int) =
                 (int_pow:int->num->int) (s:int) (n:num)) [42]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),6,32,31,30,35,37;
        (int_coprime:int#int->bool)
        ((b:int),
         (int_mul:int->int->int)
         ((int_pow:int->num->int) (p:int) (n:num))
         (d:int))
        ==> (?(r:int) (s:int).
                 (int_abs:int->int)
                 ((int_mul:int->int->int)
                  ((int_pow:int->num->int) (p:int) (n:num))
                 (d:int)) =
                 (int_pow:int->num->int) (r:int) (n:num) /\
                 (int_abs:int->int) (b:int) =
                 (int_pow:int->num->int) (s:int) (n:num)) [43]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [INT_COPRIME_RMUL; INT_COPRIME_LMUL; INT_COPRIME_LPOW; INT_COPRIME_RPOW]),6,32,31,30,35,42;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [INT_COPRIME_SYM]))),6,32,31,30,36,35,43;
      !(d:int).
          (int_mul:int->int->int) (a:int)
          ((int_mul:int->int->int)
           ((int_pow:int->num->int) (p:int) (n:num))
          (d:int)) =
          (int_mul:int->int->int)
          ((int_pow:int->num->int) (p:int) (n:num))
          ((int_pow:int->num->int) (c:int) (n:num))
          ==> (int_coprime:int#int->bool)
              ((a:int),
               (int_mul:int->int->int)
               ((int_pow:int->num->int) (p:int) (n:num))
               (d:int))
          ==> (?(r:int) (s:int).
                   (int_abs:int->int) (a:int) =
                   (int_pow:int->num->int) (r:int) (n:num) /\
                   (int_abs:int->int)
                   ((int_mul:int->int->int)
                    ((int_pow:int->num->int) (p:int) (n:num))
                   (d:int)) =
                   (int_pow:int->num->int) (s:int) (n:num)) [44]
      proof
        let d be int;
        assume (int_mul:int->int->int) (a:int)
               ((int_mul:int->int->int)
                ((int_pow:int->num->int) (p:int) (n:num))
               (d:int)) =
               (int_mul:int->int->int)
               ((int_pow:int->num->int) (p:int) (n:num))
               ((int_pow:int->num->int) (c:int) (n:num)) [45];
        assume (int_coprime:int#int->bool)
               ((a:int),
                (int_mul:int->int->int)
                ((int_pow:int->num->int) (p:int) (n:num))
                (d:int)) [46];
        (int_coprime:int#int->bool) ((d:int),(a:int))
        ==> (int_coprime:int#int->bool) ((p:int),(a:int))
        ==> (?(r:int) (s:int).
                 (int_abs:int->int) (a:int) =
                 (int_pow:int->num->int) (r:int) (n:num) /\
                 (int_abs:int->int)
                 ((int_mul:int->int->int)
                  ((int_pow:int->num->int) (p:int) (n:num))
                 (d:int)) =
                 (int_pow:int->num->int) (s:int) (n:num)) [47]
        proof
          assume (int_coprime:int#int->bool) ((d:int),(a:int)) [48];
          assume (int_coprime:int#int->bool) ((p:int),(a:int)) [49];
          ((int_mul:int->int->int) (d:int) (a:int) =
           (int_pow:int->num->int) (c:int) (n:num)
           ==> (?(r:int) (s:int).
                    (int_abs:int->int) (d:int) =
                    (int_pow:int->num->int) (r:int) (n:num) /\
                    (int_abs:int->int) (a:int) =
                    (int_pow:int->num->int) (s:int) (n:num)))
          ==> (?(r:int) (s:int).
                   (int_abs:int->int) (a:int) =
                   (int_pow:int->num->int) (r:int) (n:num) /\
                   (int_abs:int->int)
                   ((int_mul:int->int->int)
                    ((int_pow:int->num->int) (p:int) (n:num))
                   (d:int)) =
                   (int_pow:int->num->int) (s:int) (n:num)) [50] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (thenl_ ANTS_TAC
  [then_
     (then_
        (then_
           (then_
              (MATCH_MP_TAC
                 (INT_RING
                    (parse_term "!p. ~(p = &0) /\\ a * p = b * p ==> a = b")))
              (EXISTS_TAC (parse_term "p pow n")))
           (ASM_SIMP_TAC [INT_POW_EQ_0; INT_PRIME_IMP_NZ]))
        (FIRST_X_ASSUM ((o) MP_TAC SYM))) (CONV_TAC INT_RING);
  then_
    (then_ STRIP_TAC
       (ASM_REWRITE_TAC [INT_ABS_POW; GSYM INT_POW_MUL; INT_ABS_MUL]))
    (MESON_TAC [])]),6,32,31,45,49,48;
          ((int_coprime:int#int->bool) ((d:int),(a:int)) /\
           (int_mul:int->int->int) (d:int) (a:int) =
           (int_pow:int->num->int) (c:int) (n:num)
           ==> (?(r:int) (s:int).
                    (int_abs:int->int) (d:int) =
                    (int_pow:int->num->int) (r:int) (n:num) /\
                    (int_abs:int->int) (a:int) =
                    (int_pow:int->num->int) (s:int) (n:num)))
          ==> (?(r:int) (s:int).
                   (int_abs:int->int) (a:int) =
                   (int_pow:int->num->int) (r:int) (n:num) /\
                   (int_abs:int->int)
                   ((int_mul:int->int->int)
                    ((int_pow:int->num->int) (p:int) (n:num))
                   (d:int)) =
                   (int_pow:int->num->int) (s:int) (n:num)) [51]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,32,31,45,49,48,50;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPECL [parse_term "d:int"; parse_term "a:int"]))),6,32,31,30,45,49,48,51;
        (int_coprime:int#int->bool) ((p:int),(a:int)) /\
        (int_coprime:int#int->bool) ((d:int),(a:int))
        ==> (?(r:int) (s:int).
                 (int_abs:int->int) (a:int) =
                 (int_pow:int->num->int) (r:int) (n:num) /\
                 (int_abs:int->int)
                 ((int_mul:int->int->int)
                  ((int_pow:int->num->int) (p:int) (n:num))
                 (d:int)) =
                 (int_pow:int->num->int) (s:int) (n:num)) [52]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),6,32,31,30,45,47;
        (int_coprime:int#int->bool)
        ((int_mul:int->int->int)
         ((int_pow:int->num->int) (p:int) (n:num))
         (d:int),
         (a:int))
        ==> (?(r:int) (s:int).
                 (int_abs:int->int) (a:int) =
                 (int_pow:int->num->int) (r:int) (n:num) /\
                 (int_abs:int->int)
                 ((int_mul:int->int->int)
                  ((int_pow:int->num->int) (p:int) (n:num))
                 (d:int)) =
                 (int_pow:int->num->int) (s:int) (n:num)) [53]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [INT_COPRIME_RMUL; INT_COPRIME_LMUL; INT_COPRIME_LPOW; INT_COPRIME_RPOW]),6,32,31,30,45,52;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [INT_COPRIME_SYM]))),6,32,31,30,46,45,53;
      (?(x:int).
           (a:int) =
           (int_mul:int->int->int)
           ((int_pow:int->num->int) (p:int) (n:num))
           (x:int)) \/
      (?(x:int).
           (b:int) =
           (int_mul:int->int->int)
           ((int_pow:int->num->int) (p:int) (n:num))
           (x:int))
      ==> (?(r:int) (s:int).
               (int_abs:int->int) (a:int) =
               (int_pow:int->num->int) (r:int) (n:num) /\
               (int_abs:int->int) (b:int) =
               (int_pow:int->num->int) (s:int) (n:num)) [54]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (DISCH_THEN
  (DISJ_CASES_THEN (X_CHOOSE_THEN (parse_term "d:int") SUBST_ALL_TAC))),6,32,31,30,29,28,34,44;
      (int_divides:int->int->bool)
      ((int_pow:int->num->int) (p:int) (n:num))
      (a:int) \/
      (int_divides:int->int->bool)
      ((int_pow:int->num->int) (p:int) (n:num))
      (b:int)
      ==> (?(r:int) (s:int).
               (int_abs:int->int) (a:int) =
               (int_pow:int->num->int) (r:int) (n:num) /\
               (int_abs:int->int) (b:int) =
               (int_pow:int->num->int) (s:int) (n:num)) [55]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [int_divides]),6,32,31,30,29,28,54;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "p pow n divides a \\/ p pow n divides b") MP_TAC),6,32,31,30,29,28,33,55;
    !(p:int) (c:int).
        (int_prime:int->bool) (p:int) /\
        ~((c:int) = (int_of_num:num->int)0) /\
        (!(a:int) (b:int).
             (int_coprime:int#int->bool) ((a:int),(b:int)) /\
             (int_mul:int->int->int) (a:int) (b:int) =
             (int_pow:int->num->int) (c:int) (n:num)
             ==> (?(r:int) (s:int).
                      (int_abs:int->int) (a:int) =
                      (int_pow:int->num->int) (r:int) (n:num) /\
                      (int_abs:int->int) (b:int) =
                      (int_pow:int->num->int) (s:int) (n:num)))
        ==> (!(a:int) (b:int).
                 (int_coprime:int#int->bool) ((a:int),(b:int)) /\
                 (int_mul:int->int->int) (a:int) (b:int) =
                 (int_mul:int->int->int)
                 ((int_pow:int->num->int) (p:int) (n:num))
                 ((int_pow:int->num->int) (c:int) (n:num))
                 ==> (?(r:int) (s:int).
                          (int_abs:int->int) (a:int) =
                          (int_pow:int->num->int) (r:int) (n:num) /\
                          (int_abs:int->int) (b:int) =
                          (int_pow:int->num->int) (s:int) (n:num))) [56]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),6,27;
    !(p:int) (c:int).
        (int_prime:int->bool) (p:int) /\
        ~((c:int) = (int_of_num:num->int)0) /\
        (!(a:int) (b:int).
             (int_coprime:int#int->bool) ((a:int),(b:int)) /\
             (int_mul:int->int->int) (a:int) (b:int) =
             (int_pow:int->num->int) (c:int) (n:num)
             ==> (?(r:int) (s:int).
                      (int_abs:int->int) (a:int) =
                      (int_pow:int->num->int) (r:int) (n:num) /\
                      (int_abs:int->int) (b:int) =
                      (int_pow:int->num->int) (s:int) (n:num)))
        ==> (!(a:int) (b:int).
                 (int_coprime:int#int->bool) ((a:int),(b:int)) /\
                 (int_mul:int->int->int) (a:int) (b:int) =
                 (int_pow:int->num->int)
                 ((int_mul:int->int->int) (p:int) (c:int))
                 (n:num)
                 ==> (?(r:int) (s:int).
                          (int_abs:int->int) (a:int) =
                          (int_pow:int->num->int) (r:int) (n:num) /\
                          (int_abs:int->int) (b:int) =
                          (int_pow:int->num->int) (s:int) (n:num))) [57]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_POW_MUL]),6,56;
    (!(a:int) (b:int).
         (int_coprime:int#int->bool) ((a:int),(b:int)) /\
         (int_mul:int->int->int) (a:int) (b:int) =
         (int_pow:int->num->int) ((int_of_num:num->int)0) (n:num)
         ==> (?(r:int) (s:int).
                  (int_abs:int->int) (a:int) =
                  (int_pow:int->num->int) (r:int) (n:num) /\
                  (int_abs:int->int) (b:int) =
                  (int_pow:int->num->int) (s:int) (n:num))) /\
    (!(a:int) (b:int).
         (int_coprime:int#int->bool) ((a:int),(b:int)) /\
         (int_mul:int->int->int) (a:int) (b:int) =
         (int_pow:int->num->int) ((int_of_num:num->int)1) (n:num)
         ==> (?(r:int) (s:int).
                  (int_abs:int->int) (a:int) =
                  (int_pow:int->num->int) (r:int) (n:num) /\
                  (int_abs:int->int) (b:int) =
                  (int_pow:int->num->int) (s:int) (n:num))) /\
    (!(a:int) (b:int).
         (int_coprime:int#int->bool) ((a:int),(b:int)) /\
         (int_mul:int->int->int) (a:int) (b:int) =
         (int_pow:int->num->int)
         ((int_neg:int->int) ((int_of_num:num->int)1))
         (n:num)
         ==> (?(r:int) (s:int).
                  (int_abs:int->int) (a:int) =
                  (int_pow:int->num->int) (r:int) (n:num) /\
                  (int_abs:int->int) (b:int) =
                  (int_pow:int->num->int) (s:int) (n:num))) /\
    (!(p:int) (c:int).
         (int_prime:int->bool) (p:int) /\
         ~((c:int) = (int_of_num:num->int)0) /\
         (!(a:int) (b:int).
              (int_coprime:int#int->bool) ((a:int),(b:int)) /\
              (int_mul:int->int->int) (a:int) (b:int) =
              (int_pow:int->num->int) (c:int) (n:num)
              ==> (?(r:int) (s:int).
                       (int_abs:int->int) (a:int) =
                       (int_pow:int->num->int) (r:int) (n:num) /\
                       (int_abs:int->int) (b:int) =
                       (int_pow:int->num->int) (s:int) (n:num)))
         ==> (!(a:int) (b:int).
                  (int_coprime:int#int->bool) ((a:int),(b:int)) /\
                  (int_mul:int->int->int) (a:int) (b:int) =
                  (int_pow:int->num->int)
                  ((int_mul:int->int->int) (p:int) (c:int))
                  (n:num)
                  ==> (?(r:int) (s:int).
                           (int_abs:int->int) (a:int) =
                           (int_pow:int->num->int) (r:int) (n:num) /\
                           (int_abs:int->int) (b:int) =
                           (int_pow:int->num->int) (s:int) (n:num)))) [58]
      by MIZ3_HOL_BRANCHES [""] 4 (REPEAT CONJ_TAC),6,7,20,26,57;
    !(c:int) (a:int) (b:int).
        (int_coprime:int#int->bool) ((a:int),(b:int)) /\
        (int_mul:int->int->int) (a:int) (b:int) =
        (int_pow:int->num->int) (c:int) (n:num)
        ==> (?(r:int) (s:int).
                 (int_abs:int->int) (a:int) =
                 (int_pow:int->num->int) (r:int) (n:num) /\
                 (int_abs:int->int) (b:int) =
                 (int_pow:int->num->int) (s:int) (n:num)) [59]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INT_PRIME_FACTOR_INDUCT),6,58;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),6,59;
  !(c:int) (a:int) (b:int).
      (int_coprime:int#int->bool) ((a:int),(b:int)) /\
      (int_mul:int->int->int) (a:int) (b:int) =
      (int_pow:int->num->int) (c:int) (n:num)
      ==> (?(r:int) (s:int).
               (int_abs:int->int) (a:int) =
               (int_pow:int->num->int) (r:int) (n:num) /\
               (int_abs:int->int) (b:int) =
               (int_pow:int->num->int) (s:int) (n:num)) [60]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),2,5;
  !(a:int) (c:int) (b:int).
      (int_coprime:int#int->bool) ((a:int),(b:int)) /\
      (int_mul:int->int->int) (a:int) (b:int) =
      (int_pow:int->num->int) (c:int) (n:num)
      ==> (?(r:int) (s:int).
               (int_abs:int->int) (a:int) =
               (int_pow:int->num->int) (r:int) (n:num) /\
               (int_abs:int->int) (b:int) =
               (int_pow:int->num->int) (s:int) (n:num)) [61]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC I [SWAP_FORALL_THM]),60;
qed
  by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC BINDER_CONV [SWAP_FORALL_THM]),61;
|miz}));;

let INT_COPRIME_POW_ODD = Miz3_inline.prove
 (`!n a b c. ODD n /\ coprime(a,b) /\ a * b = c pow n
             ==> ?r s. a = r pow n /\ b = s pow n`,
  ("@binding:Library/integer.ml:1214:4:INT_COPRIME_POW_ODD:0", {miz|!(n:num) (a:int) (b:int) (c:int).
    (ODD:num->bool) (n:num) /\
    (int_coprime:int#int->bool) ((a:int),(b:int)) /\
    (int_mul:int->int->int) (a:int) (b:int) =
    (int_pow:int->num->int) (c:int) (n:num)
    ==> (?(r:int) (s:int).
             (a:int) = (int_pow:int->num->int) (r:int) (n:num) /\
             (b:int) = (int_pow:int->num->int) (s:int) (n:num)) [1]
proof
  !(c:int) (a:int) (b:int) (n:num).
      (int_mul:int->int->int) (a:int) (b:int) =
      (int_pow:int->num->int) (c:int) (n:num)
      ==> (int_coprime:int#int->bool) ((a:int),(b:int))
      ==> (ODD:num->bool) (n:num)
      ==> (?(r:int) (s:int).
               (a:int) = (int_pow:int->num->int) (r:int) (n:num) /\
               (b:int) = (int_pow:int->num->int) (s:int) (n:num)) [2]
  proof
    let c a b be int;
    let n be num;
    assume (int_mul:int->int->int) (a:int) (b:int) =
           (int_pow:int->num->int) (c:int) (n:num) [3];
    assume (int_coprime:int#int->bool) ((a:int),(b:int)) [4];
    assume (ODD:num->bool) (n:num) [5];
    ((?(r:int).
          (if (int_le:int->int->bool) ((int_of_num:num->int)0) (a:int)
           then (a:int)
           else (int_neg:int->int) (a:int)) =
          (int_pow:int->num->int) (r:int) (n:num))
     ==> (?(r:int). (a:int) = (int_pow:int->num->int) (r:int) (n:num))) /\
    ((?(s:int).
          (if (int_le:int->int->bool) ((int_of_num:num->int)0) (b:int)
           then (b:int)
           else (int_neg:int->int) (b:int)) =
          (int_pow:int->num->int) (s:int) (n:num))
     ==> (?(s:int). (b:int) = (int_pow:int->num->int) (s:int) (n:num))) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [INT_POW_NEG; INT_NEG_NEG; NOT_ODD]),5,4,3;
    (?(r:int).
         (if (int_le:int->int->bool) ((int_of_num:num->int)0) (a:int)
          then (a:int)
          else (int_neg:int->int) (a:int)) =
         (int_pow:int->num->int) (r:int) (n:num)) /\
    (?(s:int).
         (if (int_le:int->int->bool) ((int_of_num:num->int)0) (b:int)
          then (b:int)
          else (int_neg:int->int) (b:int)) =
         (int_pow:int->num->int) (s:int) (n:num))
    ==> (?(r:int). (a:int) = (int_pow:int->num->int) (r:int) (n:num)) /\
        (?(s:int). (b:int) = (int_pow:int->num->int) (s:int) (n:num)) [7]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MONO_AND),5,4,3,6;
    (?(r:int) (s:int).
         (if (int_le:int->int->bool) ((int_of_num:num->int)0) (a:int)
          then (a:int)
          else (int_neg:int->int) (a:int)) =
         (int_pow:int->num->int) (r:int) (n:num) /\
         (if (int_le:int->int->bool) ((int_of_num:num->int)0) (b:int)
          then (b:int)
          else (int_neg:int->int) (b:int)) =
         (int_pow:int->num->int) (s:int) (n:num))
    ==> (?(r:int) (s:int).
             (a:int) = (int_pow:int->num->int) (r:int) (n:num) /\
             (b:int) = (int_pow:int->num->int) (s:int) (n:num)) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [RIGHT_EXISTS_AND_THM; LEFT_EXISTS_AND_THM]),5,4,3,7;
    ((int_coprime:int#int->bool) ((a:int),(b:int)) /\
     (int_mul:int->int->int) (a:int) (b:int) =
     (int_pow:int->num->int) (c:int) (n:num)
     ==> (?(r:int) (s:int).
              (int_abs:int->int) (a:int) =
              (int_pow:int->num->int) (r:int) (n:num) /\
              (int_abs:int->int) (b:int) =
              (int_pow:int->num->int) (s:int) (n:num)))
    ==> (?(r:int) (s:int).
             (a:int) = (int_pow:int->num->int) (r:int) (n:num) /\
             (b:int) = (int_pow:int->num->int) (s:int) (n:num)) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [INT_ABS]),5,4,3,8;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "n:num";
     parse_term "a:int";
     parse_term "b:int";
     parse_term "c:int"] INT_COPRIME_POW_ABS)),5,4,3,9;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let INT_DIVIDES_PRIME_POW_LE = Miz3_inline.prove
 (`!p q m n. int_prime p /\ int_prime q
             ==> ((p pow m) divides (q pow n) <=>
                  m = 0 \/ abs p = abs q /\ m <= n)`,
  ("@binding:Library/integer.ml:1224:4:INT_DIVIDES_PRIME_POW_LE:0", {miz|!(p:int) (q:int) (m:num) (n:num).
    (int_prime:int->bool) (p:int) /\ (int_prime:int->bool) (q:int)
    ==> (int_divides:int->int->bool)
        ((int_pow:int->num->int) (p:int) (m:num))
        ((int_pow:int->num->int) (q:int) (n:num)) =
        ((m:num) = 0 \/
         (int_abs:int->int) (p:int) = (int_abs:int->int) (q:int) /\
         (m:num) <= (n:num)) [1]
proof
  !(p:int) (q:int) (m:num) (n:num).
      (int_prime:int->bool) (q:int)
      ==> (int_prime:int->bool) (p:int)
      ==> (int_divides:int->int->bool)
          ((int_pow:int->num->int) (p:int) (m:num))
          ((int_pow:int->num->int) (q:int) (n:num)) =
          ((m:num) = 0 \/
           (int_abs:int->int) (p:int) = (int_abs:int->int) (q:int) /\
           (m:num) <= (n:num)) [2]
  proof
    let p q be int;
    let m n be num;
    assume (int_prime:int->bool) (q:int) [3];
    assume (int_prime:int->bool) (p:int) [4];
    (m:num) = 0
    ==> (int_divides:int->int->bool)
        ((int_pow:int->num->int) (p:int) (m:num))
        ((int_pow:int->num->int) (q:int) (n:num)) =
        ((m:num) = 0 \/
         (int_abs:int->int) (p:int) = (int_abs:int->int) (q:int) /\
         (m:num) <= (n:num)) [5]
    proof
      assume (m:num) = 0 [6];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [INT_POW; INT_DIVIDES_1]),4,3,6;
    ~((m:num) = 0)
    ==> (int_divides:int->int->bool)
        ((int_pow:int->num->int) (p:int) (m:num))
        ((int_pow:int->num->int) (q:int) (n:num)) =
        ((m:num) = 0 \/
         (int_abs:int->int) (p:int) = (int_abs:int->int) (q:int) /\
         (m:num) <= (n:num)) [7]
    proof
      assume ~((m:num) = 0) [8];
      (int_divides:int->int->bool)
      ((int_pow:int->num->int) ((int_abs:int->int) (p:int)) (m:num))
      ((int_pow:int->num->int) ((int_abs:int->int) (q:int)) (n:num))
      ==> (int_abs:int->int) (p:int) = (int_abs:int->int) (q:int) /\
          (m:num) <= (n:num) [9]
      proof
        assume (int_divides:int->int->bool)
               ((int_pow:int->num->int) ((int_abs:int->int) (p:int))
               (m:num))
               ((int_pow:int->num->int) ((int_abs:int->int) (q:int))
               (n:num)) [10];
        (int_abs:int->int) (p:int) = (int_abs:int->int) (q:int) /\
        ((int_abs:int->int) (p:int) = (int_abs:int->int) (q:int)
         ==> (m:num) <= (n:num)) [11] by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC
  [INT_DIVIDES_POW_LE;
  INT_PRIME_GE_2;
  INT_PRIME_DIVPOW;
  INT_ABS_ABS;
  INT_PRIME_ABS;
  INT_DIVIDES_POW2;
  INT_DIVIDES_PRIME_PRIME]),4,3,8,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "a /\\ (a ==> b) ==> a /\\ b"))),4,3,8,10,11;
      (int_abs:int->int) (p:int) = (int_abs:int->int) (q:int) /\
      (m:num) <= (n:num)
      ==> (int_divides:int->int->bool)
          ((int_pow:int->num->int) ((int_abs:int->int) (p:int))
          (m:num))
          ((int_pow:int->num->int) ((int_abs:int->int) (q:int))
          (n:num)) [12] by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC
  [INT_DIVIDES_POW_LE;
  INT_PRIME_GE_2;
  INT_PRIME_DIVPOW;
  INT_ABS_ABS;
  INT_PRIME_ABS;
  INT_DIVIDES_POW2;
  INT_DIVIDES_PRIME_PRIME]),4,3,8;
      (int_divides:int->int->bool)
      ((int_pow:int->num->int) ((int_abs:int->int) (p:int)) (m:num))
      ((int_pow:int->num->int) ((int_abs:int->int) (q:int)) (n:num)) =
      ((int_abs:int->int) (p:int) = (int_abs:int->int) (q:int) /\
       (m:num) <= (n:num)) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (EQ_TAC),4,3,8,9,12;
      (int_divides:int->int->bool)
      ((int_abs:int->int) ((int_pow:int->num->int) (p:int) (m:num)))
      ((int_abs:int->int) ((int_pow:int->num->int) (q:int) (n:num))) =
      ((int_abs:int->int) (p:int) = (int_abs:int->int) (q:int) /\
       (m:num) <= (n:num)) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INT_ABS_POW]),4,3,8,13;
      (int_divides:int->int->bool)
      ((int_abs:int->int) ((int_pow:int->num->int) (p:int) (m:num)))
      ((int_pow:int->num->int) (q:int) (n:num)) =
      ((int_abs:int->int) (p:int) = (int_abs:int->int) (q:int) /\
       (m:num) <= (n:num)) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM INT_DIVIDES_RABS]),4,3,8,14;
      (int_divides:int->int->bool)
      ((int_pow:int->num->int) (p:int) (m:num))
      ((int_pow:int->num->int) (q:int) (n:num)) =
      ((int_abs:int->int) (p:int) = (int_abs:int->int) (q:int) /\
       (m:num) <= (n:num)) [16]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM INT_DIVIDES_LABS]),4,3,8,15;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [INT_POW; INT_DIVIDES_1]),4,3,8,16;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "m = 0")),4,3,5,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let INT_EQ_PRIME_POW_ABS = Miz3_inline.prove
 (`!p q m n. int_prime p /\ int_prime q
             ==> (abs p pow m = abs q pow n <=>
                  m = 0 /\ n = 0 \/ abs p = abs q /\ m = n)`,
  ("@binding:Library/integer.ml:1238:4:INT_EQ_PRIME_POW_ABS:0", {miz|!(p:int) (q:int) (m:num) (n:num).
    (int_prime:int->bool) (p:int) /\ (int_prime:int->bool) (q:int)
    ==> ((int_pow:int->num->int) ((int_abs:int->int) (p:int)) (m:num) =
         (int_pow:int->num->int) ((int_abs:int->int) (q:int)) (n:num)) =
        ((m:num) = 0 /\ (n:num) = 0 \/
         (int_abs:int->int) (p:int) = (int_abs:int->int) (q:int) /\
         (m:num) = (n:num)) [1]
proof
  !(p:int) (q:int) (m:num) (n:num).
      (int_prime:int->bool) (q:int)
      ==> (int_prime:int->bool) (p:int)
      ==> ((int_pow:int->num->int) ((int_abs:int->int) (p:int)) (m:num) =
           (int_pow:int->num->int) ((int_abs:int->int) (q:int)) (n:num)) =
          ((m:num) = 0 /\ (n:num) = 0 \/
           (int_abs:int->int) (p:int) = (int_abs:int->int) (q:int) /\
           (m:num) = (n:num)) [2]
  proof
    let p q be int;
    let m n be num;
    assume (int_prime:int->bool) (q:int) [3];
    assume (int_prime:int->bool) (p:int) [4];
    (int_abs:int->int) (p:int) = (int_abs:int->int) (q:int)
    ==> (((m:num) = 0 \/
          (int_abs:int->int) (p:int) = (int_abs:int->int) (q:int) /\
          (m:num) <= (n:num)) /\
         ((n:num) = 0 \/
          (int_abs:int->int) (q:int) = (int_abs:int->int) (p:int) /\
          (n:num) <= (m:num))) =
        ((m:num) = 0 /\ (n:num) = 0 \/
         (int_abs:int->int) (p:int) = (int_abs:int->int) (q:int) /\
         (m:num) = (n:num)) [5]
    proof
      assume (int_abs:int->int) (p:int) = (int_abs:int->int) (q:int) [6];
      (((m:num) = 0 \/ (m:num) <= (n:num)) /\
       ((n:num) = 0 \/ (n:num) <= (m:num))) =
      ((m:num) = 0 /\ (n:num) = 0 \/ (m:num) = (n:num)) [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),4,3,6;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,6,7;
    ~((int_abs:int->int) (p:int) = (int_abs:int->int) (q:int))
    ==> (((m:num) = 0 \/
          (int_abs:int->int) (p:int) = (int_abs:int->int) (q:int) /\
          (m:num) <= (n:num)) /\
         ((n:num) = 0 \/
          (int_abs:int->int) (q:int) = (int_abs:int->int) (p:int) /\
          (n:num) <= (m:num))) =
        ((m:num) = 0 /\ (n:num) = 0 \/
         (int_abs:int->int) (p:int) = (int_abs:int->int) (q:int) /\
         (m:num) = (n:num)) [8]
    proof
      assume ~((int_abs:int->int) (p:int) = (int_abs:int->int) (q:int)) [9];
    qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),4,3,9;
    (((m:num) = 0 \/
      (int_abs:int->int) (p:int) = (int_abs:int->int) (q:int) /\
      (m:num) <= (n:num)) /\
     ((n:num) = 0 \/
      (int_abs:int->int) (q:int) = (int_abs:int->int) (p:int) /\
      (n:num) <= (m:num))) =
    ((m:num) = 0 /\ (n:num) = 0 \/
     (int_abs:int->int) (p:int) = (int_abs:int->int) (q:int) /\
     (m:num) = (n:num)) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "abs p = abs q")),4,3,5,8;
    ((int_divides:int->int->bool)
     ((int_pow:int->num->int) (p:int) (m:num))
     ((int_pow:int->num->int) (q:int) (n:num)) /\
     (int_divides:int->int->bool)
     ((int_pow:int->num->int) (q:int) (n:num))
     ((int_pow:int->num->int) (p:int) (m:num))) =
    ((m:num) = 0 /\ (n:num) = 0 \/
     (int_abs:int->int) (p:int) = (int_abs:int->int) (q:int) /\
     (m:num) = (n:num)) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [INT_DIVIDES_PRIME_POW_LE; INT_PRIME_ABS]),4,3,10;
    ((int_abs:int->int) ((int_pow:int->num->int) (p:int) (m:num)) =
     (int_abs:int->int) ((int_pow:int->num->int) (q:int) (n:num))) =
    ((m:num) = 0 /\ (n:num) = 0 \/
     (int_abs:int->int) (p:int) = (int_abs:int->int) (q:int) /\
     (m:num) = (n:num)) [12]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM INT_DIVIDES_ANTISYM_ABS]),4,3,11;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM INT_ABS_POW]),4,3,12;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let INT_EQ_PRIME_POW_POS = Miz3_inline.prove
 (`!p q m n. int_prime p /\ int_prime q /\ &0 <= p /\ &0 <= q
             ==> (p pow m = q pow n <=>
                  m = 0 /\ n = 0 \/ p = q /\ m = n)`,
  ("@binding:Library/integer.ml:1247:4:INT_EQ_PRIME_POW_POS:0", {miz|!(p:int) (q:int) (m:num) (n:num).
    (int_prime:int->bool) (p:int) /\
    (int_prime:int->bool) (q:int) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0) (p:int) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0) (q:int)
    ==> ((int_pow:int->num->int) (p:int) (m:num) =
         (int_pow:int->num->int) (q:int) (n:num)) =
        ((m:num) = 0 /\ (n:num) = 0 \/
         (p:int) = (q:int) /\ (m:num) = (n:num)) [1]
proof
  !(p:int) (q:int) (m:num) (n:num).
      (int_le:int->int->bool) ((int_of_num:num->int)0) (q:int)
      ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (p:int)
      ==> (int_prime:int->bool) (q:int)
      ==> (int_prime:int->bool) (p:int)
      ==> ((int_pow:int->num->int) (p:int) (m:num) =
           (int_pow:int->num->int) (q:int) (n:num)) =
          ((m:num) = 0 /\ (n:num) = 0 \/
           (p:int) = (q:int) /\ (m:num) = (n:num)) [2]
  proof
    let p q be int;
    let m n be num;
    assume (int_le:int->int->bool) ((int_of_num:num->int)0) (q:int) [3];
    assume (int_le:int->int->bool) ((int_of_num:num->int)0) (p:int) [4];
    assume (int_prime:int->bool) (q:int) [5];
    assume (int_prime:int->bool) (p:int) [6];
    ((int_prime:int->bool) (p:int) /\ (int_prime:int->bool) (q:int)
     ==> ((int_pow:int->num->int) ((int_abs:int->int) (p:int)) (m:num) =
          (int_pow:int->num->int) ((int_abs:int->int) (q:int)) (n:num)) =
         ((m:num) = 0 /\ (n:num) = 0 \/
          (int_abs:int->int) (p:int) = (int_abs:int->int) (q:int) /\
          (m:num) = (n:num)))
    ==> ((int_pow:int->num->int) (p:int) (m:num) =
         (int_pow:int->num->int) (q:int) (n:num)) =
        ((m:num) = 0 /\ (n:num) = 0 \/
         (p:int) = (q:int) /\ (m:num) = (n:num)) [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [INT_ABS]),6,5,4,3;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "p:int";
     parse_term "q:int";
     parse_term "m:num";
     parse_term "n:num"] INT_EQ_PRIME_POW_ABS)),6,5,4,3,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let INT_DIVIDES_FACT_PRIME = Miz3_inline.prove
 (`!p. int_prime p ==> !n. p divides &(FACT n) <=> abs p <= &n`,
  ("@binding:Library/integer.ml:1255:4:INT_DIVIDES_FACT_PRIME:0", {miz|!(p:int).
    (int_prime:int->bool) (p:int)
    ==> (!(n:num).
             (int_divides:int->int->bool) (p:int)
             ((int_of_num:num->int)((FACT:num->num) (n:num))) =
             (int_le:int->int->bool) ((int_abs:int->int) (p:int))
             ((int_of_num:num->int)(n:num))) [1]
proof
  let p be int;
  (int_prime:int->bool) (p:int)
  ==> (!(n:num).
           (int_divides:int->int->bool) (p:int)
           ((int_of_num:num->int)((FACT:num->num) (n:num))) =
           (int_le:int->int->bool) ((int_abs:int->int) (p:int))
           ((int_of_num:num->int)(n:num))) [2]
  proof
    assume (int_prime:int->bool) (p:int) [3];
    (int_divides:int->int->bool) (p:int) ((int_of_num:num->int)1) =
    (p:int) =
    (int_of_num:num->int)0 [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [INT_DIVIDES_ONE; INT_PRIME_NEG; INT_PRIME_0; INT_PRIME_1]),3;
    (int_divides:int->int->bool) (p:int) ((int_of_num:num->int)1) =
    (int_le:int->int->bool) ((int_abs:int->int) (p:int))
    ((int_of_num:num->int)0) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_ARITH (parse_term "abs x <= &0 <=> x = &0")]),3,4;
    (int_divides:int->int->bool) (p:int)
    ((int_of_num:num->int)((FACT:num->num) 0)) =
    (int_le:int->int->bool) ((int_abs:int->int) (p:int))
    ((int_of_num:num->int)0) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FACT]),3,5;
    !(n:num).
        (int_divides:int->int->bool) (p:int)
        ((int_of_num:num->int)((FACT:num->num) (n:num))) =
        (int_le:int->int->bool) ((int_abs:int->int) (p:int))
        ((int_of_num:num->int)(n:num))
        ==> (int_divides:int->int->bool) (p:int)
            ((int_of_num:num->int)((FACT:num->num)
                                  ((SUC:num->num) (n:num)))) =
            (int_le:int->int->bool) ((int_abs:int->int) (p:int))
            ((int_of_num:num->int)((SUC:num->num) (n:num))) [7]
    proof
      let n be num;
      assume (int_divides:int->int->bool) (p:int)
             ((int_of_num:num->int)((FACT:num->num) (n:num))) =
             (int_le:int->int->bool) ((int_abs:int->int) (p:int))
             ((int_of_num:num->int)(n:num)) [8];
      ((int_divides:int->int->bool) (p:int)
       ((int_add:int->int->int) ((int_of_num:num->int)(n:num))
       ((int_of_num:num->int)1)) \/
       (int_le:int->int->bool) ((int_abs:int->int) (p:int))
       ((int_of_num:num->int)(n:num))) =
      (int_le:int->int->bool) ((int_abs:int->int) (p:int))
      ((int_add:int->int->int) ((int_of_num:num->int)(n:num))
      ((int_of_num:num->int)1)) [9] by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC
  [INT_DIVIDES_LE;
  INT_ARITH (parse_term "x <= n ==> x <= n + &1");
  INT_DIVIDES_REFL;
  INT_DIVIDES_LABS;
  INT_ARITH (parse_term "p <= n + &1 ==> p <= n \\/ p = n + &1");
  INT_ARITH (parse_term "~(&n + &1 = &0)");
  INT_ARITH (parse_term "abs(&n + &1) = &n + &1")]),3,8;
      ((int_divides:int->int->bool) (p:int)
       ((int_of_num:num->int)((SUC:num->num) (n:num))) \/
       (int_le:int->int->bool) ((int_abs:int->int) (p:int))
       ((int_of_num:num->int)(n:num))) =
      (int_le:int->int->bool) ((int_abs:int->int) (p:int))
      ((int_of_num:num->int)((SUC:num->num) (n:num))) [10]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM INT_OF_NUM_SUC]),3,8,9;
      (int_divides:int->int->bool) (p:int)
      ((int_of_num:num->int)((SUC:num->num) (n:num) *
                             (FACT:num->num) (n:num))) =
      (int_le:int->int->bool) ((int_abs:int->int) (p:int))
      ((int_of_num:num->int)((SUC:num->num) (n:num))) [11]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [INT_PRIME_DIVPROD_EQ; GSYM INT_OF_NUM_MUL]),3,8,10;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FACT]),3,8,11;
  qed by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),3,6,7;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz}));;

(* ========================================================================= *)
(* Basic theory of divisibility, gcd, coprimality and primality (over N).    *)
(* ========================================================================= *)

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Elementary theory of divisibility                                         *)
(* ------------------------------------------------------------------------- *)

let DIVIDES_0 = Miz3_inline.prove
 (`!x. x divides 0`,
  ("@binding:Library/prime.ml:11:4:DIVIDES_0:0", {miz|!(x:num). (num_divides:num->num->bool) (x:num) 0 [1] by NUMBER_TAC;
|miz}));;

let DIVIDES_ZERO = Miz3_inline.prove
 (`!x. 0 divides x <=> x = 0`,
  ("@binding:Library/prime.ml:15:4:DIVIDES_ZERO:0", {miz|!(x:num). (num_divides:num->num->bool) 0 (x:num) = (x:num) = 0 [1] by NUMBER_TAC;
|miz}));;

let DIVIDES_1 = Miz3_inline.prove
 (`!x. 1 divides x`,
  ("@binding:Library/prime.ml:19:4:DIVIDES_1:0", {miz|!(x:num). (num_divides:num->num->bool) 1 (x:num) [1] by NUMBER_TAC;
|miz}));;

let DIVIDES_REFL = Miz3_inline.prove
 (`!x. x divides x`,
  ("@binding:Library/prime.ml:23:4:DIVIDES_REFL:0", {miz|!(x:num). (num_divides:num->num->bool) (x:num) (x:num) [1] by NUMBER_TAC;
|miz}));;

let DIVIDES_TRANS = Miz3_inline.prove
 (`!a b c. a divides b /\ b divides c ==> a divides c`,
  ("@binding:Library/prime.ml:27:4:DIVIDES_TRANS:0", {miz|!(a:num) (b:num) (c:num).
    (num_divides:num->num->bool) (a:num) (b:num) /\
    (num_divides:num->num->bool) (b:num) (c:num)
    ==> (num_divides:num->num->bool) (a:num) (c:num) [1] by NUMBER_TAC;
|miz}));;

let DIVIDES_ADD = Miz3_inline.prove
 (`!d a b. d divides a /\ d divides b ==> d divides (a + b)`,
  ("@binding:Library/prime.ml:31:4:DIVIDES_ADD:0", {miz|!(d:num) (a:num) (b:num).
    (num_divides:num->num->bool) (d:num) (a:num) /\
    (num_divides:num->num->bool) (d:num) (b:num)
    ==> (num_divides:num->num->bool) (d:num) ((a:num) + (b:num)) [1] by NUMBER_TAC;
|miz}));;

let DIVIDES_SUB_EQ = Miz3_inline.prove
 (`!d a b. d divides (a - b) <=> a < b \/ (a == b) (mod d)`,
  ("@binding:Library/prime.ml:35:4:DIVIDES_SUB_EQ:0", {miz|!(d:num) (a:num) (b:num).
    (num_divides:num->num->bool) (d:num) ((a:num) - (b:num)) =
    ((a:num) < (b:num) \/
     ((a:num) == (b:num)) ((num_mod:num->num->num->bool) (d:num))) [1]
proof
  !(a:num) (b:num) (d:num).
      (num_divides:num->num->bool) (d:num) ((a:num) - (b:num)) =
      ((a:num) < (b:num) \/
       ((a:num) == (b:num)) ((num_mod:num->num->num->bool) (d:num))) [2]
  proof
    let a b d be num;
    (a:num) < (b:num) /\ (a:num) - (b:num) = 0
    ==> (num_divides:num->num->bool) (d:num) 0 [3] by NUMBER_TAC;
    (a:num) < (b:num) /\ (a:num) - (b:num) = 0
    ==> (num_divides:num->num->bool) (d:num) ((a:num) - (b:num)) =
        ((a:num) < (b:num) \/
         ((a:num) == (b:num)) ((num_mod:num->num->num->bool) (d:num))) [4]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC []),3;
    ~((a:num) < (b:num)) /\ (a:num) - (b:num) + (b:num) = (a:num)
    ==> (num_divides:num->num->bool) (d:num) ((a:num) - (b:num)) =
        ((a:num) == (b:num)) ((num_mod:num->num->num->bool) (d:num)) [5]
      by NUMBER_TAC;
    ~((a:num) < (b:num)) /\ (a:num) - (b:num) + (b:num) = (a:num)
    ==> (num_divides:num->num->bool) (d:num) ((a:num) - (b:num)) =
        ((a:num) < (b:num) \/
         ((a:num) == (b:num)) ((num_mod:num->num->num->bool) (d:num))) [6]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC []),5;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (DISJ_CASES_THEN MP_TAC
  (ARITH_RULE
     (parse_term "a < b /\\ a - b = 0 \\/ ~(a < b) /\\ (a - b) + b = a"))),4,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let DIVIDES_SUB = Miz3_inline.prove
 (`!d a b. d divides a /\ d divides b ==> d divides (a - b)`,
  ("@binding:Library/prime.ml:42:4:DIVIDES_SUB:0", {miz|!(d:num) (a:num) (b:num).
    (num_divides:num->num->bool) (d:num) (a:num) /\
    (num_divides:num->num->bool) (d:num) (b:num)
    ==> (num_divides:num->num->bool) (d:num) ((a:num) - (b:num)) [1]
proof
  !(d:num) (a:num) (b:num).
      (num_divides:num->num->bool) (d:num) (b:num)
      ==> (num_divides:num->num->bool) (d:num) (a:num)
      ==> (num_divides:num->num->bool) (d:num) ((a:num) - (b:num)) [2]
  proof
    let d a b be num;
    assume (num_divides:num->num->bool) (d:num) (b:num) [3];
    assume (num_divides:num->num->bool) (d:num) (a:num) [4];
    (num_divides:num->num->bool) (d:num) (a:num)
    ==> (num_divides:num->num->bool) (d:num) (b:num)
    ==> ((a:num) == (b:num)) ((num_mod:num->num->num->bool) (d:num)) [5]
      by NUMBER_TAC;
    ((a:num) == (b:num)) ((num_mod:num->num->num->bool) (d:num)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),4,3,5;
    (a:num) < (b:num) \/
    ((a:num) == (b:num)) ((num_mod:num->num->num->bool) (d:num)) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISJ2_TAC),4,3,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [DIVIDES_SUB_EQ]),4,3,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let DIVIDES_SUB_1 = Miz3_inline.prove
 (`!d n. d divides n - 1 <=> n = 0 \/ (n == 1) (mod d)`,
  ("@binding:Library/prime.ml:47:4:DIVIDES_SUB_1:0", {miz|!(d:num) (n:num).
    (num_divides:num->num->bool) (d:num) ((n:num) - 1) =
    ((n:num) = 0 \/
     ((n:num) == 1) ((num_mod:num->num->num->bool) (d:num))) [1] by REWRITE_TAC [DIVIDES_SUB_EQ; ARITH_RULE (parse_term "n < 1 <=> n = 0")];
|miz}));;

let DIVIDES_LMUL = Miz3_inline.prove
 (`!d a x. d divides a ==> d divides (x * a)`,
  ("@binding:Library/prime.ml:51:4:DIVIDES_LMUL:0", {miz|!(d:num) (a:num) (x:num).
    (num_divides:num->num->bool) (d:num) (a:num)
    ==> (num_divides:num->num->bool) (d:num) ((x:num) * (a:num)) [1] by NUMBER_TAC;
|miz}));;

let DIVIDES_RMUL = Miz3_inline.prove
 (`!d a x. d divides a ==> d divides (a * x)`,
  ("@binding:Library/prime.ml:55:4:DIVIDES_RMUL:0", {miz|!(d:num) (a:num) (x:num).
    (num_divides:num->num->bool) (d:num) (a:num)
    ==> (num_divides:num->num->bool) (d:num) ((a:num) * (x:num)) [1] by NUMBER_TAC;
|miz}));;

let DIVIDES_ADD_REVR = Miz3_inline.prove
 (`!d a b. d divides a /\ d divides (a + b) ==> d divides b`,
  ("@binding:Library/prime.ml:59:4:DIVIDES_ADD_REVR:0", {miz|!(d:num) (a:num) (b:num).
    (num_divides:num->num->bool) (d:num) (a:num) /\
    (num_divides:num->num->bool) (d:num) ((a:num) + (b:num))
    ==> (num_divides:num->num->bool) (d:num) (b:num) [1] by NUMBER_TAC;
|miz}));;

let DIVIDES_ADD_REVL = Miz3_inline.prove
 (`!d a b. d divides b /\ d divides (a + b) ==> d divides a`,
  ("@binding:Library/prime.ml:63:4:DIVIDES_ADD_REVL:0", {miz|!(d:num) (a:num) (b:num).
    (num_divides:num->num->bool) (d:num) (b:num) /\
    (num_divides:num->num->bool) (d:num) ((a:num) + (b:num))
    ==> (num_divides:num->num->bool) (d:num) (a:num) [1] by NUMBER_TAC;
|miz}));;

let DIVIDES_MUL_L = Miz3_inline.prove
 (`!a b c. a divides b ==> (c * a) divides (c * b)`,
  ("@binding:Library/prime.ml:67:4:DIVIDES_MUL_L:0", {miz|!(a:num) (b:num) (c:num).
    (num_divides:num->num->bool) (a:num) (b:num)
    ==> (num_divides:num->num->bool) ((c:num) * (a:num))
        ((c:num) * (b:num)) [1] by NUMBER_TAC;
|miz}));;

let DIVIDES_MUL_R = Miz3_inline.prove
 (`!a b c. a divides b ==> (a * c) divides (b * c)`,
  ("@binding:Library/prime.ml:71:4:DIVIDES_MUL_R:0", {miz|!(a:num) (b:num) (c:num).
    (num_divides:num->num->bool) (a:num) (b:num)
    ==> (num_divides:num->num->bool) ((a:num) * (c:num))
        ((b:num) * (c:num)) [1] by NUMBER_TAC;
|miz}));;

let DIVIDES_LMUL2 = Miz3_inline.prove
 (`!d a x. (x * d) divides a ==> d divides a`,
  ("@binding:Library/prime.ml:75:4:DIVIDES_LMUL2:0", {miz|!(d:num) (a:num) (x:num).
    (num_divides:num->num->bool) ((x:num) * (d:num)) (a:num)
    ==> (num_divides:num->num->bool) (d:num) (a:num) [1] by NUMBER_TAC;
|miz}));;

let DIVIDES_RMUL2 = Miz3_inline.prove
 (`!d a x. (d * x) divides a ==> d divides a`,
  ("@binding:Library/prime.ml:79:4:DIVIDES_RMUL2:0", {miz|!(d:num) (a:num) (x:num).
    (num_divides:num->num->bool) ((d:num) * (x:num)) (a:num)
    ==> (num_divides:num->num->bool) (d:num) (a:num) [1] by NUMBER_TAC;
|miz}));;

let DIVIDES_CMUL2 = Miz3_inline.prove
 (`!a b c. (c * a) divides (c * b) /\ ~(c = 0) ==> a divides b`,
  ("@binding:Library/prime.ml:83:4:DIVIDES_CMUL2:0", {miz|!(a:num) (b:num) (c:num).
    (num_divides:num->num->bool) ((c:num) * (a:num))
    ((c:num) * (b:num)) /\
    ~((c:num) = 0)
    ==> (num_divides:num->num->bool) (a:num) (b:num) [1] by NUMBER_TAC;
|miz}));;

let DIVIDES_LMUL2_EQ = Miz3_inline.prove
 (`!a b c. ~(c = 0) ==> ((c * a) divides (c * b) <=> a divides b)`,
  ("@binding:Library/prime.ml:87:4:DIVIDES_LMUL2_EQ:0", {miz|!(a:num) (b:num) (c:num).
    ~((c:num) = 0)
    ==> (num_divides:num->num->bool) ((c:num) * (a:num))
        ((c:num) * (b:num)) =
        (num_divides:num->num->bool) (a:num) (b:num) [1] by NUMBER_TAC;
|miz}));;

let DIVIDES_RMUL2_EQ = Miz3_inline.prove
 (`!a b c. ~(c = 0) ==> ((a * c) divides (b * c) <=> a divides b)`,
  ("@binding:Library/prime.ml:91:4:DIVIDES_RMUL2_EQ:0", {miz|!(a:num) (b:num) (c:num).
    ~((c:num) = 0)
    ==> (num_divides:num->num->bool) ((a:num) * (c:num))
        ((b:num) * (c:num)) =
        (num_divides:num->num->bool) (a:num) (b:num) [1] by NUMBER_TAC;
|miz}));;

let DIVIDES_EQ_ZERO = Miz3_inline.prove
 (`!p n. n < p ==> (p divides n <=> n = 0)`,
  ("@binding:Library/prime.ml:95:4:DIVIDES_EQ_ZERO:0", {miz|!(p:num) (n:num).
    (n:num) < (p:num)
    ==> (num_divides:num->num->bool) (p:num) (n:num) = (n:num) = 0 [1] by MESON_TAC [DIVIDES_0; DIVIDES_LE_STRONG; NOT_LE; LT];
|miz}));;

let DIVIDES_CASES = Miz3_inline.prove
 (`!m n. n divides m ==> m = 0 \/ m = n \/ 2 * n <= m`,
  ("@binding:Library/prime.ml:99:4:DIVIDES_CASES:0", {miz|!(m:num) (n:num).
    (num_divides:num->num->bool) (n:num) (m:num)
    ==> (m:num) = 0 \/ (m:num) = (n:num) \/ 2 * (n:num) <= (m:num) [1]
proof
  !(m:num) (n:num) (x:num).
      (m:num) = (n:num) * (x:num)
      ==> ((n:num) = 0 \/ (x:num) = 0) \/
          ((n:num) = 0 \/ (x:num) = 1) \/
          (n:num) = 0 \/
          2 <= (x:num) [2] by ARITH_TAC;
  !(m:num) (n:num) (x:num).
      (m:num) = (n:num) * (x:num)
      ==> (n:num) * (x:num) = 0 \/
          (n:num) * (x:num) = (n:num) * 1 \/
          (n:num) * 2 <= (n:num) * (x:num) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MULT_EQ_0; EQ_MULT_LCANCEL; LE_MULT_LCANCEL]),2;
  !(m:num) (n:num).
      (num_divides:num->num->bool) (n:num) (m:num)
      ==> (m:num) = 0 \/
          (m:num) = (n:num) * 1 \/
          (n:num) * 2 <= (m:num) [4]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [divides; LEFT_IMP_EXISTS_THM]),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [ARITH_RULE
     (parse_term "m = n \\/ 2 * n <= m <=> m = n * 1 \\/ n * 2 <= m")]),4;
|miz}));;

let DIVIDES_DIV_NOT = Miz3_inline.prove
 (`!n x q r. x = q * n + r /\ 0 < r /\ r < n ==> ~(n divides x)`,
  ("@binding:Library/prime.ml:105:4:DIVIDES_DIV_NOT:0", {miz|!(n:num) (x:num) (q:num) (r:num).
    (x:num) = (q:num) * (n:num) + (r:num) /\
    0 < (r:num) /\
    (r:num) < (n:num)
    ==> ~(num_divides:num->num->bool) (n:num) (x:num) [1]
proof
  !(x:num) (q:num) (n:num) (r:num).
      (num_divides:num->num->bool) (n:num) (r:num)
      ==> (r:num) < (n:num)
      ==> 0 < (r:num)
      ==> (x:num) = (q:num) * (n:num) + (r:num)
      ==> (F:bool) [2]
  proof
    let x q n r be num;
    assume (num_divides:num->num->bool) (n:num) (r:num) [3];
    assume (r:num) < (n:num) [4];
    assume 0 < (r:num) [5];
    assume (x:num) = (q:num) * (n:num) + (r:num) [6];
    (n:num) <= (r:num) \/ (r:num) = 0 ==> (F:bool) [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_ARITH_TAC),6,5,4;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (MATCH_MP DIVIDES_LE))),6,5,4,3,7;
  !(n:num) (x:num) (q:num) (r:num).
      (x:num) = (q:num) * (n:num) + (r:num) /\
      0 < (r:num) /\
      (r:num) < (n:num)
      ==> ~(num_divides:num->num->bool) (n:num) (r:num) [8]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [NUMBER_RULE (parse_term "n divides (q * n + r) <=> n divides r")]),8;
|miz}));;

let DIVIDES_MUL2 = Miz3_inline.prove
 (`!a b c d. a divides b /\ c divides d ==> (a * c) divides (b * d)`,
  ("@binding:Library/prime.ml:111:4:DIVIDES_MUL2:0", {miz|!(a:num) (b:num) (c:num) (d:num).
    (num_divides:num->num->bool) (a:num) (b:num) /\
    (num_divides:num->num->bool) (c:num) (d:num)
    ==> (num_divides:num->num->bool) ((a:num) * (c:num))
        ((b:num) * (d:num)) [1] by NUMBER_TAC;
|miz}));;

let DIVIDES_EXP = Miz3_inline.prove
 (`!x y n. x divides y ==> (x EXP n) divides (y EXP n)`,
  ("@binding:Library/prime.ml:115:4:DIVIDES_EXP:0", {miz|!(x:num) (y:num) (n:num).
    (num_divides:num->num->bool) (x:num) (y:num)
    ==> (num_divides:num->num->bool) ((x:num) EXP (n:num))
        ((y:num) EXP (n:num)) [1]
proof
  let x y n be num;
  !(d:num).
      ?(x':num).
          ((x:num) * (d:num)) EXP (n:num) =
          (x:num) EXP (n:num) * (x':num) [2]
  proof
    let d be num;
    ((x:num) * (d:num)) EXP (n:num) = (x:num) EXP (n:num) * (d:num) EXP (n:num) [3]
      by MATCH_ACCEPT_TAC MULT_EXP;
  qed by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "d EXP n")),3;
  (?(x':num). (y:num) = (x:num) * (x':num))
  ==> (?(x':num). (y:num) EXP (n:num) = (x:num) EXP (n:num) * (x':num)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:num") SUBST1_TAC)),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [divides]),4;
|miz}));;

let DIVIDES_EXP2 = Miz3_inline.prove
 (`!n x y. ~(n = 0) /\ (x EXP n) divides y ==> x divides y`,
  ("@binding:Library/prime.ml:121:4:DIVIDES_EXP2:0", {miz|!(n:num) (x:num) (y:num).
    ~((n:num) = 0) /\
    (num_divides:num->num->bool) ((x:num) EXP (n:num)) (y:num)
    ==> (num_divides:num->num->bool) (x:num) (y:num) [1]
proof
  !(x:num) (y:num).
      ~(0 = 0) /\ (num_divides:num->num->bool) ((x:num) EXP 0) (y:num)
      ==> (num_divides:num->num->bool) (x:num) (y:num) [2]
    by REWRITE_TAC [NOT_SUC; EXP];
  !(n:num).
      (!(x:num) (y:num).
           ~((n:num) = 0) /\
           (num_divides:num->num->bool) ((x:num) EXP (n:num)) (y:num)
           ==> (num_divides:num->num->bool) (x:num) (y:num))
      ==> (!(x:num) (y:num).
               ~((SUC:num->num) (n:num) = 0) /\
               (num_divides:num->num->bool)
               ((x:num) EXP (SUC:num->num) (n:num))
               (y:num)
               ==> (num_divides:num->num->bool) (x:num) (y:num)) [3]
  proof
    let n be num;
    assume !(x:num) (y:num).
               ~((n:num) = 0) /\
               (num_divides:num->num->bool) ((x:num) EXP (n:num))
               (y:num)
               ==> (num_divides:num->num->bool) (x:num) (y:num) [4];
    !(x:num) (y:num).
        (num_divides:num->num->bool) ((x:num) * (x:num) EXP (n:num))
        (y:num)
        ==> (num_divides:num->num->bool) (x:num) (y:num) [5]
      by MIZ3_HOL_CONTEXT [""] (NUMBER_TAC),4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NOT_SUC; EXP]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let DIVIDES_EXP_LE_IMP = Miz3_inline.prove
 (`!p m n. m <= n ==> (p EXP m) divides (p EXP n)`,
  ("@binding:Library/prime.ml:125:4:DIVIDES_EXP_LE_IMP:0", {miz|!(p:num) (m:num) (n:num).
    (m:num) <= (n:num)
    ==> (num_divides:num->num->bool) ((p:num) EXP (m:num))
        ((p:num) EXP (n:num)) [1]
proof
  !(p:num) (m:num) (n:num) (d:num).
      (n:num) = (m:num) + (d:num)
      ==> (num_divides:num->num->bool) ((p:num) EXP (m:num))
          ((p:num) EXP (m:num) * (p:num) EXP (d:num)) [2] by NUMBER_TAC;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [LE_EXISTS; LEFT_IMP_EXISTS_THM; EXP_ADD]),2;
|miz}));;

let DIVIDES_EXP_LE = Miz3_inline.prove
 (`!p m n. 2 <= p ==> ((p EXP m) divides (p EXP n) <=> m <= n)`,
  ("@binding:Library/prime.ml:129:4:DIVIDES_EXP_LE:0", {miz|!(p:num) (m:num) (n:num).
    2 <= (p:num)
    ==> (num_divides:num->num->bool) ((p:num) EXP (m:num))
        ((p:num) EXP (n:num)) =
        ((m:num) <= (n:num)) [1]
proof
  let p m n be num;
  assume 2 <= (p:num) [2];
  2 <= (p:num)
  ==> (if (p:num) = 0
       then (m:num) = 0 ==> (n:num) = 0
       else (p:num) = 1 \/ (m:num) <= (n:num)) \/
      (p:num) = 0 /\ ~((n:num) = 0)
  ==> (m:num) <= (n:num) [3] by ARITH_TAC;
  (if (p:num) = 0
   then (m:num) = 0 ==> (n:num) = 0
   else (p:num) = 1 \/ (m:num) <= (n:num)) \/
  (p:num) = 0 /\ ~((n:num) = 0)
  ==> (m:num) <= (n:num) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),2,3;
  (p:num) EXP (m:num) <= (p:num) EXP (n:num) \/ (p:num) EXP (n:num) = 0
  ==> (m:num) <= (n:num) [5]
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LE_EXP; EXP_EQ_0]),2,4;
  (num_divides:num->num->bool) ((p:num) EXP (m:num))
  ((p:num) EXP (n:num))
  ==> (m:num) <= (n:num) [6]
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP DIVIDES_LE))),2,5;
  !(d:num).
      (n:num) = (m:num) + (d:num)
      ==> (num_divides:num->num->bool) ((p:num) EXP (m:num))
          ((p:num) EXP (m:num) * (p:num) EXP (d:num)) [7]
    by MIZ3_HOL_CONTEXT [""] (NUMBER_TAC),2;
  (m:num) <= (n:num)
  ==> (num_divides:num->num->bool) ((p:num) EXP (m:num))
      ((p:num) EXP (n:num)) [8]
    by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [LE_EXISTS; LEFT_IMP_EXISTS_THM; EXP_ADD]),2,7;
qed by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),2,6,8;
|miz}));;

let DIVIDES_TRIVIAL_UPPERBOUND = Miz3_inline.prove
 (`!p n. ~(n = 0) /\ 2 <= p ==> ~((p EXP n) divides n)`,
  ("@binding:Library/prime.ml:136:4:DIVIDES_TRIVIAL_UPPERBOUND:0", {miz|!(p:num) (n:num).
    ~((n:num) = 0) /\ 2 <= (p:num)
    ==> ~(num_divides:num->num->bool) ((p:num) EXP (n:num)) (n:num) [1]
proof
  !(p:num) (n:num).
      (num_divides:num->num->bool) ((p:num) EXP (n:num)) (n:num)
      ==> 2 <= (p:num)
      ==> ~((n:num) = 0)
      ==> (F:bool) [2]
  proof
    let p n be num;
    assume (num_divides:num->num->bool) ((p:num) EXP (n:num)) (n:num) [3];
    assume 2 <= (p:num) [4];
    assume ~((n:num) = 0) [5];
    ~(0 = 0) ==> 2 EXP 0 <= (p:num) EXP 0 [6]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [EXP_MONO_LE; NOT_SUC]),4,3;
    !(n':num).
        (~((n':num) = 0) ==> 2 EXP (n':num) <= (p:num) EXP (n':num))
        ==> ~((SUC:num->num) (n':num) = 0)
        ==> 2 EXP (SUC:num->num) (n':num) <=
            (p:num) EXP (SUC:num->num) (n':num) [7]
    proof
      let n' be num;
      assume ~((n':num) = 0) ==> 2 EXP (n':num) <= (p:num) EXP (n':num) [8];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [EXP_MONO_LE; NOT_SUC]),4,3,8;
    !(n:num). ~((n:num) = 0) ==> 2 EXP (n:num) <= (p:num) EXP (n:num) [9]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (INDUCT_TAC),4,3,6,7;
    ~((n:num) = 0) ==> 2 EXP (n:num) <= (p:num) EXP (n:num) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),4,3,9;
    2 EXP (n:num) <= (p:num) EXP (n:num) [11]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(n = 0)")),5,4,3,10;
    (n:num) < 2 EXP (n:num) /\ 2 EXP (n:num) <= (p:num) EXP (n:num) [12]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LT_POW2_REFL]),5,4,3,11;
    ?(n':num). (n:num) < (n':num) /\ (n':num) <= (p:num) EXP (n:num) [13]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "2 EXP n")),5,4,3,12;
    (n:num) < (p:num) EXP (n:num) [14]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LTE_TRANS),5,4,3,13;
    (p:num) EXP (n:num) <= (n:num) \/ (n:num) = 0 ==> (F:bool) [15]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [NOT_LE]),5,4,3,14;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP DIVIDES_LE))),5,4,3,15;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let DIVIDES_FACT = Miz3_inline.prove
 (`!n p. 1 <= p /\ p <= n ==> p divides (FACT n)`,
  ("@binding:Library/prime.ml:144:4:DIVIDES_FACT:0", {miz|!(n:num) (p:num).
    1 <= (p:num) /\ (p:num) <= (n:num)
    ==> (num_divides:num->num->bool) (p:num) ((FACT:num->num) (n:num)) [1]
proof
  !(p:num).
      1 <= (p:num) /\ (p:num) = 0
      ==> (num_divides:num->num->bool) (p:num) 1 [2] by ARITH_TAC;
  !(p:num).
      1 <= (p:num) /\ (p:num) <= 0
      ==> (num_divides:num->num->bool) (p:num) ((FACT:num->num) 0) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FACT; LE]),2;
  !(n:num).
      (!(p:num).
           1 <= (p:num) /\ (p:num) <= (n:num)
           ==> (num_divides:num->num->bool) (p:num)
               ((FACT:num->num) (n:num)))
      ==> (!(p:num).
               1 <= (p:num) /\ (p:num) <= (SUC:num->num) (n:num)
               ==> (num_divides:num->num->bool) (p:num)
                   ((FACT:num->num) ((SUC:num->num) (n:num)))) [4]
  proof
    let n be num;
    assume !(p:num).
               1 <= (p:num) /\ (p:num) <= (n:num)
               ==> (num_divides:num->num->bool) (p:num)
                   ((FACT:num->num) (n:num)) [5];
    !(p:num).
        1 <= (p:num) /\
        ((p:num) = (SUC:num->num) (n:num) \/ (p:num) <= (n:num))
        ==> (num_divides:num->num->bool) (p:num)
            ((SUC:num->num) (n:num) * (FACT:num->num) (n:num)) [6]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [DIVIDES_LMUL; DIVIDES_RMUL; DIVIDES_REFL]),5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FACT; LE]),5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
|miz}));;

let DIVIDES_2 = Miz3_inline.prove
 (`!n. 2 divides n <=> EVEN(n)`,
  ("@binding:Library/prime.ml:149:4:DIVIDES_2:0", {miz|!(n:num).
    (num_divides:num->num->bool) 2 (n:num) = (EVEN:num->bool) (n:num) [1] by REWRITE_TAC [divides; EVEN_EXISTS];
|miz}));;

let DIVIDES_REXP_SUC = Miz3_inline.prove
 (`!x y n. x divides y ==> x divides (y EXP (SUC n))`,
  ("@binding:Library/prime.ml:153:4:DIVIDES_REXP_SUC:0", {miz|!(x:num) (y:num) (n:num).
    (num_divides:num->num->bool) (x:num) (y:num)
    ==> (num_divides:num->num->bool) (x:num)
        ((y:num) EXP (SUC:num->num) (n:num)) [1] by REWRITE_TAC [EXP; DIVIDES_RMUL];
|miz}));;

let DIVIDES_REXP = Miz3_inline.prove
 (`!x y n. x divides y /\ ~(n = 0) ==> x divides (y EXP n)`,
  ("@binding:Library/prime.ml:157:4:DIVIDES_REXP:0", {miz|!(x:num) (y:num) (n:num).
    (num_divides:num->num->bool) (x:num) (y:num) /\ ~((n:num) = 0)
    ==> (num_divides:num->num->bool) (x:num) ((y:num) EXP (n:num)) [1]
proof
  let x be num;
  !(y:num) (n:num).
      (num_divides:num->num->bool) (x:num) (y:num) /\ ~((n:num) = 0)
      ==> (num_divides:num->num->bool) (x:num) ((y:num) EXP (n:num)) [2]
  proof
    let y be num;
    (num_divides:num->num->bool) (x:num) (y:num) /\ ~(0 = 0)
    ==> (num_divides:num->num->bool) (x:num) ((y:num) EXP 0) [3]
      by SIMP_TAC [DIVIDES_REXP_SUC];
    !(n:num).
        ((num_divides:num->num->bool) (x:num) (y:num) /\ ~((n:num) = 0)
         ==> (num_divides:num->num->bool) (x:num) ((y:num) EXP (n:num)))
        ==> (num_divides:num->num->bool) (x:num) (y:num) /\
            ~((SUC:num->num) (n:num) = 0)
        ==> (num_divides:num->num->bool) (x:num)
            ((y:num) EXP (SUC:num->num) (n:num)) [4]
    proof
      let n be num;
      assume (num_divides:num->num->bool) (x:num) (y:num) /\
             ~((n:num) = 0)
             ==> (num_divides:num->num->bool) (x:num)
                 ((y:num) EXP (n:num)) [5];
    qed by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [DIVIDES_REXP_SUC]),5;
  qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let FINITE_DIVISORS = Miz3_inline.prove
 (`!n. ~(n = 0) ==> FINITE {d | d divides n}`,
  ("@binding:Library/prime.ml:161:4:FINITE_DIVISORS:0", {miz|!(n:num).
    ~((n:num) = 0)
    ==> (FINITE:(num->bool)->bool)
        {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)} [1]
proof
  let n be num;
  assume ~((n:num) = 0) [2];
  !(x:num).
      (num_divides:num->num->bool) (x:num) (n:num)
      ==> (x:num) <= (n:num) [3]
    by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [DIVIDES_LE]),2;
  {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)} SUBSET
  {(d:num) | (d:num) <= (n:num)} [4]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [SUBSET; IN_ELIM_THM]),2,3;
  ((((/\) :bool->bool->bool)
    ((FINITE :(num->bool)->bool)
     ((GSPEC :(num->bool)->num->bool)
      (\(v :num).
       (((?) :(num->bool)->bool)
        (\(d :num).
         ((((SETSPEC :num->bool->num->bool) (v :num))
           ((((<=) :num->num->bool) (d :num)) (n :num))) (d :num))))))))
   ((((SUBSET) :(num->bool)->(num->bool)->bool)
     ((GSPEC :(num->bool)->num->bool)
      (\(v :num).
       (((?) :(num->bool)->bool)
        (\(d :num).
         ((((SETSPEC :num->bool->num->bool) (v :num))
           (((num_divides :num->num->bool) (d :num)) (n :num)))
          (d :num)))))))
    ((GSPEC :(num->bool)->num->bool)
     (\(v :num).
      (((?) :(num->bool)->bool)
       (\(d :num).
        ((((SETSPEC :num->bool->num->bool) (v :num))
          ((((<=) :num->num->bool) (d :num)) (n :num))) (d :num)))))))) [5]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FINITE_NUMSEG_LE]),2,4;
  ?(t:num->bool).
      (FINITE:(num->bool)->bool) (t:num->bool) /\
      {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)} SUBSET
      (t:num->bool) [6]
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "{d:num | d <= n}")),2,5;
qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC FINITE_SUBSET),2,6;
|miz}));;

let FINITE_SPECIAL_DIVISORS = Miz3_inline.prove
 (`!n. ~(n = 0) ==> FINITE {d | P d /\ d divides n}`,
  ("@binding:Library/prime.ml:167:4:FINITE_SPECIAL_DIVISORS:0", {miz|parameter P be num->bool;
!(n:num).
    ~((n:num) = 0)
    ==> (FINITE:(num->bool)->bool)
        {(d:num) | (P:num->bool) (d:num) /\
                   (num_divides:num->num->bool) (d:num) (n:num)} [1]
proof
  let n be num;
  assume ~((n:num) = 0) [2];
  {(d:num) | (P:num->bool) (d:num) /\
             (num_divides:num->num->bool) (d:num) (n:num)} SUBSET
  {(d:num) | (num_divides:num->num->bool) (d:num) (n:num)} [3]
    by MIZ3_HOL_CONTEXT [""] (SET_TAC []),2;
  ((((/\) :bool->bool->bool)
    ((FINITE :(num->bool)->bool)
     ((GSPEC :(num->bool)->num->bool)
      (\(v :num).
       (((?) :(num->bool)->bool)
        (\(d :num).
         ((((SETSPEC :num->bool->num->bool) (v :num))
           (((num_divides :num->num->bool) (d :num)) (n :num)))
          (d :num))))))))
   ((((SUBSET) :(num->bool)->(num->bool)->bool)
     ((GSPEC :(num->bool)->num->bool)
      (\(v :num).
       (((?) :(num->bool)->bool)
        (\(d :num).
         ((((SETSPEC :num->bool->num->bool) (v :num))
           ((((/\) :bool->bool->bool) ((P :num->bool) (d :num)))
            (((num_divides :num->num->bool) (d :num)) (n :num))))
          (d :num)))))))
    ((GSPEC :(num->bool)->num->bool)
     (\(v :num).
      (((?) :(num->bool)->bool)
       (\(d :num).
        ((((SETSPEC :num->bool->num->bool) (v :num))
          (((num_divides :num->num->bool) (d :num)) (n :num)))
         (d :num)))))))) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [FINITE_DIVISORS]),2,3;
  ?(t:num->bool).
      (FINITE:(num->bool)->bool) (t:num->bool) /\
      {(d:num) | (P:num->bool) (d:num) /\
                 (num_divides:num->num->bool) (d:num) (n:num)} SUBSET
      (t:num->bool) [5]
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "{d | d divides n}")),2,4;
qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC FINITE_SUBSET),2,5;
|miz}));;

let DIVISORS_EQ = Miz3_inline.prove
 (`!m n. m = n <=> !d. d divides m <=> d divides n`,
  ("@binding:Library/prime.ml:173:4:DIVISORS_EQ:0", {miz|!(m:num) (n:num).
    ((m:num) = (n:num)) =
    (!(d:num).
         (num_divides:num->num->bool) (d:num) (m:num) =
         (num_divides:num->num->bool) (d:num) (n:num)) [1]
proof
  !(m:num) (n:num).
      ((num_divides:num->num->bool) (m:num) (n:num) /\
       (num_divides:num->num->bool) (n:num) (m:num)) =
      (!(d:num).
           (num_divides:num->num->bool) (d:num) (m:num) =
           (num_divides:num->num->bool) (d:num) (n:num)) [2]
    by MESON_TAC [DIVIDES_REFL; DIVIDES_TRANS];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM DIVIDES_ANTISYM]),2;
|miz}));;

let MULTIPLES_EQ = Miz3_inline.prove
 (`!m n. m = n <=> !d. m divides d <=> n divides d`,
  ("@binding:Library/prime.ml:178:4:MULTIPLES_EQ:0", {miz|!(m:num) (n:num).
    ((m:num) = (n:num)) =
    (!(d:num).
         (num_divides:num->num->bool) (m:num) (d:num) =
         (num_divides:num->num->bool) (n:num) (d:num)) [1]
proof
  !(m:num) (n:num).
      ((num_divides:num->num->bool) (m:num) (n:num) /\
       (num_divides:num->num->bool) (n:num) (m:num)) =
      (!(d:num).
           (num_divides:num->num->bool) (m:num) (d:num) =
           (num_divides:num->num->bool) (n:num) (d:num)) [2]
    by MESON_TAC [DIVIDES_REFL; DIVIDES_TRANS];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM DIVIDES_ANTISYM]),2;
|miz}));;

let DIVIDES_NSUM = Miz3_inline.prove
 (`!n f s. FINITE s /\ (!i. i IN s ==> n divides (f i))
           ==> n divides nsum s f`,
  ("@binding:Library/prime.ml:183:4:DIVIDES_NSUM:0", {miz|!(n:num) (f:?144041->num) (s:?144041->bool).
    (FINITE:(?144041->bool)->bool) (s:?144041->bool) /\
    (!(i:?144041).
         (i:?144041) IN (s:?144041->bool)
         ==> (num_divides:num->num->bool) (n:num)
             ((f:?144041->num) (i:?144041)))
    ==> (num_divides:num->num->bool) (n:num)
        ((nsum:(?144041->bool)->(?144041->num)->num) (s:?144041->bool)
        (f:?144041->num)) [1]
proof
  let n be num;
  !(f:?144041->num) (s:?144041->bool).
      (FINITE:(?144041->bool)->bool) (s:?144041->bool) /\
      (!(i:?144041).
           (i:?144041) IN (s:?144041->bool)
           ==> (num_divides:num->num->bool) (n:num)
               ((f:?144041->num) (i:?144041)))
      ==> (num_divides:num->num->bool) (n:num)
          ((nsum:(?144041->bool)->(?144041->num)->num)
           (s:?144041->bool)
          (f:?144041->num)) [2]
  proof
    let f be ?144041->num;
    ((!(i:?144041).
    (i:?144041) IN {}
    ==> (num_divides:num->num->bool) (n:num) ((f:?144041->num) (i:?144041)))
    ==> (num_divides:num->num->bool) (n:num)
    ((nsum:(?144041->bool)->(?144041->num)->num) {} (f:?144041->num))) /\
    (!(x:?144041) (s:?144041->bool).
    ((!(i:?144041).
     (i:?144041) IN (s:?144041->bool)
     ==> (num_divides:num->num->bool) (n:num)
         ((f:?144041->num) (i:?144041)))
    ==> (num_divides:num->num->bool) (n:num)
    ((nsum:(?144041->bool)->(?144041->num)->num) (s:?144041->bool)
    (f:?144041->num))) /\
    ~((x:?144041) IN (s:?144041->bool)) /\
    (FINITE:(?144041->bool)->bool) (s:?144041->bool)
    ==> (!(i:?144041).
        (i:?144041) IN (x:?144041) INSERT (s:?144041->bool)
        ==> (num_divides:num->num->bool) (n:num)
            ((f:?144041->num) (i:?144041)))
    ==> (num_divides:num->num->bool) (n:num)
    ((nsum:(?144041->bool)->(?144041->num)->num)
    ((x:?144041) INSERT (s:?144041->bool))
    (f:?144041->num))) [3]
      by ASM_SIMP_TAC [DIVIDES_0; NSUM_CLAUSES; FORALL_IN_INSERT; DIVIDES_ADD];
    !(s:?144041->bool).
        (FINITE:(?144041->bool)->bool) (s:?144041->bool)
        ==> (!(i:?144041).
                 (i:?144041) IN (s:?144041->bool)
                 ==> (num_divides:num->num->bool) (n:num)
                     ((f:?144041->num) (i:?144041)))
        ==> (num_divides:num->num->bool) (n:num)
            ((nsum:(?144041->bool)->(?144041->num)->num)
             (s:?144041->bool)
            (f:?144041->num)) [4]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ]),4;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Greatest common divisor.                                                  *)
(* ------------------------------------------------------------------------- *)

let DIVIDES_GCD = Miz3_inline.prove
 (`!a b d. d divides gcd(a,b) <=> d divides a /\ d divides b`,
  ("@binding:Library/prime.ml:194:4:DIVIDES_GCD:0", {miz|!(a:num) (b:num) (d:num).
    (num_divides:num->num->bool) (d:num)
    ((num_gcd:num#num->num) ((a:num),(b:num))) =
    ((num_divides:num->num->bool) (d:num) (a:num) /\
     (num_divides:num->num->bool) (d:num) (b:num)) [1] by NUMBER_TAC;
|miz}));;

let GCD_0 = Miz3_inline.prove
 (`(!a. gcd(0,a) = a) /\ (!a. gcd(a,0) = a)`,
  ("@binding:Library/prime.ml:198:4:GCD_0:0", {miz|(!(a:num). (num_gcd:num#num->num) (0,(a:num)) = (a:num)) /\
(!(a:num). (num_gcd:num#num->num) ((a:num),0) = (a:num)) [1] by NUMBER_TAC;
|miz}));;

let GCD_ZERO = Miz3_inline.prove
 (`!a b. gcd(a,b) = 0 <=> a = 0 /\ b = 0`,
  ("@binding:Library/prime.ml:202:4:GCD_ZERO:0", {miz|!(a:num) (b:num).
    ((num_gcd:num#num->num) ((a:num),(b:num)) = 0) =
    ((a:num) = 0 /\ (b:num) = 0) [1] by NUMBER_TAC;
|miz}));;

let GCD_REFL = Miz3_inline.prove
 (`!a. gcd(a,a) = a`,
  ("@binding:Library/prime.ml:206:4:GCD_REFL:0", {miz|!(a:num). (num_gcd:num#num->num) ((a:num),(a:num)) = (a:num) [1] by NUMBER_TAC;
|miz}));;

let GCD_1 = Miz3_inline.prove
  (`(!a. gcd(1,a) = 1) /\ (!a. gcd(a,1) = 1)`,
  ("@binding:Library/prime.ml:210:4:GCD_1:0", {miz|(!(a:num). (num_gcd:num#num->num) (1,(a:num)) = 1) /\
(!(a:num). (num_gcd:num#num->num) ((a:num),1) = 1) [1] by NUMBER_TAC;
|miz}));;

let GCD_MULTIPLE = Miz3_inline.prove
 (`!a b. gcd(b,a * b) = b`,
  ("@binding:Library/prime.ml:214:4:GCD_MULTIPLE:0", {miz|!(a:num) (b:num).
    (num_gcd:num#num->num) ((b:num),(a:num) * (b:num)) = (b:num) [1] by NUMBER_TAC;
|miz}));;

let GCD_ADD = Miz3_inline.prove
 (`(!a b. gcd(a + b,b) = gcd(a,b)) /\
   (!a b. gcd(b + a,b) = gcd(a,b)) /\
   (!a b. gcd(a,a + b) = gcd(a,b)) /\
   (!a b. gcd(a,b + a) = gcd(a,b))`,
  ("@binding:Library/prime.ml:218:4:GCD_ADD:0", {miz|(!(a:num) (b:num).
     (num_gcd:num#num->num) ((a:num) + (b:num),(b:num)) =
     (num_gcd:num#num->num) ((a:num),(b:num))) /\
(!(a:num) (b:num).
     (num_gcd:num#num->num) ((b:num) + (a:num),(b:num)) =
     (num_gcd:num#num->num) ((a:num),(b:num))) /\
(!(a:num) (b:num).
     (num_gcd:num#num->num) ((a:num),(a:num) + (b:num)) =
     (num_gcd:num#num->num) ((a:num),(b:num))) /\
(!(a:num) (b:num).
     (num_gcd:num#num->num) ((a:num),(b:num) + (a:num)) =
     (num_gcd:num#num->num) ((a:num),(b:num))) [1] by NUMBER_TAC;
|miz}));;

let GCD_SUB = Miz3_inline.prove
 (`(!a b. b <= a ==> gcd(a - b,b) = gcd(a,b)) /\
   (!a b. a <= b ==> gcd(a,b - a) = gcd(a,b))`,
  ("@binding:Library/prime.ml:225:4:GCD_SUB:0", {miz|(!(a:num) (b:num).
     (b:num) <= (a:num)
     ==> (num_gcd:num#num->num) ((a:num) - (b:num),(b:num)) =
         (num_gcd:num#num->num) ((a:num),(b:num))) /\
(!(a:num) (b:num).
     (a:num) <= (b:num)
     ==> (num_gcd:num#num->num) ((a:num),(b:num) - (a:num)) =
         (num_gcd:num#num->num) ((a:num),(b:num))) [1] by MESON_TAC [SUB_ADD; GCD_ADD];
|miz}));;

let DIVIDES_GCD_LEFT = Miz3_inline.prove
 (`!m n:num. m divides n <=> gcd(m,n) = m`,
  ("@binding:Library/prime.ml:230:4:DIVIDES_GCD_LEFT:0", {miz|!(m:num) (n:num).
    (num_divides:num->num->bool) (m:num) (n:num) =
    (num_gcd:num#num->num) ((m:num),(n:num)) =
    (m:num) [1] by NUMBER_TAC;
|miz}));;

let DIVIDES_GCD_RIGHT = Miz3_inline.prove
 (`!m n:num. n divides m <=> gcd(m,n) = n`,
  ("@binding:Library/prime.ml:234:4:DIVIDES_GCD_RIGHT:0", {miz|!(m:num) (n:num).
    (num_divides:num->num->bool) (n:num) (m:num) =
    (num_gcd:num#num->num) ((m:num),(n:num)) =
    (n:num) [1] by NUMBER_TAC;
|miz}));;

let GCD_COPRIME_LMUL = Miz3_inline.prove
 (`!a b c. coprime(a,b) ==> gcd(a * b,c) = gcd(a,c) * gcd(b,c)`,
  ("@binding:Library/prime.ml:238:4:GCD_COPRIME_LMUL:0", {miz|!(a:num) (b:num) (c:num).
    (num_coprime:num#num->bool) ((a:num),(b:num))
    ==> (num_gcd:num#num->num) ((a:num) * (b:num),(c:num)) =
        (num_gcd:num#num->num) ((a:num),(c:num)) *
        (num_gcd:num#num->num) ((b:num),(c:num)) [1] by NUMBER_TAC;
|miz}));;

let GCD_COPRIME_RMUL = Miz3_inline.prove
 (`!a b c. coprime(a,b) ==> gcd(c,a * b) = gcd(c,a) * gcd(c,b)`,
  ("@binding:Library/prime.ml:242:4:GCD_COPRIME_RMUL:0", {miz|!(a:num) (b:num) (c:num).
    (num_coprime:num#num->bool) ((a:num),(b:num))
    ==> (num_gcd:num#num->num) ((c:num),(a:num) * (b:num)) =
        (num_gcd:num#num->num) ((c:num),(a:num)) *
        (num_gcd:num#num->num) ((c:num),(b:num)) [1] by NUMBER_TAC;
|miz}));;

let DIVIDES_LMUL_GCD = Miz3_inline.prove
 (`(!d a b. d divides gcd(d,a) * b <=> d divides a * b) /\
   (!d a b. d divides gcd(a,d) * b <=> d divides a * b)`,
  ("@binding:Library/prime.ml:246:4:DIVIDES_LMUL_GCD:0", {miz|(!(d:num) (a:num) (b:num).
     (num_divides:num->num->bool) (d:num)
     ((num_gcd:num#num->num) ((d:num),(a:num)) * (b:num)) =
     (num_divides:num->num->bool) (d:num) ((a:num) * (b:num))) /\
(!(d:num) (a:num) (b:num).
     (num_divides:num->num->bool) (d:num)
     ((num_gcd:num#num->num) ((a:num),(d:num)) * (b:num)) =
     (num_divides:num->num->bool) (d:num) ((a:num) * (b:num))) [1] by NUMBER_TAC;
|miz}));;

let DIVIDES_RMUL_GCD = Miz3_inline.prove
 (`(!d a b. d divides a * gcd(d,b) <=> d divides a * b) /\
   (!d a b. d divides a * gcd(b,d) <=> d divides a * b)`,
  ("@binding:Library/prime.ml:251:4:DIVIDES_RMUL_GCD:0", {miz|(!(d:num) (a:num) (b:num).
     (num_divides:num->num->bool) (d:num)
     ((a:num) * (num_gcd:num#num->num) ((d:num),(b:num))) =
     (num_divides:num->num->bool) (d:num) ((a:num) * (b:num))) /\
(!(d:num) (a:num) (b:num).
     (num_divides:num->num->bool) (d:num)
     ((a:num) * (num_gcd:num#num->num) ((b:num),(d:num))) =
     (num_divides:num->num->bool) (d:num) ((a:num) * (b:num))) [1] by NUMBER_TAC;
|miz}));;

let GCD_MUL_COPRIME = Miz3_inline.prove
 (`(!a b c. coprime(a,b) ==> gcd(a,b * c) = gcd(a,c)) /\
   (!a b c. coprime(a,c) ==> gcd(a,b * c) = gcd(a,b)) /\
   (!a b c. coprime(b,c) ==> gcd(a,b * c) = gcd(a,b) * gcd(a,c)) /\
   (!a b c. coprime(a,c) ==> gcd(a * b,c) = gcd(b,c)) /\
   (!a b c. coprime(b,c) ==> gcd(a * b,c) = gcd(a,c)) /\
   (!a b c. coprime(a,b) ==> gcd(a * b,c) = gcd(a,c) * gcd(b,c))`,
  ("@binding:Library/prime.ml:256:4:GCD_MUL_COPRIME:0", {miz|(!(a:num) (b:num) (c:num).
     (num_coprime:num#num->bool) ((a:num),(b:num))
     ==> (num_gcd:num#num->num) ((a:num),(b:num) * (c:num)) =
         (num_gcd:num#num->num) ((a:num),(c:num))) /\
(!(a:num) (b:num) (c:num).
     (num_coprime:num#num->bool) ((a:num),(c:num))
     ==> (num_gcd:num#num->num) ((a:num),(b:num) * (c:num)) =
         (num_gcd:num#num->num) ((a:num),(b:num))) /\
(!(a:num) (b:num) (c:num).
     (num_coprime:num#num->bool) ((b:num),(c:num))
     ==> (num_gcd:num#num->num) ((a:num),(b:num) * (c:num)) =
         (num_gcd:num#num->num) ((a:num),(b:num)) *
         (num_gcd:num#num->num) ((a:num),(c:num))) /\
(!(a:num) (b:num) (c:num).
     (num_coprime:num#num->bool) ((a:num),(c:num))
     ==> (num_gcd:num#num->num) ((a:num) * (b:num),(c:num)) =
         (num_gcd:num#num->num) ((b:num),(c:num))) /\
(!(a:num) (b:num) (c:num).
     (num_coprime:num#num->bool) ((b:num),(c:num))
     ==> (num_gcd:num#num->num) ((a:num) * (b:num),(c:num)) =
         (num_gcd:num#num->num) ((a:num),(c:num))) /\
(!(a:num) (b:num) (c:num).
     (num_coprime:num#num->bool) ((a:num),(b:num))
     ==> (num_gcd:num#num->num) ((a:num) * (b:num),(c:num)) =
         (num_gcd:num#num->num) ((a:num),(c:num)) *
         (num_gcd:num#num->num) ((b:num),(c:num))) [1] by NUMBER_TAC;
|miz}));;

let GCD_SYM = Miz3_inline.prove
 (`!a b. gcd(a,b) = gcd(b,a)`,
  ("@binding:Library/prime.ml:265:4:GCD_SYM:0", {miz|!(a:num) (b:num).
    (num_gcd:num#num->num) ((a:num),(b:num)) =
    (num_gcd:num#num->num) ((b:num),(a:num)) [1] by NUMBER_TAC;
|miz}));;

let GCD_ASSOC = Miz3_inline.prove
 (`!a b c. gcd(a,gcd(b,c)) = gcd(gcd(a,b),c)`,
  ("@binding:Library/prime.ml:269:4:GCD_ASSOC:0", {miz|!(a:num) (b:num) (c:num).
    (num_gcd:num#num->num)
    ((a:num),(num_gcd:num#num->num) ((b:num),(c:num))) =
    (num_gcd:num#num->num)
    ((num_gcd:num#num->num) ((a:num),(b:num)),(c:num)) [1] by NUMBER_TAC;
|miz}));;

let GCD_LMUL = Miz3_inline.prove
 (`!a b c. gcd(c * a, c * b) = c * gcd(a,b)`,
  ("@binding:Library/prime.ml:273:4:GCD_LMUL:0", {miz|!(a:num) (b:num) (c:num).
    (num_gcd:num#num->num) ((c:num) * (a:num),(c:num) * (b:num)) =
    (c:num) * (num_gcd:num#num->num) ((a:num),(b:num)) [1] by NUMBER_TAC;
|miz}));;

let GCD_RMUL = Miz3_inline.prove
 (`!a b c. gcd(a * c, b * c) = c * gcd(a,b)`,
  ("@binding:Library/prime.ml:277:4:GCD_RMUL:0", {miz|!(a:num) (b:num) (c:num).
    (num_gcd:num#num->num) ((a:num) * (c:num),(b:num) * (c:num)) =
    (c:num) * (num_gcd:num#num->num) ((a:num),(b:num)) [1] by NUMBER_TAC;
|miz}));;

let GCD_BEZOUT_SUM = Miz3_inline.prove
 (`!a b d x y. a * x + b * y = d ==> gcd(a,b) divides d`,
  ("@binding:Library/prime.ml:281:4:GCD_BEZOUT_SUM:0", {miz|!(a:num) (b:num) (d:num) (x:num) (y:num).
    (a:num) * (x:num) + (b:num) * (y:num) = (d:num)
    ==> (num_divides:num->num->bool)
        ((num_gcd:num#num->num) ((a:num),(b:num)))
        (d:num) [1] by NUMBER_TAC;
|miz}));;

let GCD_COPRIME_DIVIDES_LMUL = Miz3_inline.prove
 (`!a b c:num. coprime(a,b) /\ a divides c ==> gcd(a * b,c) = a * gcd(b,c)`,
  ("@binding:Library/prime.ml:285:4:GCD_COPRIME_DIVIDES_LMUL:0", {miz|!(a:num) (b:num) (c:num).
    (num_coprime:num#num->bool) ((a:num),(b:num)) /\
    (num_divides:num->num->bool) (a:num) (c:num)
    ==> (num_gcd:num#num->num) ((a:num) * (b:num),(c:num)) =
        (a:num) * (num_gcd:num#num->num) ((b:num),(c:num)) [1] by NUMBER_TAC;
|miz}));;

let GCD_COPRIME_DIVIDES_RMUL = Miz3_inline.prove
 (`!a b c:num. coprime(b,c) /\ b divides a ==> gcd(a,b * c) = b * gcd(a,c)`,
 ("@binding:Library/prime.ml:289:4:GCD_COPRIME_DIVIDES_RMUL:0", {miz|!(a:num) (b:num) (c:num).
    (num_coprime:num#num->bool) ((b:num),(c:num)) /\
    (num_divides:num->num->bool) (b:num) (a:num)
    ==> (num_gcd:num#num->num) ((a:num),(b:num) * (c:num)) =
        (b:num) * (num_gcd:num#num->num) ((a:num),(c:num)) [1]
proof
  !(a:num) (b:num) (c:num).
      (num_coprime:num#num->bool) ((b:num),(c:num)) /\
      (num_divides:num->num->bool) (b:num) (a:num)
      ==> (num_gcd:num#num->num) ((b:num) * (c:num),(a:num)) =
          (b:num) * (num_gcd:num#num->num) ((c:num),(a:num)) [2]
    by REWRITE_TAC [GCD_COPRIME_DIVIDES_LMUL];
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GCD_SYM]),2;
|miz}));;

let GCD_UNIQUE = Miz3_inline.prove
 (`!d a b. (d divides a /\ d divides b) /\
           (!e. e divides a /\ e divides b ==> e divides d) <=>
           d = gcd(a,b)`,
  ("@binding:Library/prime.ml:293:4:GCD_UNIQUE:0", {miz|!(d:num) (a:num) (b:num).
    (((num_divides:num->num->bool) (d:num) (a:num) /\
      (num_divides:num->num->bool) (d:num) (b:num)) /\
     (!(e:num).
          (num_divides:num->num->bool) (e:num) (a:num) /\
          (num_divides:num->num->bool) (e:num) (b:num)
          ==> (num_divides:num->num->bool) (e:num) (d:num))) =
    (d:num) =
    (num_gcd:num#num->num) ((a:num),(b:num)) [1]
proof
  let d a b be num;
  (!(e:num).
       (num_divides:num->num->bool) (e:num) (a:num) /\
       (num_divides:num->num->bool) (e:num) (b:num)
       ==> (num_divides:num->num->bool) (e:num) (d:num))
  ==> (num_divides:num->num->bool) (d:num) (b:num)
  ==> (num_divides:num->num->bool) (d:num) (a:num)
  ==> (d:num) = (num_gcd:num#num->num) ((a:num),(b:num)) [2]
  proof
    assume !(e:num).
               (num_divides:num->num->bool) (e:num) (a:num) /\
               (num_divides:num->num->bool) (e:num) (b:num)
               ==> (num_divides:num->num->bool) (e:num) (d:num) [3];
    assume (num_divides:num->num->bool) (d:num) (b:num) [4];
    assume (num_divides:num->num->bool) (d:num) (a:num) [5];
    (num_divides:num->num->bool)
    ((num_gcd:num#num->num) ((a:num),(b:num)))
    (a:num) /\
    (num_divides:num->num->bool)
    ((num_gcd:num#num->num) ((a:num),(b:num)))
    (b:num) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [GCD]),5,4,3;
    (num_divides:num->num->bool)
    ((num_gcd:num#num->num) ((a:num),(b:num)))
    (d:num) [7]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),5,4,3,6;
    (num_divides:num->num->bool) (d:num)
    ((num_gcd:num#num->num) ((a:num),(b:num))) /\
    (num_divides:num->num->bool)
    ((num_gcd:num#num->num) ((a:num),(b:num)))
    (d:num) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [DIVIDES_GCD]),5,4,3,7;
    (d:num) = (num_gcd:num#num->num) ((a:num),(b:num)) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM DIVIDES_ANTISYM]),5,4,3,8;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [GCD]),5,4,3,9;
  ((num_divides:num->num->bool) (d:num) (a:num) /\
   (num_divides:num->num->bool) (d:num) (b:num)) /\
  (!(e:num).
       (num_divides:num->num->bool) (e:num) (a:num) /\
       (num_divides:num->num->bool) (e:num) (b:num)
       ==> (num_divides:num->num->bool) (e:num) (d:num))
  ==> (d:num) = (num_gcd:num#num->num) ((a:num),(b:num)) [10]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
  (d:num) = (num_gcd:num#num->num) ((a:num),(b:num))
  ==> ((num_divides:num->num->bool) (d:num) (a:num) /\
       (num_divides:num->num->bool) (d:num) (b:num)) /\
      (!(e:num).
           (num_divides:num->num->bool) (e:num) (a:num) /\
           (num_divides:num->num->bool) (e:num) (b:num)
           ==> (num_divides:num->num->bool) (e:num) (d:num)) [11]
  proof
    assume (d:num) = (num_gcd:num#num->num) ((a:num),(b:num)) [12];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [GCD]),12;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),10,11;
|miz}));;

let GCD_EQ = Miz3_inline.prove
 (`(!d. d divides x /\ d divides y <=> d divides u /\ d divides v)
   ==> gcd(x,y) = gcd(u,v)`,
  ("@binding:Library/prime.ml:302:4:GCD_EQ:0", {miz|parameter x y u v be num;
(!(d:num).
     ((num_divides:num->num->bool) (d:num) (x:num) /\
      (num_divides:num->num->bool) (d:num) (y:num)) =
     ((num_divides:num->num->bool) (d:num) (u:num) /\
      (num_divides:num->num->bool) (d:num) (v:num)))
==> (num_gcd:num#num->num) ((x:num),(y:num)) =
    (num_gcd:num#num->num) ((u:num),(v:num)) [1]
proof
  (!(d:num).
       ((num_divides:num->num->bool) (d:num) (x:num) /\
        (num_divides:num->num->bool) (d:num) (y:num)) =
       ((num_divides:num->num->bool) (d:num) (u:num) /\
        (num_divides:num->num->bool) (d:num) (v:num)))
  ==> ((num_divides:num->num->bool)
       ((num_gcd:num#num->num) ((x:num),(y:num)))
       (u:num) /\
       (num_divides:num->num->bool)
       ((num_gcd:num#num->num) ((x:num),(y:num)))
       (v:num)) /\
      (num_divides:num->num->bool)
      ((num_gcd:num#num->num) ((u:num),(v:num)))
      (x:num) /\
      (num_divides:num->num->bool)
      ((num_gcd:num#num->num) ((u:num),(v:num)))
      (y:num) [2] by MESON_TAC [GCD];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [DIVIDES_GCD; GSYM DIVIDES_ANTISYM]),2;
|miz}));;

let BEZOUT_GCD_STRONG = Miz3_inline.prove
 (`!a b. ~(a = 0) ==> ?x y. a * x = b * y + gcd(a,b)`,
  ("@binding:Library/prime.ml:307:4:BEZOUT_GCD_STRONG:0", {miz|!(a:num) (b:num).
    ~((a:num) = 0)
    ==> (?(x:num) (y:num).
             (a:num) * (x:num) =
             (b:num) * (y:num) +
             (num_gcd:num#num->num) ((a:num),(b:num))) [1]
proof
  let a b be num;
  assume ~((a:num) = 0) [2];
  !(x:int) (y:int).
      (int_mul:int->int->int) ((int_of_num:num->int)(a:num)) (x:int) =
      (int_add:int->int->int)
      ((int_mul:int->int->int) ((int_of_num:num->int)(b:num)) (y:int))
      ((int_gcd:int#int->int)
      ((int_of_num:num->int)(a:num),(int_of_num:num->int)(b:num)))
      ==> (?(y:num) (x:num).
               (a:num) * (x:num) =
               (b:num) * (y:num) +
               (num_gcd:num#num->num) ((a:num),(b:num))) [3]
  proof
    let x y be int;
    (int_mul:int->int->int) ((int_of_num:num->int)(a:num)) (x:int) =
    (int_add:int->int->int)
    ((int_mul:int->int->int) ((int_of_num:num->int)(b:num)) (y:int))
    ((int_gcd:int#int->int)
    ((int_of_num:num->int)(a:num),(int_of_num:num->int)(b:num)))
    ==> (?(y:num) (x:num).
             (a:num) * (x:num) =
             (b:num) * (y:num) +
             (num_gcd:num#num->num) ((a:num),(b:num))) [4]
    proof
      assume (int_mul:int->int->int) ((int_of_num:num->int)(a:num))
             (x:int) =
             (int_add:int->int->int)
             ((int_mul:int->int->int) ((int_of_num:num->int)(b:num))
             (y:int))
             ((int_gcd:int#int->int)
             ((int_of_num:num->int)(a:num),
              (int_of_num:num->int)(b:num))) [5];
      !(r:num).
          ((int_of_num:num->int)(r:num) == (y:int))
          ((int_mod:int->int->int->bool)
          ((int_of_num:num->int)(a:num)))
          ==> (?(x:num).
                   (a:num) * (x:num) =
                   (b:num) * (r:num) +
                   (num_gcd:num#num->num) ((a:num),(b:num))) [6]
      proof
        let r be num;
        ((int_of_num:num->int)(r:num) == (y:int))
        ((int_mod:int->int->int->bool) ((int_of_num:num->int)(a:num)))
        ==> (?(x:num).
                 (a:num) * (x:num) =
                 (b:num) * (r:num) +
                 (num_gcd:num#num->num) ((a:num),(b:num))) [7]
        proof
          assume ((int_of_num:num->int)(r:num) == (y:int))
                 ((int_mod:int->int->int->bool)
                 ((int_of_num:num->int)(a:num))) [8];
          (int_mul:int->int->int) ((int_of_num:num->int)(a:num))
          (x:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) ((int_of_num:num->int)(b:num))
          (y:int))
          ((int_gcd:int#int->int)
          ((int_of_num:num->int)(a:num),(int_of_num:num->int)(b:num)))
          ==> ((int_of_num:num->int)(r:num) == (y:int))
              ((int_mod:int->int->int->bool)
              ((int_of_num:num->int)(a:num)))
          ==> (int_divides:int->int->bool)
              ((int_of_num:num->int)(a:num))
              ((int_add:int->int->int)
               ((int_mul:int->int->int) ((int_of_num:num->int)(b:num))
               ((int_of_num:num->int)(r:num)))
              ((int_gcd:int#int->int)
              ((int_of_num:num->int)(a:num),
               (int_of_num:num->int)(b:num)))) [9]
            by MIZ3_HOL_CONTEXT [""] (CONV_TAC INTEGER_RULE),2;
          (int_divides:int->int->bool) ((int_of_num:num->int)(a:num))
          ((int_add:int->int->int)
           ((int_mul:int->int->int) ((int_of_num:num->int)(b:num))
           ((int_of_num:num->int)(r:num)))
          ((int_gcd:int#int->int)
          ((int_of_num:num->int)(a:num),(int_of_num:num->int)(b:num)))) [10]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPLICATE_TAC 2 (POP_ASSUM MP_TAC)),2,5,8,9;
          !(n:num).
              (int_add:int->int->int)
              ((int_mul:int->int->int) ((int_of_num:num->int)(b:num))
              ((int_of_num:num->int)(r:num)))
              ((int_gcd:int#int->int)
              ((int_of_num:num->int)(a:num),
               (int_of_num:num->int)(b:num))) =
              (int_mul:int->int->int) ((int_of_num:num->int)(a:num))
              ((int_of_num:num->int)(n:num))
              ==> (a:num) * (n:num) =
                  (b:num) * (r:num) +
                  (num_gcd:num#num->num) ((a:num),(b:num)) [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (SIMP_TAC [GSYM NUM_GCD; INT_OF_NUM_MUL; INT_OF_NUM_ADD; INT_OF_NUM_EQ]),2,5,8;
          (?(n:num).
               (int_add:int->int->int)
               ((int_mul:int->int->int) ((int_of_num:num->int)(b:num))
               ((int_of_num:num->int)(r:num)))
               ((int_gcd:int#int->int)
               ((int_of_num:num->int)(a:num),
                (int_of_num:num->int)(b:num))) =
               (int_mul:int->int->int) ((int_of_num:num->int)(a:num))
               ((int_of_num:num->int)(n:num)))
          ==> (?(x:num).
                   (a:num) * (x:num) =
                   (b:num) * (r:num) +
                   (num_gcd:num#num->num) ((a:num),(b:num))) [12]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),2,5,8,11;
          !(n:num).
              (int_of_num:num->int)((b:num) * (r:num) +
                                    (num_gcd:num#num->num)
                                    ((a:num),(b:num))) =
              (int_of_num:num->int)0 /\
              (int_of_num:num->int)((a:num) * (n:num)) =
              (int_of_num:num->int)0
              ==> (a:num) * (n:num) =
                  (b:num) * (r:num) +
                  (num_gcd:num#num->num) ((a:num),(b:num)) [13]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [INT_OF_NUM_EQ; ADD_EQ_0; GCD_ZERO]),2,5,8;
          !(n:num).
              (int_of_num:num->int)((b:num) * (r:num) +
                                    (num_gcd:num#num->num)
                                    ((a:num),(b:num))) =
              (int_mul:int->int->int) ((int_of_num:num->int)(a:num))
              ((int_neg:int->int) ((int_of_num:num->int)(n:num)))
              ==> (a:num) * (n:num) =
                  (b:num) * (r:num) +
                  (num_gcd:num#num->num) ((a:num),(b:num)) [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC
  [INT_MUL_RNEG;
  INT_OF_NUM_MUL;
  INT_ARITH (parse_term "&x:int = -- &y <=> &x:int = &0 /\\ &y:int = &0")]),2,5,8,13;
          !(n:num).
              (int_add:int->int->int)
              ((int_mul:int->int->int) ((int_of_num:num->int)(b:num))
              ((int_of_num:num->int)(r:num)))
              ((int_gcd:int#int->int)
              ((int_of_num:num->int)(a:num),
               (int_of_num:num->int)(b:num))) =
              (int_mul:int->int->int) ((int_of_num:num->int)(a:num))
              ((int_neg:int->int) ((int_of_num:num->int)(n:num)))
              ==> (a:num) * (n:num) =
                  (b:num) * (r:num) +
                  (num_gcd:num#num->num) ((a:num),(b:num)) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [GSYM NUM_GCD; INT_OF_NUM_MUL; INT_OF_NUM_ADD; INT_OF_NUM_EQ]),2,5,8,14;
          (?(n:num).
               (int_add:int->int->int)
               ((int_mul:int->int->int) ((int_of_num:num->int)(b:num))
               ((int_of_num:num->int)(r:num)))
               ((int_gcd:int#int->int)
               ((int_of_num:num->int)(a:num),
                (int_of_num:num->int)(b:num))) =
               (int_mul:int->int->int) ((int_of_num:num->int)(a:num))
               ((int_neg:int->int) ((int_of_num:num->int)(n:num))))
          ==> (?(x:num).
                   (a:num) * (x:num) =
                   (b:num) * (r:num) +
                   (num_gcd:num#num->num) ((a:num),(b:num))) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),2,5,8,15;
          (?(n:num).
               (int_add:int->int->int)
               ((int_mul:int->int->int) ((int_of_num:num->int)(b:num))
               ((int_of_num:num->int)(r:num)))
               ((int_gcd:int#int->int)
               ((int_of_num:num->int)(a:num),
                (int_of_num:num->int)(b:num))) =
               (int_mul:int->int->int) ((int_of_num:num->int)(a:num))
               ((int_of_num:num->int)(n:num))) \/
          (?(n:num).
               (int_add:int->int->int)
               ((int_mul:int->int->int) ((int_of_num:num->int)(b:num))
               ((int_of_num:num->int)(r:num)))
               ((int_gcd:int#int->int)
               ((int_of_num:num->int)(a:num),
                (int_of_num:num->int)(b:num))) =
               (int_mul:int->int->int) ((int_of_num:num->int)(a:num))
               ((int_neg:int->int) ((int_of_num:num->int)(n:num))))
          ==> (?(x:num).
                   (a:num) * (x:num) =
                   (b:num) * (r:num) +
                   (num_gcd:num#num->num) ((a:num),(b:num))) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN MP_TAC)),2,5,8,12,16;
          (int_divides:int->int->bool) ((int_of_num:num->int)(a:num))
          ((int_add:int->int->int)
           ((int_mul:int->int->int) ((int_of_num:num->int)(b:num))
           ((int_of_num:num->int)(r:num)))
          ((int_gcd:int#int->int)
          ((int_of_num:num->int)(a:num),(int_of_num:num->int)(b:num))))
          ==> (?(x:num).
                   (a:num) * (x:num) =
                   (b:num) * (r:num) +
                   (num_gcd:num#num->num) ((a:num),(b:num))) [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [int_divides; EXISTS_INT_CASES]),2,5,8,17;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "&a divides (&b * &r + gcd(&a,&b):int)") MP_TAC),2,5,8,10,18;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),2,5,7;
      !(n:num).
          ((int_of_num:num->int)(n:num) == (y:int))
          ((int_mod:int->int->int->bool)
          ((int_of_num:num->int)(a:num)))
          ==> (?(x:num).
                   (a:num) * (x:num) =
                   (b:num) * (n:num) +
                   (num_gcd:num#num->num) ((a:num),(b:num))) [19]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "r:num")),2,5,6;
      (?(n:num).
           ((int_of_num:num->int)(n:num) == (y:int))
           ((int_mod:int->int->int->bool)
           ((int_of_num:num->int)(a:num))))
      ==> (?(y:num) (x:num).
               (a:num) * (x:num) =
               (b:num) * (y:num) +
               (num_gcd:num#num->num) ((a:num),(b:num))) [20]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),2,5,19;
      (((int_of_num:num->int)(a:num) = (int_of_num:num->int)0
        ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int))
       ==> (?(n:num).
                ((int_of_num:num->int)(n:num) == (y:int))
                ((int_mod:int->int->int->bool)
                ((int_of_num:num->int)(a:num)))))
      ==> (?(y:num) (x:num).
               (a:num) * (x:num) =
               (b:num) * (y:num) +
               (num_gcd:num#num->num) ((a:num),(b:num))) [21]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [INT_OF_NUM_EQ]),2,5,20;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPECL [parse_term "y:int"; parse_term "&a:int"] INT_CONG_NUM_EXISTS)),2,5,21;
  qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),2,4;
  (?(x:int) (y:int).
       (int_mul:int->int->int) ((int_of_num:num->int)(a:num)) (x:int) =
       (int_add:int->int->int)
       ((int_mul:int->int->int) ((int_of_num:num->int)(b:num)) (y:int))
       ((int_gcd:int#int->int)
       ((int_of_num:num->int)(a:num),(int_of_num:num->int)(b:num))))
  ==> (?(y:num) (x:num).
           (a:num) * (x:num) =
           (b:num) * (y:num) + (num_gcd:num#num->num) ((a:num),(b:num))) [22]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),2,3;
  ?(y:num) (x:num).
      (a:num) * (x:num) =
      (b:num) * (y:num) + (num_gcd:num#num->num) ((a:num),(b:num)) [23]
    by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (INTEGER_RULE (parse_term "?x y. &a * x:int = &b * y + gcd(&a,&b)"))),2,22;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC I [SWAP_EXISTS_THM]),2,23;
|miz}));;

let BEZOUT_ADD_STRONG = Miz3_inline.prove
 (`!a b. ~(a = 0)
         ==> ?d x y. d divides a /\ d divides b /\ a * x = b * y + d`,
  ("@binding:Library/prime.ml:325:4:BEZOUT_ADD_STRONG:0", {miz|!(a:num) (b:num).
    ~((a:num) = 0)
    ==> (?(d:num) (x:num) (y:num).
             (num_divides:num->num->bool) (d:num) (a:num) /\
             (num_divides:num->num->bool) (d:num) (b:num) /\
             (a:num) * (x:num) = (b:num) * (y:num) + (d:num)) [1] by MESON_TAC [BEZOUT_GCD_STRONG; GCD];
|miz}));;

let BEZOUT_GCD = Miz3_inline.prove
 (`!a b. ?x y. a * x - b * y = gcd(a,b) \/ b * x - a * y = gcd(a,b)`,
  ("@binding:Library/prime.ml:330:4:BEZOUT_GCD:0", {miz|!(a:num) (b:num).
    ?(x:num) (y:num).
        (a:num) * (x:num) - (b:num) * (y:num) =
        (num_gcd:num#num->num) ((a:num),(b:num)) \/
        (b:num) * (x:num) - (a:num) * (y:num) =
        (num_gcd:num#num->num) ((a:num),(b:num)) [1]
proof
  let a b be num;
  (a:num) = 0 /\ (b:num) = 0
  ==> (?(x:num) (y:num).
           (a:num) * (x:num) - (b:num) * (y:num) =
           (num_gcd:num#num->num) ((a:num),(b:num)) \/
           (b:num) * (x:num) - (a:num) * (y:num) =
           (num_gcd:num#num->num) ((a:num),(b:num))) [2]
  proof
    assume (a:num) = 0 /\ (b:num) = 0 [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MULT_CLAUSES; GCD_0; SUB_0]),3;
  ~((a:num) = 0 /\ (b:num) = 0)
  ==> (?(x:num) (y:num).
           (a:num) * (x:num) - (b:num) * (y:num) =
           (num_gcd:num#num->num) ((a:num),(b:num)) \/
           (b:num) * (x:num) - (a:num) * (y:num) =
           (num_gcd:num#num->num) ((a:num),(b:num))) [4]
  proof
    assume ~((a:num) = 0 /\ (b:num) = 0) [5];
    ~((a:num) = 0)
    ==> (?(x:num) (y:num).
             (a:num) * (x:num) - (b:num) * (y:num) =
             (num_gcd:num#num->num) ((a:num),(b:num)) \/
             (b:num) * (x:num) - (a:num) * (y:num) =
             (num_gcd:num#num->num) ((a:num),(b:num))) [6]
    proof
      assume ~((a:num) = 0) [7];
      !(x:num) (y:num).
          (a:num) * (x:num) =
          (b:num) * (y:num) + (num_gcd:num#num->num) ((a:num),(b:num))
          ==> (a:num) * (x:num) - (b:num) * (y:num) =
              (num_gcd:num#num->num) ((a:num),(b:num)) \/
              (b:num) * (x:num) - (a:num) * (y:num) =
              (num_gcd:num#num->num) ((a:num),(b:num)) [8]
      proof
        let x y be num;
        (a:num) * (x:num) =
        (b:num) * (y:num) + (num_gcd:num#num->num) ((a:num),(b:num))
        ==> (a:num) * (x:num) - (b:num) * (y:num) =
            (num_gcd:num#num->num) ((a:num),(b:num)) \/
            (b:num) * (x:num) - (a:num) * (y:num) =
            (num_gcd:num#num->num) ((a:num),(b:num)) [9]
          by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),7;
      qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GCD_SYM]),7,9;
      (?(x:num) (y:num).
           (a:num) * (x:num) =
           (b:num) * (y:num) + (num_gcd:num#num->num) ((a:num),(b:num)))
      ==> (?(x:num) (y:num).
               (a:num) * (x:num) - (b:num) * (y:num) =
               (num_gcd:num#num->num) ((a:num),(b:num)) \/
               (b:num) * (x:num) - (a:num) * (y:num) =
               (num_gcd:num#num->num) ((a:num),(b:num))) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (REPEAT (then_ (MATCH_MP_TAC MONO_EXISTS) GEN_TAC)),7,8;
      (~((a:num) = 0)
       ==> (?(x:num) (y:num).
                (a:num) * (x:num) =
                (b:num) * (y:num) +
                (num_gcd:num#num->num) ((a:num),(b:num))))
      ==> (?(x:num) (y:num).
               (a:num) * (x:num) - (b:num) * (y:num) =
               (num_gcd:num#num->num) ((a:num),(b:num)) \/
               (b:num) * (x:num) - (a:num) * (y:num) =
               (num_gcd:num#num->num) ((a:num),(b:num))) [11]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),7,10;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPECL [parse_term "a:num"; parse_term "b:num"] BEZOUT_GCD_STRONG)),7,11;
    ~((b:num) = 0)
    ==> (?(x:num) (y:num).
             (a:num) * (x:num) - (b:num) * (y:num) =
             (num_gcd:num#num->num) ((a:num),(b:num)) \/
             (b:num) * (x:num) - (a:num) * (y:num) =
             (num_gcd:num#num->num) ((a:num),(b:num))) [12]
    proof
      assume ~((b:num) = 0) [13];
      !(x:num) (y:num).
          (b:num) * (x:num) =
          (a:num) * (y:num) + (num_gcd:num#num->num) ((b:num),(a:num))
          ==> (a:num) * (x:num) - (b:num) * (y:num) =
              (num_gcd:num#num->num) ((a:num),(b:num)) \/
              (b:num) * (x:num) - (a:num) * (y:num) =
              (num_gcd:num#num->num) ((a:num),(b:num)) [14]
      proof
        let x y be num;
        (b:num) * (x:num) =
        (a:num) * (y:num) + (num_gcd:num#num->num) ((a:num),(b:num))
        ==> (a:num) * (x:num) - (b:num) * (y:num) =
            (num_gcd:num#num->num) ((a:num),(b:num)) \/
            (b:num) * (x:num) - (a:num) * (y:num) =
            (num_gcd:num#num->num) ((a:num),(b:num)) [15]
          by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),13;
      qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GCD_SYM]),13,15;
      (?(x:num) (y:num).
           (b:num) * (x:num) =
           (a:num) * (y:num) + (num_gcd:num#num->num) ((b:num),(a:num)))
      ==> (?(x:num) (y:num).
               (a:num) * (x:num) - (b:num) * (y:num) =
               (num_gcd:num#num->num) ((a:num),(b:num)) \/
               (b:num) * (x:num) - (a:num) * (y:num) =
               (num_gcd:num#num->num) ((a:num),(b:num))) [16]
        by MIZ3_HOL_BRANCHES [""] 1 (REPEAT (then_ (MATCH_MP_TAC MONO_EXISTS) GEN_TAC)),13,14;
      (~((b:num) = 0)
       ==> (?(x:num) (y:num).
                (b:num) * (x:num) =
                (a:num) * (y:num) +
                (num_gcd:num#num->num) ((b:num),(a:num))))
      ==> (?(x:num) (y:num).
               (a:num) * (x:num) - (b:num) * (y:num) =
               (num_gcd:num#num->num) ((a:num),(b:num)) \/
               (b:num) * (x:num) - (a:num) * (y:num) =
               (num_gcd:num#num->num) ((a:num),(b:num))) [17]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),13,16;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPECL [parse_term "b:num"; parse_term "a:num"] BEZOUT_GCD_STRONG)),13,17;
    ?(x:num) (y:num).
        (a:num) * (x:num) - (b:num) * (y:num) =
        (num_gcd:num#num->num) ((a:num),(b:num)) \/
        (b:num) * (x:num) - (a:num) * (y:num) =
        (num_gcd:num#num->num) ((a:num),(b:num)) [18]
      by MIZ3_HOL_BRANCHES [""] 2 (FIRST_X_ASSUM ((o) DISJ_CASES_TAC (REWRITE_RULE [DE_MORGAN_THM]))),5,6,12;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES; GCD_0; SUB_0]),5,18;
qed
  by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "a = 0 /\\ b = 0")),2,4;
|miz}));;

let BEZOUT_ADD = Miz3_inline.prove
 (`!a b. ?d x y. (d divides a /\ d divides b) /\
                 (a * x = b * y + d \/ b * x = a * y + d)`,
  ("@binding:Library/prime.ml:340:4:BEZOUT_ADD:0", {miz|!(a:num) (b:num).
    ?(d:num) (x:num) (y:num).
        ((num_divides:num->num->bool) (d:num) (a:num) /\
         (num_divides:num->num->bool) (d:num) (b:num)) /\
        ((a:num) * (x:num) = (b:num) * (y:num) + (d:num) \/
         (b:num) * (x:num) = (a:num) * (y:num) + (d:num)) [1]
proof
  !(b:num) (a:num).
      ?(d:num) (x:num) (y:num).
          ((num_divides:num->num->bool) (d:num) (a:num) /\
           (num_divides:num->num->bool) (d:num) (b:num)) /\
          ((a:num) * (x:num) = (b:num) * (y:num) + (d:num) \/
           (b:num) * (x:num) = (a:num) * (y:num) + (d:num)) [2]
  proof
    let b a be num;
    (a:num) = 0 /\ (b:num) = 0
    ==> (?(d:num) (x:num) (y:num).
             ((num_divides:num->num->bool) (d:num) (a:num) /\
              (num_divides:num->num->bool) (d:num) (b:num)) /\
             ((a:num) * (x:num) = (b:num) * (y:num) + (d:num) \/
              (b:num) * (x:num) = (a:num) * (y:num) + (d:num))) [3]
    proof
      assume (a:num) = 0 /\ (b:num) = 0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; DIVIDES_0; GSYM EXISTS_REFL]),4;
    ~((a:num) = 0 /\ (b:num) = 0)
    ==> (?(d:num) (x:num) (y:num).
             ((num_divides:num->num->bool) (d:num) (a:num) /\
              (num_divides:num->num->bool) (d:num) (b:num)) /\
             ((a:num) * (x:num) = (b:num) * (y:num) + (d:num) \/
              (b:num) * (x:num) = (a:num) * (y:num) + (d:num))) [5]
    proof
      assume ~((a:num) = 0 /\ (b:num) = 0) [6];
      ?(d:num) (x:num) (y:num).
          ((num_divides:num->num->bool) (d:num) (a:num) /\
           (num_divides:num->num->bool) (d:num) (b:num)) /\
          ((a:num) * (x:num) = (b:num) * (y:num) + (d:num) \/
           (b:num) * (x:num) = (a:num) * (y:num) + (d:num)) [7]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [BEZOUT_ADD_STRONG; MULT_SYM; ADD_SYM]),6;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; DIVIDES_0; GSYM EXISTS_REFL]),6,7;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "a = 0 /\\ b = 0")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let BEZOUT = Miz3_inline.prove
 (`!a b. ?d x y. (d divides a /\ d divides b) /\
                 (a * x - b * y = d \/ b * x - a * y = d)`,
  ("@binding:Library/prime.ml:347:4:BEZOUT:0", {miz|!(a:num) (b:num).
    ?(d:num) (x:num) (y:num).
        ((num_divides:num->num->bool) (d:num) (a:num) /\
         (num_divides:num->num->bool) (d:num) (b:num)) /\
        ((a:num) * (x:num) - (b:num) * (y:num) = (d:num) \/
         (b:num) * (x:num) - (a:num) * (y:num) = (d:num)) [1] by MESON_TAC [BEZOUT_GCD; GCD];
|miz}));;

let GCD_BEZOUT = Miz3_inline.prove
 (`!a b d. (?x y. a * x - b * y = d \/ b * x - a * y = d) <=>
           gcd(a,b) divides d`,
  ("@binding:Library/prime.ml:352:4:GCD_BEZOUT:0", {miz|!(a:num) (b:num) (d:num).
    (?(x:num) (y:num).
         (a:num) * (x:num) - (b:num) * (y:num) = (d:num) \/
         (b:num) * (x:num) - (a:num) * (y:num) = (d:num)) =
    (num_divides:num->num->bool)
    ((num_gcd:num#num->num) ((a:num),(b:num)))
    (d:num) [1]
proof
  let a b d be num;
  !(x:num) (y:num).
      (a:num) * (x:num) - (b:num) * (y:num) = (d:num)
      ==> (num_divides:num->num->bool)
          ((num_gcd:num#num->num) ((a:num),(b:num)))
          (d:num) [2]
  proof
    let x y be num;
    assume (a:num) * (x:num) - (b:num) * (y:num) = (d:num) [3];
    (num_divides:num->num->bool)
    ((num_gcd:num#num->num) ((a:num),(b:num)))
    (a:num) [4] by REWRITE_TAC [GCD];
    (num_divides:num->num->bool)
    ((num_gcd:num#num->num) ((a:num),(b:num)))
    ((a:num) * (x:num)) [5]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC DIVIDES_RMUL),4;
    (num_divides:num->num->bool)
    ((num_gcd:num#num->num) ((a:num),(b:num)))
    (b:num) [6] by REWRITE_TAC [GCD];
    (num_divides:num->num->bool)
    ((num_gcd:num#num->num) ((a:num),(b:num)))
    ((b:num) * (y:num)) [7]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC DIVIDES_RMUL),6;
    (num_divides:num->num->bool)
    ((num_gcd:num#num->num) ((a:num),(b:num)))
    ((a:num) * (x:num)) /\
    (num_divides:num->num->bool)
    ((num_gcd:num#num->num) ((a:num),(b:num)))
    ((b:num) * (y:num)) [8] by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),5,7;
    (num_divides:num->num->bool)
    ((num_gcd:num#num->num) ((a:num),(b:num)))
    ((a:num) * (x:num) - (b:num) * (y:num)) [9]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC DIVIDES_SUB),8;
  qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) SUBST1_TAC SYM)),3,9;
  !(x:num) (y:num).
      (b:num) * (x:num) - (a:num) * (y:num) = (d:num)
      ==> (num_divides:num->num->bool)
          ((num_gcd:num#num->num) ((a:num),(b:num)))
          (d:num) [10]
  proof
    let x y be num;
    assume (b:num) * (x:num) - (a:num) * (y:num) = (d:num) [11];
    (num_divides:num->num->bool)
    ((num_gcd:num#num->num) ((a:num),(b:num)))
    (b:num) [12] by REWRITE_TAC [GCD];
    (num_divides:num->num->bool)
    ((num_gcd:num#num->num) ((a:num),(b:num)))
    ((b:num) * (x:num)) [13]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC DIVIDES_RMUL),12;
    (num_divides:num->num->bool)
    ((num_gcd:num#num->num) ((a:num),(b:num)))
    (a:num) [14] by REWRITE_TAC [GCD];
    (num_divides:num->num->bool)
    ((num_gcd:num#num->num) ((a:num),(b:num)))
    ((a:num) * (y:num)) [15]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC DIVIDES_RMUL),14;
    (num_divides:num->num->bool)
    ((num_gcd:num#num->num) ((a:num),(b:num)))
    ((b:num) * (x:num)) /\
    (num_divides:num->num->bool)
    ((num_gcd:num#num->num) ((a:num),(b:num)))
    ((a:num) * (y:num)) [16] by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),13,15;
    (num_divides:num->num->bool)
    ((num_gcd:num#num->num) ((a:num),(b:num)))
    ((b:num) * (x:num) - (a:num) * (y:num)) [17]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC DIVIDES_SUB),16;
  qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) SUBST1_TAC SYM)),11,17;
  (?(x:num) (y:num).
       (a:num) * (x:num) - (b:num) * (y:num) = (d:num) \/
       (b:num) * (x:num) - (a:num) * (y:num) = (d:num))
  ==> (num_divides:num->num->bool)
      ((num_gcd:num#num->num) ((a:num),(b:num)))
      (d:num) [18] by MIZ3_HOL_BRANCHES [] 2 (STRIP_TAC),2,10;
  !(k:num).
      ?(x:num) (y:num).
          (a:num) * (x:num) - (b:num) * (y:num) =
          (num_gcd:num#num->num) ((a:num),(b:num)) * (k:num) \/
          (b:num) * (x:num) - (a:num) * (y:num) =
          (num_gcd:num#num->num) ((a:num),(b:num)) * (k:num) [19]
  proof
    let k be num;
    !(x:num) (y:num).
        (a:num) * (x:num) - (b:num) * (y:num) =
        (num_gcd:num#num->num) ((a:num),(b:num))
        ==> (?(x:num) (y:num).
                 (a:num) * (x:num) - (b:num) * (y:num) =
                 (num_gcd:num#num->num) ((a:num),(b:num)) * (k:num) \/
                 (b:num) * (x:num) - (a:num) * (y:num) =
                 (num_gcd:num#num->num) ((a:num),(b:num)) * (k:num)) [20]
    proof
      let x y be num;
      assume (a:num) * (x:num) - (b:num) * (y:num) =
             (num_gcd:num#num->num) ((a:num),(b:num)) [21];
      (a:num) * (x:num) * (k:num) - (b:num) * (y:num) * (k:num) =
      (num_gcd:num#num->num) ((a:num),(b:num)) * (k:num) \/
      (b:num) * (x:num) * (k:num) - (a:num) * (y:num) * (k:num) =
      (num_gcd:num#num->num) ((a:num),(b:num)) * (k:num) [22]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [GSYM RIGHT_SUB_DISTRIB; MULT_ASSOC]),21;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY EXISTS_TAC [parse_term "x * k"; parse_term "y * k"]),21,22;
    !(x:num) (y:num).
        (b:num) * (x:num) - (a:num) * (y:num) =
        (num_gcd:num#num->num) ((a:num),(b:num))
        ==> (?(x:num) (y:num).
                 (a:num) * (x:num) - (b:num) * (y:num) =
                 (num_gcd:num#num->num) ((a:num),(b:num)) * (k:num) \/
                 (b:num) * (x:num) - (a:num) * (y:num) =
                 (num_gcd:num#num->num) ((a:num),(b:num)) * (k:num)) [23]
    proof
      let x y be num;
      assume (b:num) * (x:num) - (a:num) * (y:num) =
             (num_gcd:num#num->num) ((a:num),(b:num)) [24];
      (a:num) * (x:num) * (k:num) - (b:num) * (y:num) * (k:num) =
      (num_gcd:num#num->num) ((a:num),(b:num)) * (k:num) \/
      (b:num) * (x:num) * (k:num) - (a:num) * (y:num) * (k:num) =
      (num_gcd:num#num->num) ((a:num),(b:num)) * (k:num) [25]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [GSYM RIGHT_SUB_DISTRIB; MULT_ASSOC]),24;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY EXISTS_TAC [parse_term "x * k"; parse_term "y * k"]),24,25;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (STRIP_ASSUME_TAC (SPECL [parse_term "a:num"; parse_term "b:num"] BEZOUT_GCD)),20,23;
  (num_divides:num->num->bool)
  ((num_gcd:num#num->num) ((a:num),(b:num)))
  (d:num)
  ==> (?(x:num) (y:num).
           (a:num) * (x:num) - (b:num) * (y:num) = (d:num) \/
           (b:num) * (x:num) - (a:num) * (y:num) = (d:num)) [26] by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  ((o) (X_CHOOSE_THEN (parse_term "k:num") SUBST1_TAC)
     (REWRITE_RULE [divides]))),19;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),18,26;
|miz}));;

let GCD_LE = Miz3_inline.prove
 (`(!m n. gcd(m,n) <= m <=> (m = 0 ==> n = 0)) /\
   (!m n. gcd(m,n) <= n <=> (n = 0 ==> m = 0))`,
  ("@binding:Library/prime.ml:365:4:GCD_LE:0", {miz|(!(m:num) (n:num).
     ((num_gcd:num#num->num) ((m:num),(n:num)) <= (m:num)) =
     ((m:num) = 0 ==> (n:num) = 0)) /\
(!(m:num) (n:num).
     ((num_gcd:num#num->num) ((m:num),(n:num)) <= (n:num)) =
     ((n:num) = 0 ==> (m:num) = 0)) [1]
proof
  !(m:num) (n:num).
      ((num_gcd:num#num->num) ((m:num),(n:num)) <= (m:num)) =
      ((m:num) = 0 ==> (n:num) = 0) [2]
  proof
    let m n be num;
    (n:num) = 0
    ==> (m:num) = 0
    ==> ((num_gcd:num#num->num) ((m:num),(n:num)) <= (m:num)) =
        ((m:num) = 0 ==> (n:num) = 0) [3]
    proof
      assume (n:num) = 0 [4];
      assume (m:num) = 0 [5];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [GCD_0; LE_REFL; LE]),5,4;
    ~((n:num) = 0)
    ==> (m:num) = 0
    ==> ((num_gcd:num#num->num) ((m:num),(n:num)) <= (m:num)) =
        ((m:num) = 0 ==> (n:num) = 0) [6]
    proof
      assume ~((n:num) = 0) [7];
      assume (m:num) = 0 [8];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [GCD_0; LE_REFL; LE]),8,7;
    (n:num) = 0
    ==> ~((m:num) = 0)
    ==> ((num_gcd:num#num->num) ((m:num),(n:num)) <= (m:num)) =
        ((m:num) = 0 ==> (n:num) = 0) [9]
    proof
      assume (n:num) = 0 [10];
      assume ~((m:num) = 0) [11];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [GCD_0; LE_REFL; LE]),11,10;
    ~((n:num) = 0)
    ==> ~((m:num) = 0)
    ==> ((num_gcd:num#num->num) ((m:num),(n:num)) <= (m:num)) =
        ((m:num) = 0 ==> (n:num) = 0) [12]
    proof
      assume ~((n:num) = 0) [13];
      assume ~((m:num) = 0) [14];
      (num_divides:num->num->bool)
      ((num_gcd:num#num->num) ((m:num),(n:num)))
      (m:num) /\
      ((m:num) = 0 ==> (num_gcd:num#num->num) ((m:num),(n:num)) = 0) [15]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [GCD]),14,13;
      (num_gcd:num#num->num) ((m:num),(n:num)) <= (m:num) [16]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC DIVIDES_LE_IMP),14,13,15;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [GCD_0; LE_REFL; LE]),14,13,16;
  qed
    by MIZ3_HOL_BRANCHES [] 4 (MAP_EVERY ASM_CASES_TAC [parse_term "m = 0"; parse_term "n = 0"]),3,6,9,12;
  !(n:num) (m:num).
      ((num_gcd:num#num->num) ((m:num),(n:num)) <= (n:num)) =
      ((n:num) = 0 ==> (m:num) = 0) [17]
  proof
    let n m be num;
    (n:num) = 0
    ==> (m:num) = 0
    ==> ((num_gcd:num#num->num) ((m:num),(n:num)) <= (n:num)) =
        ((n:num) = 0 ==> (m:num) = 0) [18]
    proof
      assume (n:num) = 0 [19];
      assume (m:num) = 0 [20];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [GCD_0; LE_REFL; LE]),20,19;
    ~((n:num) = 0)
    ==> (m:num) = 0
    ==> ((num_gcd:num#num->num) ((m:num),(n:num)) <= (n:num)) =
        ((n:num) = 0 ==> (m:num) = 0) [21]
    proof
      assume ~((n:num) = 0) [22];
      assume (m:num) = 0 [23];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [GCD_0; LE_REFL; LE]),23,22;
    (n:num) = 0
    ==> ~((m:num) = 0)
    ==> ((num_gcd:num#num->num) ((m:num),(n:num)) <= (n:num)) =
        ((n:num) = 0 ==> (m:num) = 0) [24]
    proof
      assume (n:num) = 0 [25];
      assume ~((m:num) = 0) [26];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [GCD_0; LE_REFL; LE]),26,25;
    ~((n:num) = 0)
    ==> ~((m:num) = 0)
    ==> ((num_gcd:num#num->num) ((m:num),(n:num)) <= (n:num)) =
        ((n:num) = 0 ==> (m:num) = 0) [27]
    proof
      assume ~((n:num) = 0) [28];
      assume ~((m:num) = 0) [29];
      (num_divides:num->num->bool)
      ((num_gcd:num#num->num) ((m:num),(n:num)))
      (n:num) /\
      ((n:num) = 0 ==> (num_gcd:num#num->num) ((m:num),(n:num)) = 0) [30]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [GCD]),29,28;
      (num_gcd:num#num->num) ((m:num),(n:num)) <= (n:num) [31]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC DIVIDES_LE_IMP),29,28,30;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [GCD_0; LE_REFL; LE]),29,28,31;
  qed
    by MIZ3_HOL_BRANCHES [] 4 (MAP_EVERY ASM_CASES_TAC [parse_term "m = 0"; parse_term "n = 0"]),18,21,24,27;
qed by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,17;
|miz}));;

let GCD_LE_MIN_EQ = Miz3_inline.prove
 (`!m n. gcd(m,n) <= MIN m n <=> (m = 0 <=> n = 0)`,
  ("@binding:Library/prime.ml:374:4:GCD_LE_MIN_EQ:0", {miz|!(m:num) (n:num).
    ((num_gcd:num#num->num) ((m:num),(n:num)) <=
     (MIN:num->num->num) (m:num) (n:num)) =
    ((m:num) = 0) =
    (n:num) =
    0 [1]
proof
  let m n be num;
  (n:num) = 0
  ==> ((num_gcd:num#num->num) ((m:num),(n:num)) <=
       (MIN:num->num->num) (m:num) (n:num)) =
      ((m:num) = 0) =
      (n:num) =
      0 [2]
  proof
    assume (n:num) = 0 [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [GCD_0; CONJUNCT1 LE; ARITH_RULE (parse_term "MIN m 0 = 0")]),3;
  ~((n:num) = 0)
  ==> ((num_gcd:num#num->num) ((m:num),(n:num)) <=
       (MIN:num->num->num) (m:num) (n:num)) =
      ((m:num) = 0) =
      (n:num) =
      0 [4]
  proof
    assume ~((n:num) = 0) [5];
    (m:num) = 0
    ==> ((num_gcd:num#num->num) ((m:num),(n:num)) <=
         (MIN:num->num->num) (m:num) (n:num)) =
        ~((m:num) = 0) [6]
    proof
      assume (m:num) = 0 [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [GCD_0; CONJUNCT1 LE; ARITH_RULE (parse_term "MIN 0 n = 0")]),5,7;
    ~((m:num) = 0)
    ==> ((num_gcd:num#num->num) ((m:num),(n:num)) <=
         (MIN:num->num->num) (m:num) (n:num)) =
        ~((m:num) = 0) [8]
    proof
      assume ~((m:num) = 0) [9];
      (num_divides:num->num->bool)
      ((num_gcd:num#num->num) ((m:num),(n:num)))
      (m:num) /\
      ((m:num) = 0 ==> (num_gcd:num#num->num) ((m:num),(n:num)) = 0) [10]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [GCD]),5,9;
      (num_gcd:num#num->num) ((m:num),(n:num)) <= (m:num) [11]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC DIVIDES_LE_IMP),5,9,10;
      (num_divides:num->num->bool)
      ((num_gcd:num#num->num) ((m:num),(n:num)))
      (n:num) /\
      ((n:num) = 0 ==> (num_gcd:num#num->num) ((m:num),(n:num)) = 0) [12]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [GCD]),5,9;
      (num_gcd:num#num->num) ((m:num),(n:num)) <= (n:num) [13]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC DIVIDES_LE_IMP),5,9,12;
      (num_gcd:num#num->num) ((m:num),(n:num)) <= (m:num) /\
      (num_gcd:num#num->num) ((m:num),(n:num)) <= (n:num) [14]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),5,9,11,13;
      (num_gcd:num#num->num) ((m:num),(n:num)) <=
      (MIN:num->num->num) (m:num) (n:num) [15]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "p <= MIN m n <=> p <= m /\\ p <= n")]),5,9,14;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [GCD_0; CONJUNCT1 LE; ARITH_RULE (parse_term "MIN 0 n = 0")]),5,9,15;
    ((num_gcd:num#num->num) ((m:num),(n:num)) <=
     (MIN:num->num->num) (m:num) (n:num)) =
    ~((m:num) = 0) [16]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "m = 0")),5,6,8;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [GCD_0; CONJUNCT1 LE; ARITH_RULE (parse_term "MIN m 0 = 0")]),5,16;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),2,4;
|miz}));;

let GCD_LE_MIN = Miz3_inline.prove
 (`!m n. (m = 0 <=> n = 0) ==> gcd(m,n) <= MIN m n`,
  ("@binding:Library/prime.ml:384:4:GCD_LE_MIN:0", {miz|!(m:num) (n:num).
    ((m:num) = 0) = (n:num) = 0
    ==> (num_gcd:num#num->num) ((m:num),(n:num)) <=
        (MIN:num->num->num) (m:num) (n:num) [1] by REWRITE_TAC [GCD_LE_MIN_EQ];
|miz}));;

let GCD_LE_MAX = Miz3_inline.prove
 (`!m n. gcd(m,n) <= MAX m n`,
  ("@binding:Library/prime.ml:388:4:GCD_LE_MAX:0", {miz|!(m:num) (n:num).
    (num_gcd:num#num->num) ((m:num),(n:num)) <=
    (MAX:num->num->num) (m:num) (n:num) [1]
proof
  let m n be num;
  (n:num) = 0
  ==> (num_gcd:num#num->num) ((m:num),(n:num)) <=
      (MAX:num->num->num) (m:num) (n:num) [2]
  proof
    assume (n:num) = 0 [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [GCD_0; ARITH_RULE (parse_term "MAX m 0 = m"); LE_REFL]),3;
  ~((n:num) = 0)
  ==> (num_gcd:num#num->num) ((m:num),(n:num)) <=
      (MAX:num->num->num) (m:num) (n:num) [4]
  proof
    assume ~((n:num) = 0) [5];
    (m:num) = 0
    ==> (num_gcd:num#num->num) ((m:num),(n:num)) <=
        (MAX:num->num->num) (m:num) (n:num) [6]
    proof
      assume (m:num) = 0 [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [GCD_0; ARITH_RULE (parse_term "MAX 0 n = n"); LE_REFL]),5,7;
    ~((m:num) = 0)
    ==> (num_gcd:num#num->num) ((m:num),(n:num)) <=
        (MAX:num->num->num) (m:num) (n:num) [8]
    proof
      assume ~((m:num) = 0) [9];
      (num_gcd:num#num->num) ((m:num),(n:num)) <=
      (MIN:num->num->num) (m:num) (n:num) [10]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [GCD_LE_MIN_EQ]),5,9;
      (num_gcd:num#num->num) ((m:num),(n:num)) <=
      (MAX:num->num->num) (m:num) (n:num) [11]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "p <= MIN m n ==> p <= MAX m n"))),5,9,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [GCD_0; ARITH_RULE (parse_term "MAX 0 n = n"); LE_REFL]),5,9,11;
    (num_gcd:num#num->num) ((m:num),(n:num)) <=
    (MAX:num->num->num) (m:num) (n:num) [12]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "m = 0")),5,6,8;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [GCD_0; ARITH_RULE (parse_term "MAX m 0 = m"); LE_REFL]),5,12;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),2,4;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Coprimality                                                               *)
(* ------------------------------------------------------------------------- *)

let COPRIME = Miz3_inline.prove
 (`!a b. coprime(a,b) <=> !d. d divides a /\ d divides b <=> d = 1`,
  ("@binding:Library/prime.ml:402:4:COPRIME:0", {miz|!(a:num) (b:num).
    (num_coprime:num#num->bool) ((a:num),(b:num)) =
    (!(d:num).
         ((num_divides:num->num->bool) (d:num) (a:num) /\
          (num_divides:num->num->bool) (d:num) (b:num)) =
         (d:num) =
         1) [1]
proof
  let a b be num;
  !(d:num).
      (num_divides:num->num->bool) (d:num) (b:num)
      ==> (num_divides:num->num->bool) (d:num) (a:num)
      ==> (!(d:num).
               (num_divides:num->num->bool) (d:num) (a:num) /\
               (num_divides:num->num->bool) (d:num) (b:num)
               ==> (d:num) = 1)
      ==> (d:num) = 1 [2]
  proof
    let d be num;
    assume (num_divides:num->num->bool) (d:num) (b:num) [3];
    assume (num_divides:num->num->bool) (d:num) (a:num) [4];
    assume !(d:num).
               (num_divides:num->num->bool) (d:num) (a:num) /\
               (num_divides:num->num->bool) (d:num) (b:num)
               ==> (d:num) = 1 [5];
    (num_divides:num->num->bool) (d:num) (a:num) /\
    (num_divides:num->num->bool) (d:num) (b:num) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),5,4,3;
    (d:num) = 1 [7]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),5,4,3,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [DIVIDES_1]),5,4,3,7;
  !(d:num).
      (d:num) = 1
      ==> (!(d:num).
               (num_divides:num->num->bool) (d:num) (a:num) /\
               (num_divides:num->num->bool) (d:num) (b:num)
               ==> (d:num) = 1)
      ==> (num_divides:num->num->bool) (d:num) (a:num) [8]
  proof
    let d be num;
    assume (d:num) = 1 [9];
    assume !(d:num).
               (num_divides:num->num->bool) (d:num) (a:num) /\
               (num_divides:num->num->bool) (d:num) (b:num)
               ==> (d:num) = 1 [10];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [DIVIDES_1]),10,9;
  !(d:num).
      (d:num) = 1
      ==> (!(d:num).
               (num_divides:num->num->bool) (d:num) (a:num) /\
               (num_divides:num->num->bool) (d:num) (b:num)
               ==> (d:num) = 1)
      ==> (num_divides:num->num->bool) (d:num) (b:num) [11]
  proof
    let d be num;
    assume (d:num) = 1 [12];
    assume !(d:num).
               (num_divides:num->num->bool) (d:num) (a:num) /\
               (num_divides:num->num->bool) (d:num) (b:num)
               ==> (d:num) = 1 [13];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [DIVIDES_1]),13,12;
  !(d:num).
      (num_divides:num->num->bool) (d:num) (b:num)
      ==> (num_divides:num->num->bool) (d:num) (a:num)
      ==> (!(d:num).
               ((num_divides:num->num->bool) (d:num) (a:num) /\
                (num_divides:num->num->bool) (d:num) (b:num)) =
               (d:num) =
               1)
      ==> (d:num) = 1 [14]
  proof
    let d be num;
    assume (num_divides:num->num->bool) (d:num) (b:num) [15];
    assume (num_divides:num->num->bool) (d:num) (a:num) [16];
    assume !(d:num).
               ((num_divides:num->num->bool) (d:num) (a:num) /\
                (num_divides:num->num->bool) (d:num) (b:num)) =
               (d:num) =
               1 [17];
    (num_divides:num->num->bool) (d:num) (a:num) /\
    (num_divides:num->num->bool) (d:num) (b:num) [18]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),17,16,15,16,15;
    (d:num) = 1 [19]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) CONV_TAC REWR_CONV) GSYM)),17,16,15,18;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [DIVIDES_1]),17,16,15,19;
  (!(d:num).
       (num_divides:num->num->bool) (d:num) (a:num) /\
       (num_divides:num->num->bool) (d:num) (b:num)
       ==> (d:num) = 1) =
  (!(d:num).
       ((num_divides:num->num->bool) (d:num) (a:num) /\
        (num_divides:num->num->bool) (d:num) (b:num)) =
       (d:num) =
       1) [20]
    by MIZ3_HOL_BRANCHES [] 4 (REPEAT (orelse_ EQ_TAC STRIP_TAC)),2,8,11,14;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [coprime]),20;
|miz}));;

let COPRIME_GCD = Miz3_inline.prove
 (`!a b. coprime(a,b) <=> gcd(a,b) = 1`,
  ("@binding:Library/prime.ml:410:4:COPRIME_GCD:0", {miz|!(a:num) (b:num).
    (num_coprime:num#num->bool) ((a:num),(b:num)) =
    (num_gcd:num#num->num) ((a:num),(b:num)) =
    1 [1]
proof
  !(a:num) (b:num).
      (num_coprime:num#num->bool) ((a:num),(b:num)) =
      (num_divides:num->num->bool)
      ((num_gcd:num#num->num) ((a:num),(b:num)))
      1 [2] by NUMBER_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM DIVIDES_ONE]),2;
|miz}));;

let GCD_ONE = Miz3_inline.prove
 (`!a b. coprime(a,b) ==> gcd(a,b) = 1`,
  ("@binding:Library/prime.ml:414:4:GCD_ONE:0", {miz|!(a:num) (b:num).
    (num_coprime:num#num->bool) ((a:num),(b:num))
    ==> (num_gcd:num#num->num) ((a:num),(b:num)) = 1 [1] by NUMBER_TAC;
|miz}));;

let COPRIME_SYM = Miz3_inline.prove
 (`!a b. coprime(a,b) <=> coprime(b,a)`,
  ("@binding:Library/prime.ml:418:4:COPRIME_SYM:0", {miz|!(a:num) (b:num).
    (num_coprime:num#num->bool) ((a:num),(b:num)) =
    (num_coprime:num#num->bool) ((b:num),(a:num)) [1] by NUMBER_TAC;
|miz}));;

let COPRIME_BEZOUT = Miz3_inline.prove
 (`!a b. coprime(a,b) <=> ?x y. a * x - b * y = 1 \/ b * x - a * y = 1`,
  ("@binding:Library/prime.ml:422:4:COPRIME_BEZOUT:0", {miz|!(a:num) (b:num).
    (num_coprime:num#num->bool) ((a:num),(b:num)) =
    (?(x:num) (y:num).
         (a:num) * (x:num) - (b:num) * (y:num) = 1 \/
         (b:num) * (x:num) - (a:num) * (y:num) = 1) [1] by REWRITE_TAC [GCD_BEZOUT; DIVIDES_ONE; COPRIME_GCD];
|miz}));;

let COPRIME_DIVPROD = Miz3_inline.prove
 (`!d a b. d divides (a * b) /\ coprime(d,a) ==> d divides b`,
  ("@binding:Library/prime.ml:426:4:COPRIME_DIVPROD:0", {miz|!(d:num) (a:num) (b:num).
    (num_divides:num->num->bool) (d:num) ((a:num) * (b:num)) /\
    (num_coprime:num#num->bool) ((d:num),(a:num))
    ==> (num_divides:num->num->bool) (d:num) (b:num) [1] by NUMBER_TAC;
|miz}));;

let COPRIME_1 = Miz3_inline.prove
 (`(!a. coprime(a,1)) /\ (!a. coprime(1,a))`,
  ("@binding:Library/prime.ml:430:4:COPRIME_1:0", {miz|(!(a:num). (num_coprime:num#num->bool) ((a:num),1)) /\
(!(a:num). (num_coprime:num#num->bool) (1,(a:num))) [1] by NUMBER_TAC;
|miz}));;

let GCD_COPRIME = Miz3_inline.prove
 (`!a b a' b'. ~(gcd(a,b) = 0) /\ a = a' * gcd(a,b) /\ b = b' * gcd(a,b)
               ==> coprime(a',b')`,
  ("@binding:Library/prime.ml:434:4:GCD_COPRIME:0", {miz|!(a:num) (b:num) (a':num) (b':num).
    ~((num_gcd:num#num->num) ((a:num),(b:num)) = 0) /\
    (a:num) = (a':num) * (num_gcd:num#num->num) ((a:num),(b:num)) /\
    (b:num) = (b':num) * (num_gcd:num#num->num) ((a:num),(b:num))
    ==> (num_coprime:num#num->bool) ((a':num),(b':num)) [1] by NUMBER_TAC;
|miz}));;

let GCD_COPRIME_EXISTS = Miz3_inline.prove
 (`!a b. ?a' b'. a = a' * gcd(a,b) /\ b = b' * gcd(a,b) /\ coprime(a',b')`,
  ("@binding:Library/prime.ml:439:4:GCD_COPRIME_EXISTS:0", {miz|!(a:num) (b:num).
    ?(a':num) (b':num).
        (a:num) = (a':num) * (num_gcd:num#num->num) ((a:num),(b:num)) /\
        (b:num) = (b':num) * (num_gcd:num#num->num) ((a:num),(b:num)) /\
        (num_coprime:num#num->bool) ((a':num),(b':num)) [1]
proof
  let a b be num;
  (num_gcd:num#num->num) ((a:num),(b:num)) = 0
  ==> (?(a':num) (b':num).
           (a:num) =
           (a':num) * (num_gcd:num#num->num) ((a:num),(b:num)) /\
           (b:num) =
           (b':num) * (num_gcd:num#num->num) ((a:num),(b:num)) /\
           (num_coprime:num#num->bool) ((a':num),(b':num))) [2]
  proof
    assume (num_gcd:num#num->num) ((a:num),(b:num)) = 0 [3];
    (a:num) = 0 /\ (b:num) = 0
    ==> (?(a':num) (b':num).
             (a:num) =
             (a':num) * (num_gcd:num#num->num) ((a:num),(b:num)) /\
             (b:num) =
             (b':num) * (num_gcd:num#num->num) ((a:num),(b:num)) /\
             (num_coprime:num#num->bool) ((a':num),(b':num))) [4]
    proof
      assume (a:num) = 0 /\ (b:num) = 0 [5];
      (num_coprime:num#num->bool) (0,1) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC NUMBER_RULE),3,5;
      (a:num) = 0 * (num_gcd:num#num->num) ((a:num),(b:num)) /\
      (b:num) = 1 * (num_gcd:num#num->num) ((a:num),(b:num)) /\
      (num_coprime:num#num->bool) (0,1) [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES]),3,5,6;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "0"; parse_term "1"]),3,5,7;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) ASSUME_TAC (REWRITE_RULE [GCD_ZERO]))),3,4;
  ~((num_gcd:num#num->num) ((a:num),(b:num)) = 0)
  ==> (?(a':num) (b':num).
           (a:num) =
           (a':num) * (num_gcd:num#num->num) ((a:num),(b:num)) /\
           (b:num) =
           (b':num) * (num_gcd:num#num->num) ((a:num),(b:num)) /\
           (num_coprime:num#num->bool) ((a':num),(b':num))) [8]
  proof
    assume ~((num_gcd:num#num->num) ((a:num),(b:num)) = 0) [9];
    !(a':num) (x':num).
        (a:num) = (num_gcd:num#num->num) ((a:num),(b:num)) * (a':num) /\
        (b:num) = (num_gcd:num#num->num) ((a:num),(b:num)) * (x':num)
        ==> (a:num) =
            (a':num) * (num_gcd:num#num->num) ((a:num),(b:num)) /\
            (b:num) =
            (x':num) * (num_gcd:num#num->num) ((a:num),(b:num)) /\
            (num_coprime:num#num->bool) ((a':num),(x':num)) [10]
    proof
      let a' x' be num;
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [GCD_COPRIME; MULT_SYM]),9;
    (?(x:num) (x':num).
         (a:num) = (num_gcd:num#num->num) ((a:num),(b:num)) * (x:num) /\
         (b:num) = (num_gcd:num#num->num) ((a:num),(b:num)) * (x':num))
    ==> (?(a':num) (b':num).
             (a:num) =
             (a':num) * (num_gcd:num#num->num) ((a:num),(b:num)) /\
             (b:num) =
             (b':num) * (num_gcd:num#num->num) ((a:num),(b:num)) /\
             (num_coprime:num#num->bool) ((a':num),(b':num))) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT (then_ (MATCH_MP_TAC MONO_EXISTS) GEN_TAC)),9,10;
    (?(x:num).
         (a:num) = (num_gcd:num#num->num) ((a:num),(b:num)) * (x:num) /\
         (?(x:num).
              (b:num) =
              (num_gcd:num#num->num) ((a:num),(b:num)) * (x:num)))
    ==> (?(a':num) (b':num).
             (a:num) =
             (a':num) * (num_gcd:num#num->num) ((a:num),(b:num)) /\
             (b:num) =
             (b':num) * (num_gcd:num#num->num) ((a:num),(b:num)) /\
             (num_coprime:num#num->bool) ((a':num),(b':num))) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [RIGHT_AND_EXISTS_THM]),9,11;
    (num_divides:num->num->bool)
    ((num_gcd:num#num->num) ((a:num),(b:num)))
    (a:num) /\
    (num_divides:num->num->bool)
    ((num_gcd:num#num->num) ((a:num),(b:num)))
    (b:num)
    ==> (?(a':num) (b':num).
             (a:num) =
             (a':num) * (num_gcd:num#num->num) ((a:num),(b:num)) /\
             (b:num) =
             (b':num) * (num_gcd:num#num->num) ((a:num),(b:num)) /\
             (num_coprime:num#num->bool) ((a':num),(b':num))) [13]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [divides; LEFT_AND_EXISTS_THM]),9,12;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (CONJUNCT1 (SPECL [parse_term "a:num"; parse_term "b:num"] GCD))),9,13;
qed
  by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "gcd(a,b) = 0")),2,8;
|miz}));;

let COPRIME_DIVPROD_IFF = Miz3_inline.prove
 (`!d a. ~(d = 0)
         ==> ((!b. d divides a * b ==> d divides b) <=> coprime(d,a))`,
  ("@binding:Library/prime.ml:451:4:COPRIME_DIVPROD_IFF:0", {miz|!(d:num) (a:num).
    ~((d:num) = 0)
    ==> (!(b:num).
             (num_divides:num->num->bool) (d:num) ((a:num) * (b:num))
             ==> (num_divides:num->num->bool) (d:num) (b:num)) =
        (num_coprime:num#num->bool) ((d:num),(a:num)) [1]
proof
  let d a be num;
  assume ~((d:num) = 0) [2];
  !(a':num) (b':num).
      (a':num) * (num_gcd:num#num->num) ((d:num),(a:num)) = (d:num) /\
      (b':num) * (num_gcd:num#num->num) ((d:num),(a:num)) = (a:num) /\
      (num_coprime:num#num->bool) ((a':num),(b':num))
      ==> (!(b:num).
               (num_divides:num->num->bool) (d:num) ((a:num) * (b:num))
               ==> (num_divides:num->num->bool) (d:num) (b:num))
      ==> (num_coprime:num#num->bool) ((d:num),(a:num)) [3]
  proof
    let a' b' be num;
    (num_coprime:num#num->bool) ((a':num),(b':num))
    ==> (b':num) * (num_gcd:num#num->num) ((d:num),(a:num)) = (a:num)
    ==> (a':num) * (num_gcd:num#num->num) ((d:num),(a:num)) = (d:num)
    ==> (!(b:num).
             (num_divides:num->num->bool) (d:num) ((a:num) * (b:num))
             ==> (num_divides:num->num->bool) (d:num) (b:num))
    ==> (num_coprime:num#num->bool) ((d:num),(a:num)) [4]
    proof
      assume (num_coprime:num#num->bool) ((a':num),(b':num)) [5];
      assume (b':num) * (num_gcd:num#num->num) ((d:num),(a:num)) =
             (a:num) [6];
      assume (a':num) * (num_gcd:num#num->num) ((d:num),(a:num)) =
             (d:num) [7];
      ~((d:num) = 0)
      ==> (a':num) * (num_gcd:num#num->num) ((d:num),(a:num)) = (d:num)
      ==> (b':num) * (num_gcd:num#num->num) ((d:num),(a:num)) = (a:num)
      ==> (num_coprime:num#num->bool) ((a':num),(b':num))
      ==> (num_divides:num->num->bool) (d:num) ((a:num) * (a':num)) [8]
        by NUMBER_TAC;
      (num_divides:num->num->bool) (d:num) ((a:num) * (a':num)) [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),2,7,6,5,8;
      ~((d:num) = 0)
      ==> (a':num) * (num_gcd:num#num->num) ((d:num),(a:num)) = (d:num)
      ==> (b':num) * (num_gcd:num#num->num) ((d:num),(a:num)) = (a:num)
      ==> (num_coprime:num#num->bool) ((a':num),(b':num))
      ==> (num_divides:num->num->bool) (d:num) (a':num)
      ==> (num_coprime:num#num->bool) ((d:num),(a:num)) [10]
        by NUMBER_TAC;
      (num_divides:num->num->bool) (d:num) (a':num)
      ==> (num_coprime:num#num->bool) ((d:num),(a:num)) [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),2,7,6,5,10;
      ((num_divides:num->num->bool) (d:num) ((a:num) * (a':num))
       ==> (num_divides:num->num->bool) (d:num) (a':num))
      ==> (num_coprime:num#num->bool) ((d:num),(a:num)) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ANTS_TAC),2,7,6,5,9,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "a':num")))),2,7,6,5,12;
  qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),2,4;
  (?(a':num) (b':num).
       (a':num) * (num_gcd:num#num->num) ((d:num),(a:num)) = (d:num) /\
       (b':num) * (num_gcd:num#num->num) ((d:num),(a:num)) = (a:num) /\
       (num_coprime:num#num->bool) ((a':num),(b':num)))
  ==> (!(b:num).
           (num_divides:num->num->bool) (d:num) ((a:num) * (b:num))
           ==> (num_divides:num->num->bool) (d:num) (b:num))
  ==> (num_coprime:num#num->bool) ((d:num),(a:num)) [13]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),2,3;
  (!(b:num).
       (num_divides:num->num->bool) (d:num) ((a:num) * (b:num))
       ==> (num_divides:num->num->bool) (d:num) (b:num))
  ==> (num_coprime:num#num->bool) ((d:num),(a:num)) [14]
    by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (GSYM (ISPECL [parse_term "d:num"; parse_term "a:num"] GCD_COPRIME_EXISTS))),2,13;
  (num_coprime:num#num->bool) ((d:num),(a:num))
  ==> (!(b:num).
           (num_divides:num->num->bool) (d:num) ((a:num) * (b:num))
           ==> (num_divides:num->num->bool) (d:num) (b:num)) [15]
    by MIZ3_HOL_CONTEXT [""] (CONV_TAC NUMBER_RULE),2;
qed by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),2,14,15;
|miz}));;

let CONG_MULT_LCANCEL_IFF = Miz3_inline.prove
 (`!a n. ~(n = 0)
         ==> ((!x y. (a * x == a * y) (mod n) ==> (x == y) (mod n)) <=>
              coprime(a,n))`,
  ("@binding:Library/prime.ml:461:4:CONG_MULT_LCANCEL_IFF:0", {miz|!(a:num) (n:num).
    ~((n:num) = 0)
    ==> (!(x:num) (y:num).
             ((a:num) * (x:num) == (a:num) * (y:num))
             ((num_mod:num->num->num->bool) (n:num))
             ==> ((x:num) == (y:num))
                 ((num_mod:num->num->num->bool) (n:num))) =
        (num_coprime:num#num->bool) ((a:num),(n:num)) [1]
proof
  let a n be num;
  assume ~((n:num) = 0) [2];
  (num_coprime:num#num->bool) ((n:num),(a:num))
  ==> (num_coprime:num#num->bool) ((a:num),(n:num)) [3]
    by MIZ3_HOL_CONTEXT [""] (CONV_TAC NUMBER_RULE),2;
  (!(y:num).
       ((a:num) * 0 == (a:num) * (y:num))
       ((num_mod:num->num->num->bool) (n:num))
       ==> (0 == (y:num)) ((num_mod:num->num->num->bool) (n:num)))
  ==> (num_coprime:num#num->bool) ((a:num),(n:num)) [4] by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC
  [MULT_CLAUSES;
  NUMBER_RULE (parse_term "(0 == x) (mod n) <=> n divides x");
  COPRIME_DIVPROD_IFF]),2,3;
  (!(x:num) (y:num).
       ((a:num) * (x:num) == (a:num) * (y:num))
       ((num_mod:num->num->num->bool) (n:num))
       ==> ((x:num) == (y:num)) ((num_mod:num->num->num->bool) (n:num)))
  ==> (num_coprime:num#num->bool) ((a:num),(n:num)) [5]
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "0")))),2,4;
  (num_coprime:num#num->bool) ((a:num),(n:num))
  ==> (!(x:num) (y:num).
           ((a:num) * (x:num) == (a:num) * (y:num))
           ((num_mod:num->num->num->bool) (n:num))
           ==> ((x:num) == (y:num))
               ((num_mod:num->num->num->bool) (n:num))) [6]
    by MIZ3_HOL_CONTEXT [""] (CONV_TAC NUMBER_RULE),2;
qed by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),2,5,6;
|miz}));;

let CONG_MULT_RCANCEL_IFF = Miz3_inline.prove
 (`!a n. ~(n = 0)
         ==> ((!x y. (x * a == y * a) (mod n) ==> (x == y) (mod n)) <=>
              coprime(a,n))`,
  ("@binding:Library/prime.ml:471:4:CONG_MULT_RCANCEL_IFF:0", {miz|!(a:num) (n:num).
    ~((n:num) = 0)
    ==> (!(x:num) (y:num).
             ((x:num) * (a:num) == (y:num) * (a:num))
             ((num_mod:num->num->num->bool) (n:num))
             ==> ((x:num) == (y:num))
                 ((num_mod:num->num->num->bool) (n:num))) =
        (num_coprime:num#num->bool) ((a:num),(n:num)) [1]
proof
  !(a:num) (n:num).
      ~((n:num) = 0)
      ==> (!(x:num) (y:num).
               ((a:num) * (x:num) == (a:num) * (y:num))
               ((num_mod:num->num->num->bool) (n:num))
               ==> ((x:num) == (y:num))
                   ((num_mod:num->num->num->bool) (n:num))) =
          (num_coprime:num#num->bool) ((a:num),(n:num)) [2]
    by REWRITE_TAC [CONG_MULT_LCANCEL_IFF];
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [MULT_SYM]),2;
|miz}));;

let COPRIME_0 = Miz3_inline.prove
 (`(!d. coprime(d,0) <=> d = 1) /\
   (!d. coprime(0,d) <=> d = 1)`,
  ("@binding:Library/prime.ml:477:4:COPRIME_0:0", {miz|(!(d:num). (num_coprime:num#num->bool) ((d:num),0) = (d:num) = 1) /\
(!(d:num). (num_coprime:num#num->bool) (0,(d:num)) = (d:num) = 1) [1] by NUMBER_TAC;
|miz}));;

let COPRIME_MUL = Miz3_inline.prove
 (`!d a b. coprime(d,a) /\ coprime(d,b) ==> coprime(d,a * b)`,
  ("@binding:Library/prime.ml:482:4:COPRIME_MUL:0", {miz|!(d:num) (a:num) (b:num).
    (num_coprime:num#num->bool) ((d:num),(a:num)) /\
    (num_coprime:num#num->bool) ((d:num),(b:num))
    ==> (num_coprime:num#num->bool) ((d:num),(a:num) * (b:num)) [1] by NUMBER_TAC;
|miz}));;

let COPRIME_LMUL2 = Miz3_inline.prove
 (`!d a b. coprime(d,a * b) ==> coprime(d,b)`,
  ("@binding:Library/prime.ml:486:4:COPRIME_LMUL2:0", {miz|!(d:num) (a:num) (b:num).
    (num_coprime:num#num->bool) ((d:num),(a:num) * (b:num))
    ==> (num_coprime:num#num->bool) ((d:num),(b:num)) [1] by NUMBER_TAC;
|miz}));;

let COPRIME_RMUL2 = Miz3_inline.prove
 (`!d a b.  coprime(d,a * b) ==> coprime(d,a)`,
  ("@binding:Library/prime.ml:490:4:COPRIME_RMUL2:0", {miz|!(d:num) (a:num) (b:num).
    (num_coprime:num#num->bool) ((d:num),(a:num) * (b:num))
    ==> (num_coprime:num#num->bool) ((d:num),(a:num)) [1] by NUMBER_TAC;
|miz}));;

let COPRIME_LMUL = Miz3_inline.prove
 (`!d a b. coprime(a * b,d) <=> coprime(a,d) /\ coprime(b,d)`,
  ("@binding:Library/prime.ml:494:4:COPRIME_LMUL:0", {miz|!(d:num) (a:num) (b:num).
    (num_coprime:num#num->bool) ((a:num) * (b:num),(d:num)) =
    ((num_coprime:num#num->bool) ((a:num),(d:num)) /\
     (num_coprime:num#num->bool) ((b:num),(d:num))) [1] by NUMBER_TAC;
|miz}));;

let COPRIME_RMUL = Miz3_inline.prove
 (`!d a b. coprime(d,a * b) <=> coprime(d,a) /\ coprime(d,b)`,
  ("@binding:Library/prime.ml:498:4:COPRIME_RMUL:0", {miz|!(d:num) (a:num) (b:num).
    (num_coprime:num#num->bool) ((d:num),(a:num) * (b:num)) =
    ((num_coprime:num#num->bool) ((d:num),(a:num)) /\
     (num_coprime:num#num->bool) ((d:num),(b:num))) [1] by NUMBER_TAC;
|miz}));;

let COPRIME_EXP = Miz3_inline.prove
 (`!n a d. coprime(d,a) ==> coprime(d,a EXP n)`,
  ("@binding:Library/prime.ml:502:4:COPRIME_EXP:0", {miz|!(n:num) (a:num) (d:num).
    (num_coprime:num#num->bool) ((d:num),(a:num))
    ==> (num_coprime:num#num->bool) ((d:num),(a:num) EXP (n:num)) [1]
proof
  !(a:num) (d:num).
      (num_coprime:num#num->bool) ((d:num),(a:num))
      ==> (num_coprime:num#num->bool) ((d:num),(a:num) EXP 0) [2]
    by REWRITE_TAC [EXP; COPRIME_1];
  !(n:num).
      (!(a:num) (d:num).
           (num_coprime:num#num->bool) ((d:num),(a:num))
           ==> (num_coprime:num#num->bool)
               ((d:num),(a:num) EXP (n:num)))
      ==> (!(a:num) (d:num).
               (num_coprime:num#num->bool) ((d:num),(a:num))
               ==> (num_coprime:num#num->bool)
                   ((d:num),(a:num) EXP (SUC:num->num) (n:num))) [3]
  proof
    let n be num;
    assume !(a:num) (d:num).
               (num_coprime:num#num->bool) ((d:num),(a:num))
               ==> (num_coprime:num#num->bool)
                   ((d:num),(a:num) EXP (n:num)) [4];
    !(d:num) (a:num).
        (num_coprime:num#num->bool) ((d:num),(a:num))
        ==> (num_coprime:num#num->bool)
            ((d:num),(a:num) * (a:num) EXP (n:num)) [5]
    proof
      let d a be num;
      (num_coprime:num#num->bool) ((d:num),(a:num))
      ==> (num_coprime:num#num->bool)
          ((d:num),(a:num) * (a:num) EXP (n:num)) [6]
      proof
        assume (num_coprime:num#num->bool) ((d:num),(a:num)) [7];
        (num_coprime:num#num->bool) ((d:num),(a:num) EXP (n:num)) [8]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,7,7;
        (num_coprime:num#num->bool) ((d:num),(a:num)) /\
        (num_coprime:num#num->bool) ((d:num),(a:num) EXP (n:num)) [9]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,7,8;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC COPRIME_MUL),4,7,9;
    qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),4,6;
    !(a:num) (d:num).
        (num_coprime:num#num->bool) ((d:num),(a:num))
        ==> (num_coprime:num#num->bool)
            ((d:num),(a:num) * (a:num) EXP (n:num)) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT GEN_TAC),4,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXP; COPRIME_1]),4,10;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let COPRIME_EXP_IMP = Miz3_inline.prove
 (`!n a b. coprime(a,b) ==> coprime(a EXP n,b EXP n)`,
  ("@binding:Library/prime.ml:509:4:COPRIME_EXP_IMP:0", {miz|!(n:num) (a:num) (b:num).
    (num_coprime:num#num->bool) ((a:num),(b:num))
    ==> (num_coprime:num#num->bool)
        ((a:num) EXP (n:num),(b:num) EXP (n:num)) [1]
proof
  !(a:num) (b:num) (n:num).
      (num_coprime:num#num->bool) ((a:num),(b:num))
      ==> (num_coprime:num#num->bool)
          ((a:num) EXP (n:num),(b:num) EXP (n:num)) [2]
  proof
    let a b n be num;
    (num_coprime:num#num->bool) ((a:num),(b:num))
    ==> (num_coprime:num#num->bool)
        ((a:num) EXP (n:num),(b:num) EXP (n:num)) [3]
    proof
      assume (num_coprime:num#num->bool) ((a:num),(b:num)) [4];
      (num_coprime:num#num->bool) ((b:num),(a:num)) [5]
        by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [COPRIME_SYM]),4,4;
      (num_coprime:num#num->bool) ((b:num),(a:num) EXP (n:num)) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC COPRIME_EXP),4,5;
      (num_coprime:num#num->bool) ((a:num) EXP (n:num),(b:num)) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [COPRIME_SYM]),4,6;
    qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC COPRIME_EXP),4,7;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let COPRIME_REXP = Miz3_inline.prove
 (`!m n k. coprime(m,n EXP k) <=> coprime(m,n) \/ k = 0`,
  ("@binding:Library/prime.ml:516:4:COPRIME_REXP:0", {miz|!(m:num) (n:num) (k:num).
    (num_coprime:num#num->bool) ((m:num),(n:num) EXP (k:num)) =
    ((num_coprime:num#num->bool) ((m:num),(n:num)) \/ (k:num) = 0) [1]
proof
  let m be num;
  !(n:num) (k:num).
      (num_coprime:num#num->bool) ((m:num),(n:num) EXP (k:num)) =
      ((num_coprime:num#num->bool) ((m:num),(n:num)) \/ (k:num) = 0) [2]
  proof
    let n be num;
    (num_coprime:num#num->bool) ((m:num),(n:num) EXP 0) =
    ((num_coprime:num#num->bool) ((m:num),(n:num)) \/ 0 = 0) [3]
      by REWRITE_TAC [CONJUNCT1 EXP; COPRIME_1];
    !(k:num).
        (num_coprime:num#num->bool) ((m:num),(n:num) EXP (k:num)) =
        ((num_coprime:num#num->bool) ((m:num),(n:num)) \/ (k:num) = 0)
        ==> (num_coprime:num#num->bool)
            ((m:num),(n:num) EXP (SUC:num->num) (k:num)) =
            ((num_coprime:num#num->bool) ((m:num),(n:num)) \/
             (SUC:num->num) (k:num) = 0) [4]
    proof
      let k be num;
      assume (num_coprime:num#num->bool) ((m:num),(n:num) EXP (k:num)) =
             ((num_coprime:num#num->bool) ((m:num),(n:num)) \/
              (k:num) = 0) [5];
      (num_coprime:num#num->bool)
      ((m:num),(n:num) * (n:num) EXP (k:num))
      ==> (num_coprime:num#num->bool) ((m:num),(n:num)) [6]
        by MIZ3_HOL_CONTEXT [""] (CONV_TAC NUMBER_RULE),5;
      (num_coprime:num#num->bool)
      ((m:num),(n:num) EXP (SUC:num->num) (k:num))
      ==> (num_coprime:num#num->bool) ((m:num),(n:num)) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXP]),5,6;
      (num_coprime:num#num->bool)
      ((m:num),(n:num) EXP (SUC:num->num) (k:num))
      ==> (num_coprime:num#num->bool) ((m:num),(n:num)) \/
          (SUC:num->num) (k:num) = 0 [8]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [COPRIME_EXP; NOT_SUC]),5,7;
      (num_coprime:num#num->bool) ((m:num),(n:num)) \/
      (SUC:num->num) (k:num) = 0
      ==> (num_coprime:num#num->bool)
          ((m:num),(n:num) EXP (SUC:num->num) (k:num)) [9]
        by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [COPRIME_EXP; NOT_SUC]),5;
      (num_coprime:num#num->bool)
      ((m:num),(n:num) EXP (SUC:num->num) (k:num)) =
      ((num_coprime:num#num->bool) ((m:num),(n:num)) \/
       (SUC:num->num) (k:num) = 0) [10]
        by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),5,8,9;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [CONJUNCT1 EXP; COPRIME_1]),5,10;
  qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let COPRIME_LEXP = Miz3_inline.prove
 (`!m n k. coprime(m EXP k,n) <=> coprime(m,n) \/ k = 0`,
  ("@binding:Library/prime.ml:523:4:COPRIME_LEXP:0", {miz|!(m:num) (n:num) (k:num).
    (num_coprime:num#num->bool) ((m:num) EXP (k:num),(n:num)) =
    ((num_coprime:num#num->bool) ((m:num),(n:num)) \/ (k:num) = 0) [1]
proof
  !(m:num) (n:num) (k:num).
      (num_coprime:num#num->bool) ((n:num),(m:num) EXP (k:num)) =
      ((num_coprime:num#num->bool) ((n:num),(m:num)) \/ (k:num) = 0) [2]
    by REWRITE_TAC [COPRIME_REXP];
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [COPRIME_SYM]),2;
|miz}));;

let COPRIME_EXP2 = Miz3_inline.prove
 (`!m n k. coprime(m EXP k,n EXP k) <=> coprime(m,n) \/ k = 0`,
  ("@binding:Library/prime.ml:527:4:COPRIME_EXP2:0", {miz|!(m:num) (n:num) (k:num).
    (num_coprime:num#num->bool)
    ((m:num) EXP (k:num),(n:num) EXP (k:num)) =
    ((num_coprime:num#num->bool) ((m:num),(n:num)) \/ (k:num) = 0) [1] by REWRITE_TAC [COPRIME_REXP; COPRIME_LEXP; DISJ_ACI];
|miz}));;

let COPRIME_EXP2_SUC = Miz3_inline.prove
 (`!n a b. coprime(a EXP (SUC n),b EXP (SUC n)) <=> coprime(a,b)`,
  ("@binding:Library/prime.ml:531:4:COPRIME_EXP2_SUC:0", {miz|!(n:num) (a:num) (b:num).
    (num_coprime:num#num->bool)
    ((a:num) EXP (SUC:num->num) (n:num),
     (b:num) EXP (SUC:num->num) (n:num)) =
    (num_coprime:num#num->bool) ((a:num),(b:num)) [1] by REWRITE_TAC [COPRIME_EXP2; NOT_SUC];
|miz}));;

let COPRIME_NPRODUCT_EQ = Miz3_inline.prove
 (`(!(f:A->num) a s.
        FINITE s
        ==> (coprime(a,nproduct s f) <=> !i. i IN s ==> coprime(a,f i))) /\
   (!(f:A->num) b s.
        FINITE s
        ==> (coprime(nproduct s f,b) <=> !i. i IN s ==> coprime(f i,b)))`,
  ("@binding:Library/prime.ml:535:4:COPRIME_NPRODUCT_EQ:0", {miz|(!(f:A->num) (a:num) (s:A->bool).
     (FINITE:(A->bool)->bool) (s:A->bool)
     ==> (num_coprime:num#num->bool)
         ((a:num),
          (nproduct:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num)) =
         (!(i:A).
              (i:A) IN (s:A->bool)
              ==> (num_coprime:num#num->bool)
                  ((a:num),(f:A->num) (i:A)))) /\
(!(f:A->num) (b:num) (s:A->bool).
     (FINITE:(A->bool)->bool) (s:A->bool)
     ==> (num_coprime:num#num->bool)
         ((nproduct:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num),
          (b:num)) =
         (!(i:A).
              (i:A) IN (s:A->bool)
              ==> (num_coprime:num#num->bool)
                  ((f:A->num) (i:A),(b:num)))) [1]
proof
  !(f:A->num) (a:num) (s:A->bool).
      (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (num_coprime:num#num->bool)
          ((a:num),
           (nproduct:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num)) =
          (!(i:A).
               (i:A) IN (s:A->bool)
               ==> (num_coprime:num#num->bool)
                   ((a:num),(f:A->num) (i:A))) [2]
  proof
    let f be A->num;
    !(a:num) (s:A->bool).
        (FINITE:(A->bool)->bool) (s:A->bool)
        ==> (num_coprime:num#num->bool)
            ((a:num),
             (nproduct:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num)) =
            (!(i:A).
                 (i:A) IN (s:A->bool)
                 ==> (num_coprime:num#num->bool)
                     ((a:num),(f:A->num) (i:A))) [3]
    proof
      let a be num;
      !(x:A) (s:A->bool).
          (num_coprime:num#num->bool)
          ((a:num),
           (nproduct:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num)) =
          (!(i:A).
               (i:A) IN (s:A->bool)
               ==> (num_coprime:num#num->bool)
                   ((a:num),(f:A->num) (i:A))) /\
          ~((x:A) IN (s:A->bool)) /\
          (FINITE:(A->bool)->bool) (s:A->bool)
          ==> (num_coprime:num#num->bool)
              ((a:num),
               (f:A->num) (x:A) *
               (nproduct:(A->bool)->(A->num)->num) (s:A->bool)
               (f:A->num)) =
              (!(i:A).
                   (i:A) IN (x:A) INSERT (s:A->bool)
                   ==> (num_coprime:num#num->bool)
                       ((a:num),(f:A->num) (i:A))) [4]
        by SIMP_TAC [COPRIME_RMUL; FORALL_IN_INSERT];
      (num_coprime:num#num->bool)
      ((a:num),(nproduct:(A->bool)->(A->num)->num) {} (f:A->num)) =
      (!(i:A).
           (i:A) IN {}
           ==> (num_coprime:num#num->bool) ((a:num),(f:A->num) (i:A))) /\
      (!(x:A) (s:A->bool).
           (num_coprime:num#num->bool)
           ((a:num),
            (nproduct:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num)) =
           (!(i:A).
                (i:A) IN (s:A->bool)
                ==> (num_coprime:num#num->bool)
                    ((a:num),(f:A->num) (i:A))) /\
           ~((x:A) IN (s:A->bool)) /\
           (FINITE:(A->bool)->bool) (s:A->bool)
           ==> (num_coprime:num#num->bool)
               ((a:num),
                (nproduct:(A->bool)->(A->num)->num)
                ((x:A) INSERT (s:A->bool))
                (f:A->num)) =
               (!(i:A).
                    (i:A) IN (x:A) INSERT (s:A->bool)
                    ==> (num_coprime:num#num->bool)
                        ((a:num),(f:A->num) (i:A)))) [5]
        by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [NPRODUCT_CLAUSES; NOT_IN_EMPTY; COPRIME_1]),4;
    qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),5;
  qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),3;
  (!(f:A->num) (a:num) (s:A->bool).
       (FINITE:(A->bool)->bool) (s:A->bool)
       ==> (num_coprime:num#num->bool)
           ((a:num),
            (nproduct:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num)) =
           (!(i:A).
                (i:A) IN (s:A->bool)
                ==> (num_coprime:num#num->bool)
                    ((a:num),(f:A->num) (i:A)))) /\
  (!(f:A->num) (b:num) (s:A->bool).
       (FINITE:(A->bool)->bool) (s:A->bool)
       ==> (num_coprime:num#num->bool)
           ((b:num),
            (nproduct:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num)) =
           (!(i:A).
                (i:A) IN (s:A->bool)
                ==> (num_coprime:num#num->bool)
                    ((b:num),(f:A->num) (i:A)))) [6]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC []),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) RAND_CONV ONCE_DEPTH_CONV) [COPRIME_SYM]),6;
|miz}));;

let COPRIME_NPRODUCT = Miz3_inline.prove
 (`!s n. FINITE s /\ (!x. x IN s ==> coprime(n,a x))
         ==> coprime(n,nproduct s a)`,
  ("@binding:Library/prime.ml:548:4:COPRIME_NPRODUCT:0", {miz|parameter a be ?146961->num;
!(s:?146961->bool) (n:num).
    (FINITE:(?146961->bool)->bool) (s:?146961->bool) /\
    (!(x:?146961).
         (x:?146961) IN (s:?146961->bool)
         ==> (num_coprime:num#num->bool)
             ((n:num),(a:?146961->num) (x:?146961)))
    ==> (num_coprime:num#num->bool)
        ((n:num),
         (nproduct:(?146961->bool)->(?146961->num)->num)
         (s:?146961->bool)
         (a:?146961->num)) [1] by SIMP_TAC [COPRIME_NPRODUCT_EQ];
|miz}));;

let COPRIME_DIVISORS = Miz3_inline.prove
 (`!a b d e. d divides a /\ e divides b /\ coprime(a,b) ==> coprime(d,e)`,
  ("@binding:Library/prime.ml:553:4:COPRIME_DIVISORS:0", {miz|!(a:num) (b:num) (d:num) (e:num).
    (num_divides:num->num->bool) (d:num) (a:num) /\
    (num_divides:num->num->bool) (e:num) (b:num) /\
    (num_coprime:num#num->bool) ((a:num),(b:num))
    ==> (num_coprime:num#num->bool) ((d:num),(e:num)) [1] by NUMBER_TAC;
|miz}));;

let COPRIME_REFL = Miz3_inline.prove
 (`!n. coprime(n,n) <=> n = 1`,
  ("@binding:Library/prime.ml:557:4:COPRIME_REFL:0", {miz|!(n:num). (num_coprime:num#num->bool) ((n:num),(n:num)) = (n:num) = 1 [1] by NUMBER_TAC;
|miz}));;

let COPRIME_PLUS1 = Miz3_inline.prove
 (`!n. coprime(n + 1,n)`,
  ("@binding:Library/prime.ml:561:4:COPRIME_PLUS1:0", {miz|!(n:num). (num_coprime:num#num->bool) ((n:num) + 1,(n:num)) [1] by NUMBER_TAC;
|miz}));;

let COPRIME_MINUS1 = Miz3_inline.prove
 (`!n. ~(n = 0) ==> coprime(n - 1,n)`,
  ("@binding:Library/prime.ml:565:4:COPRIME_MINUS1:0", {miz|!(n:num).
    ~((n:num) = 0)
    ==> (num_coprime:num#num->bool) ((n:num) - 1,(n:num)) [1]
proof
  let n be num;
  assume ~((n:num) = 0) [2];
  !(d:num).
      (num_divides:num->num->bool) (d:num) (n:num) /\
      (num_divides:num->num->bool) (d:num) ((n:num) - 1)
      ==> (d:num) = 1 [3]
  proof
    let d be num;
    (num_divides:num->num->bool) (d:num) ((n:num) - ((n:num) - 1))
    ==> (d:num) = 1 [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC
  [ARITH_RULE (parse_term "~(n = 0) ==> n - (n - 1) = 1"); DIVIDES_ONE]),2;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP DIVIDES_SUB))),2,4;
  !(d:num).
      (num_divides:num->num->bool) (d:num) ((n:num) - 1) /\
      (num_divides:num->num->bool) (d:num) (n:num)
      ==> (d:num) = 1 [5]
    by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [CONJ_SYM]),2,3;
qed by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [coprime]),2,5;
|miz}));;

let GCD_EXP = Miz3_inline.prove
 (`!n a b. gcd(a EXP n,b EXP n) = gcd(a,b) EXP n`,
  ("@binding:Library/prime.ml:571:4:GCD_EXP:0", {miz|!(n:num) (a:num) (b:num).
    (num_gcd:num#num->num) ((a:num) EXP (n:num),(b:num) EXP (n:num)) =
    (num_gcd:num#num->num) ((a:num),(b:num)) EXP (n:num) [1]
proof
  !(a:num) (b:num) (n:num).
      (num_gcd:num#num->num) ((a:num) EXP (n:num),(b:num) EXP (n:num)) =
      (num_gcd:num#num->num) ((a:num),(b:num)) EXP (n:num) [2]
  proof
    let a b n be num;
    !(a':num) (b':num).
        (a:num) = (a':num) * (num_gcd:num#num->num) ((a:num),(b:num)) /\
        (b:num) = (b':num) * (num_gcd:num#num->num) ((a:num),(b:num)) /\
        (num_coprime:num#num->bool) ((a':num),(b':num))
        ==> (num_gcd:num#num->num)
            ((a:num) EXP (n:num),(b:num) EXP (n:num)) =
            (num_gcd:num#num->num) ((a:num),(b:num)) EXP (n:num) [3]
    proof
      let a' b' be num;
      (num_coprime:num#num->bool) ((a':num),(b':num))
      ==> (b:num) = (b':num) * (num_gcd:num#num->num) ((a:num),(b:num))
      ==> (a:num) = (a':num) * (num_gcd:num#num->num) ((a:num),(b:num))
      ==> (num_gcd:num#num->num)
          ((a:num) EXP (n:num),(b:num) EXP (n:num)) =
          (num_gcd:num#num->num) ((a:num),(b:num)) EXP (n:num) [4]
      proof
        assume (num_coprime:num#num->bool) ((a':num),(b':num)) [5];
        assume (b:num) =
               (b':num) * (num_gcd:num#num->num) ((a:num),(b:num)) [6];
        assume (a:num) =
               (a':num) * (num_gcd:num#num->num) ((a:num),(b:num)) [7];
        (num_coprime:num#num->bool)
        ((a':num) EXP (n:num),(b':num) EXP (n:num)) [8]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [COPRIME_LEXP; COPRIME_REXP]),7,6,5;
        (num_gcd:num#num->num)
        ((a':num) EXP (n:num),(b':num) EXP (n:num)) =
        1 /\
        (num_gcd:num#num->num) ((a':num),(b':num)) EXP (n:num) = 1 [9]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM COPRIME_GCD; EXP_EQ_1]),7,6,5,8;
        (num_gcd:num#num->num) ((a:num),(b:num)) EXP (n:num) *
        (num_gcd:num#num->num)
        ((a':num) EXP (n:num),(b':num) EXP (n:num)) =
        (num_gcd:num#num->num) ((a:num),(b:num)) EXP (n:num) *
        (num_gcd:num#num->num) ((a':num),(b':num)) EXP (n:num) [10]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (NUM_RING (parse_term "x = 1 /\\ y = 1 ==> a * x = a * y"))),7,6,5,9;
        (num_gcd:num#num->num)
        (((a':num) * (num_gcd:num#num->num) ((a:num),(b:num))) EXP
         (n:num),
         ((b':num) * (num_gcd:num#num->num) ((a:num),(b:num))) EXP
         (n:num)) =
        (num_gcd:num#num->num)
        ((a':num) * (num_gcd:num#num->num) ((a:num),(b:num)),
         (b':num) * (num_gcd:num#num->num) ((a:num),(b:num))) EXP
        (n:num) [11]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [MULT_EXP; GCD_RMUL]),7,6,5,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_ASM_REWRITE_TAC []),7,6,5,11;
    qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),4;
    (?(a':num) (b':num).
         (a:num) = (a':num) * (num_gcd:num#num->num) ((a:num),(b:num)) /\
         (b:num) = (b':num) * (num_gcd:num#num->num) ((a:num),(b:num)) /\
         (num_coprime:num#num->bool) ((a':num),(b':num)))
    ==> (num_gcd:num#num->num)
        ((a:num) EXP (n:num),(b:num) EXP (n:num)) =
        (num_gcd:num#num->num) ((a:num),(b:num)) EXP (n:num) [12]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),3;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPECL [parse_term "a:num"; parse_term "b:num"] GCD_COPRIME_EXISTS)),12;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let DIVIDES_EXP2_REV = Miz3_inline.prove
 (`!n a b. (a EXP n) divides (b EXP n) /\ ~(n = 0) ==> a divides b`,
  ("@binding:Library/prime.ml:583:4:DIVIDES_EXP2_REV:0", {miz|!(n:num) (a:num) (b:num).
    (num_divides:num->num->bool) ((a:num) EXP (n:num))
    ((b:num) EXP (n:num)) /\
    ~((n:num) = 0)
    ==> (num_divides:num->num->bool) (a:num) (b:num) [1]
proof
  !(n:num) (a:num) (b:num).
      ((num_gcd:num#num->num) ((a:num),(b:num)) = (a:num) \/
       (n:num) = 0) /\
      ~((n:num) = 0)
      ==> (num_gcd:num#num->num) ((a:num),(b:num)) = (a:num) [2]
    by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [DIVIDES_GCD_LEFT; GCD_EXP; EXP_MONO_EQ]),2;
|miz}));;

let DIVIDES_EXP2_EQ = Miz3_inline.prove
 (`!n a b. ~(n = 0) ==> ((a EXP n) divides (b EXP n) <=> a divides b)`,
  ("@binding:Library/prime.ml:587:4:DIVIDES_EXP2_EQ:0", {miz|!(n:num) (a:num) (b:num).
    ~((n:num) = 0)
    ==> (num_divides:num->num->bool) ((a:num) EXP (n:num))
        ((b:num) EXP (n:num)) =
        (num_divides:num->num->bool) (a:num) (b:num) [1] by MESON_TAC [DIVIDES_EXP2_REV; DIVIDES_EXP];
|miz}));;

let DIVIDES_MUL = Miz3_inline.prove
 (`!m n r. m divides r /\ n divides r /\ coprime(m,n) ==> (m * n) divides r`,
  ("@binding:Library/prime.ml:591:4:DIVIDES_MUL:0", {miz|!(m:num) (n:num) (r:num).
    (num_divides:num->num->bool) (m:num) (r:num) /\
    (num_divides:num->num->bool) (n:num) (r:num) /\
    (num_coprime:num#num->bool) ((m:num),(n:num))
    ==> (num_divides:num->num->bool) ((m:num) * (n:num)) (r:num) [1] by NUMBER_TAC;
|miz}));;

let DIVISION_DECOMP = Miz3_inline.prove
 (`!a b c.
        a divides (b * c)
        ==> ?b' c'. a = b' * c' /\ b' divides b /\ c' divides c`,
  ("@binding:Library/prime.ml:595:4:DIVISION_DECOMP:0", {miz|!(a:num) (b:num) (c:num).
    (num_divides:num->num->bool) (a:num) ((b:num) * (c:num))
    ==> (?(b':num) (c':num).
             (a:num) = (b':num) * (c':num) /\
             (num_divides:num->num->bool) (b':num) (b:num) /\
             (num_divides:num->num->bool) (c':num) (c:num)) [1]
proof
  let a b c be num;
  (num_divides:num->num->bool) (a:num) ((b:num) * (c:num))
  ==> (?(b':num) (c':num).
           (a:num) = (b':num) * (c':num) /\
           (num_divides:num->num->bool) (b':num) (b:num) /\
           (num_divides:num->num->bool) (c':num) (c:num)) [2]
  proof
    assume (num_divides:num->num->bool) (a:num) ((b:num) * (c:num)) [3];
    (num_gcd:num#num->num) ((a:num),(b:num)) = 0
    ==> (?(c':num).
             (a:num) =
             (num_gcd:num#num->num) ((a:num),(b:num)) * (c':num) /\
             (num_divides:num->num->bool) (c':num) (c:num)) [4]
    proof
      assume (num_gcd:num#num->num) ((a:num),(b:num)) = 0 [5];
      (a:num) = 0 /\ (b:num) = 0
      ==> (a:num) = 0 * 1 /\ (num_divides:num->num->bool) 1 (c:num) [6]
      proof
        assume (a:num) = 0 /\ (b:num) = 0 [7];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [MULT_CLAUSES; DIVIDES_1]),3,7;
      (a:num) = 0 * 1 /\ (num_divides:num->num->bool) 1 (c:num) [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [GCD_ZERO])),3,5,6;
      ?(c':num).
          (a:num) = 0 * (c':num) /\
          (num_divides:num->num->bool) (c':num) (c:num) [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "1")),3,5,8;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,5,9;
    ~((num_gcd:num#num->num) ((a:num),(b:num)) = 0)
    ==> (?(c':num).
             (a:num) =
             (num_gcd:num#num->num) ((a:num),(b:num)) * (c':num) /\
             (num_divides:num->num->bool) (c':num) (c:num)) [10]
    proof
      assume ~((num_gcd:num#num->num) ((a:num),(b:num)) = 0) [11];
      (num_divides:num->num->bool) (a:num) ((b:num) * (c:num))
      ==> ~((num_gcd:num#num->num) ((a:num),(b:num)) = 0)
      ==> (!(a':num).
               (?(b':num).
                    (a:num) =
                    (a':num) * (num_gcd:num#num->num) ((a:num),(b:num)) /\
                    (b:num) =
                    (b':num) * (num_gcd:num#num->num) ((a:num),(b:num)) /\
                    (num_coprime:num#num->bool) ((a':num),(b':num)))
               ==> (a:num) =
                   (num_gcd:num#num->num) ((a:num),(b:num)) * (a':num) /\
                   (num_divides:num->num->bool) (a':num) (c:num)) [12]
        by CONV_TAC NUMBER_RULE;
      !(a':num).
          (?(b':num).
               (a:num) =
               (a':num) * (num_gcd:num#num->num) ((a:num),(b:num)) /\
               (b:num) =
               (b':num) * (num_gcd:num#num->num) ((a:num),(b:num)) /\
               (num_coprime:num#num->bool) ((a':num),(b':num)))
          ==> (a:num) =
              (num_gcd:num#num->num) ((a:num),(b:num)) * (a':num) /\
              (num_divides:num->num->bool) (a':num) (c:num) [13]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),3,11,12;
      (?(a':num) (b':num).
           (a:num) =
           (a':num) * (num_gcd:num#num->num) ((a:num),(b:num)) /\
           (b:num) =
           (b':num) * (num_gcd:num#num->num) ((a:num),(b:num)) /\
           (num_coprime:num#num->bool) ((a':num),(b':num)))
      ==> (?(c':num).
               (a:num) =
               (num_gcd:num#num->num) ((a:num),(b:num)) * (c':num) /\
               (num_divides:num->num->bool) (c':num) (c:num)) [14]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),3,11,13;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPECL [parse_term "a:num"; parse_term "b:num"] GCD_COPRIME_EXISTS)),3,11,14;
    ?(c':num).
        (a:num) = (num_gcd:num#num->num) ((a:num),(b:num)) * (c':num) /\
        (num_divides:num->num->bool) (c':num) (c:num) [15]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "gcd(a,b) = 0")),3,4,10;
    ?(c':num).
        (a:num) = (num_gcd:num#num->num) ((a:num),(b:num)) * (c':num) /\
        (num_divides:num->num->bool)
        ((num_gcd:num#num->num) ((a:num),(b:num)))
        (b:num) /\
        (num_divides:num->num->bool) (c':num) (c:num) [16]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GCD]),3,15;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "gcd(a,b)")),3,16;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Primes.                                                                   *)
(* ------------------------------------------------------------------------- *)

let PRIME_0 = Miz3_inline.prove
 (`~prime(0)`,
  ("@binding:Library/prime.ml:612:4:PRIME_0:0", {miz|~(prime:num->bool) 0 [1]
proof
  ((num_divides:num->num->bool) 2 0 ==> 2 = 1 \/ 2 = 0) ==> (F:bool) [2]
    by REWRITE_TAC [DIVIDES_0; ARITH];
  ~(~(0 = 1) /\
    (!(x:num).
         (num_divides:num->num->bool) (x:num) 0
         ==> (x:num) = 1 \/ (x:num) = 0)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) ((o) MP_TAC (SPEC (parse_term "2"))) CONJUNCT2)),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [prime]),3;
|miz}));;

let PRIME_1 = Miz3_inline.prove
 (`~prime(1)`,
  ("@binding:Library/prime.ml:618:4:PRIME_1:0", {miz|~(prime:num->bool) 1 [1] by REWRITE_TAC [prime];
|miz}));;

let PRIME_ALT = Miz3_inline.prove
 (`!p. prime p <=>
       ~(p = 0) /\ ~(p = 1) /\ !n. 1 < n /\ n < p ==> ~(n divides p)`,
  ("@binding:Library/prime.ml:622:4:PRIME_ALT:0", {miz|!(p:num).
    (prime:num->bool) (p:num) =
    (~((p:num) = 0) /\
     ~((p:num) = 1) /\
     (!(n:num).
          1 < (n:num) /\ (n:num) < (p:num)
          ==> ~(num_divides:num->num->bool) (n:num) (p:num))) [1]
proof
  let p be num;
  (p:num) = 0
  ==> (prime:num->bool) (p:num) =
      (~((p:num) = 0) /\
       ~((p:num) = 1) /\
       (!(n:num).
            1 < (n:num) /\ (n:num) < (p:num)
            ==> ~(num_divides:num->num->bool) (n:num) (p:num))) [2]
  proof
    assume (p:num) = 0 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [PRIME_0]),3;
  ~((p:num) = 0)
  ==> (prime:num->bool) (p:num) =
      (~((p:num) = 0) /\
       ~((p:num) = 1) /\
       (!(n:num).
            1 < (n:num) /\ (n:num) < (p:num)
            ==> ~(num_divides:num->num->bool) (n:num) (p:num))) [4]
  proof
    assume ~((p:num) = 0) [5];
    (~((p:num) = 1) /\
     (!(x:num).
          (num_divides:num->num->bool) (x:num) (p:num)
          ==> (x:num) = 1 \/ (x:num) = (p:num))) =
    (~((p:num) = 1) /\
     (!(n:num).
          (1 <= (n:num) /\ ~(1 = (n:num))) /\
          (n:num) <= (p:num) /\
          ~((n:num) = (p:num))
          ==> ~(num_divides:num->num->bool) (n:num) (p:num))) [6]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [DIVIDES_LE_STRONG; DIVIDES_0; LE_1]),5;
    (prime:num->bool) (p:num) =
    (~((p:num) = 1) /\
     (!(n:num).
          1 < (n:num) /\ (n:num) < (p:num)
          ==> ~(num_divides:num->num->bool) (n:num) (p:num))) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [prime; LT_LE]),5,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [PRIME_0]),5,7;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "p = 0")),2,4;
|miz}));;

let PRIME_2 = Miz3_inline.prove
 (`prime(2)`,
  ("@binding:Library/prime.ml:629:4:PRIME_2:0", {miz|(prime:num->bool) 2 [1]
proof
  ~(2 = 0) /\
  ~(2 = 1) /\
  (!(n:num).
       1 < (n:num) /\ (n:num) < 2
       ==> ~(num_divides:num->num->bool) (n:num) 2) [2] by ARITH_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [PRIME_ALT]),2;
|miz}));;

let PRIME_COPRIME_STRONG = Miz3_inline.prove
 (`!n p. prime(p) ==> p divides n \/ coprime(p,n)`,
  ("@binding:Library/prime.ml:633:4:PRIME_COPRIME_STRONG:0", {miz|!(n:num) (p:num).
    (prime:num->bool) (p:num)
    ==> (num_divides:num->num->bool) (p:num) (n:num) \/
        (num_coprime:num#num->bool) ((p:num),(n:num)) [1]
proof
  !(n:num) (p:num).
      ~((p:num) = 1) /\
      (!(x:num).
           (num_divides:num->num->bool) (x:num) (p:num)
           ==> (x:num) = 1 \/ (x:num) = (p:num))
      ==> (num_divides:num->num->bool) (p:num) (n:num) \/
          (!(d:num).
               (num_divides:num->num->bool) (d:num) (p:num) /\
               (num_divides:num->num->bool) (d:num) (n:num)
               ==> (d:num) = 1) [2] by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [prime; coprime]),2;
|miz}));;

let PRIME_COPRIME = Miz3_inline.prove
 (`!n p. prime(p) ==> n = 1 \/ p divides n \/ coprime(p,n)`,
  ("@binding:Library/prime.ml:637:4:PRIME_COPRIME:0", {miz|!(n:num) (p:num).
    (prime:num->bool) (p:num)
    ==> (n:num) = 1 \/
        (num_divides:num->num->bool) (p:num) (n:num) \/
        (num_coprime:num#num->bool) ((p:num),(n:num)) [1] by MESON_TAC [PRIME_COPRIME_STRONG];
|miz}));;

let PRIME_COPRIME_EQ = Miz3_inline.prove
 (`!p n. prime p ==> (coprime(p,n) <=> ~(p divides n))`,
  ("@binding:Library/prime.ml:641:4:PRIME_COPRIME_EQ:0", {miz|!(p:num) (n:num).
    (prime:num->bool) (p:num)
    ==> (num_coprime:num#num->bool) ((p:num),(n:num)) =
        ~(num_divides:num->num->bool) (p:num) (n:num) [1] by SIMP_TAC [PRIME_COPRIME_EQ_NONDIVISIBLE];
|miz}));;

let COPRIME_PRIME = Miz3_inline.prove
 (`!p a b. coprime(a,b) ==> ~(prime(p) /\ p divides a /\ p divides b)`,
  ("@binding:Library/prime.ml:645:4:COPRIME_PRIME:0", {miz|!(p:num) (a:num) (b:num).
    (num_coprime:num#num->bool) ((a:num),(b:num))
    ==> ~((prime:num->bool) (p:num) /\
          (num_divides:num->num->bool) (p:num) (a:num) /\
          (num_divides:num->num->bool) (p:num) (b:num)) [1] by MESON_TAC [coprime; PRIME_1];
|miz}));;

let PRIME_DIVPROD = Miz3_inline.prove
 (`!p a b. prime(p) /\ p divides (a * b) ==> p divides a \/ p divides b`,
  ("@binding:Library/prime.ml:649:4:PRIME_DIVPROD:0", {miz|!(p:num) (a:num) (b:num).
    (prime:num->bool) (p:num) /\
    (num_divides:num->num->bool) (p:num) ((a:num) * (b:num))
    ==> (num_divides:num->num->bool) (p:num) (a:num) \/
        (num_divides:num->num->bool) (p:num) (b:num) [1] by MESON_TAC [PRIME_COPRIME_STRONG; COPRIME_DIVPROD];
|miz}));;

let PRIME_DIVPROD_EQ = Miz3_inline.prove
 (`!p a b. prime(p) ==> (p divides (a * b) <=> p divides a \/ p divides b)`,
  ("@binding:Library/prime.ml:653:4:PRIME_DIVPROD_EQ:0", {miz|!(p:num) (a:num) (b:num).
    (prime:num->bool) (p:num)
    ==> (num_divides:num->num->bool) (p:num) ((a:num) * (b:num)) =
        ((num_divides:num->num->bool) (p:num) (a:num) \/
         (num_divides:num->num->bool) (p:num) (b:num)) [1] by MESON_TAC [PRIME_DIVPROD; DIVIDES_LMUL; DIVIDES_RMUL];
|miz}));;

let PRIME_INT_DIVPROD_EQ = Miz3_inline.prove
 (`!p a b:int.
        prime p ==> (&p divides a * b <=> &p divides a \/ &p divides b)`,
  ("@binding:Library/prime.ml:657:4:PRIME_INT_DIVPROD_EQ:0", {miz|!(p:num) (a:int) (b:int).
    (prime:num->bool) (p:num)
    ==> (int_divides:int->int->bool) ((int_of_num:num->int)(p:num))
        ((int_mul:int->int->int) (a:int) (b:int)) =
        ((int_divides:int->int->bool) ((int_of_num:num->int)(p:num))
         (a:int) \/
         (int_divides:int->int->bool) ((int_of_num:num->int)(p:num))
         (b:int)) [1]
proof
  !(p:num) (n:num) (n':num).
      (prime:num->bool) (p:num)
      ==> (int_divides:int->int->bool) ((int_of_num:num->int)(p:num))
          ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
          ((int_of_num:num->int)(n':num))) =
          ((int_divides:int->int->bool) ((int_of_num:num->int)(p:num))
           ((int_of_num:num->int)(n:num)) \/
           (int_divides:int->int->bool) ((int_of_num:num->int)(p:num))
           ((int_of_num:num->int)(n':num))) [2]
    by REWRITE_TAC [GSYM num_divides; PRIME_DIVPROD_EQ; INT_OF_NUM_CLAUSES];
  !(p:num).
      (!(n:num).
           (!(n':num).
                (prime:num->bool) (p:num)
                ==> (int_divides:int->int->bool)
                    ((int_of_num:num->int)(p:num))
                    ((int_mul:int->int->int)
                     ((int_of_num:num->int)(n:num))
                    ((int_of_num:num->int)(n':num))) =
                    ((int_divides:int->int->bool)
                     ((int_of_num:num->int)(p:num))
                     ((int_of_num:num->int)(n:num)) \/
                     (int_divides:int->int->bool)
                     ((int_of_num:num->int)(p:num))
                     ((int_of_num:num->int)(n':num)))) /\
           (!(n':num).
                (prime:num->bool) (p:num)
                ==> (int_divides:int->int->bool)
                    ((int_of_num:num->int)(p:num))
                    ((int_neg:int->int)
                    ((int_mul:int->int->int)
                     ((int_of_num:num->int)(n:num))
                    ((int_of_num:num->int)(n':num)))) =
                    ((int_divides:int->int->bool)
                     ((int_of_num:num->int)(p:num))
                     ((int_of_num:num->int)(n:num)) \/
                     (int_divides:int->int->bool)
                     ((int_of_num:num->int)(p:num))
                     ((int_neg:int->int)
                     ((int_of_num:num->int)(n':num)))))) /\
      (!(n:num).
           (!(n':num).
                (prime:num->bool) (p:num)
                ==> (int_divides:int->int->bool)
                    ((int_of_num:num->int)(p:num))
                    ((int_neg:int->int)
                    ((int_mul:int->int->int)
                     ((int_of_num:num->int)(n:num))
                    ((int_of_num:num->int)(n':num)))) =
                    ((int_divides:int->int->bool)
                     ((int_of_num:num->int)(p:num))
                     ((int_neg:int->int)
                     ((int_of_num:num->int)(n:num))) \/
                     (int_divides:int->int->bool)
                     ((int_of_num:num->int)(p:num))
                     ((int_of_num:num->int)(n':num)))) /\
           (!(n':num).
                (prime:num->bool) (p:num)
                ==> (int_divides:int->int->bool)
                    ((int_of_num:num->int)(p:num))
                    ((int_mul:int->int->int)
                     ((int_of_num:num->int)(n:num))
                    ((int_of_num:num->int)(n':num))) =
                    ((int_divides:int->int->bool)
                     ((int_of_num:num->int)(p:num))
                     ((int_neg:int->int)
                     ((int_of_num:num->int)(n:num))) \/
                     (int_divides:int->int->bool)
                     ((int_of_num:num->int)(p:num))
                     ((int_neg:int->int)
                     ((int_of_num:num->int)(n':num)))))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INTEGER_RULE (parse_term "(a:int) divides --b <=> a divides b")]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_INT_CASES; INT_MUL_LNEG; INT_MUL_RNEG; INT_NEG_NEG]),3;
|miz}));;

let PRIME_GE_2 = Miz3_inline.prove
 (`!p. prime(p) ==> 2 <= p`,
  ("@binding:Library/prime.ml:664:4:PRIME_GE_2:0", {miz|!(p:num). (prime:num->bool) (p:num) ==> 2 <= (p:num) [1]
proof
  !(p:num).
      (prime:num->bool) (p:num) ==> ~((p:num) = 0) /\ ~((p:num) = 1) [2]
    by MESON_TAC [PRIME_0; PRIME_1];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ARITH_RULE (parse_term "2 <= p <=> ~(p = 0) /\\ ~(p = 1)")]),2;
|miz}));;

let PRIME_FACTOR = Miz3_inline.prove
 (`!n. ~(n = 1) ==> ?p. prime(p) /\ p divides n`,
  ("@binding:Library/prime.ml:669:4:PRIME_FACTOR:0", {miz|!(n:num).
    ~((n:num) = 1)
    ==> (?(p:num).
             (prime:num->bool) (p:num) /\
             (num_divides:num->num->bool) (p:num) (n:num)) [1]
proof
  !(n:num).
      (!(m:num).
           (m:num) < (n:num)
           ==> ~((m:num) = 1)
           ==> (?(p:num).
                    (prime:num->bool) (p:num) /\
                    (num_divides:num->num->bool) (p:num) (m:num)))
      ==> ~((n:num) = 1)
      ==> (?(p:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n:num)) [2]
  proof
    let n be num;
    ~((n:num) = 1)
    ==> (!(m:num).
             (m:num) < (n:num)
             ==> ~((m:num) = 1)
             ==> (?(p:num).
                      (prime:num->bool) (p:num) /\
                      (num_divides:num->num->bool) (p:num) (m:num)))
    ==> (?(p:num).
             (prime:num->bool) (p:num) /\
             (num_divides:num->num->bool) (p:num) (n:num)) [3]
    proof
      assume ~((n:num) = 1) [4];
      assume !(m:num).
                 (m:num) < (n:num)
                 ==> ~((m:num) = 1)
                 ==> (?(p:num).
                          (prime:num->bool) (p:num) /\
                          (num_divides:num->num->bool) (p:num) (m:num)) [5];
      (prime:num->bool) (n:num)
      ==> (?(p:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n:num)) [6]
      proof
        assume (prime:num->bool) (n:num) [7];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [DIVIDES_REFL]),5,4,7;
      ~(prime:num->bool) (n:num)
      ==> (?(p:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n:num)) [8]
      proof
        assume ~(prime:num->bool) (n:num) [9];
        (n:num) = 0
        ==> (?(p:num).
                 (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) (p:num) (n:num)) [10]
        proof
          assume (n:num) = 0 [11];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [PRIME_2; DIVIDES_0]),5,4,11;
        !(n':num).
            (num_divides:num->num->bool) (n':num) (n:num)
            ==> (n':num) < (n:num)
            ==> 1 < (n':num)
            ==> (?(p:num).
                     (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n:num)) [12]
        proof
          let n' be num;
          assume (num_divides:num->num->bool) (n':num) (n:num) [13];
          assume (n':num) < (n:num) [14];
          assume 1 < (n':num) [15];
          ?(p:num).
              (prime:num->bool) (p:num) /\
              (num_divides:num->num->bool) (p:num) (n:num) [16]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [DIVIDES_TRANS; LT_REFL]),5,4,15,14,13;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC),5,4,15,14,13,16;
        (n:num) = 0 \/
        (?(n':num).
             (1 < (n':num) /\ (n':num) < (n:num)) /\
             (num_divides:num->num->bool) (n':num) (n:num))
        ==> (?(p:num).
                 (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) (p:num) (n:num)) [17]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (STRIP_TAC),5,4,10,12;
        ~(~((n:num) = 0) /\
          ~((n:num) = 1) /\
          (!(n':num).
               1 < (n':num) /\ (n':num) < (n:num)
               ==> ~(num_divides:num->num->bool) (n':num) (n:num)))
        ==> (?(p:num).
                 (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) (p:num) (n:num)) [18]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [DE_MORGAN_THM; NOT_FORALL_THM; NOT_IMP]),5,4,17;
        ?(p:num).
            (prime:num->bool) (p:num) /\
            (num_divides:num->num->bool) (p:num) (n:num) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [PRIME_ALT]))),5,4,9,18;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),5,4,9,19;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "prime(n)")),5,4,6,8;
  qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC num_WF),2;
|miz}));;

let PRIME = Miz3_inline.prove
 (`!p. prime p <=>
       ~(p = 0) /\ ~(p = 1) /\ !m. 0 < m /\ m < p ==> coprime(p,m)`,
  ("@binding:Library/prime.ml:679:4:PRIME:0", {miz|!(p:num).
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
           (num_divides:num->num->bool) (p:num) (n:num) \/
           (num_coprime:num#num->bool) ((p:num),(n:num)))
      ==> (!(m:num).
               0 < (m:num) /\ (m:num) < (p:num)
               ==> (num_coprime:num#num->bool) ((p:num),(m:num))) [10]
      proof
        assume !(n:num).
                   (num_divides:num->num->bool) (p:num) (n:num) \/
                   (num_coprime:num#num->bool) ((p:num),(n:num)) [11];
        !(n:num).
            0 < (n:num) /\ (n:num) < (p:num)
            ==> (num_coprime:num#num->bool) ((p:num),(n:num)) [12]
        proof
          let n be num;
          (n:num) < (p:num)
          ==> 0 < (n:num)
          ==> (num_coprime:num#num->bool) ((p:num),(n:num)) [13]
          proof
            assume (n:num) < (p:num) [14];
            assume 0 < (n:num) [15];
            (num_divides:num->num->bool) (p:num) (n:num)
            ==> (num_coprime:num#num->bool) ((p:num),(n:num)) [16]
            proof
              assume (num_divides:num->num->bool) (p:num) (n:num) [17];
              1 <= (p:num) /\ (p:num) <= (n:num) \/ (n:num) = 0
              ==> (num_coprime:num#num->bool) ((p:num),(n:num)) [18]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_ARITH_TAC),5,9,15,14;
              (num_coprime:num#num->bool) ((p:num),(n:num)) [19]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (MATCH_MP DIVIDES_LE_STRONG))),5,9,15,14,17,18;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,9,15,14,17,19;
            (num_coprime:num#num->bool) ((p:num),(n:num))
            ==> (num_coprime:num#num->bool) ((p:num),(n:num)) [20]
            proof
              assume (num_coprime:num#num->bool) ((p:num),(n:num)) [21];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,9,15,14,21;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (FIRST_X_ASSUM ((o) DISJ_CASES_TAC (SPEC (parse_term "n:num")))),5,9,11,15,14,16,20;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),5,9,11,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "n:num")),5,9,11,12;
      (!(m:num).
           0 < (m:num) /\ (m:num) < (p:num)
           ==> (num_coprime:num#num->bool) ((p:num),(m:num)))
      ==> (!(n:num).
               (num_divides:num->num->bool) (p:num) (n:num) \/
               (num_coprime:num#num->bool) ((p:num),(n:num))) [22]
      proof
        assume !(m:num).
                   0 < (m:num) /\ (m:num) < (p:num)
                   ==> (num_coprime:num#num->bool) ((p:num),(m:num)) [23];
        !(n:num).
            (num_divides:num->num->bool) (p:num) (n:num) \/
            (num_coprime:num#num->bool) ((p:num),(n:num)) [24]
        proof
          let n be num;
          (0 < (n:num) MOD (p:num)
           ==> (num_coprime:num#num->bool) ((p:num),(n:num)))
          ==> (n:num) MOD (p:num) = 0 \/
              (num_coprime:num#num->bool) ((p:num),(n:num)) [25]
            by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [LE_1]),5,9;
          (0 < (n:num) MOD (p:num) /\ (n:num) MOD (p:num) < (p:num)
           ==> (num_coprime:num#num->bool)
               ((p:num),(n:num) MOD (p:num)))
          ==> (num_divides:num->num->bool) (p:num) (n:num) \/
              (num_coprime:num#num->bool) ((p:num),(n:num)) [26]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [MOD_LT_EQ; COPRIME_RMOD; DIVIDES_MOD]),5,9,25;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "n MOD p")))),5,9,23,26;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "n:num")),5,9,23,24;
      (!(n:num).
           (num_divides:num->num->bool) (p:num) (n:num) \/
           (num_coprime:num#num->bool) ((p:num),(n:num))) =
      (!(m:num).
           0 < (m:num) /\ (m:num) < (p:num)
           ==> (num_coprime:num#num->bool) ((p:num),(m:num))) [27]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (EQ_TAC),5,9,10,22;
      (prime:num->bool) (p:num) =
      (!(n:num).
           (num_divides:num->num->bool) (p:num) (n:num) \/
           (num_coprime:num#num->bool) ((p:num),(n:num)))
      ==> (prime:num->bool) (p:num) =
          (!(m:num).
               0 < (m:num) /\ (m:num) < (p:num)
               ==> (num_coprime:num#num->bool) ((p:num),(m:num))) [28]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN SUBST1_TAC),5,9,27;
      ((p:num) = 1 \/ (prime:num->bool) (p:num)) =
      (!(n:num).
           (num_divides:num->num->bool) (p:num) (n:num) \/
           (num_coprime:num#num->bool) ((p:num),(n:num)))
      ==> (prime:num->bool) (p:num) =
          (!(m:num).
               0 < (m:num) /\ (m:num) < (p:num)
               ==> (num_coprime:num#num->bool) ((p:num),(m:num))) [29]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),5,9,28;
      (prime:num->bool) (p:num) =
      (!(m:num).
           0 < (m:num) /\ (m:num) < (p:num)
           ==> (num_coprime:num#num->bool) ((p:num),(m:num))) [30]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPEC (parse_term "p:num") ONE_OR_PRIME_DIVIDES_OR_COPRIME)),5,9,29;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [PRIME_1]),5,9,30;
    (prime:num->bool) (p:num) =
    (~((p:num) = 1) /\
     (!(m:num).
          0 < (m:num) /\ (m:num) < (p:num)
          ==> (num_coprime:num#num->bool) ((p:num),(m:num)))) [31]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "p = 1")),5,6,8;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [PRIME_0]),5,31;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "p = 0")),2,4;
|miz}));;

let PRIME_PRIME_FACTOR = Miz3_inline.prove
 (`!n. prime n <=> ~(n = 1) /\ !p. prime p /\ p divides n ==> p = n`,
  ("@binding:Library/prime.ml:694:4:PRIME_PRIME_FACTOR:0", {miz|!(n:num).
    (prime:num->bool) (n:num) =
    (~((n:num) = 1) /\
     (!(p:num).
          (prime:num->bool) (p:num) /\
          (num_divides:num->num->bool) (p:num) (n:num)
          ==> (p:num) = (n:num))) [1]
proof
  let n be num;
  (n:num) = 1
  ==> (~((n:num) = 1) /\
       (!(x:num).
            (num_divides:num->num->bool) (x:num) (n:num)
            ==> (x:num) = 1 \/ (x:num) = (n:num))) =
      (~((n:num) = 1) /\
       (!(p:num).
            (prime:num->bool) (p:num) /\
            (num_divides:num->num->bool) (p:num) (n:num)
            ==> (p:num) = (n:num))) [2]
  proof
    assume (n:num) = 1 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
  ~((n:num) = 1)
  ==> (~((n:num) = 1) /\
       (!(x:num).
            (num_divides:num->num->bool) (x:num) (n:num)
            ==> (x:num) = 1 \/ (x:num) = (n:num))) =
      (~((n:num) = 1) /\
       (!(p:num).
            (prime:num->bool) (p:num) /\
            (num_divides:num->num->bool) (p:num) (n:num)
            ==> (p:num) = (n:num))) [4]
  proof
    assume ~((n:num) = 1) [5];
    (!(x:num).
         (num_divides:num->num->bool) (x:num) (n:num)
         ==> (x:num) = 1 \/ (x:num) = (n:num))
    ==> (!(p:num).
             (prime:num->bool) (p:num) /\
             (num_divides:num->num->bool) (p:num) (n:num)
             ==> (p:num) = (n:num)) [6]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC [PRIME_1]),5;
    (!(p:num).
         (prime:num->bool) (p:num) /\
         (num_divides:num->num->bool) (p:num) (n:num)
         ==> (p:num) = (n:num))
    ==> (!(x:num).
             (num_divides:num->num->bool) (x:num) (n:num)
             ==> (x:num) = 1 \/ (x:num) = (n:num)) [7]
    proof
      assume !(p:num).
                 (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) (p:num) (n:num)
                 ==> (p:num) = (n:num) [8];
      !(d:num).
          (num_divides:num->num->bool) (d:num) (n:num)
          ==> (d:num) = 1 \/ (d:num) = (n:num) [9]
      proof
        let d be num;
        (d:num) = 1
        ==> (num_divides:num->num->bool) (d:num) (n:num)
        ==> (d:num) = 1 \/ (d:num) = (n:num) [10]
        proof
          assume (d:num) = 1 [11];
        qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),5,8,11;
        ~((d:num) = 1)
        ==> (num_divides:num->num->bool) (d:num) (n:num)
        ==> (d:num) = 1 \/ (d:num) = (n:num) [12]
        proof
          assume ~((d:num) = 1) [13];
          (num_divides:num->num->bool) (d:num) (n:num)
          ==> (d:num) = (n:num) [14]
          proof
            assume (num_divides:num->num->bool) (d:num) (n:num) [15];
            !(p:num).
                (num_divides:num->num->bool) (p:num) (d:num)
                ==> (prime:num->bool) (p:num)
                ==> (d:num) = (n:num) [16]
            proof
              let p be num;
              assume (num_divides:num->num->bool) (p:num) (d:num) [17];
              assume (prime:num->bool) (p:num) [18];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIVIDES_TRANS; DIVIDES_ANTISYM]),5,8,13,15,18,17;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "p:num") STRIP_ASSUME_TAC)
     (MATCH_MP PRIME_FACTOR))),5,8,13,15,16;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),5,8,13,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "d = 1")),5,8,10,12;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "d:num")),5,8,9;
    (!(x:num).
         (num_divides:num->num->bool) (x:num) (n:num)
         ==> (x:num) = 1 \/ (x:num) = (n:num)) =
    (!(p:num).
         (prime:num->bool) (p:num) /\
         (num_divides:num->num->bool) (p:num) (n:num)
         ==> (p:num) = (n:num)) [19]
      by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),5,6,7;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),5,19;
  (~((n:num) = 1) /\
   (!(x:num).
        (num_divides:num->num->bool) (x:num) (n:num)
        ==> (x:num) = 1 \/ (x:num) = (n:num))) =
  (~((n:num) = 1) /\
   (!(p:num).
        (prime:num->bool) (p:num) /\
        (num_divides:num->num->bool) (p:num) (n:num)
        ==> (p:num) = (n:num))) [20]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 1")),2,4;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [prime]),20;
|miz}));;

let PRIME_FACTOR_LT = Miz3_inline.prove
 (`!n m p. prime(p) /\ ~(n = 0) /\ n = p * m ==> m < n`,
  ("@binding:Library/prime.ml:705:4:PRIME_FACTOR_LT:0", {miz|!(n:num) (m:num) (p:num).
    (prime:num->bool) (p:num) /\
    ~((n:num) = 0) /\
    (n:num) = (p:num) * (m:num)
    ==> (m:num) < (n:num) [1]
proof
  !(p:num) (m:num) (n:num).
      (n:num) = (p:num) * (m:num)
      ==> ~((n:num) = 0)
      ==> (prime:num->bool) (p:num)
      ==> (m:num) < (n:num) [2]
  proof
    let p m n be num;
    assume (n:num) = (p:num) * (m:num) [3];
    assume ~((n:num) = 0) [4];
    assume (prime:num->bool) (p:num) [5];
    ~((p:num) * (m:num) = 0) ==> (m:num) < (p:num) * (m:num) [6]
    proof
      assume ~((p:num) * (m:num) = 0) [7];
      ~((p:num) = 0) /\ ~((m:num) = 0) ==> (m:num) < (p:num) * (m:num) [8]
      proof
        assume ~((p:num) = 0) /\ ~((m:num) = 0) [9];
        2 <= (p:num) ==> 1 < (p:num) [10]
          by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),9;
        1 < (p:num) [11]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (MATCH_MP PRIME_GE_2))),5,9,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [LT_MULT_RCANCEL; ARITH_RULE (parse_term "m < p * m <=> 1 * m < p * m")]),5,9,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [MULT_EQ_0; DE_MORGAN_THM])),5,7,8;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM SUBST_ALL_TAC),5,4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let COPRIME_PRIME_EQ = Miz3_inline.prove
 (`!a b. coprime(a,b) <=> !p. ~(prime(p) /\ p divides a /\ p divides b)`,
  ("@binding:Library/prime.ml:712:4:COPRIME_PRIME_EQ:0", {miz|!(a:num) (b:num).
    (num_coprime:num#num->bool) ((a:num),(b:num)) =
    (!(p:num).
         ~((prime:num->bool) (p:num) /\
           (num_divides:num->num->bool) (p:num) (a:num) /\
           (num_divides:num->num->bool) (p:num) (b:num))) [1]
proof
  let a b be num;
  (num_coprime:num#num->bool) ((a:num),(b:num))
  ==> (!(p:num).
           ~((prime:num->bool) (p:num) /\
             (num_divides:num->num->bool) (p:num) (a:num) /\
             (num_divides:num->num->bool) (p:num) (b:num))) [2]
    by DISCH_THEN (fun th -> REWRITE_TAC [MATCH_MP COPRIME_PRIME th]);
  !(d:num).
      ~((d:num) = 1)
      ==> (num_divides:num->num->bool) (d:num) (b:num)
      ==> (num_divides:num->num->bool) (d:num) (a:num)
      ==> (?(p:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (a:num) /\
               (num_divides:num->num->bool) (p:num) (b:num)) [3]
  proof
    let d be num;
    assume ~((d:num) = 1) [4];
    assume (num_divides:num->num->bool) (d:num) (b:num) [5];
    assume (num_divides:num->num->bool) (d:num) (a:num) [6];
    !(p:num).
        (prime:num->bool) (p:num) /\
        (num_divides:num->num->bool) (p:num) (d:num)
        ==> (?(p:num).
                 (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) (p:num) (a:num) /\
                 (num_divides:num->num->bool) (p:num) (b:num)) [7]
    proof
      let p be num;
      assume (prime:num->bool) (p:num) /\
             (num_divides:num->num->bool) (p:num) (d:num) [8];
      (num_divides:num->num->bool) (p:num) (d:num) /\
      (num_divides:num->num->bool) (d:num) (a:num) [9]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,8;
      ?(b:num).
          (num_divides:num->num->bool) (p:num) (b:num) /\
          (num_divides:num->num->bool) (b:num) (a:num) [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "d:num")),6,5,4,8,9;
      (num_divides:num->num->bool) (p:num) (a:num) [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_TRANS),6,5,4,8,10;
      (num_divides:num->num->bool) (p:num) (d:num) /\
      (num_divides:num->num->bool) (d:num) (b:num) [12]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,8;
      ?(b':num).
          (num_divides:num->num->bool) (p:num) (b':num) /\
          (num_divides:num->num->bool) (b':num) (b:num) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "d:num")),6,5,4,8,12;
      (num_divides:num->num->bool) (p:num) (b:num) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_TRANS),6,5,4,8,13;
      (num_divides:num->num->bool) (p:num) (a:num) /\
      (num_divides:num->num->bool) (p:num) (b:num) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,8,11,14;
      (prime:num->bool) (p:num) /\
      (num_divides:num->num->bool) (p:num) (a:num) /\
      (num_divides:num->num->bool) (p:num) (b:num) [16]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,8,15;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p:num")),6,5,4,8,16;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) (X_CHOOSE_TAC (parse_term "p:num")) (MATCH_MP PRIME_FACTOR))),6,5,4,7;
  (?(d:num).
       ((num_divides:num->num->bool) (d:num) (a:num) /\
        (num_divides:num->num->bool) (d:num) (b:num)) /\
       ~((d:num) = 1))
  ==> (?(p:num).
           (prime:num->bool) (p:num) /\
           (num_divides:num->num->bool) (p:num) (a:num) /\
           (num_divides:num->num->bool) (p:num) (b:num)) [17]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:num") STRIP_ASSUME_TAC)),3;
  (?(d:num).
       ~((num_divides:num->num->bool) (d:num) (a:num) /\
         (num_divides:num->num->bool) (d:num) (b:num)
         ==> (d:num) = 1))
  ==> (?(p:num).
           ~ ~((prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (a:num) /\
               (num_divides:num->num->bool) (p:num) (b:num))) [18]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_IMP]),17;
  ~(!(d:num).
        (num_divides:num->num->bool) (d:num) (a:num) /\
        (num_divides:num->num->bool) (d:num) (b:num)
        ==> (d:num) = 1)
  ==> ~(!(p:num).
            ~((prime:num->bool) (p:num) /\
              (num_divides:num->num->bool) (p:num) (a:num) /\
              (num_divides:num->num->bool) (p:num) (b:num))) [19]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [NOT_FORALL_THM]),18;
  ~(num_coprime:num#num->bool) ((a:num),(b:num))
  ==> ~(!(p:num).
            ~((prime:num->bool) (p:num) /\
              (num_divides:num->num->bool) (p:num) (a:num) /\
              (num_divides:num->num->bool) (p:num) (b:num))) [20]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [coprime]),19;
  (!(p:num).
       ~((prime:num->bool) (p:num) /\
         (num_divides:num->num->bool) (p:num) (a:num) /\
         (num_divides:num->num->bool) (p:num) (b:num)))
  ==> (num_coprime:num#num->bool) ((a:num),(b:num)) [21]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC CONTRAPOS_CONV),20;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,21;
|miz}));;

let GCD_PRIME_CASES = Miz3_inline.prove
 (`(!p n. prime p ==> gcd(p,n) = if p divides n then p else 1) /\
   (!p n. prime p ==> gcd(n,p) = if p divides n then p else 1)`,
  ("@binding:Library/prime.ml:724:4:GCD_PRIME_CASES:0", {miz|(!(p:num) (n:num).
     (prime:num->bool) (p:num)
     ==> (num_gcd:num#num->num) ((p:num),(n:num)) =
         (if (num_divides:num->num->bool) (p:num) (n:num)
          then (p:num)
          else 1)) /\
(!(p:num) (n:num).
     (prime:num->bool) (p:num)
     ==> (num_gcd:num#num->num) ((n:num),(p:num)) =
         (if (num_divides:num->num->bool) (p:num) (n:num)
          then (p:num)
          else 1)) [1]
proof
  !(n:num) (p:num).
      (prime:num->bool) (p:num)
      ==> (num_gcd:num#num->num) ((p:num),(n:num)) =
          (if (num_divides:num->num->bool) (p:num) (n:num)
           then (p:num)
           else 1) [2]
  proof
    let n p be num;
    (num_divides:num->num->bool) (p:num) (n:num)
    ==> (prime:num->bool) (p:num)
    ==> (num_gcd:num#num->num) ((p:num),(n:num)) = (p:num) [3]
    proof
      assume (num_divides:num->num->bool) (p:num) (n:num) [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [GSYM DIVIDES_GCD_LEFT]),4;
    ~(num_divides:num->num->bool) (p:num) (n:num)
    ==> (prime:num->bool) (p:num)
    ==> (num_gcd:num#num->num) ((p:num),(n:num)) = 1 [5]
    proof
      assume ~(num_divides:num->num->bool) (p:num) (n:num) [6];
      (prime:num->bool) (p:num)
      ==> (num_coprime:num#num->bool) ((p:num),(n:num)) [7]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [PRIME_COPRIME_EQ]),6;
      (prime:num->bool) (p:num)
      ==> (num_gcd:num#num->num) ((p:num),(n:num)) = 1 [8]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM COPRIME_GCD]),6,7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [GSYM DIVIDES_GCD_LEFT]),6,8;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,5;
  !(p:num) (n:num).
      (prime:num->bool) (p:num)
      ==> (num_gcd:num#num->num) ((p:num),(n:num)) =
          (if (num_divides:num->num->bool) (p:num) (n:num)
           then (p:num)
           else 1) [9] by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
  (!(p:num) (n:num).
       (prime:num->bool) (p:num)
       ==> (num_gcd:num#num->num) ((p:num),(n:num)) =
           (if (num_divides:num->num->bool) (p:num) (n:num)
            then (p:num)
            else 1)) /\
  (!(p:num) (n:num).
       (prime:num->bool) (p:num)
       ==> (num_gcd:num#num->num) ((p:num),(n:num)) =
           (if (num_divides:num->num->bool) (p:num) (n:num)
            then (p:num)
            else 1)) [10] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC []),9;
qed
  by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) RAND_CONV ONCE_DEPTH_CONV) [GCD_SYM]),10;
|miz}));;

let GCD_2_CASES = Miz3_inline.prove
 (`(!n. gcd(2,n) = if EVEN n then 2 else 1) /\
   (!n. gcd(n,2) = if EVEN n then 2 else 1)`,
  ("@binding:Library/prime.ml:733:4:GCD_2_CASES:0", {miz|(!(n:num).
     (num_gcd:num#num->num) (2,(n:num)) =
     (if (EVEN:num->bool) (n:num) then 2 else 1)) /\
(!(n:num).
     (num_gcd:num#num->num) ((n:num),2) =
     (if (EVEN:num->bool) (n:num) then 2 else 1)) [1] by SIMP_TAC [GCD_PRIME_CASES; PRIME_2; DIVIDES_2];
|miz}));;

let COPRIME_PRIMEPOW = Miz3_inline.prove
 (`!p k m. prime p /\ ~(k = 0) ==> (coprime(m,p EXP k) <=> ~(p divides m))`,
  ("@binding:Library/prime.ml:738:4:COPRIME_PRIMEPOW:0", {miz|!(p:num) (k:num) (m:num).
    (prime:num->bool) (p:num) /\ ~((k:num) = 0)
    ==> (num_coprime:num#num->bool) ((m:num),(p:num) EXP (k:num)) =
        ~(num_divides:num->num->bool) (p:num) (m:num) [1]
proof
  !(p:num) (k:num) (m:num).
      (prime:num->bool) (p:num) /\ ~((k:num) = 0)
      ==> (num_coprime:num#num->bool) ((p:num),(m:num)) =
          ~(num_divides:num->num->bool) (p:num) (m:num) [2]
    by SIMP_TAC [PRIME_COPRIME_EQ];
  !(p:num) (k:num) (m:num).
      (prime:num->bool) (p:num) /\ ~((k:num) = 0)
      ==> (num_coprime:num#num->bool) ((m:num),(p:num)) =
          ~(num_divides:num->num->bool) (p:num) (m:num) [3]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [COPRIME_SYM]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [COPRIME_REXP]),3;
|miz}));;

let COPRIME_BEZOUT_STRONG = Miz3_inline.prove
 (`!a b. coprime(a,b) /\ ~(b = 1) ==> ?x y. a * x = b * y + 1`,
  ("@binding:Library/prime.ml:743:4:COPRIME_BEZOUT_STRONG:0", {miz|!(a:num) (b:num).
    (num_coprime:num#num->bool) ((a:num),(b:num)) /\ ~((b:num) = 1)
    ==> (?(x:num) (y:num). (a:num) * (x:num) = (b:num) * (y:num) + 1) [1]
proof
  let a b be num;
  ~((b:num) = 1)
  ==> (num_coprime:num#num->bool) ((a:num),(b:num))
  ==> (?(x:num) (y:num). (a:num) * (x:num) = (b:num) * (y:num) + 1) [2]
  proof
    assume ~((b:num) = 1) [3];
    assume (num_coprime:num#num->bool) ((a:num),(b:num)) [4];
    ~((a:num) = 0) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [COPRIME_0; COPRIME_SYM]),4,3;
    ?(x:num) (y:num).
        (a:num) * (x:num) =
        (b:num) * (y:num) + (num_gcd:num#num->num) ((a:num),(b:num)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC BEZOUT_GCD_STRONG),4,3,5;
    (num_gcd:num#num->num) ((a:num),(b:num)) = 1
    ==> (?(x:num) (y:num). (a:num) * (x:num) = (b:num) * (y:num) + 1) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),4,3,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [COPRIME_GCD]))),4,3,7;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

let COPRIME_BEZOUT_ALT = Miz3_inline.prove
 (`!a b. coprime(a,b) /\ ~(a = 0) ==> ?x y. a * x = b * y + 1`,
  ("@binding:Library/prime.ml:750:4:COPRIME_BEZOUT_ALT:0", {miz|!(a:num) (b:num).
    (num_coprime:num#num->bool) ((a:num),(b:num)) /\ ~((a:num) = 0)
    ==> (?(x:num) (y:num). (a:num) * (x:num) = (b:num) * (y:num) + 1) [1]
proof
  let a b be num;
  ~((a:num) = 0)
  ==> (num_coprime:num#num->bool) ((a:num),(b:num))
  ==> (?(x:num) (y:num). (a:num) * (x:num) = (b:num) * (y:num) + 1) [2]
  proof
    assume ~((a:num) = 0) [3];
    assume (num_coprime:num#num->bool) ((a:num),(b:num)) [4];
    ?(x:num) (y:num).
        (a:num) * (x:num) =
        (b:num) * (y:num) + (num_gcd:num#num->num) ((a:num),(b:num)) [5]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC BEZOUT_GCD_STRONG),4,3,3;
    (num_gcd:num#num->num) ((a:num),(b:num)) = 1
    ==> (?(x:num) (y:num). (a:num) * (x:num) = (b:num) * (y:num) + 1) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),4,3,5;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [COPRIME_GCD]))),4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

let BEZOUT_PRIME = Miz3_inline.prove
 (`!a p. prime p /\ ~(p divides a) ==> ?x y. a * x = p * y + 1`,
  ("@binding:Library/prime.ml:757:4:BEZOUT_PRIME:0", {miz|!(a:num) (p:num).
    (prime:num->bool) (p:num) /\
    ~(num_divides:num->num->bool) (p:num) (a:num)
    ==> (?(x:num) (y:num). (a:num) * (x:num) = (p:num) * (y:num) + 1) [1] by MESON_TAC [PRIME_COPRIME_STRONG; COPRIME_SYM; COPRIME_BEZOUT_STRONG; PRIME_1];
|miz}));;

let PRIME_DIVEXP = Miz3_inline.prove
 (`!n p x. prime(p) /\ p divides (x EXP n) ==> p divides x`,
  ("@binding:Library/prime.ml:762:4:PRIME_DIVEXP:0", {miz|!(n:num) (p:num) (x:num).
    (prime:num->bool) (p:num) /\
    (num_divides:num->num->bool) (p:num) ((x:num) EXP (n:num))
    ==> (num_divides:num->num->bool) (p:num) (x:num) [1]
proof
  !(p:num) (x:num).
      (prime:num->bool) (p:num) /\
      (num_divides:num->num->bool) (p:num) ((x:num) EXP 0)
      ==> (num_divides:num->num->bool) (p:num) (x:num) [2]
  proof
    let p x be num;
    (num_divides:num->num->bool) 1 (x:num) [3]
      by REWRITE_TAC [DIVIDES_1];
    (prime:num->bool) (p:num) /\ (p:num) = 1
    ==> (num_divides:num->num->bool) (p:num) (x:num) [4]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) SUBST1_TAC CONJUNCT2)),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXP; DIVIDES_ONE]),4;
  !(n:num).
      (!(p:num) (x:num).
           (prime:num->bool) (p:num) /\
           (num_divides:num->num->bool) (p:num) ((x:num) EXP (n:num))
           ==> (num_divides:num->num->bool) (p:num) (x:num))
      ==> (!(p:num) (x:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num)
               ((x:num) EXP (SUC:num->num) (n:num))
               ==> (num_divides:num->num->bool) (p:num) (x:num)) [5]
  proof
    let n be num;
    assume !(p:num) (x:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num)
               ((x:num) EXP (n:num))
               ==> (num_divides:num->num->bool) (p:num) (x:num) [6];
    !(p:num) (x:num).
        (prime:num->bool) (p:num) /\
        (num_divides:num->num->bool) (p:num)
        ((x:num) EXP (SUC:num->num) (n:num))
        ==> (num_divides:num->num->bool) (p:num) (x:num) [7]
    proof
      let p x be num;
      (prime:num->bool) (p:num)
      ==> (prime:num->bool) (p:num) /\
          (num_divides:num->num->bool) (p:num)
          ((x:num) * (x:num) EXP (n:num))
      ==> (num_divides:num->num->bool) (p:num) (x:num) [8]
      proof
        assume (prime:num->bool) (p:num) [9];
        (num_divides:num->num->bool) (p:num) (x:num)
        ==> (num_divides:num->num->bool) (p:num) (x:num) [10]
        proof
          assume (num_divides:num->num->bool) (p:num) (x:num) [11];
        qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),6,9,11;
        (num_divides:num->num->bool) (p:num) ((x:num) EXP (n:num))
        ==> (num_divides:num->num->bool) (p:num) (x:num) [12]
        proof
          assume (num_divides:num->num->bool) (p:num)
                 ((x:num) EXP (n:num)) [13];
          (prime:num->bool) (p:num) /\
          (num_divides:num->num->bool) (p:num) ((x:num) EXP (n:num)) [14]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),6,9,13;
          (num_divides:num->num->bool) (p:num) (x:num) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),6,9,13,14;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),6,9,13,15;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 2 (DISCH_THEN ((o) DISJ_CASES_TAC (MATCH_MP PRIME_DIVPROD))),6,9,10,12;
      (prime:num->bool) (p:num) /\
      (num_divides:num->num->bool) (p:num)
      ((x:num) * (x:num) EXP (n:num))
      ==> (num_divides:num->num->bool) (p:num) (x:num) [16]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (fun th -> then_ (ASSUME_TAC (CONJUNCT1 th)) (MP_TAC th))),6,8;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXP; DIVIDES_ONE]),6,16;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT GEN_TAC),6,7;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,5;
|miz}));;

let PRIME_DIVEXP_N = Miz3_inline.prove
 (`!n p x. prime(p) /\ p divides (x EXP n) ==> (p EXP n) divides (x EXP n)`,
  ("@binding:Library/prime.ml:771:4:PRIME_DIVEXP_N:0", {miz|!(n:num) (p:num) (x:num).
    (prime:num->bool) (p:num) /\
    (num_divides:num->num->bool) (p:num) ((x:num) EXP (n:num))
    ==> (num_divides:num->num->bool) ((p:num) EXP (n:num))
        ((x:num) EXP (n:num)) [1]
proof
  !(p:num) (x:num) (n:num).
      (prime:num->bool) (p:num) /\
      (num_divides:num->num->bool) (p:num) ((x:num) EXP (n:num))
      ==> (num_divides:num->num->bool) ((p:num) EXP (n:num))
          ((x:num) EXP (n:num)) [2]
  proof
    let p x n be num;
    (num_divides:num->num->bool) (p:num) (x:num)
    ==> (num_divides:num->num->bool) ((p:num) EXP (n:num))
    ((x:num) EXP (n:num)) [3] by MATCH_ACCEPT_TAC DIVIDES_EXP;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP PRIME_DIVEXP))),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let PRIME_DIVEXP_EQ = Miz3_inline.prove
 (`!n p x. prime p ==> (p divides x EXP n <=> p divides x /\ ~(n = 0))`,
  ("@binding:Library/prime.ml:776:4:PRIME_DIVEXP_EQ:0", {miz|!(n:num) (p:num) (x:num).
    (prime:num->bool) (p:num)
    ==> (num_divides:num->num->bool) (p:num) ((x:num) EXP (n:num)) =
        ((num_divides:num->num->bool) (p:num) (x:num) /\
         ~((n:num) = 0)) [1]
proof
  !(p:num) (x:num) (n:num).
      (prime:num->bool) (p:num)
      ==> (num_divides:num->num->bool) (p:num) ((x:num) EXP (n:num)) =
          ((num_divides:num->num->bool) (p:num) (x:num) /\
           ~((n:num) = 0)) [2]
  proof
    let p x n be num;
    assume (prime:num->bool) (p:num) [3];
    (n:num) = 0
    ==> (num_divides:num->num->bool) (p:num) ((x:num) EXP (n:num)) =
        ((num_divides:num->num->bool) (p:num) (x:num) /\
         ~((n:num) = 0)) [4]
    proof
      assume (n:num) = 0 [5];
      ~((p:num) = 1) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [PRIME_DIVEXP; DIVIDES_REXP; PRIME_1]),3,5;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [EXP; DIVIDES_ONE]),3,5,6;
    ~((n:num) = 0)
    ==> (num_divides:num->num->bool) (p:num) ((x:num) EXP (n:num)) =
        ((num_divides:num->num->bool) (p:num) (x:num) /\
         ~((n:num) = 0)) [7]
    proof
      assume ~((n:num) = 0) [8];
      (num_divides:num->num->bool) (p:num) ((x:num) EXP (n:num)) =
      (num_divides:num->num->bool) (p:num) (x:num) [9]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [PRIME_DIVEXP; DIVIDES_REXP; PRIME_1]),3,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [EXP; DIVIDES_ONE]),3,8,9;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n = 0")),3,4,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let COPRIME_SOS = Miz3_inline.prove
 (`!x y. coprime(x,y) ==> coprime(x * y,(x EXP 2) + (y EXP 2))`,
  ("@binding:Library/prime.ml:782:4:COPRIME_SOS:0", {miz|!(x:num) (y:num).
    (num_coprime:num#num->bool) ((x:num),(y:num))
    ==> (num_coprime:num#num->bool)
        ((x:num) * (y:num),(x:num) EXP 2 + (y:num) EXP 2) [1] by NUMBER_TAC;
|miz}));;

let PRIME_IMP_NZ = Miz3_inline.prove
 (`!p. prime(p) ==> ~(p = 0)`,
  ("@binding:Library/prime.ml:786:4:PRIME_IMP_NZ:0", {miz|!(p:num). (prime:num->bool) (p:num) ==> ~((p:num) = 0) [1] by MESON_TAC [PRIME_0];
|miz}));;

let DISTINCT_PRIME_COPRIME = Miz3_inline.prove
 (`!p q. prime p /\ prime q /\ ~(p = q) ==> coprime(p,q)`,
  ("@binding:Library/prime.ml:790:4:DISTINCT_PRIME_COPRIME:0", {miz|!(p:num) (q:num).
    (prime:num->bool) (p:num) /\
    (prime:num->bool) (q:num) /\
    ~((p:num) = (q:num))
    ==> (num_coprime:num#num->bool) ((p:num),(q:num)) [1] by MESON_TAC [prime; coprime; PRIME_1];
|miz}));;

let PRIME_COPRIME_LT = Miz3_inline.prove
 (`!x p. prime p /\ 0 < x /\ x < p ==> coprime(x,p)`,
  ("@binding:Library/prime.ml:794:4:PRIME_COPRIME_LT:0", {miz|!(x:num) (p:num).
    (prime:num->bool) (p:num) /\ 0 < (x:num) /\ (x:num) < (p:num)
    ==> (num_coprime:num#num->bool) ((x:num),(p:num)) [1]
proof
  !(x:num) (p:num).
      (~((p:num) = 1) /\
       (!(x:num).
            (num_divides:num->num->bool) (x:num) (p:num)
            ==> (x:num) = 1 \/ (x:num) = (p:num))) /\
      0 < (x:num) /\
      (x:num) < (p:num)
      ==> (!(d:num).
               (num_divides:num->num->bool) (d:num) (x:num) /\
               (num_divides:num->num->bool) (d:num) (p:num)
               ==> (d:num) = 1) [2]
    by MESON_TAC [LT_REFL; DIVIDES_LE; NOT_LT; PRIME_0];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [coprime; prime]),2;
|miz}));;

let DIVIDES_PRIME_PRIME = Miz3_inline.prove
 (`!p q. prime p /\ prime q  ==> (p divides q <=> p = q)`,
  ("@binding:Library/prime.ml:799:4:DIVIDES_PRIME_PRIME:0", {miz|!(p:num) (q:num).
    (prime:num->bool) (p:num) /\ (prime:num->bool) (q:num)
    ==> (num_divides:num->num->bool) (p:num) (q:num) =
        (p:num) =
        (q:num) [1] by MESON_TAC [DIVIDES_REFL; DISTINCT_PRIME_COPRIME; PRIME_COPRIME_EQ];
|miz}));;

let COPRIME_PRIME_PRIME = Miz3_inline.prove
 (`!p q. prime p /\ prime q ==> (coprime(p,q) <=> ~(p = q))`,
  ("@binding:Library/prime.ml:803:4:COPRIME_PRIME_PRIME:0", {miz|!(p:num) (q:num).
    (prime:num->bool) (p:num) /\ (prime:num->bool) (q:num)
    ==> (num_coprime:num#num->bool) ((p:num),(q:num)) =
        ~((p:num) = (q:num)) [1] by MESON_TAC [PRIME_COPRIME_EQ; DIVIDES_PRIME_PRIME; COPRIME_SYM];
|miz}));;

let DIVIDES_PRIME_EXP_LE = Miz3_inline.prove
 (`!p q m n. prime p /\ prime q
             ==> ((p EXP m) divides (q EXP n) <=> m = 0 \/ p = q /\ m <= n)`,
  ("@binding:Library/prime.ml:807:4:DIVIDES_PRIME_EXP_LE:0", {miz|!(p:num) (q:num) (m:num) (n:num).
    (prime:num->bool) (p:num) /\ (prime:num->bool) (q:num)
    ==> (num_divides:num->num->bool) ((p:num) EXP (m:num))
        ((q:num) EXP (n:num)) =
        ((m:num) = 0 \/ (p:num) = (q:num) /\ (m:num) <= (n:num)) [1]
proof
  let p be num;
  !(q:num) (m:num) (n:num).
      (prime:num->bool) (p:num) /\ (prime:num->bool) (q:num)
      ==> (num_divides:num->num->bool) ((p:num) EXP (m:num))
          ((q:num) EXP (n:num)) =
          ((m:num) = 0 \/ (p:num) = (q:num) /\ (m:num) <= (n:num)) [2]
  proof
    let q be num;
    (prime:num->bool) (p:num) /\ (prime:num->bool) (q:num)
    ==> (num_divides:num->num->bool) ((p:num) EXP 0) ((q:num) EXP 0) =
        (0 = 0 \/ (p:num) = (q:num) /\ 0 <= 0) [3]
      by ASM_SIMP_TAC [EXP; DIVIDES_1; DIVIDES_ONE; MULT_EQ_1; NOT_SUC];
    !(n:num).
        ((prime:num->bool) (p:num) /\ (prime:num->bool) (q:num)
         ==> (num_divides:num->num->bool) ((p:num) EXP 0)
             ((q:num) EXP (n:num)) =
             (0 = 0 \/ (p:num) = (q:num) /\ 0 <= (n:num)))
        ==> (prime:num->bool) (p:num) /\ (prime:num->bool) (q:num)
        ==> (num_divides:num->num->bool) ((p:num) EXP 0)
            ((q:num) EXP (SUC:num->num) (n:num)) =
            (0 = 0 \/ (p:num) = (q:num) /\ 0 <= (SUC:num->num) (n:num)) [4]
    proof
      let n be num;
      assume (prime:num->bool) (p:num) /\ (prime:num->bool) (q:num)
             ==> (num_divides:num->num->bool) ((p:num) EXP 0)
                 ((q:num) EXP (n:num)) =
                 (0 = 0 \/ (p:num) = (q:num) /\ 0 <= (n:num)) [5];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [EXP; DIVIDES_1; DIVIDES_ONE; MULT_EQ_1; NOT_SUC]),5;
    !(m:num).
        (!(n:num).
             (prime:num->bool) (p:num) /\ (prime:num->bool) (q:num)
             ==> (num_divides:num->num->bool) ((p:num) EXP (m:num))
                 ((q:num) EXP (n:num)) =
                 ((m:num) = 0 \/
                  (p:num) = (q:num) /\ (m:num) <= (n:num)))
        ==> (prime:num->bool) (p:num) /\ (prime:num->bool) (q:num)
        ==> (num_divides:num->num->bool)
            ((p:num) EXP (SUC:num->num) (m:num))
            ((q:num) EXP 0) =
            ((SUC:num->num) (m:num) = 0 \/
             (p:num) = (q:num) /\ (SUC:num->num) (m:num) <= 0) [6]
    proof
      let m be num;
      assume !(n:num).
                 (prime:num->bool) (p:num) /\ (prime:num->bool) (q:num)
                 ==> (num_divides:num->num->bool) ((p:num) EXP (m:num))
                     ((q:num) EXP (n:num)) =
                     ((m:num) = 0 \/
                      (p:num) = (q:num) /\ (m:num) <= (n:num)) [7];
      (prime:num->bool) (p:num) /\ (prime:num->bool) (q:num)
      ==> ((p:num) = 1 /\ (p:num) EXP (m:num) = 1) =
          ((p:num) = (q:num) /\ (SUC:num->num) (m:num) <= 0) [8]
        by MIZ3_HOL_CONTEXT [""] (MESON_TAC [PRIME_1; ARITH_RULE (parse_term "~(SUC m <= 0)")]),7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [EXP; DIVIDES_1; DIVIDES_ONE; MULT_EQ_1; NOT_SUC]),7,8;
    !(m:num) (n:num).
        ((prime:num->bool) (p:num) /\ (prime:num->bool) (q:num)
         ==> (num_divides:num->num->bool)
             ((p:num) EXP (SUC:num->num) (m:num))
             ((q:num) EXP (n:num)) =
             ((SUC:num->num) (m:num) = 0 \/
              (p:num) = (q:num) /\ (SUC:num->num) (m:num) <= (n:num)))
        ==> (!(n:num).
                 (prime:num->bool) (p:num) /\ (prime:num->bool) (q:num)
                 ==> (num_divides:num->num->bool) ((p:num) EXP (m:num))
                     ((q:num) EXP (n:num)) =
                     ((m:num) = 0 \/
                      (p:num) = (q:num) /\ (m:num) <= (n:num)))
        ==> (prime:num->bool) (p:num) /\ (prime:num->bool) (q:num)
        ==> (num_divides:num->num->bool)
            ((p:num) EXP (SUC:num->num) (m:num))
            ((q:num) EXP (SUC:num->num) (n:num)) =
            ((SUC:num->num) (m:num) = 0 \/
             (p:num) = (q:num) /\
             (SUC:num->num) (m:num) <= (SUC:num->num) (n:num)) [9]
    proof
      let m n be num;
      assume (prime:num->bool) (p:num) /\ (prime:num->bool) (q:num)
             ==> (num_divides:num->num->bool)
                 ((p:num) EXP (SUC:num->num) (m:num))
                 ((q:num) EXP (n:num)) =
                 ((SUC:num->num) (m:num) = 0 \/
                  (p:num) = (q:num) /\
                  (SUC:num->num) (m:num) <= (n:num)) [10];
      assume !(n:num).
                 (prime:num->bool) (p:num) /\ (prime:num->bool) (q:num)
                 ==> (num_divides:num->num->bool) ((p:num) EXP (m:num))
                     ((q:num) EXP (n:num)) =
                     ((m:num) = 0 \/
                      (p:num) = (q:num) /\ (m:num) <= (n:num)) [11];
      (p:num) = (q:num)
      ==> (prime:num->bool) (p:num) /\ (prime:num->bool) (q:num)
      ==> (num_divides:num->num->bool) ((p:num) * (p:num) EXP (m:num))
          ((q:num) * (q:num) EXP (n:num)) =
          ((p:num) = (q:num) /\
           (SUC:num->num) (m:num) <= (SUC:num->num) (n:num)) [12]
      proof
        assume (p:num) = (q:num) [13];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [DIVIDES_EXP_LE; PRIME_GE_2; GSYM (CONJUNCT2 EXP)]),11,10,13;
      ~((p:num) = (q:num))
      ==> (prime:num->bool) (p:num) /\ (prime:num->bool) (q:num)
      ==> (num_divides:num->num->bool) ((p:num) * (p:num) EXP (m:num))
          ((q:num) * (q:num) EXP (n:num)) =
          ((p:num) = (q:num) /\
           (SUC:num->num) (m:num) <= (SUC:num->num) (n:num)) [14]
      proof
        assume ~((p:num) = (q:num)) [15];
        (prime:num->bool) (p:num) /\ (prime:num->bool) (q:num)
        ==> ~(num_divides:num->num->bool)
             ((p:num) EXP (SUC:num->num) (m:num))
             ((q:num) EXP (SUC:num->num) (n:num)) [16]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [PRIME_DIVEXP; DIVIDES_PRIME_PRIME; EXP; DIVIDES_RMUL2]),11,10,15;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [DIVIDES_EXP_LE; PRIME_GE_2; GSYM (CONJUNCT2 EXP)]),11,10,15,16;
      (prime:num->bool) (p:num) /\ (prime:num->bool) (q:num)
      ==> (num_divides:num->num->bool) ((p:num) * (p:num) EXP (m:num))
          ((q:num) * (q:num) EXP (n:num)) =
          ((p:num) = (q:num) /\
           (SUC:num->num) (m:num) <= (SUC:num->num) (n:num)) [17]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "p:num = q")),11,10,12,14;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [EXP; DIVIDES_1; DIVIDES_ONE; MULT_EQ_1; NOT_SUC]),11,10,17;
  qed by MIZ3_HOL_BRANCHES [] 4 (REPEAT INDUCT_TAC),3,4,6,9;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let EQ_PRIME_EXP = Miz3_inline.prove
 (`!p q m n. prime p /\ prime q
             ==> (p EXP m = q EXP n <=> m = 0 /\ n = 0 \/ p = q /\ m = n)`,
  ("@binding:Library/prime.ml:817:4:EQ_PRIME_EXP:0", {miz|!(p:num) (q:num) (m:num) (n:num).
    (prime:num->bool) (p:num) /\ (prime:num->bool) (q:num)
    ==> ((p:num) EXP (m:num) = (q:num) EXP (n:num)) =
        ((m:num) = 0 /\ (n:num) = 0 \/
         (p:num) = (q:num) /\ (m:num) = (n:num)) [1]
proof
  !(p:num) (q:num) (m:num) (n:num).
      (prime:num->bool) (q:num)
      ==> (prime:num->bool) (p:num)
      ==> ((p:num) EXP (m:num) = (q:num) EXP (n:num)) =
          ((m:num) = 0 /\ (n:num) = 0 \/
           (p:num) = (q:num) /\ (m:num) = (n:num)) [2]
  proof
    let p q m n be num;
    assume (prime:num->bool) (q:num) [3];
    assume (prime:num->bool) (p:num) [4];
    (((m:num) = 0 \/ (p:num) = (q:num) /\ (m:num) <= (n:num)) /\
     ((n:num) = 0 \/ (q:num) = (p:num) /\ (n:num) <= (m:num))) =
    ((m:num) = 0 /\ (n:num) = 0 \/
     (p:num) = (q:num) /\ (m:num) = (n:num)) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),4,3;
    ((num_divides:num->num->bool) ((p:num) EXP (m:num))
     ((q:num) EXP (n:num)) /\
     (num_divides:num->num->bool) ((q:num) EXP (n:num))
     ((p:num) EXP (m:num))) =
    ((m:num) = 0 /\ (n:num) = 0 \/
     (p:num) = (q:num) /\ (m:num) = (n:num)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [DIVIDES_PRIME_EXP_LE]),4,3,5;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM DIVIDES_ANTISYM]),4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let PRIME_ODD = Miz3_inline.prove
 (`!p. prime p ==> p = 2 \/ ODD p`,
  ("@binding:Library/prime.ml:823:4:PRIME_ODD:0", {miz|!(p:num).
    (prime:num->bool) (p:num)
    ==> (p:num) = 2 \/ (ODD:num->bool) (p:num) [1]
proof
  let p be num;
  ~((p:num) = 1)
  ==> ((num_divides:num->num->bool) 2 (p:num) ==> 2 = 1 \/ 2 = (p:num))
  ==> (p:num) = 2 \/ ~(?(m:num). (p:num) = 2 * (m:num)) [2]
  proof
    assume ~((p:num) = 1) [3];
    ((?(x:num). (p:num) = 2 * (x:num)) ==> 2 = (p:num))
    ==> (p:num) = 2 \/ ~(?(m:num). (p:num) = 2 * (m:num)) [4]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [divides; ARITH]),3,4;
  ~((p:num) = 1) /\
  (!(x:num).
       (num_divides:num->num->bool) (x:num) (p:num)
       ==> (x:num) = 1 \/ (x:num) = (p:num))
  ==> (p:num) = 2 \/ ~(?(m:num). (p:num) = 2 * (m:num)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ((o) MP_TAC (SPEC (parse_term "2"))))),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [prime; GSYM NOT_EVEN; EVEN_EXISTS]),5;
|miz}));;

let ODD_PRIME = Miz3_inline.prove
 (`!p. prime p ==> (ODD p <=> 3 <= p)`,
  ("@binding:Library/prime.ml:829:4:ODD_PRIME:0", {miz|!(p:num).
    (prime:num->bool) (p:num)
    ==> (ODD:num->bool) (p:num) = (3 <= (p:num)) [1]
proof
  let p be num;
  (p:num) = 0
  ==> (prime:num->bool) (p:num)
  ==> (ODD:num->bool) (p:num) = (3 <= (p:num)) [2]
  proof
    assume (p:num) = 0 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [PRIME_0]),3;
  ~((p:num) = 0)
  ==> (prime:num->bool) (p:num)
  ==> (ODD:num->bool) (p:num) = (3 <= (p:num)) [4]
  proof
    assume ~((p:num) = 0) [5];
    (p:num) = 1
    ==> (prime:num->bool) (p:num)
    ==> (ODD:num->bool) (p:num) = (3 <= (p:num)) [6]
    proof
      assume (p:num) = 1 [7];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [PRIME_1]),5,7;
    ~((p:num) = 1)
    ==> (prime:num->bool) (p:num)
    ==> (ODD:num->bool) (p:num) = (3 <= (p:num)) [8]
    proof
      assume ~((p:num) = 1) [9];
      (p:num) = 2
      ==> (p:num) = 2 \/ (ODD:num->bool) (p:num)
      ==> (ODD:num->bool) (p:num) = (3 <= (p:num)) [10]
      proof
        assume (p:num) = 2 [11];
      qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [ARITH]),5,9,11;
      ~((p:num) = 2)
      ==> (p:num) = 2 \/ (ODD:num->bool) (p:num)
      ==> (ODD:num->bool) (p:num) = (3 <= (p:num)) [12]
      proof
        assume ~((p:num) = 2) [13];
        (ODD:num->bool) (p:num) ==> 3 <= (p:num) [14]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_ARITH_TAC),5,9,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [ARITH]),5,9,13,14;
      (p:num) = 2 \/ (ODD:num->bool) (p:num)
      ==> (ODD:num->bool) (p:num) = (3 <= (p:num)) [15]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "p = 2")),5,9,10,12;
      (prime:num->bool) (p:num)
      ==> (ODD:num->bool) (p:num) = (3 <= (p:num)) [16]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP PRIME_ODD))),5,9,15;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),5,9,16;
    (prime:num->bool) (p:num)
    ==> (ODD:num->bool) (p:num) = (3 <= (p:num)) [17]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "p = 1")),5,6,8;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),5,17;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "p = 0")),2,4;
|miz}));;

let DIVIDES_FACT_PRIME = Miz3_inline.prove
 (`!p. prime p ==> !n. p divides (FACT n) <=> p <= n`,
  ("@binding:Library/prime.ml:837:4:DIVIDES_FACT_PRIME:0", {miz|!(p:num).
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

let EQ_PRIMEPOW = Miz3_inline.prove
 (`!p m n. prime p ==> (p EXP m = p EXP n <=> m = n)`,
  ("@binding:Library/prime.ml:844:4:EQ_PRIMEPOW:0", {miz|!(p:num) (m:num) (n:num).
    (prime:num->bool) (p:num)
    ==> ((p:num) EXP (m:num) = (p:num) EXP (n:num)) = (m:num) = (n:num) [1]
proof
  !(p:num) (m:num) (n:num).
      (prime:num->bool) (p:num)
      ==> (((p:num) = 1 \/ (m:num) <= (n:num)) /\
           ((p:num) = 1 \/ (n:num) <= (m:num))) =
          ((m:num) <= (n:num) /\ (n:num) <= (m:num)) [2]
    by MESON_TAC [PRIME_1];
  !(p:num) (m:num) (n:num).
      (prime:num->bool) (p:num)
      ==> ((p:num) EXP (m:num) <= (p:num) EXP (n:num) /\
           (p:num) EXP (n:num) <= (p:num) EXP (m:num)) =
          ((m:num) <= (n:num) /\ (n:num) <= (m:num)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [LE_EXP; PRIME_IMP_NZ]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM LE_ANTISYM]),3;
|miz}));;

let COPRIME_2 = Miz3_inline.prove
 (`(!n. coprime(2,n) <=> ODD n) /\ (!n. coprime(n,2) <=> ODD n)`,
  ("@binding:Library/prime.ml:849:4:COPRIME_2:0", {miz|(!(n:num).
     (num_coprime:num#num->bool) (2,(n:num)) = (ODD:num->bool) (n:num)) /\
(!(n:num).
     (num_coprime:num#num->bool) ((n:num),2) = (ODD:num->bool) (n:num)) [1]
proof
  (!(n:num).
       (num_coprime:num#num->bool) (2,(n:num)) =
       (ODD:num->bool) (n:num)) /\
  (!(n:num).
       (num_coprime:num#num->bool) (2,(n:num)) =
       (ODD:num->bool) (n:num)) [2]
    by SIMP_TAC [PRIME_COPRIME_EQ; PRIME_2; DIVIDES_2; NOT_EVEN];
qed
  by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) RAND_CONV ONCE_DEPTH_CONV) [COPRIME_SYM]),2;
|miz}));;

let DIVIDES_EXP_PLUS1 = Miz3_inline.prove
 (`!n k. ODD k ==> (n + 1) divides (n EXP k + 1)`,
  ("@binding:Library/prime.ml:854:4:DIVIDES_EXP_PLUS1:0", {miz|!(n:num) (k:num).
    (ODD:num->bool) (k:num)
    ==> (num_divides:num->num->bool) ((n:num) + 1)
        ((n:num) EXP (k:num) + 1) [1]
proof
  let n be num;
  (num_divides:num->num->bool) ((n:num) + 1) ((n:num) EXP 1 + 1) [2]
    by REWRITE_TAC [EXP_1; DIVIDES_REFL];
  (num_divides:num->num->bool) ((n:num) + 1)
  ((n:num) EXP (SUC:num->num) (2 * 0) + 1) [3]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC NUM_REDUCE_CONV),2;
  !(m:num).
      (num_divides:num->num->bool) ((n:num) + 1)
      ((n:num) EXP (SUC:num->num) (2 * (m:num)) + 1)
      ==> (num_divides:num->num->bool) ((n:num) + 1)
          ((n:num) EXP (SUC:num->num) (2 * (SUC:num->num) (m:num)) + 1) [4]
  proof
    let m be num;
    assume (num_divides:num->num->bool) ((n:num) + 1)
           ((n:num) EXP (SUC:num->num) (2 * (m:num)) + 1) [5];
    (num_divides:num->num->bool) ((n:num) + 1)
    ((n:num) EXP (SUC:num->num) (2 * (m:num)) + 1)
    ==> (num_divides:num->num->bool) ((n:num) + 1)
        ((n:num) EXP (SUC:num->num) (2 * (m:num)) * (n:num) * (n:num) +
         1) [6] by NUMBER_TAC;
    (num_divides:num->num->bool) ((n:num) + 1)
    ((n:num) EXP (SUC:num->num) (2 * (m:num)) * (n:num) * (n:num) + 1) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),5,6;
    (num_divides:num->num->bool) ((n:num) + 1)
    ((n:num) EXP ((SUC:num->num) (2 * (m:num)) + 2) + 1) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXP_ADD; EXP_2]),5,7;
    (num_divides:num->num->bool) ((n:num) + 1)
    ((n:num) EXP (SUC:num->num) (2 * (SUC:num->num) (m:num)) + 1) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "SUC(2 * SUC n) = SUC(2 * n) + 2")]),5,8;
  qed by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC NUM_REDUCE_CONV),5,9;
  !(m:num).
      (num_divides:num->num->bool) ((n:num) + 1)
      ((n:num) EXP (SUC:num->num) (2 * (m:num)) + 1) [10]
    by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
  !(m:num) (k:num).
      (k:num) = (SUC:num->num) (2 * (m:num))
      ==> (num_divides:num->num->bool) ((n:num) + 1)
          ((n:num) EXP (k:num) + 1) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_UNWIND_THM2]),10;
  !(k:num) (m:num).
      (k:num) = (SUC:num->num) (2 * (m:num))
      ==> (num_divides:num->num->bool) ((n:num) + 1)
          ((n:num) EXP (k:num) + 1) [12]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),11;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ODD_EXISTS; LEFT_IMP_EXISTS_THM]),12;
|miz}));;

let DIVIDES_EXP_MINUS1 = Miz3_inline.prove
 (`!k n. (n - 1) divides (n EXP k - 1)`,
  ("@binding:Library/prime.ml:863:4:DIVIDES_EXP_MINUS1:0", {miz|!(k:num) (n:num).
    (num_divides:num->num->bool) ((n:num) - 1)
    ((n:num) EXP (k:num) - 1) [1]
proof
  !(n:num) (k:num).
      (num_divides:num->num->bool) ((n:num) - 1)
      ((n:num) EXP (k:num) - 1) [2]
  proof
    let n k be num;
    (n:num) = 0
    ==> (num_divides:num->num->bool) ((n:num) - 1)
        ((n:num) EXP (k:num) - 1) [3]
    proof
      assume (n:num) = 0 [4];
      (num_divides:num->num->bool) 0 0 [5]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [DIVIDES_REFL]),4;
      (num_divides:num->num->bool) (0 - 1) (1 - 1) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC NUM_REDUCE_CONV),4,5;
      (num_divides:num->num->bool) ((n:num) - 1) ((n:num) EXP 0 - 1) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [EXP; MULT_CLAUSES]),4,6;
      !(n':num).
          (num_divides:num->num->bool) ((n:num) - 1)
          ((n:num) EXP (SUC:num->num) (n':num) - 1) [8]
      proof
        let n' be num;
        (num_divides:num->num->bool) (0 - 1) (0 - 1) [9]
          by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC NUM_REDUCE_CONV),4,5;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [EXP; MULT_CLAUSES]),4,9;
    qed
      by MIZ3_HOL_BRANCHES [""] 2 (STRUCT_CASES_TAC (SPEC (parse_term "k:num") num_CASES)),4,7,8;
    ~((n:num) = 0)
    ==> (num_divides:num->num->bool) ((n:num) - 1)
        ((n:num) EXP (k:num) - 1) [10]
    proof
      assume ~((n:num) = 0) [11];
      (int_divides:int->int->bool)
      ((int_sub:int->int->int) ((int_of_num:num->int)(n:num))
      ((int_of_num:num->int)1))
      ((int_sub:int->int->int) ((int_of_num:num->int)1)
      ((int_of_num:num->int)1)) [12] from INTEGER_TAC;
      (int_divides:int->int->bool)
      ((int_sub:int->int->int) ((int_of_num:num->int)(n:num))
      ((int_of_num:num->int)1))
      ((int_sub:int->int->int)
       ((int_pow:int->num->int) ((int_of_num:num->int)(n:num)) 0)
      ((int_of_num:num->int)1)) [13]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_POW]),12;
      !(k:num).
          (int_divides:int->int->bool)
          ((int_sub:int->int->int) ((int_of_num:num->int)(n:num))
          ((int_of_num:num->int)1))
          ((int_sub:int->int->int)
           ((int_pow:int->num->int) ((int_of_num:num->int)(n:num))
           (k:num))
          ((int_of_num:num->int)1))
          ==> (int_divides:int->int->bool)
              ((int_sub:int->int->int) ((int_of_num:num->int)(n:num))
              ((int_of_num:num->int)1))
              ((int_sub:int->int->int)
               ((int_pow:int->num->int) ((int_of_num:num->int)(n:num))
               ((SUC:num->num) (k:num)))
              ((int_of_num:num->int)1)) [14]
      proof
        let k be num;
        assume (int_divides:int->int->bool)
               ((int_sub:int->int->int) ((int_of_num:num->int)(n:num))
               ((int_of_num:num->int)1))
               ((int_sub:int->int->int)
                ((int_pow:int->num->int) ((int_of_num:num->int)(n:num))
                (k:num))
               ((int_of_num:num->int)1)) [15];
        (int_divides:int->int->bool)
        ((int_sub:int->int->int) ((int_of_num:num->int)(n:num))
        ((int_of_num:num->int)1))
        ((int_sub:int->int->int)
         ((int_pow:int->num->int) ((int_of_num:num->int)(n:num))
         (k:num))
        ((int_of_num:num->int)1))
        ==> (int_divides:int->int->bool)
            ((int_sub:int->int->int) ((int_of_num:num->int)(n:num))
            ((int_of_num:num->int)1))
            ((int_sub:int->int->int)
             ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
             ((int_pow:int->num->int) ((int_of_num:num->int)(n:num))
             (k:num)))
            ((int_of_num:num->int)1)) [16] from INTEGER_TAC;
        (int_divides:int->int->bool)
        ((int_sub:int->int->int) ((int_of_num:num->int)(n:num))
        ((int_of_num:num->int)1))
        ((int_sub:int->int->int)
         ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
         ((int_pow:int->num->int) ((int_of_num:num->int)(n:num))
         (k:num)))
        ((int_of_num:num->int)1)) [17]
          by MIZ3_HOL_BRANCHES [""] 1 (REPEAT (POP_ASSUM MP_TAC)),15,16;
      qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_POW]),15,17;
      !(k:num).
          (int_divides:int->int->bool)
          ((int_sub:int->int->int) ((int_of_num:num->int)(n:num))
          ((int_of_num:num->int)1))
          ((int_sub:int->int->int)
           ((int_pow:int->num->int) ((int_of_num:num->int)(n:num))
           (k:num))
          ((int_of_num:num->int)1)) [18]
        by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),13,14;
      (int_divides:int->int->bool)
      ((int_sub:int->int->int) ((int_of_num:num->int)(n:num))
      ((int_of_num:num->int)1))
      ((int_sub:int->int->int)
       ((int_pow:int->num->int) ((int_of_num:num->int)(n:num)) (k:num))
      ((int_of_num:num->int)1)) [19]
        by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "k:num"), (parse_term "k:num"))),18;
      (int_divides:int->int->bool)
      ((int_sub:int->int->int) ((int_of_num:num->int)(n:num))
      ((int_of_num:num->int)1))
      ((int_sub:int->int->int)
       ((int_of_num:num->int)((n:num) EXP (k:num)))
      ((int_of_num:num->int)1)) [20]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM INT_OF_NUM_POW]),19;
      (int_divides:int->int->bool) ((int_of_num:num->int)((n:num) - 1))
      ((int_of_num:num->int)((n:num) EXP (k:num) - 1)) [21]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [GSYM INT_OF_NUM_SUB; LE_1; EXP_EQ_0; ARITH]),11,20;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [num_divides]),11,21;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),3,10;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let PRIME_IRREDUCIBLE = Miz3_inline.prove
 (`!p. prime p <=>
       p > 1 /\ !a b. p divides (a * b) ==> p divides a \/ p divides b`,
  ("@binding:Library/prime.ml:875:4:PRIME_IRREDUCIBLE:0", {miz|!(p:num).
    (prime:num->bool) (p:num) =
    ((p:num) > 1 /\
     (!(a:num) (b:num).
          (num_divides:num->num->bool) (p:num) ((a:num) * (b:num))
          ==> (num_divides:num->num->bool) (p:num) (a:num) \/
              (num_divides:num->num->bool) (p:num) (b:num))) [1]
proof
  let p be num;
  (prime:num->bool) (p:num) =
  ((~((p:num) = 0) /\ ~((p:num) = 1)) /\
   ((p:num) = 0 \/ (p:num) = 1 \/ (prime:num->bool) (p:num))) [2]
    by MESON_TAC [PRIME_0; PRIME_1];
  (prime:num->bool) (p:num) =
  ((p:num) > 1 /\
   ((p:num) = 0 \/ (p:num) = 1 \/ (prime:num->bool) (p:num))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ARITH_RULE (parse_term "p > 1 <=> ~(p = 0) /\\ ~(p = 1)")]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM ZERO_ONE_OR_PRIME]),3;
|miz}));;

let COPRIME_EXP_DIVPROD = Miz3_inline.prove
 (`!d n a b.
      (d EXP n) divides (a * b) /\ coprime(d,a) ==> (d EXP n) divides b`,
  ("@binding:Library/prime.ml:882:4:COPRIME_EXP_DIVPROD:0", {miz|!(d:num) (n:num) (a:num) (b:num).
    (num_divides:num->num->bool) ((d:num) EXP (n:num))
    ((a:num) * (b:num)) /\
    (num_coprime:num#num->bool) ((d:num),(a:num))
    ==> (num_divides:num->num->bool) ((d:num) EXP (n:num)) (b:num) [1] by MESON_TAC [COPRIME_DIVPROD; COPRIME_EXP; COPRIME_SYM];
|miz}));;

let PRIME_COPRIME_CASES = Miz3_inline.prove
 (`!p a b. prime p /\ coprime(a,b) ==> coprime(p,a) \/ coprime(p,b)`,
  ("@binding:Library/prime.ml:887:4:PRIME_COPRIME_CASES:0", {miz|!(p:num) (a:num) (b:num).
    (prime:num->bool) (p:num) /\
    (num_coprime:num#num->bool) ((a:num),(b:num))
    ==> (num_coprime:num#num->bool) ((p:num),(a:num)) \/
        (num_coprime:num#num->bool) ((p:num),(b:num)) [1] by MESON_TAC [COPRIME_PRIME; PRIME_COPRIME_EQ];
|miz}));;

let PRIME_DIVPROD_POW_GEN = Miz3_inline.prove
 (`!n p a b.
        prime p /\ ~(p divides gcd(a,b)) /\ p EXP n divides a * b
        ==> p EXP n divides a \/ p EXP n divides b`,
  ("@binding:Library/prime.ml:891:4:PRIME_DIVPROD_POW_GEN:0", {miz|!(n:num) (p:num) (a:num) (b:num).
    (prime:num->bool) (p:num) /\
    ~(num_divides:num->num->bool) (p:num)
     ((num_gcd:num#num->num) ((a:num),(b:num))) /\
    (num_divides:num->num->bool) ((p:num) EXP (n:num))
    ((a:num) * (b:num))
    ==> (num_divides:num->num->bool) ((p:num) EXP (n:num)) (a:num) \/
        (num_divides:num->num->bool) ((p:num) EXP (n:num)) (b:num) [1]
proof
  !(a:num) (p:num) (n:num) (b:num).
      (num_divides:num->num->bool) ((p:num) EXP (n:num))
      ((a:num) * (b:num))
      ==> ~(num_divides:num->num->bool) (p:num)
           ((num_gcd:num#num->num) ((a:num),(b:num)))
      ==> (prime:num->bool) (p:num)
      ==> (num_divides:num->num->bool) ((p:num) EXP (n:num)) (a:num) \/
          (num_divides:num->num->bool) ((p:num) EXP (n:num)) (b:num) [2]
  proof
    let a p n b be num;
    assume (num_divides:num->num->bool) ((p:num) EXP (n:num))
           ((a:num) * (b:num)) [3];
    assume ~(num_divides:num->num->bool) (p:num)
            ((num_gcd:num#num->num) ((a:num),(b:num))) [4];
    assume (prime:num->bool) (p:num) [5];
    (num_coprime:num#num->bool) ((p:num),(a:num)) \/
    (num_coprime:num#num->bool) ((p:num),(b:num))
    ==> (num_divides:num->num->bool) ((p:num) EXP (n:num)) (b:num) \/
        (num_divides:num->num->bool) ((p:num) EXP (n:num)) (a:num) [6]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [COPRIME_LEXP; COPRIME_DIVPROD; MULT_SYM]),5,3;
    ~((num_divides:num->num->bool) (p:num) (a:num) /\
      (num_divides:num->num->bool) (p:num) (b:num))
    ==> (num_divides:num->num->bool) ((p:num) EXP (n:num)) (b:num) \/
        (num_divides:num->num->bool) ((p:num) EXP (n:num)) (a:num) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [DE_MORGAN_THM; GSYM PRIME_COPRIME_EQ]),5,3,6;
    (num_divides:num->num->bool) ((p:num) EXP (n:num)) (b:num) \/
    (num_divides:num->num->bool) ((p:num) EXP (n:num)) (a:num) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [DIVIDES_GCD]))),5,4,3,7;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [DISJ_SYM]),5,4,3,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let PRIME_DIVPROD_POW_GEN_EQ = Miz3_inline.prove
 (`!n p a b.
        prime p /\ ~(p divides gcd(a,b))
        ==> (p EXP n divides a * b <=>
             p EXP n divides a \/ p EXP n divides b)`,
  ("@binding:Library/prime.ml:900:4:PRIME_DIVPROD_POW_GEN_EQ:0", {miz|!(n:num) (p:num) (a:num) (b:num).
    (prime:num->bool) (p:num) /\
    ~(num_divides:num->num->bool) (p:num)
     ((num_gcd:num#num->num) ((a:num),(b:num)))
    ==> (num_divides:num->num->bool) ((p:num) EXP (n:num))
        ((a:num) * (b:num)) =
        ((num_divides:num->num->bool) ((p:num) EXP (n:num)) (a:num) \/
         (num_divides:num->num->bool) ((p:num) EXP (n:num)) (b:num)) [1] by MESON_TAC [PRIME_DIVPROD_POW_GEN; DIVIDES_RMUL; DIVIDES_LMUL];
|miz}));;

let PRIME_DIVPROD_POW = Miz3_inline.prove
 (`!n p a b. prime(p) /\ coprime(a,b) /\ (p EXP n) divides (a * b)
             ==> (p EXP n) divides a \/ (p EXP n) divides b`,
  ("@binding:Library/prime.ml:907:4:PRIME_DIVPROD_POW:0", {miz|!(n:num) (p:num) (a:num) (b:num).
    (prime:num->bool) (p:num) /\
    (num_coprime:num#num->bool) ((a:num),(b:num)) /\
    (num_divides:num->num->bool) ((p:num) EXP (n:num))
    ((a:num) * (b:num))
    ==> (num_divides:num->num->bool) ((p:num) EXP (n:num)) (a:num) \/
        (num_divides:num->num->bool) ((p:num) EXP (n:num)) (b:num) [1] by MESON_TAC [COPRIME_EXP_DIVPROD; PRIME_COPRIME_CASES; MULT_SYM];
|miz}));;

let PRIME_DIVPROD_POW_EQ = Miz3_inline.prove
 (`!n p a b.
        prime p /\ coprime(a,b)
        ==> (p EXP n divides a * b <=>
             p EXP n divides a \/ p EXP n divides b)`,
  ("@binding:Library/prime.ml:912:4:PRIME_DIVPROD_POW_EQ:0", {miz|!(n:num) (p:num) (a:num) (b:num).
    (prime:num->bool) (p:num) /\
    (num_coprime:num#num->bool) ((a:num),(b:num))
    ==> (num_divides:num->num->bool) ((p:num) EXP (n:num))
        ((a:num) * (b:num)) =
        ((num_divides:num->num->bool) ((p:num) EXP (n:num)) (a:num) \/
         (num_divides:num->num->bool) ((p:num) EXP (n:num)) (b:num)) [1] by MESON_TAC [PRIME_DIVPROD_POW; DIVIDES_RMUL; DIVIDES_LMUL];
|miz}));;

let PRIME_FACTOR_INDUCT = Miz3_inline.prove
 (`!P. P 0 /\ P 1 /\
       (!p n. prime p /\ ~(n = 0) /\ P n ==> P(p * n))
       ==> !n. P n`,
  ("@binding:Library/prime.ml:919:4:PRIME_FACTOR_INDUCT:0", {miz|!(P:num->bool).
    (P:num->bool) 0 /\
    (P:num->bool) 1 /\
    (!(p:num) (n:num).
         (prime:num->bool) (p:num) /\
         ~((n:num) = 0) /\
         (P:num->bool) (n:num)
         ==> (P:num->bool) ((p:num) * (n:num)))
    ==> (!(n:num). (P:num->bool) (n:num)) [1]
proof
  let P be num->bool;
  (!(p:num) (n:num).
       (prime:num->bool) (p:num) /\
       ~((n:num) = 0) /\
       (P:num->bool) (n:num)
       ==> (P:num->bool) ((p:num) * (n:num)))
  ==> (P:num->bool) 1
  ==> (P:num->bool) 0
  ==> (!(n:num). (P:num->bool) (n:num)) [2]
  proof
    assume !(p:num) (n:num).
               (prime:num->bool) (p:num) /\
               ~((n:num) = 0) /\
               (P:num->bool) (n:num)
               ==> (P:num->bool) ((p:num) * (n:num)) [3];
    assume (P:num->bool) 1 [4];
    assume (P:num->bool) 0 [5];
    !(n:num).
        (!(m:num). (m:num) < (n:num) ==> (P:num->bool) (m:num))
        ==> (P:num->bool) (n:num) [6]
    proof
      let n be num;
      (!(m:num). (m:num) < (n:num) ==> (P:num->bool) (m:num))
      ==> (P:num->bool) (n:num) [7]
      proof
        assume !(m:num). (m:num) < (n:num) ==> (P:num->bool) (m:num) [8];
        (n:num) = 1 ==> (n:num) = 0 ==> (P:num->bool) (n:num) [9]
        proof
          assume (n:num) = 1 [10];
          assume (n:num) = 0 [11];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,8,11,10;
        ~((n:num) = 1) ==> (n:num) = 0 ==> (P:num->bool) (n:num) [12]
        proof
          assume ~((n:num) = 1) [13];
          assume (n:num) = 0 [14];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,8,14,13;
        (n:num) = 1 ==> ~((n:num) = 0) ==> (P:num->bool) (n:num) [15]
        proof
          assume (n:num) = 1 [16];
          assume ~((n:num) = 0) [17];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,8,17,16;
        ~((n:num) = 1) ==> ~((n:num) = 0) ==> (P:num->bool) (n:num) [18]
        proof
          assume ~((n:num) = 1) [19];
          assume ~((n:num) = 0) [20];
          !(p:num).
              (num_divides:num->num->bool) (p:num) (n:num)
              ==> (prime:num->bool) (p:num)
              ==> (P:num->bool) (n:num) [21]
          proof
            let p be num;
            assume (num_divides:num->num->bool) (p:num) (n:num) [22];
            assume (prime:num->bool) (p:num) [23];
            !(d:num).
                (prime:num->bool) (p:num)
                ==> ~((p:num) * (d:num) = 1)
                ==> ~((p:num) * (d:num) = 0)
                ==> (!(m:num).
                         (m:num) < (p:num) * (d:num)
                         ==> (P:num->bool) (m:num))
                ==> (P:num->bool) ((p:num) * (d:num)) [24]
            proof
              let d be num;
              assume (prime:num->bool) (p:num) [25];
              assume ~((p:num) * (d:num) = 1) [26];
              assume ~((p:num) * (d:num) = 0) [27];
              assume !(m:num).
                       (m:num) < (p:num) * (d:num)
                       ==> (P:num->bool) (m:num) [28];
              (prime:num->bool) (p:num)
              ==> ~((p:num) * (d:num) = 1)
              ==> ~((p:num) = 0) /\ ~((d:num) = 0)
              ==> ((prime:num->bool) (p:num) /\
                   ~((d:num) = 0) /\
                   (P:num->bool) (d:num)
                   ==> (P:num->bool) ((p:num) * (d:num)))
              ==> (P:num->bool) ((p:num) * (d:num)) [29]
              proof
                assume (prime:num->bool) (p:num) [30];
                assume ~((p:num) * (d:num) = 1) [31];
                assume ~((p:num) = 0) /\ ~((d:num) = 0) [32];
                (d:num) < (p:num) * (d:num) [33]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_FACTOR_LT; MULT_EQ_0]),5,4,32,31,30;
                (P:num->bool) (d:num) [34]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),5,4,28,32,31,30,33;
                (prime:num->bool) (p:num) /\
                ~((d:num) = 0) /\
                (P:num->bool) (d:num) [35]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,28,32,31,30,34;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),5,4,28,32,31,30,35;
              ((prime:num->bool) (p:num) /\
               ~((d:num) = 0) /\
               (P:num->bool) (d:num)
               ==> (P:num->bool) ((p:num) * (d:num)))
              ==> (P:num->bool) ((p:num) * (d:num)) [36]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [MULT_EQ_0; DE_MORGAN_THM])),5,4,28,27,26,25,29;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPECL [parse_term "p:num"; parse_term "d:num"]))),5,4,3,28,27,26,25,36;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "d:num") SUBST_ALL_TAC)
     (GEN_REWRITE_RULE I [divides]))),5,4,3,8,20,19,23,22,24;
          (P:num->bool) (n:num) [37] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "p:num") STRIP_ASSUME_TAC)
     (MATCH_MP PRIME_FACTOR))),5,4,3,8,20,19,21;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,8,20,19,37;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 4 (MAP_EVERY ASM_CASES_TAC [parse_term "n = 0"; parse_term "n = 1"]),5,4,3,8,9,12,15,18;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),5,4,3,7;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC num_WF),5,4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

let COMPLETE_FACTOR_INDUCT = Miz3_inline.prove
 (`!P. P 0 /\ P 1 /\
       (!p. prime p ==> P p) /\
       (!m n. P m /\ P n ==> P(m * n))
       ==> !n. P n`,
  ("@binding:Library/prime.ml:935:4:COMPLETE_FACTOR_INDUCT:0", {miz|!(P:num->bool).
    (P:num->bool) 0 /\
    (P:num->bool) 1 /\
    (!(p:num). (prime:num->bool) (p:num) ==> (P:num->bool) (p:num)) /\
    (!(m:num) (n:num).
         (P:num->bool) (m:num) /\ (P:num->bool) (n:num)
         ==> (P:num->bool) ((m:num) * (n:num)))
    ==> (!(n:num). (P:num->bool) (n:num)) [1]
proof
  let P be num->bool;
  (!(m:num) (n:num).
       (P:num->bool) (m:num) /\ (P:num->bool) (n:num)
       ==> (P:num->bool) ((m:num) * (n:num)))
  ==> (!(p:num). (prime:num->bool) (p:num) ==> (P:num->bool) (p:num))
  ==> (P:num->bool) 1
  ==> (P:num->bool) 0
  ==> (!(n:num). (P:num->bool) (n:num)) [2]
  proof
    assume !(m:num) (n:num).
               (P:num->bool) (m:num) /\ (P:num->bool) (n:num)
               ==> (P:num->bool) ((m:num) * (n:num)) [3];
    assume !(p:num).
               (prime:num->bool) (p:num) ==> (P:num->bool) (p:num) [4];
    assume (P:num->bool) 1 [5];
    assume (P:num->bool) 0 [6];
    (P:num->bool) 0 /\
    (P:num->bool) 1 /\
    (!(p:num) (n:num).
         (prime:num->bool) (p:num) /\
         ~((n:num) = 0) /\
         (P:num->bool) (n:num)
         ==> (P:num->bool) ((p:num) * (n:num))) [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC []),6,5,4,3;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC PRIME_FACTOR_INDUCT),6,5,4,3,7;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

let PRIME_FACTOR_PARTITION = Miz3_inline.prove
 (`!Q n. ~(n = 0)
         ==> ?n1 n2. n1 * n2 = n /\
                     (!p. prime p /\ p divides n1 ==> Q p) /\
                     (!p. prime p /\ p divides n2 ==> ~Q p)`,
  ("@binding:Library/prime.ml:943:4:PRIME_FACTOR_PARTITION:0", {miz|!(Q:num->bool) (n:num).
    ~((n:num) = 0)
    ==> (?(n1:num) (n2:num).
             (n1:num) * (n2:num) = (n:num) /\
             (!(p:num).
                  (prime:num->bool) (p:num) /\
                  (num_divides:num->num->bool) (p:num) (n1:num)
                  ==> (Q:num->bool) (p:num)) /\
             (!(p:num).
                  (prime:num->bool) (p:num) /\
                  (num_divides:num->num->bool) (p:num) (n2:num)
                  ==> ~(Q:num->bool) (p:num))) [1]
proof
  let Q be num->bool;
  ~(1 = 0)
  ==> (!(p:num).
           (prime:num->bool) (p:num) /\ (p:num) = 1
           ==> (Q:num->bool) (p:num)) /\
      (!(p:num).
           (prime:num->bool) (p:num) /\ (p:num) = 1
           ==> ~(Q:num->bool) (p:num)) [2] by MESON_TAC [PRIME_1];
  !(p:num) (n:num).
      (prime:num->bool) (p:num) /\
      ~((n:num) = 0) /\
      (~((n:num) = 0)
       ==> (?(n1:num) (n2:num).
                (n1:num) * (n2:num) = (n:num) /\
                (!(p:num).
                     (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n1:num)
                     ==> (Q:num->bool) (p:num)) /\
                (!(p:num).
                     (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n2:num)
                     ==> ~(Q:num->bool) (p:num))))
      ==> ~((p:num) * (n:num) = 0)
      ==> (?(n1:num) (n2:num).
               (n1:num) * (n2:num) = (p:num) * (n:num) /\
               (!(p:num).
                    (prime:num->bool) (p:num) /\
                    (num_divides:num->num->bool) (p:num) (n1:num)
                    ==> (Q:num->bool) (p:num)) /\
               (!(p:num).
                    (prime:num->bool) (p:num) /\
                    (num_divides:num->num->bool) (p:num) (n2:num)
                    ==> ~(Q:num->bool) (p:num))) [3]
  proof
    let p n be num;
    ~((n:num) = 0)
    ==> (prime:num->bool) (p:num)
    ==> (~((n:num) = 0)
         ==> (?(n1:num) (n2:num).
                  (n1:num) * (n2:num) = (n:num) /\
                  (!(p:num).
                       (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (n1:num)
                       ==> (Q:num->bool) (p:num)) /\
                  (!(p:num).
                       (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (n2:num)
                       ==> ~(Q:num->bool) (p:num))))
    ==> ~((p:num) * (n:num) = 0)
    ==> (?(n1:num) (n2:num).
             (n1:num) * (n2:num) = (p:num) * (n:num) /\
             (!(p:num).
                  (prime:num->bool) (p:num) /\
                  (num_divides:num->num->bool) (p:num) (n1:num)
                  ==> (Q:num->bool) (p:num)) /\
             (!(p:num).
                  (prime:num->bool) (p:num) /\
                  (num_divides:num->num->bool) (p:num) (n2:num)
                  ==> ~(Q:num->bool) (p:num))) [4]
    proof
      assume ~((n:num) = 0) [5];
      assume (prime:num->bool) (p:num) [6];
      !(n1:num) (n2:num).
          (n1:num) * (n2:num) = (n:num) /\
          (!(p:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n1:num)
               ==> (Q:num->bool) (p:num)) /\
          (!(p:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n2:num)
               ==> ~(Q:num->bool) (p:num))
          ==> ~((p:num) = 0)
          ==> (?(n1:num) (n2:num).
                   (n1:num) * (n2:num) = (p:num) * (n:num) /\
                   (!(p:num).
                        (prime:num->bool) (p:num) /\
                        (num_divides:num->num->bool) (p:num) (n1:num)
                        ==> (Q:num->bool) (p:num)) /\
                   (!(p:num).
                        (prime:num->bool) (p:num) /\
                        (num_divides:num->num->bool) (p:num) (n2:num)
                        ==> ~(Q:num->bool) (p:num))) [7]
      proof
        let n1 n2 be num;
        ~((p:num) = 0)
        ==> (!(p:num).
                 (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) (p:num) (n2:num)
                 ==> ~(Q:num->bool) (p:num))
        ==> (!(p:num).
                 (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) (p:num) (n1:num)
                 ==> (Q:num->bool) (p:num))
        ==> (n1:num) * (n2:num) = (n:num)
        ==> (?(n1:num) (n2:num).
                 (n1:num) * (n2:num) = (p:num) * (n:num) /\
                 (!(p:num).
                      (prime:num->bool) (p:num) /\
                      (num_divides:num->num->bool) (p:num) (n1:num)
                      ==> (Q:num->bool) (p:num)) /\
                 (!(p:num).
                      (prime:num->bool) (p:num) /\
                      (num_divides:num->num->bool) (p:num) (n2:num)
                      ==> ~(Q:num->bool) (p:num))) [8]
        proof
          assume ~((p:num) = 0) [9];
          assume !(p:num).
                     (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n2:num)
                     ==> ~(Q:num->bool) (p:num) [10];
          assume !(p:num).
                     (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n1:num)
                     ==> (Q:num->bool) (p:num) [11];
          assume (n1:num) * (n2:num) = (n:num) [12];
          (Q:num->bool) (p:num)
          ==> (?(n1:num) (n2:num).
                   (n1:num) * (n2:num) = (p:num) * (n:num) /\
                   (!(p:num).
                        (prime:num->bool) (p:num) /\
                        (num_divides:num->num->bool) (p:num) (n1:num)
                        ==> (Q:num->bool) (p:num)) /\
                   (!(p:num).
                        (prime:num->bool) (p:num) /\
                        (num_divides:num->num->bool) (p:num) (n2:num)
                        ==> ~(Q:num->bool) (p:num))) [13]
          proof
            assume (Q:num->bool) (p:num) [14];
            !(p':num).
                (prime:num->bool) (p':num)
                ==> (p':num) = (p:num) \/
                    (num_divides:num->num->bool) (p':num) (n1:num)
                ==> (Q:num->bool) (p':num) [15]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,12,11,10,9,14;
            !(p':num).
                (prime:num->bool) (p':num)
                ==> (num_divides:num->num->bool) (p':num) (p:num) \/
                    (num_divides:num->num->bool) (p':num) (n1:num)
                ==> (Q:num->bool) (p':num) [16]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [DIVIDES_PRIME_PRIME]),6,5,12,11,10,9,14,15;
            ((p:num) * (n1:num)) * (n2:num) =
            (p:num) * (n1:num) * (n2:num) /\
            (!(p':num).
                 (prime:num->bool) (p':num)
                 ==> (num_divides:num->num->bool) (p':num) (p:num) \/
                     (num_divides:num->num->bool) (p':num) (n1:num)
                 ==> (Q:num->bool) (p':num)) [17]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MULT_AC]),6,5,12,11,10,9,14,16;
            ((p:num) * (n1:num)) * (n2:num) = (p:num) * (n:num) /\
            (!(p':num).
                 (prime:num->bool) (p':num)
                 ==> (num_divides:num->num->bool) (p':num) (p:num) \/
                     (num_divides:num->num->bool) (p':num) (n1:num)
                 ==> (Q:num->bool) (p':num)) [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "n"),6,5,12,11,10,9,14,17;
            ((p:num) * (n1:num)) * (n2:num) = (p:num) * (n:num) /\
            (!(p':num).
                 (prime:num->bool) (p':num) /\
                 (num_divides:num->num->bool) (p':num)
                 ((p:num) * (n1:num))
                 ==> (Q:num->bool) (p':num)) /\
            (!(p:num).
                 (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) (p:num) (n2:num)
                 ==> ~(Q:num->bool) (p:num)) [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [IMP_CONJ; PRIME_DIVPROD_EQ]),6,5,12,11,10,9,14,18;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "p * n1:num"; parse_term "n2:num"]),6,5,12,11,10,9,14,19;
          ~(Q:num->bool) (p:num)
          ==> (?(n1:num) (n2:num).
                   (n1:num) * (n2:num) = (p:num) * (n:num) /\
                   (!(p:num).
                        (prime:num->bool) (p:num) /\
                        (num_divides:num->num->bool) (p:num) (n1:num)
                        ==> (Q:num->bool) (p:num)) /\
                   (!(p:num).
                        (prime:num->bool) (p:num) /\
                        (num_divides:num->num->bool) (p:num) (n2:num)
                        ==> ~(Q:num->bool) (p:num))) [20]
          proof
            assume ~(Q:num->bool) (p:num) [21];
            !(p':num).
                (prime:num->bool) (p':num)
                ==> (p':num) = (p:num) \/
                    (num_divides:num->num->bool) (p':num) (n2:num)
                ==> ~(Q:num->bool) (p':num) [22]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,12,11,10,9,21;
            !(p':num).
                (prime:num->bool) (p':num)
                ==> (num_divides:num->num->bool) (p':num) (p:num) \/
                    (num_divides:num->num->bool) (p':num) (n2:num)
                ==> ~(Q:num->bool) (p':num) [23]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [DIVIDES_PRIME_PRIME]),6,5,12,11,10,9,21,22;
            (n1:num) * (p:num) * (n2:num) =
            (p:num) * (n1:num) * (n2:num) /\
            (!(p':num).
                 (prime:num->bool) (p':num)
                 ==> (num_divides:num->num->bool) (p':num) (p:num) \/
                     (num_divides:num->num->bool) (p':num) (n2:num)
                 ==> ~(Q:num->bool) (p':num)) [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MULT_AC]),6,5,12,11,10,9,21,23;
            (n1:num) * (p:num) * (n2:num) = (p:num) * (n:num) /\
            (!(p':num).
                 (prime:num->bool) (p':num)
                 ==> (num_divides:num->num->bool) (p':num) (p:num) \/
                     (num_divides:num->num->bool) (p':num) (n2:num)
                 ==> ~(Q:num->bool) (p':num)) [25]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "n"),6,5,12,11,10,9,21,24;
            (n1:num) * (p:num) * (n2:num) = (p:num) * (n:num) /\
            (!(p:num).
                 (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) (p:num) (n1:num)
                 ==> (Q:num->bool) (p:num)) /\
            (!(p':num).
                 (prime:num->bool) (p':num) /\
                 (num_divides:num->num->bool) (p':num)
                 ((p:num) * (n2:num))
                 ==> ~(Q:num->bool) (p':num)) [26]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [IMP_CONJ; PRIME_DIVPROD_EQ]),6,5,12,11,10,9,21,25;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "n1:num"; parse_term "p * n2:num"]),6,5,12,11,10,9,21,26;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(Q:num->bool) p")),6,5,12,11,10,9,13,20;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT STRIP_TAC),6,5,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [MULT_EQ_0; LEFT_IMP_EXISTS_THM]),6,5,7;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),4;
  (~(1 = 0)
   ==> (!(p:num).
            (prime:num->bool) (p:num) /\ (p:num) = 1
            ==> (Q:num->bool) (p:num)) /\
       (!(p:num).
            (prime:num->bool) (p:num) /\ (p:num) = 1
            ==> ~(Q:num->bool) (p:num))) /\
  (!(p:num) (n:num).
       (prime:num->bool) (p:num) /\
       ~((n:num) = 0) /\
       (~((n:num) = 0)
        ==> (?(n1:num) (n2:num).
                 (n1:num) * (n2:num) = (n:num) /\
                 (!(p:num).
                      (prime:num->bool) (p:num) /\
                      (num_divides:num->num->bool) (p:num) (n1:num)
                      ==> (Q:num->bool) (p:num)) /\
                 (!(p:num).
                      (prime:num->bool) (p:num) /\
                      (num_divides:num->num->bool) (p:num) (n2:num)
                      ==> ~(Q:num->bool) (p:num))))
       ==> ~((p:num) * (n:num) = 0)
       ==> (?(n1:num) (n2:num).
                (n1:num) * (n2:num) = (p:num) * (n:num) /\
                (!(p:num).
                     (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n1:num)
                     ==> (Q:num->bool) (p:num)) /\
                (!(p:num).
                     (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n2:num)
                     ==> ~(Q:num->bool) (p:num)))) [27]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,3;
  (~(0 = 0)
   ==> (?(n1:num) (n2:num).
            (n1:num) * (n2:num) = 0 /\
            (!(p:num).
                 (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) (p:num) (n1:num)
                 ==> (Q:num->bool) (p:num)) /\
            (!(p:num).
                 (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) (p:num) (n2:num)
                 ==> ~(Q:num->bool) (p:num)))) /\
  (~(1 = 0)
   ==> (?(n1:num) (n2:num).
            (n1:num) * (n2:num) = 1 /\
            (!(p:num).
                 (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) (p:num) (n1:num)
                 ==> (Q:num->bool) (p:num)) /\
            (!(p:num).
                 (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) (p:num) (n2:num)
                 ==> ~(Q:num->bool) (p:num)))) /\
  (!(p:num) (n:num).
       (prime:num->bool) (p:num) /\
       ~((n:num) = 0) /\
       (~((n:num) = 0)
        ==> (?(n1:num) (n2:num).
                 (n1:num) * (n2:num) = (n:num) /\
                 (!(p:num).
                      (prime:num->bool) (p:num) /\
                      (num_divides:num->num->bool) (p:num) (n1:num)
                      ==> (Q:num->bool) (p:num)) /\
                 (!(p:num).
                      (prime:num->bool) (p:num) /\
                      (num_divides:num->num->bool) (p:num) (n2:num)
                      ==> ~(Q:num->bool) (p:num))))
       ==> ~((p:num) * (n:num) = 0)
       ==> (?(n1:num) (n2:num).
                (n1:num) * (n2:num) = (p:num) * (n:num) /\
                (!(p:num).
                     (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n1:num)
                     ==> (Q:num->bool) (p:num)) /\
                (!(p:num).
                     (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) (p:num) (n2:num)
                     ==> ~(Q:num->bool) (p:num)))) [28] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [MULT_EQ_1;
  GSYM CONJ_ASSOC;
  UNWIND_THM2;
  RIGHT_EXISTS_AND_THM;
  DIVIDES_ONE]),27;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC PRIME_FACTOR_INDUCT),28;
|miz}));;

let COPRIME_PAIR_DECOMP = Miz3_inline.prove
 (`!n1 n2 m.
        coprime(n1,n2) /\ ~(m = 0)
        ==> ?m1 m2. coprime(m1,n1) /\ coprime(m2,n2) /\
                    coprime(m1,m2) /\ m1 * m2 = m`,
  ("@binding:Library/prime.ml:963:4:COPRIME_PAIR_DECOMP:0", {miz|!(n1:num) (n2:num) (m:num).
    (num_coprime:num#num->bool) ((n1:num),(n2:num)) /\ ~((m:num) = 0)
    ==> (?(m1:num) (m2:num).
             (num_coprime:num#num->bool) ((m1:num),(n1:num)) /\
             (num_coprime:num#num->bool) ((m2:num),(n2:num)) /\
             (num_coprime:num#num->bool) ((m1:num),(m2:num)) /\
             (m1:num) * (m2:num) = (m:num)) [1]
proof
  !(n1:num) (n2:num) (m:num).
      ~((m:num) = 0)
      ==> (num_coprime:num#num->bool) ((n1:num),(n2:num))
      ==> (?(m1:num) (m2:num).
               (num_coprime:num#num->bool) ((m1:num),(n1:num)) /\
               (num_coprime:num#num->bool) ((m2:num),(n2:num)) /\
               (num_coprime:num#num->bool) ((m1:num),(m2:num)) /\
               (m1:num) * (m2:num) = (m:num)) [2]
  proof
    let n1 n2 m be num;
    assume ~((m:num) = 0) [3];
    assume (num_coprime:num#num->bool) ((n1:num),(n2:num)) [4];
    !(m1:num).
        (?(n2':num).
             (m1:num) * (n2':num) = (m:num) /\
             (!(p:num).
                  (prime:num->bool) (p:num) /\
                  (num_divides:num->num->bool) (p:num) (m1:num)
                  ==> (num_divides:num->num->bool) (p:num) (n2:num)) /\
             (!(p:num).
                  (prime:num->bool) (p:num) /\
                  (num_divides:num->num->bool) (p:num) (n2':num)
                  ==> ~(num_divides:num->num->bool) (p:num) (n2:num)))
        ==> (?(m2:num).
                 (num_coprime:num#num->bool) ((m1:num),(n1:num)) /\
                 (num_coprime:num#num->bool) ((m2:num),(n2:num)) /\
                 (num_coprime:num#num->bool) ((m1:num),(m2:num)) /\
                 (m1:num) * (m2:num) = (m:num)) [5]
    proof
      let m1 be num;
      !(m2:num).
          (m1:num) * (m2:num) = (m:num) /\
          (!(p:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (m1:num)
               ==> (num_divides:num->num->bool) (p:num) (n2:num)) /\
          (!(p:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (m2:num)
               ==> ~(num_divides:num->num->bool) (p:num) (n2:num))
          ==> (num_coprime:num#num->bool) ((m1:num),(n1:num)) /\
              (num_coprime:num#num->bool) ((m2:num),(n2:num)) /\
              (num_coprime:num#num->bool) ((m1:num),(m2:num)) /\
              (m1:num) * (m2:num) = (m:num) [6]
      proof
        let m2 be num;
        (!(p:num).
             ~((prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n1:num) /\
               (num_divides:num->num->bool) (p:num) (n2:num)))
        ==> ~((m:num) = 0)
        ==> (m1:num) * (m2:num) = (m:num) /\
            (!(p:num).
                 (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) (p:num) (m1:num)
                 ==> (num_divides:num->num->bool) (p:num) (n2:num)) /\
            (!(p:num).
                 (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) (p:num) (m2:num)
                 ==> ~(num_divides:num->num->bool) (p:num) (n2:num))
        ==> (!(p:num).
                 ~((prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (m1:num) /\
                   (num_divides:num->num->bool) (p:num) (n1:num))) /\
            (!(p:num).
                 ~((prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (m2:num) /\
                   (num_divides:num->num->bool) (p:num) (n2:num))) /\
            (!(p:num).
                 ~((prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (m1:num) /\
                   (num_divides:num->num->bool) (p:num) (m2:num))) /\
            (m1:num) * (m2:num) = (m:num) [7] by MESON_TAC [];
        (num_coprime:num#num->bool) ((n1:num),(n2:num))
        ==> ~((m:num) = 0)
        ==> (m1:num) * (m2:num) = (m:num) /\
            (!(p:num).
                 (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) (p:num) (m1:num)
                 ==> (num_divides:num->num->bool) (p:num) (n2:num)) /\
            (!(p:num).
                 (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) (p:num) (m2:num)
                 ==> ~(num_divides:num->num->bool) (p:num) (n2:num))
        ==> (num_coprime:num#num->bool) ((m1:num),(n1:num)) /\
            (num_coprime:num#num->bool) ((m2:num),(n2:num)) /\
            (num_coprime:num#num->bool) ((m1:num),(m2:num)) /\
            (m1:num) * (m2:num) = (m:num) [8]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COPRIME_PRIME_EQ]),7;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),4,3,8;
      !(n2':num).
          (m1:num) * (n2':num) = (m:num) /\
          (!(p:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (m1:num)
               ==> (num_divides:num->num->bool) (p:num) (n2:num)) /\
          (!(p:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n2':num)
               ==> ~(num_divides:num->num->bool) (p:num) (n2:num))
          ==> (num_coprime:num#num->bool) ((m1:num),(n1:num)) /\
              (num_coprime:num#num->bool) ((n2':num),(n2:num)) /\
              (num_coprime:num#num->bool) ((m1:num),(n2':num)) /\
              (m1:num) * (n2':num) = (m:num) [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "m2:num")),4,3,6;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),4,3,9;
    !(n1':num).
        (?(n2':num).
             (n1':num) * (n2':num) = (m:num) /\
             (!(p:num).
                  (prime:num->bool) (p:num) /\
                  (num_divides:num->num->bool) (p:num) (n1':num)
                  ==> (num_divides:num->num->bool) (p:num) (n2:num)) /\
             (!(p:num).
                  (prime:num->bool) (p:num) /\
                  (num_divides:num->num->bool) (p:num) (n2':num)
                  ==> ~(num_divides:num->num->bool) (p:num) (n2:num)))
        ==> (?(m2:num).
                 (num_coprime:num#num->bool) ((n1':num),(n1:num)) /\
                 (num_coprime:num#num->bool) ((m2:num),(n2:num)) /\
                 (num_coprime:num#num->bool) ((n1':num),(m2:num)) /\
                 (n1':num) * (m2:num) = (m:num)) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "m1:num")),4,3,5;
    (?(n1:num) (n2':num).
         (n1:num) * (n2':num) = (m:num) /\
         (!(p:num).
              (prime:num->bool) (p:num) /\
              (num_divides:num->num->bool) (p:num) (n1:num)
              ==> (num_divides:num->num->bool) (p:num) (n2:num)) /\
         (!(p:num).
              (prime:num->bool) (p:num) /\
              (num_divides:num->num->bool) (p:num) (n2':num)
              ==> ~(num_divides:num->num->bool) (p:num) (n2:num)))
    ==> (?(m1:num) (m2:num).
             (num_coprime:num#num->bool) ((m1:num),(n1:num)) /\
             (num_coprime:num#num->bool) ((m2:num),(n2:num)) /\
             (num_coprime:num#num->bool) ((m1:num),(m2:num)) /\
             (m1:num) * (m2:num) = (m:num)) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),4,3,10;
    (~((m:num) = 0)
     ==> (?(n1:num) (n2':num).
              (n1:num) * (n2':num) = (m:num) /\
              (!(p:num).
                   (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (n1:num)
                   ==> (\(p:num).
                            (num_divides:num->num->bool) (p:num)
                            (n2:num))
                       (p:num)) /\
              (!(p:num).
                   (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (n2':num)
                   ==> ~(\(p:num).
                             (num_divides:num->num->bool) (p:num)
                             (n2:num))
                        (p:num))))
    ==> (?(m1:num) (m2:num).
             (num_coprime:num#num->bool) ((m1:num),(n1:num)) /\
             (num_coprime:num#num->bool) ((m2:num),(n2:num)) /\
             (num_coprime:num#num->bool) ((m1:num),(m2:num)) /\
             (m1:num) * (m2:num) = (m:num)) [12]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [])),4,3,11;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (SPECL [parse_term "\\p:num. p divides n2"; parse_term "m:num"]
     PRIME_FACTOR_PARTITION)),4,3,12;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let EXP_MULT_EXISTS = Miz3_inline.prove
 (`!m n p k. ~(m = 0) /\ m EXP k * n = p EXP k ==> ?q. n = q EXP k`,
  ("@binding:Library/prime.ml:976:4:EXP_MULT_EXISTS:0", {miz|!(m:num) (n:num) (p:num) (k:num).
    ~((m:num) = 0) /\
    (m:num) EXP (k:num) * (n:num) = (p:num) EXP (k:num)
    ==> (?(q:num). (n:num) = (q:num) EXP (k:num)) [1]
proof
  !(m:num) (p:num) (n:num) (k:num).
      ~((m:num) = 0) /\
      (m:num) EXP (k:num) * (n:num) = (p:num) EXP (k:num)
      ==> (?(q:num). (n:num) = (q:num) EXP (k:num)) [2]
  proof
    let m p n k be num;
    (k:num) = 0
    ==> ~((m:num) = 0) /\
        (m:num) EXP (k:num) * (n:num) = (p:num) EXP (k:num)
    ==> (?(q:num). (n:num) = (q:num) EXP (k:num)) [3]
    proof
      assume (k:num) = 0 [4];
      ~((m:num) = 0) /\ (n:num) = 1 ==> (n:num) = 1 [5]
        by MIZ3_HOL_CONTEXT [""] (STRIP_TAC),4;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [EXP; MULT_CLAUSES]),4,5;
    ~((k:num) = 0)
    ==> ~((m:num) = 0) /\
        (m:num) EXP (k:num) * (n:num) = (p:num) EXP (k:num)
    ==> (?(q:num). (n:num) = (q:num) EXP (k:num)) [6]
    proof
      assume ~((k:num) = 0) [7];
      (m:num) EXP (k:num) * (n:num) = (p:num) EXP (k:num)
      ==> ~((m:num) = 0)
      ==> (?(q:num). (n:num) = (q:num) EXP (k:num)) [8]
      proof
        assume (m:num) EXP (k:num) * (n:num) = (p:num) EXP (k:num) [9];
        assume ~((m:num) = 0) [10];
        (num_divides:num->num->bool) ((m:num) EXP (k:num))
        ((p:num) EXP (k:num)) [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [divides; MULT_SYM]),7,10,9;
        !(x:num).
            (m:num) EXP (k:num) * (n:num) =
            ((m:num) * (x:num)) EXP (k:num)
            ==> (?(q:num). (n:num) = (q:num) EXP (k:num)) [12]
        proof
          let x be num;
          assume (m:num) EXP (k:num) * (n:num) =
                 ((m:num) * (x:num)) EXP (k:num) [13];
          (x:num) EXP (k:num) = (n:num)
          ==> (?(q:num). (n:num) = (q:num) EXP (k:num)) [14]
            by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),7,10;
          ((m:num) * (x:num)) EXP (k:num) =
          (m:num) EXP (k:num) * (n:num)
          ==> (?(q:num). (n:num) = (q:num) EXP (k:num)) [15]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [MULT_EXP; GSYM MULT_ASSOC; EQ_MULT_LCANCEL; EXP_EQ_0]),7,10,14;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC SYM)),7,10,13,15;
        (?(x:num). (p:num) = (m:num) * (x:num))
        ==> (?(q:num). (n:num) = (q:num) EXP (k:num)) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (CHOOSE_THEN SUBST_ALL_TAC)),7,10,9,12;
        (num_divides:num->num->bool) (m:num) (p:num)
        ==> (?(q:num). (n:num) = (q:num) EXP (k:num)) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [divides]),7,10,9,16;
        ((num_divides:num->num->bool) ((m:num) EXP (k:num))
         ((p:num) EXP (k:num))
         ==> (num_divides:num->num->bool) (m:num) (p:num))
        ==> (?(q:num). (n:num) = (q:num) EXP (k:num)) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ANTS_TAC),7,10,9,11,17;
        ((num_divides:num->num->bool) ((m:num) EXP (k:num))
         ((p:num) EXP (k:num)) /\
         ~((k:num) = 0)
         ==> (num_divides:num->num->bool) (m:num) (p:num))
        ==> (?(q:num). (n:num) = (q:num) EXP (k:num)) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),7,10,9,18;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "k:num"; parse_term "m:num"; parse_term "p:num"]
     DIVIDES_EXP2_REV)),7,10,9,19;
      ~((m:num) = 0) /\
      (m:num) EXP (k:num) * (n:num) = (p:num) EXP (k:num)
      ==> (?(q:num). (n:num) = (q:num) EXP (k:num)) [20]
        by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),7,8;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [EXP; MULT_CLAUSES]),7,20;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "k = 0")),3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let COPRIME_POW = Miz3_inline.prove
 (`!n a b c. coprime(a,b) /\ a * b = c EXP n
             ==> ?r s. a = r EXP n /\ b = s EXP n`,
  ("@binding:Library/prime.ml:988:4:COPRIME_POW:0", {miz|!(n:num) (a:num) (b:num) (c:num).
    (num_coprime:num#num->bool) ((a:num),(b:num)) /\
    (a:num) * (b:num) = (c:num) EXP (n:num)
    ==> (?(r:num) (s:num).
             (a:num) = (r:num) EXP (n:num) /\
             (b:num) = (s:num) EXP (n:num)) [1]
proof
  let n be num;
  (n:num) = 0
  ==> (!(c:num) (a:num) (b:num).
           (num_coprime:num#num->bool) ((a:num),(b:num)) /\
           (a:num) * (b:num) = (c:num) EXP (n:num)
           ==> (?(r:num) (s:num).
                    (a:num) = (r:num) EXP (n:num) /\
                    (b:num) = (s:num) EXP (n:num))) [2]
  proof
    assume (n:num) = 0 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [EXP; MULT_EQ_1]),3;
  ~((n:num) = 0)
  ==> (!(c:num) (a:num) (b:num).
           (num_coprime:num#num->bool) ((a:num),(b:num)) /\
           (a:num) * (b:num) = (c:num) EXP (n:num)
           ==> (?(r:num) (s:num).
                    (a:num) = (r:num) EXP (n:num) /\
                    (b:num) = (s:num) EXP (n:num))) [4]
  proof
    assume ~((n:num) = 0) [5];
    !(a:num) (b:num).
        (num_coprime:num#num->bool) ((a:num),(b:num)) /\
        ((a:num) = 0 \/ (b:num) = 0)
        ==> (?(r:num) (s:num).
                 (a:num) = (r:num) EXP (n:num) /\
                 (b:num) = (s:num) EXP (n:num)) [6]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [COPRIME_0; EXP_ZERO; COPRIME_0; EXP_ONE]),5;
    !(a:num) (b:num).
        (num_coprime:num#num->bool) ((a:num),(b:num)) /\
        (a:num) * (b:num) = 0 EXP (n:num)
        ==> (?(r:num) (s:num).
                 (a:num) = (r:num) EXP (n:num) /\
                 (b:num) = (s:num) EXP (n:num)) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [EXP_ZERO; MULT_EQ_0]),5,6;
    !(a:num) (b:num).
        (num_coprime:num#num->bool) ((a:num),(b:num)) /\
        (a:num) = 1 /\
        (b:num) = 1
        ==> (?(r:num) (s:num).
                 1 = (r:num) EXP (n:num) /\ 1 = (s:num) EXP (n:num)) [8]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC [EXP_ONE]),5;
    !(a:num) (b:num).
        (num_coprime:num#num->bool) ((a:num),(b:num)) /\
        (a:num) * (b:num) = 1 EXP (n:num)
        ==> (?(r:num) (s:num).
                 (a:num) = (r:num) EXP (n:num) /\
                 (b:num) = (s:num) EXP (n:num)) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [EXP_ONE; MULT_EQ_1]),5,8;
    !(c:num) (p:num) (a:num) (b:num).
        (a:num) * (b:num) = (p:num) EXP (n:num) * (c:num) EXP (n:num)
        ==> (num_coprime:num#num->bool) ((a:num),(b:num))
        ==> (!(a:num) (b:num).
                 (num_coprime:num#num->bool) ((a:num),(b:num)) /\
                 (a:num) * (b:num) = (c:num) EXP (n:num)
                 ==> (?(r:num) (s:num).
                          (a:num) = (r:num) EXP (n:num) /\
                          (b:num) = (s:num) EXP (n:num)))
        ==> ~((c:num) = 0)
        ==> (prime:num->bool) (p:num)
        ==> (?(r:num) (s:num).
                 (a:num) = (r:num) EXP (n:num) /\
                 (b:num) = (s:num) EXP (n:num)) [10]
    proof
      let c p a b be num;
      assume (a:num) * (b:num) =
             (p:num) EXP (n:num) * (c:num) EXP (n:num) [11];
      assume (num_coprime:num#num->bool) ((a:num),(b:num)) [12];
      assume !(a:num) (b:num).
                 (num_coprime:num#num->bool) ((a:num),(b:num)) /\
                 (a:num) * (b:num) = (c:num) EXP (n:num)
                 ==> (?(r:num) (s:num).
                          (a:num) = (r:num) EXP (n:num) /\
                          (b:num) = (s:num) EXP (n:num)) [13];
      assume ~((c:num) = 0) [14];
      assume (prime:num->bool) (p:num) [15];
      (num_divides:num->num->bool) ((p:num) EXP (n:num)) (a:num) \/
      (num_divides:num->num->bool) ((p:num) EXP (n:num)) (b:num) [16]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_DIVPROD_POW; divides]),5,15,14,13,12,11;
      !(d:num).
          ((p:num) EXP (n:num) * (d:num)) * (b:num) =
          (p:num) EXP (n:num) * (c:num) EXP (n:num)
          ==> (num_coprime:num#num->bool)
              ((p:num) EXP (n:num) * (d:num),(b:num))
          ==> (?(r:num) (s:num).
                   (p:num) EXP (n:num) * (d:num) = (r:num) EXP (n:num) /\
                   (b:num) = (s:num) EXP (n:num)) [17]
      proof
        let d be num;
        assume ((p:num) EXP (n:num) * (d:num)) * (b:num) =
               (p:num) EXP (n:num) * (c:num) EXP (n:num) [18];
        assume (num_coprime:num#num->bool)
               ((p:num) EXP (n:num) * (d:num),(b:num)) [19];
        (num_coprime:num#num->bool) ((b:num),(d:num))
        ==> (num_coprime:num#num->bool) ((b:num),(p:num))
        ==> (?(r:num) (s:num).
                 (p:num) EXP (n:num) * (d:num) = (r:num) EXP (n:num) /\
                 (b:num) = (s:num) EXP (n:num)) [20]
        proof
          assume (num_coprime:num#num->bool) ((b:num),(d:num)) [21];
          assume (num_coprime:num#num->bool) ((b:num),(p:num)) [22];
          ((b:num) * (d:num) = (c:num) EXP (n:num)
           ==> (?(r:num) (s:num).
                    (b:num) = (r:num) EXP (n:num) /\
                    (d:num) = (s:num) EXP (n:num)))
          ==> (?(r:num) (s:num).
                   (p:num) EXP (n:num) * (d:num) = (r:num) EXP (n:num) /\
                   (b:num) = (s:num) EXP (n:num)) [23]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (thenl_ ANTS_TAC
  [then_
     (then_
        (then_
           (then_
              (MATCH_MP_TAC
                 (NUM_RING
                    (parse_term "!p. ~(p = 0) /\\ a * p = b * p ==> a = b")))
              (EXISTS_TAC (parse_term "p EXP n")))
           (ASM_SIMP_TAC [EXP_EQ_0; PRIME_IMP_NZ]))
        (FIRST_X_ASSUM ((o) MP_TAC SYM))) (CONV_TAC NUM_RING);
  then_ (then_ STRIP_TAC (ASM_REWRITE_TAC [GSYM MULT_EXP])) (MESON_TAC [])]),5,15,14,18,22,21;
          ((num_coprime:num#num->bool) ((b:num),(d:num)) /\
           (b:num) * (d:num) = (c:num) EXP (n:num)
           ==> (?(r:num) (s:num).
                    (b:num) = (r:num) EXP (n:num) /\
                    (d:num) = (s:num) EXP (n:num)))
          ==> (?(r:num) (s:num).
                   (p:num) EXP (n:num) * (d:num) = (r:num) EXP (n:num) /\
                   (b:num) = (s:num) EXP (n:num)) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,15,14,18,22,21,23;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPECL [parse_term "b:num"; parse_term "d:num"]))),5,15,14,13,18,22,21,24;
        (num_coprime:num#num->bool) ((b:num),(p:num)) /\
        (num_coprime:num#num->bool) ((b:num),(d:num))
        ==> (?(r:num) (s:num).
                 (p:num) EXP (n:num) * (d:num) = (r:num) EXP (n:num) /\
                 (b:num) = (s:num) EXP (n:num)) [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),5,15,14,13,18,20;
        (num_coprime:num#num->bool)
        ((b:num),(p:num) EXP (n:num) * (d:num))
        ==> (?(r:num) (s:num).
                 (p:num) EXP (n:num) * (d:num) = (r:num) EXP (n:num) /\
                 (b:num) = (s:num) EXP (n:num)) [26]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [COPRIME_RMUL; COPRIME_LMUL; COPRIME_LEXP; COPRIME_REXP]),5,15,14,13,18,25;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [COPRIME_SYM]))),5,15,14,13,19,18,26;
      !(d:num).
          (a:num) * (p:num) EXP (n:num) * (d:num) =
          (p:num) EXP (n:num) * (c:num) EXP (n:num)
          ==> (num_coprime:num#num->bool)
              ((a:num),(p:num) EXP (n:num) * (d:num))
          ==> (?(r:num) (s:num).
                   (a:num) = (r:num) EXP (n:num) /\
                   (p:num) EXP (n:num) * (d:num) = (s:num) EXP (n:num)) [27]
      proof
        let d be num;
        assume (a:num) * (p:num) EXP (n:num) * (d:num) =
               (p:num) EXP (n:num) * (c:num) EXP (n:num) [28];
        assume (num_coprime:num#num->bool)
               ((a:num),(p:num) EXP (n:num) * (d:num)) [29];
        (num_coprime:num#num->bool) ((d:num),(a:num))
        ==> (num_coprime:num#num->bool) ((p:num),(a:num))
        ==> (?(r:num) (s:num).
                 (a:num) = (r:num) EXP (n:num) /\
                 (p:num) EXP (n:num) * (d:num) = (s:num) EXP (n:num)) [30]
        proof
          assume (num_coprime:num#num->bool) ((d:num),(a:num)) [31];
          assume (num_coprime:num#num->bool) ((p:num),(a:num)) [32];
          ((d:num) * (a:num) = (c:num) EXP (n:num)
           ==> (?(r:num) (s:num).
                    (d:num) = (r:num) EXP (n:num) /\
                    (a:num) = (s:num) EXP (n:num)))
          ==> (?(r:num) (s:num).
                   (a:num) = (r:num) EXP (n:num) /\
                   (p:num) EXP (n:num) * (d:num) = (s:num) EXP (n:num)) [33]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (thenl_ ANTS_TAC
  [then_
     (then_
        (then_
           (then_
              (MATCH_MP_TAC
                 (NUM_RING
                    (parse_term "!p. ~(p = 0) /\\ a * p = b * p ==> a = b")))
              (EXISTS_TAC (parse_term "p EXP n")))
           (ASM_SIMP_TAC [EXP_EQ_0; PRIME_IMP_NZ]))
        (FIRST_X_ASSUM ((o) MP_TAC SYM))) (CONV_TAC NUM_RING);
  then_ (then_ STRIP_TAC (ASM_REWRITE_TAC [GSYM MULT_EXP])) (MESON_TAC [])]),5,15,14,28,32,31;
          ((num_coprime:num#num->bool) ((d:num),(a:num)) /\
           (d:num) * (a:num) = (c:num) EXP (n:num)
           ==> (?(r:num) (s:num).
                    (d:num) = (r:num) EXP (n:num) /\
                    (a:num) = (s:num) EXP (n:num)))
          ==> (?(r:num) (s:num).
                   (a:num) = (r:num) EXP (n:num) /\
                   (p:num) EXP (n:num) * (d:num) = (s:num) EXP (n:num)) [34]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,15,14,28,32,31,33;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPECL [parse_term "d:num"; parse_term "a:num"]))),5,15,14,13,28,32,31,34;
        (num_coprime:num#num->bool) ((p:num),(a:num)) /\
        (num_coprime:num#num->bool) ((d:num),(a:num))
        ==> (?(r:num) (s:num).
                 (a:num) = (r:num) EXP (n:num) /\
                 (p:num) EXP (n:num) * (d:num) = (s:num) EXP (n:num)) [35]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),5,15,14,13,28,30;
        (num_coprime:num#num->bool)
        ((p:num) EXP (n:num) * (d:num),(a:num))
        ==> (?(r:num) (s:num).
                 (a:num) = (r:num) EXP (n:num) /\
                 (p:num) EXP (n:num) * (d:num) = (s:num) EXP (n:num)) [36]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [COPRIME_RMUL; COPRIME_LMUL; COPRIME_LEXP; COPRIME_REXP]),5,15,14,13,28,35;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [COPRIME_SYM]))),5,15,14,13,29,28,36;
      (?(x:num). (a:num) = (p:num) EXP (n:num) * (x:num)) \/
      (?(x:num). (b:num) = (p:num) EXP (n:num) * (x:num))
      ==> (?(r:num) (s:num).
               (a:num) = (r:num) EXP (n:num) /\
               (b:num) = (s:num) EXP (n:num)) [37]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (DISCH_THEN
  (DISJ_CASES_THEN (X_CHOOSE_THEN (parse_term "d:num") SUBST_ALL_TAC))),5,15,14,13,12,11,17,27;
      (num_divides:num->num->bool) ((p:num) EXP (n:num)) (a:num) \/
      (num_divides:num->num->bool) ((p:num) EXP (n:num)) (b:num)
      ==> (?(r:num) (s:num).
               (a:num) = (r:num) EXP (n:num) /\
               (b:num) = (s:num) EXP (n:num)) [38]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [divides]),5,15,14,13,12,11,37;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "p EXP n divides a \\/ p EXP n divides b") MP_TAC),5,15,14,13,12,11,16,38;
    !(p:num) (c:num).
        (prime:num->bool) (p:num) /\
        ~((c:num) = 0) /\
        (!(a:num) (b:num).
             (num_coprime:num#num->bool) ((a:num),(b:num)) /\
             (a:num) * (b:num) = (c:num) EXP (n:num)
             ==> (?(r:num) (s:num).
                      (a:num) = (r:num) EXP (n:num) /\
                      (b:num) = (s:num) EXP (n:num)))
        ==> (!(a:num) (b:num).
                 (num_coprime:num#num->bool) ((a:num),(b:num)) /\
                 (a:num) * (b:num) =
                 (p:num) EXP (n:num) * (c:num) EXP (n:num)
                 ==> (?(r:num) (s:num).
                          (a:num) = (r:num) EXP (n:num) /\
                          (b:num) = (s:num) EXP (n:num))) [39]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),5,10;
    !(p:num) (c:num).
        (prime:num->bool) (p:num) /\
        ~((c:num) = 0) /\
        (!(a:num) (b:num).
             (num_coprime:num#num->bool) ((a:num),(b:num)) /\
             (a:num) * (b:num) = (c:num) EXP (n:num)
             ==> (?(r:num) (s:num).
                      (a:num) = (r:num) EXP (n:num) /\
                      (b:num) = (s:num) EXP (n:num)))
        ==> (!(a:num) (b:num).
                 (num_coprime:num#num->bool) ((a:num),(b:num)) /\
                 (a:num) * (b:num) = ((p:num) * (c:num)) EXP (n:num)
                 ==> (?(r:num) (s:num).
                          (a:num) = (r:num) EXP (n:num) /\
                          (b:num) = (s:num) EXP (n:num))) [40]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MULT_EXP]),5,39;
    (!(a:num) (b:num).
         (num_coprime:num#num->bool) ((a:num),(b:num)) /\
         (a:num) * (b:num) = 0 EXP (n:num)
         ==> (?(r:num) (s:num).
                  (a:num) = (r:num) EXP (n:num) /\
                  (b:num) = (s:num) EXP (n:num))) /\
    (!(a:num) (b:num).
         (num_coprime:num#num->bool) ((a:num),(b:num)) /\
         (a:num) * (b:num) = 1 EXP (n:num)
         ==> (?(r:num) (s:num).
                  (a:num) = (r:num) EXP (n:num) /\
                  (b:num) = (s:num) EXP (n:num))) /\
    (!(p:num) (c:num).
         (prime:num->bool) (p:num) /\
         ~((c:num) = 0) /\
         (!(a:num) (b:num).
              (num_coprime:num#num->bool) ((a:num),(b:num)) /\
              (a:num) * (b:num) = (c:num) EXP (n:num)
              ==> (?(r:num) (s:num).
                       (a:num) = (r:num) EXP (n:num) /\
                       (b:num) = (s:num) EXP (n:num)))
         ==> (!(a:num) (b:num).
                  (num_coprime:num#num->bool) ((a:num),(b:num)) /\
                  (a:num) * (b:num) = ((p:num) * (c:num)) EXP (n:num)
                  ==> (?(r:num) (s:num).
                           (a:num) = (r:num) EXP (n:num) /\
                           (b:num) = (s:num) EXP (n:num)))) [41]
      by MIZ3_HOL_BRANCHES [""] 3 (REPEAT CONJ_TAC),5,7,9,40;
    !(c:num) (a:num) (b:num).
        (num_coprime:num#num->bool) ((a:num),(b:num)) /\
        (a:num) * (b:num) = (c:num) EXP (n:num)
        ==> (?(r:num) (s:num).
                 (a:num) = (r:num) EXP (n:num) /\
                 (b:num) = (s:num) EXP (n:num)) [42]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC PRIME_FACTOR_INDUCT),5,41;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [EXP; MULT_EQ_1]),5,42;
  !(c:num) (a:num) (b:num).
      (num_coprime:num#num->bool) ((a:num),(b:num)) /\
      (a:num) * (b:num) = (c:num) EXP (n:num)
      ==> (?(r:num) (s:num).
               (a:num) = (r:num) EXP (n:num) /\
               (b:num) = (s:num) EXP (n:num)) [43]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),2,4;
  !(a:num) (c:num) (b:num).
      (num_coprime:num#num->bool) ((a:num),(b:num)) /\
      (a:num) * (b:num) = (c:num) EXP (n:num)
      ==> (?(r:num) (s:num).
               (a:num) = (r:num) EXP (n:num) /\
               (b:num) = (s:num) EXP (n:num)) [44]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC I [SWAP_FORALL_THM]),43;
qed
  by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC BINDER_CONV [SWAP_FORALL_THM]),44;
|miz}));;

let PRIME_EXP = Miz3_inline.prove
 (`!p n. prime(p EXP n) <=> prime(p) /\ (n = 1)`,
  ("@binding:Library/prime.ml:1015:4:PRIME_EXP:0", {miz|!(p:num) (n:num).
    (prime:num->bool) ((p:num) EXP (n:num)) =
    ((prime:num->bool) (p:num) /\ (n:num) = 1) [1]
proof
  let p be num;
  (prime:num->bool) ((p:num) EXP 0) =
  ((prime:num->bool) (p:num) /\ 0 = 1) [2]
    by REWRITE_TAC [EXP; PRIME_1; ARITH_EQ];
  !(n:num).
      (prime:num->bool) ((p:num) EXP (n:num)) =
      ((prime:num->bool) (p:num) /\ (n:num) = 1)
      ==> (prime:num->bool) ((p:num) EXP (SUC:num->num) (n:num)) =
          ((prime:num->bool) (p:num) /\ (SUC:num->num) (n:num) = 1) [3]
  proof
    let n be num;
    assume (prime:num->bool) ((p:num) EXP (n:num)) =
           ((prime:num->bool) (p:num) /\ (n:num) = 1) [4];
    (p:num) = 0
    ==> (!(n:num).
             (prime:num->bool) ((p:num) * (p:num) EXP (n:num)) =
             ((prime:num->bool) (p:num) /\ (SUC:num->num) (n:num) = 1)) [5]
    proof
      assume (p:num) = 0 [6];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [PRIME_0; EXP; MULT_CLAUSES]),6;
    ~((p:num) = 0)
    ==> (!(n:num).
             (prime:num->bool) ((p:num) * (p:num) EXP (n:num)) =
             ((prime:num->bool) (p:num) /\ (SUC:num->num) (n:num) = 1)) [7]
    proof
      assume ~((p:num) = 0) [8];
      (prime:num->bool) ((p:num) * (p:num) EXP 0) =
      ((prime:num->bool) (p:num) /\ (SUC:num->num) 0 = 1) [9]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [ARITH; EXP_1; EXP; MULT_CLAUSES]),8;
      !(n:num).
          (prime:num->bool) ((p:num) * (p:num) EXP (n:num)) =
          ((prime:num->bool) (p:num) /\ (SUC:num->num) (n:num) = 1)
          ==> (prime:num->bool)
              ((p:num) * (p:num) EXP (SUC:num->num) (n:num)) =
              ((prime:num->bool) (p:num) /\
               (SUC:num->num) ((SUC:num->num) (n:num)) = 1) [10]
      proof
        let n be num;
        assume (prime:num->bool) ((p:num) * (p:num) EXP (n:num)) =
               ((prime:num->bool) (p:num) /\
                (SUC:num->num) (n:num) = 1) [11];
        (p:num) = 1
        ==> (p:num) = 1 /\ (p:num) = 1 /\ ((p:num) = 1 \/ (n:num) = 0) \/
            ~(!(x:num).
                  (num_divides:num->num->bool) (x:num)
                  ((p:num) * (p:num) * (p:num) EXP (n:num))
                  ==> (x:num) = 1 \/
                      (x:num) = (p:num) * (p:num) * (p:num) EXP (n:num)) [12]
        proof
          assume (p:num) = 1 [13];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [NOT_IMP; DE_MORGAN_THM]),8,11,13;
        ~((p:num) = 1)
        ==> (p:num) = 1 /\ (p:num) = 1 /\ ((p:num) = 1 \/ (n:num) = 0) \/
            ~(!(x:num).
                  (num_divides:num->num->bool) (x:num)
                  ((p:num) * (p:num) * (p:num) EXP (n:num))
                  ==> (x:num) = 1 \/
                      (x:num) = (p:num) * (p:num) * (p:num) EXP (n:num)) [14]
        proof
          assume ~((p:num) = 1) [15];
          (num_divides:num->num->bool) (p:num)
          ((p:num) * (p:num) * (p:num) EXP (n:num)) [16]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC [EXP; divides]),8,11,15;
          ~((p:num) = 1)
          ==> ~((p:num) = 0)
          ==> 2 <= (p:num) /\
              1 < (SUC:num->num) ((SUC:num->num) (n:num)) [17]
            by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),11;
          2 <= (p:num) /\ 1 < (SUC:num->num) ((SUC:num->num) (n:num)) [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC [parse_term "~(p = 0)"; parse_term "~(p = 1)"]),8,11,15,17;
          (p:num) EXP 1 <
          (p:num) EXP (SUC:num->num) ((SUC:num->num) (n:num)) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [LT_EXP; ARITH_EQ]),8,11,15,18;
          (p:num) EXP 1 < (p:num) * (p:num) * (p:num) EXP (n:num) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM (CONJUNCT2 EXP)]),8,11,15,19;
          (p:num) < (p:num) * (p:num) * (p:num) EXP (n:num) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1]),8,11,15,20;
          ~((p:num) = (p:num) * (p:num) * (p:num) EXP (n:num)) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "p < pn:num ==> ~(p = pn)"))),8,11,15,21;
          (num_divides:num->num->bool) (p:num)
          ((p:num) * (p:num) * (p:num) EXP (n:num)) /\
          ~((p:num) = (p:num) * (p:num) * (p:num) EXP (n:num)) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),8,11,15,16,22;
          ((num_divides:num->num->bool) (p:num)
           ((p:num) * (p:num) * (p:num) EXP (n:num))
           ==> (p:num) = 1 \/
               (p:num) = (p:num) * (p:num) * (p:num) EXP (n:num))
          ==> (F:bool) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [NOT_IMP]),8,11,15,23;
          ~(!(x:num).
                (num_divides:num->num->bool) (x:num)
                ((p:num) * (p:num) * (p:num) EXP (n:num))
                ==> (x:num) = 1 \/
                    (x:num) = (p:num) * (p:num) * (p:num) EXP (n:num)) [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "p:num")))),8,11,15,24;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [NOT_IMP; DE_MORGAN_THM]),8,11,15,25;
        (p:num) = 1 /\ (p:num) = 1 /\ ((p:num) = 1 \/ (n:num) = 0) \/
        ~(!(x:num).
              (num_divides:num->num->bool) (x:num)
              ((p:num) * (p:num) * (p:num) EXP (n:num))
              ==> (x:num) = 1 \/
                  (x:num) = (p:num) * (p:num) * (p:num) EXP (n:num)) [26]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "p = 1")),8,11,12,14;
        (p:num) * (p:num) * (p:num) EXP (n:num) = 1 \/
        ~(!(x:num).
              (num_divides:num->num->bool) (x:num)
              ((p:num) * (p:num) * (p:num) EXP (n:num))
              ==> (x:num) = 1 \/
                  (x:num) = (p:num) * (p:num) * (p:num) EXP (n:num)) [27]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [MULT_EQ_1; EXP_EQ_1]),8,11,26;
        ~(prime:num->bool) ((p:num) * (p:num) * (p:num) EXP (n:num)) [28]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [prime; DE_MORGAN_THM]),8,11,27;
        (prime:num->bool) ((p:num) * (p:num) * (p:num) EXP (n:num)) =
        ((prime:num->bool) (p:num) /\
         (SUC:num->num) ((SUC:num->num) (n:num)) = 1) [29]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "~(SUC(SUC n) = 1)")]),8,11,28;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ARITH; EXP_1; EXP; MULT_CLAUSES]),8,11,29;
      !(n:num).
          (prime:num->bool) ((p:num) * (p:num) EXP (n:num)) =
          ((prime:num->bool) (p:num) /\ (SUC:num->num) (n:num) = 1) [30]
        by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),8,9,10;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),8,30;
    !(n:num).
        (prime:num->bool) ((p:num) * (p:num) EXP (n:num)) =
        ((prime:num->bool) (p:num) /\ (SUC:num->num) (n:num) = 1) [31]
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "p = 0")),5,7;
    (prime:num->bool) ((p:num) * (p:num) EXP (n:num)) =
    ((prime:num->bool) (p:num) /\ (SUC:num->num) (n:num) = 1) [32]
      by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),31;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXP; PRIME_1; ARITH_EQ]),4,32;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let PRIME_POWER_MULT = Miz3_inline.prove
 (`!k x y p. prime p /\ (x * y = p EXP k)
           ==> ?i j. (x = p EXP i) /\ (y = p EXP j)`,
  ("@binding:Library/prime.ml:1034:4:PRIME_POWER_MULT:0", {miz|!(k:num) (x:num) (y:num) (p:num).
    (prime:num->bool) (p:num) /\
    (x:num) * (y:num) = (p:num) EXP (k:num)
    ==> (?(i:num) (j:num).
             (x:num) = (p:num) EXP (i:num) /\
             (y:num) = (p:num) EXP (j:num)) [1]
proof
  !(x:num) (y:num) (p:num).
      (prime:num->bool) (p:num) /\ (x:num) = 1 /\ (y:num) = 1
      ==> (?(i:num) (j:num).
               (x:num) = (p:num) EXP (i:num) /\
               (y:num) = (p:num) EXP (j:num)) [2] by MESON_TAC [EXP];
  !(x:num) (y:num) (p:num).
      (prime:num->bool) (p:num) /\ (x:num) * (y:num) = (p:num) EXP 0
      ==> (?(i:num) (j:num).
               (x:num) = (p:num) EXP (i:num) /\
               (y:num) = (p:num) EXP (j:num)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXP; MULT_EQ_1]),2;
  !(k:num).
      (!(x:num) (y:num) (p:num).
           (prime:num->bool) (p:num) /\
           (x:num) * (y:num) = (p:num) EXP (k:num)
           ==> (?(i:num) (j:num).
                    (x:num) = (p:num) EXP (i:num) /\
                    (y:num) = (p:num) EXP (j:num)))
      ==> (!(x:num) (y:num) (p:num).
               (prime:num->bool) (p:num) /\
               (x:num) * (y:num) = (p:num) EXP (SUC:num->num) (k:num)
               ==> (?(i:num) (j:num).
                        (x:num) = (p:num) EXP (i:num) /\
                        (y:num) = (p:num) EXP (j:num))) [4]
  proof
    let k be num;
    assume !(x:num) (y:num) (p:num).
               (prime:num->bool) (p:num) /\
               (x:num) * (y:num) = (p:num) EXP (k:num)
               ==> (?(i:num) (j:num).
                        (x:num) = (p:num) EXP (i:num) /\
                        (y:num) = (p:num) EXP (j:num)) [5];
    !(x:num) (y:num) (p:num).
        (x:num) * (y:num) = (p:num) * (p:num) EXP (k:num)
        ==> (prime:num->bool) (p:num)
        ==> (?(i:num) (j:num).
                 (x:num) = (p:num) EXP (i:num) /\
                 (y:num) = (p:num) EXP (j:num)) [6]
    proof
      let x y p be num;
      assume (x:num) * (y:num) = (p:num) * (p:num) EXP (k:num) [7];
      assume (prime:num->bool) (p:num) [8];
      (num_divides:num->num->bool) (p:num) (x:num) \/
      (num_divides:num->num->bool) (p:num) (y:num) [9]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [PRIME_DIVPROD; divides; MULT_AC]),5,8,7;
      ~((p:num) = 0) [10]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [PRIME_0]),5,8,7;
      ~((p:num) = 0)
      ==> (?(x':num). (x:num) = (p:num) * (x':num)) \/
          (?(x:num). (y:num) = (p:num) * (x:num))
      ==> (?(i:num) (j:num).
               (x:num) = (p:num) EXP (i:num) /\
               (y:num) = (p:num) EXP (j:num)) [11]
      proof
        assume ~((p:num) = 0) [12];
        !(d:num).
            ~((p:num) = 0)
            ==> ((p:num) * (d:num)) * (y:num) =
                (p:num) * (p:num) EXP (k:num)
            ==> (?(i:num) (j:num).
                     (p:num) * (d:num) = (p:num) EXP (i:num) /\
                     (y:num) = (p:num) EXP (j:num)) [13]
        proof
          let d be num;
          assume ~((p:num) = 0) [14];
          assume ((p:num) * (d:num)) * (y:num) =
                 (p:num) * (p:num) EXP (k:num) [15];
          (d:num) * (y:num) = (p:num) EXP (k:num)
          ==> (?(i:num) (j:num).
                   (p:num) * (d:num) = (p:num) EXP (i:num) /\
                   (y:num) = (p:num) EXP (j:num)) [16]
          proof
            assume (d:num) * (y:num) = (p:num) EXP (k:num) [17];
            (?(i:num) (j:num).
                 (d:num) = (p:num) EXP (i:num) /\
                 (y:num) = (p:num) EXP (j:num))
            ==> (?(i:num) (j:num).
                     (p:num) * (d:num) = (p:num) EXP (i:num) /\
                     (y:num) = (p:num) EXP (j:num)) [18]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC [EXP]),8,14,17;
            ((prime:num->bool) (p:num) /\
             (d:num) * (y:num) = (p:num) EXP (k:num)
             ==> (?(i:num) (j:num).
                      (d:num) = (p:num) EXP (i:num) /\
                      (y:num) = (p:num) EXP (j:num)))
            ==> (?(i:num) (j:num).
                     (p:num) * (d:num) = (p:num) EXP (i:num) /\
                     (y:num) = (p:num) EXP (j:num)) [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),8,14,17,18;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPECL [parse_term "d:num"; parse_term "y:num"; parse_term "p:num"]))),5,8,14,17,19;
          (p:num) * (d:num) * (y:num) = (p:num) * (p:num) EXP (k:num)
          ==> (?(i:num) (j:num).
                   (p:num) * (d:num) = (p:num) EXP (i:num) /\
                   (y:num) = (p:num) EXP (j:num)) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [EQ_MULT_LCANCEL]),5,8,14,16;
          ((p:num) * (d:num)) * (y:num) = (p:num) * (p:num) EXP (k:num)
          ==> (?(i:num) (j:num).
                   (p:num) * (d:num) = (p:num) EXP (i:num) /\
                   (y:num) = (p:num) EXP (j:num)) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM MULT_ASSOC]),5,8,14,20;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(p * d) * y = p * p EXP k")),5,8,15,14,21;
        !(d:num).
            ~((p:num) = 0)
            ==> (x:num) * (p:num) * (d:num) =
                (p:num) * (p:num) EXP (k:num)
            ==> (?(i:num) (j:num).
                     (x:num) = (p:num) EXP (i:num) /\
                     (p:num) * (d:num) = (p:num) EXP (j:num)) [22]
        proof
          let d be num;
          assume ~((p:num) = 0) [23];
          assume (x:num) * (p:num) * (d:num) =
                 (p:num) * (p:num) EXP (k:num) [24];
          (d:num) * (x:num) = (p:num) EXP (k:num)
          ==> (?(i:num) (j:num).
                   (x:num) = (p:num) EXP (i:num) /\
                   (p:num) * (d:num) = (p:num) EXP (j:num)) [25]
          proof
            assume (d:num) * (x:num) = (p:num) EXP (k:num) [26];
            (?(i:num) (j:num).
                 (d:num) = (p:num) EXP (i:num) /\
                 (x:num) = (p:num) EXP (j:num))
            ==> (?(i:num) (j:num).
                     (x:num) = (p:num) EXP (i:num) /\
                     (p:num) * (d:num) = (p:num) EXP (j:num)) [27]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC [EXP]),8,23,26;
            ((prime:num->bool) (p:num) /\
             (d:num) * (x:num) = (p:num) EXP (k:num)
             ==> (?(i:num) (j:num).
                      (d:num) = (p:num) EXP (i:num) /\
                      (x:num) = (p:num) EXP (j:num)))
            ==> (?(i:num) (j:num).
                     (x:num) = (p:num) EXP (i:num) /\
                     (p:num) * (d:num) = (p:num) EXP (j:num)) [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),8,23,26,27;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPECL [parse_term "d:num"; parse_term "x:num"; parse_term "p:num"]))),5,8,23,26,28;
          (p:num) * (d:num) * (x:num) = (p:num) * (p:num) EXP (k:num)
          ==> (?(i:num) (j:num).
                   (x:num) = (p:num) EXP (i:num) /\
                   (p:num) * (d:num) = (p:num) EXP (j:num)) [29]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [EQ_MULT_LCANCEL]),5,8,23,25;
          ((p:num) * (d:num)) * (x:num) = (p:num) * (p:num) EXP (k:num)
          ==> (?(i:num) (j:num).
                   (x:num) = (p:num) EXP (i:num) /\
                   (p:num) * (d:num) = (p:num) EXP (j:num)) [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM MULT_ASSOC]),5,8,23,29;
          (x:num) * (p:num) * (d:num) = (p:num) * (p:num) EXP (k:num)
          ==> (?(i:num) (j:num).
                   (x:num) = (p:num) EXP (i:num) /\
                   (p:num) * (d:num) = (p:num) EXP (j:num)) [31]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV LAND_CONV) [MULT_SYM]),5,8,23,30;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "x * p * d = p * p EXP k")),5,8,24,23,31;
        (?(x':num). (x:num) = (p:num) * (x':num)) \/
        (?(x:num). (y:num) = (p:num) * (x:num))
        ==> (?(i:num) (j:num).
                 (x:num) = (p:num) EXP (i:num) /\
                 (y:num) = (p:num) EXP (j:num)) [32]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (DISCH_THEN
  (DISJ_CASES_THEN (X_CHOOSE_THEN (parse_term "d:num") SUBST_ALL_TAC))),5,8,7,12,13,22;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ALL_TAC),5,8,7,12,32;
      (?(x':num). (x:num) = (p:num) * (x':num)) \/
      (?(x:num). (y:num) = (p:num) * (x:num))
      ==> (?(i:num) (j:num).
               (x:num) = (p:num) EXP (i:num) /\
               (y:num) = (p:num) EXP (j:num)) [33]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(p = 0)") ASSUME_TAC),5,8,7,10,11;
      (num_divides:num->num->bool) (p:num) (x:num) \/
      (num_divides:num->num->bool) (p:num) (y:num)
      ==> (?(i:num) (j:num).
               (x:num) = (p:num) EXP (i:num) /\
               (y:num) = (p:num) EXP (j:num)) [34]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [divides]),5,8,7,33;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "p divides x \\/ p divides y") MP_TAC),5,8,7,9,34;
    !(x:num) (y:num) (p:num).
        (prime:num->bool) (p:num) /\
        (x:num) * (y:num) = (p:num) * (p:num) EXP (k:num)
        ==> (?(i:num) (j:num).
                 (x:num) = (p:num) EXP (i:num) /\
                 (y:num) = (p:num) EXP (j:num)) [35]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),5,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXP; MULT_EQ_1]),5,35;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
|miz}));;

let PRIME_POWER_EXP = Miz3_inline.prove
 (`!n x p k. prime p /\ ~(n = 0) /\ (x EXP n = p EXP k) ==> ?i. x = p EXP i`,
  ("@binding:Library/prime.ml:1055:4:PRIME_POWER_EXP:0", {miz|!(n:num) (x:num) (p:num) (k:num).
    (prime:num->bool) (p:num) /\
    ~((n:num) = 0) /\
    (x:num) EXP (n:num) = (p:num) EXP (k:num)
    ==> (?(i:num). (x:num) = (p:num) EXP (i:num)) [1]
proof
  !(x:num) (p:num) (k:num).
      (prime:num->bool) (p:num) /\
      ~(0 = 0) /\
      (x:num) EXP 0 = (p:num) EXP (k:num)
      ==> (?(i:num). (x:num) = (p:num) EXP (i:num)) [2]
    by REWRITE_TAC [EXP];
  !(n:num).
      (!(x:num) (p:num) (k:num).
           (prime:num->bool) (p:num) /\
           ~((n:num) = 0) /\
           (x:num) EXP (n:num) = (p:num) EXP (k:num)
           ==> (?(i:num). (x:num) = (p:num) EXP (i:num)))
      ==> (!(x:num) (p:num) (k:num).
               (prime:num->bool) (p:num) /\
               ~((SUC:num->num) (n:num) = 0) /\
               (x:num) EXP (SUC:num->num) (n:num) = (p:num) EXP (k:num)
               ==> (?(i:num). (x:num) = (p:num) EXP (i:num))) [3]
  proof
    let n be num;
    assume !(x:num) (p:num) (k:num).
               (prime:num->bool) (p:num) /\
               ~((n:num) = 0) /\
               (x:num) EXP (n:num) = (p:num) EXP (k:num)
               ==> (?(i:num). (x:num) = (p:num) EXP (i:num)) [4];
    !(k:num) (x:num) (p:num).
        (prime:num->bool) (p:num) /\
        ~((SUC:num->num) (n:num) = 0) /\
        (x:num) * (x:num) EXP (n:num) = (p:num) EXP (k:num)
        ==> (?(i:num). (x:num) = (p:num) EXP (i:num)) [5]
    proof
      let k x p be num;
      (n:num) = 0
      ==> (prime:num->bool) (p:num) /\
          (x:num) * (x:num) EXP (n:num) = (p:num) EXP (k:num)
      ==> (?(i:num). (x:num) = (p:num) EXP (i:num)) [6]
      proof
        assume (n:num) = 0 [7];
        (prime:num->bool) (p:num) /\ (x:num) * 1 = (p:num) EXP (k:num)
        ==> (?(i:num). (x:num) = (p:num) EXP (i:num)) [8]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [PRIME_POWER_MULT]),4,7;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [EXP]),4,7,8;
      ~((n:num) = 0)
      ==> (prime:num->bool) (p:num) /\
          (x:num) * (x:num) EXP (n:num) = (p:num) EXP (k:num)
      ==> (?(i:num). (x:num) = (p:num) EXP (i:num)) [9]
      proof
        assume ~((n:num) = 0) [10];
        (prime:num->bool) (p:num) /\
        (x:num) * (x:num) EXP (n:num) = (p:num) EXP (k:num)
        ==> (?(i:num). (x:num) = (p:num) EXP (i:num)) [11]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [PRIME_POWER_MULT]),4,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [EXP]),4,10,11;
      (prime:num->bool) (p:num) /\
      (x:num) * (x:num) EXP (n:num) = (p:num) EXP (k:num)
      ==> (?(i:num). (x:num) = (p:num) EXP (i:num)) [12]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n = 0")),4,6,9;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NOT_SUC]),4,12;
    !(x:num) (p:num) (k:num).
        (prime:num->bool) (p:num) /\
        ~((SUC:num->num) (n:num) = 0) /\
        (x:num) * (x:num) EXP (n:num) = (p:num) EXP (k:num)
        ==> (?(i:num). (x:num) = (p:num) EXP (i:num)) [13]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT GEN_TAC),4,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXP]),4,13;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let DIVIDES_PRIMEPOW = Miz3_inline.prove
 (`!p. prime p ==> !d. d divides (p EXP k) <=> ?i. i <= k /\ d = p EXP i`,
  ("@binding:Library/prime.ml:1062:4:DIVIDES_PRIMEPOW:0", {miz|parameter k be num;
!(p:num).
    (prime:num->bool) (p:num)
    ==> (!(d:num).
             (num_divides:num->num->bool) (d:num) ((p:num) EXP (k:num)) =
             (?(i:num).
                  (i:num) <= (k:num) /\ (d:num) = (p:num) EXP (i:num))) [1]
proof
  let p be num;
  (prime:num->bool) (p:num)
  ==> (!(d:num).
           (num_divides:num->num->bool) (d:num) ((p:num) EXP (k:num)) =
           (?(i:num).
                (i:num) <= (k:num) /\ (d:num) = (p:num) EXP (i:num))) [2]
  proof
    assume (prime:num->bool) (p:num) [3];
    !(d:num).
        (num_divides:num->num->bool) (d:num) ((p:num) EXP (k:num)) =
        (?(i:num). (i:num) <= (k:num) /\ (d:num) = (p:num) EXP (i:num)) [4]
    proof
      let d be num;
      !(e:num).
          (p:num) EXP (k:num) = (d:num) * (e:num)
          ==> (?(i:num).
                   (i:num) <= (k:num) /\ (d:num) = (p:num) EXP (i:num)) [5]
      proof
        let e be num;
        (p:num) EXP (k:num) = (d:num) * (e:num)
        ==> (?(i:num).
                 (i:num) <= (k:num) /\ (d:num) = (p:num) EXP (i:num)) [6]
        proof
          assume (p:num) EXP (k:num) = (d:num) * (e:num) [7];
          !(j:num) (i:num).
              (p:num) EXP (k:num) =
              (p:num) EXP (i:num) * (p:num) EXP (j:num)
              ==> (?(i':num).
                       (i':num) <= (k:num) /\
                       (p:num) EXP (i:num) = (p:num) EXP (i':num)) [8]
          proof
            let j i be num;
            assume (p:num) EXP (k:num) =
                   (p:num) EXP (i:num) * (p:num) EXP (j:num) [9];
            (p:num) = 0
            ==> (prime:num->bool) (p:num)
            ==> (if (p:num) = 0
                 then (i:num) + (j:num) = 0 ==> (k:num) = 0
                 else (p:num) = 1 \/ (i:num) + (j:num) <= (k:num)) /\
                (if (p:num) = 0
                 then (k:num) = 0 ==> (i:num) + (j:num) = 0
                 else (p:num) = 1 \/ (k:num) <= (i:num) + (j:num))
            ==> (?(i':num).
                     (i':num) <= (k:num) /\
                     (if (p:num) = 0
                      then (i:num) = 0 ==> (i':num) = 0
                      else (p:num) = 1 \/ (i:num) <= (i':num)) /\
                     (if (p:num) = 0
                      then (i':num) = 0 ==> (i:num) = 0
                      else (p:num) = 1 \/ (i':num) <= (i:num))) [10]
            proof
              assume (p:num) = 0 [11];
            qed by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [PRIME_0]),11;
            ~((p:num) = 0)
            ==> (prime:num->bool) (p:num)
            ==> (if (p:num) = 0
                 then (i:num) + (j:num) = 0 ==> (k:num) = 0
                 else (p:num) = 1 \/ (i:num) + (j:num) <= (k:num)) /\
                (if (p:num) = 0
                 then (k:num) = 0 ==> (i:num) + (j:num) = 0
                 else (p:num) = 1 \/ (k:num) <= (i:num) + (j:num))
            ==> (?(i':num).
                     (i':num) <= (k:num) /\
                     (if (p:num) = 0
                      then (i:num) = 0 ==> (i':num) = 0
                      else (p:num) = 1 \/ (i:num) <= (i':num)) /\
                     (if (p:num) = 0
                      then (i':num) = 0 ==> (i:num) = 0
                      else (p:num) = 1 \/ (i':num) <= (i:num))) [12]
            proof
              assume ~((p:num) = 0) [13];
              (p:num) = 1
              ==> (prime:num->bool) (p:num)
              ==> ((p:num) = 1 \/ (i:num) + (j:num) <= (k:num)) /\
                  ((p:num) = 1 \/ (k:num) <= (i:num) + (j:num))
              ==> (?(i':num).
                       (i':num) <= (k:num) /\
                       ((p:num) = 1 \/ (i:num) <= (i':num)) /\
                       ((p:num) = 1 \/ (i':num) <= (i:num))) [14]
              proof
                assume (p:num) = 1 [15];
              qed
                by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [PRIME_1; LE_ANTISYM]),13,15;
              ~((p:num) = 1)
              ==> (prime:num->bool) (p:num)
              ==> ((p:num) = 1 \/ (i:num) + (j:num) <= (k:num)) /\
                  ((p:num) = 1 \/ (k:num) <= (i:num) + (j:num))
              ==> (?(i':num).
                       (i':num) <= (k:num) /\
                       ((p:num) = 1 \/ (i:num) <= (i':num)) /\
                       ((p:num) = 1 \/ (i':num) <= (i:num))) [16]
              proof
                assume ~((p:num) = 1) [17];
                (prime:num->bool) (p:num)
                ==> (i:num) + (j:num) = (k:num)
                ==> (?(i':num).
                         (i':num) <= (k:num) /\ (i:num) = (i':num)) [18]
                  by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [LE_ADD]),13,17;
              qed
                by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [PRIME_1; LE_ANTISYM]),13,17,18;
              (prime:num->bool) (p:num)
              ==> ((p:num) = 1 \/ (i:num) + (j:num) <= (k:num)) /\
                  ((p:num) = 1 \/ (k:num) <= (i:num) + (j:num))
              ==> (?(i':num).
                       (i':num) <= (k:num) /\
                       ((p:num) = 1 \/ (i:num) <= (i':num)) /\
                       ((p:num) = 1 \/ (i':num) <= (i:num))) [19]
                by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "p = 1")),13,14,16;
            qed
              by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [PRIME_0]),13,19;
            (prime:num->bool) (p:num)
            ==> (if (p:num) = 0
                 then (i:num) + (j:num) = 0 ==> (k:num) = 0
                 else (p:num) = 1 \/ (i:num) + (j:num) <= (k:num)) /\
                (if (p:num) = 0
                 then (k:num) = 0 ==> (i:num) + (j:num) = 0
                 else (p:num) = 1 \/ (k:num) <= (i:num) + (j:num))
            ==> (?(i':num).
                     (i':num) <= (k:num) /\
                     (if (p:num) = 0
                      then (i:num) = 0 ==> (i':num) = 0
                      else (p:num) = 1 \/ (i:num) <= (i':num)) /\
                     (if (p:num) = 0
                      then (i':num) = 0 ==> (i:num) = 0
                      else (p:num) = 1 \/ (i':num) <= (i:num))) [20]
              by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "p = 0")),10,12;
            (if (p:num) = 0
             then (i:num) + (j:num) = 0 ==> (k:num) = 0
             else (p:num) = 1 \/ (i:num) + (j:num) <= (k:num)) /\
            (if (p:num) = 0
             then (k:num) = 0 ==> (i:num) + (j:num) = 0
             else (p:num) = 1 \/ (k:num) <= (i:num) + (j:num))
            ==> (?(i':num).
                     (i':num) <= (k:num) /\
                     (if (p:num) = 0
                      then (i:num) = 0 ==> (i':num) = 0
                      else (p:num) = 1 \/ (i:num) <= (i':num)) /\
                     (if (p:num) = 0
                      then (i':num) = 0 ==> (i:num) = 0
                      else (p:num) = 1 \/ (i':num) <= (i:num))) [21]
              by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),3,20;
            (if (p:num) <= 0 /\ 0 <= (p:num)
             then (i:num) + (j:num) <= 0 /\ 0 <= (i:num) + (j:num)
                  ==> (k:num) <= 0 /\ 0 <= (k:num)
             else (p:num) <= 1 /\ 1 <= (p:num) \/
                  (i:num) + (j:num) <= (k:num)) /\
            (if (p:num) <= 0 /\ 0 <= (p:num)
             then (k:num) <= 0 /\ 0 <= (k:num)
                  ==> (i:num) + (j:num) <= 0 /\ 0 <= (i:num) + (j:num)
             else (p:num) <= 1 /\ 1 <= (p:num) \/
                  (k:num) <= (i:num) + (j:num))
            ==> (?(i':num).
                     (i':num) <= (k:num) /\
                     (if (p:num) <= 0 /\ 0 <= (p:num)
                      then (i:num) <= 0 /\ 0 <= (i:num)
                           ==> (i':num) <= 0 /\ 0 <= (i':num)
                      else (p:num) <= 1 /\ 1 <= (p:num) \/
                           (i:num) <= (i':num)) /\
                     (if (p:num) <= 0 /\ 0 <= (p:num)
                      then (i':num) <= 0 /\ 0 <= (i':num)
                           ==> (i:num) <= 0 /\ 0 <= (i:num)
                      else (p:num) <= 1 /\ 1 <= (p:num) \/
                           (i':num) <= (i:num))) [22]
              by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LE_ANTISYM]),3,21;
            (p:num) EXP ((i:num) + (j:num)) = (p:num) EXP (k:num)
            ==> (?(i':num).
                     (i':num) <= (k:num) /\
                     (p:num) EXP (i:num) = (p:num) EXP (i':num)) [23]
              by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM LE_ANTISYM; LE_EXP]),3,22;
            (p:num) EXP (i:num) * (p:num) EXP (j:num) =
            (p:num) EXP (k:num)
            ==> (?(i':num).
                     (i':num) <= (k:num) /\
                     (p:num) EXP (i:num) = (p:num) EXP (i':num)) [24]
              by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM EXP_ADD]),3,23;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC SYM)),3,9,24;
          (?(i:num) (j:num).
               (d:num) = (p:num) EXP (i:num) /\
               (e:num) = (p:num) EXP (j:num))
          ==> (?(i:num).
                   (i:num) <= (k:num) /\ (d:num) = (p:num) EXP (i:num)) [25]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (REPEAT_TCL CHOOSE_THEN (CONJUNCTS_THEN SUBST_ALL_TAC))),3,7,8;
          ((prime:num->bool) (p:num) /\
           (d:num) * (e:num) = (p:num) EXP (k:num)
           ==> (?(i:num) (j:num).
                    (d:num) = (p:num) EXP (i:num) /\
                    (e:num) = (p:num) EXP (j:num)))
          ==> (?(i:num).
                   (i:num) <= (k:num) /\ (d:num) = (p:num) EXP (i:num)) [26]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,7,25;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "k:num";
     parse_term "d:num";
     parse_term "e:num";
     parse_term "p:num"] PRIME_POWER_MULT)),3,7,26;
      qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),3,6;
      !(x:num).
          (p:num) EXP (k:num) = (d:num) * (x:num)
          ==> (?(i:num).
                   (i:num) <= (k:num) /\ (d:num) = (p:num) EXP (i:num)) [27]
        by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "e:num")),3,5;
      (num_divides:num->num->bool) (d:num) ((p:num) EXP (k:num))
      ==> (?(i:num).
               (i:num) <= (k:num) /\ (d:num) = (p:num) EXP (i:num)) [28]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [divides; LEFT_IMP_EXISTS_THM]),3,27;
      !(i:num) (d':num).
          (d:num) = (p:num) EXP (i:num)
          ==> (k:num) = (i:num) + (d':num)
          ==> (num_divides:num->num->bool) (d:num)
              ((p:num) EXP (k:num)) [29]
      proof
        let i d' be num;
        assume (d:num) = (p:num) EXP (i:num) [30];
        assume (k:num) = (i:num) + (d':num) [31];
        (num_divides:num->num->bool) ((p:num) EXP (i:num))
        ((p:num) EXP (i:num) * (p:num) EXP (d':num)) [32]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC [DIVIDES_RMUL; DIVIDES_REFL]),3,31,30;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [EXP_ADD]),3,31,30,32;
      (?(i:num).
           (?(d:num). (k:num) = (i:num) + (d:num)) /\
           (d:num) = (p:num) EXP (i:num))
      ==> (num_divides:num->num->bool) (d:num) ((p:num) EXP (k:num)) [33]
        by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),3,29;
      (?(i:num). (i:num) <= (k:num) /\ (d:num) = (p:num) EXP (i:num))
      ==> (num_divides:num->num->bool) (d:num) ((p:num) EXP (k:num)) [34]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LE_EXISTS]),3,33;
    qed by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),3,28,34;
  qed by MIZ3_HOL_BRANCHES [""] 1 (GEN_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz}));;

let PRIMEPOW_DIVIDES_PROD = Miz3_inline.prove
 (`!p k m n.
        prime p /\ (p EXP k) divides (m * n)
        ==> ?i j. (p EXP i) divides m /\ (p EXP j) divides n /\ k = i + j`,
  ("@binding:Library/prime.ml:1078:4:PRIMEPOW_DIVIDES_PROD:0", {miz|!(p:num) (k:num) (m:num) (n:num).
    (prime:num->bool) (p:num) /\
    (num_divides:num->num->bool) ((p:num) EXP (k:num))
    ((m:num) * (n:num))
    ==> (?(i:num) (j:num).
             (num_divides:num->num->bool) ((p:num) EXP (i:num)) (m:num) /\
             (num_divides:num->num->bool) ((p:num) EXP (j:num)) (n:num) /\
             (k:num) = (i:num) + (j:num)) [1]
proof
  !(m:num) (p:num) (n:num) (k:num).
      (num_divides:num->num->bool) ((p:num) EXP (k:num))
      ((m:num) * (n:num))
      ==> (prime:num->bool) (p:num)
      ==> (?(i:num) (j:num).
               (num_divides:num->num->bool) ((p:num) EXP (i:num))
               (m:num) /\
               (num_divides:num->num->bool) ((p:num) EXP (j:num))
               (n:num) /\
               (k:num) = (i:num) + (j:num)) [2]
  proof
    let m p n k be num;
    assume (num_divides:num->num->bool) ((p:num) EXP (k:num))
           ((m:num) * (n:num)) [3];
    assume (prime:num->bool) (p:num) [4];
    (?(b':num) (c':num).
         ((num_divides:num->num->bool) (b':num) ((p:num) EXP (k:num)) /\
          (num_divides:num->num->bool) (c':num) ((p:num) EXP (k:num)) /\
          (b':num) * (c':num) = (p:num) EXP (k:num)) /\
         (num_divides:num->num->bool) (b':num) (m:num) /\
         (num_divides:num->num->bool) (c':num) (n:num))
    ==> (?(i:num) (j:num).
             (num_divides:num->num->bool) ((p:num) EXP (i:num)) (m:num) /\
             (num_divides:num->num->bool) ((p:num) EXP (j:num)) (n:num) /\
             (k:num) = (i:num) + (j:num)) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [EXP_ADD; EQ_PRIMEPOW; DIVIDES_PRIMEPOW]),4,3;
    (?(b':num) (c':num).
         (p:num) EXP (k:num) = (b':num) * (c':num) /\
         (num_divides:num->num->bool) (b':num) (m:num) /\
         (num_divides:num->num->bool) (c':num) (n:num))
    ==> (?(i:num) (j:num).
             (num_divides:num->num->bool) ((p:num) EXP (i:num)) (m:num) /\
             (num_divides:num->num->bool) ((p:num) EXP (j:num)) (n:num) /\
             (k:num) = (i:num) + (j:num)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [NUMBER_RULE
     (parse_term "a = b * c <=> b divides a /\\ c divides a /\\ b * c = a")]),4,3,5;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP DIVISION_DECOMP))),4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let EUCLID_BOUND = Miz3_inline.prove
 (`!n. ?p. prime(p) /\ n < p /\ p <= SUC(FACT n)`,
  ("@binding:Library/prime.ml:1087:4:EUCLID_BOUND:0", {miz|!(n:num).
    ?(p:num).
        (prime:num->bool) (p:num) /\
        (n:num) < (p:num) /\
        (p:num) <= (SUC:num->num) ((FACT:num->num) (n:num)) [1]
proof
  let n be num;
  !(p:num).
      (num_divides:num->num->bool) (p:num)
      ((FACT:num->num) (n:num) + 1)
      ==> (prime:num->bool) (p:num)
      ==> (prime:num->bool) (p:num) [2]
  proof
    let p be num;
    assume (num_divides:num->num->bool) (p:num)
           ((FACT:num->num) (n:num) + 1) [3];
    assume (prime:num->bool) (p:num) [4];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,3;
  !(p:num).
      (num_divides:num->num->bool) (p:num)
      ((FACT:num->num) (n:num) + 1)
      ==> (prime:num->bool) (p:num)
      ==> (n:num) < (p:num) [5]
  proof
    let p be num;
    assume (num_divides:num->num->bool) (p:num)
           ((FACT:num->num) (n:num) + 1) [6];
    assume (prime:num->bool) (p:num) [7];
    (n:num) < (p:num) [8] by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC
  [DIVIDES_ADD_REVR;
  DIVIDES_ONE;
  PRIME_1;
  NOT_LT;
  PRIME_0;
  ARITH_RULE (parse_term "(p = 0) \\/ 1 <= p");
  DIVIDES_FACT]),7,6;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),7,6,8;
  !(p:num).
      (num_divides:num->num->bool) (p:num)
      ((FACT:num->num) (n:num) + 1)
      ==> (prime:num->bool) (p:num)
      ==> (p:num) <= (FACT:num->num) (n:num) + 1 [9]
  proof
    let p be num;
    assume (num_divides:num->num->bool) (p:num)
           ((FACT:num->num) (n:num) + 1) [10];
    assume (prime:num->bool) (p:num) [11];
    (p:num) <= (FACT:num->num) (n:num) + 1 [12]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [DIVIDES_LE; ARITH_RULE (parse_term "~(x + 1 = 0)")]),11,10;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),11,10,12;
  !(p:num).
      (prime:num->bool) (p:num) /\
      (num_divides:num->num->bool) (p:num)
      ((FACT:num->num) (n:num) + 1)
      ==> (prime:num->bool) (p:num) /\
          (n:num) < (p:num) /\
          (p:num) <= (FACT:num->num) (n:num) + 1 [13]
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),2,5,9;
  (?(p:num).
       (prime:num->bool) (p:num) /\
       (num_divides:num->num->bool) (p:num)
       ((FACT:num->num) (n:num) + 1))
  ==> (?(p:num).
           (prime:num->bool) (p:num) /\
           (n:num) < (p:num) /\
           (p:num) <= (FACT:num->num) (n:num) + 1) [14]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MONO_EXISTS),13;
  (~((FACT:num->num) (n:num) + 1 = 1)
   ==> (?(p:num).
            (prime:num->bool) (p:num) /\
            (num_divides:num->num->bool) (p:num)
            ((FACT:num->num) (n:num) + 1)))
  ==> (?(p:num).
           (prime:num->bool) (p:num) /\
           (n:num) < (p:num) /\
           (p:num) <= (SUC:num->num) ((FACT:num->num) (n:num))) [15]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [ARITH_RULE (parse_term "0 < n ==> ~(n + 1 = 1)"); ADD1; FACT_LT]),14;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPEC (parse_term "FACT n + 1") PRIME_FACTOR)),15;
|miz}));;

let EUCLID = Miz3_inline.prove
 (`!n. ?p. prime(p) /\ p > n`,
  ("@binding:Library/prime.ml:1096:4:EUCLID:0", {miz|!(n:num). ?(p:num). (prime:num->bool) (p:num) /\ (p:num) > (n:num) [1]
proof
  !(n:num). ?(p:num). (prime:num->bool) (p:num) /\ (n:num) < (p:num) [2]
    by MESON_TAC [EUCLID_BOUND];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GT]),2;
|miz}));;

let PRIMES_INFINITE = Miz3_inline.prove
 (`INFINITE {p | prime p}`,
  ("@binding:Library/prime.ml:1100:4:PRIMES_INFINITE:0", {miz|(INFINITE:(num->bool)->bool) {(p:num) | (prime:num->bool) (p:num)} [1]
proof
  ~(?(a:num).
        !(x:num). (prime:num->bool) (x:num) ==> (x:num) <= (a:num)) [2]
    by MESON_TAC [EUCLID; NOT_LE; GT];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INFINITE; num_FINITE; IN_ELIM_THM]),2;
|miz}));;

let FACTORIZATION_INDEX = Miz3_inline.prove
 (`!n p. ~(n = 0) /\ 2 <= p
         ==> ?k. (p EXP k) divides n /\
                 !l. k < l ==> ~((p EXP l) divides n)`,
  ("@binding:Library/prime.ml:1105:4:FACTORIZATION_INDEX:0", {miz|!(n:num) (p:num).
    ~((n:num) = 0) /\ 2 <= (p:num)
    ==> (?(k:num).
             (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num) /\
             (!(l:num).
                  (k:num) < (l:num)
                  ==> ~(num_divides:num->num->bool)
                       ((p:num) EXP (l:num))
                       (n:num))) [1]
proof
  !(p:num) (n:num).
      2 <= (p:num)
      ==> ~((n:num) = 0)
      ==> (?(k:num).
               (num_divides:num->num->bool) ((p:num) EXP (k:num))
               (n:num) /\
               (!(l:num).
                    (k:num) < (l:num)
                    ==> ~(num_divides:num->num->bool)
                         ((p:num) EXP (l:num))
                         (n:num))) [2]
  proof
    let p n be num;
    assume 2 <= (p:num) [3];
    assume ~((n:num) = 0) [4];
    (num_divides:num->num->bool) ((p:num) EXP 0) (n:num) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [EXP; DIVIDES_1]),4,3;
    ?(l:num).
        (num_divides:num->num->bool) ((p:num) EXP (l:num)) (n:num) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "0")),4,3,5;
    !(l:num).
        (num_divides:num->num->bool) ((p:num) EXP (l:num)) (n:num)
        ==> (l:num) <= (n:num) [7]
    proof
      let l be num;
      2 EXP 0 <= (p:num) EXP 0 [8]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [ARITH; CONJUNCT1 EXP; EXP_MONO_LE; NOT_SUC]),4,3;
      !(l:num).
          2 EXP (l:num) <= (p:num) EXP (l:num)
          ==> 2 EXP (SUC:num->num) (l:num) <=
              (p:num) EXP (SUC:num->num) (l:num) [9]
      proof
        let l be num;
        assume 2 EXP (l:num) <= (p:num) EXP (l:num) [10];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [ARITH; CONJUNCT1 EXP; EXP_MONO_LE; NOT_SUC]),4,3,10;
      !(l:num). 2 EXP (l:num) <= (p:num) EXP (l:num) [11]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (INDUCT_TAC),4,3,8,9;
      2 EXP (l:num) <= (p:num) EXP (l:num) [12]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SPEC_TAC ((parse_term "l:num"), (parse_term "l:num"))),4,3,11;
      (l:num) <= 2 EXP (l:num) /\ 2 EXP (l:num) <= (p:num) EXP (l:num) [13]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [LT_POW2_REFL; LT_IMP_LE]),4,3,12;
      ?(n:num). (l:num) <= (n:num) /\ (n:num) <= (p:num) EXP (l:num) [14]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "2 EXP l")),4,3,13;
      (l:num) <= (p:num) EXP (l:num) [15]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC LE_TRANS),4,3,14;
      (p:num) EXP (l:num) <= (n:num) ==> (l:num) <= (n:num) [16]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] LE_TRANS)),4,3,15;
      (p:num) EXP (l:num) <= (n:num) \/ (n:num) = 0
      ==> (l:num) <= (n:num) [17]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,3,16;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP DIVIDES_LE))),4,3,17;
    ?(M:num).
        !(l:num).
            (num_divides:num->num->bool) ((p:num) EXP (l:num)) (n:num)
            ==> (l:num) <= (M:num) [18]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "n:num")),4,3,7;
    (?(l:num).
         (num_divides:num->num->bool) ((p:num) EXP (l:num)) (n:num)) /\
    (?(M:num).
         !(l:num).
             (num_divides:num->num->bool) ((p:num) EXP (l:num)) (n:num)
             ==> (l:num) <= (M:num)) [19]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,6,18;
    ?(k:num).
        (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num) /\
        (!(l:num).
             (num_divides:num->num->bool) ((p:num) EXP (l:num)) (n:num)
             ==> (l:num) <= (k:num)) [20]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM num_MAX]),4,3,19;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM NOT_LE; CONTRAPOS_THM]),4,3,20;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let PRIMEPOW_FACTOR = Miz3_inline.prove
 (`!n. 2 <= n
       ==> ?p k m. prime p /\ 1 <= k /\ coprime(p,m) /\ n = p EXP k * m`,
  ("@binding:Library/prime.ml:1121:4:PRIMEPOW_FACTOR:0", {miz|!(n:num).
    2 <= (n:num)
    ==> (?(p:num) (k:num) (m:num).
             (prime:num->bool) (p:num) /\
             1 <= (k:num) /\
             (num_coprime:num#num->bool) ((p:num),(m:num)) /\
             (n:num) = (p:num) EXP (k:num) * (m:num)) [1]
proof
  let n be num;
  assume 2 <= (n:num) [2];
  ~((n:num) = 1) [3] by MIZ3_HOL_CONTEXT [""] (ASM_ARITH_TAC),2;
  !(p:num).
      (prime:num->bool) (p:num) /\
      (num_divides:num->num->bool) (p:num) (n:num)
      ==> (?(k:num) (m:num).
               (prime:num->bool) (p:num) /\
               1 <= (k:num) /\
               (num_coprime:num#num->bool) ((p:num),(m:num)) /\
               (n:num) = (p:num) EXP (k:num) * (m:num)) [4]
  proof
    let p be num;
    (num_divides:num->num->bool) (p:num) (n:num)
    ==> (prime:num->bool) (p:num)
    ==> (?(k:num) (m:num).
             (prime:num->bool) (p:num) /\
             1 <= (k:num) /\
             (num_coprime:num#num->bool) ((p:num),(m:num)) /\
             (n:num) = (p:num) EXP (k:num) * (m:num)) [5]
    proof
      assume (num_divides:num->num->bool) (p:num) (n:num) [6];
      assume (prime:num->bool) (p:num) [7];
      !(k:num).
          (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num) /\
          (!(l:num).
               (k:num) < (l:num)
               ==> ~(num_divides:num->num->bool) ((p:num) EXP (l:num))
                    (n:num))
          ==> (?(m:num).
                   1 <= (k:num) /\
                   (num_coprime:num#num->bool) ((p:num),(m:num)) /\
                   (n:num) = (p:num) EXP (k:num) * (m:num)) [8]
      proof
        let k be num;
        !(m:num).
            (n:num) = (p:num) EXP (k:num) * (m:num) /\
            (!(l:num).
                 (k:num) < (l:num)
                 ==> ~(?(x:num).
                           (n:num) = (p:num) EXP (l:num) * (x:num)))
            ==> 1 <= (k:num) /\
                (num_coprime:num#num->bool) ((p:num),(m:num)) /\
                (n:num) = (p:num) EXP (k:num) * (m:num) [9]
        proof
          let m be num;
          (n:num) = (p:num) EXP (k:num) * (m:num)
          ==> ((k:num) < (k:num) + 1
               ==> ~(?(x:num).
                         (n:num) = (p:num) EXP ((k:num) + 1) * (x:num)))
          ==> 1 <= (k:num) /\
              (num_coprime:num#num->bool) ((p:num),(m:num)) /\
              (n:num) = (p:num) EXP (k:num) * (m:num) [10]
          proof
            assume (n:num) = (p:num) EXP (k:num) * (m:num) [11];
            (k:num) = 0
            ==> (num_divides:num->num->bool) (p:num)
                ((p:num) EXP (k:num) * (m:num))
            ==> ~(num_divides:num->num->bool) (p:num) (m:num)
            ==> 1 <= (k:num) /\
                (num_coprime:num#num->bool) ((p:num),(m:num)) [12]
            proof
              assume (k:num) = 0 [13];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [EXP; MULT_CLAUSES; LE_1]),2,7,11,13;
            ~((k:num) = 0)
            ==> (num_divides:num->num->bool) (p:num)
                ((p:num) EXP (k:num) * (m:num))
            ==> ~(num_divides:num->num->bool) (p:num) (m:num)
            ==> 1 <= (k:num) /\
                (num_coprime:num#num->bool) ((p:num),(m:num)) [14]
            proof
              assume ~((k:num) = 0) [15];
              (num_divides:num->num->bool) (p:num)
              ((p:num) EXP (k:num) * (m:num))
              ==> ~(num_divides:num->num->bool) (p:num) (m:num)
              ==> (num_coprime:num#num->bool) ((p:num),(m:num)) [16]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [PRIME_COPRIME_STRONG]),2,7,11,15;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [EXP; MULT_CLAUSES; LE_1]),2,7,11,15,16;
            (num_divides:num->num->bool) (p:num)
            ((p:num) EXP (k:num) * (m:num))
            ==> ~(num_divides:num->num->bool) (p:num) (m:num)
            ==> 1 <= (k:num) /\
                (num_coprime:num#num->bool) ((p:num),(m:num)) [17]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "k = 0")),2,7,11,12,14;
            (num_divides:num->num->bool) (p:num) (n:num)
            ==> ~(num_divides:num->num->bool) (p:num) (m:num)
            ==> 1 <= (k:num) /\
                (num_coprime:num#num->bool) ((p:num),(m:num)) [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),2,7,11,17;
            ~(num_divides:num->num->bool) (p:num) (m:num)
            ==> 1 <= (k:num) /\
                (num_coprime:num#num->bool) ((p:num),(m:num)) [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(p:num) divides n")),2,7,6,11,18;
            ~(?(x:num). (m:num) = (p:num) EXP 1 * (x:num))
            ==> 1 <= (k:num) /\
                (num_coprime:num#num->bool) ((p:num),(m:num)) [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [EXP_1; GSYM divides]),2,7,6,11,19;
            ~(?(x:num).
                  (p:num) EXP (k:num) * (m:num) =
                  (p:num) EXP (k:num) * (p:num) EXP 1 * (x:num))
            ==> 1 <= (k:num) /\
                (num_coprime:num#num->bool) ((p:num),(m:num)) [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [EQ_MULT_LCANCEL; EXP_EQ_0; PRIME_IMP_NZ]),2,7,6,11,20;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [ARITH_RULE (parse_term "k < k + 1"); EXP_ADD; GSYM MULT_ASSOC]),2,7,6,11,21;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 ASSUME_TAC ((o) MP_TAC (SPEC (parse_term "k + 1"))))),2,7,6,10;
        (?(x:num).
             (n:num) = (p:num) EXP (k:num) * (x:num) /\
             (!(l:num).
                  (k:num) < (l:num)
                  ==> ~(?(x:num).
                            (n:num) = (p:num) EXP (l:num) * (x:num))))
        ==> (?(m:num).
                 1 <= (k:num) /\
                 (num_coprime:num#num->bool) ((p:num),(m:num)) /\
                 (n:num) = (p:num) EXP (k:num) * (m:num)) [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),2,7,6,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [divides; LEFT_AND_EXISTS_THM]),2,7,6,22;
      (?(k:num).
           (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num) /\
           (!(l:num).
                (k:num) < (l:num)
                ==> ~(num_divides:num->num->bool) ((p:num) EXP (l:num))
                     (n:num)))
      ==> (?(k:num) (m:num).
               1 <= (k:num) /\
               (num_coprime:num#num->bool) ((p:num),(m:num)) /\
               (n:num) = (p:num) EXP (k:num) * (m:num)) [23]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),2,7,6,8;
      (~((n:num) = 0) /\ 2 <= (p:num)
       ==> (?(k:num).
                (num_divides:num->num->bool) ((p:num) EXP (k:num))
                (n:num) /\
                (!(l:num).
                     (k:num) < (l:num)
                     ==> ~(num_divides:num->num->bool)
                          ((p:num) EXP (l:num))
                          (n:num))))
      ==> (?(k:num) (m:num).
               (prime:num->bool) (p:num) /\
               1 <= (k:num) /\
               (num_coprime:num#num->bool) ((p:num),(m:num)) /\
               (n:num) = (p:num) EXP (k:num) * (m:num)) [24]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [PRIME_GE_2; ARITH_RULE (parse_term "2 <= n ==> ~(n = 0)")]),2,7,6,23;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (ISPECL [parse_term "n:num"; parse_term "p:num"] FACTORIZATION_INDEX)),2,7,6,24;
  qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),2,5;
  (?(p:num).
       (prime:num->bool) (p:num) /\
       (num_divides:num->num->bool) (p:num) (n:num))
  ==> (?(p:num) (k:num) (m:num).
           (prime:num->bool) (p:num) /\
           1 <= (k:num) /\
           (num_coprime:num#num->bool) ((p:num),(m:num)) /\
           (n:num) = (p:num) EXP (k:num) * (m:num)) [25]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_EXISTS),2,4;
  (~((n:num) = 1)
   ==> (?(p:num).
            (prime:num->bool) (p:num) /\
            (num_divides:num->num->bool) (p:num) (n:num)))
  ==> (?(p:num) (k:num) (m:num).
           (prime:num->bool) (p:num) /\
           1 <= (k:num) /\
           (num_coprime:num#num->bool) ((p:num),(m:num)) /\
           (n:num) = (p:num) EXP (k:num) * (m:num)) [26]
    by MIZ3_HOL_BRANCHES [""] 2 (ANTS_TAC),2,3,25;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (ISPEC (parse_term "n:num") PRIME_FACTOR)),2,26;
|miz}));;

let PRIMEPOW_DIVISORS_DIVIDES = Miz3_inline.prove
 (`!m n. m divides n <=>
         !p k. prime p /\ p EXP k divides m ==> p EXP k divides n`,
  ("@binding:Library/prime.ml:1140:4:PRIMEPOW_DIVISORS_DIVIDES:0", {miz|!(m:num) (n:num).
    (num_divides:num->num->bool) (m:num) (n:num) =
    (!(p:num) (k:num).
         (prime:num->bool) (p:num) /\
         (num_divides:num->num->bool) ((p:num) EXP (k:num)) (m:num)
         ==> (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num)) [1]
proof
  !(m:num) (n:num).
      (num_divides:num->num->bool) (m:num) (n:num)
      ==> (!(p:num) (k:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) ((p:num) EXP (k:num))
               (m:num)
               ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
                   (n:num)) [2] by MESON_TAC [DIVIDES_TRANS];
  !(m:num).
      (!(m':num).
           (m':num) < (m:num)
           ==> (!(n:num).
                    (!(p:num) (k:num).
                         (prime:num->bool) (p:num) /\
                         (num_divides:num->num->bool)
                         ((p:num) EXP (k:num))
                         (m':num)
                         ==> (num_divides:num->num->bool)
                             ((p:num) EXP (k:num))
                             (n:num))
                    ==> (num_divides:num->num->bool) (m':num) (n:num)))
      ==> (!(n:num).
               (!(p:num) (k:num).
                    (prime:num->bool) (p:num) /\
                    (num_divides:num->num->bool) ((p:num) EXP (k:num))
                    (m:num)
                    ==> (num_divides:num->num->bool)
                        ((p:num) EXP (k:num))
                        (n:num))
               ==> (num_divides:num->num->bool) (m:num) (n:num)) [3]
  proof
    let m be num;
    (!(m':num).
         (m':num) < (m:num)
         ==> (!(n:num).
                  (!(p:num) (k:num).
                       (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool)
                       ((p:num) EXP (k:num))
                       (m':num)
                       ==> (num_divides:num->num->bool)
                           ((p:num) EXP (k:num))
                           (n:num))
                  ==> (num_divides:num->num->bool) (m':num) (n:num)))
    ==> (!(n:num).
             (!(p:num) (k:num).
                  (prime:num->bool) (p:num) /\
                  (num_divides:num->num->bool) ((p:num) EXP (k:num))
                  (m:num)
                  ==> (num_divides:num->num->bool)
                      ((p:num) EXP (k:num))
                      (n:num))
             ==> (num_divides:num->num->bool) (m:num) (n:num)) [4]
    proof
      assume !(m':num).
                 (m':num) < (m:num)
                 ==> (!(n:num).
                          (!(p:num) (k:num).
                               (prime:num->bool) (p:num) /\
                               (num_divides:num->num->bool)
                               ((p:num) EXP (k:num))
                               (m':num)
                               ==> (num_divides:num->num->bool)
                                   ((p:num) EXP (k:num))
                                   (n:num))
                          ==> (num_divides:num->num->bool) (m':num)
                              (n:num)) [5];
      !(n:num).
          (!(p:num) (k:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) ((p:num) EXP (k:num))
               (m:num)
               ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
                   (n:num))
          ==> (num_divides:num->num->bool) (m:num) (n:num) [6]
      proof
        let n be num;
        (m:num) = 0
        ==> (!(p:num) (k:num).
                 (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) ((p:num) EXP (k:num))
                 (m:num)
                 ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
                     (n:num))
        ==> (num_divides:num->num->bool) (m:num) (n:num) [7]
        proof
          assume (m:num) = 0 [8];
          !(p:num).
              (n:num) < (p:num)
              ==> (prime:num->bool) (p:num)
              ==> (!(p:num) (k:num).
                       (prime:num->bool) (p:num)
                       ==> (num_divides:num->num->bool)
                           ((p:num) EXP (k:num))
                           (n:num))
              ==> (num_divides:num->num->bool) 0 (n:num) [9]
          proof
            let p be num;
            assume (n:num) < (p:num) [10];
            assume (prime:num->bool) (p:num) [11];
            (p:num) <= (n:num) \/ (n:num) = 0
            ==> (num_divides:num->num->bool) 0 (n:num) [12]
              by MIZ3_HOL_CONTEXT ["*"; ""; ""; ""] (ASM_SIMP_TAC [GSYM NOT_LT; DIVIDES_REFL]),5,8,11,10;
            (num_divides:num->num->bool) (p:num) (n:num)
            ==> (num_divides:num->num->bool) 0 (n:num) [13]
              by MIZ3_HOL_BRANCHES ["*"; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP DIVIDES_LE))),5,8,11,10,12;
            ((prime:num->bool) (p:num)
             ==> (num_divides:num->num->bool) ((p:num) EXP 1) (n:num))
            ==> (num_divides:num->num->bool) 0 (n:num) [14]
              by MIZ3_HOL_BRANCHES ["*"; ""; ""; ""] 1 (ASM_REWRITE_TAC [EXP_1]),5,8,11,10,13;
          qed
            by MIZ3_HOL_BRANCHES ["*"; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPECL [parse_term "p:num"; parse_term "1"]))),5,8,11,10,14;
          (?(p:num). (prime:num->bool) (p:num) /\ (n:num) < (p:num))
          ==> (!(p:num) (k:num).
                   (prime:num->bool) (p:num)
                   ==> (num_divides:num->num->bool)
                       ((p:num) EXP (k:num))
                       (n:num))
          ==> (num_divides:num->num->bool) 0 (n:num) [15]
            by MIZ3_HOL_BRANCHES ["*"; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "p:num") STRIP_ASSUME_TAC)),5,8,9;
          (?(p:num). (prime:num->bool) (p:num) /\ (p:num) > (n:num))
          ==> (!(p:num) (k:num).
                   (prime:num->bool) (p:num)
                   ==> (num_divides:num->num->bool)
                       ((p:num) EXP (k:num))
                       (n:num))
          ==> (num_divides:num->num->bool) 0 (n:num) [16]
            by MIZ3_HOL_BRANCHES ["*"; ""] 1 (REWRITE_TAC [GT]),5,8,15;
          (!(p:num) (k:num).
               (prime:num->bool) (p:num)
               ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
                   (n:num))
          ==> (num_divides:num->num->bool) 0 (n:num) [17]
            by MIZ3_HOL_BRANCHES ["*"; ""] 1 (MP_TAC (SPEC (parse_term "n:num") EUCLID)),5,8,16;
        qed
          by MIZ3_HOL_BRANCHES ["*"; ""] 1 (ASM_REWRITE_TAC [DIVIDES_0]),5,8,17;
        ~((m:num) = 0)
        ==> (!(p:num) (k:num).
                 (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) ((p:num) EXP (k:num))
                 (m:num)
                 ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
                     (n:num))
        ==> (num_divides:num->num->bool) (m:num) (n:num) [18]
        proof
          assume ~((m:num) = 0) [19];
          (m:num) = 1
          ==> (!(p:num) (k:num).
                   (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) ((p:num) EXP (k:num))
                   (m:num)
                   ==> (num_divides:num->num->bool)
                       ((p:num) EXP (k:num))
                       (n:num))
          ==> (num_divides:num->num->bool) (m:num) (n:num) [20]
          proof
            assume (m:num) = 1 [21];
          qed
            by MIZ3_HOL_CONTEXT ["*"; ""; ""] (ASM_REWRITE_TAC [DIVIDES_1]),5,19,21;
          ~((m:num) = 1)
          ==> (!(p:num) (k:num).
                   (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) ((p:num) EXP (k:num))
                   (m:num)
                   ==> (num_divides:num->num->bool)
                       ((p:num) EXP (k:num))
                       (n:num))
          ==> (num_divides:num->num->bool) (m:num) (n:num) [22]
          proof
            assume ~((m:num) = 1) [23];
            2 <= (m:num) [24]
              by MIZ3_HOL_CONTEXT ["*"; ""; ""] (ASM_ARITH_TAC),5,19,23;
            !(p:num) (k:num) (r:num).
                (prime:num->bool) (p:num) /\
                1 <= (k:num) /\
                (num_coprime:num#num->bool) ((p:num),(r:num)) /\
                (m:num) = (p:num) EXP (k:num) * (r:num)
                ==> (!(p:num) (k:num).
                         (prime:num->bool) (p:num) /\
                         (num_divides:num->num->bool)
                         ((p:num) EXP (k:num))
                         (m:num)
                         ==> (num_divides:num->num->bool)
                             ((p:num) EXP (k:num))
                             (n:num))
                ==> (num_divides:num->num->bool) (m:num) (n:num) [25]
            proof
              let p k r be num;
              (m:num) = (p:num) EXP (k:num) * (r:num)
              ==> (num_coprime:num#num->bool) ((p:num),(r:num))
              ==> 1 <= (k:num)
              ==> (prime:num->bool) (p:num)
              ==> (!(p:num) (k:num).
                       (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool)
                       ((p:num) EXP (k:num))
                       (m:num)
                       ==> (num_divides:num->num->bool)
                           ((p:num) EXP (k:num))
                           (n:num))
              ==> (num_divides:num->num->bool) (m:num) (n:num) [26]
              proof
                assume (m:num) = (p:num) EXP (k:num) * (r:num) [27];
                assume (num_coprime:num#num->bool) ((p:num),(r:num)) [28];
                assume 1 <= (k:num) [29];
                assume (prime:num->bool) (p:num) [30];
                (!(p:num) (k:num).
                     (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) ((p:num) EXP (k:num))
                     (m:num)
                     ==> (num_divides:num->num->bool)
                         ((p:num) EXP (k:num))
                         (n:num))
                ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
                    (n:num)
                ==> (num_divides:num->num->bool)
                    ((p:num) EXP (k:num) * (r:num))
                    (n:num) [31]
                proof
                  assume !(p:num) (k:num).
                             (prime:num->bool) (p:num) /\
                             (num_divides:num->num->bool)
                             ((p:num) EXP (k:num))
                             (m:num)
                             ==> (num_divides:num->num->bool)
                                 ((p:num) EXP (k:num))
                                 (n:num) [32];
                  !(s:num).
                      (n:num) = (p:num) EXP (k:num) * (s:num)
                      ==> (?(x:num).
                               (n:num) =
                               ((p:num) EXP (k:num) * (r:num)) *
                               (x:num)) [33]
                  proof
                    let s be num;
                    (n:num) = (p:num) EXP (k:num) * (s:num)
                    ==> (?(x:num).
                             (n:num) =
                             ((p:num) EXP (k:num) * (r:num)) * (x:num)) [34]
                    proof
                      assume (n:num) = (p:num) EXP (k:num) * (s:num) [35];
                      (r:num) = 0
                      ==> ((r:num) < (m:num)
                           ==> (!(n:num).
                                    (!(p:num) (k:num).
                                         (prime:num->bool) (p:num) /\
                                         (num_divides:num->num->bool)
                                         ((p:num) EXP (k:num))
                                         (r:num)
                                         ==> (num_divides:num->num->bool)
                                             ((p:num) EXP (k:num))
                                             (n:num))
                                    ==> (num_divides:num->num->bool)
                                        (r:num)
                                        (n:num)))
                      ==> (num_divides:num->num->bool) (r:num) (s:num) [36]
                      proof
                        assume (r:num) = 0 [37];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MULT_CLAUSES]),19,23,30,29,28,27,32,35,37;
                      ~((r:num) = 0)
                      ==> ((r:num) < (m:num)
                           ==> (!(n:num).
                                    (!(p:num) (k:num).
                                         (prime:num->bool) (p:num) /\
                                         (num_divides:num->num->bool)
                                         ((p:num) EXP (k:num))
                                         (r:num)
                                         ==> (num_divides:num->num->bool)
                                             ((p:num) EXP (k:num))
                                             (n:num))
                                    ==> (num_divides:num->num->bool)
                                        (r:num)
                                        (n:num)))
                      ==> (num_divides:num->num->bool) (r:num) (s:num) [38]
                      proof
                        assume ~((r:num) = 0) [39];
                        ~((p:num) = 0 /\ ~((k:num) = 0) \/
                          (p:num) = 1 \/
                          (k:num) = 0) [40]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_0; PRIME_1; LE_1]),19,23,30,29,28,27,32,35,39;
                        !(q:num) (l:num).
                            (prime:num->bool) (q:num) /\
                            (num_divides:num->num->bool)
                            ((q:num) EXP (l:num))
                            (r:num)
                            ==> (num_divides:num->num->bool)
                                ((q:num) EXP (l:num))
                                (s:num) [41]
                        proof
                          let q l be num;
                          (l:num) = 0
                          ==> (prime:num->bool) (q:num) /\
                              (num_divides:num->num->bool)
                              ((q:num) EXP (l:num))
                              (r:num)
                          ==> (num_divides:num->num->bool)
                              ((q:num) EXP (l:num))
                              (s:num) [42]
                          proof
                            assume (l:num) = 0 [43];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [EXP; DIVIDES_1]),19,23,30,29,28,27,32,35,39,43;
                          ~((l:num) = 0)
                          ==> (prime:num->bool) (q:num) /\
                              (num_divides:num->num->bool)
                              ((q:num) EXP (l:num))
                              (r:num)
                          ==> (num_divides:num->num->bool)
                              ((q:num) EXP (l:num))
                              (s:num) [44]
                          proof
                            assume ~((l:num) = 0) [45];
                            (num_divides:num->num->bool)
                            ((q:num) EXP (l:num))
                            (r:num)
                            ==> (prime:num->bool) (q:num)
                            ==> (num_divides:num->num->bool)
                                ((q:num) EXP (l:num))
                                (s:num) [46]
                            proof
                              assume (num_divides:num->num->bool)
                                     ((q:num) EXP (l:num))
                                     (r:num) [47];
                              assume (prime:num->bool) (q:num) [48];
                              (q:num) = (p:num)
                              ==> (num_divides:num->num->bool)
                                  ((q:num) EXP (l:num))
                                  (s:num) [49]
                              proof
                                assume (q:num) = (p:num) [50];
                                (num_divides:num->num->bool)
                                ((p:num) EXP (l:num))
                                (r:num)
                                ==> (num_coprime:num#num->bool)
                                    ((p:num),(r:num))
                                ==> (num_divides:num->num->bool)
                                    ((p:num) EXP (l:num))
                                    (s:num) [51]
                                proof
                                  assume (num_divides:num->num->bool)
                                         ((p:num) EXP (l:num))
                                         (r:num) [52];
                                  (num_divides:num->num->bool) (p:num)
                                  ((p:num) EXP (l:num)) /\
                                  (num_divides:num->num->bool)
                                  ((p:num) EXP (l:num))
                                  (r:num) [53]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIVIDES_REXP; DIVIDES_REFL]),19,23,30,29,27,32,35,39,45,30,52;
                                  (num_divides:num->num->bool) (p:num)
                                  (r:num) [54]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC DIVIDES_TRANS (parse_term "p EXP l")),19,23,30,29,27,32,35,39,45,30,52,53;
                                  ~(num_divides:num->num->bool) (p:num)
                                   (r:num)
                                  ==> (num_divides:num->num->bool)
                                      ((p:num) EXP (l:num))
                                      (s:num) [55]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "p ==> ~p ==> q"))),19,23,30,29,27,32,35,39,45,30,52,54;
                                  ((num_divides:num->num->bool) (p:num)
                                   (p:num) /\
                                   (num_divides:num->num->bool) (p:num)
                                   (r:num)
                                   ==> (p:num) = 1)
                                  ==> (num_divides:num->num->bool)
                                      ((p:num) EXP (l:num))
                                      (s:num) [56]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [DIVIDES_REFL; PRIME_GE_2; ARITH_RULE (parse_term "2 <= p ==> ~(p = 1)")]),19,23,30,29,27,32,35,39,45,30,52,55;
                                  (!(d:num).
                                       (num_divides:num->num->bool)
                                       (d:num)
                                       (p:num) /\
                                       (num_divides:num->num->bool)
                                       (d:num)
                                       (r:num)
                                       ==> (d:num) = 1)
                                  ==> (num_divides:num->num->bool)
                                      ((p:num) EXP (l:num))
                                      (s:num) [57]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "p:num")))),19,23,30,29,27,32,35,39,45,30,52,56;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [coprime]),19,23,30,29,27,32,35,39,45,30,52,57;
                                (num_coprime:num#num->bool)
                                ((p:num),(r:num))
                                ==> (num_divides:num->num->bool)
                                    ((q:num) EXP (l:num))
                                    (s:num) [58]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST_ALL_TAC),19,23,30,29,27,32,35,39,45,48,47,50,51;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "coprime(p,r)")),19,23,30,29,28,27,32,35,39,45,48,47,50,58;
                              ~((q:num) = (p:num))
                              ==> (num_divides:num->num->bool)
                                  ((q:num) EXP (l:num))
                                  (s:num) [59]
                              proof
                                assume ~((q:num) = (p:num)) [60];
                                (num_coprime:num#num->bool)
                                ((q:num),(p:num)) [61]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DISTINCT_PRIME_COPRIME]),19,23,30,29,28,27,35,39,45,48,47,60;
                                (num_coprime:num#num->bool)
                                ((q:num),(p:num) EXP (k:num)) [62]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COPRIME_EXP),19,23,30,29,28,27,35,39,45,48,47,60,61;
                                (num_divides:num->num->bool)
                                ((q:num) EXP (l:num))
                                ((p:num) EXP (k:num) * (s:num))
                                ==> (num_divides:num->num->bool)
                                    ((q:num) EXP (l:num))
                                    (s:num) [63]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MATCH_MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ] COPRIME_EXP_DIVPROD)))),19,23,30,29,28,27,35,39,45,48,47,60,62;
                                ((prime:num->bool) (q:num) /\
                                 (num_divides:num->num->bool)
                                 ((q:num) EXP (l:num))
                                 (m:num)
                                 ==> (num_divides:num->num->bool)
                                     ((q:num) EXP (l:num))
                                     (n:num))
                                ==> (num_divides:num->num->bool)
                                    ((q:num) EXP (l:num))
                                    (s:num) [64]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [DIVIDES_LMUL]),19,23,30,29,28,27,35,39,45,48,47,60,63;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPECL [parse_term "q:num"; parse_term "l:num"]))),19,23,30,29,28,27,32,35,39,45,48,47,60,64;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "q:num = p")),19,23,30,29,28,27,32,35,39,45,48,47,49,59;
                            (prime:num->bool) (q:num) /\
                            (num_divides:num->num->bool)
                            ((q:num) EXP (l:num))
                            (r:num)
                            ==> (num_divides:num->num->bool)
                                ((q:num) EXP (l:num))
                                (s:num) [65]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),19,23,30,29,28,27,32,35,39,45,46;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [EXP; DIVIDES_1]),19,23,30,29,28,27,32,35,39,45,65;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "l = 0")),19,23,30,29,28,27,32,35,39,42,44;
                        !(p:num) (k:num).
                            (prime:num->bool) (p:num) /\
                            (num_divides:num->num->bool)
                            ((p:num) EXP (k:num))
                            (r:num)
                            ==> (num_divides:num->num->bool)
                                ((p:num) EXP (k:num))
                                (s:num) [66]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "q:num"; parse_term "l:num"]),19,23,30,29,28,27,32,35,39,41;
                        (!(n:num).
                             (!(p:num) (k:num).
                                  (prime:num->bool) (p:num) /\
                                  (num_divides:num->num->bool)
                                  ((p:num) EXP (k:num))
                                  (r:num)
                                  ==> (num_divides:num->num->bool)
                                      ((p:num) EXP (k:num))
                                      (n:num))
                             ==> (num_divides:num->num->bool) (r:num)
                                 (n:num))
                        ==> (num_divides:num->num->bool) (r:num)
                            (s:num) [67]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),19,23,30,29,28,27,32,35,39,66;
                        (~((p:num) = 0 /\ ~((k:num) = 0) \/
                           (p:num) = 1 \/
                           (k:num) = 0)
                         ==> (!(n:num).
                                  (!(p:num) (k:num).
                                       (prime:num->bool) (p:num) /\
                                       (num_divides:num->num->bool)
                                       ((p:num) EXP (k:num))
                                       (r:num)
                                       ==> (num_divides:num->num->bool)
                                           ((p:num) EXP (k:num))
                                           (n:num))
                                  ==> (num_divides:num->num->bool)
                                      (r:num)
                                      (n:num)))
                        ==> (num_divides:num->num->bool) (r:num)
                            (s:num) [68]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),19,23,30,29,28,27,32,35,39,40,67;
                        (~((p:num) EXP (k:num) = 0 \/
                           (p:num) EXP (k:num) = 1)
                         ==> (!(n:num).
                                  (!(p:num) (k:num).
                                       (prime:num->bool) (p:num) /\
                                       (num_divides:num->num->bool)
                                       ((p:num) EXP (k:num))
                                       (r:num)
                                       ==> (num_divides:num->num->bool)
                                           ((p:num) EXP (k:num))
                                           (n:num))
                                  ==> (num_divides:num->num->bool)
                                      (r:num)
                                      (n:num)))
                        ==> (num_divides:num->num->bool) (r:num)
                            (s:num) [69]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXP_EQ_0; EXP_EQ_1]),19,23,30,29,28,27,32,35,39,68;
                        (1 * (r:num) < (p:num) EXP (k:num) * (r:num)
                         ==> (!(n:num).
                                  (!(p:num) (k:num).
                                       (prime:num->bool) (p:num) /\
                                       (num_divides:num->num->bool)
                                       ((p:num) EXP (k:num))
                                       (r:num)
                                       ==> (num_divides:num->num->bool)
                                           ((p:num) EXP (k:num))
                                           (n:num))
                                  ==> (num_divides:num->num->bool)
                                      (r:num)
                                      (n:num)))
                        ==> (num_divides:num->num->bool) (r:num)
                            (s:num) [70]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [LT_MULT_RCANCEL; ARITH_RULE (parse_term "1 < p <=> ~(p = 0 \\/ p = 1)")]),19,23,30,29,28,27,32,35,39,69;
                        ((r:num) < (m:num)
                         ==> (!(n:num).
                                  (!(p:num) (k:num).
                                       (prime:num->bool) (p:num) /\
                                       (num_divides:num->num->bool)
                                       ((p:num) EXP (k:num))
                                       (r:num)
                                       ==> (num_divides:num->num->bool)
                                           ((p:num) EXP (k:num))
                                           (n:num))
                                  ==> (num_divides:num->num->bool)
                                      (r:num)
                                      (n:num)))
                        ==> (num_divides:num->num->bool) (r:num)
                            (s:num) [71]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ARITH_RULE (parse_term "q < p * q <=> 1 * q < p * q")]),19,23,30,29,28,27,32,35,39,70;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),19,23,30,29,28,27,32,35,39,71;
                      ((r:num) < (m:num)
                       ==> (!(n:num).
                                (!(p:num) (k:num).
                                     (prime:num->bool) (p:num) /\
                                     (num_divides:num->num->bool)
                                     ((p:num) EXP (k:num))
                                     (r:num)
                                     ==> (num_divides:num->num->bool)
                                         ((p:num) EXP (k:num))
                                         (n:num))
                                ==> (num_divides:num->num->bool)
                                    (r:num)
                                    (n:num)))
                      ==> (num_divides:num->num->bool) (r:num) (s:num) [72]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "r = 0")),19,23,30,29,28,27,32,35,36,38;
                      (num_divides:num->num->bool) (r:num) (s:num) [73]
                        by MIZ3_HOL_BRANCHES ["*"; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REMOVE_THEN "*" ((o) MP_TAC (SPEC (parse_term "r:num")))),5,19,23,30,29,28,27,32,35,72;
                      (num_divides:num->num->bool)
                      ((p:num) EXP (k:num) * (r:num))
                      ((p:num) EXP (k:num) * (s:num)) [74]
                        by MIZ3_HOL_BRANCHES ["*"; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_MUL_L),5,19,23,30,29,28,27,32,35,73;
                    qed
                      by MIZ3_HOL_BRANCHES ["*"; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM divides]),5,19,23,30,29,28,27,32,35,74;
                  qed
                    by MIZ3_HOL_BRANCHES ["*"; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),5,19,23,30,29,28,27,32,34;
                  !(x:num).
                      (n:num) = (p:num) EXP (k:num) * (x:num)
                      ==> (?(x:num).
                               (n:num) =
                               ((p:num) EXP (k:num) * (r:num)) *
                               (x:num)) [75]
                    by MIZ3_HOL_BRANCHES ["*"; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "s:num")),5,19,23,30,29,28,27,32,33;
                qed
                  by MIZ3_HOL_BRANCHES ["*"; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [divides; LEFT_IMP_EXISTS_THM]),5,19,23,30,29,28,27,32,75;
              qed by MIZ3_HOL_BRANCHES ["*"; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (fun th ->
     then_
       (then_ (MP_TAC (SPECL [parse_term "p:num"; parse_term "k:num"] th))
          (ASM_REWRITE_TAC [NUMBER_RULE (parse_term "a divides (a * b)")]))
       (ASSUME_TAC th))),5,19,23,30,29,28,27,31;
            qed
              by MIZ3_HOL_BRANCHES ["*"; ""; ""] 1 (STRIP_TAC),5,19,23,26;
            !(p:num) (k:num) (m':num).
                (prime:num->bool) (p:num) /\
                1 <= (k:num) /\
                (num_coprime:num#num->bool) ((p:num),(m':num)) /\
                (m:num) = (p:num) EXP (k:num) * (m':num)
                ==> (!(p:num) (k:num).
                         (prime:num->bool) (p:num) /\
                         (num_divides:num->num->bool)
                         ((p:num) EXP (k:num))
                         (m:num)
                         ==> (num_divides:num->num->bool)
                             ((p:num) EXP (k:num))
                             (n:num))
                ==> (num_divides:num->num->bool) (m:num) (n:num) [76]
              by MIZ3_HOL_BRANCHES ["*"; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "p:num"; parse_term "k:num"; parse_term "r:num"]),5,19,23,25;
            (?(p:num) (k:num) (m':num).
                 (prime:num->bool) (p:num) /\
                 1 <= (k:num) /\
                 (num_coprime:num#num->bool) ((p:num),(m':num)) /\
                 (m:num) = (p:num) EXP (k:num) * (m':num))
            ==> (!(p:num) (k:num).
                     (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) ((p:num) EXP (k:num))
                     (m:num)
                     ==> (num_divides:num->num->bool)
                         ((p:num) EXP (k:num))
                         (n:num))
            ==> (num_divides:num->num->bool) (m:num) (n:num) [77]
              by MIZ3_HOL_BRANCHES ["*"; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),5,19,23,76;
            (2 <= (m:num)
             ==> (?(p:num) (k:num) (m':num).
                      (prime:num->bool) (p:num) /\
                      1 <= (k:num) /\
                      (num_coprime:num#num->bool) ((p:num),(m':num)) /\
                      (m:num) = (p:num) EXP (k:num) * (m':num)))
            ==> (!(p:num) (k:num).
                     (prime:num->bool) (p:num) /\
                     (num_divides:num->num->bool) ((p:num) EXP (k:num))
                     (m:num)
                     ==> (num_divides:num->num->bool)
                         ((p:num) EXP (k:num))
                         (n:num))
            ==> (num_divides:num->num->bool) (m:num) (n:num) [78]
              by MIZ3_HOL_BRANCHES ["*"; ""; ""] 2 (ANTS_TAC),5,19,23,24,77;
            (!(p:num) (k:num).
                 (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) ((p:num) EXP (k:num))
                 (m:num)
                 ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
                     (n:num))
            ==> (num_divides:num->num->bool) (m:num) (n:num) [79]
              by MIZ3_HOL_BRANCHES ["*"; ""; ""] 1 (MP_TAC (SPEC (parse_term "m:num") PRIMEPOW_FACTOR)),5,19,23,78;
          qed
            by MIZ3_HOL_BRANCHES ["*"; ""; ""] 1 (ASM_REWRITE_TAC [DIVIDES_1]),5,19,23,79;
          (!(p:num) (k:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) ((p:num) EXP (k:num))
               (m:num)
               ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
                   (n:num))
          ==> (num_divides:num->num->bool) (m:num) (n:num) [80]
            by MIZ3_HOL_BRANCHES ["*"; ""] 2 (ASM_CASES_TAC (parse_term "m = 1")),5,19,20,22;
        qed
          by MIZ3_HOL_BRANCHES ["*"; ""] 1 (ASM_REWRITE_TAC [DIVIDES_0]),5,19,80;
      qed
        by MIZ3_HOL_BRANCHES ["*"] 2 (ASM_CASES_TAC (parse_term "m = 0")),5,7,18;
    qed
      by MIZ3_HOL_BRANCHES ["*"] 1 (X_GEN_TAC (parse_term "n:num")),5,6;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (LABEL_TAC "*")),4;
  !(m:num) (n:num).
      (!(p:num) (k:num).
           (prime:num->bool) (p:num) /\
           (num_divides:num->num->bool) ((p:num) EXP (k:num)) (m:num)
           ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
               (n:num))
      ==> (num_divides:num->num->bool) (m:num) (n:num) [81]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC num_WF),3;
  (!(m:num) (n:num).
       (num_divides:num->num->bool) (m:num) (n:num)
       ==> (!(p:num) (k:num).
                (prime:num->bool) (p:num) /\
                (num_divides:num->num->bool) ((p:num) EXP (k:num))
                (m:num)
                ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
                    (n:num))) /\
  (!(m:num) (n:num).
       (!(p:num) (k:num).
            (prime:num->bool) (p:num) /\
            (num_divides:num->num->bool) ((p:num) EXP (k:num)) (m:num)
            ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
                (n:num))
       ==> (num_divides:num->num->bool) (m:num) (n:num)) [82]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,81;
  !(m:num) (n:num).
      ((num_divides:num->num->bool) (m:num) (n:num)
       ==> (!(p:num) (k:num).
                (prime:num->bool) (p:num) /\
                (num_divides:num->num->bool) ((p:num) EXP (k:num))
                (m:num)
                ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
                    (n:num))) /\
      ((!(p:num) (k:num).
            (prime:num->bool) (p:num) /\
            (num_divides:num->num->bool) ((p:num) EXP (k:num)) (m:num)
            ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
                (n:num))
       ==> (num_divides:num->num->bool) (m:num) (n:num)) [83]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_AND_THM]),82;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [TAUT (parse_term "(p <=> q) <=> (p ==> q) /\\ (q ==> p)")]),83;
|miz}));;

let PRIMEPOW_DIVISORS_EQ = Miz3_inline.prove
 (`!m n. m = n <=>
         !p k. prime p ==> (p EXP k divides m <=> p EXP k divides n)`,
  ("@binding:Library/prime.ml:1186:4:PRIMEPOW_DIVISORS_EQ:0", {miz|!(m:num) (n:num).
    ((m:num) = (n:num)) =
    (!(p:num) (k:num).
         (prime:num->bool) (p:num)
         ==> (num_divides:num->num->bool) ((p:num) EXP (k:num)) (m:num) =
             (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num)) [1] by MESON_TAC [DIVIDES_ANTISYM; PRIMEPOW_DIVISORS_DIVIDES];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A binary form of the Chinese Remainder Theorem.                           *)
(* ------------------------------------------------------------------------- *)

let CHINESE_REMAINDER = Miz3_inline.prove
 (`!a b u v. coprime(a,b) /\ ~(a = 0) /\ ~(b = 0)
             ==> ?x q1 q2. x = u + q1 * a /\ x = v + q2 * b`,
  ("@binding:Library/prime.ml:1195:4:CHINESE_REMAINDER:0", {miz|!(a:num) (b:num) (u:num) (v:num).
    (num_coprime:num#num->bool) ((a:num),(b:num)) /\
    ~((a:num) = 0) /\
    ~((b:num) = 0)
    ==> (?(x:num) (q1:num) (q2:num).
             (x:num) = (u:num) + (q1:num) * (a:num) /\
             (x:num) = (v:num) + (q2:num) * (b:num)) [1]
proof
  !(u:num) (a:num) (v:num) (b:num).
      ~((b:num) = 0)
      ==> ~((a:num) = 0)
      ==> (num_coprime:num#num->bool) ((a:num),(b:num))
      ==> (?(x:num) (q1:num) (q2:num).
               (x:num) = (u:num) + (q1:num) * (a:num) /\
               (x:num) = (v:num) + (q2:num) * (b:num)) [2]
  proof
    let u a v b be num;
    assume ~((b:num) = 0) [3];
    assume ~((a:num) = 0) [4];
    assume (num_coprime:num#num->bool) ((a:num),(b:num)) [5];
    (num_coprime:num#num->bool) ((a:num),(b:num))
    ==> (!(d:num).
             ((num_divides:num->num->bool) (d:num) (a:num) /\
              (num_divides:num->num->bool) (d:num) (b:num)) =
             (d:num) =
             1) [6]
      by MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC [GSYM DIVIDES_GCD; COPRIME_GCD; DIVIDES_ONE]),4,3;
    !(d:num).
        ((num_divides:num->num->bool) (d:num) (a:num) /\
         (num_divides:num->num->bool) (d:num) (b:num)) =
        (d:num) =
        1 [7]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "coprime(a,b)")),5,4,3,6;
    !(x1:num) (y1:num).
        (a:num) * (x1:num) = (b:num) * (y1:num) + 1
        ==> (?(x:num) (y:num).
                 (b:num) * (x:num) = (a:num) * (y:num) + 1)
        ==> (?(x:num) (q1:num) (q2:num).
                 (x:num) = (u:num) + (q1:num) * (a:num) /\
                 (x:num) = (v:num) + (q2:num) * (b:num)) [8]
    proof
      let x1 y1 be num;
      assume (a:num) * (x1:num) = (b:num) * (y1:num) + 1 [9];
      !(x2:num) (y2:num).
          (b:num) * (x2:num) = (a:num) * (y2:num) + 1
          ==> (?(x:num) (q1:num) (q2:num).
                   (x:num) = (u:num) + (q1:num) * (a:num) /\
                   (x:num) = (v:num) + (q2:num) * (b:num)) [10]
      proof
        let x2 y2 be num;
        assume (b:num) * (x2:num) = (a:num) * (y2:num) + 1 [11];
        (a:num) * (v:num) * (x1:num) +
        (a:num) * (u:num) * (y2:num) +
        (u:num) =
        (u:num) +
        (a:num) * (v:num) * (x1:num) +
        (a:num) * (u:num) * (y2:num) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [ADD_AC]),5,4,3,9,11;
        (v:num) * (a:num) * (x1:num) +
        (u:num) * (a:num) * (y2:num) +
        (u:num) =
        (u:num) +
        ((v:num) * (x1:num)) * (a:num) +
        ((u:num) * (y2:num)) * (a:num) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [MULT_AC]),5,4,3,9,11,12;
        (v:num) * (a:num) * (x1:num) +
        (u:num) * ((a:num) * (y2:num) + 1) =
        (u:num) + ((v:num) * (x1:num) + (u:num) * (y2:num)) * (a:num) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_ADD_DISTRIB; RIGHT_ADD_DISTRIB; MULT_CLAUSES]),5,4,3,9,11,13;
        (v:num) * (a:num) * (x1:num) + (u:num) * (b:num) * (x2:num) =
        (u:num) + ((v:num) * (x1:num) + (u:num) * (y2:num)) * (a:num) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SUBST1_TAC (ASSUME (parse_term "b * x2 = a * y2 + 1"))),5,4,3,9,11,14;
        ((b:num) * (v:num) * (y1:num) + (v:num)) +
        (b:num) * (u:num) * (x2:num) =
        (v:num) +
        (b:num) * (v:num) * (y1:num) +
        (b:num) * (u:num) * (x2:num) [16]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [ADD_AC]),5,4,3,9,11;
        ((v:num) * (b:num) * (y1:num) + (v:num)) +
        (u:num) * (b:num) * (x2:num) =
        (v:num) +
        ((v:num) * (y1:num)) * (b:num) +
        ((u:num) * (x2:num)) * (b:num) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [MULT_AC]),5,4,3,9,11,16;
        (v:num) * ((b:num) * (y1:num) + 1) +
        (u:num) * (b:num) * (x2:num) =
        (v:num) + ((v:num) * (y1:num) + (u:num) * (x2:num)) * (b:num) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_ADD_DISTRIB; RIGHT_ADD_DISTRIB; MULT_CLAUSES]),5,4,3,9,11,17;
        (v:num) * (a:num) * (x1:num) + (u:num) * (b:num) * (x2:num) =
        (v:num) + ((v:num) * (y1:num) + (u:num) * (x2:num)) * (b:num) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SUBST1_TAC (ASSUME (parse_term "a * x1 = b * y1 + 1"))),5,4,3,9,11,18;
        (v:num) * (a:num) * (x1:num) + (u:num) * (b:num) * (x2:num) =
        (u:num) + ((v:num) * (x1:num) + (u:num) * (y2:num)) * (a:num) /\
        (v:num) * (a:num) * (x1:num) + (u:num) * (b:num) * (x2:num) =
        (v:num) + ((v:num) * (y1:num) + (u:num) * (x2:num)) * (b:num) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,9,11,15,19;
        ?(q2:num).
            (v:num) * (a:num) * (x1:num) + (u:num) * (b:num) * (x2:num) =
            (u:num) +
            ((v:num) * (x1:num) + (u:num) * (y2:num)) * (a:num) /\
            (v:num) * (a:num) * (x1:num) + (u:num) * (b:num) * (x2:num) =
            (v:num) + (q2:num) * (b:num) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "v * y1 + u * x2:num")),5,4,3,9,11,20;
        ?(q1:num) (q2:num).
            (v:num) * (a:num) * (x1:num) + (u:num) * (b:num) * (x2:num) =
            (u:num) + (q1:num) * (a:num) /\
            (v:num) * (a:num) * (x1:num) + (u:num) * (b:num) * (x2:num) =
            (v:num) + (q2:num) * (b:num) [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "v * x1 + u * y2:num")),5,4,3,9,11,21;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "v * a * x1 + u * b * x2:num")),5,4,3,9,11,22;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "x2:num") (X_CHOOSE_TAC (parse_term "y2:num")))),5,4,3,9,10;
    (?(x:num) (y:num). (a:num) * (x:num) = (b:num) * (y:num) + 1)
    ==> (?(x:num) (y:num). (b:num) * (x:num) = (a:num) * (y:num) + 1)
    ==> (?(x:num) (q1:num) (q2:num).
             (x:num) = (u:num) + (q1:num) * (a:num) /\
             (x:num) = (v:num) + (q2:num) * (b:num)) [23]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "x1:num") (X_CHOOSE_TAC (parse_term "y1:num")))),5,4,3,8;
    (?(d:num) (x:num) (y:num).
         (d:num) = 1 /\ (a:num) * (x:num) = (b:num) * (y:num) + (d:num))
    ==> (?(d:num) (x:num) (y:num).
             (d:num) = 1 /\
             (b:num) * (x:num) = (a:num) * (y:num) + (d:num))
    ==> (?(x:num) (q1:num) (q2:num).
             (x:num) = (u:num) + (q1:num) * (a:num) /\
             (x:num) = (v:num) + (q2:num) * (b:num)) [24]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term \"(?d x y. (d = 1) /\\\\ P x y d) <=> (?x y. P x y 1)\"),\n      (MESON_TAC [])) in\nREWRITE_TAC [lemma]"),5,4,3,23;
    (?(d:num) (x:num) (y:num).
         ((num_divides:num->num->bool) (d:num) (a:num) /\
          (num_divides:num->num->bool) (d:num) (b:num)) /\
         (a:num) * (x:num) = (b:num) * (y:num) + (d:num))
    ==> (?(d:num) (x:num) (y:num).
             ((num_divides:num->num->bool) (d:num) (b:num) /\
              (num_divides:num->num->bool) (d:num) (a:num)) /\
             (b:num) * (x:num) = (a:num) * (y:num) + (d:num))
    ==> (?(x:num) (q1:num) (q2:num).
             (x:num) = (u:num) + (q1:num) * (a:num) /\
             (x:num) = (v:num) + (q2:num) * (b:num)) [25]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!d. d divides a /\\ d divides b <=> (d = 1)")
  (fun th -> REWRITE_TAC [th; ONCE_REWRITE_RULE [CONJ_SYM] th])),5,4,3,7,24;
    (~((a:num) = 0)
     ==> (?(d:num) (x:num) (y:num).
              (num_divides:num->num->bool) (d:num) (a:num) /\
              (num_divides:num->num->bool) (d:num) (b:num) /\
              (a:num) * (x:num) = (b:num) * (y:num) + (d:num)))
    ==> (~((b:num) = 0)
         ==> (?(d:num) (x:num) (y:num).
                  (num_divides:num->num->bool) (d:num) (b:num) /\
                  (num_divides:num->num->bool) (d:num) (a:num) /\
                  (b:num) * (x:num) = (a:num) * (y:num) + (d:num)))
    ==> (?(x:num) (q1:num) (q2:num).
             (x:num) = (u:num) + (q1:num) * (a:num) /\
             (x:num) = (v:num) + (q2:num) * (b:num)) [26]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [CONJ_ASSOC]),5,4,3,25;
    (~((b:num) = 0)
     ==> (?(d:num) (x:num) (y:num).
              (num_divides:num->num->bool) (d:num) (b:num) /\
              (num_divides:num->num->bool) (d:num) (a:num) /\
              (b:num) * (x:num) = (a:num) * (y:num) + (d:num)))
    ==> (?(x:num) (q1:num) (q2:num).
             (x:num) = (u:num) + (q1:num) * (a:num) /\
             (x:num) = (v:num) + (q2:num) * (b:num)) [27]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (SPECL [parse_term "a:num"; parse_term "b:num"] BEZOUT_ADD_STRONG)),5,4,3,26;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (SPECL [parse_term "b:num"; parse_term "a:num"] BEZOUT_ADD_STRONG)),5,4,3,27;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Index of a (usually prime) divisor of a number.                           *)
(* ------------------------------------------------------------------------- *)

let FINITE_EXP_LE = Miz3_inline.prove
 (`!P p n. 2 <= p ==> FINITE {j | P j /\ p EXP j <= n}`,
  ("@binding:Library/prime.ml:1225:4:FINITE_EXP_LE:0", {miz|!(P:num->bool) (p:num) (n:num).
    2 <= (p:num)
    ==> (FINITE:(num->bool)->bool)
        {(j:num) | (P:num->bool) (j:num) /\
                   (p:num) EXP (j:num) <= (n:num)} [1]
proof
  let P be num->bool;
  let p n be num;
  assume 2 <= (p:num) [2];
  !(i:num).
      (P:num->bool) (i:num) /\ (p:num) EXP (i:num) <= (n:num)
      ==> (i:num) <= (n:num) [3]
  proof
    let i be num;
    (p:num) EXP (i:num) <= (n:num)
    ==> (P:num->bool) (i:num)
    ==> (i:num) <= (n:num) [4]
    proof
      assume (p:num) EXP (i:num) <= (n:num) [5];
      assume (P:num->bool) (i:num) [6];
      (i:num) <= 2 EXP (i:num) /\ 2 EXP (i:num) <= (p:num) EXP (i:num) [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [EXP_MONO_LE_IMP; LT_POW2_REFL; LT_IMP_LE]),2,6,5;
      (i:num) <= (p:num) EXP (i:num) [8]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRANS_TAC LE_TRANS (parse_term "2 EXP i")),2,6,5,7;
      (i:num) <= (p:num) EXP (i:num) /\ (p:num) EXP (i:num) <= (n:num) [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),2,6,5,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRANS_TAC LE_TRANS (parse_term "p EXP i")),2,6,5,9;
  qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),2,4;
  !(x:num).
      (P:num->bool) (x:num) /\ (p:num) EXP (x:num) <= (n:num)
      ==> (x:num) <= (n:num) [10]
    by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "i:num")),2,3;
  (FINITE:(num->bool)->bool) (0..(n:num)) /\
  {(j:num) | (P:num->bool) (j:num) /\ (p:num) EXP (j:num) <= (n:num)} SUBSET
  0..(n:num) [11]
    by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [FINITE_NUMSEG; SUBSET; IN_ELIM_THM; LE_0; IN_NUMSEG]),2,10;
  ?(t:num->bool).
      (FINITE:(num->bool)->bool) (t:num->bool) /\
      {(j:num) | (P:num->bool) (j:num) /\
                 (p:num) EXP (j:num) <= (n:num)} SUBSET
      (t:num->bool) [12]
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "0..n")),2,11;
qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC FINITE_SUBSET),2,12;
|miz}));;

let FINITE_INDICES = Miz3_inline.prove
 (`!P p n. 2 <= p /\ ~(n = 0) ==> FINITE {j | P j /\ p EXP j divides n}`,
  ("@binding:Library/prime.ml:1234:4:FINITE_INDICES:0", {miz|!(P:num->bool) (p:num) (n:num).
    2 <= (p:num) /\ ~((n:num) = 0)
    ==> (FINITE:(num->bool)->bool)
        {(j:num) | (P:num->bool) (j:num) /\
                   (num_divides:num->num->bool) ((p:num) EXP (j:num))
                   (n:num)} [1]
proof
  !(P:num->bool) (p:num) (n:num).
      ~((n:num) = 0)
      ==> 2 <= (p:num)
      ==> (FINITE:(num->bool)->bool)
          {(j:num) | (P:num->bool) (j:num) /\
                     (num_divides:num->num->bool) ((p:num) EXP (j:num))
                     (n:num)} [2]
  proof
    let P be num->bool;
    let p n be num;
    assume ~((n:num) = 0) [3];
    assume 2 <= (p:num) [4];
    !(x:num).
        (P:num->bool) (x:num) /\
        (num_divides:num->num->bool) ((p:num) EXP (x:num)) (n:num)
        ==> (P:num->bool) (x:num) /\ (p:num) EXP (x:num) <= (n:num) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [DIVIDES_LE]),4,3;
    {(j:num) | (P:num->bool) (j:num) /\
               (num_divides:num->num->bool) ((p:num) EXP (j:num))
               (n:num)} SUBSET
    {(j:num) | (P:num->bool) (j:num) /\ (p:num) EXP (j:num) <= (n:num)} [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SUBSET; IN_ELIM_THM]),4,3,5;
    ((((/\) :bool->bool->bool)
    ((FINITE :(num->bool)->bool)
     ((GSPEC :(num->bool)->num->bool)
      (\(v :num).
       (((?) :(num->bool)->bool)
        (\(j :num).
         ((((SETSPEC :num->bool->num->bool) (v :num))
           ((((/\) :bool->bool->bool) ((P :num->bool) (j :num)))
            ((((<=) :num->num->bool)
              ((((EXP) :num->num->num) (p :num)) (j :num))) (n :num))))
          (j :num))))))))
    ((((SUBSET) :(num->bool)->(num->bool)->bool)
     ((GSPEC :(num->bool)->num->bool)
      (\(v :num).
       (((?) :(num->bool)->bool)
        (\(j :num).
         ((((SETSPEC :num->bool->num->bool) (v :num))
           ((((/\) :bool->bool->bool) ((P :num->bool) (j :num)))
            (((num_divides :num->num->bool)
              ((((EXP) :num->num->num) (p :num)) (j :num))) (n :num))))
          (j :num)))))))
    ((GSPEC :(num->bool)->num->bool)
     (\(v :num).
      (((?) :(num->bool)->bool)
       (\(j :num).
        ((((SETSPEC :num->bool->num->bool) (v :num))
          ((((/\) :bool->bool->bool) ((P :num->bool) (j :num)))
           ((((<=) :num->num->bool)
             ((((EXP) :num->num->num) (p :num)) (j :num))) (n :num))))
         (j :num)))))))) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [FINITE_EXP_LE]),4,3,6;
    ?(t:num->bool).
        (FINITE:(num->bool)->bool) (t:num->bool) /\
        {(j:num) | (P:num->bool) (j:num) /\
                   (num_divides:num->num->bool) ((p:num) EXP (j:num))
                   (n:num)} SUBSET
        (t:num->bool) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "{j | P j /\\ p EXP j <= n}")),4,3,7;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),4,3,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let index_def = new_definition
 `index p n = if p <= 1 \/ n = 0 then 0
              else CARD {j | 1 <= j /\ p EXP j divides n}`;;

let INDEX_0 = Miz3_inline.prove
 (`!p. index p 0 = 0`,
  ("@binding:Library/prime.ml:1245:4:INDEX_0:0", {miz|!(p:num). (index:num->num->num) (p:num) 0 = 0 [1] by REWRITE_TAC [index_def];
|miz}));;

let PRIMEPOW_DIVIDES_INDEX = Miz3_inline.prove
 (`!n p k. p EXP k divides n <=> n = 0 \/ p = 1 \/ k <= index p n`,
  ("@binding:Library/prime.ml:1249:4:PRIMEPOW_DIVIDES_INDEX:0", {miz|!(n:num) (p:num) (k:num).
    (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num) =
    ((n:num) = 0 \/
     (p:num) = 1 \/
     (k:num) <= (index:num->num->num) (p:num) (n:num)) [1]
proof
  !(k:num) (p:num) (n:num).
      (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num) =
      ((n:num) = 0 \/
       (p:num) = 1 \/
       (k:num) <= (index:num->num->num) (p:num) (n:num)) [2]
  proof
    let k p n be num;
    (n:num) = 0
    ==> (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num) =
        ((n:num) = 0 \/
         (p:num) = 1 \/
         (k:num) <= (index:num->num->num) (p:num) (n:num)) [3]
    proof
      assume (n:num) = 0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INDEX_0; DIVIDES_0; EXP_EQ_0]),4;
    ~((n:num) = 0)
    ==> (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num) =
        ((n:num) = 0 \/
         (p:num) = 1 \/
         (k:num) <= (index:num->num->num) (p:num) (n:num)) [5]
    proof
      assume ~((n:num) = 0) [6];
      (p:num) = 0
      ==> (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num) =
          ((p:num) = 1 \/
           (k:num) <= (index:num->num->num) (p:num) (n:num)) [7]
      proof
        assume (p:num) = 0 [8];
        if (k:num) = 0 then (T:bool) else ~((k:num) <= 0) [9]
          by MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC [CONJUNCT1 LE; COND_ID]),6,8;
        if (k:num) = 0
         then (num_divides:num->num->bool) 1 (n:num) =
             (0 = 1 \/ (k:num) <= (index:num->num->num) 0 (n:num))
         else (num_divides:num->num->bool) 0 (n:num) =
             (0 = 1 \/ (k:num) <= (index:num->num->num) 0 (n:num)) [10]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [LE_0; DIVIDES_1; ARITH; index_def; DIVIDES_ZERO]),6,8,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [EXP_ZERO; COND_RAND; COND_RATOR]),6,8,10;
      ~((p:num) = 0)
      ==> (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num) =
          ((p:num) = 1 \/
           (k:num) <= (index:num->num->num) (p:num) (n:num)) [11]
      proof
        assume ~((p:num) = 0) [12];
        (p:num) = 1
        ==> (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num) =
            ((p:num) = 1 \/
             (k:num) <=
             (if (p:num) <= 1
              then 0
              else (CARD:(num->bool)->num)
                   {(j:num) | 1 <= (j:num) /\
                              (num_divides:num->num->bool)
                              ((p:num) EXP (j:num))
                              (n:num)})) [13]
        proof
          assume (p:num) = 1 [14];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [EXP_ONE; DIVIDES_1]),6,12,14;
        ~((p:num) = 1)
        ==> (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num) =
            ((p:num) = 1 \/
             (k:num) <=
             (if (p:num) <= 1
              then 0
              else (CARD:(num->bool)->num)
                   {(j:num) | 1 <= (j:num) /\
                              (num_divides:num->num->bool)
                              ((p:num) EXP (j:num))
                              (n:num)})) [15]
        proof
          assume ~((p:num) = 1) [16];
          (p:num) <= 1
          ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
              (n:num) =
              ((k:num) <= 0) [17]
          proof
            assume (p:num) <= 1 [18];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_ARITH_TAC),6,12,16,18;
          ~((p:num) <= 1)
          ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
              (n:num) =
              ((k:num) <=
               (CARD:(num->bool)->num)
               {(j:num) | 1 <= (j:num) /\
                          (num_divides:num->num->bool)
                          ((p:num) EXP (j:num))
                          (n:num)}) [19]
          proof
            assume ~((p:num) <= 1) [20];
            2 <= (p:num) [21]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_ARITH_TAC),6,12,16,20;
            2 <= (p:num)
            ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
                (n:num) =
                ((k:num) <=
                 (CARD:(num->bool)->num)
                 {(j:num) | 1 <= (j:num) /\
                            (num_divides:num->num->bool)
                            ((p:num) EXP (j:num))
                            (n:num)}) [22]
            proof
              assume 2 <= (p:num) [23];
              !(a:num).
                  (num_divides:num->num->bool) ((p:num) EXP (a:num))
                  (n:num) /\
                  (!(l:num).
                       (a:num) < (l:num)
                       ==> ~(num_divides:num->num->bool)
                            ((p:num) EXP (l:num))
                            (n:num))
                  ==> (num_divides:num->num->bool)
                      ((p:num) EXP (k:num))
                      (n:num) =
                      ((k:num) <=
                       (CARD:(num->bool)->num)
                       {(j:num) | 1 <= (j:num) /\
                                  (num_divides:num->num->bool)
                                  ((p:num) EXP (j:num))
                                  (n:num)}) [24]
              proof
                let a be num;
                (!(l:num).
                     (a:num) < (l:num)
                     ==> ~(num_divides:num->num->bool)
                          ((p:num) EXP (l:num))
                          (n:num))
                ==> (num_divides:num->num->bool) ((p:num) EXP (a:num))
                    (n:num)
                ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
                    (n:num) =
                    ((k:num) <=
                     (CARD:(num->bool)->num)
                     {(j:num) | 1 <= (j:num) /\
                                (num_divides:num->num->bool)
                                ((p:num) EXP (j:num))
                                (n:num)}) [25]
                proof
                  assume !(l:num).
                             (a:num) < (l:num)
                             ==> ~(num_divides:num->num->bool)
                                  ((p:num) EXP (l:num))
                                  (n:num) [26];
                  assume (num_divides:num->num->bool)
                         ((p:num) EXP (a:num))
                         (n:num) [27];
                  !(k:num).
                      (num_divides:num->num->bool)
                      ((p:num) EXP (k:num))
                      (n:num) =
                      ((k:num) <= (a:num)) [28]
                  proof
                    let k be num;
                    (num_divides:num->num->bool) ((p:num) EXP (k:num))
                    (n:num)
                    ==> (k:num) <= (a:num) [29]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [NOT_LE]),6,12,16,20,23,27,26;
                    (k:num) <= (a:num)
                    ==> (num_divides:num->num->bool)
                        ((p:num) EXP (k:num))
                        (n:num) [30]
                    proof
                      assume (k:num) <= (a:num) [31];
                      (num_divides:num->num->bool)
                      ((p:num) EXP (k:num))
                      ((p:num) EXP (a:num)) /\
                      (num_divides:num->num->bool)
                      ((p:num) EXP (a:num))
                      (n:num) [32]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [DIVIDES_EXP_LE]),6,12,16,20,23,27,26,31;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC DIVIDES_TRANS (parse_term "p EXP a")),6,12,16,20,23,27,26,31,32;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (EQ_TAC),6,12,16,20,23,27,26,29,30;
                  (!(k:num).
                       (num_divides:num->num->bool)
                       ((p:num) EXP (k:num))
                       (n:num) =
                       ((k:num) <= (a:num)))
                  ==> (num_divides:num->num->bool)
                      ((p:num) EXP (k:num))
                      (n:num) =
                      ((k:num) <=
                       (CARD:(num->bool)->num)
                       {(j:num) | 1 <= (j:num) /\
                                  (num_divides:num->num->bool)
                                  ((p:num) EXP (j:num))
                                  (n:num)}) [33]
                  proof
                    assume !(k:num).
                               (num_divides:num->num->bool)
                               ((p:num) EXP (k:num))
                               (n:num) =
                               ((k:num) <= (a:num)) [34];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [GSYM numseg; CARD_NUMSEG_1]),6,12,16,20,23,27,26,34;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!k. p EXP k divides n <=> k <= a") ASSUME_TAC),6,12,16,20,23,27,26,28,33;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),6,12,16,20,23,25;
              !(k':num).
                  (num_divides:num->num->bool) ((p:num) EXP (k':num))
                  (n:num) /\
                  (!(l:num).
                       (k':num) < (l:num)
                       ==> ~(num_divides:num->num->bool)
                            ((p:num) EXP (l:num))
                            (n:num))
                  ==> (num_divides:num->num->bool)
                      ((p:num) EXP (k:num))
                      (n:num) =
                      ((k:num) <=
                       (CARD:(num->bool)->num)
                       {(j:num) | 1 <= (j:num) /\
                                  (num_divides:num->num->bool)
                                  ((p:num) EXP (j:num))
                                  (n:num)}) [35]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "a:num")),6,12,16,20,23,24;
              (~((n:num) = 0) /\ 2 <= (p:num)
               ==> (?(k:num).
                        (num_divides:num->num->bool)
                        ((p:num) EXP (k:num))
                        (n:num) /\
                        (!(l:num).
                             (k:num) < (l:num)
                             ==> ~(num_divides:num->num->bool)
                                  ((p:num) EXP (l:num))
                                  (n:num))))
              ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
                  (n:num) =
                  ((k:num) <=
                   (CARD:(num->bool)->num)
                   {(j:num) | 1 <= (j:num) /\
                              (num_divides:num->num->bool)
                              ((p:num) EXP (j:num))
                              (n:num)}) [36]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [LEFT_IMP_EXISTS_THM]),6,12,16,20,23,35;
              (num_divides:num->num->bool) ((p:num) EXP (k:num))
              (n:num) =
              ((k:num) <=
               (CARD:(num->bool)->num)
               {(j:num) | 1 <= (j:num) /\
                          (num_divides:num->num->bool)
                          ((p:num) EXP (j:num))
                          (n:num)}) [37]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC (ISPECL [parse_term "n:num"; parse_term "p:num"] FACTORIZATION_INDEX)),6,12,16,20,23,36;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC),6,12,16,20,23,37;
            (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num) =
            ((k:num) <=
             (CARD:(num->bool)->num)
             {(j:num) | 1 <= (j:num) /\
                        (num_divides:num->num->bool)
                        ((p:num) EXP (j:num))
                        (n:num)}) [38]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "2 <= p") ASSUME_TAC),6,12,16,20,21,22;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ALL_TAC),6,12,16,20,38;
          (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num) =
          ((k:num) <=
           (if (p:num) <= 1
            then 0
            else (CARD:(num->bool)->num)
                 {(j:num) | 1 <= (j:num) /\
                            (num_divides:num->num->bool)
                            ((p:num) EXP (j:num))
                            (n:num)})) [39]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),6,12,16,17,19;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [EXP_ONE; DIVIDES_1]),6,12,16,39;
        (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num) =
        ((p:num) = 1 \/
         (k:num) <=
         (if (p:num) <= 1
          then 0
          else (CARD:(num->bool)->num)
               {(j:num) | 1 <= (j:num) /\
                          (num_divides:num->num->bool)
                          ((p:num) EXP (j:num))
                          (n:num)})) [40]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "p = 1")),6,12,13,15;
        (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num) =
        ((p:num) = 1 \/
         (k:num) <= (index:num->num->num) (p:num) (n:num)) [41]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [LE_0; DIVIDES_1; ARITH; index_def; DIVIDES_ZERO]),6,12,40;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [EXP_ZERO; COND_RAND; COND_RATOR]),6,12,41;
      (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num) =
      ((p:num) = 1 \/ (k:num) <= (index:num->num->num) (p:num) (n:num)) [42]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "p = 0")),6,7,11;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INDEX_0; DIVIDES_0; EXP_EQ_0]),6,42;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let LE_INDEX = Miz3_inline.prove
 (`!n p k. k <= index p n <=> (n = 0 \/ p = 1 ==> k = 0) /\ p EXP k divides n`,
  ("@binding:Library/prime.ml:1268:4:LE_INDEX:0", {miz|!(n:num) (p:num) (k:num).
    ((k:num) <= (index:num->num->num) (p:num) (n:num)) =
    (((n:num) = 0 \/ (p:num) = 1 ==> (k:num) = 0) /\
     (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num)) [1]
proof
  !(p:num) (k:num) (n:num).
      ((k:num) <= (index:num->num->num) (p:num) (n:num)) =
      (((n:num) = 0 \/ (p:num) = 1 ==> (k:num) = 0) /\
       (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num)) [2]
  proof
    let p k n be num;
    (n:num) = 0
    ==> ((k:num) <= (index:num->num->num) (p:num) (n:num)) =
        (((n:num) = 0 \/ (p:num) = 1 ==> (k:num) = 0) /\
         ((n:num) = 0 \/
          (p:num) = 1 \/
          (k:num) <= (index:num->num->num) (p:num) (n:num))) [3]
    proof
      assume (n:num) = 0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INDEX_0; CONJUNCT1 LE]),4;
    ~((n:num) = 0)
    ==> ((k:num) <= (index:num->num->num) (p:num) (n:num)) =
        (((n:num) = 0 \/ (p:num) = 1 ==> (k:num) = 0) /\
         ((n:num) = 0 \/
          (p:num) = 1 \/
          (k:num) <= (index:num->num->num) (p:num) (n:num))) [5]
    proof
      assume ~((n:num) = 0) [6];
      (p:num) = 1
      ==> ((k:num) <= (index:num->num->num) (p:num) (n:num)) =
          (((p:num) = 1 ==> (k:num) = 0) /\
           ((p:num) = 1 \/
            (k:num) <= (index:num->num->num) (p:num) (n:num))) [7]
      proof
        assume (p:num) = 1 [8];
        ((k:num) <= (index:num->num->num) 1 (n:num)) = (k:num) = 0 [9]
          by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [index_def; ARITH; CONJUNCT1 LE]),6,8;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),6,8,9;
      ~((p:num) = 1)
      ==> ((k:num) <= (index:num->num->num) (p:num) (n:num)) =
          (((p:num) = 1 ==> (k:num) = 0) /\
           ((p:num) = 1 \/
            (k:num) <= (index:num->num->num) (p:num) (n:num))) [10]
      proof
        assume ~((p:num) = 1) [11];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),6,11;
      ((k:num) <= (index:num->num->num) (p:num) (n:num)) =
      (((p:num) = 1 ==> (k:num) = 0) /\
       ((p:num) = 1 \/
        (k:num) <= (index:num->num->num) (p:num) (n:num))) [12]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "p = 1")),6,7,10;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INDEX_0; CONJUNCT1 LE]),6,12;
    ((k:num) <= (index:num->num->num) (p:num) (n:num)) =
    (((n:num) = 0 \/ (p:num) = 1 ==> (k:num) = 0) /\
     ((n:num) = 0 \/
      (p:num) = 1 \/
      (k:num) <= (index:num->num->num) (p:num) (n:num))) [13]
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),3,5;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [PRIMEPOW_DIVIDES_INDEX]),13;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let EXP_INDEX_DIVIDES = Miz3_inline.prove
 (`!p n. p EXP (index p n) divides n`,
  ("@binding:Library/prime.ml:1276:4:EXP_INDEX_DIVIDES:0", {miz|!(p:num) (n:num).
    (num_divides:num->num->bool)
    ((p:num) EXP (index:num->num->num) (p:num) (n:num))
    (n:num) [1] by MESON_TAC [LE_INDEX; LE_REFL];
|miz}));;

let INDEX_LT = Miz3_inline.prove
 (`!n p k. (~(n = 0) \/ ~(k = 0)) /\ n < p EXP k ==> index p n < k`,
  ("@binding:Library/prime.ml:1280:4:INDEX_LT:0", {miz|!(n:num) (p:num) (k:num).
    (~((n:num) = 0) \/ ~((k:num) = 0)) /\ (n:num) < (p:num) EXP (k:num)
    ==> (index:num->num->num) (p:num) (n:num) < (k:num) [1]
proof
  !(p:num) (n:num) (k:num).
      (~((n:num) = 0) \/ ~((k:num) = 0)) /\
      (n:num) < (p:num) EXP (k:num)
      ==> (index:num->num->num) (p:num) (n:num) < (k:num) [2]
  proof
    let p n k be num;
    (n:num) = 0
    ==> 1 <= (p:num) EXP (k:num) /\ (p:num) EXP (k:num) <= (n:num) \/
        (n:num) = 0
    ==> ((n:num) = 0 \/ (p:num) = 1 ==> (k:num) = 0)
    ==> (n:num) = 0 /\ (k:num) = 0 \/ (p:num) EXP (k:num) <= (n:num) [3]
    proof
      assume (n:num) = 0 [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC []),4;
    ~((n:num) = 0)
    ==> 1 <= (p:num) EXP (k:num) /\ (p:num) EXP (k:num) <= (n:num) \/
        (n:num) = 0
    ==> ((n:num) = 0 \/ (p:num) = 1 ==> (k:num) = 0)
    ==> (n:num) = 0 /\ (k:num) = 0 \/ (p:num) EXP (k:num) <= (n:num) [5]
    proof
      assume ~((n:num) = 0) [6];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC []),6;
    1 <= (p:num) EXP (k:num) /\ (p:num) EXP (k:num) <= (n:num) \/
    (n:num) = 0
    ==> ((n:num) = 0 \/ (p:num) = 1 ==> (k:num) = 0)
    ==> (n:num) = 0 /\ (k:num) = 0 \/ (p:num) EXP (k:num) <= (n:num) [7]
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),3,5;
    ((n:num) = 0 \/ (p:num) = 1 ==> (k:num) = 0) /\
    (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num)
    ==> (n:num) = 0 /\ (k:num) = 0 \/ (p:num) EXP (k:num) <= (n:num) [8]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ((o) MP_TAC (MATCH_MP DIVIDES_LE_STRONG)))),7;
    ~((n:num) = 0 /\ (k:num) = 0 \/ (p:num) EXP (k:num) <= (n:num))
    ==> ~(((n:num) = 0 \/ (p:num) = 1 ==> (k:num) = 0) /\
          (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num)) [9]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CONTRAPOS_THM]),8;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM DE_MORGAN_THM; GSYM NOT_LE; LE_INDEX]),9;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let INDEX_1 = Miz3_inline.prove
 (`!p. index p 1 = 0`,
  ("@binding:Library/prime.ml:1288:4:INDEX_1:0", {miz|!(p:num). (index:num->num->num) (p:num) 1 = 0 [1]
proof
  let p be num;
  (p:num) <= 1 ==> 0 = 0 [2]
  proof
    assume (p:num) <= 1 [3];
  qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [DIVIDES_ONE; EXP_EQ_1]),3;
  ~((p:num) <= 1)
  ==> (CARD:(num->bool)->num)
      {(j:num) | 1 <= (j:num) /\
                 (num_divides:num->num->bool) ((p:num) EXP (j:num)) 1} =
      0 [4]
  proof
    assume ~((p:num) <= 1) [5];
    (CARD:(num->bool)->num)
    {(j:num) | 1 <= (j:num) /\ ((p:num) = 1 \/ (j:num) = 0)} =
    0 [6] by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC
  [ARITH_RULE (parse_term "~(p <= 1) ==> ~(p = 1)");
  ARITH_RULE (parse_term "~(1 <= j /\\ j = 0)");
  EMPTY_GSPEC;
  CARD_CLAUSES]),5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [DIVIDES_ONE; EXP_EQ_1]),5,6;
  (if (p:num) <= 1
   then 0
   else (CARD:(num->bool)->num)
        {(j:num) | 1 <= (j:num) /\
                   (num_divides:num->num->bool) ((p:num) EXP (j:num)) 1}) =
  0 [7] by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [index_def; ARITH]),7;
|miz}));;

let INDEX_MUL = Miz3_inline.prove
 (`!m n. prime p /\ ~(m = 0) /\ ~(n = 0)
         ==> index p (m * n) = index p m + index p n`,
  ("@binding:Library/prime.ml:1296:4:INDEX_MUL:0", {miz|parameter p be num;
!(m:num) (n:num).
    (prime:num->bool) (p:num) /\ ~((m:num) = 0) /\ ~((n:num) = 0)
    ==> (index:num->num->num) (p:num) ((m:num) * (n:num)) =
        (index:num->num->num) (p:num) (m:num) +
        (index:num->num->num) (p:num) (n:num) [1]
proof
  !(m:num) (n:num).
      ~((n:num) = 0)
      ==> ~((m:num) = 0)
      ==> (prime:num->bool) (p:num)
      ==> (index:num->num->num) (p:num) ((m:num) * (n:num)) =
          (index:num->num->num) (p:num) (m:num) +
          (index:num->num->num) (p:num) (n:num) [2]
  proof
    let m n be num;
    assume ~((n:num) = 0) [3];
    assume ~((m:num) = 0) [4];
    assume (prime:num->bool) (p:num) [5];
    ~((p:num) = 1) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [PRIME_1]),5,4,3;
    ~((p:num) = 1)
    ==> (index:num->num->num) (p:num) ((m:num) * (n:num)) <=
        (index:num->num->num) (p:num) (m:num) +
        (index:num->num->num) (p:num) (n:num) /\
        (index:num->num->num) (p:num) (m:num) +
        (index:num->num->num) (p:num) (n:num) <=
        (index:num->num->num) (p:num) ((m:num) * (n:num)) [7]
    proof
      assume ~((p:num) = 1) [8];
      (!(k:num) (m:num) (n:num).
           (num_divides:num->num->bool) ((p:num) EXP (k:num))
           ((m:num) * (n:num))
           ==> (?(i:num) (j:num).
                    (num_divides:num->num->bool) ((p:num) EXP (i:num))
                    (m:num) /\
                    (num_divides:num->num->bool) ((p:num) EXP (j:num))
                    (n:num) /\
                    (k:num) = (i:num) + (j:num)))
      ==> (!(k:num).
               (num_divides:num->num->bool) ((p:num) EXP (k:num))
               ((m:num) * (n:num))
               ==> (k:num) <=
                   (index:num->num->num) (p:num) (m:num) +
                   (index:num->num->num) (p:num) (n:num)) [9]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LE_ADD2; LE_INDEX]),5,4,3,8;
      (!(k:num) (m:num) (n:num).
           (prime:num->bool) (p:num) /\
           (num_divides:num->num->bool) ((p:num) EXP (k:num))
           ((m:num) * (n:num))
           ==> (?(i:num) (j:num).
                    (num_divides:num->num->bool) ((p:num) EXP (i:num))
                    (m:num) /\
                    (num_divides:num->num->bool) ((p:num) EXP (j:num))
                    (n:num) /\
                    (k:num) = (i:num) + (j:num)))
      ==> (!(k:num).
               (k:num) <=
               (index:num->num->num) (p:num) ((m:num) * (n:num))
               ==> (k:num) <=
                   (index:num->num->num) (p:num) (m:num) +
                   (index:num->num->num) (p:num) (n:num)) [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LE_INDEX; MULT_EQ_0]),5,4,3,8,9;
      !(k:num).
          (k:num) <= (index:num->num->num) (p:num) ((m:num) * (n:num))
          ==> (k:num) <=
              (index:num->num->num) (p:num) (m:num) +
              (index:num->num->num) (p:num) (n:num) [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "p:num") PRIMEPOW_DIVIDES_PROD)),5,4,3,8,10;
      (index:num->num->num) (p:num) ((m:num) * (n:num)) <=
      (index:num->num->num) (p:num) (m:num) +
      (index:num->num->num) (p:num) (n:num) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (MESON [LE_REFL] (parse_term "(!k:num. k <= m ==> k <= n) ==> m <= n"))),5,4,3,8,11;
      (num_divides:num->num->bool)
      ((p:num) EXP (index:num->num->num) (p:num) (m:num))
      (m:num) /\
      (num_divides:num->num->bool)
      ((p:num) EXP (index:num->num->num) (p:num) (n:num))
      (n:num) [13]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LE_INDEX; LE_REFL]),5,4,3,8;
      (num_divides:num->num->bool)
      ((p:num) EXP (index:num->num->num) (p:num) (m:num) *
       (p:num) EXP (index:num->num->num) (p:num) (n:num))
      ((m:num) * (n:num)) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_MUL2),5,4,3,8,13;
      (index:num->num->num) (p:num) (m:num) +
      (index:num->num->num) (p:num) (n:num) <=
      (index:num->num->num) (p:num) ((m:num) * (n:num)) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LE_INDEX; MULT_EQ_0; EXP_ADD]),5,4,3,8,14;
      (index:num->num->num) (p:num) ((m:num) * (n:num)) <=
      (index:num->num->num) (p:num) (m:num) +
      (index:num->num->num) (p:num) (n:num) /\
      (index:num->num->num) (p:num) (m:num) +
      (index:num->num->num) (p:num) (n:num) <=
      (index:num->num->num) (p:num) ((m:num) * (n:num)) [16]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,8,12,15;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ALL_TAC),5,4,3,8,16;
    (index:num->num->num) (p:num) ((m:num) * (n:num)) <=
    (index:num->num->num) (p:num) (m:num) +
    (index:num->num->num) (p:num) (n:num) /\
    (index:num->num->num) (p:num) (m:num) +
    (index:num->num->num) (p:num) (n:num) <=
    (index:num->num->num) (p:num) ((m:num) * (n:num)) [17]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(p = 1)") ASSUME_TAC),5,4,3,6,7;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM LE_ANTISYM]),5,4,3,17;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let INDEX_EXP = Miz3_inline.prove
 (`!p n k. prime p ==> index p (n EXP k) = k * index p n`,
  ("@binding:Library/prime.ml:1310:4:INDEX_EXP:0", {miz|!(p:num) (n:num) (k:num).
    (prime:num->bool) (p:num)
    ==> (index:num->num->num) (p:num) ((n:num) EXP (k:num)) =
        (k:num) * (index:num->num->num) (p:num) (n:num) [1]
proof
  !(p:num).
      (prime:num->bool) (p:num)
      ==> (!(n:num) (k:num).
               (index:num->num->num) (p:num) ((n:num) EXP (k:num)) =
               (k:num) * (index:num->num->num) (p:num) (n:num)) [2]
  proof
    let p be num;
    (prime:num->bool) (p:num)
    ==> (!(n:num) (k:num).
             (index:num->num->num) (p:num) ((n:num) EXP (k:num)) =
             (k:num) * (index:num->num->num) (p:num) (n:num)) [3]
    proof
      assume (prime:num->bool) (p:num) [4];
      !(n:num) (k:num).
          (index:num->num->num) (p:num) ((n:num) EXP (k:num)) =
          (k:num) * (index:num->num->num) (p:num) (n:num) [5]
      proof
        let n be num;
        (n:num) = 0
        ==> (!(k:num).
                 (index:num->num->num) (p:num) ((n:num) EXP (k:num)) =
                 (k:num) * (index:num->num->num) (p:num) (n:num)) [6]
        proof
          assume (n:num) = 0 [7];
        qed
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC
  [EXP_ZERO; INDEX_0; COND_RAND; COND_RATOR; INDEX_1; MULT_CLAUSES; COND_ID]),4,7;
        ~((n:num) = 0)
        ==> (!(k:num).
                 (index:num->num->num) (p:num) ((n:num) EXP (k:num)) =
                 (k:num) * (index:num->num->num) (p:num) (n:num)) [8]
        proof
          assume ~((n:num) = 0) [9];
          (index:num->num->num) (p:num) ((n:num) EXP 0) =
          0 * (index:num->num->num) (p:num) (n:num) [10]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [INDEX_MUL; EXP_EQ_0; EXP; INDEX_1; MULT_CLAUSES]),4,9;
          !(k:num).
              (index:num->num->num) (p:num) ((n:num) EXP (k:num)) =
              (k:num) * (index:num->num->num) (p:num) (n:num)
              ==> (index:num->num->num) (p:num)
                  ((n:num) EXP (SUC:num->num) (k:num)) =
                  (SUC:num->num) (k:num) *
                  (index:num->num->num) (p:num) (n:num) [11]
          proof
            let k be num;
            assume (index:num->num->num) (p:num) ((n:num) EXP (k:num)) =
                   (k:num) * (index:num->num->num) (p:num) (n:num) [12];
            (index:num->num->num) (p:num) (n:num) +
            (k:num) * (index:num->num->num) (p:num) (n:num) =
            (k:num) * (index:num->num->num) (p:num) (n:num) +
            (index:num->num->num) (p:num) (n:num) [13]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),4,9,12;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [INDEX_MUL; EXP_EQ_0; EXP; INDEX_1; MULT_CLAUSES]),4,9,12,13;
          !(k:num).
              (index:num->num->num) (p:num) ((n:num) EXP (k:num)) =
              (k:num) * (index:num->num->num) (p:num) (n:num) [14]
            by MIZ3_HOL_BRANCHES [""; ""] 2 (INDUCT_TAC),4,9,10,11;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC
  [EXP_ZERO; INDEX_0; COND_RAND; COND_RATOR; INDEX_1; MULT_CLAUSES; COND_ID]),4,9,14;
      qed
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n = 0")),4,6,8;
    qed by MIZ3_HOL_BRANCHES [""] 1 (GEN_TAC),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),2;
|miz}));;

let INDEX_FACT = Miz3_inline.prove
 (`!p n. prime p ==> index p (FACT n) = nsum(1..n) (\m. index p m)`,
  ("@binding:Library/prime.ml:1320:4:INDEX_FACT:0", {miz|!(p:num) (n:num).
    (prime:num->bool) (p:num)
    ==> (index:num->num->num) (p:num) ((FACT:num->num) (n:num)) =
        (nsum:(num->bool)->(num->num)->num) (1..(n:num))
        (\(m:num). (index:num->num->num) (p:num) (m:num)) [1]
proof
  !(p:num).
      (prime:num->bool) (p:num)
      ==> (!(n:num).
               (index:num->num->num) (p:num) ((FACT:num->num) (n:num)) =
               (nsum:(num->bool)->(num->num)->num) (1..(n:num))
               (\(m:num). (index:num->num->num) (p:num) (m:num))) [2]
  proof
    let p be num;
    (prime:num->bool) (p:num)
    ==> (!(n:num).
             (index:num->num->num) (p:num) ((FACT:num->num) (n:num)) =
             (nsum:(num->bool)->(num->num)->num) (1..(n:num))
             (\(m:num). (index:num->num->num) (p:num) (m:num))) [3]
    proof
      assume (prime:num->bool) (p:num) [4];
      (index:num->num->num) (p:num) ((FACT:num->num) 0) =
      (nsum:(num->bool)->(num->num)->num) (1..0)
      (\(m:num). (index:num->num->num) (p:num) (m:num)) [5]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [FACT; NSUM_CLAUSES_NUMSEG; INDEX_1; ARITH]),4;
      !(n:num).
          (index:num->num->num) (p:num) ((FACT:num->num) (n:num)) =
          (nsum:(num->bool)->(num->num)->num) (1..(n:num))
          (\(m:num). (index:num->num->num) (p:num) (m:num))
          ==> (index:num->num->num) (p:num)
              ((FACT:num->num) ((SUC:num->num) (n:num))) =
              (nsum:(num->bool)->(num->num)->num)
              (1..(SUC:num->num) (n:num))
              (\(m:num). (index:num->num->num) (p:num) (m:num)) [6]
      proof
        let n be num;
        assume (index:num->num->num) (p:num) ((FACT:num->num) (n:num)) =
               (nsum:(num->bool)->(num->num)->num) (1..(n:num))
               (\(m:num). (index:num->num->num) (p:num) (m:num)) [7];
        (index:num->num->num) (p:num) ((SUC:num->num) (n:num)) +
        (nsum:(num->bool)->(num->num)->num) (1..(n:num))
        (\(m:num). (index:num->num->num) (p:num) (m:num)) =
        (if 1 <= (SUC:num->num) (n:num)
         then (nsum:(num->bool)->(num->num)->num) (1..(n:num))
              (\(m:num). (index:num->num->num) (p:num) (m:num)) +
              (index:num->num->num) (p:num) ((SUC:num->num) (n:num))
         else (nsum:(num->bool)->(num->num)->num) (1..(n:num))
              (\(m:num). (index:num->num->num) (p:num) (m:num))) [8]
          by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),4,7;
        (index:num->num->num) (p:num)
        ((SUC:num->num) (n:num) * (FACT:num->num) (n:num)) =
        (if 1 <= (SUC:num->num) (n:num)
         then (nsum:(num->bool)->(num->num)->num) (1..(n:num))
              (\(m:num). (index:num->num->num) (p:num) (m:num)) +
              (index:num->num->num) (p:num) ((SUC:num->num) (n:num))
         else (nsum:(num->bool)->(num->num)->num) (1..(n:num))
              (\(m:num). (index:num->num->num) (p:num) (m:num))) [9]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [INDEX_MUL; NOT_SUC; FACT_NZ]),4,7,8;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FACT; NSUM_CLAUSES_NUMSEG; INDEX_1; ARITH]),4,7,9;
    qed by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),4,5,6;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),2;
|miz}));;

let INDEX_FACT_ALT = Miz3_inline.prove
 (`!p n. prime p
         ==> index p (FACT n) =
             nsum {j | 1 <= j /\ p EXP j <= n} (\j. n DIV (p EXP j))`,
  ("@binding:Library/prime.ml:1326:4:INDEX_FACT_ALT:0", {miz|!(p:num) (n:num).
    (prime:num->bool) (p:num)
    ==> (index:num->num->num) (p:num) ((FACT:num->num) (n:num)) =
        (nsum:(num->bool)->(num->num)->num)
        {(j:num) | 1 <= (j:num) /\ (p:num) EXP (j:num) <= (n:num)}
        (\(j:num). (n:num) DIV (p:num) EXP (j:num)) [1]
proof
  !(n:num) (p:num).
      (prime:num->bool) (p:num)
      ==> (index:num->num->num) (p:num) ((FACT:num->num) (n:num)) =
          (nsum:(num->bool)->(num->num)->num)
          {(j:num) | 1 <= (j:num) /\ (p:num) EXP (j:num) <= (n:num)}
          (\(j:num). (n:num) DIV (p:num) EXP (j:num)) [2]
  proof
    let n p be num;
    assume (prime:num->bool) (p:num) [3];
    2 <= (p:num)
    ==> ~((p:num) = 0) /\
        ~((p:num) = 1) /\
        2 <= (p:num) /\
        ~((p:num) <= 1) [4] by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),3;
    ~((p:num) = 0) /\ ~((p:num) = 1) /\ 2 <= (p:num) /\ ~((p:num) <= 1) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP PRIME_GE_2))),3,4;
    ~((p:num) <= 1)
    ==> 2 <= (p:num)
    ==> ~((p:num) = 1)
    ==> ~((p:num) = 0)
    ==> (nsum:(num->bool)->(num->num)->num) (1..(n:num))
        (\(m:num). (index:num->num->num) (p:num) (m:num)) =
        (nsum:(num->bool)->(num->num)->num)
        {(j:num) | 1 <= (j:num) /\ (p:num) EXP (j:num) <= (n:num)}
        (\(j:num). (n:num) DIV (p:num) EXP (j:num)) [6]
    proof
      assume ~((p:num) <= 1) [7];
      assume 2 <= (p:num) [8];
      assume ~((p:num) = 1) [9];
      assume ~((p:num) = 0) [10];
      !(m:num).
          1 <= (m:num) /\ (m:num) <= (n:num)
          ==> (\(m:num).
                   (CARD:(num->bool)->num)
                   {(j:num) | 1 <= (j:num) /\
                              (num_divides:num->num->bool)
                              ((p:num) EXP (j:num))
                              (m:num)})
              (m:num) =
              (\(m:num).
                   (nsum:(num->bool)->(num->num)->num)
                   {(j:num) | 1 <= (j:num) /\
                              (p:num) EXP (j:num) <= (n:num)}
                   (\(j:num).
                        if (num_divides:num->num->bool)
                           ((p:num) EXP (j:num))
                           (m:num)
                        then 1
                        else 0))
              (m:num) [11]
      proof
        let m be num;
        (m:num) <= (n:num)
        ==> 1 <= (m:num)
        ==> (\(m:num).
                 (CARD:(num->bool)->num)
                 {(j:num) | 1 <= (j:num) /\
                            (num_divides:num->num->bool)
                            ((p:num) EXP (j:num))
                            (m:num)})
            (m:num) =
            (\(m:num).
                 (nsum:(num->bool)->(num->num)->num)
                 {(j:num) | 1 <= (j:num) /\
                            (p:num) EXP (j:num) <= (n:num)}
                 (\(j:num).
                      if (num_divides:num->num->bool)
                         ((p:num) EXP (j:num))
                         (m:num)
                      then 1
                      else 0))
            (m:num) [12]
        proof
          assume (m:num) <= (n:num) [13];
          assume 1 <= (m:num) [14];
          !(x:num).
              (1 <= (x:num) /\
               (num_divides:num->num->bool) ((p:num) EXP (x:num))
               (m:num)) =
              ((1 <= (x:num) /\ (p:num) EXP (x:num) <= (n:num)) /\
               (num_divides:num->num->bool) ((p:num) EXP (x:num))
               (m:num)) [15]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIVIDES_LE; LE_1; LE_TRANS]),3,10,9,8,7,14,13;
          {(j:num) | 1 <= (j:num) /\
                     (num_divides:num->num->bool) ((p:num) EXP (j:num))
                     (m:num)} =
          {(j:num) | (1 <= (j:num) /\ (p:num) EXP (j:num) <= (n:num)) /\
                     (num_divides:num->num->bool) ((p:num) EXP (j:num))
                     (m:num)} [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM]),3,10,9,8,7,14,13,15;
          (CARD:(num->bool)->num)
          {(j:num) | 1 <= (j:num) /\
                     (num_divides:num->num->bool) ((p:num) EXP (j:num))
                     (m:num)} =
          (CARD:(num->bool)->num)
          {(j:num) | (1 <= (j:num) /\ (p:num) EXP (j:num) <= (n:num)) /\
                     (num_divides:num->num->bool) ((p:num) EXP (j:num))
                     (m:num)} [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),3,10,9,8,7,14,13,16;
          (CARD:(num->bool)->num)
          {(j:num) | 1 <= (j:num) /\
                     (num_divides:num->num->bool) ((p:num) EXP (j:num))
                     (m:num)} =
          (nsum:(num->bool)->(num->num)->num)
          {(j:num) | (1 <= (j:num) /\ (p:num) EXP (j:num) <= (n:num)) /\
                     (num_divides:num->num->bool) ((p:num) EXP (j:num))
                     (m:num)}
          (\(j:num). 1) [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [NSUM_CONST; FINITE_INDICES; LE_1; MULT_CLAUSES]),3,10,9,8,7,14,13,17;
        qed
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM NSUM_RESTRICT_SET; IN_ELIM_THM])),3,10,9,8,7,14,13,18;
      qed
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC)),3,10,9,8,7,12;
      !(i:num).
          1 <= (i:num) /\ (i:num) <= (n:num)
          ==> (\(m:num).
                   (CARD:(num->bool)->num)
                   {(j:num) | 1 <= (j:num) /\
                              (num_divides:num->num->bool)
                              ((p:num) EXP (j:num))
                              (m:num)})
              (i:num) =
              (\(m:num).
                   (nsum:(num->bool)->(num->num)->num)
                   {(j:num) | 1 <= (j:num) /\
                              (p:num) EXP (j:num) <= (n:num)}
                   (\(j:num).
                        if (num_divides:num->num->bool)
                           ((p:num) EXP (j:num))
                           (m:num)
                        then 1
                        else 0))
              (i:num) [19]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "m:num"))),3,10,9,8,7,11;
      (nsum:(num->bool)->(num->num)->num) (1..(n:num))
      (\(m:num).
           (CARD:(num->bool)->num)
           {(j:num) | 1 <= (j:num) /\
                      (num_divides:num->num->bool)
                      ((p:num) EXP (j:num))
                      (m:num)}) =
      (nsum:(num->bool)->(num->num)->num) (1..(n:num))
      (\(m:num).
           (nsum:(num->bool)->(num->num)->num)
           {(j:num) | 1 <= (j:num) /\ (p:num) EXP (j:num) <= (n:num)}
           (\(j:num).
                if (num_divides:num->num->bool) ((p:num) EXP (j:num))
                   (m:num)
                then 1
                else 0)) [20]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NSUM_EQ_NUMSEG),3,10,9,8,7,19;
      !(j:num).
          (j:num) IN
          {(j:num) | 1 <= (j:num) /\ (p:num) EXP (j:num) <= (n:num)}
          ==> (\(x:num).
                   (nsum:(num->bool)->(num->num)->num) (1..(n:num))
                   (\(m:num).
                        if (num_divides:num->num->bool)
                           ((p:num) EXP (x:num))
                           (m:num)
                        then 1
                        else 0))
              (j:num) =
              (\(j:num). (n:num) DIV (p:num) EXP (j:num)) (j:num) [21]
      proof
        let j be num;
        (p:num) EXP (j:num) <= (n:num)
        ==> 1 <= (j:num)
        ==> (nsum:(num->bool)->(num->num)->num)
            {(m:num) | (m:num) IN 1..(n:num) /\
                       (num_divides:num->num->bool)
                       ((p:num) EXP (j:num))
                       (m:num)}
            (\(m:num). 1) =
            (n:num) DIV (p:num) EXP (j:num) [22]
        proof
          assume (p:num) EXP (j:num) <= (n:num) [23];
          assume 1 <= (j:num) [24];
          !(d:num).
              ((1 <= (d:num) /\ (d:num) <= (n:num)) /\
               (?(x':num). (d:num) = (p:num) EXP (j:num) * (x':num))) =
              (?(x':num).
                   (d:num) = (p:num) EXP (j:num) * (x':num) /\
                   1 <= (x':num) /\
                   (x':num) <= (n:num) DIV (p:num) EXP (j:num)) [25]
          proof
            let d be num;
            !(q:num).
                ((1 <= (d:num) /\ (d:num) <= (n:num)) /\
                 (d:num) = (p:num) EXP (j:num) * (q:num)) =
                ((d:num) = (p:num) EXP (j:num) * (q:num) /\
                 1 <= (q:num) /\
                 (q:num) <= (n:num) DIV (p:num) EXP (j:num)) [26]
            proof
              let q be num;
              (d:num) = (p:num) EXP (j:num) * (q:num)
              ==> ((1 <= (d:num) /\ (d:num) <= (n:num)) /\
                   (d:num) = (p:num) EXP (j:num) * (q:num)) =
                  ((d:num) = (p:num) EXP (j:num) * (q:num) /\
                   1 <= (q:num) /\
                   (q:num) <= (n:num) DIV (p:num) EXP (j:num)) [27]
              proof
                assume (d:num) = (p:num) EXP (j:num) * (q:num) [28];
                (1 <= (p:num) EXP (j:num) * (q:num) /\
                 (p:num) EXP (j:num) * (q:num) <= (n:num)) =
                (1 <= (q:num) /\
                 (q:num) <= (n:num) DIV (p:num) EXP (j:num)) [29] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [LE_RDIV_EQ;
  EXP_EQ_0;
  PRIME_IMP_NZ;
  MULT_EQ_0;
  ARITH_RULE (parse_term "1 <= x <=> ~(x = 0)")]),3,10,9,8,7,24,23,28;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,10,9,8,7,24,23,28,29;
              ~((d:num) = (p:num) EXP (j:num) * (q:num))
              ==> ((1 <= (d:num) /\ (d:num) <= (n:num)) /\
                   (d:num) = (p:num) EXP (j:num) * (q:num)) =
                  ((d:num) = (p:num) EXP (j:num) * (q:num) /\
                   1 <= (q:num) /\
                   (q:num) <= (n:num) DIV (p:num) EXP (j:num)) [30]
              proof
                assume ~((d:num) = (p:num) EXP (j:num) * (q:num)) [31];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,10,9,8,7,24,23,31;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "d = p EXP j * q")),3,10,9,8,7,24,23,27,30;
            !(x:num).
                ((1 <= (d:num) /\ (d:num) <= (n:num)) /\
                 (d:num) = (p:num) EXP (j:num) * (x:num)) =
                ((d:num) = (p:num) EXP (j:num) * (x:num) /\
                 1 <= (x:num) /\
                 (x:num) <= (n:num) DIV (p:num) EXP (j:num)) [32]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "q:num")),3,10,9,8,7,24,23,26;
            (\(x':num).
                 (1 <= (d:num) /\ (d:num) <= (n:num)) /\
                 (d:num) = (p:num) EXP (j:num) * (x':num)) =
            (\(x':num).
                 (d:num) = (p:num) EXP (j:num) * (x':num) /\
                 1 <= (x':num) /\
                 (x':num) <= (n:num) DIV (p:num) EXP (j:num)) [33]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),3,10,9,8,7,24,23,32;
            (?(x':num).
                 (1 <= (d:num) /\ (d:num) <= (n:num)) /\
                 (d:num) = (p:num) EXP (j:num) * (x':num)) =
            (?(x':num).
                 (d:num) = (p:num) EXP (j:num) * (x':num) /\
                 1 <= (x':num) /\
                 (x':num) <= (n:num) DIV (p:num) EXP (j:num)) [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),3,10,9,8,7,24,23,33;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_AND_EXISTS_THM]),3,10,9,8,7,24,23,34;
          !(x:num).
              ((1 <= (x:num) /\ (x:num) <= (n:num)) /\
               (?(x':num). (x:num) = (p:num) EXP (j:num) * (x':num))) =
              (?(x':num).
                   (x:num) = (p:num) EXP (j:num) * (x':num) /\
                   1 <= (x':num) /\
                   (x':num) <= (n:num) DIV (p:num) EXP (j:num)) [35]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "d:num")),3,10,9,8,7,24,23,25;
          {(m:num) | (m:num) IN 1..(n:num) /\
                     (num_divides:num->num->bool) ((p:num) EXP (j:num))
                     (m:num)} =
          (IMAGE:(num->num)->(num->bool)->num->bool)
          (\(q:num). (p:num) EXP (j:num) * (q:num))
          (1..(n:num) DIV (p:num) EXP (j:num)) [36]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_IMAGE; IN_NUMSEG; IN_ELIM_THM; divides]),3,10,9,8,7,24,23,35;
          (CARD:(num->bool)->num)
          {(m:num) | (m:num) IN 1..(n:num) /\
                     (num_divides:num->num->bool) ((p:num) EXP (j:num))
                     (m:num)} =
          (n:num) DIV (p:num) EXP (j:num) [37] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "{m | m IN 1..n /\\ p EXP j divides m} =\n                  IMAGE (\\q. p EXP j * q) (1..(n DIV p EXP j))")
  (fun th ->
     ASM_SIMP_TAC
       [CARD_IMAGE_INJ;
       FINITE_NUMSEG;
       EQ_MULT_LCANCEL;
       th;
       EXP_EQ_0;
       PRIME_IMP_NZ;
       CARD_NUMSEG_1])),3,10,9,8,7,24,23,36;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [NSUM_CONST; FINITE_NUMSEG; FINITE_RESTRICT; MULT_CLAUSES]),3,10,9,8,7,24,23,37;
        1 <= (j:num) /\ (p:num) EXP (j:num) <= (n:num)
        ==> (nsum:(num->bool)->(num->num)->num)
            {(m:num) | (m:num) IN 1..(n:num) /\
                       (num_divides:num->num->bool)
                       ((p:num) EXP (j:num))
                       (m:num)}
            (\(m:num). 1) =
            (n:num) DIV (p:num) EXP (j:num) [38]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),3,10,9,8,7,22;
      qed
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; GSYM NSUM_RESTRICT_SET])),3,10,9,8,7,38;
      !(x:num).
          (x:num) IN
          {(j:num) | 1 <= (j:num) /\ (p:num) EXP (j:num) <= (n:num)}
          ==> (\(x:num).
                   (nsum:(num->bool)->(num->num)->num) (1..(n:num))
                   (\(m:num).
                        if (num_divides:num->num->bool)
                           ((p:num) EXP (x:num))
                           (m:num)
                        then 1
                        else 0))
              (x:num) =
              (\(j:num). (n:num) DIV (p:num) EXP (j:num)) (x:num) [39]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "j:num"))),3,10,9,8,7,21;
      ((((=) :num->num->bool)
        (((nsum :(num->bool)->(num->num)->num)
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(j :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((((/\) :bool->bool->bool)
                  ((((<=) :num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   (j :num)))
                 ((((<=) :num->num->bool)
                   ((((EXP) :num->num->num) (p :num)) (j :num)))
                  (n :num)))) (j :num)))))))
         (\(x :num).
          (((nsum :(num->bool)->(num->num)->num)
            ((((..) :num->num->num->bool)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
             (n :num)))
           (\(m :num).
            ((((COND :bool->num->num->num)
               (((num_divides :num->num->bool)
                 ((((EXP) :num->num->num) (p :num)) (x :num)))
                (m :num)))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
             ((NUMERAL :num->num) (_0 :num))))))))
       (((nsum :(num->bool)->(num->num)->num)
         ((GSPEC :(num->bool)->num->bool)
          (\(v :num).
           (((?) :(num->bool)->bool)
            (\(j :num).
             ((((SETSPEC :num->bool->num->bool) (v :num))
               ((((/\) :bool->bool->bool)
                 ((((<=) :num->num->bool)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                  (j :num)))
                ((((<=) :num->num->bool)
                  ((((EXP) :num->num->num) (p :num)) (j :num)))
                 (n :num)))) (j :num)))))))
        (\(j :num).
         ((((DIV) :num->num->num) (n :num))
          ((((EXP) :num->num->num) (p :num)) (j :num)))))) [40]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NSUM_EQ),3,10,9,8,7,39;
      ((((==>) :bool->bool->bool)
        ((((=) :num->num->bool)
          (((nsum :(num->bool)->(num->num)->num)
            ((((..) :num->num->num->bool)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
             (n :num)))
           (\(m :num).
            (((nsum :(num->bool)->(num->num)->num)
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(j :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((((/\) :bool->bool->bool)
                      ((((<=) :num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (j :num)))
                     ((((<=) :num->num->bool)
                       ((((EXP) :num->num->num) (p :num)) (j :num)))
                      (n :num)))) (j :num)))))))
             (\(j :num).
              ((((COND :bool->num->num->num)
                 (((num_divides :num->num->bool)
                   ((((EXP) :num->num->num) (p :num)) (j :num)))
                  (m :num)))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
               ((NUMERAL :num->num) (_0 :num))))))))
         (((nsum :(num->bool)->(num->num)->num)
           ((GSPEC :(num->bool)->num->bool)
            (\(v :num).
             (((?) :(num->bool)->bool)
              (\(j :num).
               ((((SETSPEC :num->bool->num->bool) (v :num))
                 ((((/\) :bool->bool->bool)
                   ((((<=) :num->num->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    (j :num)))
                  ((((<=) :num->num->bool)
                    ((((EXP) :num->num->num) (p :num)) (j :num)))
                   (n :num)))) (j :num)))))))
          (\(x :num).
           (((nsum :(num->bool)->(num->num)->num)
             ((((..) :num->num->num->bool)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              (n :num)))
            (\(m :num).
             ((((COND :bool->num->num->num)
                (((num_divides :num->num->bool)
                  ((((EXP) :num->num->num) (p :num)) (x :num)))
                 (m :num)))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              ((NUMERAL :num->num) (_0 :num)))))))))
       ((((=) :num->num->bool)
         (((nsum :(num->bool)->(num->num)->num)
           ((GSPEC :(num->bool)->num->bool)
            (\(v :num).
             (((?) :(num->bool)->bool)
              (\(j :num).
               ((((SETSPEC :num->bool->num->bool) (v :num))
                 ((((/\) :bool->bool->bool)
                   ((((<=) :num->num->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    (j :num)))
                  ((((<=) :num->num->bool)
                    ((((EXP) :num->num->num) (p :num)) (j :num)))
                   (n :num)))) (j :num)))))))
          (\(x :num).
           (((nsum :(num->bool)->(num->num)->num)
             ((((..) :num->num->num->bool)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              (n :num)))
            (\(m :num).
             ((((COND :bool->num->num->num)
                (((num_divides :num->num->bool)
                  ((((EXP) :num->num->num) (p :num)) (x :num)))
                 (m :num)))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              ((NUMERAL :num->num) (_0 :num))))))))
        (((nsum :(num->bool)->(num->num)->num)
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(j :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((((/\) :bool->bool->bool)
                  ((((<=) :num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   (j :num)))
                 ((((<=) :num->num->bool)
                   ((((EXP) :num->num->num) (p :num)) (j :num)))
                  (n :num)))) (j :num)))))))
         (\(j :num).
          ((((DIV) :num->num->num) (n :num))
           ((((EXP) :num->num->num) (p :num)) (j :num))))))) [41]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),3,10,9,8,7,40;
      ((((==>) :bool->bool->bool)
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((FINITE :(num->bool)->bool)
             ((((..) :num->num->num->bool)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              (n :num))))
           ((FINITE :(num->bool)->bool)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(j :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((((/\) :bool->bool->bool)
                    ((((<=) :num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (j :num)))
                   ((((<=) :num->num->bool)
                     ((((EXP) :num->num->num) (p :num)) (j :num)))
                    (n :num)))) (j :num)))))))))
         ((((=) :num->num->bool)
           (((nsum :(num->bool)->(num->num)->num)
             ((((..) :num->num->num->bool)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              (n :num)))
            (\(m :num).
             (((nsum :(num->bool)->(num->num)->num)
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(j :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     ((((/\) :bool->bool->bool)
                       ((((<=) :num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))) (j :num)))
                      ((((<=) :num->num->bool)
                        ((((EXP) :num->num->num) (p :num)) (j :num)))
                       (n :num)))) (j :num)))))))
              (\(j :num).
               ((((COND :bool->num->num->num)
                  (((num_divides :num->num->bool)
                    ((((EXP) :num->num->num) (p :num)) (j :num)))
                   (m :num)))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                ((NUMERAL :num->num) (_0 :num))))))))
          (((nsum :(num->bool)->(num->num)->num)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(j :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((((/\) :bool->bool->bool)
                    ((((<=) :num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (j :num)))
                   ((((<=) :num->num->bool)
                     ((((EXP) :num->num->num) (p :num)) (j :num)))
                    (n :num)))) (j :num)))))))
           (\(j :num).
            (((nsum :(num->bool)->(num->num)->num)
              ((((..) :num->num->num->bool)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
               (n :num)))
             (\(m :num).
              ((\(j :num).
                ((((COND :bool->num->num->num)
                   (((num_divides :num->num->bool)
                     ((((EXP) :num->num->num) (p :num)) (j :num)))
                    (m :num)))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                 ((NUMERAL :num->num) (_0 :num)))) (j :num)))))))))
       ((((=) :num->num->bool)
         (((nsum :(num->bool)->(num->num)->num)
           ((((..) :num->num->num->bool)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
            (n :num)))
          (\(m :num).
           (((nsum :(num->bool)->(num->num)->num)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(j :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((/\) :bool->bool->bool)
                     ((((<=) :num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (j :num)))
                    ((((<=) :num->num->bool)
                      ((((EXP) :num->num->num) (p :num)) (j :num)))
                     (n :num)))) (j :num)))))))
            (\(j :num).
             ((((COND :bool->num->num->num)
                (((num_divides :num->num->bool)
                  ((((EXP) :num->num->num) (p :num)) (j :num)))
                 (m :num)))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              ((NUMERAL :num->num) (_0 :num))))))))
        (((nsum :(num->bool)->(num->num)->num)
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(j :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((((/\) :bool->bool->bool)
                  ((((<=) :num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   (j :num)))
                 ((((<=) :num->num->bool)
                   ((((EXP) :num->num->num) (p :num)) (j :num)))
                  (n :num)))) (j :num)))))))
         (\(j :num).
          ((((DIV) :num->num->num) (n :num))
           ((((EXP) :num->num->num) (p :num)) (j :num))))))) [42]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_NUMSEG; FINITE_EXP_LE])),3,10,9,8,7,41;
      ((((=) :num->num->bool)
        (((nsum :(num->bool)->(num->num)->num)
          ((((..) :num->num->num->bool)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
           (n :num)))
         (\(m :num).
          (((nsum :(num->bool)->(num->num)->num)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(j :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((((/\) :bool->bool->bool)
                    ((((<=) :num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (j :num)))
                   ((((<=) :num->num->bool)
                     ((((EXP) :num->num->num) (p :num)) (j :num)))
                    (n :num)))) (j :num)))))))
           (\(j :num).
            ((((COND :bool->num->num->num)
               (((num_divides :num->num->bool)
                 ((((EXP) :num->num->num) (p :num)) (j :num)))
                (m :num)))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
             ((NUMERAL :num->num) (_0 :num))))))))
       (((nsum :(num->bool)->(num->num)->num)
         ((GSPEC :(num->bool)->num->bool)
          (\(v :num).
           (((?) :(num->bool)->bool)
            (\(j :num).
             ((((SETSPEC :num->bool->num->bool) (v :num))
               ((((/\) :bool->bool->bool)
                 ((((<=) :num->num->bool)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                  (j :num)))
                ((((<=) :num->num->bool)
                  ((((EXP) :num->num->num) (p :num)) (j :num)))
                 (n :num)))) (j :num)))))))
        (\(j :num).
         ((((DIV) :num->num->num) (n :num))
          ((((EXP) :num->num->num) (p :num)) (j :num)))))) [43]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (W ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhs rand) NSUM_SWAP)) lhand) snd)),3,10,9,8,7,42;
      ((((/\) :bool->bool->bool)
        ((((=) :num->num->bool)
          (((nsum :(num->bool)->(num->num)->num)
            ((((..) :num->num->num->bool)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
             (n :num)))
           (\(m :num).
            ((CARD :(num->bool)->num)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(j :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((/\) :bool->bool->bool)
                     ((((<=) :num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (j :num)))
                    (((num_divides :num->num->bool)
                      ((((EXP) :num->num->num) (p :num)) (j :num)))
                     (m :num)))) (j :num))))))))))
         (((nsum :(num->bool)->(num->num)->num)
           ((((..) :num->num->num->bool)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
            (n :num)))
          (\(m :num).
           (((nsum :(num->bool)->(num->num)->num)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(j :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((/\) :bool->bool->bool)
                     ((((<=) :num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (j :num)))
                    ((((<=) :num->num->bool)
                      ((((EXP) :num->num->num) (p :num)) (j :num)))
                     (n :num)))) (j :num)))))))
            (\(j :num).
             ((((COND :bool->num->num->num)
                (((num_divides :num->num->bool)
                  ((((EXP) :num->num->num) (p :num)) (j :num)))
                 (m :num)))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              ((NUMERAL :num->num) (_0 :num)))))))))
       ((((=) :num->num->bool)
         (((nsum :(num->bool)->(num->num)->num)
           ((((..) :num->num->num->bool)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
            (n :num)))
          (\(m :num).
           (((nsum :(num->bool)->(num->num)->num)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(j :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((/\) :bool->bool->bool)
                     ((((<=) :num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (j :num)))
                    ((((<=) :num->num->bool)
                      ((((EXP) :num->num->num) (p :num)) (j :num)))
                     (n :num)))) (j :num)))))))
            (\(j :num).
             ((((COND :bool->num->num->num)
                (((num_divides :num->num->bool)
                  ((((EXP) :num->num->num) (p :num)) (j :num)))
                 (m :num)))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              ((NUMERAL :num->num) (_0 :num))))))))
        (((nsum :(num->bool)->(num->num)->num)
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(j :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((((/\) :bool->bool->bool)
                  ((((<=) :num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   (j :num)))
                 ((((<=) :num->num->bool)
                   ((((EXP) :num->num->num) (p :num)) (j :num)))
                  (n :num)))) (j :num)))))))
         (\(j :num).
          ((((DIV) :num->num->num) (n :num))
           ((((EXP) :num->num->num) (p :num)) (j :num))))))) [44]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),3,10,9,8,7,20,43;
      (nsum:(num->bool)->(num->num)->num) (1..(n:num))
      (\(m:num).
           (CARD:(num->bool)->num)
           {(j:num) | 1 <= (j:num) /\
                      (num_divides:num->num->bool)
                      ((p:num) EXP (j:num))
                      (m:num)}) =
      (nsum:(num->bool)->(num->num)->num)
      {(j:num) | 1 <= (j:num) /\ (p:num) EXP (j:num) <= (n:num)}
      (\(j:num). (n:num) DIV (p:num) EXP (j:num)) [45]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (TRANS_TAC EQ_TRANS
  (parse_term
     "nsum(1..n) (\\m. nsum {j | 1 <= j /\\ p EXP j <= n}\n                         (\\j. if p EXP j divides m then 1 else 0))")),3,10,9,8,7,44;
      (nsum:(num->bool)->(num->num)->num) (1..(n:num))
      (\(m:num). (index:num->num->num) (p:num) (m:num)) =
      (nsum:(num->bool)->(num->num)->num)
      {(j:num) | 1 <= (j:num) /\ (p:num) EXP (j:num) <= (n:num)}
      (\(j:num). (n:num) DIV (p:num) EXP (j:num)) [46]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [index_def; LE_1]),3,10,9,8,7,45;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC),3,10,9,8,7,46;
    (nsum:(num->bool)->(num->num)->num) (1..(n:num))
    (\(m:num). (index:num->num->num) (p:num) (m:num)) =
    (nsum:(num->bool)->(num->num)->num)
    {(j:num) | 1 <= (j:num) /\ (p:num) EXP (j:num) <= (n:num)}
    (\(j:num). (n:num) DIV (p:num) EXP (j:num)) [47] by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "~(p = 0) /\\ ~(p = 1) /\\ 2 <= p /\\ ~(p <= 1)")
  STRIP_ASSUME_TAC),3,5,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [INDEX_FACT]),3,47;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let INDEX_FACT_UNBOUNDED = Miz3_inline.prove
 (`!p n. prime p
         ==> index p (FACT n) = nsum {j | 1 <= j} (\j. n DIV (p EXP j))`,
  ("@binding:Library/prime.ml:1360:4:INDEX_FACT_UNBOUNDED:0", {miz|!(p:num) (n:num).
    (prime:num->bool) (p:num)
    ==> (index:num->num->num) (p:num) ((FACT:num->num) (n:num)) =
        (nsum:(num->bool)->(num->num)->num) {(j:num) | 1 <= (j:num)}
        (\(j:num). (n:num) DIV (p:num) EXP (j:num)) [1]
proof
  !(n:num) (p:num).
      (prime:num->bool) (p:num)
      ==> (index:num->num->num) (p:num) ((FACT:num->num) (n:num)) =
          (nsum:(num->bool)->(num->num)->num) {(j:num) | 1 <= (j:num)}
          (\(j:num). (n:num) DIV (p:num) EXP (j:num)) [2]
  proof
    let n p be num;
    assume (prime:num->bool) (p:num) [3];
    ((((/\) :bool->bool->bool)
    ((((SUBSET) :(num->bool)->(num->bool)->bool)
      ((GSPEC :(num->bool)->num->bool)
       (\(v :num).
        (((?) :(num->bool)->bool)
         (\(j :num).
          ((((SETSPEC :num->bool->num->bool) (v :num))
            ((((/\) :bool->bool->bool)
              ((((<=) :num->num->bool)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
               (j :num)))
             ((((<=) :num->num->bool)
               ((((EXP) :num->num->num) (p :num)) (j :num))) (n :num))))
           (j :num)))))))
     ((GSPEC :(num->bool)->num->bool)
      (\(v :num).
       (((?) :(num->bool)->bool)
        (\(j :num).
         ((((SETSPEC :num->bool->num->bool) (v :num))
           ((((<=) :num->num->bool)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
            (j :num))) (j :num))))))))
    (((!) :(num->bool)->bool)
    (\(x :num).
     ((((==>) :bool->bool->bool)
       ((((/\) :bool->bool->bool)
         ((((IN) :num->(num->bool)->bool) (x :num))
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(j :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((((<=) :num->num->bool)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                 (j :num))) (j :num))))))))
        (((~) :bool->bool)
         ((((IN) :num->(num->bool)->bool) (x :num))
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(j :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((((/\) :bool->bool->bool)
                  ((((<=) :num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   (j :num)))
                 ((((<=) :num->num->bool)
                   ((((EXP) :num->num->num) (p :num)) (j :num)))
                  (n :num)))) (j :num))))))))))
      ((((=) :num->num->bool)
        ((\(j :num).
          ((((DIV) :num->num->num) (n :num))
           ((((EXP) :num->num->num) (p :num)) (j :num)))) (x :num)))
       ((NUMERAL :num->num) (_0 :num))))))) [4]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC
  [SUBSET; IN_ELIM_THM; IMP_CONJ; DIV_EQ_0; EXP_EQ_0; PRIME_IMP_NZ; NOT_LE])),3;
    (nsum:(num->bool)->(num->num)->num) {(j:num) | 1 <= (j:num)}
    (\(j:num). (n:num) DIV (p:num) EXP (j:num)) =
    (nsum:(num->bool)->(num->num)->num)
    {(j:num) | 1 <= (j:num) /\ (p:num) EXP (j:num) <= (n:num)}
    (\(j:num). (n:num) DIV (p:num) EXP (j:num)) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC NSUM_SUPERSET),3,4;
    (nsum:(num->bool)->(num->num)->num)
    {(j:num) | 1 <= (j:num) /\ (p:num) EXP (j:num) <= (n:num)}
    (\(j:num). (n:num) DIV (p:num) EXP (j:num)) =
    (nsum:(num->bool)->(num->num)->num) {(j:num) | 1 <= (j:num)}
    (\(j:num). (n:num) DIV (p:num) EXP (j:num)) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC SYM_CONV),3,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [INDEX_FACT_ALT]),3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let PRIMEPOW_DIVIDES_FACT = Miz3_inline.prove
 (`!p n k. prime p
           ==> (p EXP k divides FACT n <=>
                k <= nsum {j | 1 <= j /\ p EXP j <= n} (\j. n DIV (p EXP j)))`,
  ("@binding:Library/prime.ml:1368:4:PRIMEPOW_DIVIDES_FACT:0", {miz|!(p:num) (n:num) (k:num).
    (prime:num->bool) (p:num)
    ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
        ((FACT:num->num) (n:num)) =
        ((k:num) <=
         (nsum:(num->bool)->(num->num)->num)
         {(j:num) | 1 <= (j:num) /\ (p:num) EXP (j:num) <= (n:num)}
         (\(j:num). (n:num) DIV (p:num) EXP (j:num))) [1]
proof
  (((!) :(num->bool)->bool)
   (\(p :num).
    (((!) :(num->bool)->bool)
     (\(n :num).
      (((!) :(num->bool)->bool)
       (\(k :num).
        ((((==>) :bool->bool->bool) ((prime :num->bool) (p :num)))
         ((((=) :bool->bool->bool)
           ((((\/) :bool->bool->bool)
             ((((=) :num->num->bool) (p :num))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
            ((((<=) :num->num->bool) (k :num))
             (((nsum :(num->bool)->(num->num)->num)
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(j :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     ((((/\) :bool->bool->bool)
                       ((((<=) :num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))) (j :num)))
                      ((((<=) :num->num->bool)
                        ((((EXP) :num->num->num) (p :num)) (j :num)))
                       (n :num)))) (j :num)))))))
              (\(j :num).
               ((((DIV) :num->num->num) (n :num))
                ((((EXP) :num->num->num) (p :num)) (j :num))))))))
          ((((<=) :num->num->bool) (k :num))
           (((nsum :(num->bool)->(num->num)->num)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(j :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((/\) :bool->bool->bool)
                     ((((<=) :num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (j :num)))
                    ((((<=) :num->num->bool)
                      ((((EXP) :num->num->num) (p :num)) (j :num)))
                     (n :num)))) (j :num)))))))
            (\(j :num).
             ((((DIV) :num->num->num) (n :num))
              ((((EXP) :num->num->num) (p :num)) (j :num)))))))))))))) [2]
    by MESON_TAC [PRIME_1];
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [PRIMEPOW_DIVIDES_INDEX; INDEX_FACT_ALT; FACT_NZ]),2;
|miz}));;

let INDEX_REFL = Miz3_inline.prove
 (`!n. index n n = if n <= 1 then 0 else 1`,
  ("@binding:Library/prime.ml:1375:4:INDEX_REFL:0", {miz|!(n:num).
    (index:num->num->num) (n:num) (n:num) =
    (if (n:num) <= 1 then 0 else 1) [1]
proof
  let n be num;
  (n:num) <= 1 ==> (index:num->num->num) (n:num) (n:num) = 0 [2]
  proof
    assume (n:num) <= 1 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [index_def]),3;
  ~((n:num) <= 1) ==> (index:num->num->num) (n:num) (n:num) = 1 [4]
  proof
    assume ~((n:num) <= 1) [5];
    (n:num) = 0
    ==> (if (n:num) = 0
         then 0
         else (CARD:(num->bool)->num)
              {(j:num) | 1 <= (j:num) /\
                         (num_divides:num->num->bool)
                         ((n:num) EXP (j:num))
                         (n:num)}) =
        1 [6]
    proof
      assume (n:num) = 0 [7];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_ARITH_TAC),5,7;
    ~((n:num) = 0)
    ==> (if (n:num) = 0
         then 0
         else (CARD:(num->bool)->num)
              {(j:num) | 1 <= (j:num) /\
                         (num_divides:num->num->bool)
                         ((n:num) EXP (j:num))
                         (n:num)}) =
        1 [8]
    proof
      assume ~((n:num) = 0) [9];
      2 <= (n:num)
      ==> (CARD:(num->bool)->num)
          {(j:num) | 1 <= (j:num) /\
                     (num_divides:num->num->bool) ((n:num) EXP (j:num))
                     ((n:num) EXP 1)} =
          1 [10]
      proof
        assume 2 <= (n:num) [11];
        (CARD:(num->bool)->num)
        {(j:num) | 1 <= (j:num) /\
                   (num_divides:num->num->bool) ((n:num) EXP (j:num))
                   ((n:num) EXP 1)} =
        1 [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [DIVIDES_EXP_LE; GSYM numseg; CARD_NUMSEG_1]),5,9,11;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),5,9,11,12;
      ~(2 <= (n:num))
      ==> (CARD:(num->bool)->num)
          {(j:num) | 1 <= (j:num) /\
                     (num_divides:num->num->bool) ((n:num) EXP (j:num))
                     ((n:num) EXP 1)} =
          1 [13]
      proof
        assume ~(2 <= (n:num)) [14];
      qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_ARITH_TAC),5,9,14;
      (CARD:(num->bool)->num)
      {(j:num) | 1 <= (j:num) /\
                 (num_divides:num->num->bool) ((n:num) EXP (j:num))
                 ((n:num) EXP 1)} =
      1 [15]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "2 <= n")),5,9,10,13;
      (CARD:(num->bool)->num)
      {(j:num) | 1 <= (j:num) /\
                 (num_divides:num->num->bool) ((n:num) EXP (j:num))
                 (n:num)} =
      1 [16]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC
  [MESON [EXP_1] (parse_term "a divides b <=> a divides b EXP 1")]),5,9,15;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),5,9,16;
    (if (n:num) = 0
     then 0
     else (CARD:(num->bool)->num)
          {(j:num) | 1 <= (j:num) /\
                     (num_divides:num->num->bool) ((n:num) EXP (j:num))
                     (n:num)}) =
    1 [17]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n = 0")),5,6,8;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [index_def]),5,17;
qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,4;
|miz}));;

let INDEX_EQ_0 = Miz3_inline.prove
 (`!p n. index p n = 0 <=> n = 0 \/ p = 1 \/ ~(p divides n)`,
  ("@binding:Library/prime.ml:1383:4:INDEX_EQ_0:0", {miz|!(p:num) (n:num).
    ((index:num->num->num) (p:num) (n:num) = 0) =
    ((n:num) = 0 \/
     (p:num) = 1 \/
     ~(num_divides:num->num->bool) (p:num) (n:num)) [1]
proof
  let p n be num;
  ~(~((n:num) = 0 \/ (p:num) = 1) /\
    (num_divides:num->num->bool) (p:num) (n:num)) =
  ((n:num) = 0 \/
   (p:num) = 1 \/
   ~(num_divides:num->num->bool) (p:num) (n:num)) [2] by MESON_TAC [];
  ~(1 <= (index:num->num->num) (p:num) (n:num)) =
  ((n:num) = 0 \/
   (p:num) = 1 \/
   ~(num_divides:num->num->bool) (p:num) (n:num)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LE_INDEX; EXP_1; ARITH]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [ARITH_RULE (parse_term "n = 0 <=> ~(1 <= n)")]),3;
|miz}));;

let INDEX_ZERO = Miz3_inline.prove
 (`!p n. ~(p divides n) ==> index p n = 0`,
  ("@binding:Library/prime.ml:1389:4:INDEX_ZERO:0", {miz|!(p:num) (n:num).
    ~(num_divides:num->num->bool) (p:num) (n:num)
    ==> (index:num->num->num) (p:num) (n:num) = 0 [1] by SIMP_TAC [INDEX_EQ_0];
|miz}));;

let INDEX_POW = Miz3_inline.prove
 (`!p n k. index (p EXP k) n = index p n DIV k`,
  ("@binding:Library/prime.ml:1393:4:INDEX_POW:0", {miz|!(p:num) (n:num) (k:num).
    (index:num->num->num) ((p:num) EXP (k:num)) (n:num) =
    (index:num->num->num) (p:num) (n:num) DIV (k:num) [1]
proof
  let p n k be num;
  (k:num) = 0
  ==> (index:num->num->num) ((p:num) EXP (k:num)) (n:num) =
      (index:num->num->num) (p:num) (n:num) DIV (k:num) [2]
  proof
    assume (k:num) = 0 [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [DIV_ZERO; INDEX_EQ_0; EXP]),3;
  ~((k:num) = 0)
  ==> (index:num->num->num) ((p:num) EXP (k:num)) (n:num) =
      (index:num->num->num) (p:num) (n:num) DIV (k:num) [4]
  proof
    assume ~((k:num) = 0) [5];
    !(d:num).
        ((d:num) <=
         (index:num->num->num) ((p:num) EXP (k:num)) (n:num)) =
        ((d:num) <= (index:num->num->num) (p:num) (n:num) DIV (k:num)) [6]
    proof
      let d be num;
      (((n:num) = 0 \/ (p:num) EXP (k:num) = 1 ==> (d:num) = 0) /\
       (num_divides:num->num->bool) ((p:num) EXP ((k:num) * (d:num)))
       (n:num)) =
      (((n:num) = 0 \/ (p:num) = 1 ==> (k:num) * (d:num) = 0) /\
       (num_divides:num->num->bool) ((p:num) EXP ((k:num) * (d:num)))
       (n:num)) [7]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MULT_EQ_0; EXP_EQ_1]),5;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [LE_INDEX; LE_RDIV_EQ; EXP_EXP]),5,7;
    (index:num->num->num) ((p:num) EXP (k:num)) (n:num) =
    (index:num->num->num) (p:num) (n:num) DIV (k:num) [8] by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC I
  [MESON [LE_TRANS; LE_ANTISYM]
     (parse_term "(m:num = n) <=> !d. d <= m <=> d <= n")]),5,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),5,8;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "k = 0")),2,4;
|miz}));;

let INDEX_PRIME = Miz3_inline.prove
 (`!p a. prime p ==> index a p = if p = a then 1 else 0`,
  ("@binding:Library/prime.ml:1402:4:INDEX_PRIME:0", {miz|!(p:num) (a:num).
    (prime:num->bool) (p:num)
    ==> (index:num->num->num) (a:num) (p:num) =
        (if (p:num) = (a:num) then 1 else 0) [1]
proof
  let p a be num;
  assume (prime:num->bool) (p:num) [2];
  (p:num) = (a:num) ==> (index:num->num->num) (a:num) (p:num) = 1 [3]
  proof
    assume (p:num) = (a:num) [4];
    (if (a:num) <= 1 then 0 else 1) = 1 [5] by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC
  [prime;
  PRIME_0;
  PRIME_1;
  ARITH_RULE (parse_term "p <= 1 <=> p = 0 \\/ p = 1")]),2,4;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [INDEX_REFL; INDEX_EQ_0]),2,4,5;
  ~((p:num) = (a:num)) ==> (index:num->num->num) (a:num) (p:num) = 0 [6]
  proof
    assume ~((p:num) = (a:num)) [7];
    (p:num) = 0 \/
    (a:num) = 1 \/
    ~(num_divides:num->num->bool) (a:num) (p:num) [8] by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC
  [prime;
  PRIME_0;
  PRIME_1;
  ARITH_RULE (parse_term "p <= 1 <=> p = 0 \\/ p = 1")]),2,7;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [INDEX_REFL; INDEX_EQ_0]),2,7,8;
qed by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),2,3,6;
|miz}));;

let INDEX_TRIVIAL_BOUND = Miz3_inline.prove
 (`!n p. index p n <= n`,
  ("@binding:Library/prime.ml:1409:4:INDEX_TRIVIAL_BOUND:0", {miz|!(n:num) (p:num). (index:num->num->num) (p:num) (n:num) <= (n:num) [1]
proof
  !(p:num) (n:num). (index:num->num->num) (p:num) (n:num) <= (n:num) [2]
  proof
    let p n be num;
    (p:num) <= 1 \/ (n:num) = 0
    ==> (num_divides:num->num->bool) ((p:num) EXP (n:num)) (n:num) =
        ((n:num) = 0 \/ (p:num) = 1 \/ (n:num) <= 0)
    ==> 0 <= (n:num) [3]
    proof
      assume (p:num) <= 1 \/ (n:num) = 0 [4];
    qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LE_0]),4;
    ((((==>) :bool->bool->bool)
      (((~) :bool->bool)
       ((((\/) :bool->bool->bool)
         ((((<=) :num->num->bool) (p :num))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
        ((((=) :num->num->bool) (n :num))
         ((NUMERAL :num->num) (_0 :num))))))
     ((((==>) :bool->bool->bool)
       ((((=) :bool->bool->bool)
         (((num_divides :num->num->bool)
           ((((EXP) :num->num->num) (p :num)) (n :num))) (n :num)))
        ((((\/) :bool->bool->bool)
          ((((=) :num->num->bool) (n :num))
           ((NUMERAL :num->num) (_0 :num))))
         ((((\/) :bool->bool->bool)
           ((((=) :num->num->bool) (p :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          ((((<=) :num->num->bool) (n :num))
           ((CARD :(num->bool)->num)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(j :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((((/\) :bool->bool->bool)
                    ((((<=) :num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (j :num)))
                   (((num_divides :num->num->bool)
                     ((((EXP) :num->num->num) (p :num)) (j :num)))
                    (n :num)))) (j :num))))))))))))
      ((((<=) :num->num->bool)
        ((CARD :(num->bool)->num)
         ((GSPEC :(num->bool)->num->bool)
          (\(v :num).
           (((?) :(num->bool)->bool)
            (\(j :num).
             ((((SETSPEC :num->bool->num->bool) (v :num))
               ((((/\) :bool->bool->bool)
                 ((((<=) :num->num->bool)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                  (j :num)))
                (((num_divides :num->num->bool)
                  ((((EXP) :num->num->num) (p :num)) (j :num)))
                 (n :num)))) (j :num)))))))) (n :num)))) [5]
    proof
      assume ~((p:num) <= 1 \/ (n:num) = 0) [6];
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((<) :num->num->bool)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
           (p :num)))
         (((~) :bool->bool)
          ((((=) :num->num->bool) (n :num))
           ((NUMERAL :num->num) (_0 :num))))))
       ((((==>) :bool->bool->bool)
         ((((=) :bool->bool->bool)
           (((num_divides :num->num->bool)
             ((((EXP) :num->num->num) (p :num)) (n :num))) (n :num)))
          ((((\/) :bool->bool->bool)
            ((((=) :num->num->bool) (n :num))
             ((NUMERAL :num->num) (_0 :num))))
           ((((\/) :bool->bool->bool)
             ((((=) :num->num->bool) (p :num))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
            ((((<=) :num->num->bool) (n :num))
             ((CARD :(num->bool)->num)
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(j :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((((/\) :bool->bool->bool)
                      ((((<=) :num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (j :num)))
                     (((num_divides :num->num->bool)
                       ((((EXP) :num->num->num) (p :num)) (j :num)))
                      (n :num)))) (j :num))))))))))))
        ((((<=) :num->num->bool)
          ((CARD :(num->bool)->num)
           ((GSPEC :(num->bool)->num->bool)
            (\(v :num).
             (((?) :(num->bool)->bool)
              (\(j :num).
               ((((SETSPEC :num->bool->num->bool) (v :num))
                 ((((/\) :bool->bool->bool)
                   ((((<=) :num->num->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    (j :num)))
                  (((num_divides :num->num->bool)
                    ((((EXP) :num->num->num) (p :num)) (j :num)))
                   (n :num)))) (j :num)))))))) (n :num)))) [7]
      proof
        assume 1 < (p:num) /\ ~((n:num) = 0) [8];
        ((((==>) :bool->bool->bool)
          ((((=) :bool->bool->bool)
            ((((<=) :num->num->bool) (n :num))
             ((CARD :(num->bool)->num)
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(j :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((((/\) :bool->bool->bool)
                      ((((<=) :num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (j :num)))
                     (((num_divides :num->num->bool)
                       ((((EXP) :num->num->num) (p :num)) (j :num)))
                      (n :num)))) (j :num)))))))))
           (((num_divides :num->num->bool)
             ((((EXP) :num->num->num) (p :num)) (n :num))) (n :num))))
         ((((<=) :num->num->bool)
           ((CARD :(num->bool)->num)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(j :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((((/\) :bool->bool->bool)
                    ((((<=) :num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (j :num)))
                   (((num_divides :num->num->bool)
                     ((((EXP) :num->num->num) (p :num)) (j :num)))
                    (n :num)))) (j :num)))))))) (n :num))) [9]
        proof
          assume ((n:num) <=
                  (CARD:(num->bool)->num)
                  {(j:num) | 1 <= (j:num) /\
                             (num_divides:num->num->bool)
                             ((p:num) EXP (j:num))
                             (n:num)}) =
                 (num_divides:num->num->bool) ((p:num) EXP (n:num))
                 (n:num) [10];
          2 <= (p:num) [11]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_ARITH_TAC),8,10;
          2 EXP (n:num) <= (p:num) EXP (n:num) [12]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC EXP_MONO_LE_IMP),8,10,11;
          (n:num) < 2 EXP (n:num) /\
          2 EXP (n:num) <= (p:num) EXP (n:num) [13]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LT_POW2_REFL]),8,10,12;
          ?(n':num).
              (n:num) < (n':num) /\ (n':num) <= (p:num) EXP (n:num) [14]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "2 EXP n")),8,10,13;
          (n:num) < (p:num) EXP (n:num) [15]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC LTE_TRANS),8,10,14;
          (p:num) EXP (n:num) <= (n:num) \/ (n:num) = 0 ==> (F:bool) [16]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [NOT_LE]),8,10,15;
          ~(num_divides:num->num->bool) ((p:num) EXP (n:num)) (n:num) [17]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP DIVIDES_LE))),8,10,16;
          ~((n:num) <=
            (CARD:(num->bool)->num)
            {(j:num) | 1 <= (j:num) /\
                       (num_divides:num->num->bool)
                       ((p:num) EXP (j:num))
                       (n:num)}) [18]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),8,10,17;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "~(m:num <= n) ==> n <= m"))),8,10,18;
        ((((==>) :bool->bool->bool)
          ((((=) :bool->bool->bool)
            (((num_divides :num->num->bool)
              ((((EXP) :num->num->num) (p :num)) (n :num))) (n :num)))
           ((((<=) :num->num->bool) (n :num))
            ((CARD :(num->bool)->num)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(j :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((/\) :bool->bool->bool)
                     ((((<=) :num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (j :num)))
                    (((num_divides :num->num->bool)
                      ((((EXP) :num->num->num) (p :num)) (j :num)))
                     (n :num)))) (j :num))))))))))
         ((((<=) :num->num->bool)
           ((CARD :(num->bool)->num)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(j :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((((/\) :bool->bool->bool)
                    ((((<=) :num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (j :num)))
                   (((num_divides :num->num->bool)
                     ((((EXP) :num->num->num) (p :num)) (j :num)))
                    (n :num)))) (j :num)))))))) (n :num))) [19]
          by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) ASSUME_TAC SYM)),8,9;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "1 < p ==> ~(p = 1)")]),8,19;
      ((((==>) :bool->bool->bool)
        ((((=) :bool->bool->bool)
          (((num_divides :num->num->bool)
            ((((EXP) :num->num->num) (p :num)) (n :num))) (n :num)))
         ((((\/) :bool->bool->bool)
           ((((=) :num->num->bool) (n :num))
            ((NUMERAL :num->num) (_0 :num))))
          ((((\/) :bool->bool->bool)
            ((((=) :num->num->bool) (p :num))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
           ((((<=) :num->num->bool) (n :num))
            ((CARD :(num->bool)->num)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(j :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((/\) :bool->bool->bool)
                     ((((<=) :num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (j :num)))
                    (((num_divides :num->num->bool)
                      ((((EXP) :num->num->num) (p :num)) (j :num)))
                     (n :num)))) (j :num))))))))))))
       ((((<=) :num->num->bool)
         ((CARD :(num->bool)->num)
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(j :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((((/\) :bool->bool->bool)
                  ((((<=) :num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   (j :num)))
                 (((num_divides :num->num->bool)
                   ((((EXP) :num->num->num) (p :num)) (j :num)))
                  (n :num)))) (j :num)))))))) (n :num))) [20]
        by MIZ3_HOL_BRANCHES [""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [DE_MORGAN_THM; NOT_LE])),6,7;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LE_0]),6,20;
    ((((==>) :bool->bool->bool)
      ((((=) :bool->bool->bool)
        (((num_divides :num->num->bool)
          ((((EXP) :num->num->num) (p :num)) (n :num))) (n :num)))
       ((((\/) :bool->bool->bool)
         ((((=) :num->num->bool) (n :num))
          ((NUMERAL :num->num) (_0 :num))))
        ((((\/) :bool->bool->bool)
          ((((=) :num->num->bool) (p :num))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
         ((((<=) :num->num->bool) (n :num))
          ((((COND :bool->num->num->num)
             ((((\/) :bool->bool->bool)
               ((((<=) :num->num->bool) (p :num))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              ((((=) :num->num->bool) (n :num))
               ((NUMERAL :num->num) (_0 :num)))))
            ((NUMERAL :num->num) (_0 :num)))
           ((CARD :(num->bool)->num)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(j :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((((/\) :bool->bool->bool)
                    ((((<=) :num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (j :num)))
                   (((num_divides :num->num->bool)
                     ((((EXP) :num->num->num) (p :num)) (j :num)))
                    (n :num)))) (j :num)))))))))))))
     ((((<=) :num->num->bool)
       ((((COND :bool->num->num->num)
          ((((\/) :bool->bool->bool)
            ((((<=) :num->num->bool) (p :num))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
           ((((=) :num->num->bool) (n :num))
            ((NUMERAL :num->num) (_0 :num)))))
         ((NUMERAL :num->num) (_0 :num)))
        ((CARD :(num->bool)->num)
         ((GSPEC :(num->bool)->num->bool)
          (\(v :num).
           (((?) :(num->bool)->bool)
            (\(j :num).
             ((((SETSPEC :num->bool->num->bool) (v :num))
               ((((/\) :bool->bool->bool)
                 ((((<=) :num->num->bool)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                  (j :num)))
                (((num_divides :num->num->bool)
                  ((((EXP) :num->num->num) (p :num)) (j :num)))
                 (n :num)))) (j :num))))))))) (n :num))) [21]
      by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,5;
    (num_divides:num->num->bool) ((p:num) EXP (n:num)) (n:num) =
    ((n:num) = 0 \/
     (p:num) = 1 \/
     (n:num) <= (index:num->num->num) (p:num) (n:num))
    ==> (index:num->num->num) (p:num) (n:num) <= (n:num) [22]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [index_def]),21;
  qed by MIZ3_HOL_BRANCHES [] 1 (MP_TAC
  (ISPECL [parse_term "n:num"; parse_term "p:num"; parse_term "n:num"]
     PRIMEPOW_DIVIDES_INDEX)),22;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let INDEX_DECOMPOSITION = Miz3_inline.prove
 (`!n p. ?m. p EXP (index p n) * m = n /\ (n = 0 \/ p = 1 \/ ~(p divides m))`,
  ("@binding:Library/prime.ml:1424:4:INDEX_DECOMPOSITION:0", {miz|!(n:num) (p:num).
    ?(m:num).
        (p:num) EXP (index:num->num->num) (p:num) (n:num) * (m:num) =
        (n:num) /\
        ((n:num) = 0 \/
         (p:num) = 1 \/
         ~(num_divides:num->num->bool) (p:num) (m:num)) [1]
proof
  let n p be num;
  (num_divides:num->num->bool)
  ((p:num) EXP (index:num->num->num) (p:num) (n:num))
  (n:num)
  ==> ((n:num) = 0 \/ (p:num) = 1
       ==> (index:num->num->num) (p:num) (n:num) = 0)
  ==> (?(m:num).
           (p:num) EXP (index:num->num->num) (p:num) (n:num) * (m:num) =
           (n:num) /\
           ((n:num) = 0 \/
            (p:num) = 1 \/
            ~(num_divides:num->num->bool) (p:num) (m:num))) [2]
  proof
    assume (num_divides:num->num->bool)
           ((p:num) EXP (index:num->num->num) (p:num) (n:num))
           (n:num) [3];
    assume (n:num) = 0 \/ (p:num) = 1
           ==> (index:num->num->num) (p:num) (n:num) = 0 [4];
    !(m:num).
        (n:num) =
        (p:num) EXP (index:num->num->num) (p:num) (n:num) * (m:num)
        ==> (p:num) EXP (index:num->num->num) (p:num) (n:num) * (m:num) =
            (n:num) /\
            ((n:num) = 0 \/
             (p:num) = 1 \/
             ~(num_divides:num->num->bool) (p:num) (m:num)) [5]
    proof
      let m be num;
      (p:num) EXP (index:num->num->num) (p:num) (n:num) * (m:num) =
      (n:num)
      ==> (p:num) EXP (index:num->num->num) (p:num) (n:num) * (m:num) =
          (n:num) /\
          ((n:num) = 0 \/
           (p:num) = 1 \/
           ~(num_divides:num->num->bool) (p:num) (m:num)) [6]
      proof
        assume (p:num) EXP (index:num->num->num) (p:num) (n:num) *
               (m:num) =
               (n:num) [7];
        (n:num) = 0
        ==> ~(~((n:num) = 0 \/ (p:num) = 1) /\
              (num_divides:num->num->bool)
              ((p:num) EXP ((index:num->num->num) (p:num) (n:num) + 1))
              (n:num))
        ==> (n:num) = 0 \/
            (p:num) = 1 \/
            ~(num_divides:num->num->bool) (p:num) (m:num) [8]
        proof
          assume (n:num) = 0 [9];
        qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),4,7,9;
        ~((n:num) = 0)
        ==> ~(~((n:num) = 0 \/ (p:num) = 1) /\
              (num_divides:num->num->bool)
              ((p:num) EXP ((index:num->num->num) (p:num) (n:num) + 1))
              (n:num))
        ==> (n:num) = 0 \/
            (p:num) = 1 \/
            ~(num_divides:num->num->bool) (p:num) (m:num) [10]
        proof
          assume ~((n:num) = 0) [11];
          (p:num) = 1
          ==> ~(~((p:num) = 1) /\
                (num_divides:num->num->bool)
                ((p:num) EXP
                 ((index:num->num->num) (p:num) (n:num) + 1))
                (n:num))
          ==> (p:num) = 1 \/
              ~(num_divides:num->num->bool) (p:num) (m:num) [12]
          proof
            assume (p:num) = 1 [13];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),4,7,11,13;
          ~((p:num) = 1)
          ==> ~(~((p:num) = 1) /\
                (num_divides:num->num->bool)
                ((p:num) EXP
                 ((index:num->num->num) (p:num) (n:num) + 1))
                (n:num))
          ==> (p:num) = 1 \/
              ~(num_divides:num->num->bool) (p:num) (m:num) [14]
          proof
            assume ~((p:num) = 1) [15];
            (n:num) =
            (p:num) EXP (index:num->num->num) (p:num) (n:num) * (m:num)
            ==> (num_divides:num->num->bool) (p:num) (m:num)
            ==> (num_divides:num->num->bool)
                ((p:num) EXP (index:num->num->num) (p:num) (n:num) *
                 (p:num))
                (n:num) [16] from NUMBER_TAC;
            (num_divides:num->num->bool) (p:num) (m:num)
            ==> (num_divides:num->num->bool)
                ((p:num) EXP (index:num->num->num) (p:num) (n:num) *
                 (p:num))
                (n:num) [17]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC SYM)),4,7,11,15,16;
            ~(num_divides:num->num->bool)
             ((p:num) EXP ((index:num->num->num) (p:num) (n:num) + 1))
             (n:num)
            ==> ~(num_divides:num->num->bool) (p:num) (m:num) [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [EXP_ADD; EXP_1; CONTRAPOS_THM]),4,7,11,15,17;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,7,11,15,18;
          ~(~((p:num) = 1) /\
            (num_divides:num->num->bool)
            ((p:num) EXP ((index:num->num->num) (p:num) (n:num) + 1))
            (n:num))
          ==> (p:num) = 1 \/
              ~(num_divides:num->num->bool) (p:num) (m:num) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "p = 1")),4,7,11,12,14;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,7,11,19;
        ~(~((n:num) = 0 \/ (p:num) = 1) /\
          (num_divides:num->num->bool)
          ((p:num) EXP ((index:num->num->num) (p:num) (n:num) + 1))
          (n:num))
        ==> (n:num) = 0 \/
            (p:num) = 1 \/
            ~(num_divides:num->num->bool) (p:num) (m:num) [20]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "n = 0")),4,7,8,10;
        ((index:num->num->num) (p:num) (n:num) + 1 <=
         (index:num->num->num) (p:num) (n:num)) =
        (((n:num) = 0 \/ (p:num) = 1
          ==> (index:num->num->num) (p:num) (n:num) + 1 = 0) /\
         (num_divides:num->num->bool)
         ((p:num) EXP ((index:num->num->num) (p:num) (n:num) + 1))
         (n:num))
        ==> (n:num) = 0 \/
            (p:num) = 1 \/
            ~(num_divides:num->num->bool) (p:num) (m:num) [21]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ADD_EQ_0; ARITH_EQ; ARITH_RULE (parse_term "~(n + 1 <= n)")]),4,7,20;
        (n:num) = 0 \/
        (p:num) = 1 \/
        ~(num_divides:num->num->bool) (p:num) (m:num) [22] by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (SPECL [parse_term "n:num"; parse_term "p:num"; parse_term "index p n + 1"]
     LE_INDEX)),4,7,21;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,7,22;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) ASSUME_TAC SYM)),4,6;
    (?(x:num).
         (n:num) =
         (p:num) EXP (index:num->num->num) (p:num) (n:num) * (x:num))
    ==> (?(m:num).
             (p:num) EXP (index:num->num->num) (p:num) (n:num) *
             (m:num) =
             (n:num) /\
             ((n:num) = 0 \/
              (p:num) = 1 \/
              ~(num_divides:num->num->bool) (p:num) (m:num))) [23]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_EXISTS),4,5;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [divides]))),4,3,23;
  ((n:num) = 0 \/ (p:num) = 1
   ==> (index:num->num->num) (p:num) (n:num) = 0) /\
  (num_divides:num->num->bool)
  ((p:num) EXP (index:num->num->num) (p:num) (n:num))
  (n:num)
  ==> (?(m:num).
           (p:num) EXP (index:num->num->num) (p:num) (n:num) * (m:num) =
           (n:num) /\
           ((n:num) = 0 \/
            (p:num) = 1 \/
            ~(num_divides:num->num->bool) (p:num) (m:num))) [24]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
  ((index:num->num->num) (p:num) (n:num) <=
   (index:num->num->num) (p:num) (n:num)) =
  (((n:num) = 0 \/ (p:num) = 1
    ==> (index:num->num->num) (p:num) (n:num) = 0) /\
   (num_divides:num->num->bool)
   ((p:num) EXP (index:num->num->num) (p:num) (n:num))
   (n:num))
  ==> (?(m:num).
           (p:num) EXP (index:num->num->num) (p:num) (n:num) * (m:num) =
           (n:num) /\
           ((n:num) = 0 \/
            (p:num) = 1 \/
            ~(num_divides:num->num->bool) (p:num) (m:num))) [25]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LE_REFL]),24;
qed by MIZ3_HOL_BRANCHES [] 1 (MP_TAC
  (SPECL [parse_term "n:num"; parse_term "p:num"; parse_term "index p n"]
     LE_INDEX)),25;
|miz}));;

let INDEX_DECOMPOSITION_PRIME = Miz3_inline.prove
 (`!n p. prime p ==> ?m. p EXP (index p n) * m = n /\ (n = 0 \/ coprime(p,m))`,
  ("@binding:Library/prime.ml:1440:4:INDEX_DECOMPOSITION_PRIME:0", {miz|!(n:num) (p:num).
    (prime:num->bool) (p:num)
    ==> (?(m:num).
             (p:num) EXP (index:num->num->num) (p:num) (n:num) *
             (m:num) =
             (n:num) /\
             ((n:num) = 0 \/
              (num_coprime:num#num->bool) ((p:num),(m:num)))) [1]
proof
  let n p be num;
  assume (prime:num->bool) (p:num) [2];
  !(m:num).
      (p:num) EXP (index:num->num->num) (p:num) (n:num) * (m:num) =
      (n:num) /\
      ((n:num) = 0 \/
       (p:num) = 1 \/
       ~(num_divides:num->num->bool) (p:num) (m:num))
      ==> (p:num) EXP (index:num->num->num) (p:num) (n:num) * (m:num) =
          (n:num) /\
          ((n:num) = 0 \/
           (num_coprime:num#num->bool) ((p:num),(m:num))) [3]
  proof
    let m be num;
    (p:num) = 1
    ==> (p:num) EXP (index:num->num->num) (p:num) (n:num) * (m:num) =
        (n:num) /\
        ((n:num) = 0 \/
         (p:num) = 1 \/
         ~(num_divides:num->num->bool) (p:num) (m:num))
    ==> (p:num) EXP (index:num->num->num) (p:num) (n:num) * (m:num) =
        (n:num) /\
        ((n:num) = 0 \/ (num_coprime:num#num->bool) ((p:num),(m:num))) [4]
    proof
      assume (p:num) = 1 [5];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [PRIME_1]),2,5;
    ~((p:num) = 1)
    ==> (p:num) EXP (index:num->num->num) (p:num) (n:num) * (m:num) =
        (n:num) /\
        ((n:num) = 0 \/
         (p:num) = 1 \/
         ~(num_divides:num->num->bool) (p:num) (m:num))
    ==> (p:num) EXP (index:num->num->num) (p:num) (n:num) * (m:num) =
        (n:num) /\
        ((n:num) = 0 \/ (num_coprime:num#num->bool) ((p:num),(m:num))) [6]
    proof
      assume ~((p:num) = 1) [7];
      (n:num) = 0
      ==> (p:num) EXP (index:num->num->num) (p:num) (n:num) * (m:num) =
          (n:num) /\
          ((n:num) = 0 \/
           ~(num_divides:num->num->bool) (p:num) (m:num))
      ==> (p:num) EXP (index:num->num->num) (p:num) (n:num) * (m:num) =
          (n:num) /\
          ((n:num) = 0 \/
           (num_coprime:num#num->bool) ((p:num),(m:num))) [8]
      proof
        assume (n:num) = 0 [9];
      qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),2,7,9;
      ~((n:num) = 0)
      ==> (p:num) EXP (index:num->num->num) (p:num) (n:num) * (m:num) =
          (n:num) /\
          ((n:num) = 0 \/
           ~(num_divides:num->num->bool) (p:num) (m:num))
      ==> (p:num) EXP (index:num->num->num) (p:num) (n:num) * (m:num) =
          (n:num) /\
          ((n:num) = 0 \/
           (num_coprime:num#num->bool) ((p:num),(m:num))) [10]
      proof
        assume ~((n:num) = 0) [11];
        (p:num) EXP (index:num->num->num) (p:num) (n:num) * (m:num) =
        (n:num) /\
        ~(num_divides:num->num->bool) (p:num) (m:num)
        ==> (p:num) EXP (index:num->num->num) (p:num) (n:num) * (m:num) =
            (n:num) /\
            (num_coprime:num#num->bool) ((p:num),(m:num)) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [PRIME_COPRIME_STRONG]),2,7,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),2,7,11,12;
      (p:num) EXP (index:num->num->num) (p:num) (n:num) * (m:num) =
      (n:num) /\
      ((n:num) = 0 \/ ~(num_divides:num->num->bool) (p:num) (m:num))
      ==> (p:num) EXP (index:num->num->num) (p:num) (n:num) * (m:num) =
          (n:num) /\
          ((n:num) = 0 \/
           (num_coprime:num#num->bool) ((p:num),(m:num))) [13]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "n = 0")),2,7,8,10;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),2,7,13;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "p = 1")),2,4,6;
  (?(m:num).
       (p:num) EXP (index:num->num->num) (p:num) (n:num) * (m:num) =
       (n:num) /\
       ((n:num) = 0 \/
        (p:num) = 1 \/
        ~(num_divides:num->num->bool) (p:num) (m:num)))
  ==> (?(m:num).
           (p:num) EXP (index:num->num->num) (p:num) (n:num) * (m:num) =
           (n:num) /\
           ((n:num) = 0 \/
            (num_coprime:num#num->bool) ((p:num),(m:num)))) [14]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_EXISTS),2,3;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPECL [parse_term "n:num"; parse_term "p:num"] INDEX_DECOMPOSITION)),2,14;
|miz}));;

let INDEX_DECOMPOSITION_LE = Miz3_inline.prove
 (`!p e1 m1 e2 m2.
    p EXP e1 * m1 = p EXP e2 * m2 /\ ~(p = 0) /\ ~(p divides m2) ==> e1 <= e2`,
  ("@binding:Library/prime.ml:1449:4:INDEX_DECOMPOSITION_LE:0", {miz|!(p:num) (e1:num) (m1:num) (e2:num) (m2:num).
    (p:num) EXP (e1:num) * (m1:num) = (p:num) EXP (e2:num) * (m2:num) /\
    ~((p:num) = 0) /\
    ~(num_divides:num->num->bool) (p:num) (m2:num)
    ==> (e1:num) <= (e2:num) [1]
proof
  !(m1:num) (p:num) (m2:num) (e1:num) (e2:num).
      (p:num) EXP (e1:num) * (m1:num) = (p:num) EXP (e2:num) * (m2:num) /\
      ~((p:num) = 0) /\
      ~(num_divides:num->num->bool) (p:num) (m2:num)
      ==> (e1:num) <= (e2:num) [2]
  proof
    let m1 p m2 e1 e2 be num;
    ~((p:num) = 0)
    ==> ~((e1:num) <= (e2:num))
    ==> (p:num) EXP (e1:num) * (m1:num) =
        (p:num) EXP (e2:num) * (m2:num)
    ==> (num_divides:num->num->bool) (p:num) (m2:num) [3]
    proof
      assume ~((p:num) = 0) [4];
      !(d:num).
          (e1:num) = (e2:num) + (SUC:num->num) (d:num)
          ==> (p:num) EXP (e1:num) * (m1:num) =
              (p:num) EXP (e2:num) * (m2:num)
          ==> (num_divides:num->num->bool) (p:num) (m2:num) [5]
      proof
        let d be num;
        (num_divides:num->num->bool) (p:num)
        (((p:num) * (p:num) EXP (d:num)) * (m1:num)) [6]
          by MIZ3_HOL_CONTEXT [""] (CONV_TAC NUMBER_RULE),4;
        (num_divides:num->num->bool) (p:num)
        ((p:num) EXP (SUC:num->num) (d:num) * (m1:num)) [7]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXP]),4,6;
        (p:num) EXP (SUC:num->num) (d:num) * (m1:num) = (m2:num)
        ==> (num_divides:num->num->bool) (p:num) (m2:num) [8]
          by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),4,7;
        (p:num) EXP ((e2:num) + (SUC:num->num) (d:num)) * (m1:num) =
        (p:num) EXP (e2:num) * (m2:num)
        ==> (num_divides:num->num->bool) (p:num) (m2:num) [9]
          by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [EXP_ADD; GSYM MULT_ASSOC; EQ_MULT_LCANCEL; EXP_EQ_0]),4,8;
      qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN SUBST1_TAC),4,9;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NOT_LE; LT_EXISTS; LEFT_IMP_EXISTS_THM]),4,5;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [TAUT (parse_term "p /\\ ~q /\\ ~r ==> s <=> ~q ==> ~s ==> p ==> r")]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let INDEX_DECOMPOSITION_UNIQUE = Miz3_inline.prove
 (`!p e1 m1 e2 m2.
        p EXP e1 * m1 = p EXP e2 * m2 /\
        ~(p = 0) /\ ~(p divides m1) /\ ~(p divides m2)
        ==> e1 = e2`,
  ("@binding:Library/prime.ml:1460:4:INDEX_DECOMPOSITION_UNIQUE:0", {miz|!(p:num) (e1:num) (m1:num) (e2:num) (m2:num).
    (p:num) EXP (e1:num) * (m1:num) = (p:num) EXP (e2:num) * (m2:num) /\
    ~((p:num) = 0) /\
    ~(num_divides:num->num->bool) (p:num) (m1:num) /\
    ~(num_divides:num->num->bool) (p:num) (m2:num)
    ==> (e1:num) = (e2:num) [1]
proof
  !(m1:num) (p:num) (m2:num) (e1:num) (e2:num).
      ~(num_divides:num->num->bool) (p:num) (m2:num)
      ==> ~(num_divides:num->num->bool) (p:num) (m1:num)
      ==> ~((p:num) = 0)
      ==> (p:num) EXP (e1:num) * (m1:num) =
          (p:num) EXP (e2:num) * (m2:num)
      ==> (e1:num) = (e2:num) [2]
  proof
    let m1 p m2 e1 e2 be num;
    assume ~(num_divides:num->num->bool) (p:num) (m2:num) [3];
    assume ~(num_divides:num->num->bool) (p:num) (m1:num) [4];
    assume ~((p:num) = 0) [5];
    assume (p:num) EXP (e1:num) * (m1:num) =
           (p:num) EXP (e2:num) * (m2:num) [6];
    (e1:num) <= (e2:num) /\ (e2:num) <= (e1:num) [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [INDEX_DECOMPOSITION_LE]),6,5,4,3;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM LE_ANTISYM]),6,5,4,3,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let INDEX_UNIQUE = Miz3_inline.prove
 (`!p m n e.
        p EXP e * m = n /\ (p = 0 ==> e = 0) /\ ~(p divides m)
        ==> index p n = e`,
  ("@binding:Library/prime.ml:1468:4:INDEX_UNIQUE:0", {miz|!(p:num) (m:num) (n:num) (e:num).
    (p:num) EXP (e:num) * (m:num) = (n:num) /\
    ((p:num) = 0 ==> (e:num) = 0) /\
    ~(num_divides:num->num->bool) (p:num) (m:num)
    ==> (index:num->num->num) (p:num) (n:num) = (e:num) [1]
proof
  !(m:num) (p:num) (n:num) (e:num).
      ~(num_divides:num->num->bool) (p:num) (m:num)
      ==> ((p:num) = 0 ==> (e:num) = 0)
      ==> (p:num) EXP (e:num) * (m:num) = (n:num)
      ==> (index:num->num->num) (p:num) (n:num) = (e:num) [2]
  proof
    let m p n e be num;
    assume ~(num_divides:num->num->bool) (p:num) (m:num) [3];
    assume (p:num) = 0 ==> (e:num) = 0 [4];
    assume (p:num) EXP (e:num) * (m:num) = (n:num) [5];
    (p:num) = 1
    ==> ((p:num) = 0 ==> (e:num) = 0)
    ==> ~(num_divides:num->num->bool) (p:num) (m:num)
    ==> (((p:num) EXP (e:num) * (m:num) = 0 \/ (p:num) = 1
          ==> (e:num) = 0) /\
         (num_divides:num->num->bool) ((p:num) EXP (e:num))
         ((p:num) EXP (e:num) * (m:num))) /\
        ~(~((p:num) EXP (e:num) * (m:num) = 0 \/ (p:num) = 1) /\
          (num_divides:num->num->bool) ((p:num) EXP ((e:num) + 1))
          ((p:num) EXP (e:num) * (m:num))) [6]
    proof
      assume (p:num) = 1 [7];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [DIVIDES_1]),7;
    ~((p:num) = 1)
    ==> ((p:num) = 0 ==> (e:num) = 0)
    ==> ~(num_divides:num->num->bool) (p:num) (m:num)
    ==> (((p:num) EXP (e:num) * (m:num) = 0 \/ (p:num) = 1
          ==> (e:num) = 0) /\
         (num_divides:num->num->bool) ((p:num) EXP (e:num))
         ((p:num) EXP (e:num) * (m:num))) /\
        ~(~((p:num) EXP (e:num) * (m:num) = 0 \/ (p:num) = 1) /\
          (num_divides:num->num->bool) ((p:num) EXP ((e:num) + 1))
          ((p:num) EXP (e:num) * (m:num))) [8]
    proof
      assume ~((p:num) = 1) [9];
      (m:num) = 0
      ==> ((p:num) = 0 ==> (e:num) = 0)
      ==> ~(num_divides:num->num->bool) (p:num) (m:num)
      ==> (((p:num) EXP (e:num) * (m:num) = 0 ==> (e:num) = 0) /\
           (num_divides:num->num->bool) ((p:num) EXP (e:num))
           ((p:num) EXP (e:num) * (m:num))) /\
          ~(~((p:num) EXP (e:num) * (m:num) = 0) /\
            (num_divides:num->num->bool) ((p:num) EXP ((e:num) + 1))
            ((p:num) EXP (e:num) * (m:num))) [10]
      proof
        assume (m:num) = 0 [11];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [DIVIDES_0; MULT_EQ_0]),9,11;
      ~((m:num) = 0)
      ==> ((p:num) = 0 ==> (e:num) = 0)
      ==> ~(num_divides:num->num->bool) (p:num) (m:num)
      ==> (((p:num) EXP (e:num) * (m:num) = 0 ==> (e:num) = 0) /\
           (num_divides:num->num->bool) ((p:num) EXP (e:num))
           ((p:num) EXP (e:num) * (m:num))) /\
          ~(~((p:num) EXP (e:num) * (m:num) = 0) /\
            (num_divides:num->num->bool) ((p:num) EXP ((e:num) + 1))
            ((p:num) EXP (e:num) * (m:num))) [12]
      proof
        assume ~((m:num) = 0) [13];
        (p:num) = 0
        ==> ((p:num) = 0 ==> (e:num) = 0)
        ==> ~(num_divides:num->num->bool) (p:num) (m:num)
        ==> (((p:num) EXP (e:num) = 0 ==> (e:num) = 0) /\
             (num_divides:num->num->bool) ((p:num) EXP (e:num))
             ((p:num) EXP (e:num) * (m:num))) /\
            ~(~((p:num) EXP (e:num) = 0) /\
              (num_divides:num->num->bool) ((p:num) EXP ((e:num) + 1))
              ((p:num) EXP (e:num) * (m:num))) [14]
        proof
          assume (p:num) = 0 [15];
          (e:num) = 0
          ==> ((~((e:num) = 0) ==> (e:num) = 0) /\
               (num_divides:num->num->bool) (0 EXP (e:num))
               (0 EXP (e:num) * (m:num))) /\
              ~((e:num) = 0 /\
                (num_divides:num->num->bool) (0 EXP ((e:num) + 1))
                (0 EXP (e:num) * (m:num))) [16]
          proof
            assume (e:num) = 0 [17];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [EXP_ZERO; MULT_CLAUSES; ARITH; DIVIDES_1; DIVIDES_ZERO]),9,13,15,17;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [EXP_EQ_0; DIVIDES_ZERO]),9,13,15,16;
        ~((p:num) = 0)
        ==> ((p:num) = 0 ==> (e:num) = 0)
        ==> ~(num_divides:num->num->bool) (p:num) (m:num)
        ==> (((p:num) EXP (e:num) = 0 ==> (e:num) = 0) /\
             (num_divides:num->num->bool) ((p:num) EXP (e:num))
             ((p:num) EXP (e:num) * (m:num))) /\
            ~(~((p:num) EXP (e:num) = 0) /\
              (num_divides:num->num->bool) ((p:num) EXP ((e:num) + 1))
              ((p:num) EXP (e:num) * (m:num))) [18]
        proof
          assume ~((p:num) = 0) [19];
          ~(num_divides:num->num->bool) (p:num) (m:num)
          ==> (num_divides:num->num->bool) ((p:num) EXP (e:num))
              ((p:num) EXP (e:num) * (m:num)) /\
              ~(num_divides:num->num->bool) ((p:num) EXP ((e:num) + 1))
               ((p:num) EXP (e:num) * (m:num)) [20]
          proof
            assume ~(num_divides:num->num->bool) (p:num) (m:num) [21];
            ~(num_divides:num->num->bool)
             ((p:num) EXP (e:num) * (p:num) EXP 1)
             ((p:num) EXP (e:num) * (m:num)) [22]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [DIVIDES_LMUL2_EQ; EXP_EQ_0; EXP_1]),9,13,19,21;
            (num_divides:num->num->bool) ((p:num) EXP (e:num))
            ((p:num) EXP (e:num) * (m:num)) /\
            ~(num_divides:num->num->bool) ((p:num) EXP ((e:num) + 1))
             ((p:num) EXP (e:num) * (m:num)) [23]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [EXP_ADD; NUMBER_RULE (parse_term "p divides (p * q:num)")]),9,13,19,21,22;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [EXP_ZERO; MULT_CLAUSES; ARITH; DIVIDES_1; DIVIDES_ZERO]),9,13,19,21,23;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [EXP_EQ_0; DIVIDES_ZERO]),9,13,19,20;
        ((p:num) = 0 ==> (e:num) = 0)
        ==> ~(num_divides:num->num->bool) (p:num) (m:num)
        ==> (((p:num) EXP (e:num) = 0 ==> (e:num) = 0) /\
             (num_divides:num->num->bool) ((p:num) EXP (e:num))
             ((p:num) EXP (e:num) * (m:num))) /\
            ~(~((p:num) EXP (e:num) = 0) /\
              (num_divides:num->num->bool) ((p:num) EXP ((e:num) + 1))
              ((p:num) EXP (e:num) * (m:num))) [24]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "p = 0")),9,13,14,18;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [DIVIDES_0; MULT_EQ_0]),9,13,24;
      ((p:num) = 0 ==> (e:num) = 0)
      ==> ~(num_divides:num->num->bool) (p:num) (m:num)
      ==> (((p:num) EXP (e:num) * (m:num) = 0 ==> (e:num) = 0) /\
           (num_divides:num->num->bool) ((p:num) EXP (e:num))
           ((p:num) EXP (e:num) * (m:num))) /\
          ~(~((p:num) EXP (e:num) * (m:num) = 0) /\
            (num_divides:num->num->bool) ((p:num) EXP ((e:num) + 1))
            ((p:num) EXP (e:num) * (m:num))) [25]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "m = 0")),9,10,12;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [DIVIDES_1]),9,25;
    ((p:num) = 0 ==> (e:num) = 0)
    ==> ~(num_divides:num->num->bool) (p:num) (m:num)
    ==> (((p:num) EXP (e:num) * (m:num) = 0 \/ (p:num) = 1
          ==> (e:num) = 0) /\
         (num_divides:num->num->bool) ((p:num) EXP (e:num))
         ((p:num) EXP (e:num) * (m:num))) /\
        ~(~((p:num) EXP (e:num) * (m:num) = 0 \/ (p:num) = 1) /\
          (num_divides:num->num->bool) ((p:num) EXP ((e:num) + 1))
          ((p:num) EXP (e:num) * (m:num))) [26]
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "p = 1")),6,8;
    ~(num_divides:num->num->bool) (p:num) (m:num)
    ==> (((p:num) EXP (e:num) * (m:num) = 0 \/ (p:num) = 1
          ==> (e:num) = 0) /\
         (num_divides:num->num->bool) ((p:num) EXP (e:num))
         ((p:num) EXP (e:num) * (m:num))) /\
        ~(~((p:num) EXP (e:num) * (m:num) = 0 \/ (p:num) = 1) /\
          (num_divides:num->num->bool) ((p:num) EXP ((e:num) + 1))
          ((p:num) EXP (e:num) * (m:num))) [27]
      by MIZ3_HOL_BRANCHES [""] 1 (UNDISCH_TAC (parse_term "p = 0 ==> e = 0")),4,26;
    (((p:num) EXP (e:num) * (m:num) = 0 \/ (p:num) = 1 ==> (e:num) = 0) /\
     (num_divides:num->num->bool) ((p:num) EXP (e:num))
     ((p:num) EXP (e:num) * (m:num))) /\
    ~(~((p:num) EXP (e:num) * (m:num) = 0 \/ (p:num) = 1) /\
      (num_divides:num->num->bool) ((p:num) EXP ((e:num) + 1))
      ((p:num) EXP (e:num) * (m:num))) [28]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM MP_TAC),4,3,27;
    (((n:num) = 0 \/ (p:num) = 1 ==> (e:num) = 0) /\
     (num_divides:num->num->bool) ((p:num) EXP (e:num)) (n:num)) /\
    ~(~((n:num) = 0 \/ (p:num) = 1) /\
      (num_divides:num->num->bool) ((p:num) EXP ((e:num) + 1)) (n:num)) [29]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) SUBST1_TAC SYM)),5,4,3,28;
    (e:num) <= (index:num->num->num) (p:num) (n:num) /\
    ~((e:num) + 1 <= (index:num->num->num) (p:num) (n:num)) [30]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LE_INDEX; ARITH_RULE (parse_term "~(e + 1 = 0)")]),5,4,3,29;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "i = e <=> e <= i /\\ ~(e + 1 <= i)")]),5,4,3,30;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let INDEX_UNIQUE_EQ = Miz3_inline.prove
 (`!n p k. index p n = k <=>
           if p = 1 \/ n = 0 then k = 0
           else !j. p EXP j divides n <=> j <= k`,
  ("@binding:Library/prime.ml:1485:4:INDEX_UNIQUE_EQ:0", {miz|!(n:num) (p:num) (k:num).
    ((index:num->num->num) (p:num) (n:num) = (k:num)) =
    (if (p:num) = 1 \/ (n:num) = 0
     then (k:num) = 0
     else !(j:num).
              (num_divides:num->num->bool) ((p:num) EXP (j:num))
              (n:num) =
              ((j:num) <= (k:num))) [1]
proof
  !(p:num) (n:num) (k:num).
      ((index:num->num->num) (p:num) (n:num) = (k:num)) =
      (if (p:num) = 1 \/ (n:num) = 0
       then (k:num) = 0
       else !(j:num).
                (num_divides:num->num->bool) ((p:num) EXP (j:num))
                (n:num) =
                ((j:num) <= (k:num))) [2]
  proof
    let p n k be num;
    (p:num) = 1 \/ (n:num) = 0
    ==> ((index:num->num->num) (p:num) (n:num) = (k:num)) = (k:num) = 0 [3]
    proof
      assume (p:num) = 1 \/ (n:num) = 0 [4];
      ((if (p:num) <= 1 \/ (n:num) = 0
        then 0
        else (CARD:(num->bool)->num)
             {(j:num) | 1 <= (j:num) /\
                        (num_divides:num->num->bool)
                        ((p:num) EXP (j:num))
                        (n:num)}) =
       (k:num)) =
      (k:num) =
      0 [5] by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [LE_REFL]),4;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [index_def]),4,5;
    ~((p:num) = 1 \/ (n:num) = 0)
    ==> ((index:num->num->num) (p:num) (n:num) = (k:num)) =
        (!(j:num).
             (num_divides:num->num->bool) ((p:num) EXP (j:num)) (n:num) =
             ((j:num) <= (k:num))) [6]
    proof
      assume ~((p:num) = 1 \/ (n:num) = 0) [7];
      ~((p:num) = 1) /\ ~((n:num) = 0)
      ==> ((index:num->num->num) (p:num) (n:num) = (k:num)) =
          (!(j:num).
               (num_divides:num->num->bool) ((p:num) EXP (j:num))
               (n:num) =
               ((j:num) <= (k:num))) [8]
      proof
        assume ~((p:num) = 1) /\ ~((n:num) = 0) [9];
        ((index:num->num->num) (p:num) (n:num) = (k:num)) =
        (!(j:num).
             ((j:num) <= (index:num->num->num) (p:num) (n:num)) =
             ((j:num) <= (k:num))) [10]
          by MIZ3_HOL_CONTEXT [""] (MESON_TAC [LE_ANTISYM]),9;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [PRIMEPOW_DIVIDES_INDEX]),9,10;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [DE_MORGAN_THM])),7,8;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let INDEX_UNIQUE_ALT = Miz3_inline.prove
 (`!n p k. index p n = k <=>
           if p = 1 \/ n = 0 then k = 0
           else p EXP k divides n /\ ~(p EXP (k + 1) divides n)`,
  ("@binding:Library/prime.ml:1495:4:INDEX_UNIQUE_ALT:0", {miz|!(n:num) (p:num) (k:num).
    ((index:num->num->num) (p:num) (n:num) = (k:num)) =
    (if (p:num) = 1 \/ (n:num) = 0
     then (k:num) = 0
     else (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num) /\
          ~(num_divides:num->num->bool) ((p:num) EXP ((k:num) + 1))
           (n:num)) [1]
proof
  !(p:num) (k:num) (n:num).
      ((index:num->num->num) (p:num) (n:num) = (k:num)) =
      (if (p:num) = 1 \/ (n:num) = 0
       then (k:num) = 0
       else (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num) /\
            ~(num_divides:num->num->bool) ((p:num) EXP ((k:num) + 1))
             (n:num)) [2]
  proof
    let p k n be num;
    (p:num) = 1 \/ (n:num) = 0
    ==> ((k:num) = 0) =
        (if (T:bool)
         then (k:num) = 0
         else (num_divides:num->num->bool) ((p:num) EXP (k:num))
              (n:num) /\
              ~(num_divides:num->num->bool) ((p:num) EXP ((k:num) + 1))
               (n:num)) [3]
    proof
      assume (p:num) = 1 \/ (n:num) = 0 [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),4;
    ~((p:num) = 1 \/ (n:num) = 0)
    ==> (!(j:num).
             (num_divides:num->num->bool) ((p:num) EXP (j:num)) (n:num) =
             ((j:num) <= (k:num))) =
        (if (F:bool)
         then (k:num) = 0
         else (num_divides:num->num->bool) ((p:num) EXP (k:num))
              (n:num) /\
              ~(num_divides:num->num->bool) ((p:num) EXP ((k:num) + 1))
               (n:num)) [5]
    proof
      assume ~((p:num) = 1 \/ (n:num) = 0) [6];
      (!(j:num).
           (num_divides:num->num->bool) ((p:num) EXP (j:num)) (n:num) =
           ((j:num) <= (k:num)))
      ==> (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num) /\
          ~(num_divides:num->num->bool) ((p:num) EXP ((k:num) + 1))
           (n:num) [7]
      proof
        assume !(j:num).
                   (num_divides:num->num->bool) ((p:num) EXP (j:num))
                   (n:num) =
                   ((j:num) <= (k:num)) [8];
        (k:num) <= (k:num) /\ ~((k:num) + 1 <= (k:num)) [9]
          by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),6,8;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),6,8,9;
      ~(num_divides:num->num->bool) ((p:num) EXP ((k:num) + 1)) (n:num)
      ==> (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num)
      ==> (!(j:num).
               (num_divides:num->num->bool) ((p:num) EXP (j:num))
               (n:num) =
               ((j:num) <= (k:num))) [10]
      proof
        assume ~(num_divides:num->num->bool)
                ((p:num) EXP ((k:num) + 1))
                (n:num) [11];
        assume (num_divides:num->num->bool) ((p:num) EXP (k:num))
               (n:num) [12];
        !(j:num).
            (num_divides:num->num->bool) ((p:num) EXP (j:num)) (n:num) =
            ((j:num) <= (k:num)) [13]
        proof
          let j be num;
          (num_divides:num->num->bool) ((p:num) EXP (j:num)) (n:num)
          ==> (j:num) <= (k:num) [14]
          proof
            assume (num_divides:num->num->bool) ((p:num) EXP (j:num))
                   (n:num) [15];
            (k:num) + 1 <= (j:num)
            ==> (num_divides:num->num->bool)
                ((p:num) EXP ((k:num) + 1))
                (n:num) [16]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [DIVIDES_EXP_LE_IMP; DIVIDES_TRANS]),6,12,15;
            (k:num) < (j:num)
            ==> (num_divides:num->num->bool)
                ((p:num) EXP ((k:num) + 1))
                (n:num) [17]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "k < j <=> k + 1 <= j")]),6,12,15,16;
            ~(num_divides:num->num->bool) ((p:num) EXP ((k:num) + 1))
             (n:num)
            ==> (j:num) <= (k:num) [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM NOT_LT; CONTRAPOS_THM]),6,12,15,17;
            (j:num) <= (k:num) [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(p EXP (k + 1) divides n)")),6,12,11,15,18;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ALL_TAC),6,12,11,15,19;
          (j:num) <= (k:num)
          ==> (num_divides:num->num->bool) ((p:num) EXP (j:num))
              (n:num) [20]
          proof
            assume (j:num) <= (k:num) [21];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [DIVIDES_EXP_LE_IMP; DIVIDES_TRANS]),6,12,11,21;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (EQ_TAC),6,12,11,14,20;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),6,12,11,13;
      (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num) /\
      ~(num_divides:num->num->bool) ((p:num) EXP ((k:num) + 1)) (n:num)
      ==> (!(j:num).
               (num_divides:num->num->bool) ((p:num) EXP (j:num))
               (n:num) =
               ((j:num) <= (k:num))) [22]
        by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),6,10;
      (!(j:num).
           (num_divides:num->num->bool) ((p:num) EXP (j:num)) (n:num) =
           ((j:num) <= (k:num))) =
      ((num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num) /\
       ~(num_divides:num->num->bool) ((p:num) EXP ((k:num) + 1))
        (n:num)) [23] by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),6,7,22;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),6,23;
    (if (p:num) = 1 \/ (n:num) = 0
     then (k:num) = 0
     else !(j:num).
              (num_divides:num->num->bool) ((p:num) EXP (j:num))
              (n:num) =
              ((j:num) <= (k:num))) =
    (if (p:num) = 1 \/ (n:num) = 0
     then (k:num) = 0
     else (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num) /\
          ~(num_divides:num->num->bool) ((p:num) EXP ((k:num) + 1))
           (n:num)) [24] by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INDEX_UNIQUE_EQ]),24;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let INDEX_ADD_MIN = Miz3_inline.prove
 (`!p m n. MIN (index p m) (index p n) <= index p (m + n)`,
  ("@binding:Library/prime.ml:1509:4:INDEX_ADD_MIN:0", {miz|!(p:num) (m:num) (n:num).
    (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
    ((index:num->num->num) (p:num) (n:num)) <=
    (index:num->num->num) (p:num) ((m:num) + (n:num)) [1]
proof
  let p m n be num;
  (p:num) = 1
  ==> (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
      ((index:num->num->num) (p:num) (n:num)) <=
      (index:num->num->num) (p:num) ((m:num) + (n:num)) [2]
  proof
    assume (p:num) = 1 [3];
    (MIN:num->num->num)
    (if 1 <= 1 \/ (m:num) = 0
     then 0
     else (CARD:(num->bool)->num)
          {(j:num) | 1 <= (j:num) /\
                     (num_divides:num->num->bool) (1 EXP (j:num))
                     (m:num)})
    (if 1 <= 1 \/ (n:num) = 0
     then 0
     else (CARD:(num->bool)->num)
          {(j:num) | 1 <= (j:num) /\
                     (num_divides:num->num->bool) (1 EXP (j:num))
                     (n:num)}) <=
    (if 1 <= 1 \/ (m:num) + (n:num) = 0
     then 0
     else (CARD:(num->bool)->num)
          {(j:num) | 1 <= (j:num) /\
                     (num_divides:num->num->bool) (1 EXP (j:num))
                     ((m:num) + (n:num))}) [4]
      by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [index_def]),3,4;
  ~((p:num) = 1)
  ==> (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
      ((index:num->num->num) (p:num) (n:num)) <=
      (index:num->num->num) (p:num) ((m:num) + (n:num)) [5]
  proof
    assume ~((p:num) = 1) [6];
    (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
    ((index:num->num->num) (p:num) (n:num)) <=
    (index:num->num->num) (p:num) (m:num) [7]
      by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),6;
    (num_divides:num->num->bool)
    ((p:num) EXP
     (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
     ((index:num->num->num) (p:num) (n:num)))
    ((p:num) EXP (index:num->num->num) (p:num) (m:num)) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC DIVIDES_EXP_LE_IMP),6,7;
    (num_divides:num->num->bool)
    ((p:num) EXP
     (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
     ((index:num->num->num) (p:num) (n:num)))
    ((p:num) EXP (index:num->num->num) (p:num) (m:num)) /\
    (num_divides:num->num->bool)
    ((p:num) EXP (index:num->num->num) (p:num) (m:num))
    (m:num) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXP_INDEX_DIVIDES]),6,8;
    ?(b:num).
        (num_divides:num->num->bool)
        ((p:num) EXP
         (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
         ((index:num->num->num) (p:num) (n:num)))
        (b:num) /\
        (num_divides:num->num->bool) (b:num) (m:num) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "p EXP (index p m)")),6,9;
    (num_divides:num->num->bool)
    ((p:num) EXP
     (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
     ((index:num->num->num) (p:num) (n:num)))
    (m:num) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC DIVIDES_TRANS),6,10;
    (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
    ((index:num->num->num) (p:num) (n:num)) <=
    (index:num->num->num) (p:num) (n:num) [12]
      by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),6;
    (num_divides:num->num->bool)
    ((p:num) EXP
     (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
     ((index:num->num->num) (p:num) (n:num)))
    ((p:num) EXP (index:num->num->num) (p:num) (n:num)) [13]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC DIVIDES_EXP_LE_IMP),6,12;
    (num_divides:num->num->bool)
    ((p:num) EXP
     (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
     ((index:num->num->num) (p:num) (n:num)))
    ((p:num) EXP (index:num->num->num) (p:num) (n:num)) /\
    (num_divides:num->num->bool)
    ((p:num) EXP (index:num->num->num) (p:num) (n:num))
    (n:num) [14]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXP_INDEX_DIVIDES]),6,13;
    ?(b:num).
        (num_divides:num->num->bool)
        ((p:num) EXP
         (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
         ((index:num->num->num) (p:num) (n:num)))
        (b:num) /\
        (num_divides:num->num->bool) (b:num) (n:num) [15]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "p EXP (index p n)")),6,14;
    (num_divides:num->num->bool)
    ((p:num) EXP
     (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
     ((index:num->num->num) (p:num) (n:num)))
    (n:num) [16]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC DIVIDES_TRANS),6,15;
    (num_divides:num->num->bool)
    ((p:num) EXP
     (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
     ((index:num->num->num) (p:num) (n:num)))
    (m:num) /\
    (num_divides:num->num->bool)
    ((p:num) EXP
     (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
     ((index:num->num->num) (p:num) (n:num)))
    (n:num) [17] by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),6,11,16;
    (num_divides:num->num->bool)
    ((p:num) EXP
     (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
     ((index:num->num->num) (p:num) (n:num)))
    ((m:num) + (n:num)) [18]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC DIVIDES_ADD),6,17;
    ((m:num) + (n:num) = 0 \/ (p:num) = 1
     ==> (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
         ((index:num->num->num) (p:num) (n:num)) =
         0) /\
    (num_divides:num->num->bool)
    ((p:num) EXP
     (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
     ((index:num->num->num) (p:num) (n:num)))
    ((m:num) + (n:num)) [19] by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC
  [ADD_EQ_0;
  INDEX_EQ_0;
  ARITH_RULE (parse_term "MIN a b = 0 <=> a = 0 \\/ b = 0")]),6,18;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LE_INDEX]),6,19;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "p = 1")),2,5;
|miz}));;

let INDEX_SUB_MIN = Miz3_inline.prove
 (`!p m n. n < m ==> MIN (index p m) (index p n) <= index p (m - n)`,
  ("@binding:Library/prime.ml:1520:4:INDEX_SUB_MIN:0", {miz|!(p:num) (m:num) (n:num).
    (n:num) < (m:num)
    ==> (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
        ((index:num->num->num) (p:num) (n:num)) <=
        (index:num->num->num) (p:num) ((m:num) - (n:num)) [1]
proof
  let p m n be num;
  assume (n:num) < (m:num) [2];
  (p:num) = 1
  ==> (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
      ((index:num->num->num) (p:num) (n:num)) <=
      (index:num->num->num) (p:num) ((m:num) - (n:num)) [3]
  proof
    assume (p:num) = 1 [4];
    (MIN:num->num->num)
    (if 1 <= 1 \/ (m:num) = 0
     then 0
     else (CARD:(num->bool)->num)
          {(j:num) | 1 <= (j:num) /\
                     (num_divides:num->num->bool) (1 EXP (j:num))
                     (m:num)})
    (if 1 <= 1 \/ (n:num) = 0
     then 0
     else (CARD:(num->bool)->num)
          {(j:num) | 1 <= (j:num) /\
                     (num_divides:num->num->bool) (1 EXP (j:num))
                     (n:num)}) <=
    (if 1 <= 1 \/ (m:num) - (n:num) = 0
     then 0
     else (CARD:(num->bool)->num)
          {(j:num) | 1 <= (j:num) /\
                     (num_divides:num->num->bool) (1 EXP (j:num))
                     ((m:num) - (n:num))}) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),2,4;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [index_def]),2,4,5;
  ~((p:num) = 1)
  ==> (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
      ((index:num->num->num) (p:num) (n:num)) <=
      (index:num->num->num) (p:num) ((m:num) - (n:num)) [6]
  proof
    assume ~((p:num) = 1) [7];
    (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
    ((index:num->num->num) (p:num) (n:num)) <=
    (index:num->num->num) (p:num) (n:num) [8]
      by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),2,7;
    (num_divides:num->num->bool)
    ((p:num) EXP
     (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
     ((index:num->num->num) (p:num) (n:num)))
    ((p:num) EXP (index:num->num->num) (p:num) (n:num)) [9]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC DIVIDES_EXP_LE_IMP),2,7,8;
    (num_divides:num->num->bool)
    ((p:num) EXP
     (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
     ((index:num->num->num) (p:num) (n:num)))
    ((p:num) EXP (index:num->num->num) (p:num) (n:num)) /\
    (num_divides:num->num->bool)
    ((p:num) EXP (index:num->num->num) (p:num) (n:num))
    (n:num) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXP_INDEX_DIVIDES]),2,7,9;
    ?(b:num).
        (num_divides:num->num->bool)
        ((p:num) EXP
         (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
         ((index:num->num->num) (p:num) (n:num)))
        (b:num) /\
        (num_divides:num->num->bool) (b:num) (n:num) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "p EXP (index p n)")),2,7,10;
    (num_divides:num->num->bool)
    ((p:num) EXP
     (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
     ((index:num->num->num) (p:num) (n:num)))
    (n:num) [12]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC DIVIDES_TRANS),2,7,11;
    (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
    ((index:num->num->num) (p:num) (n:num)) <=
    (index:num->num->num) (p:num) (m:num) [13]
      by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),2,7;
    (num_divides:num->num->bool)
    ((p:num) EXP
     (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
     ((index:num->num->num) (p:num) (n:num)))
    ((p:num) EXP (index:num->num->num) (p:num) (m:num)) [14]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC DIVIDES_EXP_LE_IMP),2,7,13;
    (num_divides:num->num->bool)
    ((p:num) EXP
     (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
     ((index:num->num->num) (p:num) (n:num)))
    ((p:num) EXP (index:num->num->num) (p:num) (m:num)) /\
    (num_divides:num->num->bool)
    ((p:num) EXP (index:num->num->num) (p:num) (m:num))
    (m:num) [15]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXP_INDEX_DIVIDES]),2,7,14;
    ?(b:num).
        (num_divides:num->num->bool)
        ((p:num) EXP
         (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
         ((index:num->num->num) (p:num) (n:num)))
        (b:num) /\
        (num_divides:num->num->bool) (b:num) (m:num) [16]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "p EXP (index p m)")),2,7,15;
    (num_divides:num->num->bool)
    ((p:num) EXP
     (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
     ((index:num->num->num) (p:num) (n:num)))
    (m:num) [17]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC DIVIDES_TRANS),2,7,16;
    (num_divides:num->num->bool)
    ((p:num) EXP
     (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
     ((index:num->num->num) (p:num) (n:num)))
    (n:num) /\
    (num_divides:num->num->bool)
    ((p:num) EXP
     (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
     ((index:num->num->num) (p:num) (n:num)))
    (m:num) [18] by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),2,7,12,17;
    (num_divides:num->num->bool)
    ((p:num) EXP
     (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
     ((index:num->num->num) (p:num) (n:num)))
    (n:num) /\
    (num_divides:num->num->bool)
    ((p:num) EXP
     (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
     ((index:num->num->num) (p:num) (n:num)))
    ((m:num) - (n:num) + (n:num)) [19]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [SUB_ADD; LT_IMP_LE]),2,7,18;
    ?(b:num).
        (num_divides:num->num->bool)
        ((p:num) EXP
         (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
         ((index:num->num->num) (p:num) (n:num)))
        (b:num) /\
        (num_divides:num->num->bool)
        ((p:num) EXP
         (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
         ((index:num->num->num) (p:num) (n:num)))
        ((m:num) - (n:num) + (b:num)) [20]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "n:num")),2,7,19;
    (num_divides:num->num->bool)
    ((p:num) EXP
     (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
     ((index:num->num->num) (p:num) (n:num)))
    ((m:num) - (n:num)) [21]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC DIVIDES_ADD_REVL),2,7,20;
    ((m:num) - (n:num) = 0 \/ (p:num) = 1
     ==> (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
         ((index:num->num->num) (p:num) (n:num)) =
         0) /\
    (num_divides:num->num->bool)
    ((p:num) EXP
     (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
     ((index:num->num->num) (p:num) (n:num)))
    ((m:num) - (n:num)) [22]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [SUB_EQ_0; GSYM NOT_LT]),2,7,21;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LE_INDEX]),2,7,22;
qed
  by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "p = 1")),2,3,6;
|miz}));;

let INDEX_ADD = Miz3_inline.prove
 (`!p n m.
        ~(n = 0) /\ (~(m = 0) ==> index p n < index p m)
        ==> index p (m + n) = index p n`,
  ("@binding:Library/prime.ml:1532:4:INDEX_ADD:0", {miz|!(p:num) (n:num) (m:num).
    ~((n:num) = 0) /\
    (~((m:num) = 0)
     ==> (index:num->num->num) (p:num) (n:num) <
         (index:num->num->num) (p:num) (m:num))
    ==> (index:num->num->num) (p:num) ((m:num) + (n:num)) =
        (index:num->num->num) (p:num) (n:num) [1]
proof
  !(m:num) (p:num) (n:num).
      ~((n:num) = 0) /\
      (~((m:num) = 0)
       ==> (index:num->num->num) (p:num) (n:num) <
           (index:num->num->num) (p:num) (m:num))
      ==> (index:num->num->num) (p:num) ((m:num) + (n:num)) =
          (index:num->num->num) (p:num) (n:num) [2]
  proof
    let m p n be num;
    (m:num) = 0
    ==> ~((n:num) = 0) /\
        (~((m:num) = 0)
         ==> (index:num->num->num) (p:num) (n:num) <
             (index:num->num->num) (p:num) (m:num))
    ==> (index:num->num->num) (p:num) ((m:num) + (n:num)) =
        (index:num->num->num) (p:num) (n:num) [3]
    proof
      assume (m:num) = 0 [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ADD_CLAUSES]),4;
    ~((m:num) = 0)
    ==> ~((n:num) = 0) /\
        (~((m:num) = 0)
         ==> (index:num->num->num) (p:num) (n:num) <
             (index:num->num->num) (p:num) (m:num))
    ==> (index:num->num->num) (p:num) ((m:num) + (n:num)) =
        (index:num->num->num) (p:num) (n:num) [5]
    proof
      assume ~((m:num) = 0) [6];
      (p:num) = 1
      ==> ~((n:num) = 0) /\
          (index:num->num->num) (p:num) (n:num) <
          (index:num->num->num) (p:num) (m:num)
      ==> (index:num->num->num) (p:num) ((m:num) + (n:num)) =
          (index:num->num->num) (p:num) (n:num) [7]
      proof
        assume (p:num) = 1 [8];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [INDEX_EQ_0; LT_REFL]),6,8;
      ~((p:num) = 1)
      ==> ~((n:num) = 0) /\
          (index:num->num->num) (p:num) (n:num) <
          (index:num->num->num) (p:num) (m:num)
      ==> (index:num->num->num) (p:num) ((m:num) + (n:num)) =
          (index:num->num->num) (p:num) (n:num) [9]
      proof
        assume ~((p:num) = 1) [10];
        (index:num->num->num) (p:num) (n:num) <
        (index:num->num->num) (p:num) (m:num)
        ==> ~((n:num) = 0)
        ==> (index:num->num->num) (p:num) ((m:num) + (n:num)) =
            (index:num->num->num) (p:num) (n:num) [11]
        proof
          assume (index:num->num->num) (p:num) (n:num) <
                 (index:num->num->num) (p:num) (m:num) [12];
          assume ~((n:num) = 0) [13];
          (index:num->num->num) (p:num) (n:num) <=
          (index:num->num->num) (p:num) (m:num) /\
          (index:num->num->num) (p:num) (n:num) <=
          (index:num->num->num) (p:num) (n:num) [14]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_ARITH_TAC),6,10,13,12;
          (num_divides:num->num->bool)
          ((p:num) EXP (index:num->num->num) (p:num) (n:num))
          (m:num) /\
          (num_divides:num->num->bool)
          ((p:num) EXP (index:num->num->num) (p:num) (n:num))
          (n:num) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [PRIMEPOW_DIVIDES_INDEX]),6,10,13,12,14;
          (num_divides:num->num->bool)
          ((p:num) EXP (index:num->num->num) (p:num) (n:num))
          ((m:num) + (n:num)) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_ADD),6,10,13,12,15;
          (index:num->num->num) (p:num) (n:num) + 1 <=
          (index:num->num->num) (p:num) (m:num) /\
          ~((index:num->num->num) (p:num) (n:num) + 1 <=
            (index:num->num->num) (p:num) (n:num)) [17]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_ARITH_TAC),6,10,13,12;
          (num_divides:num->num->bool)
          ((p:num) EXP ((index:num->num->num) (p:num) (n:num) + 1))
          (m:num) /\
          ~(num_divides:num->num->bool)
           ((p:num) EXP ((index:num->num->num) (p:num) (n:num) + 1))
           (n:num) [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [PRIMEPOW_DIVIDES_INDEX]),6,10,13,12,17;
          ~(num_divides:num->num->bool)
           ((p:num) EXP ((index:num->num->num) (p:num) (n:num) + 1))
           ((m:num) + (n:num)) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (MESON [DIVIDES_ADD_REVR]
     (parse_term
        "(p:num) divides m /\\ ~(p divides n) ==> ~(p divides m + n)"))),6,10,13,12,18;
          (num_divides:num->num->bool)
          ((p:num) EXP (index:num->num->num) (p:num) (n:num))
          ((m:num) + (n:num)) /\
          ~(num_divides:num->num->bool)
           ((p:num) EXP ((index:num->num->num) (p:num) (n:num) + 1))
           ((m:num) + (n:num)) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),6,10,13,12,16,19;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [INDEX_UNIQUE_ALT; ADD_EQ_0]),6,10,13,12,20;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT STRIP_TAC),6,10,11;
      ~((n:num) = 0) /\
      (index:num->num->num) (p:num) (n:num) <
      (index:num->num->num) (p:num) (m:num)
      ==> (index:num->num->num) (p:num) ((m:num) + (n:num)) =
          (index:num->num->num) (p:num) (n:num) [21]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "p = 1")),6,7,9;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ADD_CLAUSES]),6,21;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "m = 0")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let INDEX_MULT_BASE = Miz3_inline.prove
 (`(!p n. index p (p * n) = if p <= 1 \/ n = 0 then 0 else index p n + 1) /\
   (!p n. index p (n * p) = if p <= 1 \/ n = 0 then 0 else index p n + 1)`,
  ("@binding:Library/prime.ml:1546:4:INDEX_MULT_BASE:0", {miz|(!(p:num) (n:num).
     (index:num->num->num) (p:num) ((p:num) * (n:num)) =
     (if (p:num) <= 1 \/ (n:num) = 0
      then 0
      else (index:num->num->num) (p:num) (n:num) + 1)) /\
(!(p:num) (n:num).
     (index:num->num->num) (p:num) ((n:num) * (p:num)) =
     (if (p:num) <= 1 \/ (n:num) = 0
      then 0
      else (index:num->num->num) (p:num) (n:num) + 1)) [1]
proof
  (!(p:num) (n:num).
       (index:num->num->num) (p:num) ((p:num) * (n:num)) =
       (if (p:num) <= 1 \/ (n:num) = 0
        then 0
        else (index:num->num->num) (p:num) (n:num) + 1))
  ==> (!(p:num) (n:num).
           (index:num->num->num) (p:num) ((n:num) * (p:num)) =
           (if (p:num) <= 1 \/ (n:num) = 0
            then 0
            else (index:num->num->num) (p:num) (n:num) + 1)) [2]
    by MESON_TAC [MULT_SYM];
  !(p:num) (n:num).
      (index:num->num->num) (p:num) ((p:num) * (n:num)) =
      (if (p:num) <= 1 \/ (n:num) = 0
       then 0
       else (index:num->num->num) (p:num) (n:num) + 1) [3]
  proof
    let p n be num;
    (p:num) <= 1 \/ (n:num) = 0
    ==> (index:num->num->num) (p:num) ((p:num) * (n:num)) = 0 [4]
    proof
      assume (p:num) <= 1 \/ (n:num) = 0 [5];
      (if (p:num) <= 1 \/ (p:num) * (n:num) = 0
       then 0
       else (CARD:(num->bool)->num)
            {(j:num) | 1 <= (j:num) /\
                       (num_divides:num->num->bool)
                       ((p:num) EXP (j:num))
                       ((p:num) * (n:num))}) =
      0 [6] by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [MULT_EQ_0]),5;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [index_def]),5,6;
    ~((p:num) <= 1 \/ (n:num) = 0)
    ==> (index:num->num->num) (p:num) ((p:num) * (n:num)) =
        (index:num->num->num) (p:num) (n:num) + 1 [7]
    proof
      assume ~((p:num) <= 1 \/ (n:num) = 0) [8];
      ~((p:num) <= 1) /\ ~((n:num) = 0)
      ==> (index:num->num->num) (p:num) ((p:num) * (n:num)) =
          (index:num->num->num) (p:num) (n:num) + 1 [9]
      proof
        assume ~((p:num) <= 1) /\ ~((n:num) = 0) [10];
        (p:num) = 0
        ==> ~((p:num) <= 1) /\ ~((n:num) = 0)
        ==> (index:num->num->num) (p:num) ((p:num) * (n:num)) =
            (index:num->num->num) (p:num) (n:num) + 1 [11]
        proof
          assume (p:num) = 0 [12];
        qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [LE_0]),12;
        ~((p:num) = 0)
        ==> ~((p:num) <= 1) /\ ~((n:num) = 0)
        ==> (index:num->num->num) (p:num) ((p:num) * (n:num)) =
            (index:num->num->num) (p:num) (n:num) + 1 [13]
        proof
          assume ~((p:num) = 0) [14];
          ~((n:num) = 0)
          ==> ~((p:num) <= 1)
          ==> (index:num->num->num) (p:num) ((p:num) * (n:num)) =
              (index:num->num->num) (p:num) (n:num) + 1 [15]
          proof
            assume ~((n:num) = 0) [16];
            assume ~((p:num) <= 1) [17];
            ?(m:num).
                (p:num) *
                (p:num) EXP (index:num->num->num) (p:num) (n:num) *
                (m:num) =
                (p:num) * (n:num) /\
                ~(num_divides:num->num->bool) (p:num) (m:num) [18]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [INDEX_DECOMPOSITION; LE_REFL]),14,17,16;
            ?(m:num).
                ((p:num) EXP 1 *
                 (p:num) EXP (index:num->num->num) (p:num) (n:num)) *
                (m:num) =
                (p:num) * (n:num) /\
                ~(num_divides:num->num->bool) (p:num) (m:num) [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [EXP_1; GSYM MULT_ASSOC]),14,17,16,18;
            ?(m:num).
                (p:num) EXP ((index:num->num->num) (p:num) (n:num) + 1) *
                (m:num) =
                (p:num) * (n:num) /\
                ~(num_divides:num->num->bool) (p:num) (m:num) [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [ONCE_REWRITE_RULE [ADD_SYM] EXP_ADD]),14,17,16,19;
            ?(m:num).
                (p:num) EXP ((index:num->num->num) (p:num) (n:num) + 1) *
                (m:num) =
                (p:num) * (n:num) /\
                ((p:num) = 0
                 ==> (index:num->num->num) (p:num) (n:num) + 1 = 0) /\
                ~(num_divides:num->num->bool) (p:num) (m:num) [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),14,17,16,20;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC INDEX_UNIQUE),14,17,16,21;
          ~((p:num) <= 1) /\ ~((n:num) = 0)
          ==> (index:num->num->num) (p:num) ((p:num) * (n:num)) =
              (index:num->num->num) (p:num) (n:num) + 1 [22]
            by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),14,15;
        qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LE_0]),14,22;
        ~((p:num) <= 1) /\ ~((n:num) = 0)
        ==> (index:num->num->num) (p:num) ((p:num) * (n:num)) =
            (index:num->num->num) (p:num) (n:num) + 1 [23]
          by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "p = 0")),11,13;
      qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),10,23;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [DE_MORGAN_THM])),8,9;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),4,7;
  ((!(p:num) (n:num).
        (index:num->num->num) (p:num) ((p:num) * (n:num)) =
        (if (p:num) <= 1 \/ (n:num) = 0
         then 0
         else (index:num->num->num) (p:num) (n:num) + 1))
   ==> (!(p:num) (n:num).
            (index:num->num->num) (p:num) ((n:num) * (p:num)) =
            (if (p:num) <= 1 \/ (n:num) = 0
             then 0
             else (index:num->num->num) (p:num) (n:num) + 1))) /\
  (!(p:num) (n:num).
       (index:num->num->num) (p:num) ((p:num) * (n:num)) =
       (if (p:num) <= 1 \/ (n:num) = 0
        then 0
        else (index:num->num->num) (p:num) (n:num) + 1)) [24]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (TAUT (parse_term "(p ==> q) /\\ p ==> p /\\ q"))),24;
|miz}));;

let INDEX_MULT_EXP = Miz3_inline.prove
 (`(!p n k. index p (p EXP k * n) =
            if p <= 1 \/ n = 0 then 0 else k + index p n) /\
   (!p n k. index p (n * p EXP k) =
            if n = 0 \/ p <= 1 then 0 else index p n + k)`,
  ("@binding:Library/prime.ml:1560:4:INDEX_MULT_EXP:0", {miz|(!(p:num) (n:num) (k:num).
     (index:num->num->num) (p:num) ((p:num) EXP (k:num) * (n:num)) =
     (if (p:num) <= 1 \/ (n:num) = 0
      then 0
      else (k:num) + (index:num->num->num) (p:num) (n:num))) /\
(!(p:num) (n:num) (k:num).
     (index:num->num->num) (p:num) ((n:num) * (p:num) EXP (k:num)) =
     (if (n:num) = 0 \/ (p:num) <= 1
      then 0
      else (index:num->num->num) (p:num) (n:num) + (k:num))) [1]
proof
  (!(p:num) (n:num) (k:num).
       (index:num->num->num) (p:num) ((p:num) EXP (k:num) * (n:num)) =
       (if (p:num) <= 1 \/ (n:num) = 0
        then 0
        else (k:num) + (index:num->num->num) (p:num) (n:num)))
  ==> (!(p:num) (n:num) (k:num).
           (index:num->num->num) (p:num)
           ((n:num) * (p:num) EXP (k:num)) =
           (if (n:num) = 0 \/ (p:num) <= 1
            then 0
            else (index:num->num->num) (p:num) (n:num) + (k:num))) [2]
    by REWRITE_TAC [MULT_SYM; ADD_SYM; DISJ_SYM];
  !(p:num) (n:num) (k:num).
      (index:num->num->num) (p:num) ((p:num) EXP (k:num) * (n:num)) =
      (if (p:num) <= 1 \/ (n:num) = 0
       then 0
       else (k:num) + (index:num->num->num) (p:num) (n:num)) [3]
  proof
    let p be num;
    !(n:num) (k:num).
        (index:num->num->num) (p:num) ((p:num) EXP (k:num) * (n:num)) =
        (if (p:num) <= 1 \/ (n:num) = 0
         then 0
         else (k:num) + (index:num->num->num) (p:num) (n:num)) [4]
    proof
      let n be num;
      (p:num) = 0
      ==> (!(k:num).
               (index:num->num->num) (p:num)
               ((p:num) EXP (k:num) * (n:num)) =
               (if (p:num) <= 1 \/ (n:num) = 0
                then 0
                else (k:num) + (index:num->num->num) (p:num) (n:num))) [5]
      proof
        assume (p:num) = 0 [6];
      qed
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [index_def; ARITH]),6;
      ~((p:num) = 0)
      ==> (!(k:num).
               (index:num->num->num) (p:num)
               ((p:num) EXP (k:num) * (n:num)) =
               (if (p:num) <= 1 \/ (n:num) = 0
                then 0
                else (k:num) + (index:num->num->num) (p:num) (n:num))) [7]
      proof
        assume ~((p:num) = 0) [8];
        (p:num) <= 1
        ==> (!(k:num).
                 (index:num->num->num) (p:num)
                 ((p:num) EXP (k:num) * (n:num)) =
                 (if (p:num) <= 1 \/ (n:num) = 0
                  then 0
                  else (k:num) + (index:num->num->num) (p:num) (n:num))) [9]
        proof
          assume (p:num) <= 1 [10];
        qed
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [index_def]),8,10;
        ~((p:num) <= 1)
        ==> (!(k:num).
                 (index:num->num->num) (p:num)
                 ((p:num) EXP (k:num) * (n:num)) =
                 (if (p:num) <= 1 \/ (n:num) = 0
                  then 0
                  else (k:num) + (index:num->num->num) (p:num) (n:num))) [11]
        proof
          assume ~((p:num) <= 1) [12];
          (n:num) = 0
          ==> (!(k:num).
                   (index:num->num->num) (p:num)
                   ((p:num) EXP (k:num) * (n:num)) =
                   (if (p:num) <= 1 \/ (n:num) = 0
                    then 0
                    else (k:num) +
                         (index:num->num->num) (p:num) (n:num))) [13]
          proof
            assume (n:num) = 0 [14];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [index_def; MULT_CLAUSES]),8,12,14;
          ~((n:num) = 0)
          ==> (!(k:num).
                   (index:num->num->num) (p:num)
                   ((p:num) EXP (k:num) * (n:num)) =
                   (if (p:num) <= 1 \/ (n:num) = 0
                    then 0
                    else (k:num) +
                         (index:num->num->num) (p:num) (n:num))) [15]
          proof
            assume ~((n:num) = 0) [16];
            (index:num->num->num) (p:num) (n:num) =
            0 + (index:num->num->num) (p:num) (n:num) [17]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [INDEX_MULT_BASE; ADD1; ADD_CLAUSES]),8,12,16;
            (index:num->num->num) (p:num) ((p:num) EXP 0 * (n:num)) =
            0 + (index:num->num->num) (p:num) (n:num) [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EXP; MULT_CLAUSES; GSYM MULT_ASSOC]),8,12,16,17;
            !(k:num).
                (index:num->num->num) (p:num)
                ((p:num) EXP (k:num) * (n:num)) =
                (k:num) + (index:num->num->num) (p:num) (n:num)
                ==> (index:num->num->num) (p:num)
                    ((p:num) EXP (SUC:num->num) (k:num) * (n:num)) =
                    (SUC:num->num) (k:num) +
                    (index:num->num->num) (p:num) (n:num) [19]
            proof
              let k be num;
              assume (index:num->num->num) (p:num)
                     ((p:num) EXP (k:num) * (n:num)) =
                     (k:num) + (index:num->num->num) (p:num) (n:num) [20];
              (if (p:num) EXP (k:num) * (n:num) = 0
               then 0
               else ((k:num) + (index:num->num->num) (p:num) (n:num)) +
                    1) =
              ((k:num) + (index:num->num->num) (p:num) (n:num)) + 1 [21]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [MULT_EQ_0; EXP_EQ_0]),8,12,16,20;
              (index:num->num->num) (p:num)
              ((p:num) * (p:num) EXP (k:num) * (n:num)) =
              (SUC:num->num) (k:num) +
              (index:num->num->num) (p:num) (n:num) [22]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [INDEX_MULT_BASE; ADD1; ADD_CLAUSES]),8,12,16,20,21;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [EXP; MULT_CLAUSES; GSYM MULT_ASSOC]),8,12,16,20,22;
            !(k:num).
                (index:num->num->num) (p:num)
                ((p:num) EXP (k:num) * (n:num)) =
                (k:num) + (index:num->num->num) (p:num) (n:num) [23]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (INDUCT_TAC),8,12,16,18,19;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),8,12,16,23;
          !(k:num).
              (index:num->num->num) (p:num)
              ((p:num) EXP (k:num) * (n:num)) =
              (if (p:num) <= 1 \/ (n:num) = 0
               then 0
               else (k:num) + (index:num->num->num) (p:num) (n:num)) [24]
            by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "n = 0")),8,12,13,15;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),8,12,24;
        !(k:num).
            (index:num->num->num) (p:num)
            ((p:num) EXP (k:num) * (n:num)) =
            (if (p:num) <= 1 \/ (n:num) = 0
             then 0
             else (k:num) + (index:num->num->num) (p:num) (n:num)) [25]
          by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "p <= 1")),8,9,11;
      qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),8,25;
    qed
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "p = 0")),5,7;
  qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),4;
  ((!(p:num) (n:num) (k:num).
        (index:num->num->num) (p:num) ((p:num) EXP (k:num) * (n:num)) =
        (if (p:num) <= 1 \/ (n:num) = 0
         then 0
         else (k:num) + (index:num->num->num) (p:num) (n:num)))
   ==> (!(p:num) (n:num) (k:num).
            (index:num->num->num) (p:num)
            ((n:num) * (p:num) EXP (k:num)) =
            (if (n:num) = 0 \/ (p:num) <= 1
             then 0
             else (index:num->num->num) (p:num) (n:num) + (k:num)))) /\
  (!(p:num) (n:num) (k:num).
       (index:num->num->num) (p:num) ((p:num) EXP (k:num) * (n:num)) =
       (if (p:num) <= 1 \/ (n:num) = 0
        then 0
        else (k:num) + (index:num->num->num) (p:num) (n:num))) [26]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (TAUT (parse_term "(p ==> q) /\\ p ==> p /\\ q"))),26;
|miz}));;

let INDEX_MULT_ADD = Miz3_inline.prove
 (`(!p m n k.
        ~(n = 0) /\ index p n < k ==> index p (p EXP k * m + n) = index p n) /\
   (!p m n k.
        ~(n = 0) /\ index p n < k ==> index p (m * p EXP k + n) = index p n) /\
   (!p m n k.
        ~(n = 0) /\ index p n < k ==> index p (n + m * p EXP k) = index p n) /\
   (!p m n k.
        ~(n = 0) /\ index p n < k ==> index p (n + p EXP k * m) = index p n)`,
  ("@binding:Library/prime.ml:1575:4:INDEX_MULT_ADD:0", {miz|(!(p:num) (m:num) (n:num) (k:num).
     ~((n:num) = 0) /\ (index:num->num->num) (p:num) (n:num) < (k:num)
     ==> (index:num->num->num) (p:num)
         ((p:num) EXP (k:num) * (m:num) + (n:num)) =
         (index:num->num->num) (p:num) (n:num)) /\
(!(p:num) (m:num) (n:num) (k:num).
     ~((n:num) = 0) /\ (index:num->num->num) (p:num) (n:num) < (k:num)
     ==> (index:num->num->num) (p:num)
         ((m:num) * (p:num) EXP (k:num) + (n:num)) =
         (index:num->num->num) (p:num) (n:num)) /\
(!(p:num) (m:num) (n:num) (k:num).
     ~((n:num) = 0) /\ (index:num->num->num) (p:num) (n:num) < (k:num)
     ==> (index:num->num->num) (p:num)
         ((n:num) + (m:num) * (p:num) EXP (k:num)) =
         (index:num->num->num) (p:num) (n:num)) /\
(!(p:num) (m:num) (n:num) (k:num).
     ~((n:num) = 0) /\ (index:num->num->num) (p:num) (n:num) < (k:num)
     ==> (index:num->num->num) (p:num)
         ((n:num) + (p:num) EXP (k:num) * (m:num)) =
         (index:num->num->num) (p:num) (n:num)) [1]
proof
  (!(p:num) (m:num) (n:num) (k:num).
       ~((n:num) = 0) /\
       (index:num->num->num) (p:num) (n:num) < (k:num)
       ==> (index:num->num->num) (p:num)
           ((p:num) EXP (k:num) * (m:num) + (n:num)) =
           (index:num->num->num) (p:num) (n:num))
  ==> (!(p:num) (m:num) (n:num) (k:num).
           ~((n:num) = 0) /\
           (index:num->num->num) (p:num) (n:num) < (k:num)
           ==> (index:num->num->num) (p:num)
               ((m:num) * (p:num) EXP (k:num) + (n:num)) =
               (index:num->num->num) (p:num) (n:num)) /\
      (!(p:num) (m:num) (n:num) (k:num).
           ~((n:num) = 0) /\
           (index:num->num->num) (p:num) (n:num) < (k:num)
           ==> (index:num->num->num) (p:num)
               ((n:num) + (m:num) * (p:num) EXP (k:num)) =
               (index:num->num->num) (p:num) (n:num)) /\
      (!(p:num) (m:num) (n:num) (k:num).
           ~((n:num) = 0) /\
           (index:num->num->num) (p:num) (n:num) < (k:num)
           ==> (index:num->num->num) (p:num)
               ((n:num) + (p:num) EXP (k:num) * (m:num)) =
               (index:num->num->num) (p:num) (n:num)) [2]
    by REWRITE_TAC [MULT_SYM; ADD_SYM; DISJ_SYM];
  !(k:num) (m:num) (p:num) (n:num).
      ~((n:num) = 0) /\ (index:num->num->num) (p:num) (n:num) < (k:num)
      ==> (index:num->num->num) (p:num)
          ((p:num) EXP (k:num) * (m:num) + (n:num)) =
          (index:num->num->num) (p:num) (n:num) [3]
  proof
    let k m p n be num;
    (p:num) <= 1
    ==> ~((n:num) = 0) /\
        (index:num->num->num) (p:num) (n:num) < (k:num)
    ==> (index:num->num->num) (p:num)
        ((p:num) EXP (k:num) * (m:num) + (n:num)) =
        (index:num->num->num) (p:num) (n:num) [4]
    proof
      assume (p:num) <= 1 [5];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [index_def]),5;
    ~((p:num) <= 1)
    ==> ~((n:num) = 0) /\
        (index:num->num->num) (p:num) (n:num) < (k:num)
    ==> (index:num->num->num) (p:num)
        ((p:num) EXP (k:num) * (m:num) + (n:num)) =
        (index:num->num->num) (p:num) (n:num) [6]
    proof
      assume ~((p:num) <= 1) [7];
      (index:num->num->num) (p:num) (n:num) < (k:num)
      ==> ~((n:num) = 0)
      ==> (index:num->num->num) (p:num)
          ((p:num) EXP (k:num) * (m:num) + (n:num)) =
          (index:num->num->num) (p:num) (n:num) [8]
      proof
        assume (index:num->num->num) (p:num) (n:num) < (k:num) [9];
        assume ~((n:num) = 0) [10];
        (~((p:num) = 0) \/ (k:num) = 0) /\ ~((m:num) = 0)
        ==> (index:num->num->num) (p:num) (n:num) <
            (if (m:num) = 0
             then 0
             else (k:num) + (index:num->num->num) (p:num) (m:num)) [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_ARITH_TAC),7,10,9;
        (~((p:num) = 0) \/ (k:num) = 0) /\ ~((m:num) = 0)
        ==> (index:num->num->num) (p:num) (n:num) <
            (if (p:num) <= 1 \/ (m:num) = 0
             then 0
             else (k:num) + (index:num->num->num) (p:num) (m:num)) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),7,10,9,11;
        (~((p:num) = 0) \/ (k:num) = 0) /\ ~((m:num) = 0)
        ==> (index:num->num->num) (p:num) (n:num) <
            (index:num->num->num) (p:num)
            ((p:num) EXP (k:num) * (m:num)) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INDEX_MULT_EXP]),7,10,9,12;
        ~((n:num) = 0) /\
        (~((p:num) EXP (k:num) * (m:num) = 0)
         ==> (index:num->num->num) (p:num) (n:num) <
             (index:num->num->num) (p:num)
             ((p:num) EXP (k:num) * (m:num))) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [MULT_EQ_0; EXP_EQ_0; DE_MORGAN_THM]),7,10,9,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC INDEX_ADD),7,10,9,14;
      ~((n:num) = 0) /\ (index:num->num->num) (p:num) (n:num) < (k:num)
      ==> (index:num->num->num) (p:num)
          ((p:num) EXP (k:num) * (m:num) + (n:num)) =
          (index:num->num->num) (p:num) (n:num) [15]
        by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),7,8;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),7,15;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "p <= 1")),4,6;
  !(p:num) (m:num) (n:num) (k:num).
      ~((n:num) = 0) /\ (index:num->num->num) (p:num) (n:num) < (k:num)
      ==> (index:num->num->num) (p:num)
          ((p:num) EXP (k:num) * (m:num) + (n:num)) =
          (index:num->num->num) (p:num) (n:num) [16]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),3;
  ((!(p:num) (m:num) (n:num) (k:num).
        ~((n:num) = 0) /\
        (index:num->num->num) (p:num) (n:num) < (k:num)
        ==> (index:num->num->num) (p:num)
            ((p:num) EXP (k:num) * (m:num) + (n:num)) =
            (index:num->num->num) (p:num) (n:num))
   ==> (!(p:num) (m:num) (n:num) (k:num).
            ~((n:num) = 0) /\
            (index:num->num->num) (p:num) (n:num) < (k:num)
            ==> (index:num->num->num) (p:num)
                ((m:num) * (p:num) EXP (k:num) + (n:num)) =
                (index:num->num->num) (p:num) (n:num)) /\
       (!(p:num) (m:num) (n:num) (k:num).
            ~((n:num) = 0) /\
            (index:num->num->num) (p:num) (n:num) < (k:num)
            ==> (index:num->num->num) (p:num)
                ((n:num) + (m:num) * (p:num) EXP (k:num)) =
                (index:num->num->num) (p:num) (n:num)) /\
       (!(p:num) (m:num) (n:num) (k:num).
            ~((n:num) = 0) /\
            (index:num->num->num) (p:num) (n:num) < (k:num)
            ==> (index:num->num->num) (p:num)
                ((n:num) + (p:num) EXP (k:num) * (m:num)) =
                (index:num->num->num) (p:num) (n:num))) /\
  (!(p:num) (m:num) (n:num) (k:num).
       ~((n:num) = 0) /\
       (index:num->num->num) (p:num) (n:num) < (k:num)
       ==> (index:num->num->num) (p:num)
           ((p:num) EXP (k:num) * (m:num) + (n:num)) =
           (index:num->num->num) (p:num) (n:num)) [17]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,16;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (TAUT (parse_term "(p ==> q) /\\ p ==> p /\\ q"))),17;
|miz}));;

let INDEX_NSUM_LE = Miz3_inline.prove
 (`!(f:A->num) p n k.
         FINITE k /\ ~(k = {}) /\ (!a. a IN k ==> n <= index p (f a))
         ==> n <= index p (nsum k f)`,
  ("@binding:Library/prime.ml:1591:4:INDEX_NSUM_LE:0", {miz|!(f:A->num) (p:num) (n:num) (k:A->bool).
    (FINITE:(A->bool)->bool) (k:A->bool) /\
    ~((k:A->bool) = {}) /\
    (!(a:A).
         (a:A) IN (k:A->bool)
         ==> (n:num) <=
             (index:num->num->num) (p:num) ((f:A->num) (a:A)))
    ==> (n:num) <=
        (index:num->num->num) (p:num)
        ((nsum:(A->bool)->(A->num)->num) (k:A->bool) (f:A->num)) [1]
proof
  !(n:num) (p:num) (k:A->bool) (f:A->num).
      (!(a:A).
           (a:A) IN (k:A->bool)
           ==> (n:num) <=
               (index:num->num->num) (p:num) ((f:A->num) (a:A)))
      ==> ~((k:A->bool) = {})
      ==> (FINITE:(A->bool)->bool) (k:A->bool)
      ==> (n:num) <=
          (index:num->num->num) (p:num)
          ((nsum:(A->bool)->(A->num)->num) (k:A->bool) (f:A->num)) [2]
  proof
    let n p be num;
    let k be A->bool;
    let f be A->num;
    assume !(a:A).
               (a:A) IN (k:A->bool)
               ==> (n:num) <=
                   (index:num->num->num) (p:num) ((f:A->num) (a:A)) [3];
    assume ~((k:A->bool) = {}) [4];
    assume (FINITE:(A->bool)->bool) (k:A->bool) [5];
    !(x:num) (y:num).
        (n:num) <= (index:num->num->num) (p:num) (y:num)
        ==> (n:num) <= (index:num->num->num) (p:num) (x:num)
        ==> (n:num) <=
            (index:num->num->num) (p:num) ((x:num) + (y:num)) [6]
    proof
      let x y be num;
      assume (n:num) <= (index:num->num->num) (p:num) (y:num) [7];
      assume (n:num) <= (index:num->num->num) (p:num) (x:num) [8];
      (MIN:num->num->num) ((index:num->num->num) (p:num) (x:num))
      ((index:num->num->num) (p:num) (y:num)) <=
      (index:num->num->num) (p:num) ((x:num) + (y:num))
      ==> (n:num) <= (index:num->num->num) (p:num) ((x:num) + (y:num)) [9]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_ARITH_TAC),5,4,3,8,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (W ((o) ((o) ((o) MP_TAC (PART_MATCH rand INDEX_ADD_MIN)) rand) snd)),5,4,3,8,7,9;
    !(x:num) (y:num).
        (n:num) <= (index:num->num->num) (p:num) (x:num) /\
        (n:num) <= (index:num->num->num) (p:num) (y:num)
        ==> (n:num) <=
            (index:num->num->num) (p:num) ((x:num) + (y:num)) [10]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),5,4,3,6;
    (FINITE:(A->bool)->bool) (k:A->bool) /\
    ~((k:A->bool) = {}) /\
    (!(x:num) (y:num).
         (n:num) <= (index:num->num->num) (p:num) (x:num) /\
         (n:num) <= (index:num->num->num) (p:num) (y:num)
         ==> (n:num) <=
             (index:num->num->num) (p:num) ((x:num) + (y:num))) /\
    (!(a:A).
         (a:A) IN (k:A->bool)
         ==> (n:num) <=
             (index:num->num->num) (p:num) ((f:A->num) (a:A))) [11]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,10;
    (!(f:A->num) (s:A->bool).
         (FINITE:(A->bool)->bool) (s:A->bool) /\
         ~((s:A->bool) = {}) /\
         (!(x:num) (y:num).
              (n:num) <= (index:num->num->num) (p:num) (x:num) /\
              (n:num) <= (index:num->num->num) (p:num) (y:num)
              ==> (n:num) <=
                  (index:num->num->num) (p:num) ((x:num) + (y:num))) /\
         (!(a:A).
              (a:A) IN (s:A->bool)
              ==> (n:num) <=
                  (index:num->num->num) (p:num) ((f:A->num) (a:A)))
         ==> (n:num) <=
             (index:num->num->num) (p:num)
             ((nsum:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num)))
    ==> (n:num) <=
        (index:num->num->num) (p:num)
        ((nsum:(A->bool)->(A->num)->num) (k:A->bool) (f:A->num)) [12]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),5,4,3,11;
    (!(f:A->num) (s:A->bool).
         (FINITE:(A->bool)->bool) (s:A->bool) /\
         ~((s:A->bool) = {}) /\
         (!(x:num) (y:num).
              (\(m:num).
                   (n:num) <= (index:num->num->num) (p:num) (m:num))
              (x:num) /\
              (\(m:num).
                   (n:num) <= (index:num->num->num) (p:num) (m:num))
              (y:num)
              ==> (\(m:num).
                       (n:num) <= (index:num->num->num) (p:num) (m:num))
                  ((x:num) + (y:num))) /\
         (!(a:A).
              (a:A) IN (s:A->bool)
              ==> (\(m:num).
                       (n:num) <= (index:num->num->num) (p:num) (m:num))
                  ((f:A->num) (a:A)))
         ==> (\(m:num).
                  (n:num) <= (index:num->num->num) (p:num) (m:num))
             ((nsum:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num)))
    ==> (n:num) <=
        (index:num->num->num) (p:num)
        ((nsum:(A->bool)->(A->num)->num) (k:A->bool) (f:A->num)) [13]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [])),5,4,3,12;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (ISPEC (parse_term "\\m. n <= index p m") NSUM_CLOSED_NONEMPTY)),5,4,3,13;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let DIVIDES_INDEX = Miz3_inline.prove
 (`!m n. m divides n <=>
         n = 0 \/ ~(m = 0) /\ !p. prime p ==> index p m <= index p n`,
  ("@binding:Library/prime.ml:1601:4:DIVIDES_INDEX:0", {miz|!(m:num) (n:num).
    (num_divides:num->num->bool) (m:num) (n:num) =
    ((n:num) = 0 \/
     ~((m:num) = 0) /\
     (!(p:num).
          (prime:num->bool) (p:num)
          ==> (index:num->num->num) (p:num) (m:num) <=
              (index:num->num->num) (p:num) (n:num))) [1]
proof
  let m n be num;
  (n:num) = 0
  ==> (num_divides:num->num->bool) (m:num) (n:num) =
      ((n:num) = 0 \/
       ~((m:num) = 0) /\
       (!(p:num).
            (prime:num->bool) (p:num)
            ==> (index:num->num->num) (p:num) (m:num) <=
                (index:num->num->num) (p:num) (n:num))) [2]
  proof
    assume (n:num) = 0 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [DIVIDES_0]),3;
  ~((n:num) = 0)
  ==> (num_divides:num->num->bool) (m:num) (n:num) =
      ((n:num) = 0 \/
       ~((m:num) = 0) /\
       (!(p:num).
            (prime:num->bool) (p:num)
            ==> (index:num->num->num) (p:num) (m:num) <=
                (index:num->num->num) (p:num) (n:num))) [4]
  proof
    assume ~((n:num) = 0) [5];
    (m:num) = 0
    ==> (num_divides:num->num->bool) (m:num) (n:num) =
        (~((m:num) = 0) /\
         (!(p:num).
              (prime:num->bool) (p:num)
              ==> (index:num->num->num) (p:num) (m:num) <=
                  (index:num->num->num) (p:num) (n:num))) [6]
    proof
      assume (m:num) = 0 [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [DIVIDES_ZERO]),5,7;
    ~((m:num) = 0)
    ==> (num_divides:num->num->bool) (m:num) (n:num) =
        (~((m:num) = 0) /\
         (!(p:num).
              (prime:num->bool) (p:num)
              ==> (index:num->num->num) (p:num) (m:num) <=
                  (index:num->num->num) (p:num) (n:num))) [8]
    proof
      assume ~((m:num) = 0) [9];
      (!(p:num) (k:num).
           (prime:num->bool) (p:num) /\
           (num_divides:num->num->bool) ((p:num) EXP (k:num)) (m:num)
           ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
               (n:num)) =
      (!(p:num).
           (prime:num->bool) (p:num)
           ==> (!(k:num).
                    (num_divides:num->num->bool) ((p:num) EXP (k:num))
                    (m:num)
                    ==> (num_divides:num->num->bool)
                        ((p:num) EXP (k:num))
                        (n:num))) [10]
        by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),5,9;
      (num_divides:num->num->bool) (m:num) (n:num) =
      (!(p:num).
           (prime:num->bool) (p:num)
           ==> (!(k:num).
                    (num_divides:num->num->bool) ((p:num) EXP (k:num))
                    (m:num)
                    ==> (num_divides:num->num->bool)
                        ((p:num) EXP (k:num))
                        (n:num))) [11]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [PRIMEPOW_DIVISORS_DIVIDES]),5,9,10;
      (num_divides:num->num->bool) (m:num) (n:num) =
      (!(p:num).
           (prime:num->bool) (p:num)
           ==> (!(k:num).
                    ((m:num) = 0 \/ (p:num) = 1 ==> (k:num) = 0) /\
                    (num_divides:num->num->bool) ((p:num) EXP (k:num))
                    (m:num)
                    ==> ((n:num) = 0 \/ (p:num) = 1 ==> (k:num) = 0) /\
                        (num_divides:num->num->bool)
                        ((p:num) EXP (k:num))
                        (n:num))) [12]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [MESON [PRIME_1] (parse_term "prime p ==> ~(p = 1)")]),5,9,11;
      (num_divides:num->num->bool) (m:num) (n:num) =
      (!(p:num).
           (prime:num->bool) (p:num)
           ==> (!(k:num).
                    (k:num) <= (index:num->num->num) (p:num) (m:num)
                    ==> (k:num) <=
                        (index:num->num->num) (p:num) (n:num))) [13]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LE_INDEX]),5,9,12;
      (num_divides:num->num->bool) (m:num) (n:num) =
      (!(p:num).
           (prime:num->bool) (p:num)
           ==> (index:num->num->num) (p:num) (m:num) <=
               (index:num->num->num) (p:num) (n:num)) [14] by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC
  [MESON [LE_REFL; LE_ANTISYM; LE_TRANS]
     (parse_term "m <= n <=> !k:num. k <= m ==> k <= n")]),5,9,13;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [DIVIDES_ZERO]),5,9,14;
    (num_divides:num->num->bool) (m:num) (n:num) =
    (~((m:num) = 0) /\
     (!(p:num).
          (prime:num->bool) (p:num)
          ==> (index:num->num->num) (p:num) (m:num) <=
              (index:num->num->num) (p:num) (n:num))) [15]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "m = 0")),5,6,8;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [DIVIDES_0]),5,15;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),2,4;
|miz}));;

let EQ_INDEX = Miz3_inline.prove
 (`!m n. m = n <=> (m = 0 <=> n = 0) /\ !p. prime p ==> index p m = index p n`,
  ("@binding:Library/prime.ml:1613:4:EQ_INDEX:0", {miz|!(m:num) (n:num).
    ((m:num) = (n:num)) =
    (((m:num) = 0) = (n:num) = 0 /\
     (!(p:num).
          (prime:num->bool) (p:num)
          ==> (index:num->num->num) (p:num) (m:num) =
              (index:num->num->num) (p:num) (n:num))) [1]
proof
  let m n be num;
  (n:num) = 0
  ==> (m:num) = 0
  ==> (((n:num) = 0 \/
        ~((m:num) = 0) /\
        (!(p:num).
             (prime:num->bool) (p:num)
             ==> (index:num->num->num) (p:num) (m:num) <=
                 (index:num->num->num) (p:num) (n:num))) /\
       ((m:num) = 0 \/
        ~((n:num) = 0) /\
        (!(p:num).
             (prime:num->bool) (p:num)
             ==> (index:num->num->num) (p:num) (n:num) <=
                 (index:num->num->num) (p:num) (m:num)))) =
      (((m:num) = 0) = (n:num) = 0 /\
       (!(p:num).
            (prime:num->bool) (p:num)
            ==> (index:num->num->num) (p:num) (m:num) =
                (index:num->num->num) (p:num) (n:num))) [2]
  proof
    assume (n:num) = 0 [3];
    assume (m:num) = 0 [4];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,3;
  ~((n:num) = 0)
  ==> (m:num) = 0
  ==> (((n:num) = 0 \/
        ~((m:num) = 0) /\
        (!(p:num).
             (prime:num->bool) (p:num)
             ==> (index:num->num->num) (p:num) (m:num) <=
                 (index:num->num->num) (p:num) (n:num))) /\
       ((m:num) = 0 \/
        ~((n:num) = 0) /\
        (!(p:num).
             (prime:num->bool) (p:num)
             ==> (index:num->num->num) (p:num) (n:num) <=
                 (index:num->num->num) (p:num) (m:num)))) =
      (((m:num) = 0) = (n:num) = 0 /\
       (!(p:num).
            (prime:num->bool) (p:num)
            ==> (index:num->num->num) (p:num) (m:num) =
                (index:num->num->num) (p:num) (n:num))) [5]
  proof
    assume ~((n:num) = 0) [6];
    assume (m:num) = 0 [7];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),7,6;
  (n:num) = 0
  ==> ~((m:num) = 0)
  ==> (((n:num) = 0 \/
        ~((m:num) = 0) /\
        (!(p:num).
             (prime:num->bool) (p:num)
             ==> (index:num->num->num) (p:num) (m:num) <=
                 (index:num->num->num) (p:num) (n:num))) /\
       ((m:num) = 0 \/
        ~((n:num) = 0) /\
        (!(p:num).
             (prime:num->bool) (p:num)
             ==> (index:num->num->num) (p:num) (n:num) <=
                 (index:num->num->num) (p:num) (m:num)))) =
      (((m:num) = 0) = (n:num) = 0 /\
       (!(p:num).
            (prime:num->bool) (p:num)
            ==> (index:num->num->num) (p:num) (m:num) =
                (index:num->num->num) (p:num) (n:num))) [8]
  proof
    assume (n:num) = 0 [9];
    assume ~((m:num) = 0) [10];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),10,9;
  ~((n:num) = 0)
  ==> ~((m:num) = 0)
  ==> (((n:num) = 0 \/
        ~((m:num) = 0) /\
        (!(p:num).
             (prime:num->bool) (p:num)
             ==> (index:num->num->num) (p:num) (m:num) <=
                 (index:num->num->num) (p:num) (n:num))) /\
       ((m:num) = 0 \/
        ~((n:num) = 0) /\
        (!(p:num).
             (prime:num->bool) (p:num)
             ==> (index:num->num->num) (p:num) (n:num) <=
                 (index:num->num->num) (p:num) (m:num)))) =
      (((m:num) = 0) = (n:num) = 0 /\
       (!(p:num).
            (prime:num->bool) (p:num)
            ==> (index:num->num->num) (p:num) (m:num) =
                (index:num->num->num) (p:num) (n:num))) [11]
  proof
    assume ~((n:num) = 0) [12];
    assume ~((m:num) = 0) [13];
    ((!(p:num).
          (prime:num->bool) (p:num)
          ==> (index:num->num->num) (p:num) (m:num) <=
              (index:num->num->num) (p:num) (n:num)) /\
     (!(p:num).
          (prime:num->bool) (p:num)
          ==> (index:num->num->num) (p:num) (n:num) <=
              (index:num->num->num) (p:num) (m:num))) =
    (!(p:num).
         (prime:num->bool) (p:num)
         ==> (index:num->num->num) (p:num) (m:num) =
             (index:num->num->num) (p:num) (n:num)) [14]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [LE_ANTISYM]),13,12;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),13,12,14;
  (((n:num) = 0 \/
    ~((m:num) = 0) /\
    (!(p:num).
         (prime:num->bool) (p:num)
         ==> (index:num->num->num) (p:num) (m:num) <=
             (index:num->num->num) (p:num) (n:num))) /\
   ((m:num) = 0 \/
    ~((n:num) = 0) /\
    (!(p:num).
         (prime:num->bool) (p:num)
         ==> (index:num->num->num) (p:num) (n:num) <=
             (index:num->num->num) (p:num) (m:num)))) =
  (((m:num) = 0) = (n:num) = 0 /\
   (!(p:num).
        (prime:num->bool) (p:num)
        ==> (index:num->num->num) (p:num) (m:num) =
            (index:num->num->num) (p:num) (n:num))) [15]
    by MIZ3_HOL_BRANCHES [] 4 (MAP_EVERY ASM_CASES_TAC [parse_term "m = 0"; parse_term "n = 0"]),2,5,8,11;
  ((num_divides:num->num->bool) (m:num) (n:num) /\
   (num_divides:num->num->bool) (n:num) (m:num)) =
  (((m:num) = 0) = (n:num) = 0 /\
   (!(p:num).
        (prime:num->bool) (p:num)
        ==> (index:num->num->num) (p:num) (m:num) =
            (index:num->num->num) (p:num) (n:num))) [16]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [DIVIDES_INDEX]),15;
qed
  by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM DIVIDES_ANTISYM]),16;
|miz}));;

let COPRIME_INDEX = Miz3_inline.prove
 (`!m n. coprime(m,n) <=>
         (m = 0 ==> n = 1) /\ (n = 0 ==> m = 1) /\
         !p. prime p ==> index p m = 0 \/ index p n = 0`,
  ("@binding:Library/prime.ml:1620:4:COPRIME_INDEX:0", {miz|!(m:num) (n:num).
    (num_coprime:num#num->bool) ((m:num),(n:num)) =
    (((m:num) = 0 ==> (n:num) = 1) /\
     ((n:num) = 0 ==> (m:num) = 1) /\
     (!(p:num).
          (prime:num->bool) (p:num)
          ==> (index:num->num->num) (p:num) (m:num) = 0 \/
              (index:num->num->num) (p:num) (n:num) = 0)) [1]
proof
  let m n be num;
  (n:num) = 0
  ==> (m:num) = 0
  ==> (num_coprime:num#num->bool) ((m:num),(n:num)) =
      (((m:num) = 0 ==> (n:num) = 1) /\
       ((n:num) = 0 ==> (m:num) = 1) /\
       (!(p:num).
            (prime:num->bool) (p:num)
            ==> (index:num->num->num) (p:num) (m:num) = 0 \/
                (index:num->num->num) (p:num) (n:num) = 0)) [2]
  proof
    assume (n:num) = 0 [3];
    assume (m:num) = 0 [4];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC
  [INDEX_EQ_0;
  COPRIME_0;
  MESON [PRIME_1] (parse_term "prime p ==> ~(p = 1)")]),4,3;
  ~((n:num) = 0)
  ==> (m:num) = 0
  ==> (num_coprime:num#num->bool) ((m:num),(n:num)) =
      (((m:num) = 0 ==> (n:num) = 1) /\
       ((n:num) = 0 ==> (m:num) = 1) /\
       (!(p:num).
            (prime:num->bool) (p:num)
            ==> (index:num->num->num) (p:num) (m:num) = 0 \/
                (index:num->num->num) (p:num) (n:num) = 0)) [5]
  proof
    assume ~((n:num) = 0) [6];
    assume (m:num) = 0 [7];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC
  [INDEX_EQ_0;
  COPRIME_0;
  MESON [PRIME_1] (parse_term "prime p ==> ~(p = 1)")]),7,6;
  (n:num) = 0
  ==> ~((m:num) = 0)
  ==> (num_coprime:num#num->bool) ((m:num),(n:num)) =
      (((m:num) = 0 ==> (n:num) = 1) /\
       ((n:num) = 0 ==> (m:num) = 1) /\
       (!(p:num).
            (prime:num->bool) (p:num)
            ==> (index:num->num->num) (p:num) (m:num) = 0 \/
                (index:num->num->num) (p:num) (n:num) = 0)) [8]
  proof
    assume (n:num) = 0 [9];
    assume ~((m:num) = 0) [10];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC
  [INDEX_EQ_0;
  COPRIME_0;
  MESON [PRIME_1] (parse_term "prime p ==> ~(p = 1)")]),10,9;
  ~((n:num) = 0)
  ==> ~((m:num) = 0)
  ==> (num_coprime:num#num->bool) ((m:num),(n:num)) =
      (((m:num) = 0 ==> (n:num) = 1) /\
       ((n:num) = 0 ==> (m:num) = 1) /\
       (!(p:num).
            (prime:num->bool) (p:num)
            ==> (index:num->num->num) (p:num) (m:num) = 0 \/
                (index:num->num->num) (p:num) (n:num) = 0)) [11]
  proof
    assume ~((n:num) = 0) [12];
    assume ~((m:num) = 0) [13];
    (num_coprime:num#num->bool) ((m:num),(n:num)) =
    (!(p:num).
         (prime:num->bool) (p:num)
         ==> ~(num_divides:num->num->bool) (p:num) (m:num) \/
             ~(num_divides:num->num->bool) (p:num) (n:num)) [14]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [COPRIME_PRIME_EQ]),13,12;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [INDEX_EQ_0;
  COPRIME_0;
  MESON [PRIME_1] (parse_term "prime p ==> ~(p = 1)")]),13,12,14;
qed
  by MIZ3_HOL_BRANCHES [] 4 (MAP_EVERY ASM_CASES_TAC [parse_term "m = 0"; parse_term "n = 0"]),2,5,8,11;
|miz}));;

let INDEX_GCD = Miz3_inline.prove
 (`!m n p.
        prime p
        ==> index p (gcd(m,n)) =
            if m = 0 then index p n
            else if n = 0 then index p m
            else MIN (index p m) (index p n)`,
  ("@binding:Library/prime.ml:1629:4:INDEX_GCD:0", {miz|!(m:num) (n:num) (p:num).
    (prime:num->bool) (p:num)
    ==> (index:num->num->num) (p:num)
        ((num_gcd:num#num->num) ((m:num),(n:num))) =
        (if (m:num) = 0
         then (index:num->num->num) (p:num) (n:num)
         else if (n:num) = 0
              then (index:num->num->num) (p:num) (m:num)
              else (MIN:num->num->num)
                   ((index:num->num->num) (p:num) (m:num))
                   ((index:num->num->num) (p:num) (n:num))) [1]
proof
  !(m:num) (p:num) (n:num).
      (prime:num->bool) (p:num)
      ==> (index:num->num->num) (p:num)
          ((num_gcd:num#num->num) ((m:num),(n:num))) =
          (if (m:num) = 0
           then (index:num->num->num) (p:num) (n:num)
           else if (n:num) = 0
                then (index:num->num->num) (p:num) (m:num)
                else (MIN:num->num->num)
                     ((index:num->num->num) (p:num) (m:num))
                     ((index:num->num->num) (p:num) (n:num))) [2]
  proof
    let m p n be num;
    assume (prime:num->bool) (p:num) [3];
    (n:num) = 0
    ==> (m:num) = 0
    ==> (index:num->num->num) (p:num)
        ((num_gcd:num#num->num) ((m:num),(n:num))) =
        (if (m:num) = 0
         then (index:num->num->num) (p:num) (n:num)
         else if (n:num) = 0
              then (index:num->num->num) (p:num) (m:num)
              else (MIN:num->num->num)
                   ((index:num->num->num) (p:num) (m:num))
                   ((index:num->num->num) (p:num) (n:num))) [4]
    proof
      assume (n:num) = 0 [5];
      assume (m:num) = 0 [6];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [GCD_0; INDEX_0]),3,6,5;
    ~((n:num) = 0)
    ==> (m:num) = 0
    ==> (index:num->num->num) (p:num)
        ((num_gcd:num#num->num) ((m:num),(n:num))) =
        (if (m:num) = 0
         then (index:num->num->num) (p:num) (n:num)
         else if (n:num) = 0
              then (index:num->num->num) (p:num) (m:num)
              else (MIN:num->num->num)
                   ((index:num->num->num) (p:num) (m:num))
                   ((index:num->num->num) (p:num) (n:num))) [7]
    proof
      assume ~((n:num) = 0) [8];
      assume (m:num) = 0 [9];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [GCD_0; INDEX_0]),3,9,8;
    (n:num) = 0
    ==> ~((m:num) = 0)
    ==> (index:num->num->num) (p:num)
        ((num_gcd:num#num->num) ((m:num),(n:num))) =
        (if (m:num) = 0
         then (index:num->num->num) (p:num) (n:num)
         else if (n:num) = 0
              then (index:num->num->num) (p:num) (m:num)
              else (MIN:num->num->num)
                   ((index:num->num->num) (p:num) (m:num))
                   ((index:num->num->num) (p:num) (n:num))) [10]
    proof
      assume (n:num) = 0 [11];
      assume ~((m:num) = 0) [12];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [GCD_0; INDEX_0]),3,12,11;
    ~((n:num) = 0)
    ==> ~((m:num) = 0)
    ==> (index:num->num->num) (p:num)
        ((num_gcd:num#num->num) ((m:num),(n:num))) =
        (if (m:num) = 0
         then (index:num->num->num) (p:num) (n:num)
         else if (n:num) = 0
              then (index:num->num->num) (p:num) (m:num)
              else (MIN:num->num->num)
                   ((index:num->num->num) (p:num) (m:num))
                   ((index:num->num->num) (p:num) (n:num))) [13]
    proof
      assume ~((n:num) = 0) [14];
      assume ~((m:num) = 0) [15];
      (!(k:num).
           ((k:num) <=
            (index:num->num->num) (p:num)
            ((num_gcd:num#num->num) ((m:num),(n:num)))) =
           ((k:num) <=
            (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
            ((index:num->num->num) (p:num) (n:num))))
      ==> (index:num->num->num) (p:num)
          ((num_gcd:num#num->num) ((m:num),(n:num))) =
          (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
          ((index:num->num->num) (p:num) (n:num)) [16]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC [LE_REFL; LE_ANTISYM; LE_TRANS]),3,15,14;
      (!(k:num).
           ((k:num) <=
            (index:num->num->num) (p:num)
            ((num_gcd:num#num->num) ((m:num),(n:num)))) =
           ((k:num) <= (index:num->num->num) (p:num) (m:num) /\
            (k:num) <= (index:num->num->num) (p:num) (n:num)))
      ==> (index:num->num->num) (p:num)
          ((num_gcd:num#num->num) ((m:num),(n:num))) =
          (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
          ((index:num->num->num) (p:num) (n:num)) [17]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "k <= m /\\ k <= n <=> k <= MIN m n")]),3,15,14,16;
      (!(k:num).
           ((num_gcd:num#num->num) ((m:num),(n:num)) = 0 \/
            (k:num) <=
            (index:num->num->num) (p:num)
            ((num_gcd:num#num->num) ((m:num),(n:num)))) =
           ((k:num) <= (index:num->num->num) (p:num) (m:num) /\
            (k:num) <= (index:num->num->num) (p:num) (n:num)))
      ==> (index:num->num->num) (p:num)
          ((num_gcd:num#num->num) ((m:num),(n:num))) =
          (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
          ((index:num->num->num) (p:num) (n:num)) [18]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [GCD_ZERO]),3,15,14,17;
      (!(k:num).
           ((num_gcd:num#num->num) ((m:num),(n:num)) = 0 \/
            (p:num) = 1 \/
            (k:num) <=
            (index:num->num->num) (p:num)
            ((num_gcd:num#num->num) ((m:num),(n:num)))) =
           (((p:num) = 1 \/
             (k:num) <= (index:num->num->num) (p:num) (m:num)) /\
            ((p:num) = 1 \/
             (k:num) <= (index:num->num->num) (p:num) (n:num))))
      ==> (index:num->num->num) (p:num)
          ((num_gcd:num#num->num) ((m:num),(n:num))) =
          (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
          ((index:num->num->num) (p:num) (n:num)) [19]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [MESON [PRIME_1] (parse_term "prime p ==> ~(p = 1)")]),3,15,14,18;
      (!(k:num).
           (num_divides:num->num->bool) ((p:num) EXP (k:num))
           ((num_gcd:num#num->num) ((m:num),(n:num))) =
           ((num_divides:num->num->bool) ((p:num) EXP (k:num)) (m:num) /\
            (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num)))
      ==> (index:num->num->num) (p:num)
          ((num_gcd:num#num->num) ((m:num),(n:num))) =
          (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
          ((index:num->num->num) (p:num) (n:num)) [20]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [PRIMEPOW_DIVIDES_INDEX]),3,15,14,19;
      (index:num->num->num) (p:num)
      ((num_gcd:num#num->num) ((m:num),(n:num))) =
      (MIN:num->num->num) ((index:num->num->num) (p:num) (m:num))
      ((index:num->num->num) (p:num) (n:num)) [21] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (GEN (parse_term "k:num")
     (SPECL [parse_term "m:num"; parse_term "n:num"; parse_term "p EXP k"]
        DIVIDES_GCD))),3,15,14,20;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [GCD_0; INDEX_0]),3,15,14,21;
  qed
    by MIZ3_HOL_BRANCHES [""] 4 (MAP_EVERY ASM_CASES_TAC [parse_term "m = 0"; parse_term "n = 0"]),3,4,7,10,13;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let FORALL_PRIME_INDEX = Miz3_inline.prove
 (`(!p. prime p ==> !P. ((!x. P(index p x)) <=> !k. P k)) /\
   (!p. prime p ==> !P. ((!x. ~(x = 0) ==> P(index p x)) <=> !k. P k))`,
  ("@binding:Library/prime.ml:1647:4:FORALL_PRIME_INDEX:0", {miz|(!(p:num).
     (prime:num->bool) (p:num)
     ==> (!(P:num->bool).
              (!(x:num).
                   (P:num->bool)
                   ((index:num->num->num) (p:num) (x:num))) =
              (!(k:num). (P:num->bool) (k:num)))) /\
(!(p:num).
     (prime:num->bool) (p:num)
     ==> (!(P:num->bool).
              (!(x:num).
                   ~((x:num) = 0)
                   ==> (P:num->bool)
                       ((index:num->num->num) (p:num) (x:num))) =
              (!(k:num). (P:num->bool) (k:num)))) [1]
proof
  !(p:num) (P:num->bool).
      (prime:num->bool) (p:num)
      ==> (!(x:num).
               (P:num->bool) ((index:num->num->num) (p:num) (x:num))) =
          (!(k:num). (P:num->bool) (k:num)) [2]
  proof
    let p be num;
    let P be num->bool;
    assume (prime:num->bool) (p:num) [3];
    (!(x:num). (P:num->bool) ((index:num->num->num) (p:num) (x:num)))
    ==> (!(k:num). (P:num->bool) (k:num)) [4]
    proof
      assume !(x:num).
                 (P:num->bool) ((index:num->num->num) (p:num) (x:num)) [5];
      !(k:num). (P:num->bool) (k:num) [6]
      proof
        let k be num;
        2 <= (p:num)
        ==> (k:num) * (if (p:num) <= 1 then 0 else 1) = (k:num) [7]
          by ARITH_TAC;
        (k:num) * (if (p:num) <= 1 then 0 else 1) = (k:num) [8]
          by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM ((o) MP_TAC (MATCH_MP PRIME_GE_2))),3,7;
        (P:num->bool) ((k:num) * (if (p:num) <= 1 then 0 else 1)) =
        (P:num->bool) (k:num) [9]
          by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),3,8;
        (P:num->bool) ((k:num) * (if (p:num) <= 1 then 0 else 1))
        ==> (P:num->bool) (k:num) [10]
          by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC EQ_IMP),3,9;
        (P:num->bool)
        ((index:num->num->num) (p:num) ((p:num) EXP (k:num)))
        ==> (P:num->bool) (k:num) [11]
          by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [INDEX_EXP; INDEX_REFL; EXP_EQ_0; PRIME_IMP_NZ]),3,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "p EXP k")))),3,5,11;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,5,6;
    (!(k:num). (P:num->bool) (k:num))
    ==> (!(x:num).
             (P:num->bool) ((index:num->num->num) (p:num) (x:num))) [12]
    proof
      assume !(k:num). (P:num->bool) (k:num) [13];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),3,13;
  qed by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),3,4,12;
  !(p:num) (P:num->bool).
      (prime:num->bool) (p:num)
      ==> (!(x:num).
               ~((x:num) = 0)
               ==> (P:num->bool)
                   ((index:num->num->num) (p:num) (x:num))) =
          (!(k:num). (P:num->bool) (k:num)) [14]
  proof
    let p be num;
    let P be num->bool;
    assume (prime:num->bool) (p:num) [15];
    (!(x:num).
         ~((x:num) = 0)
         ==> (P:num->bool) ((index:num->num->num) (p:num) (x:num)))
    ==> (!(k:num). (P:num->bool) (k:num)) [16]
    proof
      assume !(x:num).
                 ~((x:num) = 0)
                 ==> (P:num->bool)
                     ((index:num->num->num) (p:num) (x:num)) [17];
      !(k:num). (P:num->bool) (k:num) [18]
      proof
        let k be num;
        2 <= (p:num)
        ==> (k:num) * (if (p:num) <= 1 then 0 else 1) = (k:num) [19]
          by ARITH_TAC;
        (k:num) * (if (p:num) <= 1 then 0 else 1) = (k:num) [20]
          by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM ((o) MP_TAC (MATCH_MP PRIME_GE_2))),15,19;
        (P:num->bool) ((k:num) * (if (p:num) <= 1 then 0 else 1)) =
        (P:num->bool) (k:num) [21]
          by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),15,20;
        (P:num->bool) ((k:num) * (if (p:num) <= 1 then 0 else 1))
        ==> (P:num->bool) (k:num) [22]
          by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC EQ_IMP),15,21;
        (~((p:num) EXP (k:num) = 0)
         ==> (P:num->bool)
             ((index:num->num->num) (p:num) ((p:num) EXP (k:num))))
        ==> (P:num->bool) (k:num) [23]
          by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [INDEX_EXP; INDEX_REFL; EXP_EQ_0; PRIME_IMP_NZ]),15,22;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "p EXP k")))),15,17,23;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),15,17,18;
    (!(k:num). (P:num->bool) (k:num))
    ==> (!(x:num).
             ~((x:num) = 0)
             ==> (P:num->bool) ((index:num->num->num) (p:num) (x:num))) [24]
    proof
      assume !(k:num). (P:num->bool) (k:num) [25];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),15,25;
  qed by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),15,16,24;
qed by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,14;
|miz}));;

let INDEX_FACT_PRIME_MULT = Miz3_inline.prove
 (`!p n. prime p ==> index p (FACT(p * n)) = n + index p (FACT n)`,
  ("@binding:Library/prime.ml:1656:4:INDEX_FACT_PRIME_MULT:0", {miz|!(p:num) (n:num).
    (prime:num->bool) (p:num)
    ==> (index:num->num->num) (p:num)
        ((FACT:num->num) ((p:num) * (n:num))) =
        (n:num) +
        (index:num->num->num) (p:num) ((FACT:num->num) (n:num)) [1]
proof
  let p n be num;
  assume (prime:num->bool) (p:num) [2];
  (n:num) = 0
  ==> (index:num->num->num) (p:num)
      ((FACT:num->num) ((p:num) * (n:num))) =
      (n:num) + (index:num->num->num) (p:num) ((FACT:num->num) (n:num)) [3]
  proof
    assume (n:num) = 0 [4];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [MULT_CLAUSES; FACT; INDEX_1; ADD_CLAUSES]),2,4;
  ~((n:num) = 0)
  ==> (index:num->num->num) (p:num)
      ((FACT:num->num) ((p:num) * (n:num))) =
      (n:num) + (index:num->num->num) (p:num) ((FACT:num->num) (n:num)) [5]
  proof
    assume ~((n:num) = 0) [6];
    (!(x:num).
         (~((p:num) = 0 \/ (x:num) = 0) /\
          ((p:num) = 0 \/ (x:num) <= (n:num))) =
         (~((x:num) = 0) /\ (x:num) <= (n:num))) /\
    (!(x:num).
         ~((x:num) = 0 \/
           (p:num) = 1 \/
           ~(?(x':num). (x:num) = (p:num) * (x':num)))
         ==> (?(x':num). (x:num) = (p:num) * (x':num))) [7]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [PRIME_0]),2,6;
    (!(x:num).
         ((\(i:num). (p:num) * (i:num)) (x:num) IN
          1..(p:num) * (n:num)) =
         ((x:num) IN 1..(n:num))) /\
    (!(x:num).
         ~((\(m:num). (index:num->num->num) (p:num) (m:num)) (x:num) =
           0)
         ==> (x:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (\(i:num). (p:num) * (i:num))
             (:num)) [8] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [IN_NUMSEG;
  LE_MULT_LCANCEL;
  ARITH_RULE (parse_term "1 <= n <=> ~(n = 0)");
  MULT_EQ_0;
  IN_IMAGE;
  IN_UNIV;
  INDEX_EQ_0;
  divides])),2,6,7;
    (IMAGE:(num->num)->(num->bool)->num->bool)
    (\(i:num). (p:num) * (i:num))
    (1..(n:num)) SUBSET
    1..(p:num) * (n:num) /\
    (!(x:num).
         (x:num) IN 1..(p:num) * (n:num) /\
         ~((x:num) IN
           (IMAGE:(num->num)->(num->bool)->num->bool)
           (\(i:num). (p:num) * (i:num))
           (1..(n:num)))
         ==> (\(m:num). (index:num->num->num) (p:num) (m:num)) (x:num) =
             0) [9]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (SET_RULE
     (parse_term
        "(!x. f x IN t <=> x IN s) /\\\n      (!y. ~P y ==> y IN IMAGE f UNIV)\n      ==> IMAGE f s SUBSET t /\\ !y. y IN t /\\ ~(y IN IMAGE f s) ==> P y")))),2,6,8;
    (nsum:(num->bool)->(num->num)->num) (1..(p:num) * (n:num))
    (\(m:num). (index:num->num->num) (p:num) (m:num)) =
    (nsum:(num->bool)->(num->num)->num)
    ((IMAGE:(num->num)->(num->bool)->num->bool)
     (\(i:num). (p:num) * (i:num))
    (1..(n:num)))
    (\(m:num). (index:num->num->num) (p:num) (m:num)) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC NSUM_SUPERSET),2,6,9;
    (p:num) <= 1 ==> (n:num) * 0 = (n:num) [11]
    proof
      assume (p:num) <= 1 [12];
      2 <= (p:num) ==> (F:bool) [13]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_ARITH_TAC),6,12;
      (F:bool) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (MATCH_MP PRIME_GE_2))),2,6,12,13;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES]),2,6,12,14;
    ~((p:num) <= 1) ==> (n:num) * 1 = (n:num) [15]
    proof
      assume ~((p:num) <= 1) [16];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [MULT_CLAUSES]),2,6,16;
    (n:num) * (if (p:num) <= 1 then 0 else 1) = (n:num) [17]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),2,6,11,15;
    (n:num) * (index:num->num->num) (p:num) (p:num) = (n:num) [18]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [INDEX_REFL]),2,6,17;
    (nsum:(num->bool)->(num->num)->num) (1..(n:num))
    (\(x:num). (index:num->num->num) (p:num) (p:num)) =
    (n:num) [19]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [NSUM_CONST; FINITE_NUMSEG; CARD_NUMSEG_1]),2,6,18;
    (nsum:(num->bool)->(num->num)->num) (1..(n:num))
    (\(x:num). (index:num->num->num) (p:num) (p:num)) +
    (nsum:(num->bool)->(num->num)->num) (1..(n:num))
    (\(x:num). (index:num->num->num) (p:num) (x:num)) =
    (n:num) +
    (nsum:(num->bool)->(num->num)->num) (1..(n:num))
    (\(m:num). (index:num->num->num) (p:num) (m:num)) [20]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ETA_AX; EQ_ADD_RCANCEL]),2,6,19;
    (nsum:(num->bool)->(num->num)->num) (1..(n:num))
    (\(x:num). (index:num->num->num) (p:num) ((p:num) * (x:num))) =
    (n:num) +
    (nsum:(num->bool)->(num->num)->num) (1..(n:num))
    (\(m:num). (index:num->num->num) (p:num) (m:num)) [21]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [INDEX_MUL; LE_1; PRIME_IMP_NZ; NSUM_ADD_NUMSEG]),2,6,20;
    (nsum:(num->bool)->(num->num)->num)
    ((IMAGE:(num->num)->(num->bool)->num->bool)
     (\(i:num). (p:num) * (i:num))
    (1..(n:num)))
    (\(m:num). (index:num->num->num) (p:num) (m:num)) =
    (n:num) +
    (nsum:(num->bool)->(num->num)->num) (1..(n:num))
    (\(m:num). (index:num->num->num) (p:num) (m:num)) [22]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [NSUM_IMAGE; EQ_MULT_LCANCEL; PRIME_IMP_NZ; o_DEF]),2,6,21;
    (nsum:(num->bool)->(num->num)->num) (1..(p:num) * (n:num))
    (\(m:num). (index:num->num->num) (p:num) (m:num)) =
    (nsum:(num->bool)->(num->num)->num)
    ((IMAGE:(num->num)->(num->bool)->num->bool)
     (\(i:num). (p:num) * (i:num))
    (1..(n:num)))
    (\(m:num). (index:num->num->num) (p:num) (m:num)) /\
    (nsum:(num->bool)->(num->num)->num)
    ((IMAGE:(num->num)->(num->bool)->num->bool)
     (\(i:num). (p:num) * (i:num))
    (1..(n:num)))
    (\(m:num). (index:num->num->num) (p:num) (m:num)) =
    (n:num) +
    (nsum:(num->bool)->(num->num)->num) (1..(n:num))
    (\(m:num). (index:num->num->num) (p:num) (m:num)) [23]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),2,6,10,22;
    (nsum:(num->bool)->(num->num)->num) (1..(p:num) * (n:num))
    (\(m:num). (index:num->num->num) (p:num) (m:num)) =
    (n:num) +
    (nsum:(num->bool)->(num->num)->num) (1..(n:num))
    (\(m:num). (index:num->num->num) (p:num) (m:num)) [24]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (TRANS_TAC EQ_TRANS
  (parse_term "nsum (IMAGE (\\i. p * i) (1..n)) (\\m. index p m)")),2,6,23;
    (index:num->num->num) (p:num) ((FACT:num->num) ((p:num) * (n:num))) =
    (n:num) + (index:num->num->num) (p:num) ((FACT:num->num) (n:num)) [25]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [INDEX_FACT; MULT_EQ_0; PRIME_IMP_NZ; INDEX_MUL]),2,6,24;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES; FACT; INDEX_1; ADD_CLAUSES]),2,6,25;
qed
  by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n = 0")),2,3,5;
|miz}));;

let PRIME_FACTORIZATION_INDEX = Miz3_inline.prove
 (`!k. FINITE {p | prime p /\ ~(k p = 0)}
       ==> ?n. ~(n = 0) /\ !p. prime p ==> index p n = k p`,
  ("@binding:Library/prime.ml:1678:4:PRIME_FACTORIZATION_INDEX:0", {miz|!(k:num->num).
    (FINITE:(num->bool)->bool)
    {(p:num) | (prime:num->bool) (p:num) /\ ~((k:num->num) (p:num) = 0)}
    ==> (?(n:num).
             ~((n:num) = 0) /\
             (!(p:num).
                  (prime:num->bool) (p:num)
                  ==> (index:num->num->num) (p:num) (n:num) =
                      (k:num->num) (p:num))) [1]
proof
  !(k:num->num).
      (!(p:num).
           (prime:num->bool) (p:num) ==> (k:num->num) (p:num) = 0)
      ==> (?(n:num).
               ~((n:num) = 0) /\
               (!(p:num).
                    (prime:num->bool) (p:num)
                    ==> (index:num->num->num) (p:num) (n:num) =
                        (k:num->num) (p:num))) [2]
    by MESON_TAC [INDEX_1; ARITH_RULE (parse_term "~(1 = 0)")];
  !(k:num->num).
      {(p:num) | (prime:num->bool) (p:num) /\
                 ~((k:num->num) (p:num) = 0)} SUBSET
      {}
      ==> (?(n:num).
               ~((n:num) = 0) /\
               (!(p:num).
                    (prime:num->bool) (p:num)
                    ==> (index:num->num->num) (p:num) (n:num) =
                        (k:num->num) (p:num))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [SET_RULE
     (parse_term "{p | prime p /\\ ~Z p} SUBSET {} <=> !p. prime p ==> Z p")]),2;
  (((!) :(num->bool)->bool)
   (\(p :num).
    (((!) :((num->bool)->bool)->bool)
     (\(s :num->bool).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((!) :((num->num)->bool)->bool)
           (\(k :num->num).
            ((((==>) :bool->bool->bool)
              ((((SUBSET) :(num->bool)->(num->bool)->bool)
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(p :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      ((((/\) :bool->bool->bool)
                        ((prime :num->bool) (p :num)))
                       (((~) :bool->bool)
                        ((((=) :num->num->bool)
                          ((k :num->num) (p :num)))
                         ((NUMERAL :num->num) (_0 :num)))))) (p :num)))))))
               (s :num->bool)))
             (((?) :(num->bool)->bool)
              (\(n :num).
               ((((/\) :bool->bool->bool)
                 (((~) :bool->bool)
                  ((((=) :num->num->bool) (n :num))
                   ((NUMERAL :num->num) (_0 :num)))))
                (((!) :(num->bool)->bool)
                 (\(p :num).
                  ((((==>) :bool->bool->bool)
                    ((prime :num->bool) (p :num)))
                   ((((=) :num->num->bool)
                     (((index :num->num->num) (p :num)) (n :num)))
                    ((k :num->num) (p :num)))))))))))))
         ((((/\) :bool->bool->bool)
           (((~) :bool->bool)
            ((((IN) :num->(num->bool)->bool) (p :num)) (s :num->bool))))
          ((FINITE :(num->bool)->bool) (s :num->bool)))))
       (((!) :((num->num)->bool)->bool)
        (\(k :num->num).
         ((((==>) :bool->bool->bool)
           ((((SUBSET) :(num->bool)->(num->bool)->bool)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(p :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((/\) :bool->bool->bool)
                     ((prime :num->bool) (p :num)))
                    (((~) :bool->bool)
                     ((((=) :num->num->bool) ((k :num->num) (p :num)))
                      ((NUMERAL :num->num) (_0 :num)))))) (p :num)))))))
            ((((INSERT) :num->(num->bool)->num->bool) (p :num))
             (s :num->bool))))
          (((?) :(num->bool)->bool)
           (\(n :num).
            ((((/\) :bool->bool->bool)
              (((~) :bool->bool)
               ((((=) :num->num->bool) (n :num))
                ((NUMERAL :num->num) (_0 :num)))))
             (((!) :(num->bool)->bool)
              (\(p :num).
               ((((==>) :bool->bool->bool)
                 ((prime :num->bool) (p :num)))
                ((((=) :num->num->bool)
                  (((index :num->num->num) (p :num)) (n :num)))
                 ((k :num->num) (p :num))))))))))))))))) [4]
  proof
    let p be num;
    let s be num->bool;
    ((((==>) :bool->bool->bool)
    ((FINITE :(num->bool)->bool) (s :num->bool)))
    ((((==>) :bool->bool->bool)
    (((~) :bool->bool)
    ((((IN) :num->(num->bool)->bool) (p :num)) (s :num->bool))))
    ((((==>) :bool->bool->bool)
    (((!) :((num->num)->bool)->bool)
     (\(k :num->num).
      ((((==>) :bool->bool->bool)
        ((((SUBSET) :(num->bool)->(num->bool)->bool)
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(p :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((((/\) :bool->bool->bool)
                  ((prime :num->bool) (p :num)))
                 (((~) :bool->bool)
                  ((((=) :num->num->bool) ((k :num->num) (p :num)))
                   ((NUMERAL :num->num) (_0 :num)))))) (p :num)))))))
         (s :num->bool)))
       (((?) :(num->bool)->bool)
        (\(n :num).
         ((((/\) :bool->bool->bool)
           (((~) :bool->bool)
            ((((=) :num->num->bool) (n :num))
             ((NUMERAL :num->num) (_0 :num)))))
          (((!) :(num->bool)->bool)
           (\(p :num).
            ((((==>) :bool->bool->bool) ((prime :num->bool) (p :num)))
             ((((=) :num->num->bool)
               (((index :num->num->num) (p :num)) (n :num)))
              ((k :num->num) (p :num)))))))))))))
    (((!) :((num->num)->bool)->bool)
    (\(k :num->num).
     ((((==>) :bool->bool->bool)
       ((((SUBSET) :(num->bool)->(num->bool)->bool)
         ((GSPEC :(num->bool)->num->bool)
          (\(v :num).
           (((?) :(num->bool)->bool)
            (\(p :num).
             ((((SETSPEC :num->bool->num->bool) (v :num))
               ((((/\) :bool->bool->bool)
                 ((prime :num->bool) (p :num)))
                (((~) :bool->bool)
                 ((((=) :num->num->bool) ((k :num->num) (p :num)))
                  ((NUMERAL :num->num) (_0 :num)))))) (p :num)))))))
        ((((INSERT) :num->(num->bool)->num->bool) (p :num))
         (s :num->bool))))
      (((?) :(num->bool)->bool)
       (\(n :num).
        ((((/\) :bool->bool->bool)
          (((~) :bool->bool)
           ((((=) :num->num->bool) (n :num))
            ((NUMERAL :num->num) (_0 :num)))))
         (((!) :(num->bool)->bool)
          (\(p :num).
           ((((==>) :bool->bool->bool) ((prime :num->bool) (p :num)))
            ((((=) :num->num->bool)
              (((index :num->num->num) (p :num)) (n :num)))
             ((k :num->num) (p :num))))))))))))))) [5]
    proof
      assume (FINITE:(num->bool)->bool) (s:num->bool) [6];
      assume ~((p:num) IN (s:num->bool)) [7];
      assume !(k:num->num).
                 {(p:num) | (prime:num->bool) (p:num) /\
                            ~((k:num->num) (p:num) = 0)} SUBSET
                 (s:num->bool)
                 ==> (?(n:num).
                          ~((n:num) = 0) /\
                          (!(p:num).
                               (prime:num->bool) (p:num)
                               ==> (index:num->num->num) (p:num)
                                   (n:num) =
                                   (k:num->num) (p:num))) [8];
      !(k:num->num).
          {(p:num) | (prime:num->bool) (p:num) /\
                     ~((k:num->num) (p:num) = 0)} SUBSET
          (p:num) INSERT (s:num->bool)
          ==> (?(n:num).
                   ~((n:num) = 0) /\
                   (!(p:num).
                        (prime:num->bool) (p:num)
                        ==> (index:num->num->num) (p:num) (n:num) =
                            (k:num->num) (p:num))) [9]
      proof
        let k be num->num;
        {(p:num) | (prime:num->bool) (p:num) /\
                   ~((k:num->num) (p:num) = 0)} SUBSET
        (p:num) INSERT (s:num->bool)
        ==> (?(n:num).
                 ~((n:num) = 0) /\
                 (!(p:num).
                      (prime:num->bool) (p:num)
                      ==> (index:num->num->num) (p:num) (n:num) =
                          (k:num->num) (p:num))) [10]
        proof
          assume {(p:num) | (prime:num->bool) (p:num) /\
                            ~((k:num->num) (p:num) = 0)} SUBSET
                 (p:num) INSERT (s:num->bool) [11];
          {(p':num) | (prime:num->bool) (p':num) /\
                      ~((if (p':num) = (p:num)
                         then 0
                         else (k:num->num) (p':num)) =
                        0)} SUBSET
          (s:num->bool) [12]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM SET_TAC []),7,6,11;
          (prime:num->bool) (p:num)
          ==> (?(n:num).
                   ~((n:num) = 0) /\
                   (!(p':num).
                        (prime:num->bool) (p':num)
                        ==> (index:num->num->num) (p':num) (n:num) =
                            (if (p':num) = (p:num)
                             then 0
                             else (k:num->num) (p':num))))
          ==> (?(n:num).
                   ~((n:num) = 0) /\
                   (!(p:num).
                        (prime:num->bool) (p:num)
                        ==> (index:num->num->num) (p:num) (n:num) =
                            (k:num->num) (p:num))) [13]
          proof
            assume (prime:num->bool) (p:num) [14];
            ~((p:num) = 0)
            ==> (?(n:num).
                     ~((n:num) = 0) /\
                     (!(p':num).
                          (prime:num->bool) (p':num)
                          ==> (index:num->num->num) (p':num) (n:num) =
                              (if (p':num) = (p:num)
                               then 0
                               else (k:num->num) (p':num))))
            ==> (?(n:num).
                     ~((n:num) = 0) /\
                     (!(p:num).
                          (prime:num->bool) (p:num)
                          ==> (index:num->num->num) (p:num) (n:num) =
                              (k:num->num) (p:num))) [15]
            proof
              assume ~((p:num) = 0) [16];
              !(n:num).
                  (!(p':num).
                       (prime:num->bool) (p':num)
                       ==> (index:num->num->num) (p':num) (n:num) =
                           (if (p':num) = (p:num)
                            then 0
                            else (k:num->num) (p':num)))
                  ==> ~((n:num) = 0)
                  ==> (?(n:num).
                           ~((n:num) = 0) /\
                           (!(p:num).
                                (prime:num->bool) (p:num)
                                ==> (index:num->num->num) (p:num)
                                    (n:num) =
                                    (k:num->num) (p:num))) [17]
              proof
                let n be num;
                assume !(p':num).
                           (prime:num->bool) (p':num)
                           ==> (index:num->num->num) (p':num) (n:num) =
                               (if (p':num) = (p:num)
                                then 0
                                else (k:num->num) (p':num)) [18];
                assume ~((n:num) = 0) [19];
                !(q:num).
                    (prime:num->bool) (q:num)
                    ==> (k:num->num) (p:num) *
                        (index:num->num->num) (q:num) (p:num) +
                        (if (q:num) = (p:num)
                         then 0
                         else (k:num->num) (q:num)) =
                        (k:num->num) (q:num) [20]
                proof
                  let q be num;
                  (prime:num->bool) (q:num)
                  ==> (k:num->num) (p:num) *
                      (index:num->num->num) (q:num) (p:num) +
                      (if (q:num) = (p:num)
                       then 0
                       else (k:num->num) (q:num)) =
                      (k:num->num) (q:num) [21]
                  proof
                    assume (prime:num->bool) (q:num) [22];
                    (q:num) = (p:num)
                    ==> ((prime:num->bool) (q:num)
                         ==> (index:num->num->num) (q:num) (n:num) = 0)
                    ==> (k:num->num) (p:num) *
                        (index:num->num->num) (q:num) (p:num) +
                        0 =
                        (k:num->num) (q:num) [23]
                    proof
                      assume (q:num) = (p:num) [24];
                      (p:num) <= 1
                      ==> (index:num->num->num) (p:num) (n:num) = 0
                      ==> (k:num->num) (p:num) * 0 + 0 =
                          (k:num->num) (p:num) [25]
                      proof
                        assume (p:num) <= 1 [26];
                        2 <= (q:num)
                        ==> (index:num->num->num) (p:num) (n:num) = 0
                        ==> 0 = (k:num->num) (p:num) [27]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),7,6,11,14,16,19,22,24,26;
                        (index:num->num->num) (p:num) (n:num) = 0
                        ==> 0 = (k:num->num) (p:num) [28]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP PRIME_GE_2))),7,6,11,14,16,19,22,24,26,27;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES; MULT_CLAUSES]),7,6,11,14,16,19,22,24,26,28;
                      ~((p:num) <= 1)
                      ==> (index:num->num->num) (p:num) (n:num) = 0
                      ==> (k:num->num) (p:num) * 1 + 0 =
                          (k:num->num) (p:num) [29]
                      proof
                        assume ~((p:num) <= 1) [30];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [ADD_CLAUSES; MULT_CLAUSES]),7,6,11,14,16,19,22,24,30;
                      (index:num->num->num) (p:num) (n:num) = 0
                      ==> (k:num->num) (p:num) *
                          (if (p:num) <= 1 then 0 else 1) +
                          0 =
                          (k:num->num) (p:num) [31]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),7,6,11,14,16,19,22,24,25,29;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [INDEX_REFL]),7,6,11,14,16,19,22,24,31;
                    ~((q:num) = (p:num))
                    ==> ((prime:num->bool) (q:num)
                         ==> (index:num->num->num) (q:num) (n:num) =
                             (k:num->num) (q:num))
                    ==> (k:num->num) (p:num) *
                        (index:num->num->num) (q:num) (p:num) +
                        (k:num->num) (q:num) =
                        (k:num->num) (q:num) [32]
                    proof
                      assume ~((q:num) = (p:num)) [33];
                      (index:num->num->num) (q:num) (n:num) =
                      (k:num->num) (q:num)
                      ==> (k:num->num) (p:num) *
                          (index:num->num->num) (q:num) (p:num) +
                          (k:num->num) (q:num) =
                          (k:num->num) (q:num) [34]
                      proof
                        assume (index:num->num->num) (q:num) (n:num) =
                               (k:num->num) (q:num) [35];
                        (k:num->num) (p:num) = 0 \/
                        (index:num->num->num) (q:num) (p:num) = 0 [36]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [INDEX_EQ_0; DIVIDES_PRIME_PRIME]),7,6,11,14,16,19,22,33,35;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EQ_ADD_RCANCEL_0; MULT_EQ_0]),7,6,11,14,16,19,22,33,35,36;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [INDEX_REFL]),7,6,11,14,16,19,22,33,34;
                    ((prime:num->bool) (q:num)
                     ==> (index:num->num->num) (q:num) (n:num) =
                         (if (q:num) = (p:num)
                          then 0
                          else (k:num->num) (q:num)))
                    ==> (k:num->num) (p:num) *
                        (index:num->num->num) (q:num) (p:num) +
                        (if (q:num) = (p:num)
                         then 0
                         else (k:num->num) (q:num)) =
                        (k:num->num) (q:num) [37]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),7,6,11,14,16,19,22,23,32;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "q:num")))),7,6,11,14,16,19,18,22,37;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),7,6,11,14,16,19,18,21;
                !(p':num).
                    (prime:num->bool) (p':num)
                    ==> (k:num->num) (p:num) *
                        (index:num->num->num) (p':num) (p:num) +
                        (if (p':num) = (p:num)
                         then 0
                         else (k:num->num) (p':num)) =
                        (k:num->num) (p':num) [38]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "q:num")),7,6,11,14,16,19,18,20;
                ~((p:num) EXP (k:num->num) (p:num) * (n:num) = 0) /\
                (!(p':num).
                     (prime:num->bool) (p':num)
                     ==> (index:num->num->num) (p':num)
                         ((p:num) EXP (k:num->num) (p:num) * (n:num)) =
                         (k:num->num) (p':num)) [39]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [INDEX_MUL; MULT_EQ_0; EXP_EQ_0; INDEX_EXP]),7,6,11,14,16,19,18,38;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p EXP k p * n")),7,6,11,14,16,19,18,39;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "n:num") STRIP_ASSUME_TAC)),7,6,11,14,16,17;
            (?(n:num).
                 ~((n:num) = 0) /\
                 (!(p':num).
                      (prime:num->bool) (p':num)
                      ==> (index:num->num->num) (p':num) (n:num) =
                          (if (p':num) = (p:num)
                           then 0
                           else (k:num->num) (p':num))))
            ==> (?(n:num).
                     ~((n:num) = 0) /\
                     (!(p:num).
                          (prime:num->bool) (p:num)
                          ==> (index:num->num->num) (p:num) (n:num) =
                              (k:num->num) (p:num))) [40]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP PRIME_IMP_NZ))),7,6,11,14,15;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ALL_TAC),7,6,11,14,40;
          ~(prime:num->bool) (p:num)
          ==> (?(n:num).
                   ~((n:num) = 0) /\
                   (!(p':num).
                        (prime:num->bool) (p':num)
                        ==> (index:num->num->num) (p':num) (n:num) =
                            (if (p':num) = (p:num)
                             then 0
                             else (k:num->num) (p':num))))
          ==> (?(n:num).
                   ~((n:num) = 0) /\
                   (!(p:num).
                        (prime:num->bool) (p:num)
                        ==> (index:num->num->num) (p:num) (n:num) =
                            (k:num->num) (p:num))) [41]
          proof
            assume ~(prime:num->bool) (p:num) [42];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),7,6,11,42;
          (?(n:num).
               ~((n:num) = 0) /\
               (!(p':num).
                    (prime:num->bool) (p':num)
                    ==> (index:num->num->num) (p':num) (n:num) =
                        (if (p':num) = (p:num)
                         then 0
                         else (k:num->num) (p':num))))
          ==> (?(n:num).
                   ~((n:num) = 0) /\
                   (!(p:num).
                        (prime:num->bool) (p:num)
                        ==> (index:num->num->num) (p:num) (n:num) =
                            (k:num->num) (p:num))) [43]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "prime p")),7,6,11,13,41;
          ({(p':num) | (prime:num->bool) (p':num) /\
                       ~((if (p':num) = (p:num)
                          then 0
                          else (k:num->num) (p':num)) =
                         0)} SUBSET
           (s:num->bool)
           ==> (?(n:num).
                    ~((n:num) = 0) /\
                    (!(p':num).
                         (prime:num->bool) (p':num)
                         ==> (index:num->num->num) (p':num) (n:num) =
                             (if (p':num) = (p:num)
                              then 0
                              else (k:num->num) (p':num)))))
          ==> (?(n:num).
                   ~((n:num) = 0) /\
                   (!(p:num).
                        (prime:num->bool) (p:num)
                        ==> (index:num->num->num) (p:num) (n:num) =
                            (k:num->num) (p:num))) [44]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ANTS_TAC),7,6,11,12,43;
          ({(p':num) | (prime:num->bool) (p':num) /\
                       ~((\(i:num).
                              if (i:num) = (p:num)
                              then 0
                              else (k:num->num) (i:num))
                         (p':num) =
                         0)} SUBSET
           (s:num->bool)
           ==> (?(n:num).
                    ~((n:num) = 0) /\
                    (!(p':num).
                         (prime:num->bool) (p':num)
                         ==> (index:num->num->num) (p':num) (n:num) =
                             (\(i:num).
                                  if (i:num) = (p:num)
                                  then 0
                                  else (k:num->num) (i:num))
                             (p':num))))
          ==> (?(n:num).
                   ~((n:num) = 0) /\
                   (!(p:num).
                        (prime:num->bool) (p:num)
                        ==> (index:num->num->num) (p:num) (n:num) =
                            (k:num->num) (p:num))) [45]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [])),7,6,11,44;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (SPEC (parse_term "\\i. if i = p then 0 else (k:num->num) i")))),8,7,6,11,45;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),8,7,6,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "k:num->num")),8,7,6,9;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),5;
  (((!) :(num->bool)->bool)
   (\(x :num).
    (((!) :((num->bool)->bool)->bool)
     (\(s :num->bool).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((!) :((num->num)->bool)->bool)
           (\(k :num->num).
            ((((==>) :bool->bool->bool)
              ((((SUBSET) :(num->bool)->(num->bool)->bool)
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(p :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      ((((/\) :bool->bool->bool)
                        ((prime :num->bool) (p :num)))
                       (((~) :bool->bool)
                        ((((=) :num->num->bool)
                          ((k :num->num) (p :num)))
                         ((NUMERAL :num->num) (_0 :num)))))) (p :num)))))))
               (s :num->bool)))
             (((?) :(num->bool)->bool)
              (\(n :num).
               ((((/\) :bool->bool->bool)
                 (((~) :bool->bool)
                  ((((=) :num->num->bool) (n :num))
                   ((NUMERAL :num->num) (_0 :num)))))
                (((!) :(num->bool)->bool)
                 (\(p :num).
                  ((((==>) :bool->bool->bool)
                    ((prime :num->bool) (p :num)))
                   ((((=) :num->num->bool)
                     (((index :num->num->num) (p :num)) (n :num)))
                    ((k :num->num) (p :num)))))))))))))
         ((((/\) :bool->bool->bool)
           (((~) :bool->bool)
            ((((IN) :num->(num->bool)->bool) (x :num)) (s :num->bool))))
          ((FINITE :(num->bool)->bool) (s :num->bool)))))
       (((!) :((num->num)->bool)->bool)
        (\(k :num->num).
         ((((==>) :bool->bool->bool)
           ((((SUBSET) :(num->bool)->(num->bool)->bool)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(p :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((/\) :bool->bool->bool)
                     ((prime :num->bool) (p :num)))
                    (((~) :bool->bool)
                     ((((=) :num->num->bool) ((k :num->num) (p :num)))
                      ((NUMERAL :num->num) (_0 :num)))))) (p :num)))))))
            ((((INSERT) :num->(num->bool)->num->bool) (x :num))
             (s :num->bool))))
          (((?) :(num->bool)->bool)
           (\(n :num).
            ((((/\) :bool->bool->bool)
              (((~) :bool->bool)
               ((((=) :num->num->bool) (n :num))
                ((NUMERAL :num->num) (_0 :num)))))
             (((!) :(num->bool)->bool)
              (\(p :num).
               ((((==>) :bool->bool->bool)
                 ((prime :num->bool) (p :num)))
                ((((=) :num->num->bool)
                  (((index :num->num->num) (p :num)) (n :num)))
                 ((k :num->num) (p :num))))))))))))))))) [46]
    by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "p:num"; parse_term "s:num->bool"]),4;
  ((((/\) :bool->bool->bool)
    (((!) :((num->num)->bool)->bool)
     (\(k :num->num).
      ((((==>) :bool->bool->bool)
        ((((SUBSET) :(num->bool)->(num->bool)->bool)
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(p :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((((/\) :bool->bool->bool)
                  ((prime :num->bool) (p :num)))
                 (((~) :bool->bool)
                  ((((=) :num->num->bool) ((k :num->num) (p :num)))
                   ((NUMERAL :num->num) (_0 :num)))))) (p :num)))))))
         (EMPTY :num->bool)))
       (((?) :(num->bool)->bool)
        (\(n :num).
         ((((/\) :bool->bool->bool)
           (((~) :bool->bool)
            ((((=) :num->num->bool) (n :num))
             ((NUMERAL :num->num) (_0 :num)))))
          (((!) :(num->bool)->bool)
           (\(p :num).
            ((((==>) :bool->bool->bool) ((prime :num->bool) (p :num)))
             ((((=) :num->num->bool)
               (((index :num->num->num) (p :num)) (n :num)))
              ((k :num->num) (p :num)))))))))))))
   (((!) :(num->bool)->bool)
    (\(x :num).
     (((!) :((num->bool)->bool)->bool)
      (\(s :num->bool).
       ((((==>) :bool->bool->bool)
         ((((/\) :bool->bool->bool)
           (((!) :((num->num)->bool)->bool)
            (\(k :num->num).
             ((((==>) :bool->bool->bool)
               ((((SUBSET) :(num->bool)->(num->bool)->bool)
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(p :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       ((((/\) :bool->bool->bool)
                         ((prime :num->bool) (p :num)))
                        (((~) :bool->bool)
                         ((((=) :num->num->bool)
                           ((k :num->num) (p :num)))
                          ((NUMERAL :num->num) (_0 :num)))))) (p :num)))))))
                (s :num->bool)))
              (((?) :(num->bool)->bool)
               (\(n :num).
                ((((/\) :bool->bool->bool)
                  (((~) :bool->bool)
                   ((((=) :num->num->bool) (n :num))
                    ((NUMERAL :num->num) (_0 :num)))))
                 (((!) :(num->bool)->bool)
                  (\(p :num).
                   ((((==>) :bool->bool->bool)
                     ((prime :num->bool) (p :num)))
                    ((((=) :num->num->bool)
                      (((index :num->num->num) (p :num)) (n :num)))
                     ((k :num->num) (p :num)))))))))))))
          ((((/\) :bool->bool->bool)
            (((~) :bool->bool)
             ((((IN) :num->(num->bool)->bool) (x :num)) (s :num->bool))))
           ((FINITE :(num->bool)->bool) (s :num->bool)))))
        (((!) :((num->num)->bool)->bool)
         (\(k :num->num).
          ((((==>) :bool->bool->bool)
            ((((SUBSET) :(num->bool)->(num->bool)->bool)
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(p :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((((/\) :bool->bool->bool)
                      ((prime :num->bool) (p :num)))
                     (((~) :bool->bool)
                      ((((=) :num->num->bool) ((k :num->num) (p :num)))
                       ((NUMERAL :num->num) (_0 :num)))))) (p :num)))))))
             ((((INSERT) :num->(num->bool)->num->bool) (x :num))
              (s :num->bool))))
           (((?) :(num->bool)->bool)
            (\(n :num).
             ((((/\) :bool->bool->bool)
               (((~) :bool->bool)
                ((((=) :num->num->bool) (n :num))
                 ((NUMERAL :num->num) (_0 :num)))))
              (((!) :(num->bool)->bool)
               (\(p :num).
                ((((==>) :bool->bool->bool)
                  ((prime :num->bool) (p :num)))
                 ((((=) :num->num->bool)
                   (((index :num->num->num) (p :num)) (n :num)))
                  ((k :num->num) (p :num)))))))))))))))))) [47]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),3,46;
  !(s:num->bool).
      (FINITE:(num->bool)->bool) (s:num->bool)
      ==> (!(k:num->num).
               {(p:num) | (prime:num->bool) (p:num) /\
                          ~((k:num->num) (p:num) = 0)} SUBSET
               (s:num->bool)
               ==> (?(n:num).
                        ~((n:num) = 0) /\
                        (!(p:num).
                             (prime:num->bool) (p:num)
                             ==> (index:num->num->num) (p:num) (n:num) =
                                 (k:num->num) (p:num)))) [48]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),47;
  ((((==>) :bool->bool->bool)
    (((!) :((num->bool)->bool)->bool)
     (\(s :num->bool).
      ((((==>) :bool->bool->bool)
        ((FINITE :(num->bool)->bool) (s :num->bool)))
       (((!) :((num->num)->bool)->bool)
        (\(k :num->num).
         ((((==>) :bool->bool->bool)
           ((((SUBSET) :(num->bool)->(num->bool)->bool)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(p :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((/\) :bool->bool->bool)
                     ((prime :num->bool) (p :num)))
                    (((~) :bool->bool)
                     ((((=) :num->num->bool) ((k :num->num) (p :num)))
                      ((NUMERAL :num->num) (_0 :num)))))) (p :num)))))))
            (s :num->bool)))
          (((?) :(num->bool)->bool)
           (\(n :num).
            ((((/\) :bool->bool->bool)
              (((~) :bool->bool)
               ((((=) :num->num->bool) (n :num))
                ((NUMERAL :num->num) (_0 :num)))))
             (((!) :(num->bool)->bool)
              (\(p :num).
               ((((==>) :bool->bool->bool)
                 ((prime :num->bool) (p :num)))
                ((((=) :num->num->bool)
                  (((index :num->num->num) (p :num)) (n :num)))
                 ((k :num->num) (p :num))))))))))))))))
   (((!) :((num->num)->bool)->bool)
    (\(k :num->num).
     ((((==>) :bool->bool->bool)
       ((FINITE :(num->bool)->bool)
        ((GSPEC :(num->bool)->num->bool)
         (\(v :num).
          (((?) :(num->bool)->bool)
           (\(p :num).
            ((((SETSPEC :num->bool->num->bool) (v :num))
              ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
               (((~) :bool->bool)
                ((((=) :num->num->bool) ((k :num->num) (p :num)))
                 ((NUMERAL :num->num) (_0 :num)))))) (p :num))))))))
      (((?) :(num->bool)->bool)
       (\(n :num).
        ((((/\) :bool->bool->bool)
          (((~) :bool->bool)
           ((((=) :num->num->bool) (n :num))
            ((NUMERAL :num->num) (_0 :num)))))
         (((!) :(num->bool)->bool)
          (\(p :num).
           ((((==>) :bool->bool->bool) ((prime :num->bool) (p :num)))
            ((((=) :num->num->bool)
              (((index :num->num->num) (p :num)) (n :num)))
             ((k :num->num) (p :num))))))))))))) [49]
    by MESON_TAC [SUBSET_REFL];
qed by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN
  (parse_term
     "!s. FINITE s\n       ==> !k. {p | prime p /\\ ~(k p = 0)} SUBSET s\n               ==> ?n. ~(n = 0) /\\ !p. prime p ==> index p n = k p")
  MP_TAC),48,49;
|miz}));;

let PRIME_POWER_EXISTS = Miz3_inline.prove
 (`!n q. prime q
         ==> ((?i. n = q EXP i) <=>
              (!p. prime p /\ p divides n ==> p = q))`,
  ("@binding:Library/prime.ml:1707:4:PRIME_POWER_EXISTS:0", {miz|!(n:num) (q:num).
    (prime:num->bool) (q:num)
    ==> (?(i:num). (n:num) = (q:num) EXP (i:num)) =
        (!(p:num).
             (prime:num->bool) (p:num) /\
             (num_divides:num->num->bool) (p:num) (n:num)
             ==> (p:num) = (q:num)) [1]
proof
  let n q be num;
  assume (prime:num->bool) (q:num) [2];
  (?(i:num).
       !(p:num) (k:num).
           (prime:num->bool) (p:num)
           ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
               (n:num) =
               ((k:num) = 0 \/ (p:num) = (q:num) /\ (k:num) <= (i:num)))
  ==> (!(p:num).
           (prime:num->bool) (p:num) /\
           (num_divides:num->num->bool) (p:num) (n:num)
           ==> (p:num) = (q:num)) [3]
  proof
    assume ?(i:num).
               !(p:num) (k:num).
                   (prime:num->bool) (p:num)
                   ==> (num_divides:num->num->bool)
                       ((p:num) EXP (k:num))
                       (n:num) =
                       ((k:num) = 0 \/
                        (p:num) = (q:num) /\ (k:num) <= (i:num)) [4];
    !(p:num).
        (prime:num->bool) (p:num) /\
        (num_divides:num->num->bool) (p:num) (n:num)
        ==> (p:num) = (q:num) [5]
    proof
      let p be num;
      (prime:num->bool) (p:num) /\
      (num_divides:num->num->bool) (p:num) (n:num)
      ==> (p:num) = (q:num) [6]
      proof
        assume (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n:num) [7];
        !(i:num).
            ((prime:num->bool) (p:num)
             ==> (num_divides:num->num->bool) ((p:num) EXP 1) (n:num) =
                 (1 = 0 \/ (p:num) = (q:num) /\ 1 <= (i:num)))
            ==> (p:num) = (q:num) [8]
        proof
          let i be num;
        qed
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [EXP_1; ARITH_EQ]),2,7;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM
  (X_CHOOSE_THEN (parse_term "i:num")
     ((o) MP_TAC (SPECL [parse_term "p:num"; parse_term "1"])))),2,4,7,8;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),2,4,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "p:num")),2,4,5;
  (!(p:num).
       (prime:num->bool) (p:num) /\
       (num_divides:num->num->bool) (p:num) (n:num)
       ==> (p:num) = (q:num))
  ==> (?(i:num).
           !(p:num) (k:num).
               (prime:num->bool) (p:num)
               ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
                   (n:num) =
                   ((k:num) = 0 \/
                    (p:num) = (q:num) /\ (k:num) <= (i:num))) [9]
  proof
    assume !(p:num).
               (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n:num)
               ==> (p:num) = (q:num) [10];
    !(p:num) (k:num).
        (prime:num->bool) (p:num)
        ==> (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num) =
            ((k:num) = 0 \/
             (p:num) = (q:num) /\
             (k:num) <= (index:num->num->num) (q:num) (n:num)) [11]
    proof
      let p k be num;
      (prime:num->bool) (p:num)
      ==> (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num) =
          ((k:num) = 0 \/
           (p:num) = (q:num) /\
           (k:num) <= (index:num->num->num) (q:num) (n:num)) [12]
      proof
        assume (prime:num->bool) (p:num) [13];
        (k:num) = 0
        ==> (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num) =
            ((k:num) = 0 \/
             (p:num) = (q:num) /\
             (k:num) <= (index:num->num->num) (q:num) (n:num)) [14]
        proof
          assume (k:num) = 0 [15];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [EXP; DIVIDES_1; LE_INDEX]),2,10,13,15;
        ~((k:num) = 0)
        ==> (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num) =
            ((k:num) = 0 \/
             (p:num) = (q:num) /\
             (k:num) <= (index:num->num->num) (q:num) (n:num)) [16]
        proof
          assume ~((k:num) = 0) [17];
          (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num)
          ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
              (n:num) =
              ((p:num) = (q:num) /\
               ~((n:num) = 0 \/ (q:num) = 1) /\
               (num_divides:num->num->bool) ((q:num) EXP (k:num))
               (n:num)) [18]
          proof
            assume (num_divides:num->num->bool) ((p:num) EXP (k:num))
                   (n:num) [19];
            (prime:num->bool) (p:num) /\
            (num_divides:num->num->bool) (p:num) (n:num) [20]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [DIVIDES_EXP2]),2,10,13,17,19;
            (num_divides:num->num->bool) ((q:num) EXP (k:num)) (n:num)
            ==> (num_divides:num->num->bool) ((q:num) EXP (k:num))
                (n:num) =
                ((q:num) = (q:num) /\
                 ~((n:num) = 0 \/ (q:num) = 1) /\
                 (num_divides:num->num->bool) ((q:num) EXP (k:num))
                 (n:num)) [21]
            proof
              assume (num_divides:num->num->bool) ((q:num) EXP (k:num))
                     (n:num) [22];
              (n:num) = 0 ==> (F:bool) [23]
              proof
                assume (n:num) = 0 [24];
                ((1 < 1 ==> ~(2 MOD 1 = 0))
                 ==> ~(2 = 1)
                 ==> ~(2 = 0)
                 ==> 2 = (q:num))
                ==> (~(3 = 0) /\
                     ~(3 = 1) /\
                     (1 < 1 ==> ~(3 MOD 1 = 0)) /\
                     (1 < 2 ==> ~(3 MOD 2 = 0))) /\
                    ~(3 = (q:num)) [25]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ARITH_TAC),2,2,17,22,24;
                ((1 < 0 ==> ~(2 MOD 0 = 0)) /\
                 (1 < 1 ==> ~(2 MOD 1 = 0))
                 ==> ~(2 = 1)
                 ==> ~(2 = 0)
                 ==> 2 = (q:num))
                ==> (~(3 = 0) /\
                     ~(3 = 1) /\
                     (1 < 0 ==> ~(3 MOD 0 = 0)) /\
                     (1 < 1 ==> ~(3 MOD 1 = 0)) /\
                     (1 < 2 ==> ~(3 MOD 2 = 0))) /\
                    ~(3 = (q:num)) [26]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [LT]),2,2,17,22,24,25;
                ((!(n:num).
                      (n:num) < 2
                      ==> 1 < (n:num)
                      ==> ~(2 MOD (n:num) = 0))
                 ==> ~(2 = 1)
                 ==> ~(2 = 0)
                 ==> 2 = (q:num))
                ==> (~(3 = 0) /\
                     ~(3 = 1) /\
                     (!(n:num).
                          (n:num) < 3
                          ==> 1 < (n:num)
                          ==> ~(3 MOD (n:num) = 0))) /\
                    ~(3 = (q:num)) [27]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV EXPAND_CASES_CONV)),2,2,17,22,24,26;
                ((prime:num->bool) 2 ==> 2 = (q:num))
                ==> (prime:num->bool) 3 /\ ~(3 = (q:num)) [28]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [PRIME_ALT; IMP_CONJ_ALT; DIVIDES_MOD]),2,2,17,22,24,27;
                ((prime:num->bool) 2 /\
                 (num_divides:num->num->bool) 2 (n:num)
                 ==> 2 = (q:num))
                ==> ((prime:num->bool) 3 /\
                     (num_divides:num->num->bool) 3 (n:num)
                     ==> 3 = (q:num))
                ==> (F:bool) [29]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [DIVIDES_0; NOT_IMP]),2,2,17,22,24,28;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  (fun th ->
     then_ (MP_TAC (SPEC (parse_term "3") th))
       (MP_TAC (SPEC (parse_term "2") th)))),2,10,2,17,22,24,29;
              ~((n:num) = 0) [30]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_TAC),2,10,2,17,22,23;
              ~((q:num) = 1) [31]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_1]),2,10,2,17,22;
              ~((n:num) = 0) /\ ~((q:num) = 1) [32]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),2,10,2,17,22,30,31;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [DE_MORGAN_THM]),2,10,2,17,22,32;
            (p:num) = (q:num)
            ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
                (n:num) =
                ((p:num) = (q:num) /\
                 ~((n:num) = 0 \/ (q:num) = 1) /\
                 (num_divides:num->num->bool) ((q:num) EXP (k:num))
                 (n:num)) [33]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),2,10,13,17,19,21;
            ((prime:num->bool) (p:num) /\
             (num_divides:num->num->bool) (p:num) (n:num)
             ==> (p:num) = (q:num))
            ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
                (n:num) =
                ((p:num) = (q:num) /\
                 ~((n:num) = 0 \/ (q:num) = 1) /\
                 (num_divides:num->num->bool) ((q:num) EXP (k:num))
                 (n:num)) [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ANTS_TAC),2,10,13,17,19,20,33;
            (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num) =
            ((p:num) = (q:num) /\
             ~((n:num) = 0 \/ (q:num) = 1) /\
             (num_divides:num->num->bool) ((q:num) EXP (k:num)) (n:num)) [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (SPEC (parse_term "p:num")))),2,10,13,17,19,34;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC),2,10,13,17,19,35;
          ~(num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num)
          ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
              (n:num) =
              ((p:num) = (q:num) /\
               ~((n:num) = 0 \/ (q:num) = 1) /\
               (num_divides:num->num->bool) ((q:num) EXP (k:num))
               (n:num)) [36]
          proof
            assume ~(num_divides:num->num->bool) ((p:num) EXP (k:num))
                    (n:num) [37];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),2,10,13,17,37;
          (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num) =
          ((p:num) = (q:num) /\
           ~((n:num) = 0 \/ (q:num) = 1) /\
           (num_divides:num->num->bool) ((q:num) EXP (k:num)) (n:num)) [38]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "p EXP k divides n")),2,10,13,17,18,36;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [EXP; DIVIDES_1; LE_INDEX]),2,10,13,17,38;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "k = 0")),2,10,13,14,16;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),2,10,12;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "index q n")),2,10,11;
  (?(i:num).
       !(p:num) (k:num).
           (prime:num->bool) (p:num)
           ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
               (n:num) =
               ((k:num) = 0 \/ (p:num) = (q:num) /\ (k:num) <= (i:num))) =
  (!(p:num).
       (prime:num->bool) (p:num) /\
       (num_divides:num->num->bool) (p:num) (n:num)
       ==> (p:num) = (q:num)) [39]
    by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),2,3,9;
  (?(i:num).
       !(p:num) (k:num).
           (prime:num->bool) (p:num)
           ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
               (n:num) =
               (num_divides:num->num->bool) ((p:num) EXP (k:num))
               ((q:num) EXP (i:num))) =
  (!(p:num).
       (prime:num->bool) (p:num) /\
       (num_divides:num->num->bool) (p:num) (n:num)
       ==> (p:num) = (q:num)) [40]
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [DIVIDES_PRIME_EXP_LE]),2,39;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV BINDER_CONV) [PRIMEPOW_DIVISORS_EQ]),2,40;
|miz}));;

let PRIME_POWER_EXISTS_ALT = Miz3_inline.prove
 (`!n p.
         prime p
         ==> ((?i. n = p EXP i) <=>
              (!d. d divides n ==> d = 1 \/ p divides d))`,
  ("@binding:Library/prime.ml:1732:4:PRIME_POWER_EXISTS_ALT:0", {miz|!(n:num) (p:num).
    (prime:num->bool) (p:num)
    ==> (?(i:num). (n:num) = (p:num) EXP (i:num)) =
        (!(d:num).
             (num_divides:num->num->bool) (d:num) (n:num)
             ==> (d:num) = 1 \/
                 (num_divides:num->num->bool) (p:num) (d:num)) [1]
proof
  !(n:num) (p:num).
      (prime:num->bool) (p:num)
      ==> (!(p':num).
               (prime:num->bool) (p':num) /\
               (num_divides:num->num->bool) (p':num) (n:num)
               ==> (p':num) = (p:num)) =
          (!(d:num).
               (num_divides:num->num->bool) (d:num) (n:num)
               ==> (d:num) = 1 \/
                   (num_divides:num->num->bool) (p:num) (d:num)) [2]
    by MESON_TAC [DIVIDES_TRANS; DIVIDES_PRIME_PRIME; PRIME_FACTOR; PRIME_1];
qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [PRIME_POWER_EXISTS]),2;
|miz}));;

let PRIME_FACTORIZATION_ALT = Miz3_inline.prove
 (`!n. ~(n = 0) ==> nproduct {p | prime p} (\p. p EXP index p n) = n`,
  ("@binding:Library/prime.ml:1740:4:PRIME_FACTORIZATION_ALT:0", {miz|!(n:num).
    ~((n:num) = 0)
    ==> (nproduct:(num->bool)->(num->num)->num)
        {(p:num) | (prime:num->bool) (p:num)}
        (\(p:num). (p:num) EXP (index:num->num->num) (p:num) (n:num)) =
        (n:num) [1]
proof
  !(p:num).
      (prime:num->bool) (p:num)
      ==> ~((p:num) = 0)
      ==> (nproduct:(num->bool)->(num->num)->num)
          {(p:num) | (prime:num->bool) (p:num)}
          (\(p':num).
               (p':num) EXP (index:num->num->num) (p':num) (p:num)) =
          (p:num) [2]
  proof
    let p be num;
    ~((p:num) = 0)
    ==> (prime:num->bool) (p:num)
    ==> (nproduct:(num->bool)->(num->num)->num)
        {(p:num) | (prime:num->bool) (p:num)}
        (\(p':num).
             (p':num) EXP (index:num->num->num) (p':num) (p:num)) =
        (p:num) [3]
    proof
      assume ~((p:num) = 0) [4];
      assume (prime:num->bool) (p:num) [5];
      (nproduct:(num->bool)->(num->num)->num)
      {(p:num) | (prime:num->bool) (p:num)}
      (\(p':num). if (p':num) = (p:num) then (p':num) else 1) =
      (p:num) [6] by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC
  [IN_ELIM_THM;
  REWRITE_RULE [GSYM nproduct; NEUTRAL_MUL]
    (MATCH_MP ITERATE_DELTA MONOIDAL_MUL)]),5,4;
      (nproduct:(num->bool)->(num->num)->num)
      {(p:num) | (prime:num->bool) (p:num)}
      (\(p':num). if (p:num) = (p':num) then (p':num) else 1) =
      (p:num) [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [EQ_SYM_EQ]),5,4,6;
      (nproduct:(num->bool)->(num->num)->num)
      {(p:num) | (prime:num->bool) (p:num)}
      (\(p':num). (p':num) EXP (if (p:num) = (p':num) then 1 else 0)) =
      (p:num) [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [COND_RAND; EXP; EXP_1]),5,4,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [INDEX_PRIME]),5,4,8;
  qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT DISCH_TAC),3;
  (((!) :(num->bool)->bool)
   (\(m :num).
    (((!) :(num->bool)->bool)
     (\(n :num).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((==>) :bool->bool->bool)
            (((~) :bool->bool)
             ((((=) :num->num->bool) (m :num))
              ((NUMERAL :num->num) (_0 :num)))))
           ((((=) :num->num->bool)
             (((nproduct :(num->bool)->(num->num)->num)
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(p :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     ((prime :num->bool) (p :num))) (p :num)))))))
              (\(p :num).
               ((((EXP) :num->num->num) (p :num))
                (((index :num->num->num) (p :num)) (m :num))))))
            (m :num))))
         ((((==>) :bool->bool->bool)
           (((~) :bool->bool)
            ((((=) :num->num->bool) (n :num))
             ((NUMERAL :num->num) (_0 :num)))))
          ((((=) :num->num->bool)
            (((nproduct :(num->bool)->(num->num)->num)
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(p :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((prime :num->bool) (p :num))) (p :num)))))))
             (\(p :num).
              ((((EXP) :num->num->num) (p :num))
               (((index :num->num->num) (p :num)) (n :num))))))
           (n :num)))))
       ((((==>) :bool->bool->bool)
         ((((/\) :bool->bool->bool)
           (((~) :bool->bool)
            ((((=) :num->num->bool) (m :num))
             ((NUMERAL :num->num) (_0 :num)))))
          (((~) :bool->bool)
           ((((=) :num->num->bool) (n :num))
            ((NUMERAL :num->num) (_0 :num))))))
        ((((=) :num->num->bool)
          (((nproduct :(num->bool)->(num->num)->num)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(p :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((prime :num->bool) (p :num))) (p :num)))))))
           (\(p :num).
            ((((EXP) :num->num->num) (p :num))
             (((index :num->num->num) (p :num))
              ((((*) :num->num->num) (m :num)) (n :num)))))))
         ((((*) :num->num->num) (m :num)) (n :num))))))))) [9]
  proof
    let m n be num;
    ((((==>) :bool->bool->bool)
      (((~) :bool->bool)
       ((((=) :num->num->bool) (n :num))
        ((NUMERAL :num->num) (_0 :num)))))
     ((((==>) :bool->bool->bool)
       (((~) :bool->bool)
        ((((=) :num->num->bool) (m :num))
         ((NUMERAL :num->num) (_0 :num)))))
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((==>) :bool->bool->bool)
            (((~) :bool->bool)
             ((((=) :num->num->bool) (m :num))
              ((NUMERAL :num->num) (_0 :num)))))
           ((((=) :num->num->bool)
             (((nproduct :(num->bool)->(num->num)->num)
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(p :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     ((prime :num->bool) (p :num))) (p :num)))))))
              (\(p :num).
               ((((EXP) :num->num->num) (p :num))
                (((index :num->num->num) (p :num)) (m :num))))))
            (m :num))))
         ((((==>) :bool->bool->bool)
           (((~) :bool->bool)
            ((((=) :num->num->bool) (n :num))
             ((NUMERAL :num->num) (_0 :num)))))
          ((((=) :num->num->bool)
            (((nproduct :(num->bool)->(num->num)->num)
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(p :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((prime :num->bool) (p :num))) (p :num)))))))
             (\(p :num).
              ((((EXP) :num->num->num) (p :num))
               (((index :num->num->num) (p :num)) (n :num))))))
           (n :num)))))
       ((((=) :num->num->bool)
         (((nproduct :(num->bool)->(num->num)->num)
           ((GSPEC :(num->bool)->num->bool)
            (\(v :num).
             (((?) :(num->bool)->bool)
              (\(p :num).
               ((((SETSPEC :num->bool->num->bool) (v :num))
                 ((prime :num->bool) (p :num))) (p :num)))))))
          (\(p :num).
           ((((EXP) :num->num->num) (p :num))
            (((index :num->num->num) (p :num))
             ((((*) :num->num->num) (m :num)) (n :num)))))))
        ((((*) :num->num->num) (m :num)) (n :num)))))) [10]
    proof
      assume ~((n:num) = 0) [11];
      assume ~((m:num) = 0) [12];
      (FINITE:(num->bool)->bool)
      {(x:num) | (prime:num->bool) (x:num) /\
                 ~((x:num) = 1 \/
                   (x:num) = 1 \/
                   ~(num_divides:num->num->bool) (x:num) (m:num))} /\
      (FINITE:(num->bool)->bool)
      {(x:num) | (prime:num->bool) (x:num) /\
                 ~((x:num) = 1 \/
                   (x:num) = 1 \/
                   ~(num_divides:num->num->bool) (x:num) (n:num))} [13]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [DE_MORGAN_THM; CONJ_ASSOC; FINITE_SPECIAL_DIVISORS]),12,11;
      ((((/\) :bool->bool->bool)
        ((FINITE :(num->bool)->bool)
         ((GSPEC :(num->bool)->num->bool)
          (\(v :num).
           (((?) :(num->bool)->bool)
            (\(x :num).
             ((((SETSPEC :num->bool->num->bool) (v :num))
               ((((/\) :bool->bool->bool)
                 ((((IN) :num->(num->bool)->bool) (x :num))
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(num->bool)->bool)
                     (\(p :num).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        ((prime :num->bool) (p :num))) (p :num))))))))
                (((~) :bool->bool)
                 ((((=) :num->num->bool)
                   ((((EXP) :num->num->num) (x :num))
                    (((index :num->num->num) (x :num)) (m :num))))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
              (x :num))))))))
       ((FINITE :(num->bool)->bool)
        ((GSPEC :(num->bool)->num->bool)
         (\(v :num).
          (((?) :(num->bool)->bool)
           (\(x :num).
            ((((SETSPEC :num->bool->num->bool) (v :num))
              ((((/\) :bool->bool->bool)
                ((((IN) :num->(num->bool)->bool) (x :num))
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(p :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       ((prime :num->bool) (p :num))) (p :num))))))))
               (((~) :bool->bool)
                ((((=) :num->num->bool)
                  ((((EXP) :num->num->num) (x :num))
                   (((index :num->num->num) (x :num)) (n :num))))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
             (x :num)))))))) [14]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [IN_ELIM_THM; EXP_EQ_1; INDEX_EQ_0]),12,11,13;
      !(x:num).
          (x:num) IN {(p:num) | (prime:num->bool) (p:num)}
          ==> (\(x:num).
                   (x:num) EXP (index:num->num->num) (x:num) (m:num) *
                   (x:num) EXP (index:num->num->num) (x:num) (n:num))
              (x:num) =
              (\(p:num).
                   (p:num) EXP
                   (index:num->num->num) (p:num) ((m:num) * (n:num)))
              (x:num) [15]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [IN_ELIM_THM; INDEX_MUL; EXP_ADD])),12,11;
      ((((=) :num->num->bool)
        (((nproduct :(num->bool)->(num->num)->num)
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(p :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((prime :num->bool) (p :num))) (p :num)))))))
         (\(x :num).
          ((((*) :num->num->num)
            ((((EXP) :num->num->num) (x :num))
             (((index :num->num->num) (x :num)) (m :num))))
           ((((EXP) :num->num->num) (x :num))
            (((index :num->num->num) (x :num)) (n :num)))))))
       (((nproduct :(num->bool)->(num->num)->num)
         ((GSPEC :(num->bool)->num->bool)
          (\(v :num).
           (((?) :(num->bool)->bool)
            (\(p :num).
             ((((SETSPEC :num->bool->num->bool) (v :num))
               ((prime :num->bool) (p :num))) (p :num)))))))
        (\(p :num).
         ((((EXP) :num->num->num) (p :num))
          (((index :num->num->num) (p :num))
           ((((*) :num->num->num) (m :num)) (n :num))))))) [16]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (REWRITE_RULE [GSYM nproduct] (MATCH_MP ITERATE_EQ MONOIDAL_MUL))),12,11,15;
      ((((==>) :bool->bool->bool)
        ((((=) :num->num->bool)
          (((nproduct :(num->bool)->(num->num)->num)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(p :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((prime :num->bool) (p :num))) (p :num)))))))
           (\(x :num).
            ((((*) :num->num->num)
              ((((EXP) :num->num->num) (x :num))
               (((index :num->num->num) (x :num)) (m :num))))
             ((((EXP) :num->num->num) (x :num))
              (((index :num->num->num) (x :num)) (n :num)))))))
         ((((*) :num->num->num)
           (((nproduct :(num->bool)->(num->num)->num)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(p :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((prime :num->bool) (p :num))) (p :num)))))))
            (\(p :num).
             ((((EXP) :num->num->num) (p :num))
              (((index :num->num->num) (p :num)) (m :num))))))
          (((nproduct :(num->bool)->(num->num)->num)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(p :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((prime :num->bool) (p :num))) (p :num)))))))
           (\(p :num).
            ((((EXP) :num->num->num) (p :num))
             (((index :num->num->num) (p :num)) (n :num))))))))
       ((((=) :num->num->bool)
         ((((*) :num->num->num)
           (((nproduct :(num->bool)->(num->num)->num)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(p :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((prime :num->bool) (p :num))) (p :num)))))))
            (\(p :num).
             ((((EXP) :num->num->num) (p :num))
              (((index :num->num->num) (p :num)) (m :num))))))
          (((nproduct :(num->bool)->(num->num)->num)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(p :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((prime :num->bool) (p :num))) (p :num)))))))
           (\(p :num).
            ((((EXP) :num->num->num) (p :num))
             (((index :num->num->num) (p :num)) (n :num)))))))
        (((nproduct :(num->bool)->(num->num)->num)
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(p :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((prime :num->bool) (p :num))) (p :num)))))))
         (\(p :num).
          ((((EXP) :num->num->num) (p :num))
           (((index :num->num->num) (p :num))
            ((((*) :num->num->num) (m :num)) (n :num)))))))) [17]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),12,11,16;
      ((((==>) :bool->bool->bool)
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((FINITE :(num->bool)->bool)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(x :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(p :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((prime :num->bool) (p :num))) (p :num))))))))
                    (((~) :bool->bool)
                     ((((=) :num->num->bool)
                       ((((EXP) :num->num->num) (x :num))
                        (((index :num->num->num) (x :num)) (m :num))))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))) (x :num))))))))
           ((FINITE :(num->bool)->bool)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(x :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(p :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           ((prime :num->bool) (p :num))) (p :num))))))))
                   (((~) :bool->bool)
                    ((((=) :num->num->bool)
                      ((((EXP) :num->num->num) (x :num))
                       (((index :num->num->num) (x :num)) (n :num))))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 (x :num)))))))))
         ((((=) :num->num->bool)
           (((nproduct :(num->bool)->(num->num)->num)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(p :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((prime :num->bool) (p :num))) (p :num)))))))
            (\(x :num).
             ((((*) :num->num->num)
               ((((EXP) :num->num->num) (x :num))
                (((index :num->num->num) (x :num)) (m :num))))
              ((((EXP) :num->num->num) (x :num))
               (((index :num->num->num) (x :num)) (n :num)))))))
          ((((*) :num->num->num)
            (((nproduct :(num->bool)->(num->num)->num)
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(p :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((prime :num->bool) (p :num))) (p :num)))))))
             (\(p :num).
              ((((EXP) :num->num->num) (p :num))
               (((index :num->num->num) (p :num)) (m :num))))))
           (((nproduct :(num->bool)->(num->num)->num)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(p :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((prime :num->bool) (p :num))) (p :num)))))))
            (\(p :num).
             ((((EXP) :num->num->num) (p :num))
              (((index :num->num->num) (p :num)) (n :num)))))))))
       ((((=) :num->num->bool)
         ((((*) :num->num->num)
           (((nproduct :(num->bool)->(num->num)->num)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(p :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((prime :num->bool) (p :num))) (p :num)))))))
            (\(p :num).
             ((((EXP) :num->num->num) (p :num))
              (((index :num->num->num) (p :num)) (m :num))))))
          (((nproduct :(num->bool)->(num->num)->num)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(p :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((prime :num->bool) (p :num))) (p :num)))))))
           (\(p :num).
            ((((EXP) :num->num->num) (p :num))
             (((index :num->num->num) (p :num)) (n :num)))))))
        (((nproduct :(num->bool)->(num->num)->num)
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(p :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((prime :num->bool) (p :num))) (p :num)))))))
         (\(p :num).
          ((((EXP) :num->num->num) (p :num))
           (((index :num->num->num) (p :num))
            ((((*) :num->num->num) (m :num)) (n :num)))))))) [18]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (ANTS_TAC),12,11,14,17;
      ((((==>) :bool->bool->bool)
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((FINITE :(num->bool)->bool)
             ((((support :(num->num->num)->(num->num)->(num->bool)->num->bool)
                ((*) :num->num->num))
               (\(p :num).
                ((((EXP) :num->num->num) (p :num))
                 (((index :num->num->num) (p :num)) (m :num)))))
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(p :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((prime :num->bool) (p :num))) (p :num)))))))))
           ((FINITE :(num->bool)->bool)
            ((((support :(num->num->num)->(num->num)->(num->bool)->num->bool)
               ((*) :num->num->num))
              (\(p :num).
               ((((EXP) :num->num->num) (p :num))
                (((index :num->num->num) (p :num)) (n :num)))))
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(p :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((prime :num->bool) (p :num))) (p :num))))))))))
         ((((=) :num->num->bool)
           (((nproduct :(num->bool)->(num->num)->num)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(p :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((prime :num->bool) (p :num))) (p :num)))))))
            (\(x :num).
             ((((*) :num->num->num)
               ((\(p :num).
                 ((((EXP) :num->num->num) (p :num))
                  (((index :num->num->num) (p :num)) (m :num))))
                (x :num)))
              ((\(p :num).
                ((((EXP) :num->num->num) (p :num))
                 (((index :num->num->num) (p :num)) (n :num))))
               (x :num))))))
          ((((*) :num->num->num)
            (((nproduct :(num->bool)->(num->num)->num)
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(p :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((prime :num->bool) (p :num))) (p :num)))))))
             (\(p :num).
              ((((EXP) :num->num->num) (p :num))
               (((index :num->num->num) (p :num)) (m :num))))))
           (((nproduct :(num->bool)->(num->num)->num)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(p :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((prime :num->bool) (p :num))) (p :num)))))))
            (\(p :num).
             ((((EXP) :num->num->num) (p :num))
              (((index :num->num->num) (p :num)) (n :num)))))))))
       ((((=) :num->num->bool)
         ((((*) :num->num->num)
           (((nproduct :(num->bool)->(num->num)->num)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(p :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((prime :num->bool) (p :num))) (p :num)))))))
            (\(p :num).
             ((((EXP) :num->num->num) (p :num))
              (((index :num->num->num) (p :num)) (m :num))))))
          (((nproduct :(num->bool)->(num->num)->num)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(p :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((prime :num->bool) (p :num))) (p :num)))))))
           (\(p :num).
            ((((EXP) :num->num->num) (p :num))
             (((index :num->num->num) (p :num)) (n :num)))))))
        (((nproduct :(num->bool)->(num->num)->num)
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(p :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((prime :num->bool) (p :num))) (p :num)))))))
         (\(p :num).
          ((((EXP) :num->num->num) (p :num))
           (((index :num->num->num) (p :num))
            ((((*) :num->num->num) (m :num)) (n :num)))))))) [19]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [support; NEUTRAL_MUL])),12,11,18;
      ((((=) :num->num->bool)
        ((((*) :num->num->num)
          (((nproduct :(num->bool)->(num->num)->num)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(p :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((prime :num->bool) (p :num))) (p :num)))))))
           (\(p :num).
            ((((EXP) :num->num->num) (p :num))
             (((index :num->num->num) (p :num)) (m :num))))))
         (((nproduct :(num->bool)->(num->num)->num)
           ((GSPEC :(num->bool)->num->bool)
            (\(v :num).
             (((?) :(num->bool)->bool)
              (\(p :num).
               ((((SETSPEC :num->bool->num->bool) (v :num))
                 ((prime :num->bool) (p :num))) (p :num)))))))
          (\(p :num).
           ((((EXP) :num->num->num) (p :num))
            (((index :num->num->num) (p :num)) (n :num)))))))
       (((nproduct :(num->bool)->(num->num)->num)
         ((GSPEC :(num->bool)->num->bool)
          (\(v :num).
           (((?) :(num->bool)->bool)
            (\(p :num).
             ((((SETSPEC :num->bool->num->bool) (v :num))
               ((prime :num->bool) (p :num))) (p :num)))))))
        (\(p :num).
         ((((EXP) :num->num->num) (p :num))
          (((index :num->num->num) (p :num))
           ((((*) :num->num->num) (m :num)) (n :num))))))) [20]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (W
  ((o)
     ((o)
        ((o) MP_TAC
           (PART_MATCH ((o) rand rand)
              (REWRITE_RULE [GSYM nproduct]
                 (MATCH_MP ITERATE_OP_GEN MONOIDAL_MUL)))) lhand) snd)),12,11,19;
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((=) :num->num->bool)
            (((nproduct :(num->bool)->(num->num)->num)
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(p :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((prime :num->bool) (p :num))) (p :num)))))))
             (\(p :num).
              ((((EXP) :num->num->num) (p :num))
               (((index :num->num->num) (p :num)) (m :num))))))
           (m :num)))
         ((((=) :num->num->bool)
           (((nproduct :(num->bool)->(num->num)->num)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(p :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((prime :num->bool) (p :num))) (p :num)))))))
            (\(p :num).
             ((((EXP) :num->num->num) (p :num))
              (((index :num->num->num) (p :num)) (n :num))))))
          (n :num))))
       ((((=) :num->num->bool)
         (((nproduct :(num->bool)->(num->num)->num)
           ((GSPEC :(num->bool)->num->bool)
            (\(v :num).
             (((?) :(num->bool)->bool)
              (\(p :num).
               ((((SETSPEC :num->bool->num->bool) (v :num))
                 ((prime :num->bool) (p :num))) (p :num)))))))
          (\(p :num).
           ((((EXP) :num->num->num) (p :num))
            (((index :num->num->num) (p :num))
             ((((*) :num->num->num) (m :num)) (n :num)))))))
        ((((*) :num->num->num) (m :num)) (n :num)))) [21]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (MESON [] (parse_term "x * y = z ==> x = m /\\ y = n ==> z = m * n"))),12,11,20;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),12,11,21;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th))),10;
  ((((/\) :bool->bool->bool)
    (((!) :(num->bool)->bool)
     (\(p :num).
      ((((==>) :bool->bool->bool) ((prime :num->bool) (p :num)))
       ((((==>) :bool->bool->bool)
         (((~) :bool->bool)
          ((((=) :num->num->bool) (p :num))
           ((NUMERAL :num->num) (_0 :num)))))
        ((((=) :num->num->bool)
          (((nproduct :(num->bool)->(num->num)->num)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(p :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((prime :num->bool) (p :num))) (p :num)))))))
           (\(p' :num).
            ((((EXP) :num->num->num) (p' :num))
             (((index :num->num->num) (p' :num)) (p :num))))))
         (p :num)))))))
   (((!) :(num->bool)->bool)
    (\(m :num).
     (((!) :(num->bool)->bool)
      (\(n :num).
       ((((==>) :bool->bool->bool)
         ((((/\) :bool->bool->bool)
           ((((==>) :bool->bool->bool)
             (((~) :bool->bool)
              ((((=) :num->num->bool) (m :num))
               ((NUMERAL :num->num) (_0 :num)))))
            ((((=) :num->num->bool)
              (((nproduct :(num->bool)->(num->num)->num)
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(p :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      ((prime :num->bool) (p :num))) (p :num)))))))
               (\(p :num).
                ((((EXP) :num->num->num) (p :num))
                 (((index :num->num->num) (p :num)) (m :num))))))
             (m :num))))
          ((((==>) :bool->bool->bool)
            (((~) :bool->bool)
             ((((=) :num->num->bool) (n :num))
              ((NUMERAL :num->num) (_0 :num)))))
           ((((=) :num->num->bool)
             (((nproduct :(num->bool)->(num->num)->num)
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(p :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     ((prime :num->bool) (p :num))) (p :num)))))))
              (\(p :num).
               ((((EXP) :num->num->num) (p :num))
                (((index :num->num->num) (p :num)) (n :num))))))
            (n :num)))))
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((~) :bool->bool)
             ((((=) :num->num->bool) (m :num))
              ((NUMERAL :num->num) (_0 :num)))))
           (((~) :bool->bool)
            ((((=) :num->num->bool) (n :num))
             ((NUMERAL :num->num) (_0 :num))))))
         ((((=) :num->num->bool)
           (((nproduct :(num->bool)->(num->num)->num)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(p :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((prime :num->bool) (p :num))) (p :num)))))))
            (\(p :num).
             ((((EXP) :num->num->num) (p :num))
              (((index :num->num->num) (p :num))
               ((((*) :num->num->num) (m :num)) (n :num)))))))
          ((((*) :num->num->num) (m :num)) (n :num)))))))))) [22]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,9;
  ((((/\) :bool->bool->bool)
    ((((=) :num->num->bool)
      (((nproduct :(num->bool)->(num->num)->num)
        ((GSPEC :(num->bool)->num->bool)
         (\(v :num).
          (((?) :(num->bool)->bool)
           (\(p :num).
            ((((SETSPEC :num->bool->num->bool) (v :num))
              ((prime :num->bool) (p :num))) (p :num)))))))
       (\(p :num). ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
   ((((/\) :bool->bool->bool)
     (((!) :(num->bool)->bool)
      (\(p :num).
       ((((==>) :bool->bool->bool) ((prime :num->bool) (p :num)))
        ((((==>) :bool->bool->bool)
          (((~) :bool->bool)
           ((((=) :num->num->bool) (p :num))
            ((NUMERAL :num->num) (_0 :num)))))
         ((((=) :num->num->bool)
           (((nproduct :(num->bool)->(num->num)->num)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(p :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((prime :num->bool) (p :num))) (p :num)))))))
            (\(p' :num).
             ((((EXP) :num->num->num) (p' :num))
              (((index :num->num->num) (p' :num)) (p :num))))))
          (p :num)))))))
    (((!) :(num->bool)->bool)
     (\(m :num).
      (((!) :(num->bool)->bool)
       (\(n :num).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((==>) :bool->bool->bool)
              (((~) :bool->bool)
               ((((=) :num->num->bool) (m :num))
                ((NUMERAL :num->num) (_0 :num)))))
             ((((=) :num->num->bool)
               (((nproduct :(num->bool)->(num->num)->num)
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(p :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       ((prime :num->bool) (p :num))) (p :num)))))))
                (\(p :num).
                 ((((EXP) :num->num->num) (p :num))
                  (((index :num->num->num) (p :num)) (m :num))))))
              (m :num))))
           ((((==>) :bool->bool->bool)
             (((~) :bool->bool)
              ((((=) :num->num->bool) (n :num))
               ((NUMERAL :num->num) (_0 :num)))))
            ((((=) :num->num->bool)
              (((nproduct :(num->bool)->(num->num)->num)
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(p :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      ((prime :num->bool) (p :num))) (p :num)))))))
               (\(p :num).
                ((((EXP) :num->num->num) (p :num))
                 (((index :num->num->num) (p :num)) (n :num))))))
             (n :num)))))
         ((((==>) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             (((~) :bool->bool)
              ((((=) :num->num->bool) (m :num))
               ((NUMERAL :num->num) (_0 :num)))))
            (((~) :bool->bool)
             ((((=) :num->num->bool) (n :num))
              ((NUMERAL :num->num) (_0 :num))))))
          ((((=) :num->num->bool)
            (((nproduct :(num->bool)->(num->num)->num)
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(p :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((prime :num->bool) (p :num))) (p :num)))))))
             (\(p :num).
              ((((EXP) :num->num->num) (p :num))
               (((index :num->num->num) (p :num))
                ((((*) :num->num->num) (m :num)) (n :num)))))))
           ((((*) :num->num->num) (m :num)) (n :num))))))))))) [23] by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [REWRITE_RULE [GSYM nproduct; NEUTRAL_MUL]
     (MATCH_MP ITERATE_EQ_NEUTRAL MONOIDAL_MUL)]),22;
  ((((/\) :bool->bool->bool)
    ((((==>) :bool->bool->bool)
      (((~) :bool->bool)
       ((((=) :num->num->bool) ((NUMERAL :num->num) (_0 :num)))
        ((NUMERAL :num->num) (_0 :num)))))
     ((((=) :num->num->bool)
       (((nproduct :(num->bool)->(num->num)->num)
         ((GSPEC :(num->bool)->num->bool)
          (\(v :num).
           (((?) :(num->bool)->bool)
            (\(p :num).
             ((((SETSPEC :num->bool->num->bool) (v :num))
               ((prime :num->bool) (p :num))) (p :num)))))))
        (\(p :num).
         ((((EXP) :num->num->num) (p :num))
          (((index :num->num->num) (p :num))
           ((NUMERAL :num->num) (_0 :num)))))))
      ((NUMERAL :num->num) (_0 :num)))))
   ((((/\) :bool->bool->bool)
     ((((==>) :bool->bool->bool)
       (((~) :bool->bool)
        ((((=) :num->num->bool)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
         ((NUMERAL :num->num) (_0 :num)))))
      ((((=) :num->num->bool)
        (((nproduct :(num->bool)->(num->num)->num)
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(p :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((prime :num->bool) (p :num))) (p :num)))))))
         (\(p :num).
          ((((EXP) :num->num->num) (p :num))
           (((index :num->num->num) (p :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
    ((((/\) :bool->bool->bool)
      (((!) :(num->bool)->bool)
       (\(p :num).
        ((((==>) :bool->bool->bool) ((prime :num->bool) (p :num)))
         ((((==>) :bool->bool->bool)
           (((~) :bool->bool)
            ((((=) :num->num->bool) (p :num))
             ((NUMERAL :num->num) (_0 :num)))))
          ((((=) :num->num->bool)
            (((nproduct :(num->bool)->(num->num)->num)
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(p :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((prime :num->bool) (p :num))) (p :num)))))))
             (\(p' :num).
              ((((EXP) :num->num->num) (p' :num))
               (((index :num->num->num) (p' :num)) (p :num))))))
           (p :num)))))))
     (((!) :(num->bool)->bool)
      (\(m :num).
       (((!) :(num->bool)->bool)
        (\(n :num).
         ((((==>) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             ((((==>) :bool->bool->bool)
               (((~) :bool->bool)
                ((((=) :num->num->bool) (m :num))
                 ((NUMERAL :num->num) (_0 :num)))))
              ((((=) :num->num->bool)
                (((nproduct :(num->bool)->(num->num)->num)
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(num->bool)->bool)
                     (\(p :num).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        ((prime :num->bool) (p :num))) (p :num)))))))
                 (\(p :num).
                  ((((EXP) :num->num->num) (p :num))
                   (((index :num->num->num) (p :num)) (m :num))))))
               (m :num))))
            ((((==>) :bool->bool->bool)
              (((~) :bool->bool)
               ((((=) :num->num->bool) (n :num))
                ((NUMERAL :num->num) (_0 :num)))))
             ((((=) :num->num->bool)
               (((nproduct :(num->bool)->(num->num)->num)
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(p :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       ((prime :num->bool) (p :num))) (p :num)))))))
                (\(p :num).
                 ((((EXP) :num->num->num) (p :num))
                  (((index :num->num->num) (p :num)) (n :num))))))
              (n :num)))))
          ((((==>) :bool->bool->bool)
            (((~) :bool->bool)
             ((((=) :num->num->bool)
               ((((*) :num->num->num) (m :num)) (n :num)))
              ((NUMERAL :num->num) (_0 :num)))))
           ((((=) :num->num->bool)
             (((nproduct :(num->bool)->(num->num)->num)
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(p :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     ((prime :num->bool) (p :num))) (p :num)))))))
              (\(p :num).
               ((((EXP) :num->num->num) (p :num))
                (((index :num->num->num) (p :num))
                 ((((*) :num->num->num) (m :num)) (n :num)))))))
            ((((*) :num->num->num) (m :num)) (n :num)))))))))))) [24]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INDEX_0; INDEX_1; MULT_EQ_0; ARITH_EQ; DE_MORGAN_THM; EXP]),23;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC COMPLETE_FACTOR_INDUCT),24;
|miz}));;

let PRIME_FACTORIZATION = Miz3_inline.prove
 (`!n. ~(n = 0)
       ==> nproduct {p | prime p /\ p divides n} (\p. p EXP index p n) = n`,
  ("@binding:Library/prime.ml:1767:4:PRIME_FACTORIZATION:0", {miz|!(n:num).
    ~((n:num) = 0)
    ==> (nproduct:(num->bool)->(num->num)->num)
        {(p:num) | (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (n:num)}
        (\(p:num). (p:num) EXP (index:num->num->num) (p:num) (n:num)) =
        (n:num) [1]
proof
  let n be num;
  assume ~((n:num) = 0) [2];
  {(p:num) | (prime:num->bool) (p:num) /\
             (num_divides:num->num->bool) (p:num) (n:num)} SUBSET
  {(p:num) | (prime:num->bool) (p:num)} [3] by SET_TAC [];
  ((((/\) :bool->bool->bool)
    ((((SUBSET) :(num->bool)->(num->bool)->bool)
      ((GSPEC :(num->bool)->num->bool)
       (\(v :num).
        (((?) :(num->bool)->bool)
         (\(p :num).
          ((((SETSPEC :num->bool->num->bool) (v :num))
            ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
             (((num_divides :num->num->bool) (p :num)) (n :num))))
           (p :num)))))))
     ((GSPEC :(num->bool)->num->bool)
      (\(v :num).
       (((?) :(num->bool)->bool)
        (\(p :num).
         ((((SETSPEC :num->bool->num->bool) (v :num))
           ((prime :num->bool) (p :num))) (p :num))))))))
   (((!) :(num->bool)->bool)
    (\(x :num).
     ((((==>) :bool->bool->bool)
       ((((/\) :bool->bool->bool)
         ((((IN) :num->(num->bool)->bool) (x :num))
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(p :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((prime :num->bool) (p :num))) (p :num))))))))
        (((~) :bool->bool)
         ((((IN) :num->(num->bool)->bool) (x :num))
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(p :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((((/\) :bool->bool->bool)
                  ((prime :num->bool) (p :num)))
                 (((num_divides :num->num->bool) (p :num)) (n :num))))
               (p :num))))))))))
      ((((=) :num->num->bool)
        ((\(p :num).
          ((((EXP) :num->num->num) (p :num))
           (((index :num->num->num) (p :num)) (n :num)))) (x :num)))
       ((neutral :(num->num->num)->num) ((*) :num->num->num))))))) [4]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [IN_ELIM_THM; IMP_CONJ; NEUTRAL_MUL; EXP_EQ_1; INDEX_EQ_0])),3;
  (iterate:(num->num->num)->(num->bool)->(num->num)->num)
  ((*):num->num->num)
  {(p:num) | (prime:num->bool) (p:num)}
  (\(p:num). (p:num) EXP (index:num->num->num) (p:num) (n:num)) =
  (iterate:(num->num->num)->(num->bool)->(num->num)->num)
  ((*):num->num->num)
  {(p:num) | (prime:num->bool) (p:num) /\
             (num_divides:num->num->bool) (p:num) (n:num)}
  (\(p:num). (p:num) EXP (index:num->num->num) (p:num) (n:num)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (MATCH_MP ITERATE_SUPERSET MONOIDAL_MUL)),4;
  (nproduct:(num->bool)->(num->num)->num)
  {(p:num) | (prime:num->bool) (p:num)}
  (\(p:num). (p:num) EXP (index:num->num->num) (p:num) (n:num)) =
  (nproduct:(num->bool)->(num->num)->num)
  {(p:num) | (prime:num->bool) (p:num) /\
             (num_divides:num->num->bool) (p:num) (n:num)}
  (\(p:num). (p:num) EXP (index:num->num->num) (p:num) (n:num)) [6]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [nproduct]),5;
  (nproduct:(num->bool)->(num->num)->num)
  {(p:num) | (prime:num->bool) (p:num) /\
             (num_divides:num->num->bool) (p:num) (n:num)}
  (\(p:num). (p:num) EXP (index:num->num->num) (p:num) (n:num)) =
  (nproduct:(num->bool)->(num->num)->num)
  {(p:num) | (prime:num->bool) (p:num)}
  (\(p:num). (p:num) EXP (index:num->num->num) (p:num) (n:num)) [7]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC SYM_CONV),6;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM
  (fun th ->
     GEN_REWRITE_TAC RAND_CONV [SYM (MATCH_MP PRIME_FACTORIZATION_ALT th)])),2,7;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Least common multiples.                                                   *)
(* ------------------------------------------------------------------------- *)

let lcm = Miz3_inline.prove
 (`lcm(m,n) = if m * n = 0 then 0 else (m * n) DIV gcd(m,n)`,
  ("@binding:Library/prime.ml:1782:4:lcm:0", {miz|parameter m n be num;
(num_lcm:num#num->num) ((m:num),(n:num)) =
(if (m:num) * (n:num) = 0
 then 0
 else ((m:num) * (n:num)) DIV (num_gcd:num#num->num) ((m:num),(n:num))) [1]
proof
  (int_mul:int->int->int) ((int_of_num:num->int)(m:num))
  ((int_of_num:num->int)(n:num)) =
  (int_of_num:num->int)0
  ==> (int_of_num:num->int)0 =
      (int_of_num:num->int)(if (T:bool)
                            then 0
                            else ((m:num) * (n:num)) DIV
                                 (num_gcd:num#num->num)
                                 ((m:num),(n:num))) [2]
  proof
    assume (int_mul:int->int->int) ((int_of_num:num->int)(m:num))
           ((int_of_num:num->int)(n:num)) =
           (int_of_num:num->int)0 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
  ~((int_mul:int->int->int) ((int_of_num:num->int)(m:num))
    ((int_of_num:num->int)(n:num)) =
    (int_of_num:num->int)0)
  ==> (int_abs:int->int)
      ((int_mul:int->int->int) ((int_of_num:num->int)(m:num))
      ((int_of_num:num->int)(n:num))) div
      (int_gcd:int#int->int)
      ((int_of_num:num->int)(m:num),(int_of_num:num->int)(n:num)) =
      (int_of_num:num->int)(if (F:bool)
                            then 0
                            else ((m:num) * (n:num)) DIV
                                 (num_gcd:num#num->num)
                                 ((m:num),(n:num))) [4]
  proof
    assume ~((int_mul:int->int->int) ((int_of_num:num->int)(m:num))
             ((int_of_num:num->int)(n:num)) =
             (int_of_num:num->int)0) [5];
    (int_abs:int->int)
    ((int_mul:int->int->int) ((int_of_num:num->int)(m:num))
    ((int_of_num:num->int)(n:num))) div
    (int_gcd:int#int->int)
    ((int_of_num:num->int)(m:num),(int_of_num:num->int)(n:num)) =
    (int_of_num:num->int)(((m:num) * (n:num)) DIV
                          (num_gcd:num#num->num) ((m:num),(n:num))) [6]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [INT_OF_NUM_MUL; INT_OF_NUM_DIV; INT_ABS_NUM; GSYM NUM_GCD]),5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),5,6;
  (if (int_mul:int->int->int) ((int_of_num:num->int)(m:num))
      ((int_of_num:num->int)(n:num)) =
      (int_of_num:num->int)0
   then (int_of_num:num->int)0
   else (int_abs:int->int)
        ((int_mul:int->int->int) ((int_of_num:num->int)(m:num))
        ((int_of_num:num->int)(n:num))) div
        (int_gcd:int#int->int)
        ((int_of_num:num->int)(m:num),(int_of_num:num->int)(n:num))) =
  (int_of_num:num->int)(if (int_mul:int->int->int)
                           ((int_of_num:num->int)(m:num))
                           ((int_of_num:num->int)(n:num)) =
                           (int_of_num:num->int)0
                        then 0
                        else ((m:num) * (n:num)) DIV
                             (num_gcd:num#num->num) ((m:num),(n:num))) [7]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_MUL; NUM_LCM; int_lcm]),7;
|miz}));;

let LCM_DIVIDES = Miz3_inline.prove
 (`!m n d. lcm(m,n) divides d <=> m divides d /\ n divides d`,
  ("@binding:Library/prime.ml:1788:4:LCM_DIVIDES:0", {miz|!(m:num) (n:num) (d:num).
    (num_divides:num->num->bool)
    ((num_lcm:num#num->num) ((m:num),(n:num)))
    (d:num) =
    ((num_divides:num->num->bool) (m:num) (d:num) /\
     (num_divides:num->num->bool) (n:num) (d:num)) [1] by NUMBER_TAC;
|miz}));;

let LCM = Miz3_inline.prove
 (`!m n. m divides lcm(m,n) /\
         n divides lcm(m,n) /\
         (!d. m divides d /\ n divides d ==> lcm(m,n) divides d)`,
  ("@binding:Library/prime.ml:1792:4:LCM:0", {miz|!(m:num) (n:num).
    (num_divides:num->num->bool) (m:num)
    ((num_lcm:num#num->num) ((m:num),(n:num))) /\
    (num_divides:num->num->bool) (n:num)
    ((num_lcm:num#num->num) ((m:num),(n:num))) /\
    (!(d:num).
         (num_divides:num->num->bool) (m:num) (d:num) /\
         (num_divides:num->num->bool) (n:num) (d:num)
         ==> (num_divides:num->num->bool)
             ((num_lcm:num#num->num) ((m:num),(n:num)))
             (d:num)) [1] by NUMBER_TAC;
|miz}));;

let LCM_DIVIDES_MUL = Miz3_inline.prove
 (`!m n. lcm(m,n) divides m * n`,
  ("@binding:Library/prime.ml:1798:4:LCM_DIVIDES_MUL:0", {miz|!(m:num) (n:num).
    (num_divides:num->num->bool)
    ((num_lcm:num#num->num) ((m:num),(n:num)))
    ((m:num) * (n:num)) [1]
proof
  !(m:num) (n:num).
      (num_divides:num->num->bool) (m:num) ((m:num) * (n:num)) /\
      (num_divides:num->num->bool) (n:num) ((m:num) * (n:num)) [2]
    by CONV_TAC NUMBER_RULE;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LCM_DIVIDES]),2;
|miz}));;

let DIVIDES_LCM = Miz3_inline.prove
 (`!m n r. r divides m \/ r divides n
           ==> r divides lcm(m,n)`,
  ("@binding:Library/prime.ml:1802:4:DIVIDES_LCM:0", {miz|!(m:num) (n:num) (r:num).
    (num_divides:num->num->bool) (r:num) (m:num) \/
    (num_divides:num->num->bool) (r:num) (n:num)
    ==> (num_divides:num->num->bool) (r:num)
        ((num_lcm:num#num->num) ((m:num),(n:num))) [1]
proof
  !(r:num) (m:num) (n:num).
      (num_divides:num->num->bool) (r:num) (m:num)
      ==> (num_divides:num->num->bool) (r:num)
          ((num_lcm:num#num->num) ((m:num),(n:num))) [2]
  proof
    let r m n be num;
    assume (num_divides:num->num->bool) (r:num) (m:num) [3];
    (num_divides:num->num->bool) (m:num)
    ((num_lcm:num#num->num) ((m:num),(n:num))) [4]
      by ASM_MESON_TAC [LCM];
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ] DIVIDES_TRANS)))),3,4;
  !(r:num) (m:num) (n:num).
      (num_divides:num->num->bool) (r:num) (n:num)
      ==> (num_divides:num->num->bool) (r:num)
          ((num_lcm:num#num->num) ((m:num),(n:num))) [5]
  proof
    let r m n be num;
    assume (num_divides:num->num->bool) (r:num) (n:num) [6];
    (num_divides:num->num->bool) (n:num)
    ((num_lcm:num#num->num) ((m:num),(n:num))) [7]
      by ASM_MESON_TAC [LCM];
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ] DIVIDES_TRANS)))),6,7;
qed by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,5;
|miz}));;

let LCM_0 = Miz3_inline.prove
 (`(!n. lcm(0,n) = 0) /\ (!n. lcm(n,0) = 0)`,
  ("@binding:Library/prime.ml:1809:4:LCM_0:0", {miz|(!(n:num). (num_lcm:num#num->num) (0,(n:num)) = 0) /\
(!(n:num). (num_lcm:num#num->num) ((n:num),0) = 0) [1] by REWRITE_TAC [lcm; MULT_CLAUSES];
|miz}));;

let LCM_1 = Miz3_inline.prove
 (`(!n. lcm(1,n) = n) /\ (!n. lcm(n,1) = n)`,
  ("@binding:Library/prime.ml:1813:4:LCM_1:0", {miz|(!(n:num). (num_lcm:num#num->num) (1,(n:num)) = (n:num)) /\
(!(n:num). (num_lcm:num#num->num) ((n:num),1) = (n:num)) [1]
proof
  !(n:num). (if (n:num) = 0 then 0 else (n:num)) = (n:num) [2]
    by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [lcm; MULT_CLAUSES; GCD_1; DIV_1]),2;
|miz}));;

let LCM_SYM = Miz3_inline.prove
 (`!m n. lcm(m,n) = lcm(n,m)`,
  ("@binding:Library/prime.ml:1817:4:LCM_SYM:0", {miz|!(m:num) (n:num).
    (num_lcm:num#num->num) ((m:num),(n:num)) =
    (num_lcm:num#num->num) ((n:num),(m:num)) [1] by REWRITE_TAC
  [lcm; MULT_SYM; GCD_SYM; ARITH_RULE (parse_term "MAX m n = MAX n m")];
|miz}));;

let DIVIDES_LCM_GCD = Miz3_inline.prove
 (`!m n d. d divides lcm(m,n) <=> d * gcd(m,n) divides m * n`,
  ("@binding:Library/prime.ml:1821:4:DIVIDES_LCM_GCD:0", {miz|!(m:num) (n:num) (d:num).
    (num_divides:num->num->bool) (d:num)
    ((num_lcm:num#num->num) ((m:num),(n:num))) =
    (num_divides:num->num->bool)
    ((d:num) * (num_gcd:num#num->num) ((m:num),(n:num)))
    ((m:num) * (n:num)) [1] by NUMBER_TAC;
|miz}));;

let PRIMEPOW_DIVIDES_LCM = Miz3_inline.prove
 (`!m n p k.
        prime p
        ==> (p EXP k divides lcm(m,n) <=>
             p EXP k divides m \/ p EXP k divides n)`,
  ("@binding:Library/prime.ml:1825:4:PRIMEPOW_DIVIDES_LCM:0", {miz|!(m:num) (n:num) (p:num) (k:num).
    (prime:num->bool) (p:num)
    ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
        ((num_lcm:num#num->num) ((m:num),(n:num))) =
        ((num_divides:num->num->bool) ((p:num) EXP (k:num)) (m:num) \/
         (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num)) [1]
proof
  !(m:num) (p:num) (k:num) (n:num).
      (prime:num->bool) (p:num)
      ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
          ((num_lcm:num#num->num) ((m:num),(n:num))) =
          ((num_divides:num->num->bool) ((p:num) EXP (k:num)) (m:num) \/
           (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num)) [2]
  proof
    let m p k n be num;
    assume (prime:num->bool) (p:num) [3];
    (num_divides:num->num->bool) ((p:num) EXP (k:num))
    ((num_lcm:num#num->num) ((m:num),(n:num)))
    ==> (num_divides:num->num->bool) ((p:num) EXP (k:num)) (m:num) \/
        (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num) [4]
    proof
      assume (num_divides:num->num->bool) ((p:num) EXP (k:num))
             ((num_lcm:num#num->num) ((m:num),(n:num))) [5];
      (m:num) = 0
      ==> (num_divides:num->num->bool) ((p:num) EXP (k:num)) (m:num) \/
          (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num) [6]
      proof
        assume (m:num) = 0 [7];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [LCM_0; DIVIDES_0]),3,5,7;
      ~((m:num) = 0)
      ==> (num_divides:num->num->bool) ((p:num) EXP (k:num)) (m:num) \/
          (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num) [8]
      proof
        assume ~((m:num) = 0) [9];
        (n:num) = 0
        ==> (num_divides:num->num->bool) ((p:num) EXP (k:num)) (m:num) \/
            (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num) [10]
        proof
          assume (n:num) = 0 [11];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [LCM_0; DIVIDES_0]),3,5,9,11;
        ~((n:num) = 0)
        ==> (num_divides:num->num->bool) ((p:num) EXP (k:num)) (m:num) \/
            (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num) [12]
        proof
          assume ~((n:num) = 0) [13];
          !(a:num) (q:num).
              (m:num) = (p:num) EXP (a:num) * (q:num) /\
              (!(l:num).
                   (a:num) < (l:num)
                   ==> ~(?(x:num).
                             (m:num) = (p:num) EXP (l:num) * (x:num)))
              ==> (!(k'':num) (x':num).
                       (n:num) = (p:num) EXP (k'':num) * (x':num) /\
                       (!(l:num).
                            (k'':num) < (l:num)
                            ==> ~(?(x:num).
                                      (n:num) =
                                      (p:num) EXP (l:num) * (x:num)))
                       ==> (?(x':num).
                                (p:num) EXP (a:num) * (q:num) =
                                (p:num) EXP (k:num) * (x':num)) \/
                           (?(x'':num).
                                (p:num) EXP (k'':num) * (x':num) =
                                (p:num) EXP (k:num) * (x'':num))) [14]
          proof
            let a q be num;
            (!(l:num).
                 (a:num) < (l:num)
                 ==> ~(?(x:num).
                           (m:num) = (p:num) EXP (l:num) * (x:num)))
            ==> (m:num) = (p:num) EXP (a:num) * (q:num)
            ==> (!(k'':num) (x':num).
                     (n:num) = (p:num) EXP (k'':num) * (x':num) /\
                     (!(l:num).
                          (k'':num) < (l:num)
                          ==> ~(?(x:num).
                                    (n:num) =
                                    (p:num) EXP (l:num) * (x:num)))
                     ==> (?(x':num).
                              (p:num) EXP (a:num) * (q:num) =
                              (p:num) EXP (k:num) * (x':num)) \/
                         (?(x'':num).
                              (p:num) EXP (k'':num) * (x':num) =
                              (p:num) EXP (k:num) * (x'':num))) [15]
            proof
              assume !(l:num).
                         (a:num) < (l:num)
                         ==> ~(?(x:num).
                                   (m:num) =
                                   (p:num) EXP (l:num) * (x:num)) [16];
              assume (m:num) = (p:num) EXP (a:num) * (q:num) [17];
              !(b:num) (r:num).
                  (n:num) = (p:num) EXP (b:num) * (r:num) /\
                  (!(l:num).
                       (b:num) < (l:num)
                       ==> ~(?(x:num).
                                 (n:num) =
                                 (p:num) EXP (l:num) * (x:num)))
                  ==> (?(x':num).
                           (p:num) EXP (a:num) * (q:num) =
                           (p:num) EXP (k:num) * (x':num)) \/
                      (?(x'':num).
                           (p:num) EXP (b:num) * (r:num) =
                           (p:num) EXP (k:num) * (x'':num)) [18]
              proof
                let b r be num;
                (!(l:num).
                     (b:num) < (l:num)
                     ==> ~(?(x:num).
                               (n:num) = (p:num) EXP (l:num) * (x:num)))
                ==> (n:num) = (p:num) EXP (b:num) * (r:num)
                ==> (?(x':num).
                         (p:num) EXP (a:num) * (q:num) =
                         (p:num) EXP (k:num) * (x':num)) \/
                    (?(x'':num).
                         (p:num) EXP (b:num) * (r:num) =
                         (p:num) EXP (k:num) * (x'':num)) [19]
                proof
                  assume !(l:num).
                             (b:num) < (l:num)
                             ==> ~(?(x:num).
                                       (n:num) =
                                       (p:num) EXP (l:num) * (x:num)) [20];
                  assume (n:num) = (p:num) EXP (b:num) * (r:num) [21];
                  (a:num) =
                  (MIN:num->num->num) (a:num) (b:num) +
                  (a:num) - (MIN:num->num->num) (a:num) (b:num) [22]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),3,9,13,17,16,21,20;
                  (p:num) EXP (a:num) =
                  (p:num) EXP
                  ((MIN:num->num->num) (a:num) (b:num) +
                   (a:num) - (MIN:num->num->num) (a:num) (b:num)) [23]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),3,9,13,17,16,21,20,22;
                  ((*):num->num->num) ((p:num) EXP (a:num)) =
                  ((*):num->num->num)
                  ((p:num) EXP
                   ((MIN:num->num->num) (a:num) (b:num) +
                    (a:num) - (MIN:num->num->num) (a:num) (b:num))) [24]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),3,9,13,17,16,21,20,23;
                  (p:num) EXP (a:num) * (q:num) =
                  (p:num) EXP
                  ((MIN:num->num->num) (a:num) (b:num) +
                   (a:num) - (MIN:num->num->num) (a:num) (b:num)) *
                  (q:num) [25]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (AP_THM_TAC),3,9,13,17,16,21,20,24;
                  (b:num) =
                  (MIN:num->num->num) (a:num) (b:num) +
                  (b:num) - (MIN:num->num->num) (a:num) (b:num) [26]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),3,9,13,17,16,21,20;
                  (p:num) EXP (b:num) =
                  (p:num) EXP
                  ((MIN:num->num->num) (a:num) (b:num) +
                   (b:num) - (MIN:num->num->num) (a:num) (b:num)) [27]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),3,9,13,17,16,21,20,26;
                  ((*):num->num->num) ((p:num) EXP (b:num)) =
                  ((*):num->num->num)
                  ((p:num) EXP
                   ((MIN:num->num->num) (a:num) (b:num) +
                    (b:num) - (MIN:num->num->num) (a:num) (b:num))) [28]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),3,9,13,17,16,21,20,27;
                  (p:num) EXP (b:num) * (r:num) =
                  (p:num) EXP
                  ((MIN:num->num->num) (a:num) (b:num) +
                   (b:num) - (MIN:num->num->num) (a:num) (b:num)) *
                  (r:num) [29]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (AP_THM_TAC),3,9,13,17,16,21,20,28;
                  (p:num) EXP (a:num) * (q:num),
                  (p:num) EXP (b:num) * (r:num) =
                  (p:num) EXP
                  ((MIN:num->num->num) (a:num) (b:num) +
                   (a:num) - (MIN:num->num->num) (a:num) (b:num)) *
                  (q:num),
                  (p:num) EXP
                  ((MIN:num->num->num) (a:num) (b:num) +
                   (b:num) - (MIN:num->num->num) (a:num) (b:num)) *
                  (r:num) [30]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (BINOP_TAC),3,9,13,17,16,21,20,25,29;
                  (num_gcd:num#num->num)
                  ((p:num) EXP (a:num) * (q:num),
                   (p:num) EXP (b:num) * (r:num)) =
                  (num_gcd:num#num->num)
                  ((p:num) EXP
                   ((MIN:num->num->num) (a:num) (b:num) +
                    (a:num) - (MIN:num->num->num) (a:num) (b:num)) *
                   (q:num),
                   (p:num) EXP
                   ((MIN:num->num->num) (a:num) (b:num) +
                    (b:num) - (MIN:num->num->num) (a:num) (b:num)) *
                   (r:num)) [31]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),3,9,13,17,16,21,20,30;
                  (num_gcd:num#num->num)
                  ((p:num) EXP (a:num) * (q:num),
                   (p:num) EXP (b:num) * (r:num)) =
                  (p:num) EXP (MIN:num->num->num) (a:num) (b:num) *
                  (num_gcd:num#num->num)
                  ((p:num) EXP
                   ((a:num) - (MIN:num->num->num) (a:num) (b:num)) *
                   (q:num),
                   (p:num) EXP
                   ((b:num) - (MIN:num->num->num) (a:num) (b:num)) *
                   (r:num)) [32]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM GCD_LMUL; MULT_ASSOC; GSYM EXP_ADD]),3,9,13,17,16,21,20,31;
                  !(x:num). (q:num) = (p:num) * (x:num) ==> (F:bool) [33]
                  proof
                    let x be num;
                    assume (q:num) = (p:num) * (x:num) [34];
                    ?(x':num).
                        (p:num) EXP (a:num) * (p:num) * (x:num) =
                        ((p:num) EXP (a:num) * (p:num)) * (x':num) [35]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (MESON_TAC [MULT_AC]),3,9,13,17,21,20,34;
                    ((a:num) < (a:num) + 1
                     ==> ~(?(x:num).
                               (m:num) =
                               (p:num) EXP ((a:num) + 1) * (x:num)))
                    ==> (F:bool) [36]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ARITH_RULE (parse_term "a < a + 1"); EXP_ADD; EXP_1]),3,9,13,17,21,20,34,35;
                    (!(l:num).
                         (a:num) < (l:num)
                         ==> ~(?(x:num).
                                   (m:num) =
                                   (p:num) EXP (l:num) * (x:num)))
                    ==> (F:bool) [37]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "a + 1")))),3,9,13,17,21,20,34,36;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!l. a < l ==> ~(?x. m = p EXP l * x)")),3,9,13,17,16,21,20,34,37;
                  ~(?(x:num). (q:num) = (p:num) * (x:num)) [38]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),3,9,13,17,16,21,20,33;
                  (prime:num->bool) (p:num) /\
                  ~(num_divides:num->num->bool) (p:num) (q:num) [39]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [divides]),3,9,13,17,16,21,20,38;
                  (num_coprime:num#num->bool) ((p:num),(q:num)) [40]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (MESON [PRIME_COPRIME_STRONG]
     (parse_term "prime p /\\ ~(p divides n) ==> coprime(p,n)"))),3,9,13,17,16,21,20,39;
                  !(x:num). (r:num) = (p:num) * (x:num) ==> (F:bool) [41]
                  proof
                    let x be num;
                    assume (r:num) = (p:num) * (x:num) [42];
                    ?(x':num).
                        (p:num) EXP (b:num) * (p:num) * (x:num) =
                        ((p:num) EXP (b:num) * (p:num)) * (x':num) [43]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (MESON_TAC [MULT_AC]),3,9,13,17,16,21,42;
                    ((b:num) < (b:num) + 1
                     ==> ~(?(x:num).
                               (n:num) =
                               (p:num) EXP ((b:num) + 1) * (x:num)))
                    ==> (F:bool) [44]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ARITH_RULE (parse_term "a < a + 1"); EXP_ADD; EXP_1]),3,9,13,17,16,21,42,43;
                    (!(l:num).
                         (b:num) < (l:num)
                         ==> ~(?(x:num).
                                   (n:num) =
                                   (p:num) EXP (l:num) * (x:num)))
                    ==> (F:bool) [45]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "b + 1")))),3,9,13,17,16,21,42,44;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!l. b < l ==> ~(?x. n = p EXP l * x)")),3,9,13,17,16,21,20,42,45;
                  ~(?(x:num). (r:num) = (p:num) * (x:num)) [46]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),3,9,13,17,16,21,20,41;
                  (prime:num->bool) (p:num) /\
                  ~(num_divides:num->num->bool) (p:num) (r:num) [47]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [divides]),3,9,13,17,16,21,20,46;
                  (num_coprime:num#num->bool) ((p:num),(r:num)) [48]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (MESON [PRIME_COPRIME_STRONG]
     (parse_term "prime p /\\ ~(p divides n) ==> coprime(p,n)"))),3,9,13,17,16,21,20,47;
                  (num_coprime:num#num->bool) ((p:num),(q:num)) /\
                  (num_coprime:num#num->bool) ((p:num),(r:num)) [49]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,9,13,17,16,21,20,40,48;
                  (num_coprime:num#num->bool)
                  ((p:num),(q:num) * (r:num)) [50]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COPRIME_MUL),3,9,13,17,16,21,20,49;
                  (k:num) <= (a:num)
                  ==> (num_divides:num->num->bool)
                      ((p:num) EXP (k:num))
                      ((p:num) EXP (a:num) * (q:num)) [51]
                  proof
                    assume (k:num) <= (a:num) [52];
                    (num_divides:num->num->bool) ((p:num) EXP (k:num))
                    ((p:num) EXP (a:num)) [53]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [DIVIDES_EXP_LE; PRIME_GE_2]),3,9,13,17,16,21,20,52;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_RMUL),3,9,13,17,16,21,20,52,53;
                  (k:num) <= (b:num)
                  ==> (num_divides:num->num->bool)
                      ((p:num) EXP (k:num))
                      ((p:num) EXP (b:num) * (r:num)) [54]
                  proof
                    assume (k:num) <= (b:num) [55];
                    (num_divides:num->num->bool) ((p:num) EXP (k:num))
                    ((p:num) EXP (b:num)) [56]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [DIVIDES_EXP_LE; PRIME_GE_2]),3,9,13,17,16,21,20,55;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_RMUL),3,9,13,17,16,21,20,55,56;
                  ((k:num) <= (a:num)
                   ==> (num_divides:num->num->bool)
                       ((p:num) EXP (k:num))
                       ((p:num) EXP (a:num) * (q:num))) /\
                  ((k:num) <= (b:num)
                   ==> (num_divides:num->num->bool)
                       ((p:num) EXP (k:num))
                       ((p:num) EXP (b:num) * (r:num))) [57]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),3,9,13,17,16,21,20,51,54;
                  (k:num) <= (a:num) \/ (k:num) <= (b:num)
                  ==> (num_divides:num->num->bool)
                      ((p:num) EXP (k:num))
                      ((p:num) EXP (a:num) * (q:num)) \/
                      (num_divides:num->num->bool)
                      ((p:num) EXP (k:num))
                      ((p:num) EXP (b:num) * (r:num)) [58]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_OR),3,9,13,17,16,21,20,57;
                  (k:num) + (MIN:num->num->num) (a:num) (b:num) <=
                  (a:num) + (b:num)
                  ==> (num_divides:num->num->bool)
                      ((p:num) EXP (k:num))
                      ((p:num) EXP (a:num) * (q:num)) \/
                      (num_divides:num->num->bool)
                      ((p:num) EXP (k:num))
                      ((p:num) EXP (b:num) * (r:num)) [59]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP
        (ARITH_RULE (parse_term "k + MIN a b <= a + b ==> k <= a \\/ k <= b"))))),3,9,13,17,16,21,20,58;
                  (num_divides:num->num->bool)
                  ((p:num) EXP
                   ((k:num) + (MIN:num->num->num) (a:num) (b:num)))
                  ((p:num) EXP ((a:num) + (b:num)))
                  ==> (num_divides:num->num->bool)
                      ((p:num) EXP (k:num))
                      ((p:num) EXP (a:num) * (q:num)) \/
                      (num_divides:num->num->bool)
                      ((p:num) EXP (k:num))
                      ((p:num) EXP (b:num) * (r:num)) [60]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [DIVIDES_EXP_LE; PRIME_GE_2]),3,9,13,17,16,21,20,59;
                  ((num_coprime:num#num->bool)
                   ((p:num),(q:num) * (r:num))
                   ==> (num_divides:num->num->bool)
                       ((p:num) EXP
                        ((k:num) + (MIN:num->num->num) (a:num) (b:num)))
                       ((p:num) EXP ((a:num) + (b:num))))
                  ==> (num_divides:num->num->bool)
                      ((p:num) EXP (k:num))
                      ((p:num) EXP (a:num) * (q:num)) \/
                      (num_divides:num->num->bool)
                      ((p:num) EXP (k:num))
                      ((p:num) EXP (b:num) * (r:num)) [61]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),3,9,13,17,16,21,20,50,60;
                  (num_divides:num->num->bool)
                  ((p:num) EXP
                   ((k:num) + (MIN:num->num->num) (a:num) (b:num)))
                  ((p:num) EXP ((a:num) + (b:num)) * (q:num) * (r:num))
                  ==> (num_divides:num->num->bool)
                      ((p:num) EXP (k:num))
                      ((p:num) EXP (a:num) * (q:num)) \/
                      (num_divides:num->num->bool)
                      ((p:num) EXP (k:num))
                      ((p:num) EXP (b:num) * (r:num)) [62]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP
        (REWRITE_RULE [IMP_CONJ]
           (ONCE_REWRITE_RULE [MULT_SYM] COPRIME_EXP_DIVPROD))))),3,9,13,17,16,21,20,61;
                  (num_divides:num->num->bool)
                  ((p:num) EXP
                   ((k:num) + (MIN:num->num->num) (a:num) (b:num)))
                  (((p:num) EXP (a:num) * (p:num) EXP (b:num)) *
                   (q:num) *
                   (r:num))
                  ==> (num_divides:num->num->bool)
                      ((p:num) EXP (k:num))
                      ((p:num) EXP (a:num) * (q:num)) \/
                      (num_divides:num->num->bool)
                      ((p:num) EXP (k:num))
                      ((p:num) EXP (b:num) * (r:num)) [63]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM EXP_ADD]),3,9,13,17,16,21,20,62;
                  (num_divides:num->num->bool)
                  ((p:num) EXP
                   ((k:num) + (MIN:num->num->num) (a:num) (b:num)))
                  ((((p:num) EXP (a:num) * (q:num)) *
                    (p:num) EXP (b:num)) *
                   (r:num))
                  ==> (num_divides:num->num->bool)
                      ((p:num) EXP (k:num))
                      ((p:num) EXP (a:num) * (q:num)) \/
                      (num_divides:num->num->bool)
                      ((p:num) EXP (k:num))
                      ((p:num) EXP (b:num) * (r:num)) [64]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [ARITH_RULE (parse_term "((a * b) * c) * d:num = (a * c) * b * d")]),3,9,13,17,16,21,20,63;
                  (num_divides:num->num->bool)
                  ((p:num) EXP
                   ((k:num) + (MIN:num->num->num) (a:num) (b:num)) *
                   (num_gcd:num#num->num)
                   ((p:num) EXP
                    ((a:num) - (MIN:num->num->num) (a:num) (b:num)) *
                    (q:num),
                    (p:num) EXP
                    ((b:num) - (MIN:num->num->num) (a:num) (b:num)) *
                    (r:num)))
                  ((((p:num) EXP (a:num) * (q:num)) *
                    (p:num) EXP (b:num)) *
                   (r:num))
                  ==> (num_divides:num->num->bool)
                      ((p:num) EXP (k:num))
                      ((p:num) EXP (a:num) * (q:num)) \/
                      (num_divides:num->num->bool)
                      ((p:num) EXP (k:num))
                      ((p:num) EXP (b:num) * (r:num)) [65]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP (NUMBER_RULE (parse_term "a * b divides c ==> a divides c"))))),3,9,13,17,16,21,20,64;
                  (num_divides:num->num->bool)
                  ((p:num) EXP (k:num) *
                   (p:num) EXP (MIN:num->num->num) (a:num) (b:num) *
                   (num_gcd:num#num->num)
                   ((p:num) EXP
                    ((a:num) - (MIN:num->num->num) (a:num) (b:num)) *
                    (q:num),
                    (p:num) EXP
                    ((b:num) - (MIN:num->num->num) (a:num) (b:num)) *
                    (r:num)))
                  (((p:num) EXP (a:num) * (q:num)) *
                   (p:num) EXP (b:num) *
                   (r:num))
                  ==> (num_divides:num->num->bool)
                      ((p:num) EXP (k:num))
                      ((p:num) EXP (a:num) * (q:num)) \/
                      (num_divides:num->num->bool)
                      ((p:num) EXP (k:num))
                      ((p:num) EXP (b:num) * (r:num)) [66]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MULT_ASSOC; GSYM EXP_ADD]),3,9,13,17,16,21,20,65;
                  (num_divides:num->num->bool)
                  ((p:num) EXP (k:num) *
                   (num_gcd:num#num->num)
                   ((p:num) EXP (a:num) * (q:num),
                    (p:num) EXP (b:num) * (r:num)))
                  (((p:num) EXP (a:num) * (q:num)) *
                   (p:num) EXP (b:num) *
                   (r:num))
                  ==> (num_divides:num->num->bool)
                      ((p:num) EXP (k:num))
                      ((p:num) EXP (a:num) * (q:num)) \/
                      (num_divides:num->num->bool)
                      ((p:num) EXP (k:num))
                      ((p:num) EXP (b:num) * (r:num)) [67] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "gcd(p EXP a * q,p EXP b * r) =\n    p EXP (MIN a b) * gcd(p EXP (a - MIN a b) * q,p EXP (b - MIN a b) * r)")
  SUBST1_TAC),3,9,13,17,16,21,20,32,66;
                  (num_divides:num->num->bool) ((p:num) EXP (k:num))
                  ((num_lcm:num#num->num) ((m:num),(n:num)))
                  ==> (num_divides:num->num->bool)
                      ((p:num) EXP (k:num))
                      ((p:num) EXP (a:num) * (q:num)) \/
                      (num_divides:num->num->bool)
                      ((p:num) EXP (k:num))
                      ((p:num) EXP (b:num) * (r:num)) [68]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [DIVIDES_LCM_GCD]),3,9,13,17,16,21,20,67;
                  (num_divides:num->num->bool) ((p:num) EXP (k:num))
                  ((p:num) EXP (a:num) * (q:num)) \/
                  (num_divides:num->num->bool) ((p:num) EXP (k:num))
                  ((p:num) EXP (b:num) * (r:num)) [69]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "p EXP k divides lcm (m,n)")),3,5,9,13,17,16,21,20,68;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM divides]),3,5,9,13,17,16,21,20,69;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),3,5,9,13,17,16,19;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "b:num"; parse_term "r:num"]),3,5,9,13,17,16,18;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),3,5,9,13,15;
          !(k':num) (x:num).
              (m:num) = (p:num) EXP (k':num) * (x:num) /\
              (!(l:num).
                   (k':num) < (l:num)
                   ==> ~(?(x:num).
                             (m:num) = (p:num) EXP (l:num) * (x:num)))
              ==> (!(k'':num) (x':num).
                       (n:num) = (p:num) EXP (k'':num) * (x':num) /\
                       (!(l:num).
                            (k'':num) < (l:num)
                            ==> ~(?(x:num).
                                      (n:num) =
                                      (p:num) EXP (l:num) * (x:num)))
                       ==> (?(x':num).
                                (p:num) EXP (k':num) * (x:num) =
                                (p:num) EXP (k:num) * (x':num)) \/
                           (?(x'':num).
                                (p:num) EXP (k'':num) * (x':num) =
                                (p:num) EXP (k:num) * (x'':num))) [70]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "a:num"; parse_term "q:num"]),3,5,9,13,14;
          (~((m:num) = 0) /\ 2 <= (p:num)
           ==> (?(k:num).
                    (num_divides:num->num->bool) ((p:num) EXP (k:num))
                    (m:num) /\
                    (!(l:num).
                         (k:num) < (l:num)
                         ==> ~(num_divides:num->num->bool)
                              ((p:num) EXP (l:num))
                              (m:num))))
          ==> (~((n:num) = 0) /\ 2 <= (p:num)
               ==> (?(k:num).
                        (num_divides:num->num->bool)
                        ((p:num) EXP (k:num))
                        (n:num) /\
                        (!(l:num).
                             (k:num) < (l:num)
                             ==> ~(num_divides:num->num->bool)
                                  ((p:num) EXP (l:num))
                                  (n:num))))
          ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
              (m:num) \/
              (num_divides:num->num->bool) ((p:num) EXP (k:num))
              (n:num) [71]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [PRIME_GE_2; LEFT_IMP_EXISTS_THM; divides; LEFT_AND_EXISTS_THM]),3,5,9,13,70;
          (~((n:num) = 0) /\ 2 <= (p:num)
           ==> (?(k:num).
                    (num_divides:num->num->bool) ((p:num) EXP (k:num))
                    (n:num) /\
                    (!(l:num).
                         (k:num) < (l:num)
                         ==> ~(num_divides:num->num->bool)
                              ((p:num) EXP (l:num))
                              (n:num))))
          ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
              (m:num) \/
              (num_divides:num->num->bool) ((p:num) EXP (k:num))
              (n:num) [72]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC (SPECL [parse_term "m:num"; parse_term "p:num"] FACTORIZATION_INDEX)),3,5,9,13,71;
          (num_divides:num->num->bool) ((p:num) EXP (k:num)) (m:num) \/
          (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num) [73]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC (SPECL [parse_term "n:num"; parse_term "p:num"] FACTORIZATION_INDEX)),3,5,9,13,72;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LCM_0; DIVIDES_0]),3,5,9,13,73;
        (num_divides:num->num->bool) ((p:num) EXP (k:num)) (m:num) \/
        (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num) [74]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "n = 0")),3,5,9,10,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [LCM_0; DIVIDES_0]),3,5,9,74;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "m = 0")),3,5,6,8;
    (num_divides:num->num->bool) ((p:num) EXP (k:num)) (m:num) \/
    (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num)
    ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
        ((num_lcm:num#num->num) ((m:num),(n:num))) [75]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC [DIVIDES_LCM]),3;
  qed by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),3,4,75;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let PRIME_DIVIDES_LCM = Miz3_inline.prove
 (`!m n p.
        prime p
        ==> (p divides lcm(m,n) <=> p divides m \/ p divides n)`,
  ("@binding:Library/prime.ml:1873:4:PRIME_DIVIDES_LCM:0", {miz|!(m:num) (n:num) (p:num).
    (prime:num->bool) (p:num)
    ==> (num_divides:num->num->bool) (p:num)
        ((num_lcm:num#num->num) ((m:num),(n:num))) =
        ((num_divides:num->num->bool) (p:num) (m:num) \/
         (num_divides:num->num->bool) (p:num) (n:num)) [1]
proof
  !(m:num) (p:num) (n:num).
      (prime:num->bool) (p:num)
      ==> (num_divides:num->num->bool) (p:num)
          ((num_lcm:num#num->num) ((m:num),(n:num))) =
          ((num_divides:num->num->bool) (p:num) (m:num) \/
           (num_divides:num->num->bool) (p:num) (n:num)) [2]
  proof
    let m p n be num;
    ((prime:num->bool) (p:num)
    ==> (num_divides:num->num->bool) ((p:num) EXP 1)
     ((num_lcm:num#num->num) ((m:num),(n:num))) =
     ((num_divides:num->num->bool) ((p:num) EXP 1) (m:num) \/
      (num_divides:num->num->bool) ((p:num) EXP 1) (n:num)))
    ==> (prime:num->bool) (p:num)
    ==> (num_divides:num->num->bool) (p:num)
    ((num_lcm:num#num->num) ((m:num),(n:num))) =
    ((num_divides:num->num->bool) (p:num) (m:num) \/
     (num_divides:num->num->bool) (p:num) (n:num)) [3]
      by REWRITE_TAC [EXP_1];
  qed by MIZ3_HOL_BRANCHES [] 1 (MP_TAC
  (SPECL
     [parse_term "m:num";
     parse_term "n:num";
     parse_term "p:num";
     parse_term "1"] PRIMEPOW_DIVIDES_LCM)),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let LCM_ZERO = Miz3_inline.prove
 (`!m n. lcm(m,n) = 0 <=> m = 0 \/ n = 0`,
  ("@binding:Library/prime.ml:1881:4:LCM_ZERO:0", {miz|!(m:num) (n:num).
    ((num_lcm:num#num->num) ((m:num),(n:num)) = 0) =
    ((m:num) = 0 \/ (n:num) = 0) [1]
proof
  let m n be num;
  (n:num) = 0
  ==> (m:num) = 0
  ==> (!(d:num).
           ((num_divides:num->num->bool) (m:num) (d:num) /\
            (num_divides:num->num->bool) (n:num) (d:num)) =
           (d:num) =
           0) =
      ((m:num) = 0 \/ (n:num) = 0) [2]
  proof
    assume (n:num) = 0 [3];
    assume (m:num) = 0 [4];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [DIVIDES_ZERO]),4,3;
  ~((n:num) = 0)
  ==> (m:num) = 0
  ==> (!(d:num).
           ((num_divides:num->num->bool) (m:num) (d:num) /\
            (num_divides:num->num->bool) (n:num) (d:num)) =
           (d:num) =
           0) =
      ((m:num) = 0 \/ (n:num) = 0) [5]
  proof
    assume ~((n:num) = 0) [6];
    assume (m:num) = 0 [7];
    !(d:num).
        ((d:num) = 0 /\ (num_divides:num->num->bool) (n:num) (d:num)) =
        (d:num) =
        0 [8]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [DIVIDES_REFL; MULT_EQ_0; DIVIDES_LMUL; DIVIDES_RMUL]),7,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [DIVIDES_ZERO]),7,6,8;
  (n:num) = 0
  ==> ~((m:num) = 0)
  ==> (!(d:num).
           ((num_divides:num->num->bool) (m:num) (d:num) /\
            (num_divides:num->num->bool) (n:num) (d:num)) =
           (d:num) =
           0) =
      ((m:num) = 0 \/ (n:num) = 0) [9]
  proof
    assume (n:num) = 0 [10];
    assume ~((m:num) = 0) [11];
    !(d:num).
        ((num_divides:num->num->bool) (m:num) (d:num) /\ (d:num) = 0) =
        (d:num) =
        0 [12]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [DIVIDES_REFL; MULT_EQ_0; DIVIDES_LMUL; DIVIDES_RMUL]),11,10;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [DIVIDES_ZERO]),11,10,12;
  ~((n:num) = 0)
  ==> ~((m:num) = 0)
  ==> (!(d:num).
           ((num_divides:num->num->bool) (m:num) (d:num) /\
            (num_divides:num->num->bool) (n:num) (d:num)) =
           (d:num) =
           0) =
      ((m:num) = 0 \/ (n:num) = 0) [13]
  proof
    assume ~((n:num) = 0) [14];
    assume ~((m:num) = 0) [15];
    ~(!(d:num).
          ((num_divides:num->num->bool) (m:num) (d:num) /\
           (num_divides:num->num->bool) (n:num) (d:num)) =
          (d:num) =
          0) [16]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [DIVIDES_REFL; MULT_EQ_0; DIVIDES_LMUL; DIVIDES_RMUL]),15,14;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [DIVIDES_ZERO]),15,14,16;
  (!(d:num).
       ((num_divides:num->num->bool) (m:num) (d:num) /\
        (num_divides:num->num->bool) (n:num) (d:num)) =
       (d:num) =
       0) =
  ((m:num) = 0 \/ (n:num) = 0) [17]
    by MIZ3_HOL_BRANCHES [] 4 (MAP_EVERY ASM_CASES_TAC [parse_term "m = 0"; parse_term "n = 0"]),2,5,9,13;
  (!(d:num).
       (num_divides:num->num->bool)
       ((num_lcm:num#num->num) ((m:num),(n:num)))
       (d:num) =
       (num_divides:num->num->bool) 0 (d:num)) =
  ((m:num) = 0 \/ (n:num) = 0) [18]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LCM_DIVIDES; DIVIDES_ZERO]),17;
qed
  by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [MULTIPLES_EQ]),18;
|miz}));;

let INDEX_LCM = Miz3_inline.prove
 (`!m n p.
        prime p
        ==> index p (lcm(m,n)) =
            if m = 0 \/ n = 0 then 0
            else MAX (index p m) (index p n)`,
  ("@binding:Library/prime.ml:1889:4:INDEX_LCM:0", {miz|!(m:num) (n:num) (p:num).
    (prime:num->bool) (p:num)
    ==> (index:num->num->num) (p:num)
        ((num_lcm:num#num->num) ((m:num),(n:num))) =
        (if (m:num) = 0 \/ (n:num) = 0
         then 0
         else (MAX:num->num->num)
              ((index:num->num->num) (p:num) (m:num))
              ((index:num->num->num) (p:num) (n:num))) [1]
proof
  !(m:num) (p:num) (n:num).
      (prime:num->bool) (p:num)
      ==> (index:num->num->num) (p:num)
          ((num_lcm:num#num->num) ((m:num),(n:num))) =
          (if (m:num) = 0 \/ (n:num) = 0
           then 0
           else (MAX:num->num->num)
                ((index:num->num->num) (p:num) (m:num))
                ((index:num->num->num) (p:num) (n:num))) [2]
  proof
    let m p n be num;
    assume (prime:num->bool) (p:num) [3];
    (n:num) = 0
    ==> (m:num) = 0
    ==> (index:num->num->num) (p:num)
        ((num_lcm:num#num->num) ((m:num),(n:num))) =
        (if (m:num) = 0 \/ (n:num) = 0
         then 0
         else (MAX:num->num->num)
              ((index:num->num->num) (p:num) (m:num))
              ((index:num->num->num) (p:num) (n:num))) [4]
    proof
      assume (n:num) = 0 [5];
      assume (m:num) = 0 [6];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [LCM_0; INDEX_0]),3,6,5;
    ~((n:num) = 0)
    ==> (m:num) = 0
    ==> (index:num->num->num) (p:num)
        ((num_lcm:num#num->num) ((m:num),(n:num))) =
        (if (m:num) = 0 \/ (n:num) = 0
         then 0
         else (MAX:num->num->num)
              ((index:num->num->num) (p:num) (m:num))
              ((index:num->num->num) (p:num) (n:num))) [7]
    proof
      assume ~((n:num) = 0) [8];
      assume (m:num) = 0 [9];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [LCM_0; INDEX_0]),3,9,8;
    (n:num) = 0
    ==> ~((m:num) = 0)
    ==> (index:num->num->num) (p:num)
        ((num_lcm:num#num->num) ((m:num),(n:num))) =
        (if (m:num) = 0 \/ (n:num) = 0
         then 0
         else (MAX:num->num->num)
              ((index:num->num->num) (p:num) (m:num))
              ((index:num->num->num) (p:num) (n:num))) [10]
    proof
      assume (n:num) = 0 [11];
      assume ~((m:num) = 0) [12];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [LCM_0; INDEX_0]),3,12,11;
    ~((n:num) = 0)
    ==> ~((m:num) = 0)
    ==> (index:num->num->num) (p:num)
        ((num_lcm:num#num->num) ((m:num),(n:num))) =
        (if (m:num) = 0 \/ (n:num) = 0
         then 0
         else (MAX:num->num->num)
              ((index:num->num->num) (p:num) (m:num))
              ((index:num->num->num) (p:num) (n:num))) [13]
    proof
      assume ~((n:num) = 0) [14];
      assume ~((m:num) = 0) [15];
      (!(k:num).
           ((k:num) <=
            (index:num->num->num) (p:num)
            ((num_lcm:num#num->num) ((m:num),(n:num)))) =
           ((k:num) <=
            (MAX:num->num->num) ((index:num->num->num) (p:num) (m:num))
            ((index:num->num->num) (p:num) (n:num))))
      ==> (index:num->num->num) (p:num)
          ((num_lcm:num#num->num) ((m:num),(n:num))) =
          (MAX:num->num->num) ((index:num->num->num) (p:num) (m:num))
          ((index:num->num->num) (p:num) (n:num)) [16]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC [LE_REFL; LE_ANTISYM; LE_TRANS]),3,15,14;
      (!(k:num).
           ((k:num) <=
            (index:num->num->num) (p:num)
            ((num_lcm:num#num->num) ((m:num),(n:num)))) =
           ((k:num) <= (index:num->num->num) (p:num) (m:num) \/
            (k:num) <= (index:num->num->num) (p:num) (n:num)))
      ==> (index:num->num->num) (p:num)
          ((num_lcm:num#num->num) ((m:num),(n:num))) =
          (MAX:num->num->num) ((index:num->num->num) (p:num) (m:num))
          ((index:num->num->num) (p:num) (n:num)) [17]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "k <= m \\/ k <= n <=> k <= MAX m n")]),3,15,14,16;
      (!(k:num).
           ((p:num) = 1 \/
            (k:num) <=
            (index:num->num->num) (p:num)
            ((num_lcm:num#num->num) ((m:num),(n:num)))) =
           (((p:num) = 1 \/
             (k:num) <= (index:num->num->num) (p:num) (m:num)) \/
            (p:num) = 1 \/
            (k:num) <= (index:num->num->num) (p:num) (n:num)))
      ==> (index:num->num->num) (p:num)
          ((num_lcm:num#num->num) ((m:num),(n:num))) =
          (MAX:num->num->num) ((index:num->num->num) (p:num) (m:num))
          ((index:num->num->num) (p:num) (n:num)) [18]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [MESON [PRIME_1] (parse_term "prime p ==> ~(p = 1)")]),3,15,14,17;
      (!(k:num).
           (num_divides:num->num->bool) ((p:num) EXP (k:num))
           ((num_lcm:num#num->num) ((m:num),(n:num))) =
           ((num_divides:num->num->bool) ((p:num) EXP (k:num)) (m:num) \/
            (num_divides:num->num->bool) ((p:num) EXP (k:num)) (n:num)))
      ==> (index:num->num->num) (p:num)
          ((num_lcm:num#num->num) ((m:num),(n:num))) =
          (MAX:num->num->num) ((index:num->num->num) (p:num) (m:num))
          ((index:num->num->num) (p:num) (n:num)) [19]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [PRIMEPOW_DIVIDES_INDEX; LCM_ZERO]),3,15,14,18;
      (index:num->num->num) (p:num)
      ((num_lcm:num#num->num) ((m:num),(n:num))) =
      (MAX:num->num->num) ((index:num->num->num) (p:num) (m:num))
      ((index:num->num->num) (p:num) (n:num)) [20] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (SPECL [parse_term "m:num"; parse_term "n:num"]))
     (MATCH_MP PRIMEPOW_DIVIDES_LCM))),3,15,14,19;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [LCM_0; INDEX_0]),3,15,14,20;
  qed
    by MIZ3_HOL_BRANCHES [""] 4 (MAP_EVERY ASM_CASES_TAC [parse_term "m = 0"; parse_term "n = 0"]),3,4,7,10,13;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let LCM_ASSOC = Miz3_inline.prove
 (`!m n p. lcm(m,lcm(n,p)) = lcm(lcm(m,n),p)`,
  ("@binding:Library/prime.ml:1905:4:LCM_ASSOC:0", {miz|!(m:num) (n:num) (p:num).
    (num_lcm:num#num->num)
    ((m:num),(num_lcm:num#num->num) ((n:num),(p:num))) =
    (num_lcm:num#num->num)
    ((num_lcm:num#num->num) ((m:num),(n:num)),(p:num)) [1]
proof
  let m n p be num;
  !(q:num).
      ((num_divides:num->num->bool) (m:num) (q:num) /\
       (num_divides:num->num->bool) (n:num) (q:num) /\
       (num_divides:num->num->bool) (p:num) (q:num)) =
      (((num_divides:num->num->bool) (m:num) (q:num) /\
        (num_divides:num->num->bool) (n:num) (q:num)) /\
       (num_divides:num->num->bool) (p:num) (q:num)) [2]
  proof
    let q be num;
    ((num_divides:num->num->bool) (m:num) (q:num) /\
    (num_divides:num->num->bool) (n:num) (q:num) /\
    (num_divides:num->num->bool) (p:num) (q:num)) =
    (((num_divides:num->num->bool) (m:num) (q:num) /\
    (num_divides:num->num->bool) (n:num) (q:num)) /\
    (num_divides:num->num->bool) (p:num) (q:num)) [3] by CONV_TAC TAUT;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LCM_ZERO]),3;
  !(d:num).
      ((num_divides:num->num->bool) (m:num) (d:num) /\
       (num_divides:num->num->bool) (n:num) (d:num) /\
       (num_divides:num->num->bool) (p:num) (d:num)) =
      (((num_divides:num->num->bool) (m:num) (d:num) /\
        (num_divides:num->num->bool) (n:num) (d:num)) /\
       (num_divides:num->num->bool) (p:num) (d:num)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "q:num")),2;
  !(d:num).
      (num_divides:num->num->bool)
      ((num_lcm:num#num->num)
      ((m:num),(num_lcm:num#num->num) ((n:num),(p:num))))
      (d:num) =
      (num_divides:num->num->bool)
      ((num_lcm:num#num->num)
      ((num_lcm:num#num->num) ((m:num),(n:num)),(p:num)))
      (d:num) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LCM_DIVIDES]),4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MULTIPLES_EQ]),5;
|miz}));;

let LCM_REFL = Miz3_inline.prove
 (`!n. lcm(n,n) = n`,
  ("@binding:Library/prime.ml:1911:4:LCM_REFL:0", {miz|!(n:num). (num_lcm:num#num->num) ((n:num),(n:num)) = (n:num) [1]
proof
  !(n:num). (if (n:num) = 0 then 0 else (n:num)) = (n:num) [2]
    by MESON_TAC [];
  !(n:num).
      (if (n:num) = 0 then 0 else ((n:num) * (n:num)) DIV (n:num)) =
      (n:num) [3] by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [DIV_MULT]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [lcm; GCD_REFL; MULT_EQ_0; ARITH_RULE (parse_term "MAX n n = n")]),3;
|miz}));;

let LCM_MULTIPLE = Miz3_inline.prove
 (`!a b. lcm(b,a * b) = a * b`,
  ("@binding:Library/prime.ml:1916:4:LCM_MULTIPLE:0", {miz|!(a:num) (b:num).
    (num_lcm:num#num->num) ((b:num),(a:num) * (b:num)) =
    (a:num) * (b:num) [1]
proof
  !(a:num) (b:num) (d:num).
      ((num_divides:num->num->bool) (b:num) (d:num) /\
       (num_divides:num->num->bool) ((a:num) * (b:num)) (d:num)) =
      (num_divides:num->num->bool) ((a:num) * (b:num)) (d:num) [2]
    by NUMBER_TAC;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MULTIPLES_EQ; LCM_DIVIDES]),2;
|miz}));;

let LCM_GCD_DISTRIB = Miz3_inline.prove
 (`!a b c. lcm(a,gcd(b,c)) = gcd(lcm(a,b),lcm(a,c))`,
  ("@binding:Library/prime.ml:1920:4:LCM_GCD_DISTRIB:0", {miz|!(a:num) (b:num) (c:num).
    (num_lcm:num#num->num)
    ((a:num),(num_gcd:num#num->num) ((b:num),(c:num))) =
    (num_gcd:num#num->num)
    ((num_lcm:num#num->num) ((a:num),(b:num)),
     (num_lcm:num#num->num) ((a:num),(c:num))) [1]
proof
  !(a:num) (b:num) (c:num) (p:num) (k:num).
      (prime:num->bool) (p:num)
      ==> ((num_divides:num->num->bool) ((p:num) EXP (k:num)) (a:num) \/
           (num_divides:num->num->bool) ((p:num) EXP (k:num)) (b:num) /\
           (num_divides:num->num->bool) ((p:num) EXP (k:num)) (c:num)) =
          (((num_divides:num->num->bool) ((p:num) EXP (k:num)) (a:num) \/
            (num_divides:num->num->bool) ((p:num) EXP (k:num)) (b:num)) /\
           ((num_divides:num->num->bool) ((p:num) EXP (k:num)) (a:num) \/
            (num_divides:num->num->bool) ((p:num) EXP (k:num)) (c:num))) [2]
    by CONV_TAC TAUT;
  !(a:num) (b:num) (c:num) (p:num) (k:num).
      (prime:num->bool) (p:num)
      ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
          ((num_lcm:num#num->num)
          ((a:num),(num_gcd:num#num->num) ((b:num),(c:num)))) =
          (num_divides:num->num->bool) ((p:num) EXP (k:num))
          ((num_gcd:num#num->num)
          ((num_lcm:num#num->num) ((a:num),(b:num)),
           (num_lcm:num#num->num) ((a:num),(c:num)))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [PRIMEPOW_DIVIDES_LCM; DIVIDES_GCD]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [PRIMEPOW_DIVISORS_EQ]),3;
|miz}));;

let GCD_LCM_DISTRIB = Miz3_inline.prove
 (`!a b c. gcd(a,lcm(b,c)) = lcm(gcd(a,b),gcd(a,c))`,
  ("@binding:Library/prime.ml:1925:4:GCD_LCM_DISTRIB:0", {miz|!(a:num) (b:num) (c:num).
    (num_gcd:num#num->num)
    ((a:num),(num_lcm:num#num->num) ((b:num),(c:num))) =
    (num_lcm:num#num->num)
    ((num_gcd:num#num->num) ((a:num),(b:num)),
     (num_gcd:num#num->num) ((a:num),(c:num))) [1]
proof
  !(a:num) (b:num) (c:num) (p:num) (k:num).
      (prime:num->bool) (p:num)
      ==> ((num_divides:num->num->bool) ((p:num) EXP (k:num)) (a:num) /\
           ((num_divides:num->num->bool) ((p:num) EXP (k:num)) (b:num) \/
            (num_divides:num->num->bool) ((p:num) EXP (k:num)) (c:num))) =
          ((num_divides:num->num->bool) ((p:num) EXP (k:num)) (a:num) /\
           (num_divides:num->num->bool) ((p:num) EXP (k:num)) (b:num) \/
           (num_divides:num->num->bool) ((p:num) EXP (k:num)) (a:num) /\
           (num_divides:num->num->bool) ((p:num) EXP (k:num)) (c:num)) [2]
    by CONV_TAC TAUT;
  !(a:num) (b:num) (c:num) (p:num) (k:num).
      (prime:num->bool) (p:num)
      ==> (num_divides:num->num->bool) ((p:num) EXP (k:num))
          ((num_gcd:num#num->num)
          ((a:num),(num_lcm:num#num->num) ((b:num),(c:num)))) =
          (num_divides:num->num->bool) ((p:num) EXP (k:num))
          ((num_lcm:num#num->num)
          ((num_gcd:num#num->num) ((a:num),(b:num)),
           (num_gcd:num#num->num) ((a:num),(c:num)))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [PRIMEPOW_DIVIDES_LCM; DIVIDES_GCD]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [PRIMEPOW_DIVISORS_EQ]),3;
|miz}));;

let LCM_UNIQUE = Miz3_inline.prove
 (`!d m n.
       m divides d /\ n divides d /\
       (!e. m divides e /\ n divides e ==> d divides e) <=>
       d = lcm(m,n)`,
  ("@binding:Library/prime.ml:1930:4:LCM_UNIQUE:0", {miz|!(d:num) (m:num) (n:num).
    ((num_divides:num->num->bool) (m:num) (d:num) /\
     (num_divides:num->num->bool) (n:num) (d:num) /\
     (!(e:num).
          (num_divides:num->num->bool) (m:num) (e:num) /\
          (num_divides:num->num->bool) (n:num) (e:num)
          ==> (num_divides:num->num->bool) (d:num) (e:num))) =
    (d:num) =
    (num_lcm:num#num->num) ((m:num),(n:num)) [1]
proof
  !(d:num) (m:num) (n:num).
      ((num_divides:num->num->bool) (m:num) (d:num) /\
       (num_divides:num->num->bool) (n:num) (d:num) /\
       (!(e:num).
            (num_divides:num->num->bool) (m:num) (e:num) /\
            (num_divides:num->num->bool) (n:num) (e:num)
            ==> (num_divides:num->num->bool) (d:num) (e:num))) =
      (!(d':num).
           (num_divides:num->num->bool) (d:num) (d':num) =
           ((num_divides:num->num->bool) (m:num) (d':num) /\
            (num_divides:num->num->bool) (n:num) (d':num))) [2]
    by MESON_TAC [DIVIDES_REFL; DIVIDES_TRANS];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MULTIPLES_EQ; LCM_DIVIDES]),2;
|miz}));;

let LCM_EQ = Miz3_inline.prove
 (`!x y u v. (!d. x divides d /\ y divides d <=> u divides d /\ v divides d)
             ==> lcm(x,y) = lcm(u,v)`,
  ("@binding:Library/prime.ml:1938:4:LCM_EQ:0", {miz|!(x:num) (y:num) (u:num) (v:num).
    (!(d:num).
         ((num_divides:num->num->bool) (x:num) (d:num) /\
          (num_divides:num->num->bool) (y:num) (d:num)) =
         ((num_divides:num->num->bool) (u:num) (d:num) /\
          (num_divides:num->num->bool) (v:num) (d:num)))
    ==> (num_lcm:num#num->num) ((x:num),(y:num)) =
        (num_lcm:num#num->num) ((u:num),(v:num)) [1] by SIMP_TAC [MULTIPLES_EQ; LCM_DIVIDES];
|miz}));;

let LCM_EQ_1 = Miz3_inline.prove
 (`!m n. lcm(m,n) = 1 <=> m = 1 /\ n = 1`,
  ("@binding:Library/prime.ml:1943:4:LCM_EQ_1:0", {miz|!(m:num) (n:num).
    ((num_lcm:num#num->num) ((m:num),(n:num)) = 1) =
    ((m:num) = 1 /\ (n:num) = 1) [1]
proof
  let m n be num;
  (1 = (num_lcm:num#num->num) ((m:num),(n:num))) =
  ((m:num) = 1 /\ (n:num) = 1) [2]
    by REWRITE_TAC [GSYM LCM_UNIQUE; DIVIDES_1; DIVIDES_ONE];
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [EQ_SYM_EQ]),2;
|miz}));;

let DIVIDES_LCM_LEFT = Miz3_inline.prove
 (`!m n. n divides m <=> lcm(m,n) = m`,
  ("@binding:Library/prime.ml:1948:4:DIVIDES_LCM_LEFT:0", {miz|!(m:num) (n:num).
    (num_divides:num->num->bool) (n:num) (m:num) =
    (num_lcm:num#num->num) ((m:num),(n:num)) =
    (m:num) [1]
proof
  !(n:num) (m:num).
      (num_divides:num->num->bool) (n:num) (m:num) =
      (num_lcm:num#num->num) ((m:num),(n:num)) =
      (m:num) [2]
  proof
    let n m be num;
    (num_divides:num->num->bool) (n:num) (m:num) =
    (m:num) =
    (num_lcm:num#num->num) ((m:num),(n:num)) [3]
      by SIMP_TAC [GSYM LCM_UNIQUE; DIVIDES_REFL];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC RAND_CONV [EQ_SYM_EQ]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let DIVIDES_LCM_RIGHT = Miz3_inline.prove
 (`!m n. m divides n <=> lcm(m,n) = n`,
  ("@binding:Library/prime.ml:1953:4:DIVIDES_LCM_RIGHT:0", {miz|!(m:num) (n:num).
    (num_divides:num->num->bool) (m:num) (n:num) =
    (num_lcm:num#num->num) ((m:num),(n:num)) =
    (n:num) [1]
proof
  let m n be num;
  (num_divides:num->num->bool) (m:num) (n:num) =
  (n:num) =
  (num_lcm:num#num->num) ((m:num),(n:num)) [2]
    by SIMP_TAC [GSYM LCM_UNIQUE; DIVIDES_REFL];
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC RAND_CONV [EQ_SYM_EQ]),2;
|miz}));;

let MULT_LCM_GCD = Miz3_inline.prove
 (`!m n. lcm(m,n) * gcd(m,n) = m * n`,
  ("@binding:Library/prime.ml:1958:4:MULT_LCM_GCD:0", {miz|!(m:num) (n:num).
    (num_lcm:num#num->num) ((m:num),(n:num)) *
    (num_gcd:num#num->num) ((m:num),(n:num)) =
    (m:num) * (n:num) [1]
proof
  let m n be num;
  (n:num) = 0
  ==> (m:num) = 0
  ==> (num_lcm:num#num->num) ((m:num),(n:num)) *
      (num_gcd:num#num->num) ((m:num),(n:num)) =
      (m:num) * (n:num) [2]
  proof
    assume (n:num) = 0 [3];
    assume (m:num) = 0 [4];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [GCD_0; LCM_0; MULT_CLAUSES]),4,3;
  ~((n:num) = 0)
  ==> (m:num) = 0
  ==> (num_lcm:num#num->num) ((m:num),(n:num)) *
      (num_gcd:num#num->num) ((m:num),(n:num)) =
      (m:num) * (n:num) [5]
  proof
    assume ~((n:num) = 0) [6];
    assume (m:num) = 0 [7];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [GCD_0; LCM_0; MULT_CLAUSES]),7,6;
  (n:num) = 0
  ==> ~((m:num) = 0)
  ==> (num_lcm:num#num->num) ((m:num),(n:num)) *
      (num_gcd:num#num->num) ((m:num),(n:num)) =
      (m:num) * (n:num) [8]
  proof
    assume (n:num) = 0 [9];
    assume ~((m:num) = 0) [10];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [GCD_0; LCM_0; MULT_CLAUSES]),10,9;
  ~((n:num) = 0)
  ==> ~((m:num) = 0)
  ==> (num_lcm:num#num->num) ((m:num),(n:num)) *
      (num_gcd:num#num->num) ((m:num),(n:num)) =
      (m:num) * (n:num) [11]
  proof
    assume ~((n:num) = 0) [12];
    assume ~((m:num) = 0) [13];
    (num_divides:num->num->bool)
    ((num_gcd:num#num->num) ((m:num),(n:num)))
    ((m:num) * (n:num)) [14]
      by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC NUMBER_RULE),13,12;
    (num_lcm:num#num->num) ((m:num),(n:num)) *
    (num_gcd:num#num->num) ((m:num),(n:num)) =
    (m:num) * (n:num) [15]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [lcm; MULT_EQ_0; GSYM DIVIDES_DIV_MULT]),13,12,14;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [GCD_0; LCM_0; MULT_CLAUSES]),13,12,15;
qed
  by MIZ3_HOL_BRANCHES [] 4 (MAP_EVERY ASM_CASES_TAC [parse_term "m = 0"; parse_term "n = 0"]),2,5,8,11;
|miz}));;

let MULT_GCD_LCM = Miz3_inline.prove
 (`!m n. gcd(m,n) * lcm(m,n) = m * n`,
  ("@binding:Library/prime.ml:1966:4:MULT_GCD_LCM:0", {miz|!(m:num) (n:num).
    (num_gcd:num#num->num) ((m:num),(n:num)) *
    (num_lcm:num#num->num) ((m:num),(n:num)) =
    (m:num) * (n:num) [1] by MESON_TAC [MULT_SYM; MULT_LCM_GCD];
|miz}));;

let LCM_LMUL = Miz3_inline.prove
 (`!a b c. lcm(c * a,c * b) = c * lcm(a,b)`,
  ("@binding:Library/prime.ml:1970:4:LCM_LMUL:0", {miz|!(a:num) (b:num) (c:num).
    (num_lcm:num#num->num) ((c:num) * (a:num),(c:num) * (b:num)) =
    (c:num) * (num_lcm:num#num->num) ((a:num),(b:num)) [1]
proof
  !(c:num) (a:num) (b:num).
      (num_lcm:num#num->num) ((c:num) * (a:num),(c:num) * (b:num)) =
      (c:num) * (num_lcm:num#num->num) ((a:num),(b:num)) [2]
  proof
    let c a b be num;
    (c:num) = 0
    ==> (num_lcm:num#num->num) ((c:num) * (a:num),(c:num) * (b:num)) =
        (c:num) * (num_lcm:num#num->num) ((a:num),(b:num)) [3]
    proof
      assume (c:num) = 0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MULT_CLAUSES; LCM_0]),4;
    ~((c:num) = 0)
    ==> (num_lcm:num#num->num) ((c:num) * (a:num),(c:num) * (b:num)) =
        (c:num) * (num_lcm:num#num->num) ((a:num),(b:num)) [5]
    proof
      assume ~((c:num) = 0) [6];
      (a:num) = 0 \/ (b:num) = 0
      ==> 0 =
          (c:num) *
          (if (T:bool)
           then 0
           else ((a:num) * (b:num)) DIV
                (num_gcd:num#num->num) ((a:num),(b:num))) [7]
      proof
        assume (a:num) = 0 \/ (b:num) = 0 [8];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [MULT_CLAUSES]),6,8;
      ~((a:num) = 0 \/ (b:num) = 0)
      ==> (((c:num) * (a:num)) * (c:num) * (b:num)) DIV
          ((c:num) * (num_gcd:num#num->num) ((a:num),(b:num))) =
          (c:num) *
          (if (F:bool)
           then 0
           else ((a:num) * (b:num)) DIV
                (num_gcd:num#num->num) ((a:num),(b:num))) [9]
      proof
        assume ~((a:num) = 0 \/ (b:num) = 0) [10];
        ~((a:num) = 0) /\ ~((b:num) = 0)
        ==> (((c:num) * (a:num)) * (c:num) * (b:num)) DIV
            ((c:num) * (num_gcd:num#num->num) ((a:num),(b:num))) =
            (c:num) *
            ((a:num) * (b:num)) DIV
            (num_gcd:num#num->num) ((a:num),(b:num)) [11]
        proof
          assume ~((a:num) = 0) /\ ~((b:num) = 0) [12];
          (num_divides:num->num->bool)
          ((num_gcd:num#num->num) ((a:num),(b:num)))
          ((a:num) * (b:num)) [13]
            by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC NUMBER_RULE),6,12;
          ((a:num) * (b:num)) DIV
          (num_gcd:num#num->num) ((a:num),(b:num)) *
          (num_gcd:num#num->num) ((a:num),(b:num)) =
          (a:num) * (b:num) [14]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM DIVIDES_DIV_MULT]),6,12,13;
          (c:num) *
          ((a:num) * (b:num)) DIV
          (num_gcd:num#num->num) ((a:num),(b:num)) *
          (num_gcd:num#num->num) ((a:num),(b:num)) =
          (c:num) * (a:num) * (b:num) [15]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_TERM_TAC),6,12,14;
          (a:num) * (c:num) * (b:num) =
          ((c:num) *
           ((a:num) * (b:num)) DIV
           (num_gcd:num#num->num) ((a:num),(b:num))) *
          (num_gcd:num#num->num) ((a:num),(b:num)) [16]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC
  [ARITH_RULE
     (parse_term "a * c * b:num = (c * d) * g <=> c * d * g = c * a * b")]),6,12,15;
          (a:num) * (c:num) * (b:num) =
          ((c:num) *
           ((a:num) * (b:num)) DIV
           (num_gcd:num#num->num) ((a:num),(b:num))) *
          (num_gcd:num#num->num) ((a:num),(b:num)) +
          0 /\
          0 < (num_gcd:num#num->num) ((a:num),(b:num)) [17]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [ADD_CLAUSES; LE_1; GCD_ZERO]),6,12,16;
          ?(r:num).
              (a:num) * (c:num) * (b:num) =
              ((c:num) *
               ((a:num) * (b:num)) DIV
               (num_gcd:num#num->num) ((a:num),(b:num))) *
              (num_gcd:num#num->num) ((a:num),(b:num)) +
              (r:num) /\
              (r:num) < (num_gcd:num#num->num) ((a:num),(b:num)) [18]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "0")),6,12,17;
          ((a:num) * (c:num) * (b:num)) DIV
          (num_gcd:num#num->num) ((a:num),(b:num)) =
          (c:num) *
          ((a:num) * (b:num)) DIV
          (num_gcd:num#num->num) ((a:num),(b:num)) [19]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC DIV_UNIQ),6,12,18;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [GSYM MULT_ASSOC; DIV_MULT2; MULT_EQ_0; GCD_ZERO]),6,12,19;
        (((c:num) * (a:num)) * (c:num) * (b:num)) DIV
        ((c:num) * (num_gcd:num#num->num) ((a:num),(b:num))) =
        (c:num) *
        ((a:num) * (b:num)) DIV
        (num_gcd:num#num->num) ((a:num),(b:num)) [20]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [DE_MORGAN_THM])),6,10,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES]),6,10,20;
      (if (a:num) = 0 \/ (b:num) = 0
       then 0
       else (((c:num) * (a:num)) * (c:num) * (b:num)) DIV
            ((c:num) * (num_gcd:num#num->num) ((a:num),(b:num)))) =
      (c:num) *
      (if (a:num) = 0 \/ (b:num) = 0
       then 0
       else ((a:num) * (b:num)) DIV
            (num_gcd:num#num->num) ((a:num),(b:num))) [21]
        by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),6,7,9;
      (num_lcm:num#num->num) ((c:num) * (a:num),(c:num) * (b:num)) =
      (c:num) * (num_lcm:num#num->num) ((a:num),(b:num)) [22]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [lcm; GCD_LMUL; MULT_EQ_0; DISJ_ACI]),6,21;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES; LCM_0]),6,22;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "c = 0")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let LCM_RMUL = Miz3_inline.prove
 (`!a b c. lcm(a * c,b * c) = c * lcm(a,b)`,
  ("@binding:Library/prime.ml:1985:4:LCM_RMUL:0", {miz|!(a:num) (b:num) (c:num).
    (num_lcm:num#num->num) ((a:num) * (c:num),(b:num) * (c:num)) =
    (c:num) * (num_lcm:num#num->num) ((a:num),(b:num)) [1] by MESON_TAC [LCM_LMUL; MULT_SYM];
|miz}));;

let LCM_EXP = Miz3_inline.prove
 (`!n a b. lcm(a EXP n,b EXP n) = lcm(a,b) EXP n`,
  ("@binding:Library/prime.ml:1989:4:LCM_EXP:0", {miz|!(n:num) (a:num) (b:num).
    (num_lcm:num#num->num) ((a:num) EXP (n:num),(b:num) EXP (n:num)) =
    (num_lcm:num#num->num) ((a:num),(b:num)) EXP (n:num) [1]
proof
  !(a:num) (b:num) (n:num).
      (num_lcm:num#num->num) ((a:num) EXP (n:num),(b:num) EXP (n:num)) =
      (num_lcm:num#num->num) ((a:num),(b:num)) EXP (n:num) [2]
  proof
    let a b n be num;
    (n:num) = 0
    ==> (if (a:num) = 0 /\ ~((n:num) = 0) \/
            (b:num) = 0 /\ ~((n:num) = 0)
         then 0
         else ((a:num) EXP (n:num) * (b:num) EXP (n:num)) DIV
              (num_gcd:num#num->num)
              ((a:num) EXP (n:num),(b:num) EXP (n:num))) =
        (if (a:num) = 0 \/ (b:num) = 0
         then 0
         else ((a:num) * (b:num)) DIV
              (num_gcd:num#num->num) ((a:num),(b:num))) EXP
        (n:num) [3]
    proof
      assume (n:num) = 0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [EXP; GCD_REFL; DIV_1; MULT_CLAUSES]),4;
    ~((n:num) = 0)
    ==> (if (a:num) = 0 /\ ~((n:num) = 0) \/
            (b:num) = 0 /\ ~((n:num) = 0)
         then 0
         else ((a:num) EXP (n:num) * (b:num) EXP (n:num)) DIV
              (num_gcd:num#num->num)
              ((a:num) EXP (n:num),(b:num) EXP (n:num))) =
        (if (a:num) = 0 \/ (b:num) = 0
         then 0
         else ((a:num) * (b:num)) DIV
              (num_gcd:num#num->num) ((a:num),(b:num))) EXP
        (n:num) [5]
    proof
      assume ~((n:num) = 0) [6];
      (a:num) = 0 \/ (b:num) = 0
      ==> 0 =
          (if (T:bool)
           then 0
           else ((a:num) * (b:num)) DIV
                (num_gcd:num#num->num) ((a:num),(b:num))) EXP
          (n:num) [7]
      proof
        assume (a:num) = 0 \/ (b:num) = 0 [8];
        0 = 0 EXP (n:num) [9]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [num_CASES; EXP_ZERO]),6,8;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),6,8,9;
      ~((a:num) = 0 \/ (b:num) = 0)
      ==> ((a:num) EXP (n:num) * (b:num) EXP (n:num)) DIV
          (num_gcd:num#num->num)
          ((a:num) EXP (n:num),(b:num) EXP (n:num)) =
          (if (F:bool)
           then 0
           else ((a:num) * (b:num)) DIV
                (num_gcd:num#num->num) ((a:num),(b:num))) EXP
          (n:num) [10]
      proof
        assume ~((a:num) = 0 \/ (b:num) = 0) [11];
        ~((a:num) = 0) /\ ~((b:num) = 0)
        ==> ((a:num) EXP (n:num) * (b:num) EXP (n:num)) DIV
            (num_gcd:num#num->num)
            ((a:num) EXP (n:num),(b:num) EXP (n:num)) =
            (((a:num) * (b:num)) DIV
             (num_gcd:num#num->num) ((a:num),(b:num))) EXP
            (n:num) [12]
        proof
          assume ~((a:num) = 0) /\ ~((b:num) = 0) [13];
          (num_divides:num->num->bool)
          ((num_gcd:num#num->num) ((a:num),(b:num)))
          ((a:num) * (b:num)) [14]
            by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC NUMBER_RULE),6,13;
          ((a:num) * (b:num)) DIV
          (num_gcd:num#num->num) ((a:num),(b:num)) *
          (num_gcd:num#num->num) ((a:num),(b:num)) =
          (a:num) * (b:num) [15]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM DIVIDES_DIV_MULT]),6,13,14;
          (a:num) * (b:num) =
          ((a:num) * (b:num)) DIV
          (num_gcd:num#num->num) ((a:num),(b:num)) *
          (num_gcd:num#num->num) ((a:num),(b:num)) [16]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC SYM_CONV),6,13,15;
          ((EXP):num->num->num) ((a:num) * (b:num)) =
          ((EXP):num->num->num)
          (((a:num) * (b:num)) DIV
           (num_gcd:num#num->num) ((a:num),(b:num)) *
           (num_gcd:num#num->num) ((a:num),(b:num))) [17]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_TERM_TAC),6,13,16;
          ((a:num) * (b:num)) EXP (n:num) =
          (((a:num) * (b:num)) DIV
           (num_gcd:num#num->num) ((a:num),(b:num)) *
           (num_gcd:num#num->num) ((a:num),(b:num))) EXP
          (n:num) [18]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_THM_TAC),6,13,17;
          ((a:num) * (b:num)) EXP (n:num) =
          (((a:num) * (b:num)) DIV
           (num_gcd:num#num->num) ((a:num),(b:num))) EXP
          (n:num) *
          (num_gcd:num#num->num) ((a:num),(b:num)) EXP (n:num) [19]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM MULT_EXP]),6,13,18;
          ((a:num) * (b:num)) EXP (n:num) =
          (((a:num) * (b:num)) DIV
           (num_gcd:num#num->num) ((a:num),(b:num))) EXP
          (n:num) *
          (num_gcd:num#num->num) ((a:num),(b:num)) EXP (n:num) +
          0 /\
          0 < (num_gcd:num#num->num) ((a:num),(b:num)) EXP (n:num) [20]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [ADD_CLAUSES; LE_1; GCD_ZERO; EXP_EQ_0]),6,13,19;
          ?(r:num).
              ((a:num) * (b:num)) EXP (n:num) =
              (((a:num) * (b:num)) DIV
               (num_gcd:num#num->num) ((a:num),(b:num))) EXP
              (n:num) *
              (num_gcd:num#num->num) ((a:num),(b:num)) EXP (n:num) +
              (r:num) /\
              (r:num) <
              (num_gcd:num#num->num) ((a:num),(b:num)) EXP (n:num) [21]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "0")),6,13,20;
          ((a:num) * (b:num)) EXP (n:num) DIV
          (num_gcd:num#num->num) ((a:num),(b:num)) EXP (n:num) =
          (((a:num) * (b:num)) DIV
           (num_gcd:num#num->num) ((a:num),(b:num))) EXP
          (n:num) [22]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC DIV_UNIQ),6,13,21;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GCD_EXP; GSYM MULT_EXP]),6,13,22;
        ((a:num) EXP (n:num) * (b:num) EXP (n:num)) DIV
        (num_gcd:num#num->num)
        ((a:num) EXP (n:num),(b:num) EXP (n:num)) =
        (((a:num) * (b:num)) DIV
         (num_gcd:num#num->num) ((a:num),(b:num))) EXP
        (n:num) [23]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [DE_MORGAN_THM])),6,11,12;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),6,11,23;
      (if (a:num) = 0 \/ (b:num) = 0
       then 0
       else ((a:num) EXP (n:num) * (b:num) EXP (n:num)) DIV
            (num_gcd:num#num->num)
            ((a:num) EXP (n:num),(b:num) EXP (n:num))) =
      (if (a:num) = 0 \/ (b:num) = 0
       then 0
       else ((a:num) * (b:num)) DIV
            (num_gcd:num#num->num) ((a:num),(b:num))) EXP
      (n:num) [24] by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),6,7,10;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [EXP; GCD_REFL; DIV_1; MULT_CLAUSES]),6,24;
    (if (a:num) = 0 /\ ~((n:num) = 0) \/ (b:num) = 0 /\ ~((n:num) = 0)
     then 0
     else ((a:num) EXP (n:num) * (b:num) EXP (n:num)) DIV
          (num_gcd:num#num->num)
          ((a:num) EXP (n:num),(b:num) EXP (n:num))) =
    (if (a:num) = 0 \/ (b:num) = 0
     then 0
     else ((a:num) * (b:num)) DIV
          (num_gcd:num#num->num) ((a:num),(b:num))) EXP
    (n:num) [25]
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),3,5;
    (if (a:num) EXP (n:num) * (b:num) EXP (n:num) = 0
     then 0
     else ((a:num) EXP (n:num) * (b:num) EXP (n:num)) DIV
          (num_gcd:num#num->num)
          ((a:num) EXP (n:num),(b:num) EXP (n:num))) =
    (if (a:num) * (b:num) = 0
     then 0
     else ((a:num) * (b:num)) DIV
          (num_gcd:num#num->num) ((a:num),(b:num))) EXP
    (n:num) [26]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MULT_EQ_0; EXP_EQ_0]),25;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [lcm]),26;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let LCM_COPRIME_DECOMP = Miz3_inline.prove
 (`!m n:num.
     ?m' n'.
        m' divides m /\ n' divides n /\ coprime(m',n') /\ m' * n' = lcm(m,n)`,
  ("@binding:Library/prime.ml:2005:4:LCM_COPRIME_DECOMP:0", {miz|!(m:num) (n:num).
    ?(m':num) (n':num).
        (num_divides:num->num->bool) (m':num) (m:num) /\
        (num_divides:num->num->bool) (n':num) (n:num) /\
        (num_coprime:num#num->bool) ((m':num),(n':num)) /\
        (m':num) * (n':num) = (num_lcm:num#num->num) ((m:num),(n:num)) [1]
proof
  let m n be num;
  (m:num) = 0
  ==> (?(m':num) (n':num).
           (num_divides:num->num->bool) (m':num) (m:num) /\
           (num_divides:num->num->bool) (n':num) (n:num) /\
           (num_coprime:num#num->bool) ((m':num),(n':num)) /\
           (m':num) * (n':num) =
           (num_lcm:num#num->num) ((m:num),(n:num))) [2]
  proof
    assume (m:num) = 0 [3];
    (num_divides:num->num->bool) 1 (n:num) /\
    (num_coprime:num#num->bool) (0,1) /\
    0 * 1 = 0 [4] by MIZ3_HOL_CONTEXT [""] (CONV_TAC NUMBER_RULE),3;
    ?(m':num) (n':num).
        (num_divides:num->num->bool) (n':num) (n:num) /\
        (num_coprime:num#num->bool) ((m':num),(n':num)) /\
        (m':num) * (n':num) = 0 [5]
      by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY EXISTS_TAC [parse_term "0"; parse_term "1"]),3,4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [DIVIDES_0; COPRIME_0; GCD_0; LCM_0]),3,5;
  ~((m:num) = 0)
  ==> (?(m':num) (n':num).
           (num_divides:num->num->bool) (m':num) (m:num) /\
           (num_divides:num->num->bool) (n':num) (n:num) /\
           (num_coprime:num#num->bool) ((m':num),(n':num)) /\
           (m':num) * (n':num) =
           (num_lcm:num#num->num) ((m:num),(n:num))) [6]
  proof
    assume ~((m:num) = 0) [7];
    !(m':num) (n':num).
        (m:num) = (m':num) * (num_gcd:num#num->num) ((m:num),(n:num)) /\
        (n:num) = (n':num) * (num_gcd:num#num->num) ((m:num),(n:num)) /\
        (num_coprime:num#num->bool) ((m':num),(n':num))
        ==> (?(m':num) (n':num).
                 (num_divides:num->num->bool) (m':num) (m:num) /\
                 (num_divides:num->num->bool) (n':num) (n:num) /\
                 (num_coprime:num#num->bool) ((m':num),(n':num)) /\
                 (m':num) * (n':num) =
                 (num_lcm:num#num->num) ((m:num),(n:num))) [8]
    proof
      let m' n' be num;
      (num_coprime:num#num->bool) ((m':num),(n':num))
      ==> (n':num) * (num_gcd:num#num->num) ((m:num),(n:num)) = (n:num)
      ==> (m':num) * (num_gcd:num#num->num) ((m:num),(n:num)) = (m:num)
      ==> (?(m':num) (n':num).
               (num_divides:num->num->bool) (m':num) (m:num) /\
               (num_divides:num->num->bool) (n':num) (n:num) /\
               (num_coprime:num#num->bool) ((m':num),(n':num)) /\
               (m':num) * (n':num) =
               (num_lcm:num#num->num) ((m:num),(n:num))) [9]
      proof
        assume (num_coprime:num#num->bool) ((m':num),(n':num)) [10];
        assume (n':num) * (num_gcd:num#num->num) ((m:num),(n:num)) =
               (n:num) [11];
        assume (m':num) * (num_gcd:num#num->num) ((m:num),(n:num)) =
               (m:num) [12];
        !(n'':num) (m'':num).
            (num_coprime:num#num->bool) ((n'':num),(m':num)) /\
            (num_coprime:num#num->bool) ((m'':num),(n':num)) /\
            (num_coprime:num#num->bool) ((n'':num),(m'':num)) /\
            (n'':num) * (m'':num) =
            (num_gcd:num#num->num) ((m:num),(n:num))
            ==> (?(m':num) (n':num).
                     (num_divides:num->num->bool) (m':num) (m:num) /\
                     (num_divides:num->num->bool) (n':num) (n:num) /\
                     (num_coprime:num#num->bool) ((m':num),(n':num)) /\
                     (m':num) * (n':num) =
                     (num_lcm:num#num->num) ((m:num),(n:num))) [13]
        proof
          let n'' m'' be num;
          (n'':num) * (m'':num) =
          (num_gcd:num#num->num) ((m:num),(n:num))
          ==> (num_coprime:num#num->bool) ((n'':num),(m'':num))
          ==> (num_coprime:num#num->bool) ((m'':num),(n':num))
          ==> (num_coprime:num#num->bool) ((n'':num),(m':num))
          ==> (?(m':num) (n':num).
                   (num_divides:num->num->bool) (m':num) (m:num) /\
                   (num_divides:num->num->bool) (n':num) (n:num) /\
                   (num_coprime:num#num->bool) ((m':num),(n':num)) /\
                   (m':num) * (n':num) =
                   (num_lcm:num#num->num) ((m:num),(n:num))) [14]
          proof
            assume (n'':num) * (m'':num) =
                   (num_gcd:num#num->num) ((m:num),(n:num)) [15];
            assume (num_coprime:num#num->bool) ((n'':num),(m'':num)) [16];
            assume (num_coprime:num#num->bool) ((m'':num),(n':num)) [17];
            assume (num_coprime:num#num->bool) ((n'':num),(m':num)) [18];
            (num_divides:num->num->bool) ((m':num) * (m'':num)) (m:num) /\
            (num_divides:num->num->bool) ((n':num) * (n'':num)) (n:num) [19]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIVIDES_MUL_L; DIVIDES_REFL; DIVIDES_RMUL; DIVIDES_LMUL]),7,12,11,10,18,17,16,15;
            ~((m:num) = 0)
            ==> (m':num) * (num_gcd:num#num->num) ((m:num),(n:num)) =
                (m:num)
            ==> (n':num) * (num_gcd:num#num->num) ((m:num),(n:num)) =
                (n:num)
            ==> (num_coprime:num#num->bool) ((m':num),(n':num))
            ==> (num_coprime:num#num->bool) ((n'':num),(m':num))
            ==> (num_coprime:num#num->bool) ((m'':num),(n':num))
            ==> (num_coprime:num#num->bool) ((n'':num),(m'':num))
            ==> (n'':num) * (m'':num) =
                (num_gcd:num#num->num) ((m:num),(n:num))
            ==> (((m':num) * (m'':num)) * (n':num) * (n'':num)) *
                (num_gcd:num#num->num) ((m:num),(n:num)) =
                (m:num) * (n:num) [20] by CONV_TAC NUM_RING;
            (((m':num) * (m'':num)) * (n':num) * (n'':num)) *
            (num_gcd:num#num->num) ((m:num),(n:num)) =
            (m:num) * (n:num) [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),7,12,11,10,18,17,16,15,20;
            ~((num_gcd:num#num->num) ((m:num),(n:num)) = 0) /\
            (((m':num) * (m'':num)) * (n':num) * (n'':num)) *
            (num_gcd:num#num->num) ((m:num),(n:num)) =
            (num_lcm:num#num->num) ((m:num),(n:num)) *
            (num_gcd:num#num->num) ((m:num),(n:num)) [22]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MULT_LCM_GCD; GCD_ZERO]),7,12,11,10,18,17,16,15,21;
            ?(d:num).
                ~((d:num) = 0) /\
                (((m':num) * (m'':num)) * (n':num) * (n'':num)) *
                (d:num) =
                (num_lcm:num#num->num) ((m:num),(n:num)) * (d:num) [23]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "gcd(m,n):num")),7,12,11,10,18,17,16,15,22;
            ((m':num) * (m'':num)) * (n':num) * (n'':num) =
            (num_lcm:num#num->num) ((m:num),(n:num)) [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (NUM_RING (parse_term "!d. ~(d = 0) /\\ a * d = b * d ==> a = b"))),7,12,11,10,18,17,16,15,23;
            ((num_divides:num->num->bool) ((m':num) * (m'':num))
             (m:num) /\
             (num_divides:num->num->bool) ((n':num) * (n'':num))
             (n:num)) /\
            ((m':num) * (m'':num)) * (n':num) * (n'':num) =
            (num_lcm:num#num->num) ((m:num),(n:num)) [25]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),7,12,11,10,18,17,16,15,19,24;
            (num_divides:num->num->bool) ((m':num) * (m'':num)) (m:num) /\
            (num_divides:num->num->bool) ((n':num) * (n'':num)) (n:num) /\
            (num_coprime:num#num->bool) ((n'':num),(m':num)) /\
            (num_coprime:num#num->bool) ((n'':num),(m'':num)) /\
            ((m':num) * (m'':num)) * (n':num) * (n'':num) =
            (num_lcm:num#num->num) ((m:num),(n:num)) [26]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [CONJ_ASSOC]),7,12,11,10,18,17,16,15,25;
            (num_divides:num->num->bool) ((m':num) * (m'':num)) (m:num) /\
            (num_divides:num->num->bool) ((n':num) * (n'':num)) (n:num) /\
            (num_coprime:num#num->bool) ((m':num),(n'':num)) /\
            (num_coprime:num#num->bool) ((m'':num),(n'':num)) /\
            ((m':num) * (m'':num)) * (n':num) * (n'':num) =
            (num_lcm:num#num->num) ((m:num),(n:num)) [27]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COPRIME_SYM]),7,12,11,10,18,17,16,15,26;
            (num_divides:num->num->bool) ((m':num) * (m'':num)) (m:num) /\
            (num_divides:num->num->bool) ((n':num) * (n'':num)) (n:num) /\
            (num_coprime:num#num->bool) ((m':num),(n':num)) /\
            (num_coprime:num#num->bool) ((m':num),(n'':num)) /\
            (num_coprime:num#num->bool) ((m'':num),(n':num)) /\
            (num_coprime:num#num->bool) ((m'':num),(n'':num)) /\
            ((m':num) * (m'':num)) * (n':num) * (n'':num) =
            (num_lcm:num#num->num) ((m:num),(n:num)) [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,12,11,10,18,17,16,15,27;
            (num_divides:num->num->bool) ((m':num) * (m'':num)) (m:num) /\
            (num_divides:num->num->bool) ((n':num) * (n'':num)) (n:num) /\
            (num_coprime:num#num->bool)
            ((m':num) * (m'':num),(n':num) * (n'':num)) /\
            ((m':num) * (m'':num)) * (n':num) * (n'':num) =
            (num_lcm:num#num->num) ((m:num),(n:num)) [29]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COPRIME_LMUL; COPRIME_RMUL; GSYM CONJ_ASSOC]),7,12,11,10,18,17,16,15,28;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "m' * m'':num"; parse_term "n' * n'':num"]),7,12,11,10,18,17,16,15,29;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),7,12,11,10,14;
        !(m1:num) (m2:num).
            (num_coprime:num#num->bool) ((m1:num),(m':num)) /\
            (num_coprime:num#num->bool) ((m2:num),(n':num)) /\
            (num_coprime:num#num->bool) ((m1:num),(m2:num)) /\
            (m1:num) * (m2:num) =
            (num_gcd:num#num->num) ((m:num),(n:num))
            ==> (?(m':num) (n':num).
                     (num_divides:num->num->bool) (m':num) (m:num) /\
                     (num_divides:num->num->bool) (n':num) (n:num) /\
                     (num_coprime:num#num->bool) ((m':num),(n':num)) /\
                     (m':num) * (n':num) =
                     (num_lcm:num#num->num) ((m:num),(n:num))) [30]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "n'':num"; parse_term "m'':num"]),7,12,11,10,13;
        ((num_coprime:num#num->bool) ((m':num),(n':num)) /\
         ~((num_gcd:num#num->num) ((m:num),(n:num)) = 0)
         ==> (?(m1:num) (m2:num).
                  (num_coprime:num#num->bool) ((m1:num),(m':num)) /\
                  (num_coprime:num#num->bool) ((m2:num),(n':num)) /\
                  (num_coprime:num#num->bool) ((m1:num),(m2:num)) /\
                  (m1:num) * (m2:num) =
                  (num_gcd:num#num->num) ((m:num),(n:num))))
        ==> (?(m':num) (n':num).
                 (num_divides:num->num->bool) (m':num) (m:num) /\
                 (num_divides:num->num->bool) (n':num) (n:num) /\
                 (num_coprime:num#num->bool) ((m':num),(n':num)) /\
                 (m':num) * (n':num) =
                 (num_lcm:num#num->num) ((m:num),(n:num))) [31]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GCD_ZERO; LEFT_IMP_EXISTS_THM]),7,12,11,10,30;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "m':num"; parse_term "n':num"; parse_term "gcd(m,n)"]
     COPRIME_PAIR_DECOMP)),7,12,11,10,31;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) STRIP_ASSUME_TAC GSYM)),7,9;
    !(a':num) (b':num).
        (m:num) = (a':num) * (num_gcd:num#num->num) ((m:num),(n:num)) /\
        (n:num) = (b':num) * (num_gcd:num#num->num) ((m:num),(n:num)) /\
        (num_coprime:num#num->bool) ((a':num),(b':num))
        ==> (?(m':num) (n':num).
                 (num_divides:num->num->bool) (m':num) (m:num) /\
                 (num_divides:num->num->bool) (n':num) (n:num) /\
                 (num_coprime:num#num->bool) ((m':num),(n':num)) /\
                 (m':num) * (n':num) =
                 (num_lcm:num#num->num) ((m:num),(n:num))) [32]
      by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY X_GEN_TAC [parse_term "m':num"; parse_term "n':num"]),7,8;
    (?(a':num) (b':num).
         (m:num) = (a':num) * (num_gcd:num#num->num) ((m:num),(n:num)) /\
         (n:num) = (b':num) * (num_gcd:num#num->num) ((m:num),(n:num)) /\
         (num_coprime:num#num->bool) ((a':num),(b':num)))
    ==> (?(m':num) (n':num).
             (num_divides:num->num->bool) (m':num) (m:num) /\
             (num_divides:num->num->bool) (n':num) (n:num) /\
             (num_coprime:num#num->bool) ((m':num),(n':num)) /\
             (m':num) * (n':num) =
             (num_lcm:num#num->num) ((m:num),(n:num))) [33]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [GCD_ZERO; LEFT_IMP_EXISTS_THM]),7,32;
    ?(m':num) (n':num).
        (num_divides:num->num->bool) (m':num) (m:num) /\
        (num_divides:num->num->bool) (n':num) (n:num) /\
        (num_coprime:num#num->bool) ((m':num),(n':num)) /\
        (m':num) * (n':num) = (num_lcm:num#num->num) ((m:num),(n:num)) [34]
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (ISPECL [parse_term "m:num"; parse_term "n:num"] GCD_COPRIME_EXISTS)),7,33;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),7,34;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "m = 0")),2,6;
|miz}));;

let LE_LCM = Miz3_inline.prove
 (`(!m n. m <= lcm(m,n) <=> n = 0 ==> m = 0) /\
   (!m n. n <= lcm(m,n) <=> m = 0 ==> n = 0)`,
  ("@binding:Library/prime.ml:2031:4:LE_LCM:0", {miz|(!(m:num) (n:num).
     ((m:num) <= (num_lcm:num#num->num) ((m:num),(n:num))) =
     ((n:num) = 0 ==> (m:num) = 0)) /\
(!(m:num) (n:num).
     ((n:num) <= (num_lcm:num#num->num) ((m:num),(n:num))) =
     ((m:num) = 0 ==> (n:num) = 0)) [1]
proof
  !(n:num) (m:num).
      ((m:num) <= (num_lcm:num#num->num) ((m:num),(n:num))) =
      ((n:num) = 0 ==> (m:num) = 0) [2]
  proof
    let n m be num;
    (n:num) = 0
    ==> (m:num) = 0
    ==> ((m:num) <= (num_lcm:num#num->num) ((m:num),(n:num))) =
        ((n:num) = 0 ==> (m:num) = 0) [3]
    proof
      assume (n:num) = 0 [4];
      assume (m:num) = 0 [5];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LCM_0; LE_REFL; LE]),5,4;
    ~((n:num) = 0)
    ==> (m:num) = 0
    ==> ((m:num) <= (num_lcm:num#num->num) ((m:num),(n:num))) =
        ((n:num) = 0 ==> (m:num) = 0) [6]
    proof
      assume ~((n:num) = 0) [7];
      assume (m:num) = 0 [8];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LCM_0; LE_REFL; LE]),8,7;
    (n:num) = 0
    ==> ~((m:num) = 0)
    ==> ((m:num) <= (num_lcm:num#num->num) ((m:num),(n:num))) =
        ((n:num) = 0 ==> (m:num) = 0) [9]
    proof
      assume (n:num) = 0 [10];
      assume ~((m:num) = 0) [11];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LCM_0; LE_REFL; LE]),11,10;
    ~((n:num) = 0)
    ==> ~((m:num) = 0)
    ==> ((m:num) <= (num_lcm:num#num->num) ((m:num),(n:num))) =
        ((n:num) = 0 ==> (m:num) = 0) [12]
    proof
      assume ~((n:num) = 0) [13];
      assume ~((m:num) = 0) [14];
      (num_divides:num->num->bool) (m:num)
      ((num_lcm:num#num->num) ((m:num),(n:num))) /\
      ((num_lcm:num#num->num) ((m:num),(n:num)) = 0 ==> (m:num) = 0) [15]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LCM; LCM_ZERO]),14,13;
      (m:num) <= (num_lcm:num#num->num) ((m:num),(n:num)) [16]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC DIVIDES_LE_IMP),14,13,15;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [LCM_0; LE_REFL; LE]),14,13,16;
  qed
    by MIZ3_HOL_BRANCHES [] 4 (MAP_EVERY ASM_CASES_TAC [parse_term "m = 0"; parse_term "n = 0"]),3,6,9,12;
  !(m:num) (n:num).
      ((n:num) <= (num_lcm:num#num->num) ((m:num),(n:num))) =
      ((m:num) = 0 ==> (n:num) = 0) [17]
  proof
    let m n be num;
    (n:num) = 0
    ==> (m:num) = 0
    ==> ((n:num) <= (num_lcm:num#num->num) ((m:num),(n:num))) =
        ((m:num) = 0 ==> (n:num) = 0) [18]
    proof
      assume (n:num) = 0 [19];
      assume (m:num) = 0 [20];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LCM_0; LE_REFL; LE]),20,19;
    ~((n:num) = 0)
    ==> (m:num) = 0
    ==> ((n:num) <= (num_lcm:num#num->num) ((m:num),(n:num))) =
        ((m:num) = 0 ==> (n:num) = 0) [21]
    proof
      assume ~((n:num) = 0) [22];
      assume (m:num) = 0 [23];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LCM_0; LE_REFL; LE]),23,22;
    (n:num) = 0
    ==> ~((m:num) = 0)
    ==> ((n:num) <= (num_lcm:num#num->num) ((m:num),(n:num))) =
        ((m:num) = 0 ==> (n:num) = 0) [24]
    proof
      assume (n:num) = 0 [25];
      assume ~((m:num) = 0) [26];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LCM_0; LE_REFL; LE]),26,25;
    ~((n:num) = 0)
    ==> ~((m:num) = 0)
    ==> ((n:num) <= (num_lcm:num#num->num) ((m:num),(n:num))) =
        ((m:num) = 0 ==> (n:num) = 0) [27]
    proof
      assume ~((n:num) = 0) [28];
      assume ~((m:num) = 0) [29];
      (num_divides:num->num->bool) (n:num)
      ((num_lcm:num#num->num) ((m:num),(n:num))) /\
      ((num_lcm:num#num->num) ((m:num),(n:num)) = 0 ==> (n:num) = 0) [30]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LCM; LCM_ZERO]),29,28;
      (n:num) <= (num_lcm:num#num->num) ((m:num),(n:num)) [31]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC DIVIDES_LE_IMP),29,28,30;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [LCM_0; LE_REFL; LE]),29,28,31;
  qed
    by MIZ3_HOL_BRANCHES [] 4 (MAP_EVERY ASM_CASES_TAC [parse_term "m = 0"; parse_term "n = 0"]),18,21,24,27;
qed by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,17;
|miz}));;

let LCM_LE_MULT = Miz3_inline.prove
 (`!m n. lcm(m,n) <= m * n`,
  ("@binding:Library/prime.ml:2040:4:LCM_LE_MULT:0", {miz|!(m:num) (n:num).
    (num_lcm:num#num->num) ((m:num),(n:num)) <= (m:num) * (n:num) [1]
proof
  let m n be num;
  (m:num) * (n:num) = 0 ==> 0 <= (m:num) * (n:num) [2]
  proof
    assume (m:num) * (n:num) = 0 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [LE_REFL; DIV_LE]),3;
  ~((m:num) * (n:num) = 0)
  ==> ((m:num) * (n:num)) DIV (num_gcd:num#num->num) ((m:num),(n:num)) <=
      (m:num) * (n:num) [4]
  proof
    assume ~((m:num) * (n:num) = 0) [5];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [LE_REFL; DIV_LE]),5;
  (if (m:num) * (n:num) = 0
   then 0
   else ((m:num) * (n:num)) DIV
        (num_gcd:num#num->num) ((m:num),(n:num))) <=
  (m:num) * (n:num) [6] by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [lcm]),6;
|miz}));;

let LCM_EQ_MULT = Miz3_inline.prove
 (`!m n. lcm(m,n) = m * n <=> m = 0 \/ n = 0 \/ coprime(m,n)`,
  ("@binding:Library/prime.ml:2045:4:LCM_EQ_MULT:0", {miz|!(m:num) (n:num).
    ((num_lcm:num#num->num) ((m:num),(n:num)) = (m:num) * (n:num)) =
    ((m:num) = 0 \/
     (n:num) = 0 \/
     (num_coprime:num#num->bool) ((m:num),(n:num))) [1]
proof
  let m n be num;
  (n:num) = 0
  ==> (m:num) = 0
  ==> ((num_lcm:num#num->num) ((m:num),(n:num)) = (m:num) * (n:num)) =
      ((m:num) = 0 \/
       (n:num) = 0 \/
       (num_coprime:num#num->bool) ((m:num),(n:num))) [2]
  proof
    assume (n:num) = 0 [3];
    assume (m:num) = 0 [4];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LCM_0; MULT_CLAUSES]),4,3;
  ~((n:num) = 0)
  ==> (m:num) = 0
  ==> ((num_lcm:num#num->num) ((m:num),(n:num)) = (m:num) * (n:num)) =
      ((m:num) = 0 \/
       (n:num) = 0 \/
       (num_coprime:num#num->bool) ((m:num),(n:num))) [5]
  proof
    assume ~((n:num) = 0) [6];
    assume (m:num) = 0 [7];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LCM_0; MULT_CLAUSES]),7,6;
  (n:num) = 0
  ==> ~((m:num) = 0)
  ==> ((num_lcm:num#num->num) ((m:num),(n:num)) = (m:num) * (n:num)) =
      ((m:num) = 0 \/
       (n:num) = 0 \/
       (num_coprime:num#num->bool) ((m:num),(n:num))) [8]
  proof
    assume (n:num) = 0 [9];
    assume ~((m:num) = 0) [10];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LCM_0; MULT_CLAUSES]),10,9;
  ~((n:num) = 0)
  ==> ~((m:num) = 0)
  ==> ((num_lcm:num#num->num) ((m:num),(n:num)) = (m:num) * (n:num)) =
      ((m:num) = 0 \/
       (n:num) = 0 \/
       (num_coprime:num#num->bool) ((m:num),(n:num))) [11]
  proof
    assume ~((n:num) = 0) [12];
    assume ~((m:num) = 0) [13];
    ((num_lcm:num#num->num) ((m:num),(n:num)) = (m:num) * (n:num)) =
    (num_coprime:num#num->bool) ((m:num),(n:num)) [14]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [lcm; DIV_EQ_SELF; MULT_EQ_0; COPRIME_GCD]),13,12;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [LCM_0; MULT_CLAUSES]),13,12,14;
qed
  by MIZ3_HOL_BRANCHES [] 4 (MAP_EVERY ASM_CASES_TAC [parse_term "m = 0"; parse_term "n = 0"]),2,5,8,11;
|miz}));;

let MAX_LE_LCM_EQ = Miz3_inline.prove
 (`!m n. MAX m n <= lcm(m,n) <=> (m = 0 <=> n = 0)`,
  ("@binding:Library/prime.ml:2052:4:MAX_LE_LCM_EQ:0", {miz|!(m:num) (n:num).
    ((MAX:num->num->num) (m:num) (n:num) <=
     (num_lcm:num#num->num) ((m:num),(n:num))) =
    ((m:num) = 0) =
    (n:num) =
    0 [1]
proof
  let m n be num;
  (m:num) <= (n:num)
  ==> ((n:num) <= (num_lcm:num#num->num) ((m:num),(n:num))) =
      ((m:num) = 0) =
      (n:num) =
      0 [2]
  proof
    assume (m:num) <= (n:num) [3];
    ((m:num) = 0 ==> (n:num) = 0) = ((m:num) = 0) = (n:num) = 0 [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_ARITH_TAC),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LE_LCM]),3,4;
  ~((m:num) <= (n:num))
  ==> ((m:num) <= (num_lcm:num#num->num) ((m:num),(n:num))) =
      ((m:num) = 0) =
      (n:num) =
      0 [5]
  proof
    assume ~((m:num) <= (n:num)) [6];
    ((n:num) = 0 ==> (m:num) = 0) = ((m:num) = 0) = (n:num) = 0 [7]
      by MIZ3_HOL_CONTEXT [""] (ASM_ARITH_TAC),6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LE_LCM]),6,7;
  ((if (m:num) <= (n:num) then (n:num) else (m:num)) <=
   (num_lcm:num#num->num) ((m:num),(n:num))) =
  ((m:num) = 0) =
  (n:num) =
  0 [8] by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MAX]),8;
|miz}));;

let MAX_LE_LCM = Miz3_inline.prove
 (`!m n. (m = 0 <=> n = 0) ==> MAX m n <= lcm(m,n)`,
  ("@binding:Library/prime.ml:2058:4:MAX_LE_LCM:0", {miz|!(m:num) (n:num).
    ((m:num) = 0) = (n:num) = 0
    ==> (MAX:num->num->num) (m:num) (n:num) <=
        (num_lcm:num#num->num) ((m:num),(n:num)) [1] by REWRITE_TAC [MAX_LE_LCM_EQ];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Iterated GCD and LCM over a finite set (or one with finite support).      *)
(* ------------------------------------------------------------------------- *)

let NEUTRAL_GCD = Miz3_inline.prove
 (`neutral (\m n. gcd(m,n)) = 0`,
  ("@binding:Library/prime.ml:2066:4:NEUTRAL_GCD:0", {miz|(neutral:(num->num->num)->num)
(\(m:num) (n:num). (num_gcd:num#num->num) ((m:num),(n:num))) =
0 [1]
proof
  !(y:num).
      (\(x:num).
           !(y:num).
               (num_gcd:num#num->num) ((x:num),(y:num)) = (y:num) /\
               (num_gcd:num#num->num) ((y:num),(x:num)) = (y:num))
      (y:num) =
      (y:num) =
      0 [2] by MIZ3_HOL_RAW (fun () -> (fun _ -> (MESON_TAC [GCD_0])));
  (@(x:num).
       !(y:num).
           (num_gcd:num#num->num) ((x:num),(y:num)) = (y:num) /\
           (num_gcd:num#num->num) ((y:num),(x:num)) = (y:num)) =
  0 [3] by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SELECT_UNIQUE),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [neutral]),3;
|miz}));;

let MONOIDAL_GCD = Miz3_inline.prove
 (`monoidal (\m n:num. gcd(m,n))`,
  ("@binding:Library/prime.ml:2070:4:MONOIDAL_GCD:0", {miz|(monoidal:(num->num->num)->bool)
(\(m:num) (n:num). (num_gcd:num#num->num) ((m:num),(n:num))) [1]
proof
  (!(x:num) (y:num).
       (num_gcd:num#num->num) ((x:num),(y:num)) =
       (num_gcd:num#num->num) ((y:num),(x:num))) /\
  (!(x:num) (y:num) (z:num).
       (num_gcd:num#num->num)
       ((x:num),(num_gcd:num#num->num) ((y:num),(z:num))) =
       (num_gcd:num#num->num)
       ((num_gcd:num#num->num) ((x:num),(y:num)),(z:num))) [2]
    by MESON_TAC [GCD_ASSOC; GCD_SYM];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [monoidal; NEUTRAL_GCD; GCD_0]),2;
|miz}));;

let NEUTRAL_LCM = Miz3_inline.prove
 (`neutral (\m n. lcm(m,n)) = 1`,
  ("@binding:Library/prime.ml:2075:4:NEUTRAL_LCM:0", {miz|(neutral:(num->num->num)->num)
(\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num))) =
1 [1]
proof
  !(y:num).
      (\(x:num).
           !(y:num).
               (num_lcm:num#num->num) ((x:num),(y:num)) = (y:num) /\
               (num_lcm:num#num->num) ((y:num),(x:num)) = (y:num))
      (y:num) =
      (y:num) =
      1 [2] by MIZ3_HOL_RAW (fun () -> (fun _ -> (MESON_TAC [LCM_1])));
  (@(x:num).
       !(y:num).
           (num_lcm:num#num->num) ((x:num),(y:num)) = (y:num) /\
           (num_lcm:num#num->num) ((y:num),(x:num)) = (y:num)) =
  1 [3] by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SELECT_UNIQUE),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [neutral]),3;
|miz}));;

let MONOIDAL_LCM = Miz3_inline.prove
 (`monoidal (\m n:num. lcm(m,n))`,
  ("@binding:Library/prime.ml:2079:4:MONOIDAL_LCM:0", {miz|(monoidal:(num->num->num)->bool)
(\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num))) [1]
proof
  (!(x:num) (y:num).
       (num_lcm:num#num->num) ((x:num),(y:num)) =
       (num_lcm:num#num->num) ((y:num),(x:num))) /\
  (!(x:num) (y:num) (z:num).
       (num_lcm:num#num->num)
       ((x:num),(num_lcm:num#num->num) ((y:num),(z:num))) =
       (num_lcm:num#num->num)
       ((num_lcm:num#num->num) ((x:num),(y:num)),(z:num))) [2]
    by MESON_TAC [LCM_ASSOC; LCM_SYM];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [monoidal; NEUTRAL_LCM; LCM_1]),2;
|miz}));;

let ITERATE_GCD_DIVIDES = Miz3_inline.prove
 (`!f k i:K.
        FINITE k /\ i IN k
        ==> iterate (\m n:num. gcd(m,n)) k f divides f i`,
  ("@binding:Library/prime.ml:2084:4:ITERATE_GCD_DIVIDES:0", {miz|!(f:K->num) (k:K->bool) (i:K).
    (FINITE:(K->bool)->bool) (k:K->bool) /\ (i:K) IN (k:K->bool)
    ==> (num_divides:num->num->bool)
        ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
         (\(m:num) (n:num). (num_gcd:num#num->num) ((m:num),(n:num)))
         (k:K->bool)
        (f:K->num))
        ((f:K->num) (i:K)) [1]
proof
  let f be K->num;
  (!(i:K).
       (i:K) IN {}
       ==> (num_divides:num->num->bool)
           ((neutral:(num->num->num)->num)
           (\(m:num) (n:num). (num_gcd:num#num->num) ((m:num),(n:num))))
           ((f:K->num) (i:K))) /\
  (!(x:K) (k:K->bool).
       (!(i:K).
            (i:K) IN (k:K->bool)
            ==> (num_divides:num->num->bool)
                ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
                 (\(m:num) (n:num).
                      (num_gcd:num#num->num) ((m:num),(n:num)))
                 (k:K->bool)
                (f:K->num))
                ((f:K->num) (i:K))) /\
       ~((x:K) IN (k:K->bool)) /\
       (FINITE:(K->bool)->bool) (k:K->bool)
       ==> (num_divides:num->num->bool)
           ((num_gcd:num#num->num)
           ((f:K->num) (x:K),
            (iterate:(num->num->num)->(K->bool)->(K->num)->num)
            (\(m:num) (n:num).
                 (num_gcd:num#num->num) ((m:num),(n:num)))
            (k:K->bool)
            (f:K->num)))
           ((f:K->num) (x:K)) /\
           (!(i:K).
                (i:K) IN (k:K->bool)
                ==> (num_divides:num->num->bool)
                    ((num_gcd:num#num->num)
                    ((f:K->num) (x:K),
                     (iterate:(num->num->num)->(K->bool)->(K->num)->num)
                     (\(m:num) (n:num).
                          (num_gcd:num#num->num) ((m:num),(n:num)))
                     (k:K->bool)
                     (f:K->num)))
                    ((f:K->num) (i:K)))) [2]
    by MESON_TAC [NOT_IN_EMPTY; GCD; DIVIDES_REFL; DIVIDES_TRANS];
  (!(i:K).
       (i:K) IN {}
       ==> (num_divides:num->num->bool)
           ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
            (\(m:num) (n:num).
                 (num_gcd:num#num->num) ((m:num),(n:num)))
            {}
           (f:K->num))
           ((f:K->num) (i:K))) /\
  (!(x:K) (k:K->bool).
       (!(i:K).
            (i:K) IN (k:K->bool)
            ==> (num_divides:num->num->bool)
                ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
                 (\(m:num) (n:num).
                      (num_gcd:num#num->num) ((m:num),(n:num)))
                 (k:K->bool)
                (f:K->num))
                ((f:K->num) (i:K))) /\
       ~((x:K) IN (k:K->bool)) /\
       (FINITE:(K->bool)->bool) (k:K->bool)
       ==> (!(i:K).
                (i:K) IN (x:K) INSERT (k:K->bool)
                ==> (num_divides:num->num->bool)
                    ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
                     (\(m:num) (n:num).
                          (num_gcd:num#num->num) ((m:num),(n:num)))
                     ((x:K) INSERT (k:K->bool))
                    (f:K->num))
                    ((f:K->num) (i:K)))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [FORALL_IN_INSERT; MATCH_MP ITERATE_CLAUSES MONOIDAL_GCD]),2;
  !(k:K->bool).
      (FINITE:(K->bool)->bool) (k:K->bool)
      ==> (!(i:K).
               (i:K) IN (k:K->bool)
               ==> (num_divides:num->num->bool)
                   ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
                    (\(m:num) (n:num).
                         (num_gcd:num#num->num) ((m:num),(n:num)))
                    (k:K->bool)
                   (f:K->num))
                   ((f:K->num) (i:K))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),4;
|miz}));;

let ITERATE_GCD_DIVIDES_EQ = Miz3_inline.prove
 (`!f k i:K.
        i IN k
        ==> (iterate (\m n:num. gcd(m,n)) k f divides f i <=>
             FINITE {j | j IN k /\ ~(f j = 0)} \/ f i = 0)`,
  ("@binding:Library/prime.ml:2093:4:ITERATE_GCD_DIVIDES_EQ:0", {miz|!(f:K->num) (k:K->bool) (i:K).
    (i:K) IN (k:K->bool)
    ==> (num_divides:num->num->bool)
        ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
         (\(m:num) (n:num). (num_gcd:num#num->num) ((m:num),(n:num)))
         (k:K->bool)
        (f:K->num))
        ((f:K->num) (i:K)) =
        ((FINITE:(K->bool)->bool)
         {(j:K) | (j:K) IN (k:K->bool) /\ ~((f:K->num) (j:K) = 0)} \/
         (f:K->num) (i:K) = 0) [1]
proof
  !(k:K->bool) (f:K->num) (i:K).
      (i:K) IN (k:K->bool)
      ==> (num_divides:num->num->bool)
          ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
           (\(m:num) (n:num). (num_gcd:num#num->num) ((m:num),(n:num)))
           (k:K->bool)
          (f:K->num))
          ((f:K->num) (i:K)) =
          ((FINITE:(K->bool)->bool)
           {(j:K) | (j:K) IN (k:K->bool) /\ ~((f:K->num) (j:K) = 0)} \/
           (f:K->num) (i:K) = 0) [2]
  proof
    let k be K->bool;
    let f be K->num;
    let i be K;
    assume (i:K) IN (k:K->bool) [3];
    (f:K->num) (i:K) = 0
    ==> (num_divides:num->num->bool)
        ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
         (\(m:num) (n:num). (num_gcd:num#num->num) ((m:num),(n:num)))
         (k:K->bool)
        (f:K->num))
        ((f:K->num) (i:K)) =
        ((FINITE:(K->bool)->bool)
         {(j:K) | (j:K) IN (k:K->bool) /\ ~((f:K->num) (j:K) = 0)} \/
         (f:K->num) (i:K) = 0) [4]
    proof
      assume (f:K->num) (i:K) = 0 [5];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [DIVIDES_0]),3,5;
    ~((f:K->num) (i:K) = 0)
    ==> (num_divides:num->num->bool)
        ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
         (\(m:num) (n:num). (num_gcd:num#num->num) ((m:num),(n:num)))
         (k:K->bool)
        (f:K->num))
        ((f:K->num) (i:K)) =
        ((FINITE:(K->bool)->bool)
         {(j:K) | (j:K) IN (k:K->bool) /\ ~((f:K->num) (j:K) = 0)} \/
         (f:K->num) (i:K) = 0) [6]
    proof
      assume ~((f:K->num) (i:K) = 0) [7];
      ((((==>) :bool->bool->bool)
        ((FINITE :(K->bool)->bool)
         ((GSPEC :(K->bool)->K->bool)
          (\(v :K).
           (((?) :(K->bool)->bool)
            (\(x :K).
             ((((SETSPEC :K->bool->K->bool) (v :K))
               ((((/\) :bool->bool->bool)
                 ((((IN) :K->(K->bool)->bool) (x :K)) (k :K->bool)))
                (((~) :bool->bool)
                 ((((=) :num->num->bool) ((f :K->num) (x :K)))
                  ((NUMERAL :num->num) (_0 :num)))))) (x :K))))))))
       ((((=) :bool->bool->bool)
         (((num_divides :num->num->bool)
           ((((iterate :(num->num->num)->(K->bool)->(K->num)->num)
              (\(m :num).
               (\(n :num).
                ((num_gcd :num#num->num)
                 ((((,) :num->num->num#num) (m :num)) (n :num))))))
             ((GSPEC :(K->bool)->K->bool)
              (\(v :K).
               (((?) :(K->bool)->bool)
                (\(x :K).
                 ((((SETSPEC :K->bool->K->bool) (v :K))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :K->(K->bool)->bool) (x :K)) (k :K->bool)))
                    (((~) :bool->bool)
                     ((((=) :num->num->bool) ((f :K->num) (x :K)))
                      ((NUMERAL :num->num) (_0 :num)))))) (x :K)))))))
            (f :K->num))) ((f :K->num) (i :K)))) (T :bool))) [8]
      proof
        assume (FINITE:(K->bool)->bool)
               {(x:K) | (x:K) IN (k:K->bool) /\ ~((f:K->num) (x:K) = 0)} [9];
        ((((/\) :bool->bool->bool)
          ((FINITE :(K->bool)->bool)
           ((GSPEC :(K->bool)->K->bool)
            (\(v :K).
             (((?) :(K->bool)->bool)
              (\(x :K).
               ((((SETSPEC :K->bool->K->bool) (v :K))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :K->(K->bool)->bool) (x :K)) (k :K->bool)))
                  (((~) :bool->bool)
                   ((((=) :num->num->bool) ((f :K->num) (x :K)))
                    ((NUMERAL :num->num) (_0 :num)))))) (x :K))))))))
         ((((IN) :K->(K->bool)->bool) (i :K))
          ((GSPEC :(K->bool)->K->bool)
           (\(v :K).
            (((?) :(K->bool)->bool)
             (\(x :K).
              ((((SETSPEC :K->bool->K->bool) (v :K))
                ((((/\) :bool->bool->bool)
                  ((((IN) :K->(K->bool)->bool) (x :K)) (k :K->bool)))
                 (((~) :bool->bool)
                  ((((=) :num->num->bool) ((f :K->num) (x :K)))
                   ((NUMERAL :num->num) (_0 :num)))))) (x :K)))))))) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [IN_ELIM_THM]),3,7,9;
        (num_divides:num->num->bool)
        ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
         (\(m:num) (n:num). (num_gcd:num#num->num) ((m:num),(n:num)))
         {(x:K) | (x:K) IN (k:K->bool) /\ ~((f:K->num) (x:K) = 0)}
        (f:K->num))
        ((f:K->num) (i:K)) [11]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC ITERATE_GCD_DIVIDES),3,7,9,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [DIVIDES_ZERO]),3,7,9,11;
      ~(FINITE:(K->bool)->bool)
       {(x:K) | (x:K) IN (k:K->bool) /\ ~((f:K->num) (x:K) = 0)}
      ==> (num_divides:num->num->bool) 0 ((f:K->num) (i:K)) = (F:bool) [12]
      proof
        assume ~(FINITE:(K->bool)->bool)
                {(x:K) | (x:K) IN (k:K->bool) /\
                         ~((f:K->num) (x:K) = 0)} [13];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [DIVIDES_ZERO]),3,7,13;
      ((((=) :bool->bool->bool)
        (((num_divides :num->num->bool)
          ((((COND :bool->num->num->num)
             ((FINITE :(K->bool)->bool)
              ((GSPEC :(K->bool)->K->bool)
               (\(v :K).
                (((?) :(K->bool)->bool)
                 (\(x :K).
                  ((((SETSPEC :K->bool->K->bool) (v :K))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :K->(K->bool)->bool) (x :K))
                       (k :K->bool)))
                     (((~) :bool->bool)
                      ((((=) :num->num->bool) ((f :K->num) (x :K)))
                       ((NUMERAL :num->num) (_0 :num)))))) (x :K))))))))
            ((((iterate :(num->num->num)->(K->bool)->(K->num)->num)
               (\(m :num).
                (\(n :num).
                 ((num_gcd :num#num->num)
                  ((((,) :num->num->num#num) (m :num)) (n :num))))))
              ((GSPEC :(K->bool)->K->bool)
               (\(v :K).
                (((?) :(K->bool)->bool)
                 (\(x :K).
                  ((((SETSPEC :K->bool->K->bool) (v :K))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :K->(K->bool)->bool) (x :K))
                       (k :K->bool)))
                     (((~) :bool->bool)
                      ((((=) :num->num->bool) ((f :K->num) (x :K)))
                       ((NUMERAL :num->num) (_0 :num)))))) (x :K)))))))
             (f :K->num))) ((NUMERAL :num->num) (_0 :num))))
         ((f :K->num) (i :K))))
       ((FINITE :(K->bool)->bool)
        ((GSPEC :(K->bool)->K->bool)
         (\(v :K).
          (((?) :(K->bool)->bool)
           (\(j :K).
            ((((SETSPEC :K->bool->K->bool) (v :K))
              ((((/\) :bool->bool->bool)
                ((((IN) :K->(K->bool)->bool) (j :K)) (k :K->bool)))
               (((~) :bool->bool)
                ((((=) :num->num->bool) ((f :K->num) (j :K)))
                 ((NUMERAL :num->num) (_0 :num)))))) (j :K)))))))) [14]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),3,7,8,12;
      (num_divides:num->num->bool)
      (if (FINITE:(K->bool)->bool)
          ((support:(num->num->num)->(K->num)->(K->bool)->K->bool)
           (\(m:num) (n:num). (num_gcd:num#num->num) ((m:num),(n:num)))
           (f:K->num)
          (k:K->bool))
       then (iterate:(num->num->num)->(K->bool)->(K->num)->num)
            (\(m:num) (n:num).
                 (num_gcd:num#num->num) ((m:num),(n:num)))
            ((support:(num->num->num)->(K->num)->(K->bool)->K->bool)
             (\(m:num) (n:num).
                  (num_gcd:num#num->num) ((m:num),(n:num)))
             (f:K->num)
            (k:K->bool))
            (f:K->num)
       else (neutral:(num->num->num)->num)
            (\(m:num) (n:num).
                 (num_gcd:num#num->num) ((m:num),(n:num))))
      ((f:K->num) (i:K)) =
      (FINITE:(K->bool)->bool)
      {(j:K) | (j:K) IN (k:K->bool) /\ ~((f:K->num) (j:K) = 0)} [15]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [support; NEUTRAL_GCD]),3,7,14;
      (num_divides:num->num->bool)
      ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
       (\(m:num) (n:num). (num_gcd:num#num->num) ((m:num),(n:num)))
       (k:K->bool)
      (f:K->num))
      ((f:K->num) (i:K)) =
      (FINITE:(K->bool)->bool)
      {(j:K) | (j:K) IN (k:K->bool) /\ ~((f:K->num) (j:K) = 0)} [16]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [ITERATE_EXPAND_CASES]),3,7,15;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [DIVIDES_0]),3,7,16;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "f(i:K) = 0")),3,4,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let DIVIDES_ITERATE_GCD = Miz3_inline.prove
 (`!f (k:K->bool) d.
        FINITE k
        ==> (d divides iterate (\m n:num. gcd(m,n)) k f <=>
             !i. i IN k ==> d divides f i)`,
  ("@binding:Library/prime.ml:2106:4:DIVIDES_ITERATE_GCD:0", {miz|!(f:K->num) (k:K->bool) (d:num).
    (FINITE:(K->bool)->bool) (k:K->bool)
    ==> (num_divides:num->num->bool) (d:num)
        ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
         (\(m:num) (n:num). (num_gcd:num#num->num) ((m:num),(n:num)))
         (k:K->bool)
        (f:K->num)) =
        (!(i:K).
             (i:K) IN (k:K->bool)
             ==> (num_divides:num->num->bool) (d:num)
                 ((f:K->num) (i:K))) [1]
proof
  let f be K->num;
  (!(d:num).
       (num_divides:num->num->bool) (d:num)
       ((neutral:(num->num->num)->num)
       (\(m:num) (n:num). (num_gcd:num#num->num) ((m:num),(n:num)))) =
       (!(i:K).
            (i:K) IN {}
            ==> (num_divides:num->num->bool) (d:num) ((f:K->num) (i:K)))) /\
  (!(x:K) (k:K->bool).
       (!(d:num).
            (num_divides:num->num->bool) (d:num)
            ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
             (\(m:num) (n:num).
                  (num_gcd:num#num->num) ((m:num),(n:num)))
             (k:K->bool)
            (f:K->num)) =
            (!(i:K).
                 (i:K) IN (k:K->bool)
                 ==> (num_divides:num->num->bool) (d:num)
                     ((f:K->num) (i:K)))) /\
       ~((x:K) IN (k:K->bool)) /\
       (FINITE:(K->bool)->bool) (k:K->bool)
       ==> (!(d:num).
                (num_divides:num->num->bool) (d:num)
                ((num_gcd:num#num->num)
                ((f:K->num) (x:K),
                 (iterate:(num->num->num)->(K->bool)->(K->num)->num)
                 (\(m:num) (n:num).
                      (num_gcd:num#num->num) ((m:num),(n:num)))
                 (k:K->bool)
                 (f:K->num))) =
                ((num_divides:num->num->bool) (d:num)
                 ((f:K->num) (x:K)) /\
                 (!(i:K).
                      (i:K) IN (k:K->bool)
                      ==> (num_divides:num->num->bool) (d:num)
                          ((f:K->num) (i:K)))))) [2]
    by SIMP_TAC [NEUTRAL_GCD; DIVIDES_0; NOT_IN_EMPTY; DIVIDES_GCD];
  (!(d:num).
       (num_divides:num->num->bool) (d:num)
       ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
        (\(m:num) (n:num). (num_gcd:num#num->num) ((m:num),(n:num)))
        {}
       (f:K->num)) =
       (!(i:K).
            (i:K) IN {}
            ==> (num_divides:num->num->bool) (d:num) ((f:K->num) (i:K)))) /\
  (!(x:K) (k:K->bool).
       (!(d:num).
            (num_divides:num->num->bool) (d:num)
            ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
             (\(m:num) (n:num).
                  (num_gcd:num#num->num) ((m:num),(n:num)))
             (k:K->bool)
            (f:K->num)) =
            (!(i:K).
                 (i:K) IN (k:K->bool)
                 ==> (num_divides:num->num->bool) (d:num)
                     ((f:K->num) (i:K)))) /\
       ~((x:K) IN (k:K->bool)) /\
       (FINITE:(K->bool)->bool) (k:K->bool)
       ==> (!(d:num).
                (num_divides:num->num->bool) (d:num)
                ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
                 (\(m:num) (n:num).
                      (num_gcd:num#num->num) ((m:num),(n:num)))
                 ((x:K) INSERT (k:K->bool))
                (f:K->num)) =
                (!(i:K).
                     (i:K) IN (x:K) INSERT (k:K->bool)
                     ==> (num_divides:num->num->bool) (d:num)
                         ((f:K->num) (i:K))))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [FORALL_IN_INSERT; MATCH_MP ITERATE_CLAUSES MONOIDAL_GCD]),2;
  !(k:K->bool).
      (FINITE:(K->bool)->bool) (k:K->bool)
      ==> (!(d:num).
               (num_divides:num->num->bool) (d:num)
               ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
                (\(m:num) (n:num).
                     (num_gcd:num#num->num) ((m:num),(n:num)))
                (k:K->bool)
               (f:K->num)) =
               (!(i:K).
                    (i:K) IN (k:K->bool)
                    ==> (num_divides:num->num->bool) (d:num)
                        ((f:K->num) (i:K)))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),4;
|miz}));;

let DIVIDES_ITERATE_GCD_GEN = Miz3_inline.prove
 (`!f (k:K->bool) d.
        d divides iterate (\m n:num. gcd(m,n)) k f <=>
        FINITE {j | j IN k /\ ~(f j = 0)} ==> !i. i IN k ==> d divides f i`,
  ("@binding:Library/prime.ml:2116:4:DIVIDES_ITERATE_GCD_GEN:0", {miz|!(f:K->num) (k:K->bool) (d:num).
    (num_divides:num->num->bool) (d:num)
    ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
     (\(m:num) (n:num). (num_gcd:num#num->num) ((m:num),(n:num)))
     (k:K->bool)
    (f:K->num)) =
    ((FINITE:(K->bool)->bool)
     {(j:K) | (j:K) IN (k:K->bool) /\ ~((f:K->num) (j:K) = 0)}
     ==> (!(i:K).
              (i:K) IN (k:K->bool)
              ==> (num_divides:num->num->bool) (d:num)
                  ((f:K->num) (i:K)))) [1]
proof
  !(k:K->bool) (d:num) (f:K->num).
      (num_divides:num->num->bool) (d:num)
      ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
       (\(m:num) (n:num). (num_gcd:num#num->num) ((m:num),(n:num)))
       (k:K->bool)
      (f:K->num)) =
      ((FINITE:(K->bool)->bool)
       {(j:K) | (j:K) IN (k:K->bool) /\ ~((f:K->num) (j:K) = 0)}
       ==> (!(i:K).
                (i:K) IN (k:K->bool)
                ==> (num_divides:num->num->bool) (d:num)
                    ((f:K->num) (i:K)))) [2]
  proof
    let k be K->bool;
    let d be num;
    let f be K->num;
    ((((==>) :bool->bool->bool)
    ((FINITE :(K->bool)->bool)
     ((GSPEC :(K->bool)->K->bool)
      (\(v :K).
       (((?) :(K->bool)->bool)
        (\(x :K).
         ((((SETSPEC :K->bool->K->bool) (v :K))
           ((((/\) :bool->bool->bool)
             ((((IN) :K->(K->bool)->bool) (x :K)) (k :K->bool)))
            (((~) :bool->bool)
             ((((=) :num->num->bool) ((f :K->num) (x :K)))
              ((NUMERAL :num->num) (_0 :num)))))) (x :K))))))))
    ((((=) :bool->bool->bool)
     (((num_divides :num->num->bool) (d :num))
      ((((iterate :(num->num->num)->(K->bool)->(K->num)->num)
         (\(m :num).
          (\(n :num).
           ((num_gcd :num#num->num)
            ((((,) :num->num->num#num) (m :num)) (n :num))))))
        ((GSPEC :(K->bool)->K->bool)
         (\(v :K).
          (((?) :(K->bool)->bool)
           (\(x :K).
            ((((SETSPEC :K->bool->K->bool) (v :K))
              ((((/\) :bool->bool->bool)
                ((((IN) :K->(K->bool)->bool) (x :K)) (k :K->bool)))
               (((~) :bool->bool)
                ((((=) :num->num->bool) ((f :K->num) (x :K)))
                 ((NUMERAL :num->num) (_0 :num)))))) (x :K)))))))
       (f :K->num))))
    ((((==>) :bool->bool->bool) (T :bool))
     (((!) :(K->bool)->bool)
      (\(i :K).
       ((((==>) :bool->bool->bool)
         ((((IN) :K->(K->bool)->bool) (i :K)) (k :K->bool)))
        (((num_divides :num->num->bool) (d :num)) ((f :K->num) (i :K))))))))) [3]
    proof
      assume (FINITE:(K->bool)->bool)
             {(x:K) | (x:K) IN (k:K->bool) /\ ~((f:K->num) (x:K) = 0)} [4];
      (!(i:K).
           (i:K) IN (k:K->bool) /\ ~((f:K->num) (i:K) = 0)
           ==> (num_divides:num->num->bool) (d:num) ((f:K->num) (i:K))) =
      (!(i:K).
           (i:K) IN (k:K->bool)
           ==> (num_divides:num->num->bool) (d:num) ((f:K->num) (i:K))) [5]
        by MIZ3_HOL_CONTEXT [""] (MESON_TAC [DIVIDES_0]),4;
      (num_divides:num->num->bool) (d:num)
      ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
       (\(m:num) (n:num). (num_gcd:num#num->num) ((m:num),(n:num)))
       {(x:K) | (x:K) IN (k:K->bool) /\ ~((f:K->num) (x:K) = 0)}
      (f:K->num)) =
      (!(i:K).
           (i:K) IN (k:K->bool)
           ==> (num_divides:num->num->bool) (d:num) ((f:K->num) (i:K))) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [DIVIDES_ITERATE_GCD; IN_ELIM_THM]),4,5;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [DIVIDES_0]),4,6;
    ~(FINITE:(K->bool)->bool)
     {(x:K) | (x:K) IN (k:K->bool) /\ ~((f:K->num) (x:K) = 0)}
    ==> (num_divides:num->num->bool) (d:num) 0 =
        ((F:bool)
         ==> (!(i:K).
                  (i:K) IN (k:K->bool)
                  ==> (num_divides:num->num->bool) (d:num)
                      ((f:K->num) (i:K)))) [7]
    proof
      assume ~(FINITE:(K->bool)->bool)
              {(x:K) | (x:K) IN (k:K->bool) /\ ~((f:K->num) (x:K) = 0)} [8];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [DIVIDES_0]),8;
    ((((=) :bool->bool->bool)
      (((num_divides :num->num->bool) (d :num))
       ((((COND :bool->num->num->num)
          ((FINITE :(K->bool)->bool)
           ((GSPEC :(K->bool)->K->bool)
            (\(v :K).
             (((?) :(K->bool)->bool)
              (\(x :K).
               ((((SETSPEC :K->bool->K->bool) (v :K))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :K->(K->bool)->bool) (x :K)) (k :K->bool)))
                  (((~) :bool->bool)
                   ((((=) :num->num->bool) ((f :K->num) (x :K)))
                    ((NUMERAL :num->num) (_0 :num)))))) (x :K))))))))
         ((((iterate :(num->num->num)->(K->bool)->(K->num)->num)
            (\(m :num).
             (\(n :num).
              ((num_gcd :num#num->num)
               ((((,) :num->num->num#num) (m :num)) (n :num))))))
           ((GSPEC :(K->bool)->K->bool)
            (\(v :K).
             (((?) :(K->bool)->bool)
              (\(x :K).
               ((((SETSPEC :K->bool->K->bool) (v :K))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :K->(K->bool)->bool) (x :K)) (k :K->bool)))
                  (((~) :bool->bool)
                   ((((=) :num->num->bool) ((f :K->num) (x :K)))
                    ((NUMERAL :num->num) (_0 :num)))))) (x :K)))))))
          (f :K->num))) ((NUMERAL :num->num) (_0 :num)))))
     ((((==>) :bool->bool->bool)
       ((FINITE :(K->bool)->bool)
        ((GSPEC :(K->bool)->K->bool)
         (\(v :K).
          (((?) :(K->bool)->bool)
           (\(j :K).
            ((((SETSPEC :K->bool->K->bool) (v :K))
              ((((/\) :bool->bool->bool)
                ((((IN) :K->(K->bool)->bool) (j :K)) (k :K->bool)))
               (((~) :bool->bool)
                ((((=) :num->num->bool) ((f :K->num) (j :K)))
                 ((NUMERAL :num->num) (_0 :num)))))) (j :K))))))))
      (((!) :(K->bool)->bool)
       (\(i :K).
        ((((==>) :bool->bool->bool)
          ((((IN) :K->(K->bool)->bool) (i :K)) (k :K->bool)))
         (((num_divides :num->num->bool) (d :num))
          ((f :K->num) (i :K)))))))) [9]
      by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,7;
    (num_divides:num->num->bool) (d:num)
    (if (FINITE:(K->bool)->bool)
        ((support:(num->num->num)->(K->num)->(K->bool)->K->bool)
         (\(m:num) (n:num). (num_gcd:num#num->num) ((m:num),(n:num)))
         (f:K->num)
        (k:K->bool))
     then (iterate:(num->num->num)->(K->bool)->(K->num)->num)
          (\(m:num) (n:num). (num_gcd:num#num->num) ((m:num),(n:num)))
          ((support:(num->num->num)->(K->num)->(K->bool)->K->bool)
           (\(m:num) (n:num). (num_gcd:num#num->num) ((m:num),(n:num)))
           (f:K->num)
          (k:K->bool))
          (f:K->num)
     else (neutral:(num->num->num)->num)
          (\(m:num) (n:num). (num_gcd:num#num->num) ((m:num),(n:num)))) =
    ((FINITE:(K->bool)->bool)
     {(j:K) | (j:K) IN (k:K->bool) /\ ~((f:K->num) (j:K) = 0)}
     ==> (!(i:K).
              (i:K) IN (k:K->bool)
              ==> (num_divides:num->num->bool) (d:num)
                  ((f:K->num) (i:K)))) [10]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [support; NEUTRAL_GCD]),9;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [ITERATE_EXPAND_CASES]),10;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let DIVIDES_ITERATE_LCM = Miz3_inline.prove
 (`!f k i:K.
        FINITE k /\ i IN k
        ==> f i divides iterate (\m n:num. lcm(m,n)) k f`,
  ("@binding:Library/prime.ml:2126:4:DIVIDES_ITERATE_LCM:0", {miz|!(f:K->num) (k:K->bool) (i:K).
    (FINITE:(K->bool)->bool) (k:K->bool) /\ (i:K) IN (k:K->bool)
    ==> (num_divides:num->num->bool) ((f:K->num) (i:K))
        ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
         (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
         (k:K->bool)
        (f:K->num)) [1]
proof
  let f be K->num;
  (!(i:K).
       (i:K) IN {}
       ==> (num_divides:num->num->bool) ((f:K->num) (i:K))
           ((neutral:(num->num->num)->num)
           (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num))))) /\
  (!(x:K) (k:K->bool).
       (!(i:K).
            (i:K) IN (k:K->bool)
            ==> (num_divides:num->num->bool) ((f:K->num) (i:K))
                ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
                 (\(m:num) (n:num).
                      (num_lcm:num#num->num) ((m:num),(n:num)))
                 (k:K->bool)
                (f:K->num))) /\
       ~((x:K) IN (k:K->bool)) /\
       (FINITE:(K->bool)->bool) (k:K->bool)
       ==> (num_divides:num->num->bool) ((f:K->num) (x:K))
           ((num_lcm:num#num->num)
           ((f:K->num) (x:K),
            (iterate:(num->num->num)->(K->bool)->(K->num)->num)
            (\(m:num) (n:num).
                 (num_lcm:num#num->num) ((m:num),(n:num)))
            (k:K->bool)
            (f:K->num))) /\
           (!(i:K).
                (i:K) IN (k:K->bool)
                ==> (num_divides:num->num->bool) ((f:K->num) (i:K))
                    ((num_lcm:num#num->num)
                    ((f:K->num) (x:K),
                     (iterate:(num->num->num)->(K->bool)->(K->num)->num)
                     (\(m:num) (n:num).
                          (num_lcm:num#num->num) ((m:num),(n:num)))
                     (k:K->bool)
                     (f:K->num))))) [2]
    by ASM_SIMP_TAC [NOT_IN_EMPTY; DIVIDES_LCM; DIVIDES_REFL];
  (!(i:K).
       (i:K) IN {}
       ==> (num_divides:num->num->bool) ((f:K->num) (i:K))
           ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
            (\(m:num) (n:num).
                 (num_lcm:num#num->num) ((m:num),(n:num)))
            {}
           (f:K->num))) /\
  (!(x:K) (k:K->bool).
       (!(i:K).
            (i:K) IN (k:K->bool)
            ==> (num_divides:num->num->bool) ((f:K->num) (i:K))
                ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
                 (\(m:num) (n:num).
                      (num_lcm:num#num->num) ((m:num),(n:num)))
                 (k:K->bool)
                (f:K->num))) /\
       ~((x:K) IN (k:K->bool)) /\
       (FINITE:(K->bool)->bool) (k:K->bool)
       ==> (!(i:K).
                (i:K) IN (x:K) INSERT (k:K->bool)
                ==> (num_divides:num->num->bool) ((f:K->num) (i:K))
                    ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
                     (\(m:num) (n:num).
                          (num_lcm:num#num->num) ((m:num),(n:num)))
                     ((x:K) INSERT (k:K->bool))
                    (f:K->num)))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [FORALL_IN_INSERT; MATCH_MP ITERATE_CLAUSES MONOIDAL_LCM]),2;
  !(k:K->bool).
      (FINITE:(K->bool)->bool) (k:K->bool)
      ==> (!(i:K).
               (i:K) IN (k:K->bool)
               ==> (num_divides:num->num->bool) ((f:K->num) (i:K))
                   ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
                    (\(m:num) (n:num).
                         (num_lcm:num#num->num) ((m:num),(n:num)))
                    (k:K->bool)
                   (f:K->num))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),4;
|miz}));;

let DIVIDES_ITERATE_LCM_GEN = Miz3_inline.prove
 (`!f k i:K.
        i IN k
        ==> (f i divides iterate (\m n:num. lcm(m,n)) k f <=>
             FINITE {j | j IN k /\ ~(f j = 1)} \/ f i = 1)`,
  ("@binding:Library/prime.ml:2135:4:DIVIDES_ITERATE_LCM_GEN:0", {miz|!(f:K->num) (k:K->bool) (i:K).
    (i:K) IN (k:K->bool)
    ==> (num_divides:num->num->bool) ((f:K->num) (i:K))
        ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
         (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
         (k:K->bool)
        (f:K->num)) =
        ((FINITE:(K->bool)->bool)
         {(j:K) | (j:K) IN (k:K->bool) /\ ~((f:K->num) (j:K) = 1)} \/
         (f:K->num) (i:K) = 1) [1]
proof
  !(k:K->bool) (f:K->num) (i:K).
      (i:K) IN (k:K->bool)
      ==> (num_divides:num->num->bool) ((f:K->num) (i:K))
          ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
           (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
           (k:K->bool)
          (f:K->num)) =
          ((FINITE:(K->bool)->bool)
           {(j:K) | (j:K) IN (k:K->bool) /\ ~((f:K->num) (j:K) = 1)} \/
           (f:K->num) (i:K) = 1) [2]
  proof
    let k be K->bool;
    let f be K->num;
    let i be K;
    assume (i:K) IN (k:K->bool) [3];
    (f:K->num) (i:K) = 1
    ==> (num_divides:num->num->bool) ((f:K->num) (i:K))
        ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
         (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
         (k:K->bool)
        (f:K->num)) =
        ((FINITE:(K->bool)->bool)
         {(j:K) | (j:K) IN (k:K->bool) /\ ~((f:K->num) (j:K) = 1)} \/
         (f:K->num) (i:K) = 1) [4]
    proof
      assume (f:K->num) (i:K) = 1 [5];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [DIVIDES_1]),3,5;
    ~((f:K->num) (i:K) = 1)
    ==> (num_divides:num->num->bool) ((f:K->num) (i:K))
        ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
         (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
         (k:K->bool)
        (f:K->num)) =
        ((FINITE:(K->bool)->bool)
         {(j:K) | (j:K) IN (k:K->bool) /\ ~((f:K->num) (j:K) = 1)} \/
         (f:K->num) (i:K) = 1) [6]
    proof
      assume ~((f:K->num) (i:K) = 1) [7];
      ((((==>) :bool->bool->bool)
        ((FINITE :(K->bool)->bool)
         ((GSPEC :(K->bool)->K->bool)
          (\(v :K).
           (((?) :(K->bool)->bool)
            (\(x :K).
             ((((SETSPEC :K->bool->K->bool) (v :K))
               ((((/\) :bool->bool->bool)
                 ((((IN) :K->(K->bool)->bool) (x :K)) (k :K->bool)))
                (((~) :bool->bool)
                 ((((=) :num->num->bool) ((f :K->num) (x :K)))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
              (x :K))))))))
       ((((=) :bool->bool->bool)
         (((num_divides :num->num->bool) ((f :K->num) (i :K)))
          ((((iterate :(num->num->num)->(K->bool)->(K->num)->num)
             (\(m :num).
              (\(n :num).
               ((num_lcm :num#num->num)
                ((((,) :num->num->num#num) (m :num)) (n :num))))))
            ((GSPEC :(K->bool)->K->bool)
             (\(v :K).
              (((?) :(K->bool)->bool)
               (\(x :K).
                ((((SETSPEC :K->bool->K->bool) (v :K))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :K->(K->bool)->bool) (x :K)) (k :K->bool)))
                   (((~) :bool->bool)
                    ((((=) :num->num->bool) ((f :K->num) (x :K)))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 (x :K))))))) (f :K->num)))) (T :bool))) [8]
      proof
        assume (FINITE:(K->bool)->bool)
               {(x:K) | (x:K) IN (k:K->bool) /\ ~((f:K->num) (x:K) = 1)} [9];
        ((((/\) :bool->bool->bool)
          ((FINITE :(K->bool)->bool)
           ((GSPEC :(K->bool)->K->bool)
            (\(v :K).
             (((?) :(K->bool)->bool)
              (\(x :K).
               ((((SETSPEC :K->bool->K->bool) (v :K))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :K->(K->bool)->bool) (x :K)) (k :K->bool)))
                  (((~) :bool->bool)
                   ((((=) :num->num->bool) ((f :K->num) (x :K)))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                (x :K))))))))
         ((((IN) :K->(K->bool)->bool) (i :K))
          ((GSPEC :(K->bool)->K->bool)
           (\(v :K).
            (((?) :(K->bool)->bool)
             (\(x :K).
              ((((SETSPEC :K->bool->K->bool) (v :K))
                ((((/\) :bool->bool->bool)
                  ((((IN) :K->(K->bool)->bool) (x :K)) (k :K->bool)))
                 (((~) :bool->bool)
                  ((((=) :num->num->bool) ((f :K->num) (x :K)))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
               (x :K)))))))) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [IN_ELIM_THM]),3,7,9;
        (num_divides:num->num->bool) ((f:K->num) (i:K))
        ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
         (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
         {(x:K) | (x:K) IN (k:K->bool) /\ ~((f:K->num) (x:K) = 1)}
        (f:K->num)) [11]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_ITERATE_LCM),3,7,9,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [DIVIDES_ONE]),3,7,9,11;
      ~(FINITE:(K->bool)->bool)
       {(x:K) | (x:K) IN (k:K->bool) /\ ~((f:K->num) (x:K) = 1)}
      ==> (num_divides:num->num->bool) ((f:K->num) (i:K)) 1 = (F:bool) [12]
      proof
        assume ~(FINITE:(K->bool)->bool)
                {(x:K) | (x:K) IN (k:K->bool) /\
                         ~((f:K->num) (x:K) = 1)} [13];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [DIVIDES_ONE]),3,7,13;
      ((((=) :bool->bool->bool)
        (((num_divides :num->num->bool) ((f :K->num) (i :K)))
         ((((COND :bool->num->num->num)
            ((FINITE :(K->bool)->bool)
             ((GSPEC :(K->bool)->K->bool)
              (\(v :K).
               (((?) :(K->bool)->bool)
                (\(x :K).
                 ((((SETSPEC :K->bool->K->bool) (v :K))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :K->(K->bool)->bool) (x :K)) (k :K->bool)))
                    (((~) :bool->bool)
                     ((((=) :num->num->bool) ((f :K->num) (x :K)))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))) (x :K))))))))
           ((((iterate :(num->num->num)->(K->bool)->(K->num)->num)
              (\(m :num).
               (\(n :num).
                ((num_lcm :num#num->num)
                 ((((,) :num->num->num#num) (m :num)) (n :num))))))
             ((GSPEC :(K->bool)->K->bool)
              (\(v :K).
               (((?) :(K->bool)->bool)
                (\(x :K).
                 ((((SETSPEC :K->bool->K->bool) (v :K))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :K->(K->bool)->bool) (x :K)) (k :K->bool)))
                    (((~) :bool->bool)
                     ((((=) :num->num->bool) ((f :K->num) (x :K)))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))) (x :K)))))))
            (f :K->num)))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
       ((FINITE :(K->bool)->bool)
        ((GSPEC :(K->bool)->K->bool)
         (\(v :K).
          (((?) :(K->bool)->bool)
           (\(j :K).
            ((((SETSPEC :K->bool->K->bool) (v :K))
              ((((/\) :bool->bool->bool)
                ((((IN) :K->(K->bool)->bool) (j :K)) (k :K->bool)))
               (((~) :bool->bool)
                ((((=) :num->num->bool) ((f :K->num) (j :K)))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
             (j :K)))))))) [14]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),3,7,8,12;
      (num_divides:num->num->bool) ((f:K->num) (i:K))
      (if (FINITE:(K->bool)->bool)
          ((support:(num->num->num)->(K->num)->(K->bool)->K->bool)
           (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
           (f:K->num)
          (k:K->bool))
       then (iterate:(num->num->num)->(K->bool)->(K->num)->num)
            (\(m:num) (n:num).
                 (num_lcm:num#num->num) ((m:num),(n:num)))
            ((support:(num->num->num)->(K->num)->(K->bool)->K->bool)
             (\(m:num) (n:num).
                  (num_lcm:num#num->num) ((m:num),(n:num)))
             (f:K->num)
            (k:K->bool))
            (f:K->num)
       else (neutral:(num->num->num)->num)
            (\(m:num) (n:num).
                 (num_lcm:num#num->num) ((m:num),(n:num)))) =
      (FINITE:(K->bool)->bool)
      {(j:K) | (j:K) IN (k:K->bool) /\ ~((f:K->num) (j:K) = 1)} [15]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [support; NEUTRAL_LCM]),3,7,14;
      (num_divides:num->num->bool) ((f:K->num) (i:K))
      ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
       (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
       (k:K->bool)
      (f:K->num)) =
      (FINITE:(K->bool)->bool)
      {(j:K) | (j:K) IN (k:K->bool) /\ ~((f:K->num) (j:K) = 1)} [16]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [ITERATE_EXPAND_CASES]),3,7,15;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [DIVIDES_1]),3,7,16;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "f(i:K) = 1")),3,4,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let ITERATE_LCM_DIVIDES = Miz3_inline.prove
 (`!f (k:K->bool) n.
        FINITE k
        ==> (iterate (\m n:num. lcm(m,n)) k f divides n <=>
             !i. i IN k ==> f i divides n)`,
  ("@binding:Library/prime.ml:2148:4:ITERATE_LCM_DIVIDES:0", {miz|!(f:K->num) (k:K->bool) (n:num).
    (FINITE:(K->bool)->bool) (k:K->bool)
    ==> (num_divides:num->num->bool)
        ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
         (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
         (k:K->bool)
        (f:K->num))
        (n:num) =
        (!(i:K).
             (i:K) IN (k:K->bool)
             ==> (num_divides:num->num->bool) ((f:K->num) (i:K))
                 (n:num)) [1]
proof
  let f be K->num;
  (!(n:num).
       (num_divides:num->num->bool)
       ((neutral:(num->num->num)->num)
       (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num))))
       (n:num) =
       (!(i:K).
            (i:K) IN {}
            ==> (num_divides:num->num->bool) ((f:K->num) (i:K)) (n:num))) /\
  (!(x:K) (k:K->bool).
       (!(n:num).
            (num_divides:num->num->bool)
            ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
             (\(m:num) (n:num).
                  (num_lcm:num#num->num) ((m:num),(n:num)))
             (k:K->bool)
            (f:K->num))
            (n:num) =
            (!(i:K).
                 (i:K) IN (k:K->bool)
                 ==> (num_divides:num->num->bool) ((f:K->num) (i:K))
                     (n:num))) /\
       ~((x:K) IN (k:K->bool)) /\
       (FINITE:(K->bool)->bool) (k:K->bool)
       ==> (!(n:num).
                (num_divides:num->num->bool)
                ((num_lcm:num#num->num)
                ((f:K->num) (x:K),
                 (iterate:(num->num->num)->(K->bool)->(K->num)->num)
                 (\(m:num) (n:num).
                      (num_lcm:num#num->num) ((m:num),(n:num)))
                 (k:K->bool)
                 (f:K->num)))
                (n:num) =
                ((num_divides:num->num->bool) ((f:K->num) (x:K))
                 (n:num) /\
                 (!(i:K).
                      (i:K) IN (k:K->bool)
                      ==> (num_divides:num->num->bool)
                          ((f:K->num) (i:K))
                          (n:num))))) [2]
    by SIMP_TAC [NEUTRAL_LCM; DIVIDES_1; NOT_IN_EMPTY; LCM_DIVIDES];
  (!(n:num).
       (num_divides:num->num->bool)
       ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
        (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
        {}
       (f:K->num))
       (n:num) =
       (!(i:K).
            (i:K) IN {}
            ==> (num_divides:num->num->bool) ((f:K->num) (i:K)) (n:num))) /\
  (!(x:K) (k:K->bool).
       (!(n:num).
            (num_divides:num->num->bool)
            ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
             (\(m:num) (n:num).
                  (num_lcm:num#num->num) ((m:num),(n:num)))
             (k:K->bool)
            (f:K->num))
            (n:num) =
            (!(i:K).
                 (i:K) IN (k:K->bool)
                 ==> (num_divides:num->num->bool) ((f:K->num) (i:K))
                     (n:num))) /\
       ~((x:K) IN (k:K->bool)) /\
       (FINITE:(K->bool)->bool) (k:K->bool)
       ==> (!(n:num).
                (num_divides:num->num->bool)
                ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
                 (\(m:num) (n:num).
                      (num_lcm:num#num->num) ((m:num),(n:num)))
                 ((x:K) INSERT (k:K->bool))
                (f:K->num))
                (n:num) =
                (!(i:K).
                     (i:K) IN (x:K) INSERT (k:K->bool)
                     ==> (num_divides:num->num->bool)
                         ((f:K->num) (i:K))
                         (n:num)))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [FORALL_IN_INSERT; MATCH_MP ITERATE_CLAUSES MONOIDAL_LCM]),2;
  !(k:K->bool).
      (FINITE:(K->bool)->bool) (k:K->bool)
      ==> (!(n:num).
               (num_divides:num->num->bool)
               ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
                (\(m:num) (n:num).
                     (num_lcm:num#num->num) ((m:num),(n:num)))
                (k:K->bool)
               (f:K->num))
               (n:num) =
               (!(i:K).
                    (i:K) IN (k:K->bool)
                    ==> (num_divides:num->num->bool) ((f:K->num) (i:K))
                        (n:num))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),4;
|miz}));;

let ITERATE_LCM_DIVIDES_GEN = Miz3_inline.prove
 (`!f (k:K->bool) n.
        iterate (\m n:num. lcm(m,n)) k f divides n <=>
        FINITE {j | j IN k /\ ~(f j = 1)} ==> !i. i IN k ==> f i divides n`,
  ("@binding:Library/prime.ml:2158:4:ITERATE_LCM_DIVIDES_GEN:0", {miz|!(f:K->num) (k:K->bool) (n:num).
    (num_divides:num->num->bool)
    ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
     (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
     (k:K->bool)
    (f:K->num))
    (n:num) =
    ((FINITE:(K->bool)->bool)
     {(j:K) | (j:K) IN (k:K->bool) /\ ~((f:K->num) (j:K) = 1)}
     ==> (!(i:K).
              (i:K) IN (k:K->bool)
              ==> (num_divides:num->num->bool) ((f:K->num) (i:K))
                  (n:num))) [1]
proof
  !(k:K->bool) (f:K->num) (n:num).
      (num_divides:num->num->bool)
      ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
       (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
       (k:K->bool)
      (f:K->num))
      (n:num) =
      ((FINITE:(K->bool)->bool)
       {(j:K) | (j:K) IN (k:K->bool) /\ ~((f:K->num) (j:K) = 1)}
       ==> (!(i:K).
                (i:K) IN (k:K->bool)
                ==> (num_divides:num->num->bool) ((f:K->num) (i:K))
                    (n:num))) [2]
  proof
    let k be K->bool;
    let f be K->num;
    let n be num;
    ((((==>) :bool->bool->bool)
    ((FINITE :(K->bool)->bool)
     ((GSPEC :(K->bool)->K->bool)
      (\(v :K).
       (((?) :(K->bool)->bool)
        (\(x :K).
         ((((SETSPEC :K->bool->K->bool) (v :K))
           ((((/\) :bool->bool->bool)
             ((((IN) :K->(K->bool)->bool) (x :K)) (k :K->bool)))
            (((~) :bool->bool)
             ((((=) :num->num->bool) ((f :K->num) (x :K)))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
          (x :K))))))))
    ((((=) :bool->bool->bool)
     (((num_divides :num->num->bool)
       ((((iterate :(num->num->num)->(K->bool)->(K->num)->num)
          (\(m :num).
           (\(n :num).
            ((num_lcm :num#num->num)
             ((((,) :num->num->num#num) (m :num)) (n :num))))))
         ((GSPEC :(K->bool)->K->bool)
          (\(v :K).
           (((?) :(K->bool)->bool)
            (\(x :K).
             ((((SETSPEC :K->bool->K->bool) (v :K))
               ((((/\) :bool->bool->bool)
                 ((((IN) :K->(K->bool)->bool) (x :K)) (k :K->bool)))
                (((~) :bool->bool)
                 ((((=) :num->num->bool) ((f :K->num) (x :K)))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
              (x :K))))))) (f :K->num))) (n :num)))
    ((((==>) :bool->bool->bool) (T :bool))
     (((!) :(K->bool)->bool)
      (\(i :K).
       ((((==>) :bool->bool->bool)
         ((((IN) :K->(K->bool)->bool) (i :K)) (k :K->bool)))
        (((num_divides :num->num->bool) ((f :K->num) (i :K))) (n :num)))))))) [3]
    proof
      assume (FINITE:(K->bool)->bool)
             {(x:K) | (x:K) IN (k:K->bool) /\ ~((f:K->num) (x:K) = 1)} [4];
      (!(i:K).
           (i:K) IN (k:K->bool) /\ ~((f:K->num) (i:K) = 1)
           ==> (num_divides:num->num->bool) ((f:K->num) (i:K)) (n:num)) =
      (!(i:K).
           (i:K) IN (k:K->bool)
           ==> (num_divides:num->num->bool) ((f:K->num) (i:K)) (n:num)) [5]
        by MIZ3_HOL_CONTEXT [""] (MESON_TAC [DIVIDES_1]),4;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [ITERATE_LCM_DIVIDES; DIVIDES_1; IN_ELIM_THM]),4,5;
    ~(FINITE:(K->bool)->bool)
     {(x:K) | (x:K) IN (k:K->bool) /\ ~((f:K->num) (x:K) = 1)}
    ==> (num_divides:num->num->bool) 1 (n:num) =
        ((F:bool)
         ==> (!(i:K).
                  (i:K) IN (k:K->bool)
                  ==> (num_divides:num->num->bool) ((f:K->num) (i:K))
                      (n:num))) [6]
    proof
      assume ~(FINITE:(K->bool)->bool)
              {(x:K) | (x:K) IN (k:K->bool) /\ ~((f:K->num) (x:K) = 1)} [7];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [ITERATE_LCM_DIVIDES; DIVIDES_1; IN_ELIM_THM]),7;
    ((((=) :bool->bool->bool)
      (((num_divides :num->num->bool)
        ((((COND :bool->num->num->num)
           ((FINITE :(K->bool)->bool)
            ((GSPEC :(K->bool)->K->bool)
             (\(v :K).
              (((?) :(K->bool)->bool)
               (\(x :K).
                ((((SETSPEC :K->bool->K->bool) (v :K))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :K->(K->bool)->bool) (x :K)) (k :K->bool)))
                   (((~) :bool->bool)
                    ((((=) :num->num->bool) ((f :K->num) (x :K)))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 (x :K))))))))
          ((((iterate :(num->num->num)->(K->bool)->(K->num)->num)
             (\(m :num).
              (\(n :num).
               ((num_lcm :num#num->num)
                ((((,) :num->num->num#num) (m :num)) (n :num))))))
            ((GSPEC :(K->bool)->K->bool)
             (\(v :K).
              (((?) :(K->bool)->bool)
               (\(x :K).
                ((((SETSPEC :K->bool->K->bool) (v :K))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :K->(K->bool)->bool) (x :K)) (k :K->bool)))
                   (((~) :bool->bool)
                    ((((=) :num->num->bool) ((f :K->num) (x :K)))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 (x :K))))))) (f :K->num)))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))) (n :num)))
     ((((==>) :bool->bool->bool)
       ((FINITE :(K->bool)->bool)
        ((GSPEC :(K->bool)->K->bool)
         (\(v :K).
          (((?) :(K->bool)->bool)
           (\(j :K).
            ((((SETSPEC :K->bool->K->bool) (v :K))
              ((((/\) :bool->bool->bool)
                ((((IN) :K->(K->bool)->bool) (j :K)) (k :K->bool)))
               (((~) :bool->bool)
                ((((=) :num->num->bool) ((f :K->num) (j :K)))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
             (j :K))))))))
      (((!) :(K->bool)->bool)
       (\(i :K).
        ((((==>) :bool->bool->bool)
          ((((IN) :K->(K->bool)->bool) (i :K)) (k :K->bool)))
         (((num_divides :num->num->bool) ((f :K->num) (i :K)))
          (n :num))))))) [8]
      by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,6;
    (num_divides:num->num->bool)
    (if (FINITE:(K->bool)->bool)
        ((support:(num->num->num)->(K->num)->(K->bool)->K->bool)
         (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
         (f:K->num)
        (k:K->bool))
     then (iterate:(num->num->num)->(K->bool)->(K->num)->num)
          (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
          ((support:(num->num->num)->(K->num)->(K->bool)->K->bool)
           (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
           (f:K->num)
          (k:K->bool))
          (f:K->num)
     else (neutral:(num->num->num)->num)
          (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num))))
    (n:num) =
    ((FINITE:(K->bool)->bool)
     {(j:K) | (j:K) IN (k:K->bool) /\ ~((f:K->num) (j:K) = 1)}
     ==> (!(i:K).
              (i:K) IN (k:K->bool)
              ==> (num_divides:num->num->bool) ((f:K->num) (i:K))
                  (n:num))) [9]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [support; NEUTRAL_LCM]),8;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [ITERATE_EXPAND_CASES]),9;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let PRIMEPOW_DIVIDES_ITERATE_LCM = Miz3_inline.prove
 (`!f (k:K->bool) p m.
        FINITE k /\ prime p
        ==> (p EXP m divides iterate (\m n:num. lcm(m,n)) k f <=>
             m = 0 \/ ?i. i IN k /\ p EXP m divides (f i))`,
  ("@binding:Library/prime.ml:2167:4:PRIMEPOW_DIVIDES_ITERATE_LCM:0", {miz|!(f:K->num) (k:K->bool) (p:num) (m:num).
    (FINITE:(K->bool)->bool) (k:K->bool) /\ (prime:num->bool) (p:num)
    ==> (num_divides:num->num->bool) ((p:num) EXP (m:num))
        ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
         (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
         (k:K->bool)
        (f:K->num)) =
        ((m:num) = 0 \/
         (?(i:K).
              (i:K) IN (k:K->bool) /\
              (num_divides:num->num->bool) ((p:num) EXP (m:num))
              ((f:K->num) (i:K)))) [1]
proof
  let f be K->num;
  (!(p:num).
       (prime:num->bool) (p:num)
       ==> (!(m:num).
                (num_divides:num->num->bool) ((p:num) EXP (m:num)) 1 =
                (m:num) =
                0)) /\
  (!(x:K) (k:K->bool).
       (!(p:num).
            (prime:num->bool) (p:num)
            ==> (!(m:num).
                     (num_divides:num->num->bool) ((p:num) EXP (m:num))
                     ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
                      (\(m:num) (n:num).
                           (num_lcm:num#num->num) ((m:num),(n:num)))
                      (k:K->bool)
                     (f:K->num)) =
                     ((m:num) = 0 \/
                      (?(i:K).
                           (i:K) IN (k:K->bool) /\
                           (num_divides:num->num->bool)
                           ((p:num) EXP (m:num))
                           ((f:K->num) (i:K)))))) /\
       ~((x:K) IN (k:K->bool)) /\
       (FINITE:(K->bool)->bool) (k:K->bool)
       ==> (!(p:num).
                (prime:num->bool) (p:num)
                ==> (!(m:num).
                         ((num_divides:num->num->bool)
                          ((p:num) EXP (m:num))
                          ((f:K->num) (x:K)) \/
                          (m:num) = 0 \/
                          (?(i:K).
                               (i:K) IN (k:K->bool) /\
                               (num_divides:num->num->bool)
                               ((p:num) EXP (m:num))
                               ((f:K->num) (i:K)))) =
                         ((m:num) = 0 \/
                          (num_divides:num->num->bool)
                          ((p:num) EXP (m:num))
                          ((f:K->num) (x:K)) \/
                          (?(i:K).
                               (i:K) IN (k:K->bool) /\
                               (num_divides:num->num->bool)
                               ((p:num) EXP (m:num))
                               ((f:K->num) (i:K))))))) [2]
    by MESON_TAC [DIVIDES_ONE; EXP_EQ_1; PRIME_1];
  (!(p:num).
       (prime:num->bool) (p:num)
       ==> (!(m:num).
                (num_divides:num->num->bool) ((p:num) EXP (m:num))
                ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
                 (\(m:num) (n:num).
                      (num_lcm:num#num->num) ((m:num),(n:num)))
                 {}
                (f:K->num)) =
                ((m:num) = 0 \/
                 (?(i:K).
                      (i:K) IN {} /\
                      (num_divides:num->num->bool)
                      ((p:num) EXP (m:num))
                      ((f:K->num) (i:K)))))) /\
  (!(x:K) (k:K->bool).
       (!(p:num).
            (prime:num->bool) (p:num)
            ==> (!(m:num).
                     (num_divides:num->num->bool) ((p:num) EXP (m:num))
                     ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
                      (\(m:num) (n:num).
                           (num_lcm:num#num->num) ((m:num),(n:num)))
                      (k:K->bool)
                     (f:K->num)) =
                     ((m:num) = 0 \/
                      (?(i:K).
                           (i:K) IN (k:K->bool) /\
                           (num_divides:num->num->bool)
                           ((p:num) EXP (m:num))
                           ((f:K->num) (i:K)))))) /\
       ~((x:K) IN (k:K->bool)) /\
       (FINITE:(K->bool)->bool) (k:K->bool)
       ==> (!(p:num).
                (prime:num->bool) (p:num)
                ==> (!(m:num).
                         (num_divides:num->num->bool)
                         ((p:num) EXP (m:num))
                         ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
                          (\(m:num) (n:num).
                               (num_lcm:num#num->num) ((m:num),(n:num)))
                          ((x:K) INSERT (k:K->bool))
                         (f:K->num)) =
                         ((m:num) = 0 \/
                          (?(i:K).
                               (i:K) IN (x:K) INSERT (k:K->bool) /\
                               (num_divides:num->num->bool)
                               ((p:num) EXP (m:num))
                               ((f:K->num) (i:K))))))) [3] by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [EXISTS_IN_INSERT;
  MATCH_MP ITERATE_CLAUSES MONOIDAL_LCM;
  PRIMEPOW_DIVIDES_LCM;
  NOT_IN_EMPTY;
  NEUTRAL_LCM]),2;
  !(k:K->bool).
      (FINITE:(K->bool)->bool) (k:K->bool)
      ==> (!(p:num).
               (prime:num->bool) (p:num)
               ==> (!(m:num).
                        (num_divides:num->num->bool)
                        ((p:num) EXP (m:num))
                        ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
                         (\(m:num) (n:num).
                              (num_lcm:num#num->num) ((m:num),(n:num)))
                         (k:K->bool)
                        (f:K->num)) =
                        ((m:num) = 0 \/
                         (?(i:K).
                              (i:K) IN (k:K->bool) /\
                              (num_divides:num->num->bool)
                              ((p:num) EXP (m:num))
                              ((f:K->num) (i:K)))))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),4;
|miz}));;

let PRIMEPOW_DIVIDES_ITERATE_LCM_GEN = Miz3_inline.prove
 (`!f (k:K->bool) p m.
        prime p
        ==> (p EXP m divides iterate (\m n:num. lcm(m,n)) k f <=>
             m = 0 \/
             FINITE {j | j IN k /\ ~(f j = 1)} /\
             ?i. i IN k /\ p EXP m divides (f i))`,
  ("@binding:Library/prime.ml:2178:4:PRIMEPOW_DIVIDES_ITERATE_LCM_GEN:0", {miz|!(f:K->num) (k:K->bool) (p:num) (m:num).
    (prime:num->bool) (p:num)
    ==> (num_divides:num->num->bool) ((p:num) EXP (m:num))
        ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
         (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
         (k:K->bool)
        (f:K->num)) =
        ((m:num) = 0 \/
         (FINITE:(K->bool)->bool)
         {(j:K) | (j:K) IN (k:K->bool) /\ ~((f:K->num) (j:K) = 1)} /\
         (?(i:K).
              (i:K) IN (k:K->bool) /\
              (num_divides:num->num->bool) ((p:num) EXP (m:num))
              ((f:K->num) (i:K)))) [1]
proof
  !(k:K->bool) (p:num) (m:num) (f:K->num).
      (prime:num->bool) (p:num)
      ==> (num_divides:num->num->bool) ((p:num) EXP (m:num))
          ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
           (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
           (k:K->bool)
          (f:K->num)) =
          ((m:num) = 0 \/
           (FINITE:(K->bool)->bool)
           {(j:K) | (j:K) IN (k:K->bool) /\ ~((f:K->num) (j:K) = 1)} /\
           (?(i:K).
                (i:K) IN (k:K->bool) /\
                (num_divides:num->num->bool) ((p:num) EXP (m:num))
                ((f:K->num) (i:K)))) [2]
  proof
    let k be K->bool;
    let p m be num;
    let f be K->num;
    assume (prime:num->bool) (p:num) [3];
    (m:num) = 0
    ==> (num_divides:num->num->bool) ((p:num) EXP (m:num))
        ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
         (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
         (k:K->bool)
        (f:K->num)) =
        ((m:num) = 0 \/
         (FINITE:(K->bool)->bool)
         {(j:K) | (j:K) IN (k:K->bool) /\ ~((f:K->num) (j:K) = 1)} /\
         (?(i:K).
              (i:K) IN (k:K->bool) /\
              (num_divides:num->num->bool) ((p:num) EXP (m:num))
              ((f:K->num) (i:K)))) [4]
    proof
      assume (m:num) = 0 [5];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [EXP; DIVIDES_1]),3,5;
    ~((m:num) = 0)
    ==> (num_divides:num->num->bool) ((p:num) EXP (m:num))
        ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
         (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
         (k:K->bool)
        (f:K->num)) =
        ((m:num) = 0 \/
         (FINITE:(K->bool)->bool)
         {(j:K) | (j:K) IN (k:K->bool) /\ ~((f:K->num) (j:K) = 1)} /\
         (?(i:K).
              (i:K) IN (k:K->bool) /\
              (num_divides:num->num->bool) ((p:num) EXP (m:num))
              ((f:K->num) (i:K)))) [6]
    proof
      assume ~((m:num) = 0) [7];
      ((((==>) :bool->bool->bool)
        ((FINITE :(K->bool)->bool)
         ((GSPEC :(K->bool)->K->bool)
          (\(v :K).
           (((?) :(K->bool)->bool)
            (\(x :K).
             ((((SETSPEC :K->bool->K->bool) (v :K))
               ((((/\) :bool->bool->bool)
                 ((((IN) :K->(K->bool)->bool) (x :K)) (k :K->bool)))
                (((~) :bool->bool)
                 ((((=) :num->num->bool) ((f :K->num) (x :K)))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
              (x :K))))))))
       ((((=) :bool->bool->bool)
         (((num_divides :num->num->bool)
           ((((EXP) :num->num->num) (p :num)) (m :num)))
          ((((iterate :(num->num->num)->(K->bool)->(K->num)->num)
             (\(m :num).
              (\(n :num).
               ((num_lcm :num#num->num)
                ((((,) :num->num->num#num) (m :num)) (n :num))))))
            ((GSPEC :(K->bool)->K->bool)
             (\(v :K).
              (((?) :(K->bool)->bool)
               (\(x :K).
                ((((SETSPEC :K->bool->K->bool) (v :K))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :K->(K->bool)->bool) (x :K)) (k :K->bool)))
                   (((~) :bool->bool)
                    ((((=) :num->num->bool) ((f :K->num) (x :K)))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 (x :K))))))) (f :K->num))))
        ((((/\) :bool->bool->bool) (T :bool))
         (((?) :(K->bool)->bool)
          (\(i :K).
           ((((/\) :bool->bool->bool)
             ((((IN) :K->(K->bool)->bool) (i :K)) (k :K->bool)))
            (((num_divides :num->num->bool)
              ((((EXP) :num->num->num) (p :num)) (m :num)))
             ((f :K->num) (i :K))))))))) [8]
      proof
        assume (FINITE:(K->bool)->bool)
               {(x:K) | (x:K) IN (k:K->bool) /\ ~((f:K->num) (x:K) = 1)} [9];
        (?(i:K).
             ((i:K) IN (k:K->bool) /\ ~((f:K->num) (i:K) = 1)) /\
             (num_divides:num->num->bool) ((p:num) EXP (m:num))
             ((f:K->num) (i:K))) =
        (?(i:K).
             (i:K) IN (k:K->bool) /\
             (num_divides:num->num->bool) ((p:num) EXP (m:num))
             ((f:K->num) (i:K))) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [DIVIDES_1; DIVIDES_ONE; PRIME_1; EXP_EQ_1]),3,7,9;
        (num_divides:num->num->bool) ((p:num) EXP (m:num))
        ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
         (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
         {(x:K) | (x:K) IN (k:K->bool) /\ ~((f:K->num) (x:K) = 1)}
        (f:K->num)) =
        (?(i:K).
             (i:K) IN (k:K->bool) /\
             (num_divides:num->num->bool) ((p:num) EXP (m:num))
             ((f:K->num) (i:K))) [11]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [PRIMEPOW_DIVIDES_ITERATE_LCM; IN_ELIM_THM]),3,7,9,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [DIVIDES_ONE; EXP_EQ_1]),3,7,9,11;
      ~(FINITE:(K->bool)->bool)
       {(x:K) | (x:K) IN (k:K->bool) /\ ~((f:K->num) (x:K) = 1)}
      ==> (num_divides:num->num->bool) ((p:num) EXP (m:num)) 1 =
          ((F:bool) /\
           (?(i:K).
                (i:K) IN (k:K->bool) /\
                (num_divides:num->num->bool) ((p:num) EXP (m:num))
                ((f:K->num) (i:K)))) [12]
      proof
        assume ~(FINITE:(K->bool)->bool)
                {(x:K) | (x:K) IN (k:K->bool) /\
                         ~((f:K->num) (x:K) = 1)} [13];
        ~((p:num) = 1) [14]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [DIVIDES_1; DIVIDES_ONE; PRIME_1; EXP_EQ_1]),3,7,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [DIVIDES_ONE; EXP_EQ_1]),3,7,13,14;
      ((((=) :bool->bool->bool)
        (((num_divides :num->num->bool)
          ((((EXP) :num->num->num) (p :num)) (m :num)))
         ((((COND :bool->num->num->num)
            ((FINITE :(K->bool)->bool)
             ((GSPEC :(K->bool)->K->bool)
              (\(v :K).
               (((?) :(K->bool)->bool)
                (\(x :K).
                 ((((SETSPEC :K->bool->K->bool) (v :K))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :K->(K->bool)->bool) (x :K)) (k :K->bool)))
                    (((~) :bool->bool)
                     ((((=) :num->num->bool) ((f :K->num) (x :K)))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))) (x :K))))))))
           ((((iterate :(num->num->num)->(K->bool)->(K->num)->num)
              (\(m :num).
               (\(n :num).
                ((num_lcm :num#num->num)
                 ((((,) :num->num->num#num) (m :num)) (n :num))))))
             ((GSPEC :(K->bool)->K->bool)
              (\(v :K).
               (((?) :(K->bool)->bool)
                (\(x :K).
                 ((((SETSPEC :K->bool->K->bool) (v :K))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :K->(K->bool)->bool) (x :K)) (k :K->bool)))
                    (((~) :bool->bool)
                     ((((=) :num->num->bool) ((f :K->num) (x :K)))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))) (x :K)))))))
            (f :K->num)))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
       ((((/\) :bool->bool->bool)
         ((FINITE :(K->bool)->bool)
          ((GSPEC :(K->bool)->K->bool)
           (\(v :K).
            (((?) :(K->bool)->bool)
             (\(j :K).
              ((((SETSPEC :K->bool->K->bool) (v :K))
                ((((/\) :bool->bool->bool)
                  ((((IN) :K->(K->bool)->bool) (j :K)) (k :K->bool)))
                 (((~) :bool->bool)
                  ((((=) :num->num->bool) ((f :K->num) (j :K)))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
               (j :K))))))))
        (((?) :(K->bool)->bool)
         (\(i :K).
          ((((/\) :bool->bool->bool)
            ((((IN) :K->(K->bool)->bool) (i :K)) (k :K->bool)))
           (((num_divides :num->num->bool)
             ((((EXP) :num->num->num) (p :num)) (m :num)))
            ((f :K->num) (i :K)))))))) [15]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),3,7,8,12;
      (num_divides:num->num->bool) ((p:num) EXP (m:num))
      (if (FINITE:(K->bool)->bool)
          ((support:(num->num->num)->(K->num)->(K->bool)->K->bool)
           (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
           (f:K->num)
          (k:K->bool))
       then (iterate:(num->num->num)->(K->bool)->(K->num)->num)
            (\(m:num) (n:num).
                 (num_lcm:num#num->num) ((m:num),(n:num)))
            ((support:(num->num->num)->(K->num)->(K->bool)->K->bool)
             (\(m:num) (n:num).
                  (num_lcm:num#num->num) ((m:num),(n:num)))
             (f:K->num)
            (k:K->bool))
            (f:K->num)
       else (neutral:(num->num->num)->num)
            (\(m:num) (n:num).
                 (num_lcm:num#num->num) ((m:num),(n:num)))) =
      ((FINITE:(K->bool)->bool)
       {(j:K) | (j:K) IN (k:K->bool) /\ ~((f:K->num) (j:K) = 1)} /\
       (?(i:K).
            (i:K) IN (k:K->bool) /\
            (num_divides:num->num->bool) ((p:num) EXP (m:num))
            ((f:K->num) (i:K)))) [16]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [support; NEUTRAL_LCM]),3,7,15;
      (num_divides:num->num->bool) ((p:num) EXP (m:num))
      ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
       (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
       (k:K->bool)
      (f:K->num)) =
      ((FINITE:(K->bool)->bool)
       {(j:K) | (j:K) IN (k:K->bool) /\ ~((f:K->num) (j:K) = 1)} /\
       (?(i:K).
            (i:K) IN (k:K->bool) /\
            (num_divides:num->num->bool) ((p:num) EXP (m:num))
            ((f:K->num) (i:K)))) [17]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [ITERATE_EXPAND_CASES]),3,7,16;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [EXP; DIVIDES_1]),3,7,17;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "m = 0")),3,4,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let PRIME_DIVIDES_ITERATE_LCM_GEN = Miz3_inline.prove
 (`!f (k:K->bool) p.
        prime p
        ==> (p divides iterate (\m n:num. lcm(m,n)) k f <=>
             FINITE {j | j IN k /\ ~(f j = 1)} /\
             ?i. i IN k /\ p divides (f i))`,
  ("@binding:Library/prime.ml:2193:4:PRIME_DIVIDES_ITERATE_LCM_GEN:0", {miz|!(f:K->num) (k:K->bool) (p:num).
    (prime:num->bool) (p:num)
    ==> (num_divides:num->num->bool) (p:num)
        ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
         (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
         (k:K->bool)
        (f:K->num)) =
        ((FINITE:(K->bool)->bool)
         {(j:K) | (j:K) IN (k:K->bool) /\ ~((f:K->num) (j:K) = 1)} /\
         (?(i:K).
              (i:K) IN (k:K->bool) /\
              (num_divides:num->num->bool) (p:num) ((f:K->num) (i:K)))) [1]
proof
  !(k:K->bool) (p:num) (f:K->num).
      (prime:num->bool) (p:num)
      ==> (num_divides:num->num->bool) (p:num)
          ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
           (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
           (k:K->bool)
          (f:K->num)) =
          ((FINITE:(K->bool)->bool)
           {(j:K) | (j:K) IN (k:K->bool) /\ ~((f:K->num) (j:K) = 1)} /\
           (?(i:K).
                (i:K) IN (k:K->bool) /\
                (num_divides:num->num->bool) (p:num) ((f:K->num) (i:K)))) [2]
  proof
    let k be K->bool;
    let p be num;
    let f be K->num;
    ((((==>) :bool->bool->bool)
    ((((==>) :bool->bool->bool) ((prime :num->bool) (p :num)))
     ((((=) :bool->bool->bool)
       (((num_divides :num->num->bool)
         ((((EXP) :num->num->num) (p :num))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
        ((((iterate :(num->num->num)->(K->bool)->(K->num)->num)
           (\(m :num).
            (\(n :num).
             ((num_lcm :num#num->num)
              ((((,) :num->num->num#num) (m :num)) (n :num))))))
          (k :K->bool)) (f :K->num))))
      ((((\/) :bool->bool->bool)
        ((((=) :num->num->bool)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
         ((NUMERAL :num->num) (_0 :num))))
       ((((/\) :bool->bool->bool)
         ((FINITE :(K->bool)->bool)
          ((GSPEC :(K->bool)->K->bool)
           (\(v :K).
            (((?) :(K->bool)->bool)
             (\(j :K).
              ((((SETSPEC :K->bool->K->bool) (v :K))
                ((((/\) :bool->bool->bool)
                  ((((IN) :K->(K->bool)->bool) (j :K)) (k :K->bool)))
                 (((~) :bool->bool)
                  ((((=) :num->num->bool) ((f :K->num) (j :K)))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
               (j :K))))))))
        (((?) :(K->bool)->bool)
         (\(i :K).
          ((((/\) :bool->bool->bool)
            ((((IN) :K->(K->bool)->bool) (i :K)) (k :K->bool)))
           (((num_divides :num->num->bool)
             ((((EXP) :num->num->num) (p :num))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
            ((f :K->num) (i :K)))))))))))
    ((((==>) :bool->bool->bool) ((prime :num->bool) (p :num)))
    ((((=) :bool->bool->bool)
      (((num_divides :num->num->bool) (p :num))
       ((((iterate :(num->num->num)->(K->bool)->(K->num)->num)
          (\(m :num).
           (\(n :num).
            ((num_lcm :num#num->num)
             ((((,) :num->num->num#num) (m :num)) (n :num))))))
         (k :K->bool)) (f :K->num))))
     ((((/\) :bool->bool->bool)
       ((FINITE :(K->bool)->bool)
        ((GSPEC :(K->bool)->K->bool)
         (\(v :K).
          (((?) :(K->bool)->bool)
           (\(j :K).
            ((((SETSPEC :K->bool->K->bool) (v :K))
              ((((/\) :bool->bool->bool)
                ((((IN) :K->(K->bool)->bool) (j :K)) (k :K->bool)))
               (((~) :bool->bool)
                ((((=) :num->num->bool) ((f :K->num) (j :K)))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
             (j :K))))))))
      (((?) :(K->bool)->bool)
       (\(i :K).
        ((((/\) :bool->bool->bool)
          ((((IN) :K->(K->bool)->bool) (i :K)) (k :K->bool)))
         (((num_divides :num->num->bool) (p :num))
          ((f :K->num) (i :K)))))))))) [3]
      by REWRITE_TAC [EXP_1; ARITH_EQ];
  qed by MIZ3_HOL_BRANCHES [] 1 (MP_TAC
  (ISPECL
     [parse_term "f:K->num";
     parse_term "k:K->bool";
     parse_term "p:num";
     parse_term "1"] PRIMEPOW_DIVIDES_ITERATE_LCM_GEN)),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let PRIME_DIVIDES_ITERATE_LCM = Miz3_inline.prove
 (`!f (k:K->bool) p.
        FINITE k /\ prime p
        ==> (p divides iterate (\m n:num. lcm(m,n)) k f <=>
             ?i. i IN k /\ p divides (f i))`,
  ("@binding:Library/prime.ml:2204:4:PRIME_DIVIDES_ITERATE_LCM:0", {miz|!(f:K->num) (k:K->bool) (p:num).
    (FINITE:(K->bool)->bool) (k:K->bool) /\ (prime:num->bool) (p:num)
    ==> (num_divides:num->num->bool) (p:num)
        ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
         (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
         (k:K->bool)
        (f:K->num)) =
        (?(i:K).
             (i:K) IN (k:K->bool) /\
             (num_divides:num->num->bool) (p:num) ((f:K->num) (i:K))) [1] by SIMP_TAC [PRIME_DIVIDES_ITERATE_LCM_GEN; FINITE_RESTRICT];
|miz}));;

let ITERATE_LCM_EQ_0_GEN = Miz3_inline.prove
 (`!(k:K->bool) f.
        iterate (\m n. lcm(m,n)) k f = 0 <=>
        FINITE {j | j IN k /\ ~(f j = 1)} /\
        ?j. j IN k /\ f j = 0`,
  ("@binding:Library/prime.ml:2211:4:ITERATE_LCM_EQ_0_GEN:0", {miz|!(k:K->bool) (f:K->num).
    ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
     (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
     (k:K->bool)
     (f:K->num) =
     0) =
    ((FINITE:(K->bool)->bool)
     {(j:K) | (j:K) IN (k:K->bool) /\ ~((f:K->num) (j:K) = 1)} /\
     (?(j:K). (j:K) IN (k:K->bool) /\ (f:K->num) (j:K) = 0)) [1]
proof
  let k be K->bool;
  let f be K->num;
  ((((==>) :bool->bool->bool)
    ((FINITE :(K->bool)->bool)
     ((GSPEC :(K->bool)->K->bool)
      (\(v :K).
       (((?) :(K->bool)->bool)
        (\(x :K).
         ((((SETSPEC :K->bool->K->bool) (v :K))
           ((((/\) :bool->bool->bool)
             ((((IN) :K->(K->bool)->bool) (x :K)) (k :K->bool)))
            (((~) :bool->bool)
             ((((=) :num->num->bool) ((f :K->num) (x :K)))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
          (x :K))))))))
   ((((=) :bool->bool->bool)
     ((((=) :num->num->bool)
       ((((iterate :(num->num->num)->(K->bool)->(K->num)->num)
          (\(m :num).
           (\(n :num).
            ((num_lcm :num#num->num)
             ((((,) :num->num->num#num) (m :num)) (n :num))))))
         ((GSPEC :(K->bool)->K->bool)
          (\(v :K).
           (((?) :(K->bool)->bool)
            (\(x :K).
             ((((SETSPEC :K->bool->K->bool) (v :K))
               ((((/\) :bool->bool->bool)
                 ((((IN) :K->(K->bool)->bool) (x :K)) (k :K->bool)))
                (((~) :bool->bool)
                 ((((=) :num->num->bool) ((f :K->num) (x :K)))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
              (x :K))))))) (f :K->num)))
      ((NUMERAL :num->num) (_0 :num))))
    ((((/\) :bool->bool->bool) (T :bool))
     (((?) :(K->bool)->bool)
      (\(j :K).
       ((((/\) :bool->bool->bool)
         ((((IN) :K->(K->bool)->bool) (j :K)) (k :K->bool)))
        ((((=) :num->num->bool) ((f :K->num) (j :K)))
         ((NUMERAL :num->num) (_0 :num))))))))) [2]
  proof
    assume (FINITE:(K->bool)->bool)
           {(x:K) | (x:K) IN (k:K->bool) /\ ~((f:K->num) (x:K) = 1)} [3];
    ~(1 = 0) [4] by CONV_TAC NUM_REDUCE_CONV;
    ((neutral:(num->num->num)->num)
     (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num))) =
     0) =
    (?(j:K). (j:K) IN {} /\ (f:K->num) (j:K) = 0) /\
    (!(x:K) (k:K->bool).
         ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
          (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
          (k:K->bool)
          (f:K->num) =
          0) =
         (?(j:K). (j:K) IN (k:K->bool) /\ (f:K->num) (j:K) = 0) /\
         ~((x:K) IN (k:K->bool)) /\
         (FINITE:(K->bool)->bool) (k:K->bool)
         ==> ((num_lcm:num#num->num)
              ((f:K->num) (x:K),
               (iterate:(num->num->num)->(K->bool)->(K->num)->num)
               (\(m:num) (n:num).
                    (num_lcm:num#num->num) ((m:num),(n:num)))
               (k:K->bool)
               (f:K->num)) =
              0) =
             (?(j:K).
                  (j:K) IN (x:K) INSERT (k:K->bool) /\
                  (f:K->num) (j:K) = 0)) [5]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [NEUTRAL_LCM; LCM_ZERO; EXISTS_IN_INSERT; NOT_IN_EMPTY]),4;
    ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
     (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
     {}
     (f:K->num) =
     0) =
    (?(j:K). (j:K) IN {} /\ (f:K->num) (j:K) = 0) /\
    (!(x:K) (k:K->bool).
         ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
          (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
          (k:K->bool)
          (f:K->num) =
          0) =
         (?(j:K). (j:K) IN (k:K->bool) /\ (f:K->num) (j:K) = 0) /\
         ~((x:K) IN (k:K->bool)) /\
         (FINITE:(K->bool)->bool) (k:K->bool)
         ==> ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
              (\(m:num) (n:num).
                   (num_lcm:num#num->num) ((m:num),(n:num)))
              ((x:K) INSERT (k:K->bool))
              (f:K->num) =
              0) =
             (?(j:K).
                  (j:K) IN (x:K) INSERT (k:K->bool) /\
                  (f:K->num) (j:K) = 0)) [6]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [MATCH_MP ITERATE_CLAUSES MONOIDAL_LCM]),5;
    !(k:K->bool).
        (FINITE:(K->bool)->bool) (k:K->bool)
        ==> ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
             (\(m:num) (n:num).
                  (num_lcm:num#num->num) ((m:num),(n:num)))
             (k:K->bool)
             (f:K->num) =
             0) =
            (?(j:K). (j:K) IN (k:K->bool) /\ (f:K->num) (j:K) = 0) [7]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),6;
    ((((==>) :bool->bool->bool)
    ((FINITE :(K->bool)->bool)
    ((GSPEC :(K->bool)->K->bool)
    (\(v :K).
    (((?) :(K->bool)->bool)
    (\(x :K).
    ((((SETSPEC :K->bool->K->bool) (v :K))
    ((((/\) :bool->bool->bool)
     ((((IN) :K->(K->bool)->bool) (x :K)) (k :K->bool)))
    (((~) :bool->bool)
     ((((=) :num->num->bool) ((f :K->num) (x :K)))
      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))) (x :K))))))))
    ((((=) :bool->bool->bool)
    ((((=) :num->num->bool)
    ((((iterate :(num->num->num)->(K->bool)->(K->num)->num)
    (\(m :num).
    (\(n :num).
    ((num_lcm :num#num->num)
     ((((,) :num->num->num#num) (m :num)) (n :num))))))
    ((GSPEC :(K->bool)->K->bool)
    (\(v :K).
    (((?) :(K->bool)->bool)
    (\(x :K).
     ((((SETSPEC :K->bool->K->bool) (v :K))
       ((((/\) :bool->bool->bool)
         ((((IN) :K->(K->bool)->bool) (x :K)) (k :K->bool)))
        (((~) :bool->bool)
         ((((=) :num->num->bool) ((f :K->num) (x :K)))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
      (x :K))))))) (f :K->num))) ((NUMERAL :num->num) (_0 :num))))
    (((?) :(K->bool)->bool)
    (\(j :K).
    ((((/\) :bool->bool->bool)
    ((((IN) :K->(K->bool)->bool) (j :K))
    ((GSPEC :(K->bool)->K->bool)
    (\(v :K).
    (((?) :(K->bool)->bool)
    (\(j :K).
     ((((SETSPEC :K->bool->K->bool) (v :K))
       ((((/\) :bool->bool->bool)
         ((((IN) :K->(K->bool)->bool) (j :K)) (k :K->bool)))
        (((~) :bool->bool)
         ((((=) :num->num->bool) ((f :K->num) (j :K)))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
      (j :K))))))))
    ((((=) :num->num->bool) ((f :K->num) (j :K)))
    ((NUMERAL :num->num) (_0 :num)))))))) [8]
      by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC
  ((parse_term "{j:K | j IN k /\\ ~(f j = 1)}"), (parse_term "k:K->bool"))),7;
    ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
     (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
     {(x:K) | (x:K) IN (k:K->bool) /\ ~((f:K->num) (x:K) = 1)}
     (f:K->num) =
     0) =
    (?(j:K).
         (j:K) IN
         {(j:K) | (j:K) IN (k:K->bool) /\ ~((f:K->num) (j:K) = 1)} /\
         (f:K->num) (j:K) = 0) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),3,8;
    ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
     (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
     {(x:K) | (x:K) IN (k:K->bool) /\ ~((f:K->num) (x:K) = 1)}
     (f:K->num) =
     0) =
    (?(j:K).
         (j:K) IN (k:K->bool) /\
         ~((f:K->num) (j:K) = 1) /\
         (f:K->num) (j:K) = 0) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC
  [SET_RULE
     (parse_term
        "j IN k /\\ ~(f j = 1) /\\ f j = 0 <=>\n    j IN {j | j IN k /\\ ~(f j = 1)} /\\ f j = 0")]),3,9;
    ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
     (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
     {(x:K) | (x:K) IN (k:K->bool) /\ ~((f:K->num) (x:K) = 1)}
     (f:K->num) =
     0) =
    (?(j:K). (j:K) IN (k:K->bool) /\ (f:K->num) (j:K) = 0) [11] by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV ONCE_DEPTH_CONV)
  [ARITH_RULE (parse_term "n = 0 <=> ~(n = 1) /\\ n = 0")]),3,10;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ARITH_EQ]),3,11;
  ~(FINITE:(K->bool)->bool)
   {(x:K) | (x:K) IN (k:K->bool) /\ ~((f:K->num) (x:K) = 1)}
  ==> (1 = 0) =
      ((F:bool) /\
       (?(j:K). (j:K) IN (k:K->bool) /\ (f:K->num) (j:K) = 0)) [12]
  proof
    assume ~(FINITE:(K->bool)->bool)
            {(x:K) | (x:K) IN (k:K->bool) /\ ~((f:K->num) (x:K) = 1)} [13];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ARITH_EQ]),13;
  ((((=) :bool->bool->bool)
    ((((=) :num->num->bool)
      ((((COND :bool->num->num->num)
         ((FINITE :(K->bool)->bool)
          ((GSPEC :(K->bool)->K->bool)
           (\(v :K).
            (((?) :(K->bool)->bool)
             (\(x :K).
              ((((SETSPEC :K->bool->K->bool) (v :K))
                ((((/\) :bool->bool->bool)
                  ((((IN) :K->(K->bool)->bool) (x :K)) (k :K->bool)))
                 (((~) :bool->bool)
                  ((((=) :num->num->bool) ((f :K->num) (x :K)))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
               (x :K))))))))
        ((((iterate :(num->num->num)->(K->bool)->(K->num)->num)
           (\(m :num).
            (\(n :num).
             ((num_lcm :num#num->num)
              ((((,) :num->num->num#num) (m :num)) (n :num))))))
          ((GSPEC :(K->bool)->K->bool)
           (\(v :K).
            (((?) :(K->bool)->bool)
             (\(x :K).
              ((((SETSPEC :K->bool->K->bool) (v :K))
                ((((/\) :bool->bool->bool)
                  ((((IN) :K->(K->bool)->bool) (x :K)) (k :K->bool)))
                 (((~) :bool->bool)
                  ((((=) :num->num->bool) ((f :K->num) (x :K)))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
               (x :K))))))) (f :K->num)))
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
     ((NUMERAL :num->num) (_0 :num))))
   ((((/\) :bool->bool->bool)
     ((FINITE :(K->bool)->bool)
      ((GSPEC :(K->bool)->K->bool)
       (\(v :K).
        (((?) :(K->bool)->bool)
         (\(j :K).
          ((((SETSPEC :K->bool->K->bool) (v :K))
            ((((/\) :bool->bool->bool)
              ((((IN) :K->(K->bool)->bool) (j :K)) (k :K->bool)))
             (((~) :bool->bool)
              ((((=) :num->num->bool) ((f :K->num) (j :K)))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
           (j :K))))))))
    (((?) :(K->bool)->bool)
     (\(j :K).
      ((((/\) :bool->bool->bool)
        ((((IN) :K->(K->bool)->bool) (j :K)) (k :K->bool)))
       ((((=) :num->num->bool) ((f :K->num) (j :K)))
        ((NUMERAL :num->num) (_0 :num)))))))) [14]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,12;
  ((if (FINITE:(K->bool)->bool)
       ((support:(num->num->num)->(K->num)->(K->bool)->K->bool)
        (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
        (f:K->num)
       (k:K->bool))
    then (iterate:(num->num->num)->(K->bool)->(K->num)->num)
         (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
         ((support:(num->num->num)->(K->num)->(K->bool)->K->bool)
          (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
          (f:K->num)
         (k:K->bool))
         (f:K->num)
    else (neutral:(num->num->num)->num)
         (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))) =
   0) =
  ((FINITE:(K->bool)->bool)
   {(j:K) | (j:K) IN (k:K->bool) /\ ~((f:K->num) (j:K) = 1)} /\
   (?(j:K). (j:K) IN (k:K->bool) /\ (f:K->num) (j:K) = 0)) [15]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [support; NEUTRAL_LCM]),14;
qed
  by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [ITERATE_EXPAND_CASES]),15;
|miz}));;

let ITERATE_LCM_EQ_0 = Miz3_inline.prove
 (`!(k:K->bool) f.
        FINITE k
        ==> (iterate (\m n. lcm(m,n)) k f = 0 <=>
             ?j. j IN k /\ f j = 0)`,
  ("@binding:Library/prime.ml:2232:4:ITERATE_LCM_EQ_0:0", {miz|!(k:K->bool) (f:K->num).
    (FINITE:(K->bool)->bool) (k:K->bool)
    ==> ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
         (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
         (k:K->bool)
         (f:K->num) =
         0) =
        (?(j:K). (j:K) IN (k:K->bool) /\ (f:K->num) (j:K) = 0) [1] by SIMP_TAC [ITERATE_LCM_EQ_0_GEN; FINITE_RESTRICT];
|miz}));;

let ITERATE_LCM_EQ_1_GEN = Miz3_inline.prove
 (`!(k:K->bool) f.
        iterate (\m n. lcm(m,n)) k f = 1 <=>
        FINITE {j | j IN k /\ ~(f j = 1)} ==> !j. j IN k ==> f j = 1`,
  ("@binding:Library/prime.ml:2239:4:ITERATE_LCM_EQ_1_GEN:0", {miz|!(k:K->bool) (f:K->num).
    ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
     (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
     (k:K->bool)
     (f:K->num) =
     1) =
    ((FINITE:(K->bool)->bool)
     {(j:K) | (j:K) IN (k:K->bool) /\ ~((f:K->num) (j:K) = 1)}
     ==> (!(j:K). (j:K) IN (k:K->bool) ==> (f:K->num) (j:K) = 1)) [1]
proof
  let k be K->bool;
  let f be K->num;
  ((((==>) :bool->bool->bool)
    ((FINITE :(K->bool)->bool)
     ((GSPEC :(K->bool)->K->bool)
      (\(v :K).
       (((?) :(K->bool)->bool)
        (\(x :K).
         ((((SETSPEC :K->bool->K->bool) (v :K))
           ((((/\) :bool->bool->bool)
             ((((IN) :K->(K->bool)->bool) (x :K)) (k :K->bool)))
            (((~) :bool->bool)
             ((((=) :num->num->bool) ((f :K->num) (x :K)))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
          (x :K))))))))
   ((((=) :bool->bool->bool)
     ((((=) :num->num->bool)
       ((((iterate :(num->num->num)->(K->bool)->(K->num)->num)
          (\(m :num).
           (\(n :num).
            ((num_lcm :num#num->num)
             ((((,) :num->num->num#num) (m :num)) (n :num))))))
         ((GSPEC :(K->bool)->K->bool)
          (\(v :K).
           (((?) :(K->bool)->bool)
            (\(x :K).
             ((((SETSPEC :K->bool->K->bool) (v :K))
               ((((/\) :bool->bool->bool)
                 ((((IN) :K->(K->bool)->bool) (x :K)) (k :K->bool)))
                (((~) :bool->bool)
                 ((((=) :num->num->bool) ((f :K->num) (x :K)))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
              (x :K))))))) (f :K->num)))
      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
    ((((==>) :bool->bool->bool) (T :bool))
     (((!) :(K->bool)->bool)
      (\(j :K).
       ((((==>) :bool->bool->bool)
         ((((IN) :K->(K->bool)->bool) (j :K)) (k :K->bool)))
        ((((=) :num->num->bool) ((f :K->num) (j :K)))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))) [2]
  proof
    assume (FINITE:(K->bool)->bool)
           {(x:K) | (x:K) IN (k:K->bool) /\ ~((f:K->num) (x:K) = 1)} [3];
    !(x:K) (k:K->bool).
        ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
         (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
         (k:K->bool)
         (f:K->num) =
         1) =
        (!(j:K). (j:K) IN (k:K->bool) ==> (f:K->num) (j:K) = 1) /\
        ~((x:K) IN (k:K->bool)) /\
        (FINITE:(K->bool)->bool) (k:K->bool)
        ==> ((f:K->num) (x:K) = 1 /\
             (!(j:K). (j:K) IN (k:K->bool) ==> (f:K->num) (j:K) = 1)) =
            (!(j:K).
                 (j:K) IN (x:K) INSERT (k:K->bool)
                 ==> (f:K->num) (j:K) = 1) [4] by SET_TAC [];
    ((neutral:(num->num->num)->num)
     (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num))) =
     1) =
    (!(j:K). (j:K) IN {} ==> (f:K->num) (j:K) = 1) /\
    (!(x:K) (k:K->bool).
         ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
          (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
          (k:K->bool)
          (f:K->num) =
          1) =
         (!(j:K). (j:K) IN (k:K->bool) ==> (f:K->num) (j:K) = 1) /\
         ~((x:K) IN (k:K->bool)) /\
         (FINITE:(K->bool)->bool) (k:K->bool)
         ==> ((num_lcm:num#num->num)
              ((f:K->num) (x:K),
               (iterate:(num->num->num)->(K->bool)->(K->num)->num)
               (\(m:num) (n:num).
                    (num_lcm:num#num->num) ((m:num),(n:num)))
               (k:K->bool)
               (f:K->num)) =
              1) =
             (!(j:K).
                  (j:K) IN (x:K) INSERT (k:K->bool)
                  ==> (f:K->num) (j:K) = 1)) [5]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [NEUTRAL_LCM; LCM_EQ_1; NOT_IN_EMPTY]),4;
    ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
     (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
     {}
     (f:K->num) =
     1) =
    (!(j:K). (j:K) IN {} ==> (f:K->num) (j:K) = 1) /\
    (!(x:K) (k:K->bool).
         ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
          (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
          (k:K->bool)
          (f:K->num) =
          1) =
         (!(j:K). (j:K) IN (k:K->bool) ==> (f:K->num) (j:K) = 1) /\
         ~((x:K) IN (k:K->bool)) /\
         (FINITE:(K->bool)->bool) (k:K->bool)
         ==> ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
              (\(m:num) (n:num).
                   (num_lcm:num#num->num) ((m:num),(n:num)))
              ((x:K) INSERT (k:K->bool))
              (f:K->num) =
              1) =
             (!(j:K).
                  (j:K) IN (x:K) INSERT (k:K->bool)
                  ==> (f:K->num) (j:K) = 1)) [6]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [MATCH_MP ITERATE_CLAUSES MONOIDAL_LCM]),5;
    !(k:K->bool).
        (FINITE:(K->bool)->bool) (k:K->bool)
        ==> ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
             (\(m:num) (n:num).
                  (num_lcm:num#num->num) ((m:num),(n:num)))
             (k:K->bool)
             (f:K->num) =
             1) =
            (!(j:K). (j:K) IN (k:K->bool) ==> (f:K->num) (j:K) = 1) [7]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),6;
    ((((==>) :bool->bool->bool)
    ((FINITE :(K->bool)->bool)
    ((GSPEC :(K->bool)->K->bool)
    (\(v :K).
    (((?) :(K->bool)->bool)
    (\(x :K).
    ((((SETSPEC :K->bool->K->bool) (v :K))
    ((((/\) :bool->bool->bool)
     ((((IN) :K->(K->bool)->bool) (x :K)) (k :K->bool)))
    (((~) :bool->bool)
     ((((=) :num->num->bool) ((f :K->num) (x :K)))
      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))) (x :K))))))))
    ((((=) :bool->bool->bool)
    ((((=) :num->num->bool)
    ((((iterate :(num->num->num)->(K->bool)->(K->num)->num)
    (\(m :num).
    (\(n :num).
    ((num_lcm :num#num->num)
     ((((,) :num->num->num#num) (m :num)) (n :num))))))
    ((GSPEC :(K->bool)->K->bool)
    (\(v :K).
    (((?) :(K->bool)->bool)
    (\(x :K).
     ((((SETSPEC :K->bool->K->bool) (v :K))
       ((((/\) :bool->bool->bool)
         ((((IN) :K->(K->bool)->bool) (x :K)) (k :K->bool)))
        (((~) :bool->bool)
         ((((=) :num->num->bool) ((f :K->num) (x :K)))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
      (x :K))))))) (f :K->num)))
    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
    (((!) :(K->bool)->bool)
    (\(j :K).
    ((((==>) :bool->bool->bool)
    ((((IN) :K->(K->bool)->bool) (j :K))
    ((GSPEC :(K->bool)->K->bool)
    (\(v :K).
    (((?) :(K->bool)->bool)
    (\(j :K).
     ((((SETSPEC :K->bool->K->bool) (v :K))
       ((((/\) :bool->bool->bool)
         ((((IN) :K->(K->bool)->bool) (j :K)) (k :K->bool)))
        (((~) :bool->bool)
         ((((=) :num->num->bool) ((f :K->num) (j :K)))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
      (j :K))))))))
    ((((=) :num->num->bool) ((f :K->num) (j :K)))
    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))) [8]
      by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC
  ((parse_term "{j:K | j IN k /\\ ~(f j = 1)}"), (parse_term "k:K->bool"))),7;
    ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
     (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
     {(x:K) | (x:K) IN (k:K->bool) /\ ~((f:K->num) (x:K) = 1)}
     (f:K->num) =
     1) =
    (!(j:K).
         (j:K) IN
         {(j:K) | (j:K) IN (k:K->bool) /\ ~((f:K->num) (j:K) = 1)}
         ==> (f:K->num) (j:K) = 1) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),3,8;
    ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
     (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
     {(x:K) | (x:K) IN (k:K->bool) /\ ~((f:K->num) (x:K) = 1)}
     (f:K->num) =
     1) =
    (!(j:K). (j:K) IN (k:K->bool) ==> (f:K->num) (j:K) = 1) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC
  [SET_RULE
     (parse_term
        "(!j. j IN k ==> f j = 1) <=>\n    !j. j IN {j | j IN k /\\ ~(f j = 1)} ==> f j = 1")]),3,9;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,10;
  ~(FINITE:(K->bool)->bool)
   {(x:K) | (x:K) IN (k:K->bool) /\ ~((f:K->num) (x:K) = 1)}
  ==> (1 = 1) =
      ((F:bool)
       ==> (!(j:K). (j:K) IN (k:K->bool) ==> (f:K->num) (j:K) = 1)) [11]
  proof
    assume ~(FINITE:(K->bool)->bool)
            {(x:K) | (x:K) IN (k:K->bool) /\ ~((f:K->num) (x:K) = 1)} [12];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),12;
  ((((=) :bool->bool->bool)
    ((((=) :num->num->bool)
      ((((COND :bool->num->num->num)
         ((FINITE :(K->bool)->bool)
          ((GSPEC :(K->bool)->K->bool)
           (\(v :K).
            (((?) :(K->bool)->bool)
             (\(x :K).
              ((((SETSPEC :K->bool->K->bool) (v :K))
                ((((/\) :bool->bool->bool)
                  ((((IN) :K->(K->bool)->bool) (x :K)) (k :K->bool)))
                 (((~) :bool->bool)
                  ((((=) :num->num->bool) ((f :K->num) (x :K)))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
               (x :K))))))))
        ((((iterate :(num->num->num)->(K->bool)->(K->num)->num)
           (\(m :num).
            (\(n :num).
             ((num_lcm :num#num->num)
              ((((,) :num->num->num#num) (m :num)) (n :num))))))
          ((GSPEC :(K->bool)->K->bool)
           (\(v :K).
            (((?) :(K->bool)->bool)
             (\(x :K).
              ((((SETSPEC :K->bool->K->bool) (v :K))
                ((((/\) :bool->bool->bool)
                  ((((IN) :K->(K->bool)->bool) (x :K)) (k :K->bool)))
                 (((~) :bool->bool)
                  ((((=) :num->num->bool) ((f :K->num) (x :K)))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
               (x :K))))))) (f :K->num)))
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
   ((((==>) :bool->bool->bool)
     ((FINITE :(K->bool)->bool)
      ((GSPEC :(K->bool)->K->bool)
       (\(v :K).
        (((?) :(K->bool)->bool)
         (\(j :K).
          ((((SETSPEC :K->bool->K->bool) (v :K))
            ((((/\) :bool->bool->bool)
              ((((IN) :K->(K->bool)->bool) (j :K)) (k :K->bool)))
             (((~) :bool->bool)
              ((((=) :num->num->bool) ((f :K->num) (j :K)))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
           (j :K))))))))
    (((!) :(K->bool)->bool)
     (\(j :K).
      ((((==>) :bool->bool->bool)
        ((((IN) :K->(K->bool)->bool) (j :K)) (k :K->bool)))
       ((((=) :num->num->bool) ((f :K->num) (j :K)))
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))) [13]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,11;
  ((if (FINITE:(K->bool)->bool)
       ((support:(num->num->num)->(K->num)->(K->bool)->K->bool)
        (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
        (f:K->num)
       (k:K->bool))
    then (iterate:(num->num->num)->(K->bool)->(K->num)->num)
         (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
         ((support:(num->num->num)->(K->num)->(K->bool)->K->bool)
          (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
          (f:K->num)
         (k:K->bool))
         (f:K->num)
    else (neutral:(num->num->num)->num)
         (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))) =
   1) =
  ((FINITE:(K->bool)->bool)
   {(j:K) | (j:K) IN (k:K->bool) /\ ~((f:K->num) (j:K) = 1)}
   ==> (!(j:K). (j:K) IN (k:K->bool) ==> (f:K->num) (j:K) = 1)) [14]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [support; NEUTRAL_LCM]),13;
qed
  by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [ITERATE_EXPAND_CASES]),14;
|miz}));;

let ITERATE_LCM_EQ_1 = Miz3_inline.prove
 (`!(k:K->bool) f.
        FINITE k
        ==> (iterate (\m n. lcm(m,n)) k f = 1 <=>
             !j. j IN k ==> f j = 1)`,
  ("@binding:Library/prime.ml:2256:4:ITERATE_LCM_EQ_1:0", {miz|!(k:K->bool) (f:K->num).
    (FINITE:(K->bool)->bool) (k:K->bool)
    ==> ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
         (\(m:num) (n:num). (num_lcm:num#num->num) ((m:num),(n:num)))
         (k:K->bool)
         (f:K->num) =
         1) =
        (!(j:K). (j:K) IN (k:K->bool) ==> (f:K->num) (j:K) = 1) [1] by SIMP_TAC [ITERATE_LCM_EQ_1_GEN; FINITE_RESTRICT];
|miz}));;

let ITERATE_GCD_EQ_0_GEN = Miz3_inline.prove
 (`!(k:K->bool) f.
        iterate (\m n. gcd(m,n)) k f = 0 <=>
        FINITE {j | j IN k /\ ~(f j = 0)} ==> !j. j IN k ==> f j = 0`,
  ("@binding:Library/prime.ml:2263:4:ITERATE_GCD_EQ_0_GEN:0", {miz|!(k:K->bool) (f:K->num).
    ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
     (\(m:num) (n:num). (num_gcd:num#num->num) ((m:num),(n:num)))
     (k:K->bool)
     (f:K->num) =
     0) =
    ((FINITE:(K->bool)->bool)
     {(j:K) | (j:K) IN (k:K->bool) /\ ~((f:K->num) (j:K) = 0)}
     ==> (!(j:K). (j:K) IN (k:K->bool) ==> (f:K->num) (j:K) = 0)) [1]
proof
  let k be K->bool;
  let f be K->num;
  ((((==>) :bool->bool->bool)
    ((FINITE :(K->bool)->bool)
     ((GSPEC :(K->bool)->K->bool)
      (\(v :K).
       (((?) :(K->bool)->bool)
        (\(x :K).
         ((((SETSPEC :K->bool->K->bool) (v :K))
           ((((/\) :bool->bool->bool)
             ((((IN) :K->(K->bool)->bool) (x :K)) (k :K->bool)))
            (((~) :bool->bool)
             ((((=) :num->num->bool) ((f :K->num) (x :K)))
              ((NUMERAL :num->num) (_0 :num)))))) (x :K))))))))
   ((((=) :bool->bool->bool)
     ((((=) :num->num->bool)
       ((((iterate :(num->num->num)->(K->bool)->(K->num)->num)
          (\(m :num).
           (\(n :num).
            ((num_gcd :num#num->num)
             ((((,) :num->num->num#num) (m :num)) (n :num))))))
         ((GSPEC :(K->bool)->K->bool)
          (\(v :K).
           (((?) :(K->bool)->bool)
            (\(x :K).
             ((((SETSPEC :K->bool->K->bool) (v :K))
               ((((/\) :bool->bool->bool)
                 ((((IN) :K->(K->bool)->bool) (x :K)) (k :K->bool)))
                (((~) :bool->bool)
                 ((((=) :num->num->bool) ((f :K->num) (x :K)))
                  ((NUMERAL :num->num) (_0 :num)))))) (x :K)))))))
        (f :K->num))) ((NUMERAL :num->num) (_0 :num))))
    ((((==>) :bool->bool->bool) (T :bool))
     (((!) :(K->bool)->bool)
      (\(j :K).
       ((((==>) :bool->bool->bool)
         ((((IN) :K->(K->bool)->bool) (j :K)) (k :K->bool)))
        ((((=) :num->num->bool) ((f :K->num) (j :K)))
         ((NUMERAL :num->num) (_0 :num))))))))) [2]
  proof
    assume (FINITE:(K->bool)->bool)
           {(x:K) | (x:K) IN (k:K->bool) /\ ~((f:K->num) (x:K) = 0)} [3];
    !(x:K) (k:K->bool).
        ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
         (\(m:num) (n:num). (num_gcd:num#num->num) ((m:num),(n:num)))
         (k:K->bool)
         (f:K->num) =
         0) =
        (!(j:K). (j:K) IN (k:K->bool) ==> (f:K->num) (j:K) = 0) /\
        ~((x:K) IN (k:K->bool)) /\
        (FINITE:(K->bool)->bool) (k:K->bool)
        ==> ((f:K->num) (x:K) = 0 /\
             (!(j:K). (j:K) IN (k:K->bool) ==> (f:K->num) (j:K) = 0)) =
            (!(j:K).
                 (j:K) IN (x:K) INSERT (k:K->bool)
                 ==> (f:K->num) (j:K) = 0) [4] by SET_TAC [];
    ((neutral:(num->num->num)->num)
     (\(m:num) (n:num). (num_gcd:num#num->num) ((m:num),(n:num))) =
     0) =
    (!(j:K). (j:K) IN {} ==> (f:K->num) (j:K) = 0) /\
    (!(x:K) (k:K->bool).
         ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
          (\(m:num) (n:num). (num_gcd:num#num->num) ((m:num),(n:num)))
          (k:K->bool)
          (f:K->num) =
          0) =
         (!(j:K). (j:K) IN (k:K->bool) ==> (f:K->num) (j:K) = 0) /\
         ~((x:K) IN (k:K->bool)) /\
         (FINITE:(K->bool)->bool) (k:K->bool)
         ==> ((num_gcd:num#num->num)
              ((f:K->num) (x:K),
               (iterate:(num->num->num)->(K->bool)->(K->num)->num)
               (\(m:num) (n:num).
                    (num_gcd:num#num->num) ((m:num),(n:num)))
               (k:K->bool)
               (f:K->num)) =
              0) =
             (!(j:K).
                  (j:K) IN (x:K) INSERT (k:K->bool)
                  ==> (f:K->num) (j:K) = 0)) [5]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [NEUTRAL_GCD; GCD_ZERO; NOT_IN_EMPTY]),4;
    ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
     (\(m:num) (n:num). (num_gcd:num#num->num) ((m:num),(n:num)))
     {}
     (f:K->num) =
     0) =
    (!(j:K). (j:K) IN {} ==> (f:K->num) (j:K) = 0) /\
    (!(x:K) (k:K->bool).
         ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
          (\(m:num) (n:num). (num_gcd:num#num->num) ((m:num),(n:num)))
          (k:K->bool)
          (f:K->num) =
          0) =
         (!(j:K). (j:K) IN (k:K->bool) ==> (f:K->num) (j:K) = 0) /\
         ~((x:K) IN (k:K->bool)) /\
         (FINITE:(K->bool)->bool) (k:K->bool)
         ==> ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
              (\(m:num) (n:num).
                   (num_gcd:num#num->num) ((m:num),(n:num)))
              ((x:K) INSERT (k:K->bool))
              (f:K->num) =
              0) =
             (!(j:K).
                  (j:K) IN (x:K) INSERT (k:K->bool)
                  ==> (f:K->num) (j:K) = 0)) [6]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [MATCH_MP ITERATE_CLAUSES MONOIDAL_GCD]),5;
    !(k:K->bool).
        (FINITE:(K->bool)->bool) (k:K->bool)
        ==> ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
             (\(m:num) (n:num).
                  (num_gcd:num#num->num) ((m:num),(n:num)))
             (k:K->bool)
             (f:K->num) =
             0) =
            (!(j:K). (j:K) IN (k:K->bool) ==> (f:K->num) (j:K) = 0) [7]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),6;
    ((((==>) :bool->bool->bool)
    ((FINITE :(K->bool)->bool)
    ((GSPEC :(K->bool)->K->bool)
    (\(v :K).
    (((?) :(K->bool)->bool)
    (\(x :K).
    ((((SETSPEC :K->bool->K->bool) (v :K))
    ((((/\) :bool->bool->bool)
     ((((IN) :K->(K->bool)->bool) (x :K)) (k :K->bool)))
    (((~) :bool->bool)
     ((((=) :num->num->bool) ((f :K->num) (x :K)))
      ((NUMERAL :num->num) (_0 :num)))))) (x :K))))))))
    ((((=) :bool->bool->bool)
    ((((=) :num->num->bool)
    ((((iterate :(num->num->num)->(K->bool)->(K->num)->num)
    (\(m :num).
    (\(n :num).
    ((num_gcd :num#num->num)
     ((((,) :num->num->num#num) (m :num)) (n :num))))))
    ((GSPEC :(K->bool)->K->bool)
    (\(v :K).
    (((?) :(K->bool)->bool)
    (\(x :K).
     ((((SETSPEC :K->bool->K->bool) (v :K))
       ((((/\) :bool->bool->bool)
         ((((IN) :K->(K->bool)->bool) (x :K)) (k :K->bool)))
        (((~) :bool->bool)
         ((((=) :num->num->bool) ((f :K->num) (x :K)))
          ((NUMERAL :num->num) (_0 :num)))))) (x :K))))))) (f :K->num)))
    ((NUMERAL :num->num) (_0 :num))))
    (((!) :(K->bool)->bool)
    (\(j :K).
    ((((==>) :bool->bool->bool)
    ((((IN) :K->(K->bool)->bool) (j :K))
    ((GSPEC :(K->bool)->K->bool)
    (\(v :K).
    (((?) :(K->bool)->bool)
    (\(j :K).
     ((((SETSPEC :K->bool->K->bool) (v :K))
       ((((/\) :bool->bool->bool)
         ((((IN) :K->(K->bool)->bool) (j :K)) (k :K->bool)))
        (((~) :bool->bool)
         ((((=) :num->num->bool) ((f :K->num) (j :K)))
          ((NUMERAL :num->num) (_0 :num)))))) (j :K))))))))
    ((((=) :num->num->bool) ((f :K->num) (j :K)))
    ((NUMERAL :num->num) (_0 :num)))))))) [8]
      by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC
  ((parse_term "{j:K | j IN k /\\ ~(f j = 0)}"), (parse_term "k:K->bool"))),7;
    ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
     (\(m:num) (n:num). (num_gcd:num#num->num) ((m:num),(n:num)))
     {(x:K) | (x:K) IN (k:K->bool) /\ ~((f:K->num) (x:K) = 0)}
     (f:K->num) =
     0) =
    (!(j:K).
         (j:K) IN
         {(j:K) | (j:K) IN (k:K->bool) /\ ~((f:K->num) (j:K) = 0)}
         ==> (f:K->num) (j:K) = 0) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),3,8;
    ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
     (\(m:num) (n:num). (num_gcd:num#num->num) ((m:num),(n:num)))
     {(x:K) | (x:K) IN (k:K->bool) /\ ~((f:K->num) (x:K) = 0)}
     (f:K->num) =
     0) =
    (!(j:K). (j:K) IN (k:K->bool) ==> (f:K->num) (j:K) = 0) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC
  [SET_RULE
     (parse_term
        "(!j. j IN k ==> f j = 0) <=>\n    !j. j IN {j | j IN k /\\ ~(f j = 0)} ==> f j = 0")]),3,9;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,10;
  ~(FINITE:(K->bool)->bool)
   {(x:K) | (x:K) IN (k:K->bool) /\ ~((f:K->num) (x:K) = 0)}
  ==> (0 = 0) =
      ((F:bool)
       ==> (!(j:K). (j:K) IN (k:K->bool) ==> (f:K->num) (j:K) = 0)) [11]
  proof
    assume ~(FINITE:(K->bool)->bool)
            {(x:K) | (x:K) IN (k:K->bool) /\ ~((f:K->num) (x:K) = 0)} [12];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),12;
  ((((=) :bool->bool->bool)
    ((((=) :num->num->bool)
      ((((COND :bool->num->num->num)
         ((FINITE :(K->bool)->bool)
          ((GSPEC :(K->bool)->K->bool)
           (\(v :K).
            (((?) :(K->bool)->bool)
             (\(x :K).
              ((((SETSPEC :K->bool->K->bool) (v :K))
                ((((/\) :bool->bool->bool)
                  ((((IN) :K->(K->bool)->bool) (x :K)) (k :K->bool)))
                 (((~) :bool->bool)
                  ((((=) :num->num->bool) ((f :K->num) (x :K)))
                   ((NUMERAL :num->num) (_0 :num)))))) (x :K))))))))
        ((((iterate :(num->num->num)->(K->bool)->(K->num)->num)
           (\(m :num).
            (\(n :num).
             ((num_gcd :num#num->num)
              ((((,) :num->num->num#num) (m :num)) (n :num))))))
          ((GSPEC :(K->bool)->K->bool)
           (\(v :K).
            (((?) :(K->bool)->bool)
             (\(x :K).
              ((((SETSPEC :K->bool->K->bool) (v :K))
                ((((/\) :bool->bool->bool)
                  ((((IN) :K->(K->bool)->bool) (x :K)) (k :K->bool)))
                 (((~) :bool->bool)
                  ((((=) :num->num->bool) ((f :K->num) (x :K)))
                   ((NUMERAL :num->num) (_0 :num)))))) (x :K)))))))
         (f :K->num))) ((NUMERAL :num->num) (_0 :num))))
     ((NUMERAL :num->num) (_0 :num))))
   ((((==>) :bool->bool->bool)
     ((FINITE :(K->bool)->bool)
      ((GSPEC :(K->bool)->K->bool)
       (\(v :K).
        (((?) :(K->bool)->bool)
         (\(j :K).
          ((((SETSPEC :K->bool->K->bool) (v :K))
            ((((/\) :bool->bool->bool)
              ((((IN) :K->(K->bool)->bool) (j :K)) (k :K->bool)))
             (((~) :bool->bool)
              ((((=) :num->num->bool) ((f :K->num) (j :K)))
               ((NUMERAL :num->num) (_0 :num)))))) (j :K))))))))
    (((!) :(K->bool)->bool)
     (\(j :K).
      ((((==>) :bool->bool->bool)
        ((((IN) :K->(K->bool)->bool) (j :K)) (k :K->bool)))
       ((((=) :num->num->bool) ((f :K->num) (j :K)))
        ((NUMERAL :num->num) (_0 :num)))))))) [13]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,11;
  ((if (FINITE:(K->bool)->bool)
       ((support:(num->num->num)->(K->num)->(K->bool)->K->bool)
        (\(m:num) (n:num). (num_gcd:num#num->num) ((m:num),(n:num)))
        (f:K->num)
       (k:K->bool))
    then (iterate:(num->num->num)->(K->bool)->(K->num)->num)
         (\(m:num) (n:num). (num_gcd:num#num->num) ((m:num),(n:num)))
         ((support:(num->num->num)->(K->num)->(K->bool)->K->bool)
          (\(m:num) (n:num). (num_gcd:num#num->num) ((m:num),(n:num)))
          (f:K->num)
         (k:K->bool))
         (f:K->num)
    else (neutral:(num->num->num)->num)
         (\(m:num) (n:num). (num_gcd:num#num->num) ((m:num),(n:num)))) =
   0) =
  ((FINITE:(K->bool)->bool)
   {(j:K) | (j:K) IN (k:K->bool) /\ ~((f:K->num) (j:K) = 0)}
   ==> (!(j:K). (j:K) IN (k:K->bool) ==> (f:K->num) (j:K) = 0)) [14]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [support; NEUTRAL_GCD]),13;
qed
  by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [ITERATE_EXPAND_CASES]),14;
|miz}));;

let ITERATE_GCD_EQ_0 = Miz3_inline.prove
 (`!(k:K->bool) f.
        FINITE k
        ==> (iterate (\m n. gcd(m,n)) k f = 0 <=>
             !j. j IN k ==> f j = 0)`,
  ("@binding:Library/prime.ml:2280:4:ITERATE_GCD_EQ_0:0", {miz|!(k:K->bool) (f:K->num).
    (FINITE:(K->bool)->bool) (k:K->bool)
    ==> ((iterate:(num->num->num)->(K->bool)->(K->num)->num)
         (\(m:num) (n:num). (num_gcd:num#num->num) ((m:num),(n:num)))
         (k:K->bool)
         (f:K->num) =
         0) =
        (!(j:K). (j:K) IN (k:K->bool) ==> (f:K->num) (j:K) = 0) [1] by SIMP_TAC [ITERATE_GCD_EQ_0_GEN; FINITE_RESTRICT];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Induction principle for multiplicative functions etc.                     *)
(* ------------------------------------------------------------------------- *)

let INDUCT_COPRIME = Miz3_inline.prove
 (`!P. (!a b. 1 < a /\ 1 < b /\ coprime(a,b) /\ P a /\ P b ==> P(a * b)) /\
       (!p k. prime p ==> P(p EXP k))
       ==> !n. 1 < n ==> P n`,
  ("@binding:Library/prime.ml:2291:4:INDUCT_COPRIME:0", {miz|!(P:num->bool).
    (!(a:num) (b:num).
         1 < (a:num) /\
         1 < (b:num) /\
         (num_coprime:num#num->bool) ((a:num),(b:num)) /\
         (P:num->bool) (a:num) /\
         (P:num->bool) (b:num)
         ==> (P:num->bool) ((a:num) * (b:num))) /\
    (!(p:num) (k:num).
         (prime:num->bool) (p:num)
         ==> (P:num->bool) ((p:num) EXP (k:num)))
    ==> (!(n:num). 1 < (n:num) ==> (P:num->bool) (n:num)) [1]
proof
  let P be num->bool;
  (!(a:num) (b:num).
       1 < (a:num) /\
       1 < (b:num) /\
       (num_coprime:num#num->bool) ((a:num),(b:num)) /\
       (P:num->bool) (a:num) /\
       (P:num->bool) (b:num)
       ==> (P:num->bool) ((a:num) * (b:num))) /\
  (!(p:num) (k:num).
       (prime:num->bool) (p:num)
       ==> (P:num->bool) ((p:num) EXP (k:num)))
  ==> (!(n:num). 1 < (n:num) ==> (P:num->bool) (n:num)) [2]
  proof
    assume (!(a:num) (b:num).
                1 < (a:num) /\
                1 < (b:num) /\
                (num_coprime:num#num->bool) ((a:num),(b:num)) /\
                (P:num->bool) (a:num) /\
                (P:num->bool) (b:num)
                ==> (P:num->bool) ((a:num) * (b:num))) /\
           (!(p:num) (k:num).
                (prime:num->bool) (p:num)
                ==> (P:num->bool) ((p:num) EXP (k:num))) [3];
    !(n:num).
        (!(m:num).
             (m:num) < (n:num)
             ==> 1 < (m:num)
             ==> (P:num->bool) (m:num))
        ==> 1 < (n:num)
        ==> (P:num->bool) (n:num) [4]
    proof
      let n be num;
      1 < (n:num)
      ==> (!(m:num).
               (m:num) < (n:num)
               ==> 1 < (m:num)
               ==> (P:num->bool) (m:num))
      ==> (P:num->bool) (n:num) [5]
      proof
        assume 1 < (n:num) [6];
        assume !(m:num).
                   (m:num) < (n:num)
                   ==> 1 < (m:num)
                   ==> (P:num->bool) (m:num) [7];
        !(p:num).
            (prime:num->bool) (p:num) /\
            (num_divides:num->num->bool) (p:num) (n:num)
            ==> (P:num->bool) (n:num) [8]
        proof
          let p be num;
          assume (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) (p:num) (n:num) [9];
          !(m:num) (k:num).
              (n:num) = (p:num) EXP (k:num) * (m:num) /\
              (!(l:num).
                   (k:num) < (l:num)
                   ==> ~(?(x:num).
                             (n:num) = (p:num) EXP (l:num) * (x:num)))
              ==> (P:num->bool) (n:num) [10]
          proof
            let m k be num;
            (!(l:num).
                 (k:num) < (l:num)
                 ==> ~(?(x:num).
                           (n:num) = (p:num) EXP (l:num) * (x:num)))
            ==> (n:num) = (p:num) EXP (k:num) * (m:num)
            ==> (P:num->bool) (n:num) [11]
            proof
              assume !(l:num).
                         (k:num) < (l:num)
                         ==> ~(?(x:num).
                                   (n:num) =
                                   (p:num) EXP (l:num) * (x:num)) [12];
              assume (n:num) = (p:num) EXP (k:num) * (m:num) [13];
              (!(l:num).
                   (k:num) < (l:num)
                   ==> ~(?(x:num).
                             (p:num) EXP (k:num) * (m:num) =
                             (p:num) EXP (l:num) * (x:num)))
              ==> (prime:num->bool) (p:num) /\
                  (num_divides:num->num->bool) (p:num)
                  ((p:num) EXP (k:num) * (m:num))
              ==> 1 < (p:num) EXP (k:num) * (m:num)
              ==> (!(m':num).
                       (m':num) < (p:num) EXP (k:num) * (m:num)
                       ==> 1 < (m':num)
                       ==> (P:num->bool) (m':num))
              ==> (P:num->bool) ((p:num) EXP (k:num) * (m:num)) [14]
              proof
                assume !(l:num).
                           (k:num) < (l:num)
                           ==> ~(?(x:num).
                                     (p:num) EXP (k:num) * (m:num) =
                                     (p:num) EXP (l:num) * (x:num)) [15];
                assume (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num)
                       ((p:num) EXP (k:num) * (m:num)) [16];
                assume 1 < (p:num) EXP (k:num) * (m:num) [17];
                assume !(m':num).
                           (m':num) < (p:num) EXP (k:num) * (m:num)
                           ==> 1 < (m':num)
                           ==> (P:num->bool) (m':num) [18];
                (m:num) = 1
                ==> (P:num->bool) ((p:num) EXP (k:num) * (m:num)) [19]
                proof
                  assume (m:num) = 1 [20];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [MULT_CLAUSES]),3,18,17,16,15,20;
                ~((m:num) = 1)
                ==> (P:num->bool) ((p:num) EXP (k:num) * (m:num)) [21]
                proof
                  assume ~((m:num) = 1) [22];
                  ~((m:num) = 1)
                  ==> (!(l:num).
                           0 < (l:num)
                           ==> ~(?(x:num).
                                     (p:num) EXP 0 * (m:num) =
                                     (p:num) EXP (l:num) * (x:num)))
                  ==> (prime:num->bool) (p:num) /\
                      (num_divides:num->num->bool) (p:num)
                      ((p:num) EXP 0 * (m:num))
                  ==> 1 < (p:num) EXP 0 * (m:num)
                  ==> (!(m':num).
                           (m':num) < (p:num) EXP 0 * (m:num)
                           ==> 1 < (m':num)
                           ==> (P:num->bool) (m':num))
                  ==> (F:bool) [23]
                  proof
                    assume ~((m:num) = 1) [24];
                    assume !(l:num).
                               0 < (l:num)
                               ==> ~(?(x:num).
                                         (p:num) EXP 0 * (m:num) =
                                         (p:num) EXP (l:num) * (x:num)) [25];
                    assume (prime:num->bool) (p:num) /\
                           (num_divides:num->num->bool) (p:num)
                           ((p:num) EXP 0 * (m:num)) [26];
                    assume 1 < (p:num) EXP 0 * (m:num) [27];
                    assume !(m':num).
                             (m':num) < (p:num) EXP 0 * (m:num)
                             ==> 1 < (m':num)
                             ==> (P:num->bool) (m':num) [28];
                    (num_divides:num->num->bool) (p:num)
                    ((p:num) EXP 0 * (m:num))
                    ==> ~(?(x:num).
                              (p:num) EXP 0 * (m:num) =
                              (p:num) EXP 1 * (x:num))
                    ==> (F:bool) [29]
                      by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [EXP; EXP_1; MULT_CLAUSES; divides]),28,27,24;
                    ~(?(x:num).
                          (p:num) EXP 0 * (m:num) =
                          (p:num) EXP 1 * (x:num))
                    ==> (F:bool) [30]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC CONJUNCT2)),28,27,26,24,29;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (C MATCH_MP (ARITH_RULE (parse_term "0 < 1"))))),28,27,26,25,24,30;
                  ~((k:num) = 0) [31]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),18,17,16,15,22,23;
                  ~((k:num) = 0)
                  ==> (1 < (p:num) EXP (k:num) /\
                       1 < (m:num) /\
                       ~((m:num) = 0)) /\
                      (num_coprime:num#num->bool)
                      ((p:num) EXP (k:num),(m:num)) /\
                      (1 < (p:num) EXP (k:num) /\ ~((m:num) = 0)
                       ==> 1 < (m:num)
                       ==> (P:num->bool) (m:num)) [32]
                  proof
                    assume ~((k:num) = 0) [33];
                    2 <= (p:num)
                    ==> ~((p:num) = 0 \/ (m:num) = 0)
                    ==> (~((p:num) = 0) /\ ~((p:num) = 1)) /\
                        ~((m:num) = 0) [34]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_ARITH_TAC),18,15,22,33;
                    ~((p:num) = 0 \/ (m:num) = 0)
                    ==> (~((p:num) = 0) /\ ~((p:num) = 1)) /\
                        ~((m:num) = 0) [35]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) ((o) MP_TAC (MATCH_MP PRIME_GE_2)) CONJUNCT1)),18,16,15,22,33,34;
                    ~((p:num) EXP (k:num) * (m:num) = 0) /\
                    ~((p:num) EXP (k:num) * (m:num) = 1)
                    ==> (~((p:num) EXP (k:num) = 0) /\
                         ~((p:num) EXP (k:num) = 1)) /\
                        ~((m:num) = 0) [36]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [EXP_EQ_0; EXP_EQ_1; MULT_EQ_0; MULT_EQ_1]),18,16,15,22,33,35;
                    1 < (p:num) EXP (k:num) * (m:num)
                    ==> 1 < (p:num) EXP (k:num) /\
                        1 < (m:num) /\
                        ~((m:num) = 0) [37]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ARITH_RULE (parse_term "1 < x <=> ~(x = 0) /\\ ~(x = 1)")]),18,16,15,22,33,36;
                    1 < (p:num) EXP (k:num) /\
                    1 < (m:num) /\
                    ~((m:num) = 0) [38]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "1 < p EXP k * m")),18,17,16,15,22,33,37;
                    ~(num_divides:num->num->bool) (p:num) (m:num)
                    ==> (num_coprime:num#num->bool)
                        ((p:num) EXP (k:num),(m:num)) [39]
                    proof
                      assume ~(num_divides:num->num->bool) (p:num)
                              (m:num) [40];
                      (num_coprime:num#num->bool) ((m:num),(p:num)) [41]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_COPRIME; COPRIME_SYM]),18,17,16,22,33,40;
                      (num_coprime:num#num->bool)
                      ((m:num),(p:num) EXP (k:num)) [42]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COPRIME_EXP),18,17,16,22,33,40,41;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COPRIME_SYM]),18,17,16,22,33,40,42;
                    ~(?(x:num).
                          (p:num) EXP (k:num) = 0 \/
                          (m:num) = (p:num) * (x:num))
                    ==> (num_coprime:num#num->bool)
                        ((p:num) EXP (k:num),(m:num)) [43]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [EXP_EQ_0; PRIME_IMP_NZ; GSYM divides]),18,17,16,22,33,39;
                    ~(?(x:num).
                          (p:num) EXP (k:num) * (m:num) =
                          (p:num) EXP ((k:num) + 1) * (x:num))
                    ==> (num_coprime:num#num->bool)
                        ((p:num) EXP (k:num),(m:num)) [44]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXP_ADD; EXP_1; GSYM MULT_ASSOC; EQ_MULT_LCANCEL]),18,17,16,22,33,43;
                    (num_coprime:num#num->bool)
                    ((p:num) EXP (k:num),(m:num)) [45]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (C MATCH_MP (ARITH_RULE (parse_term "k < k + 1"))))),18,17,16,15,22,33,44;
                    1 < (p:num) EXP (k:num) /\ ~((m:num) = 0)
                    ==> 1 < (m:num)
                    ==> (P:num->bool) (m:num) [46]
                    proof
                      assume 1 < (p:num) EXP (k:num) /\ ~((m:num) = 0) [47];
                      1 * (m:num) < (p:num) EXP (k:num) * (m:num) [48]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LT_MULT_RCANCEL]),17,16,15,22,33,47;
                      (m:num) < (p:num) EXP (k:num) * (m:num) [49]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [ARITH_RULE (parse_term "m = 1 * m")]),17,16,15,22,33,47,48;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),18,17,16,15,22,33,47,49;
                    (num_coprime:num#num->bool)
                    ((p:num) EXP (k:num),(m:num)) /\
                    (1 < (p:num) EXP (k:num) /\ ~((m:num) = 0)
                     ==> 1 < (m:num)
                     ==> (P:num->bool) (m:num)) [50]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),18,17,16,15,22,33,45,46;
                    (1 < (p:num) EXP (k:num) /\
                     1 < (m:num) /\
                     ~((m:num) = 0)) /\
                    (num_coprime:num#num->bool)
                    ((p:num) EXP (k:num),(m:num)) /\
                    (1 < (p:num) EXP (k:num) /\ ~((m:num) = 0)
                     ==> 1 < (m:num)
                     ==> (P:num->bool) (m:num)) [51]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),18,17,16,15,22,33,38,50;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ALL_TAC),18,17,16,15,22,33,51;
                  (1 < (p:num) EXP (k:num) /\
                   1 < (m:num) /\
                   ~((m:num) = 0)) /\
                  (num_coprime:num#num->bool)
                  ((p:num) EXP (k:num),(m:num)) /\
                  (1 < (p:num) EXP (k:num) /\ ~((m:num) = 0)
                   ==> 1 < (m:num)
                   ==> (P:num->bool) (m:num)) [52]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(k = 0)") ASSUME_TAC),18,17,16,15,22,31,32;
                  ?(p':bool).
                      (1 < (p:num) EXP (k:num) /\
                       1 < (m:num) /\
                       ~(p':bool)) /\
                      (num_coprime:num#num->bool)
                      ((p:num) EXP (k:num),(m:num)) /\
                      (1 < (p:num) EXP (k:num) /\ ~(p':bool)
                       ==> 1 < (m:num)
                       ==> (P:num->bool) (m:num)) [53]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "m = 0")),18,17,16,15,22,52;
                  1 < (p:num) EXP (k:num) /\
                  1 < (m:num) /\
                  (num_coprime:num#num->bool)
                  ((p:num) EXP (k:num),(m:num)) /\
                  (P:num->bool) (m:num) [54]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "!p. (a /\\ b /\\ ~p) /\\ c /\\ (a /\\ ~p ==> b ==> d)\n        ==> a /\\ b /\\ c /\\ d"))),18,17,16,15,22,53;
                  (!(p:num) (k:num).
                       (prime:num->bool) (p:num)
                       ==> (P:num->bool) ((p:num) EXP (k:num)))
                  ==> 1 < (p:num) EXP (k:num) /\
                      1 < (m:num) /\
                      (num_coprime:num#num->bool)
                      ((p:num) EXP (k:num),(m:num)) /\
                      (P:num->bool) (m:num) [55]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),18,17,16,15,22,54;
                  (!(p:num) (k:num).
                       (prime:num->bool) (p:num)
                       ==> (P:num->bool) ((p:num) EXP (k:num)))
                  ==> 1 < (p:num) EXP (k:num) /\
                      1 < (m:num) /\
                      (num_coprime:num#num->bool)
                      ((p:num) EXP (k:num),(m:num)) /\
                      (P:num->bool) ((p:num) EXP (k:num)) /\
                      (P:num->bool) (m:num) [56]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),18,17,16,15,22,55;
                  (P:num->bool) ((p:num) EXP (k:num) * (m:num)) [57]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (CONJUNCTS_THEN2 MATCH_MP_TAC MP_TAC)),3,18,17,16,15,22,56;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [MULT_CLAUSES]),3,18,17,16,15,22,57;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "m = 1")),3,18,17,16,15,19,21;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST_ALL_TAC),3,7,6,9,13,12,14;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),3,7,6,9,11;
          !(k:num) (x:num).
              (n:num) = (p:num) EXP (k:num) * (x:num) /\
              (!(l:num).
                   (k:num) < (l:num)
                   ==> ~(?(x:num).
                             (n:num) = (p:num) EXP (l:num) * (x:num)))
              ==> (P:num->bool) (n:num) [58]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "k:num"; parse_term "m:num"]),3,7,6,9,10;
          (?(k:num).
               (num_divides:num->num->bool) ((p:num) EXP (k:num))
               (n:num) /\
               (!(l:num).
                    (k:num) < (l:num)
                    ==> ~(num_divides:num->num->bool)
                         ((p:num) EXP (l:num))
                         (n:num)))
          ==> (P:num->bool) (n:num) [59]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [divides; LEFT_IMP_EXISTS_THM; LEFT_AND_EXISTS_THM]),3,7,6,9,58;
          (~((n:num) = 0) /\ 2 <= (p:num)
           ==> (?(k:num).
                    (num_divides:num->num->bool) ((p:num) EXP (k:num))
                    (n:num) /\
                    (!(l:num).
                         (k:num) < (l:num)
                         ==> ~(num_divides:num->num->bool)
                              ((p:num) EXP (l:num))
                              (n:num))))
          ==> (P:num->bool) (n:num) [60]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [PRIME_GE_2; ARITH_RULE (parse_term "1 < n ==> ~(n = 0)")]),3,7,6,9,59;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC (SPECL [parse_term "n:num"; parse_term "p:num"] FACTORIZATION_INDEX)),3,7,6,9,60;
        ~((n:num) = 1) ==> (P:num->bool) (n:num) [61]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) (X_CHOOSE_TAC (parse_term "p:num")) (MATCH_MP PRIME_FACTOR))),3,7,6,8;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM
  ((o) MP_TAC (MATCH_MP (ARITH_RULE (parse_term "1 < n ==> ~(n = 1)"))))),3,7,6,61;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),3,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC num_WF),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz}));;

let INDUCT_COPRIME_STRONG = Miz3_inline.prove
 (`!P. (!a b. 1 < a /\ 1 < b /\ coprime(a,b) /\ P a /\ P b ==> P(a * b)) /\
       (!p k. prime p /\ ~(k = 0) ==> P(p EXP k))
       ==> !n. 1 < n ==> P n`,
  ("@binding:Library/prime.ml:2334:4:INDUCT_COPRIME_STRONG:0", {miz|!(P:num->bool).
    (!(a:num) (b:num).
         1 < (a:num) /\
         1 < (b:num) /\
         (num_coprime:num#num->bool) ((a:num),(b:num)) /\
         (P:num->bool) (a:num) /\
         (P:num->bool) (b:num)
         ==> (P:num->bool) ((a:num) * (b:num))) /\
    (!(p:num) (k:num).
         (prime:num->bool) (p:num) /\ ~((k:num) = 0)
         ==> (P:num->bool) ((p:num) EXP (k:num)))
    ==> (!(n:num). 1 < (n:num) ==> (P:num->bool) (n:num)) [1]
proof
  let P be num->bool;
  (!(p:num) (k:num).
       (prime:num->bool) (p:num) /\ ~((k:num) = 0)
       ==> (P:num->bool) ((p:num) EXP (k:num)))
  ==> (!(a:num) (b:num).
           1 < (a:num) /\
           1 < (b:num) /\
           (num_coprime:num#num->bool) ((a:num),(b:num)) /\
           (P:num->bool) (a:num) /\
           (P:num->bool) (b:num)
           ==> (P:num->bool) ((a:num) * (b:num)))
  ==> (!(n:num). 1 < (n:num) ==> (P:num->bool) (n:num)) [2]
  proof
    assume !(p:num) (k:num).
               (prime:num->bool) (p:num) /\ ~((k:num) = 0)
               ==> (P:num->bool) ((p:num) EXP (k:num)) [3];
    assume !(a:num) (b:num).
               1 < (a:num) /\
               1 < (b:num) /\
               (num_coprime:num#num->bool) ((a:num),(b:num)) /\
               (P:num->bool) (a:num) /\
               (P:num->bool) (b:num)
               ==> (P:num->bool) ((a:num) * (b:num)) [4];
    !(a:num) (b:num).
        1 < (a:num) /\
        1 < (b:num) /\
        (num_coprime:num#num->bool) ((a:num),(b:num)) /\
        (1 < (a:num) ==> (P:num->bool) (a:num)) /\
        (1 < (b:num) ==> (P:num->bool) (b:num))
        ==> 1 < (a:num) * (b:num)
        ==> (P:num->bool) ((a:num) * (b:num)) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),4,3;
    !(p:num) (k:num).
        (prime:num->bool) (p:num)
        ==> 1 < (p:num) EXP (k:num)
        ==> (P:num->bool) ((p:num) EXP (k:num)) [6]
    proof
      let p k be num;
      (k:num) = 0
      ==> (prime:num->bool) (p:num)
      ==> 1 < (p:num) EXP (k:num)
      ==> (P:num->bool) ((p:num) EXP (k:num)) [7]
      proof
        assume (k:num) = 0 [8];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [LT_REFL; EXP]),4,3,8;
      ~((k:num) = 0)
      ==> (prime:num->bool) (p:num)
      ==> 1 < (p:num) EXP (k:num)
      ==> (P:num->bool) ((p:num) EXP (k:num)) [9]
      proof
        assume ~((k:num) = 0) [10];
        (prime:num->bool) (p:num)
        ==> 1 < (p:num) EXP (k:num)
        ==> (P:num->bool) ((p:num) EXP (k:num)) [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),4,3,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [LT_REFL; EXP]),4,3,10,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "k = 0")),4,3,7,9;
    (!(a:num) (b:num).
         1 < (a:num) /\
         1 < (b:num) /\
         (num_coprime:num#num->bool) ((a:num),(b:num)) /\
         (1 < (a:num) ==> (P:num->bool) (a:num)) /\
         (1 < (b:num) ==> (P:num->bool) (b:num))
         ==> 1 < (a:num) * (b:num)
         ==> (P:num->bool) ((a:num) * (b:num))) /\
    (!(p:num) (k:num).
         (prime:num->bool) (p:num)
         ==> 1 < (p:num) EXP (k:num)
         ==> (P:num->bool) ((p:num) EXP (k:num))) [12]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,5,6;
    !(n:num). 1 < (n:num) ==> 1 < (n:num) ==> (P:num->bool) (n:num) [13]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC INDUCT_COPRIME),4,3,12;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "a ==> b <=> a ==> a ==> b")]),4,3,13;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

let INDUCT_COPRIME_ALT = Miz3_inline.prove
 (`!P. P 0 /\
       (!a b. 1 < a /\ 1 < b /\ coprime(a,b) /\ P a /\ P b ==> P(a * b)) /\
       (!p k. prime p ==> P(p EXP k))
       ==> !n. P n`,
  ("@binding:Library/prime.ml:2345:4:INDUCT_COPRIME_ALT:0", {miz|!(P:num->bool).
    (P:num->bool) 0 /\
    (!(a:num) (b:num).
         1 < (a:num) /\
         1 < (b:num) /\
         (num_coprime:num#num->bool) ((a:num),(b:num)) /\
         (P:num->bool) (a:num) /\
         (P:num->bool) (b:num)
         ==> (P:num->bool) ((a:num) * (b:num))) /\
    (!(p:num) (k:num).
         (prime:num->bool) (p:num)
         ==> (P:num->bool) ((p:num) EXP (k:num)))
    ==> (!(n:num). (P:num->bool) (n:num)) [1]
proof
  let P be num->bool;
  (!(p:num) (k:num).
       (prime:num->bool) (p:num)
       ==> (P:num->bool) ((p:num) EXP (k:num)))
  ==> (!(a:num) (b:num).
           1 < (a:num) /\
           1 < (b:num) /\
           (num_coprime:num#num->bool) ((a:num),(b:num)) /\
           (P:num->bool) (a:num) /\
           (P:num->bool) (b:num)
           ==> (P:num->bool) ((a:num) * (b:num)))
  ==> (P:num->bool) 0
  ==> (!(n:num). (P:num->bool) (n:num)) [2]
  proof
    assume !(p:num) (k:num).
               (prime:num->bool) (p:num)
               ==> (P:num->bool) ((p:num) EXP (k:num)) [3];
    assume !(a:num) (b:num).
               1 < (a:num) /\
               1 < (b:num) /\
               (num_coprime:num#num->bool) ((a:num),(b:num)) /\
               (P:num->bool) (a:num) /\
               (P:num->bool) (b:num)
               ==> (P:num->bool) ((a:num) * (b:num)) [4];
    assume (P:num->bool) 0 [5];
    (!(a:num) (b:num).
         1 < (a:num) /\
         1 < (b:num) /\
         (num_coprime:num#num->bool) ((a:num),(b:num)) /\
         (P:num->bool) (a:num) /\
         (P:num->bool) (b:num)
         ==> (P:num->bool) ((a:num) * (b:num))) /\
    (!(p:num) (k:num).
         (prime:num->bool) (p:num)
         ==> (P:num->bool) ((p:num) EXP (k:num))) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),5,4,3;
    !(n:num). 1 < (n:num) ==> (P:num->bool) (n:num) [7]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC INDUCT_COPRIME),5,4,3,6;
    !(n:num). (n:num) = 0 ==> (P:num->bool) (n:num) [8]
    proof
      let n be num;
      assume (n:num) = 0 [9];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [PRIME_2; EXP]),5,4,3,9;
    !(n:num). (n:num) = 1 ==> (P:num->bool) (n:num) [10]
    proof
      let n be num;
      assume (n:num) = 1 [11];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [PRIME_2; EXP]),5,4,3,11;
    !(n:num). (n:num) = 0 \/ (n:num) = 1 ==> (P:num->bool) (n:num) [12]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (REPEAT STRIP_TAC),5,4,3,8,10;
    !(n:num). ~(1 < (n:num)) ==> (P:num->bool) (n:num) [13]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "~(1 < n) <=> n = 0 \\/ n = 1")]),5,4,3,12;
    (!(n:num). 1 < (n:num) ==> (P:num->bool) (n:num)) /\
    (!(n:num). ~(1 < (n:num)) ==> (P:num->bool) (n:num)) [14]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),5,4,3,7,13;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (MESON []
     (parse_term "(!n. 1 < n ==> P n) /\\ (!n. ~(1 < n) ==> P n) ==> !n. P n"))),5,4,3,14;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A conversion for divisibility.                                            *)
(* ------------------------------------------------------------------------- *)

let DIVIDES_CONV =
  let pth_0 = SPEC `b:num` DIVIDES_ZERO
  and pth_1 = Miz3_inline.prove
   (`~(a = 0) ==> (a divides b <=> (b MOD a = 0))`,
    ("@binding:Library/prime.ml:2363:14:__miz3_local_98403:0", {miz|parameter b a be num;
~((a:num) = 0)
==> (num_divides:num->num->bool) (a:num) (b:num) =
    (b:num) MOD (a:num) =
    0 [1] by REWRITE_TAC [DIVIDES_MOD];
|miz}))
  and a_tm = `a:num` and b_tm = `b:num` and zero_tm = `0`
  and dest_divides = dest_binop `(divides)` in
  fun tm ->
     let a,b = dest_divides tm in
     if a = zero_tm then
       CONV_RULE (RAND_CONV NUM_EQ_CONV) (INST [b,b_tm] pth_0)
     else
       let th1 = INST [a,a_tm; b,b_tm] pth_1 in
       let th2 = MP th1 (EQF_ELIM(NUM_EQ_CONV(rand(lhand(concl th1))))) in
       CONV_RULE (RAND_CONV (LAND_CONV NUM_MOD_CONV THENC NUM_EQ_CONV)) th2;;

(* ------------------------------------------------------------------------- *)
(* A conversion for coprimality.                                             *)
(* ------------------------------------------------------------------------- *)

let COPRIME_CONV =
  let pth_yes_l = Miz3_inline.prove
   (`(m * x = n * y + 1) ==> (coprime(m,n) <=> T)`,
    ("@binding:Library/prime.ml:2382:18:__miz3_local_99220:0", {miz|parameter x y m n be num;
(m:num) * (x:num) = (n:num) * (y:num) + 1
==> (num_coprime:num#num->bool) ((m:num),(n:num)) = (T:bool) [1] by MESON_TAC [coprime; DIVIDES_RMUL; DIVIDES_ADD_REVR; DIVIDES_ONE];
|miz}))
  and pth_yes_r = Miz3_inline.prove
   (`(m * x = n * y + 1) ==> (coprime(n,m) <=> T)`,
    ("@binding:Library/prime.ml:2385:18:__miz3_local_99365:0", {miz|parameter x y n m be num;
(m:num) * (x:num) = (n:num) * (y:num) + 1
==> (num_coprime:num#num->bool) ((n:num),(m:num)) = (T:bool) [1] by MESON_TAC [coprime; DIVIDES_RMUL; DIVIDES_ADD_REVR; DIVIDES_ONE];
|miz}))
  and pth_no = Miz3_inline.prove
   (`(m = x * d) /\ (n = y * d) /\ ~(d = 1) ==> (coprime(m,n) <=> F)`,
    ("@binding:Library/prime.ml:2388:15:__miz3_local_99507:0", {miz|parameter x y d m n be num;
(m:num) = (x:num) * (d:num) /\
(n:num) = (y:num) * (d:num) /\
~((d:num) = 1)
==> (num_coprime:num#num->bool) ((m:num),(n:num)) = (F:bool) [1]
proof
  (m:num) = (x:num) * (d:num) /\
  (n:num) = (y:num) * (d:num) /\
  ~((d:num) = 1)
  ==> ~(!(d:num).
            (?(x:num). (m:num) = (d:num) * (x:num)) /\
            (?(x:num). (n:num) = (d:num) * (x:num))
            ==> (d:num) = 1) [2] by MESON_TAC [MULT_AC];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [coprime; divides]),2;
|miz}))
  and pth_oo = Miz3_inline.prove
   (`coprime(0,0) <=> F`,
    ("@binding:Library/prime.ml:2391:15:__miz3_local_99658:0", {miz|(num_coprime:num#num->bool) (0,0) = (F:bool) [1] by MESON_TAC [coprime; DIVIDES_REFL; NUM_REDUCE_CONV (parse_term "1 = 0")];
|miz}))
  and m_tm = `m:num` and n_tm = `n:num`
  and x_tm = `x:num` and y_tm = `y:num`
  and d_tm = `d:num` and coprime_tm = `coprime` in
  let rec bezout (m,n) =
    if m =/ num 0 then (num 0,num 1) else if n =/ num 0 then (num 1,num 0)
    else if m <=/ n then
      let q = quo_num n m and r = mod_num n m in
      let (x,y) = bezout(m,r) in
      (x -/ q */ y,y)
    else let (x,y) = bezout(n,m) in (y,x) in
  fun tm ->
   let pop,ptm = dest_comb tm in
   if pop <> coprime_tm then failwith "COPRIME_CONV" else
   let l,r = dest_pair ptm in
   let m = dest_numeral l and n = dest_numeral r in
   if m =/ num 0 && n =/ num 0 then pth_oo else
   let (x,y) = bezout(m,n) in
   let d = x */ m +/ y */ n in
   let th =
     if d =/ num 1 then
       if x >/ num 0 then
          INST [l,m_tm; r,n_tm; mk_numeral x,x_tm;
                mk_numeral(minus_num y),y_tm] pth_yes_l
       else
          INST [r,m_tm; l,n_tm; mk_numeral(minus_num x),y_tm;
                mk_numeral y,x_tm] pth_yes_r
     else
         INST [l,m_tm; r,n_tm; mk_numeral d,d_tm;
              mk_numeral(m // d),x_tm; mk_numeral(n // d),y_tm] pth_no in
    MP th (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th))));;

(* ------------------------------------------------------------------------- *)
(* More general (slightly less efficiently coded) GCD_CONV, and LCM_CONV.    *)
(* ------------------------------------------------------------------------- *)

let GCD_CONV =
  let pth0 = Miz3_inline.prove(`gcd(0,0) = 0`,("@binding:Library/prime.ml:2430:13:__miz3_local_101201:0", {miz|(num_gcd:num#num->num) (0,0) = 0 [1] by REWRITE_TAC [GCD_0];
|miz})) in
  let pth1 = Miz3_inline.prove
   (`!m n x y d m' n'.
      (m * x = n * y + d) /\ (m = m' * d) /\ (n = n' * d) ==> (gcd(m,n) = d)`,
    ("@binding:Library/prime.ml:2431:13:__miz3_local_101258:0", {miz|!(m:num) (n:num) (x:num) (y:num) (d:num) (m':num) (n':num).
    (m:num) * (x:num) = (n:num) * (y:num) + (d:num) /\
    (m:num) = (m':num) * (d:num) /\
    (n:num) = (n':num) * (d:num)
    ==> (num_gcd:num#num->num) ((m:num),(n:num)) = (d:num) [1]
proof
  !(x:num) (y:num) (m':num) (n':num) (m:num) (n:num) (d:num).
      (m:num) * (x:num) = (n:num) * (y:num) + (d:num) /\
      (m:num) = (m':num) * (d:num) /\
      (n:num) = (n':num) * (d:num)
      ==> (num_gcd:num#num->num) ((m:num),(n:num)) = (d:num) [2]
  proof
    let x y m' n' m n d be num;
    (n:num) = (n':num) * (d:num)
    ==> (m:num) = (m':num) * (d:num)
    ==> (m:num) * (x:num) = (n:num) * (y:num) + (d:num)
    ==> (num_gcd:num#num->num) ((m:num),(n:num)) = (d:num) [3]
    proof
      assume (n:num) = (n':num) * (d:num) [4];
      assume (m:num) = (m':num) * (d:num) [5];
      ((m':num) * (d:num)) * (x:num) =
      ((n':num) * (d:num)) * (y:num) + (d:num)
      ==> ((num_divides:num->num->bool) (d:num) ((m':num) * (d:num)) /\
           (num_divides:num->num->bool) (d:num) ((n':num) * (d:num))) /\
          (!(e:num).
               (num_divides:num->num->bool) (e:num)
               ((m':num) * (d:num)) /\
               (num_divides:num->num->bool) (e:num)
               ((n':num) * (d:num))
               ==> (num_divides:num->num->bool) (e:num) (d:num)) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [DIVIDES_LMUL; DIVIDES_RMUL; DIVIDES_ADD_REVR; DIVIDES_REFL]),5,4;
      (m:num) * (x:num) = (n:num) * (y:num) + (d:num)
      ==> (d:num) = (num_gcd:num#num->num) ((m:num),(n:num)) [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [GSYM GCD_UNIQUE]),5,4,6;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC (RAND_CONV SYM_CONV)),5,4,7;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz})) in
  let pth2 = Miz3_inline.prove
   (`!m n x y d m' n'.
       (n * y = m * x + d) /\ (m = m' * d) /\ (n = n' * d) ==> (gcd(m,n) = d)`,
    ("@binding:Library/prime.ml:2439:13:__miz3_local_101640:0", {miz|!(m:num) (n:num) (x:num) (y:num) (d:num) (m':num) (n':num).
    (n:num) * (y:num) = (m:num) * (x:num) + (d:num) /\
    (m:num) = (m':num) * (d:num) /\
    (n:num) = (n':num) * (d:num)
    ==> (num_gcd:num#num->num) ((m:num),(n:num)) = (d:num) [1] by exec_tactic "let pth1 =\n  Miz3_import_facts.get\n    \"@binding:Library/prime.ml:2431:13:__miz3_local_101258:0\" in\nMESON_TAC [pth1; GCD_SYM]";
|miz})) in
  let gcd_tm = `gcd` in
  let rec bezout (m,n) =
    if m =/ num 0 then (num 0,num 1) else if n =/ num 0 then (num 1,num 0)
    else if m <=/ n then
      let q = quo_num n m and r = mod_num n m in
      let (x,y) = bezout(m,r) in
      (x -/ q */ y,y)
    else let (x,y) = bezout(n,m) in (y,x) in
  fun tm -> let gt,lr = dest_comb tm in
            if gt <> gcd_tm then failwith "GCD_CONV" else
            let mtm,ntm = dest_pair lr in
            let m = dest_numeral mtm and n = dest_numeral ntm in
            if m =/ num 0 && n =/ num 0 then pth0 else
            let x0,y0 = bezout(m,n) in
            let x = abs_num x0 and y = abs_num y0 in
            let xtm = mk_numeral x and ytm = mk_numeral y in
            let d = abs_num(x */ m -/ y */ n) in
            let dtm = mk_numeral d in
            let m' = m // d and n' = n // d in
            let mtm' = mk_numeral m' and ntm' = mk_numeral n' in
            let th = SPECL [mtm;ntm;xtm;ytm;dtm;mtm';ntm']
             (if m */ x =/ n */ y +/ d then pth1 else pth2) in
            MP th (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th))));;

let LCM_CONV =
  GEN_REWRITE_CONV I [lcm] THENC
  RATOR_CONV(LAND_CONV(LAND_CONV NUM_MULT_CONV THENC NUM_EQ_CONV)) THENC
  (GEN_REWRITE_CONV I [CONJUNCT1(SPEC_ALL COND_CLAUSES)] ORELSEC
   (GEN_REWRITE_CONV I [CONJUNCT2(SPEC_ALL COND_CLAUSES)] THENC
    COMB2_CONV (RAND_CONV NUM_MULT_CONV) GCD_CONV THENC NUM_DIV_CONV));;

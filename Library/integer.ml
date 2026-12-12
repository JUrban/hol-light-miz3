(* ========================================================================= *)
(* Basic divisibility notions over the integers.                             *)
(*                                                                           *)
(* This is similar to stuff in Library/prime.ml etc. for natural numbers.    *)
(* ========================================================================= *)

prioritize_int();;

(* ------------------------------------------------------------------------- *)
(* Basic properties of divisibility.                                         *)
(* ------------------------------------------------------------------------- *)

let INT_DIVIDES_REFL = (Miz3_inline.theorem "@binding:Library/integer.ml:13:4:INT_DIVIDES_REFL:0" {miz|forall d. d divides d by INTEGER_RULE;
|miz});;

let INT_DIVIDES_TRANS = (Miz3_inline.theorem "@binding:Library/integer.ml:16:4:INT_DIVIDES_TRANS:0" {miz|forall x y z. x divides y /\ y divides z ==> x divides z by INTEGER_RULE;
|miz});;

let INT_DIVIDES_ADD = (Miz3_inline.theorem "@binding:Library/integer.ml:19:4:INT_DIVIDES_ADD:0" {miz|forall d a b. d divides a /\ d divides b ==> d divides a + b by INTEGER_RULE;
|miz});;

let INT_DIVIDES_SUB = (Miz3_inline.theorem "@binding:Library/integer.ml:22:4:INT_DIVIDES_SUB:0" {miz|forall d a b. d divides a /\ d divides b ==> d divides a - b by INTEGER_RULE;
|miz});;

let INT_DIVIDES_0 = (Miz3_inline.theorem "@binding:Library/integer.ml:25:4:INT_DIVIDES_0:0" {miz|forall d. d divides &0 by INTEGER_RULE;
|miz});;

let INT_DIVIDES_ZERO = (Miz3_inline.theorem "@binding:Library/integer.ml:28:4:INT_DIVIDES_ZERO:0" {miz|forall x. &0 divides x <=> x = &0 by INTEGER_RULE;
|miz});;

let INT_DIVIDES_LNEG = (Miz3_inline.theorem "@binding:Library/integer.ml:31:4:INT_DIVIDES_LNEG:0" {miz|forall d x. --d divides x <=> d divides x by INTEGER_RULE;
|miz});;

let INT_DIVIDES_RNEG = (Miz3_inline.theorem "@binding:Library/integer.ml:34:4:INT_DIVIDES_RNEG:0" {miz|forall d x. d divides --x <=> d divides x by INTEGER_RULE;
|miz});;

let INT_DIVIDES_RMUL = (Miz3_inline.theorem "@binding:Library/integer.ml:37:4:INT_DIVIDES_RMUL:0" {miz|forall d x y. d divides x ==> d divides x * y by INTEGER_RULE;
|miz});;

let INT_DIVIDES_LMUL = (Miz3_inline.theorem "@binding:Library/integer.ml:40:4:INT_DIVIDES_LMUL:0" {miz|forall d x y. d divides y ==> d divides x * y by INTEGER_RULE;
|miz});;

let INT_DIVIDES_1 = (Miz3_inline.theorem "@binding:Library/integer.ml:43:4:INT_DIVIDES_1:0" {miz|forall x. &1 divides x by INTEGER_RULE;
|miz});;

let INT_DIVIDES_ADD_REVR = (Miz3_inline.theorem "@binding:Library/integer.ml:46:4:INT_DIVIDES_ADD_REVR:0" {miz|forall d a b. d divides a /\ d divides a + b ==> d divides b by INTEGER_RULE;
|miz});;

let INT_DIVIDES_ADD_REVL = (Miz3_inline.theorem "@binding:Library/integer.ml:49:4:INT_DIVIDES_ADD_REVL:0" {miz|forall d a b. d divides b /\ d divides a + b ==> d divides a by INTEGER_RULE;
|miz});;

let INT_DIVIDES_MUL_L = (Miz3_inline.theorem "@binding:Library/integer.ml:52:4:INT_DIVIDES_MUL_L:0" {miz|forall a b c. a divides b ==> c * a divides c * b by INTEGER_RULE;
|miz});;

let INT_DIVIDES_MUL_R = (Miz3_inline.theorem "@binding:Library/integer.ml:55:4:INT_DIVIDES_MUL_R:0" {miz|forall a b c. a divides b ==> a * c divides b * c by INTEGER_RULE;
|miz});;

let INT_DIVIDES_LMUL2 = (Miz3_inline.theorem "@binding:Library/integer.ml:58:4:INT_DIVIDES_LMUL2:0" {miz|forall d a x. x * d divides a ==> d divides a by INTEGER_RULE;
|miz});;

let INT_DIVIDES_RMUL2 = (Miz3_inline.theorem "@binding:Library/integer.ml:61:4:INT_DIVIDES_RMUL2:0" {miz|forall d a x. d * x divides a ==> d divides a by INTEGER_RULE;
|miz});;

let INT_DIVIDES_CMUL2 = (Miz3_inline.theorem "@binding:Library/integer.ml:64:4:INT_DIVIDES_CMUL2:0" {miz|forall a b c. c * a divides c * b /\ ~(c = &0) ==> a divides b by INTEGER_RULE;
|miz});;

let INT_DIVIDES_LMUL2_EQ = (Miz3_inline.theorem "@binding:Library/integer.ml:67:4:INT_DIVIDES_LMUL2_EQ:0" {miz|forall a b c. ~(c = &0) ==> (c * a divides c * b <=> a divides b) by INTEGER_RULE;
|miz});;

let INT_DIVIDES_RMUL2_EQ = (Miz3_inline.theorem "@binding:Library/integer.ml:70:4:INT_DIVIDES_RMUL2_EQ:0" {miz|forall a b c. ~(c = &0) ==> (a * c divides b * c <=> a divides b) by INTEGER_RULE;
|miz});;

let INT_DIVIDES_MUL2 = (Miz3_inline.theorem "@binding:Library/integer.ml:73:4:INT_DIVIDES_MUL2:0" {miz|forall a b c d. a divides b /\ c divides d ==> a * c divides b * d by INTEGER_RULE;
|miz});;

let INT_DIVIDES_POW = Miz3_inline.prove
 (`!x y n. x divides y ==> (x pow n) divides (y pow n)`,
  ("@binding:Library/integer.ml:76:4:INT_DIVIDES_POW:0", {miz|forall x y n. x divides y ==> x pow n divides y pow n by (REWRITE_TAC [int_divides] THEN MESON_TAC [INT_POW_MUL]);
|miz}));;

let INT_DIVIDES_POW2 = Miz3_inline.prove
 (`!n x y. ~(n = 0) /\ (x pow n) divides y ==> x divides y`,
  ("@binding:Library/integer.ml:80:4:INT_DIVIDES_POW2:0", {miz|forall n x y. ~(n = 0) /\ x pow n divides y ==> x divides y
proof
  forall x y. ~(0 = 0) /\ x pow 0 divides y ==> x divides y [base] by REWRITE_TAC [NOT_SUC; INT_POW];
  now [step]
    let n be num;
    assume forall x y. ~(n = 0) /\ x pow n divides y ==> x divides y [hyp];
    thus forall x y. ~(SUC n = 0) /\ x pow SUC n divides y ==> x divides y by (REWRITE_TAC [NOT_SUC; INT_POW] THEN INTEGER_TAC), hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let INT_DIVIDES_RPOW = Miz3_inline.prove
 (`!x y n. x divides y /\ ~(n = 0) ==> x divides (y pow n)`,
  ("@binding:Library/integer.ml:84:4:INT_DIVIDES_RPOW:0", {miz|forall x y n. x divides y /\ ~(n = 0) ==> x divides y pow n
proof
  let x be int;
  let y be int;
  x divides y /\ ~(0 = 0) ==> x divides y pow 0 [base] by SIMP_TAC [INT_DIVIDES_RMUL; INT_POW];
  now [step]
    let n be num;
    thus x divides y /\ ~(SUC n = 0) ==> x divides y pow SUC n by SIMP_TAC [INT_DIVIDES_RMUL; INT_POW];
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let INT_DIVIDES_RPOW_SUC = Miz3_inline.prove
 (`!x y n. x divides y ==> x divides (y pow (SUC n))`,
  ("@binding:Library/integer.ml:89:4:INT_DIVIDES_RPOW_SUC:0", {miz|forall x y n. x divides y ==> x divides y pow SUC n by SIMP_TAC [INT_DIVIDES_RPOW; NOT_SUC];
|miz}));;

let INT_DIVIDES_POW_LE_IMP = Miz3_inline.prove
 (`!(p:int) m n. m <= n ==> p pow m divides p pow n`,
  ("@binding:Library/integer.ml:93:4:INT_DIVIDES_POW_LE_IMP:0", {miz|forall p m n. m <= n ==> p pow m divides p pow n by (SIMP_TAC [LE_EXISTS; INT_POW_ADD; LEFT_IMP_EXISTS_THM] THEN CONV_TAC INTEGER_RULE);
|miz}));;

let INT_DIVIDES_ANTISYM_DIVISORS = Miz3_inline.prove
 (`!a b:int. a divides b /\ b divides a <=> !d. d divides a <=> d divides b`,
  ("@binding:Library/integer.ml:98:4:INT_DIVIDES_ANTISYM_DIVISORS:0", {miz|!a b. (a divides b /\ b divides a <=> (forall d. d divides a <=> d divides b)) by MESON_TAC [INT_DIVIDES_REFL; INT_DIVIDES_TRANS];
|miz}));;

let INT_DIVIDES_ANTISYM_MULTIPLES = Miz3_inline.prove
 (`!a b. a divides b /\ b divides a <=> !d. a divides d <=> b divides d`,
  ("@binding:Library/integer.ml:102:4:INT_DIVIDES_ANTISYM_MULTIPLES:0", {miz|!a b. (a divides b /\ b divides a <=> (forall d. a divides d <=> b divides d)) by MESON_TAC [INT_DIVIDES_REFL; INT_DIVIDES_TRANS];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now carefully distinguish signs.                                          *)
(* ------------------------------------------------------------------------- *)

let INT_DIVIDES_ONE_POS = Miz3_inline.prove
 (`!x. &0 <= x ==> (x divides &1 <=> x = &1)`,
  ("@binding:Library/integer.ml:110:4:INT_DIVIDES_ONE_POS:0", {miz|forall x. &0 <= x ==> (x divides &1 <=> x = &1)
proof
  let x be int;
  assume &0 <= x [hyp];
  x divides &1 ==> x = &1 [forward]
  proof
    now [sufficient2]
      let x' be int;
      thus abs (x * x') = abs (&1) ==> x = &1 by (SIMP_TAC [INT_ABS_NUM; INT_ABS_MUL_1] THEN ASM_SIMP_TAC [INT_ABS]), hyp;
    end;
    (exists x'. &1 = x * x') ==> x = &1 [sufficient] by DISCH_THEN (CHOOSE_THEN ((o) ((o) MP_TAC (AP_TERM `abs`)) SYM)), hyp, sufficient2;
  qed by REWRITE_TAC [int_divides], sufficient;
  x = &1 ==> x divides &1 [backward] by INTEGER_TAC, hyp;
qed by EQ_TAC, forward, backward;
|miz}));;

let INT_DIVIDES_ONE_ABS = Miz3_inline.prove
 (`!d. d divides &1 <=> abs(d) = &1`,
  ("@binding:Library/integer.ml:117:4:INT_DIVIDES_ONE_ABS:0", {miz|forall d. d divides &1 <=> abs d = &1 by MESON_TAC [INT_DIVIDES_LABS; INT_DIVIDES_ONE_POS; INT_ABS_POS];
|miz}));;

let INT_DIVIDES_ONE = Miz3_inline.prove
 (`!d. d divides &1 <=> d = &1 \/ d = -- &1`,
  ("@binding:Library/integer.ml:121:4:INT_DIVIDES_ONE:0", {miz|forall d. d divides &1 <=> d = &1 \/ d = -- &1 by (REWRITE_TAC [INT_DIVIDES_ONE_ABS] THEN INT_ARITH_TAC);
|miz}));;

let INT_DIVIDES_ANTISYM_ASSOCIATED = Miz3_inline.prove
 (`!x y. x divides y /\ y divides x <=> ?u. u divides &1 /\ x = y * u`,
  ("@binding:Library/integer.ml:125:4:INT_DIVIDES_ANTISYM_ASSOCIATED:0", {miz|!x y.
    (int_divides x y /\ int_divides y x) =
    (?u. int_divides u (int_of_num 1) /\ x = int_mul y u) [1]
proof
  let x y be int;
  x = (int_of_num 0)
  ==> int_divides x y /\ int_divides y x
  ==> (?u. int_divides u (int_of_num 1) /\ x = int_mul y u) [2]
  proof
    assume x = (int_of_num 0) [3];
    y = (int_of_num 0) /\ int_divides y (int_of_num 0)
    ==> (?u. int_divides u (int_of_num 1)) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC
  [int_divides;
  INT_DIVIDES_REFL;
  INTEGER_RULE
    (parse_term "y = x * d /\\ x = y * e /\\ ~(y = &0) ==> d divides &1")]),3;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [INT_DIVIDES_ZERO; INT_MUL_LZERO]),3,4;
  ~(x = (int_of_num 0))
  ==> int_divides x y /\ int_divides y x
  ==> (?u. int_divides u (int_of_num 1) /\ x = int_mul y u) [5]
  proof
    assume ~(x = (int_of_num 0)) [6];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC
  [int_divides;
  INT_DIVIDES_REFL;
  INTEGER_RULE
    (parse_term "y = x * d /\\ x = y * e /\\ ~(y = &0) ==> d divides &1")]),6;
  int_divides x y /\ int_divides y x
  ==> (?u. int_divides u (int_of_num 1) /\ x = int_mul y u) [7]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "x = &0")),2,5;
  (?u. int_divides u (int_of_num 1) /\ x = int_mul y u)
  ==> int_divides x y /\ int_divides y x [8] from INTEGER_TAC;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),7,8;
|miz}));;

let INT_DIVIDES_ANTISYM = Miz3_inline.prove
 (`!x y. x divides y /\ y divides x <=> x = y \/ x = --y`,
  ("@binding:Library/integer.ml:132:4:INT_DIVIDES_ANTISYM:0", {miz|forall x y. x divides y /\ y divides x <=> x = y \/ x = --y
proof
  forall x y.
      (exists u. (u = &1 \/ u = -- &1) /\ x = y * u) <=> x = y \/ x = --y [sufficient] by (REWRITE_TAC [RIGHT_OR_DISTRIB; EXISTS_OR_THM; UNWIND_THM2] THEN INT_ARITH_TAC);
qed by REWRITE_TAC [INT_DIVIDES_ANTISYM_ASSOCIATED; INT_DIVIDES_ONE], sufficient;
|miz}));;

let INT_DIVIDES_ANTISYM_ABS = Miz3_inline.prove
 (`!x y. x divides y /\ y divides x <=> abs(x) = abs(y)`,
  ("@binding:Library/integer.ml:138:4:INT_DIVIDES_ANTISYM_ABS:0", {miz|forall x y. x divides y /\ y divides x <=> abs x = abs y by (REWRITE_TAC [INT_DIVIDES_ANTISYM] THEN INT_ARITH_TAC);
|miz}));;

let INT_DIVIDES_ANTISYM_POS = Miz3_inline.prove
 (`!x y. &0 <= x /\ &0 <= y ==> (x divides y /\ y divides x <=> x = y)`,
  ("@binding:Library/integer.ml:142:4:INT_DIVIDES_ANTISYM_POS:0", {miz|forall x y.
    &0 <= x /\ &0 <= y ==> (x divides y /\ y divides x <=> x = y) by (REWRITE_TAC [INT_DIVIDES_ANTISYM_ABS] THEN INT_ARITH_TAC);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Lemmas about GCDs.                                                        *)
(* ------------------------------------------------------------------------- *)

let INT_GCD_POS = Miz3_inline.prove
 (`!a b. &0 <= gcd(a,b)`,
  ("@binding:Library/integer.ml:150:4:INT_GCD_POS:0", {miz|forall a b. &0 <= gcd (a,b) by REWRITE_TAC [int_gcd];
|miz}));;

let INT_ABS_GCD = Miz3_inline.prove
 (`!a b. abs(gcd(a,b)) = gcd(a,b)`,
  ("@binding:Library/integer.ml:154:4:INT_ABS_GCD:0", {miz|forall a b. abs (gcd (a,b)) = gcd (a,b) by REWRITE_TAC [INT_ABS; INT_GCD_POS];
|miz}));;

let INT_GCD_DIVIDES = Miz3_inline.prove
 (`!a b. gcd(a,b) divides a /\ gcd(a,b) divides b`,
  ("@binding:Library/integer.ml:158:4:INT_GCD_DIVIDES:0", {miz|forall a b. gcd (a,b) divides a /\ gcd (a,b) divides b by INTEGER_TAC;
|miz}));;

let INT_COPRIME_GCD = Miz3_inline.prove
 (`!a b. coprime(a,b) <=> gcd(a,b) = &1`,
  ("@binding:Library/integer.ml:162:4:INT_COPRIME_GCD:0", {miz|forall a b. coprime (a,b) <=> gcd (a,b) = &1 by (SIMP_TAC [GSYM INT_DIVIDES_ONE_POS; INT_GCD_POS] THEN INTEGER_TAC);
|miz}));;

let INT_GCD_BEZOUT = Miz3_inline.prove
 (`!a b. ?x y. gcd(a,b) = a * x + b * y`,
  ("@binding:Library/integer.ml:166:4:INT_GCD_BEZOUT:0", {miz|forall a b. exists x y. gcd (a,b) = a * x + b * y by INTEGER_TAC;
|miz}));;

let INT_DIVIDES_GCD = Miz3_inline.prove
 (`!a b d. d divides gcd(a,b) <=> d divides a /\ d divides b`,
  ("@binding:Library/integer.ml:170:4:INT_DIVIDES_GCD:0", {miz|forall a b d. d divides gcd (a,b) <=> d divides a /\ d divides b by INTEGER_TAC;
|miz}));;

let INT_GCD = (Miz3_inline.theorem "@binding:Library/integer.ml:174:4:INT_GCD:0" {miz|!a b. ((gcd (a,b) divides a /\ gcd (a,b) divides b) /\
(forall e. e divides a /\ e divides b ==> e divides gcd (a,b))) by INTEGER_RULE;
|miz});;

let INT_GCD_UNIQUE = Miz3_inline.prove
 (`!a b d. gcd(a,b) = d <=> &0 <= d /\ d divides a /\ d divides b /\
                            !e. e divides a /\ e divides b ==> e divides d`,
  ("@binding:Library/integer.ml:178:4:INT_GCD_UNIQUE:0", {miz|!a b d. (gcd (a,b) = d <=>
&0 <= d /\
d divides a /\
d divides b /\
(forall e. e divides a /\ e divides b ==> e divides d))
proof
  let a b d be int;
  gcd (a,b) = d
  ==> &0 <= d /\
      d divides a /\
      d divides b /\
      (forall e. e divides a /\ e divides b ==> e divides d) [forward] by MESON_TAC [INT_GCD; INT_GCD_POS];
  &0 <= d /\
  d divides a /\
  d divides b /\
  (forall e. e divides a /\ e divides b ==> e divides d)
  ==> gcd (a,b) = d [backward]
  proof
    &0 <= d /\
    d divides a /\
    d divides b /\
    (forall e. e divides a /\ e divides b ==> e divides d)
    ==> gcd (a,b) divides d [sufficient]
    proof
      assume &0 <= d /\
      d divides a /\
      d divides b /\
      (forall e. e divides a /\ e divides b ==> e divides d) [hyp];
      &0 <= d [part] by MESON_TAC, hyp;
      d divides a [part2] by MESON_TAC, hyp;
      d divides b [part3] by MESON_TAC, hyp;
      forall e. e divides a /\ e divides b ==> e divides d [part4] by MESON_TAC, hyp;
      gcd (a,b) divides a /\ gcd (a,b) divides b [sufficient2] by INTEGER_TAC, part, part2, part3;
    qed by FIRST_X_ASSUM MATCH_MP_TAC, part, part2, part3, part4, sufficient2;
  qed by ASM_SIMP_TAC [INT_GCD_POS; GSYM INT_DIVIDES_ANTISYM_POS; INT_DIVIDES_GCD], sufficient;
qed by EQ_TAC, forward, backward;
|miz}));;

let INT_GCD_UNIQUE_ABS = Miz3_inline.prove
 (`!a b d. gcd(a,b) = abs(d) <=>
           d divides a /\ d divides b /\
           !e. e divides a /\ e divides b ==> e divides d`,
  ("@binding:Library/integer.ml:186:4:INT_GCD_UNIQUE_ABS:0", {miz|!a b d. (gcd (a,b) = abs d <=>
d divides a /\
d divides b /\
(forall e. e divides a /\ e divides b ==> e divides d)) by REWRITE_TAC [INT_GCD_UNIQUE; INT_ABS_POS; INT_DIVIDES_ABS];
|miz}));;

let INT_GCD_REFL = Miz3_inline.prove
 (`!a. gcd(a,a) = abs(a)`,
  ("@binding:Library/integer.ml:192:4:INT_GCD_REFL:0", {miz|forall a. gcd (a,a) = abs a by (REWRITE_TAC [INT_GCD_UNIQUE_ABS] THEN INTEGER_TAC);
|miz}));;

let INT_GCD_SYM = Miz3_inline.prove
 (`!a b. gcd(a,b) = gcd(b,a)`,
  ("@binding:Library/integer.ml:196:4:INT_GCD_SYM:0", {miz|forall a b. gcd (a,b) = gcd (b,a) by (SIMP_TAC [INT_GCD_POS; GSYM INT_DIVIDES_ANTISYM_POS] THEN INTEGER_TAC);
|miz}));;

let INT_GCD_ASSOC = Miz3_inline.prove
 (`!a b c. gcd(a,gcd(b,c)) = gcd(gcd(a,b),c)`,
  ("@binding:Library/integer.ml:200:4:INT_GCD_ASSOC:0", {miz|forall a b c. gcd (a,gcd (b,c)) = gcd (gcd (a,b),c) by (SIMP_TAC [INT_GCD_POS; GSYM INT_DIVIDES_ANTISYM_POS] THEN INTEGER_TAC);
|miz}));;

let INT_GCD_1 = Miz3_inline.prove
 (`!a. gcd(a,&1) = &1 /\ gcd(&1,a) = &1`,
  ("@binding:Library/integer.ml:204:4:INT_GCD_1:0", {miz|forall a. gcd (a,&1) = &1 /\ gcd (&1,a) = &1 by SIMP_TAC [INT_GCD_UNIQUE; INT_POS; INT_DIVIDES_1];
|miz}));;

let INT_GCD_0 = Miz3_inline.prove
 (`!a. gcd(a,&0) = abs(a) /\ gcd(&0,a) = abs(a)`,
  ("@binding:Library/integer.ml:208:4:INT_GCD_0:0", {miz|forall a. gcd (a,&0) = abs a /\ gcd (&0,a) = abs a by (SIMP_TAC [INT_GCD_UNIQUE_ABS] THEN INTEGER_TAC);
|miz}));;

let INT_GCD_EQ_0 = Miz3_inline.prove
 (`!a b. gcd(a,b) = &0 <=> a = &0 /\ b = &0`,
  ("@binding:Library/integer.ml:212:4:INT_GCD_EQ_0:0", {miz|forall a b. gcd (a,b) = &0 <=> a = &0 /\ b = &0 by INTEGER_TAC;
|miz}));;

let INT_GCD_ABS = Miz3_inline.prove
 (`!a b. gcd(abs(a),b) = gcd(a,b) /\ gcd(a,abs(b)) = gcd(a,b)`,
  ("@binding:Library/integer.ml:216:4:INT_GCD_ABS:0", {miz|forall a b. gcd (abs a,b) = gcd (a,b) /\ gcd (a,abs b) = gcd (a,b) by REWRITE_TAC [INT_GCD_UNIQUE; INT_DIVIDES_ABS; INT_GCD_POS; INT_GCD];
|miz}));;

let INT_GCD_MULTIPLE =
 (`!a b. gcd(a,a * b) = abs(a) /\ gcd(b,a * b) = abs(b)`,
  REWRITE_TAC[INT_GCD_UNIQUE_ABS] THEN INTEGER_TAC);;

let INT_GCD_ADD = Miz3_inline.prove
 (`(!a b. gcd(a + b,b) = gcd(a,b)) /\
   (!a b. gcd(b + a,b) = gcd(a,b)) /\
   (!a b. gcd(a,a + b) = gcd(a,b)) /\
   (!a b. gcd(a,b + a) = gcd(a,b))`,
  ("@binding:Library/integer.ml:224:4:INT_GCD_ADD:0", {miz|(forall a b. gcd (a + b,b) = gcd (a,b)) /\
(forall a b. gcd (b + a,b) = gcd (a,b)) /\
(forall a b. gcd (a,a + b) = gcd (a,b)) /\
(forall a b. gcd (a,b + a) = gcd (a,b)) by (SIMP_TAC [INT_GCD_UNIQUE; INT_GCD_POS] THEN INTEGER_TAC);
|miz}));;

let INT_GCD_SUB = Miz3_inline.prove
 (`(!a b. gcd(a - b,b) = gcd(a,b)) /\
   (!a b. gcd(b - a,b) = gcd(a,b)) /\
   (!a b. gcd(a,a - b) = gcd(a,b)) /\
   (!a b. gcd(a,b - a) = gcd(a,b))`,
  ("@binding:Library/integer.ml:231:4:INT_GCD_SUB:0", {miz|(forall a b. gcd (a - b,b) = gcd (a,b)) /\
(forall a b. gcd (b - a,b) = gcd (a,b)) /\
(forall a b. gcd (a,a - b) = gcd (a,b)) /\
(forall a b. gcd (a,b - a) = gcd (a,b)) by (SIMP_TAC [INT_GCD_UNIQUE; INT_GCD_POS] THEN INTEGER_TAC);
|miz}));;

let INT_DIVIDES_GCD_LEFT = Miz3_inline.prove
 (`!m n:int. m divides n <=> gcd(m,n) = abs m`,
  ("@binding:Library/integer.ml:238:4:INT_DIVIDES_GCD_LEFT:0", {miz|forall m n. m divides n <=> gcd (m,n) = abs m by SIMP_TAC [INT_GCD_UNIQUE; INT_ABS_POS; INT_DIVIDES_ABS; INT_DIVIDES_REFL];
|miz}));;

let INT_DIVIDES_GCD_RIGHT = Miz3_inline.prove
 (`!m n:int. n divides m <=> gcd(m,n) = abs n`,
  ("@binding:Library/integer.ml:243:4:INT_DIVIDES_GCD_RIGHT:0", {miz|forall m n. n divides m <=> gcd (m,n) = abs n by SIMP_TAC [INT_GCD_UNIQUE; INT_ABS_POS; INT_DIVIDES_ABS; INT_DIVIDES_REFL];
|miz}));;

let INT_GCD_EQ = Miz3_inline.prove
 (`!x y u v:int.
        (!d. d divides x /\ d divides y <=> d divides u /\ d divides v)
        ==> gcd(x,y) = gcd(u,v)`,
  ("@binding:Library/integer.ml:248:4:INT_GCD_EQ:0", {miz|!x y u v.
    (!d.
         (int_divides d x /\ int_divides d y) =
         (int_divides d u /\ int_divides d v))
    ==> int_gcd (x,y) = int_gcd (u,v) [1]
proof
  let x y u v be int;
  assume !d.
             (int_divides d x /\ int_divides d y) =
             (int_divides d u /\ int_divides d v) [2];
  int_divides (int_gcd (x,y)) x /\ int_divides (int_gcd (x,y)) y [3]
    from REWRITE_TAC [INT_GCD_DIVIDES];
  int_divides (int_gcd (x,y)) u /\ int_divides (int_gcd (x,y)) v [4]
    by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM (fun th -> REWRITE_TAC [GSYM th])),2,3;
  int_divides (int_gcd (x,y)) (int_gcd (u,v)) /\
  int_divides (int_gcd (u,v)) (int_gcd (x,y)) [5]
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_DIVIDES_GCD; INT_GCD_DIVIDES]),2,4;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [GSYM INT_DIVIDES_ANTISYM_POS; INT_GCD_POS]),2,5;
|miz}));;

let INT_GCD_LNEG = Miz3_inline.prove
 (`!a b:int. gcd(--a,b) = gcd(a,b)`,
  ("@binding:Library/integer.ml:258:4:INT_GCD_LNEG:0", {miz|forall a b. gcd (--a,b) = gcd (a,b)
proof
  let a b be int;
  forall d. d divides --a /\ d divides b <=> d divides a /\ d divides b [sufficient] by INTEGER_TAC;
qed by MATCH_MP_TAC INT_GCD_EQ, sufficient;
|miz}));;

let INT_GCD_RNEG = Miz3_inline.prove
 (`!a b:int. gcd(a,--b) = gcd(a,b)`,
  ("@binding:Library/integer.ml:262:4:INT_GCD_RNEG:0", {miz|forall a b. gcd (a,--b) = gcd (a,b)
proof
  let a b be int;
  forall d. d divides a /\ d divides --b <=> d divides a /\ d divides b [sufficient] by INTEGER_TAC;
qed by MATCH_MP_TAC INT_GCD_EQ, sufficient;
|miz}));;

let INT_GCD_NEG = Miz3_inline.prove
 (`(!a b. gcd(--a,b) = gcd(a,b)) /\
   (!a b. gcd(a,--b) = gcd(a,b))`,
  ("@binding:Library/integer.ml:266:4:INT_GCD_NEG:0", {miz|(forall a b. gcd (--a,b) = gcd (a,b)) /\
(forall a b. gcd (a,--b) = gcd (a,b)) by REWRITE_TAC [INT_GCD_LNEG; INT_GCD_RNEG];
|miz}));;

let INT_GCD_LABS = Miz3_inline.prove
 (`!a b. gcd(abs a,b) = gcd(a,b)`,
  ("@binding:Library/integer.ml:271:4:INT_GCD_LABS:0", {miz|forall a b. gcd (abs a,b) = gcd (a,b) by (REWRITE_TAC [INT_ABS] THEN MESON_TAC [INT_GCD_LNEG]);
|miz}));;

let INT_GCD_RABS = Miz3_inline.prove
 (`!a b. gcd(a,abs b) = gcd(a,b)`,
  ("@binding:Library/integer.ml:275:4:INT_GCD_RABS:0", {miz|forall a b. gcd (a,abs b) = gcd (a,b) by (REWRITE_TAC [INT_ABS] THEN MESON_TAC [INT_GCD_RNEG]);
|miz}));;

let INT_GCD_ABS = Miz3_inline.prove
 (`(!a b. gcd(abs a,b) = gcd(a,b)) /\
   (!a b. gcd(a,abs b) = gcd(a,b))`,
  ("@binding:Library/integer.ml:279:4:INT_GCD_ABS:0", {miz|(forall a b. gcd (abs a,b) = gcd (a,b)) /\
(forall a b. gcd (a,abs b) = gcd (a,b)) by REWRITE_TAC [INT_GCD_LABS; INT_GCD_RABS];
|miz}));;

let INT_GCD_LMUL = Miz3_inline.prove
 (`!a b c:int. gcd(c * a,c * b) = abs c * gcd(a,b)`,
  ("@binding:Library/integer.ml:284:4:INT_GCD_LMUL:0", {miz|forall a b c. gcd (c * a,c * b) = abs c * gcd (a,b)
proof
  forall a b c. abs (gcd (c * a,c * b)) = abs (c * gcd (a,b)) [sufficient2] by (REWRITE_TAC [GSYM INT_DIVIDES_ANTISYM_ABS] THEN CONV_TAC INTEGER_RULE);
  forall a b c. abs (gcd (c * a,c * b)) = abs c * abs (gcd (a,b)) [sufficient] by REWRITE_TAC [GSYM INT_ABS_MUL], sufficient2;
qed by ONCE_REWRITE_TAC [GSYM INT_ABS_GCD], sufficient;
|miz}));;

let INT_GCD_RMUL = Miz3_inline.prove
 (`!a b c:int. gcd(a * c,b * c) = gcd(a,b) * abs c`,
  ("@binding:Library/integer.ml:289:4:INT_GCD_RMUL:0", {miz|forall a b c. gcd (a * c,b * c) = gcd (a,b) * abs c by (ONCE_REWRITE_TAC [INT_MUL_SYM] THEN REWRITE_TAC [INT_GCD_LMUL]);
|miz}));;

let INT_GCD_COPRIME_LMUL = Miz3_inline.prove
 (`!a b c:int. coprime(a,b) ==> gcd(a * b,c) = gcd(a,c) * gcd(b,c)`,
  ("@binding:Library/integer.ml:293:4:INT_GCD_COPRIME_LMUL:0", {miz|forall a b c. coprime (a,b) ==> gcd (a * b,c) = gcd (a,c) * gcd (b,c)
proof
  forall a b c.
      coprime (a,b) ==> abs (gcd (a * b,c)) = abs (gcd (a,c) * gcd (b,c)) [sufficient2] by (REWRITE_TAC [GSYM INT_DIVIDES_ANTISYM_ABS] THEN CONV_TAC INTEGER_RULE);
  forall a b c.
      coprime (a,b)
      ==> abs (gcd (a * b,c)) = abs (gcd (a,c)) * abs (gcd (b,c)) [sufficient] by REWRITE_TAC [GSYM INT_ABS_MUL], sufficient2;
qed by ONCE_REWRITE_TAC [GSYM INT_ABS_GCD], sufficient;
|miz}));;

let INT_GCD_COPRIME_RMUL = Miz3_inline.prove
 (`!a b c:int. coprime(b,c) ==> gcd(a, b * c) = gcd(a,b) * gcd(a,c)`,
  ("@binding:Library/integer.ml:298:4:INT_GCD_COPRIME_RMUL:0", {miz|forall a b c. coprime (b,c) ==> gcd (a,b * c) = gcd (a,b) * gcd (a,c) by (ONCE_REWRITE_TAC [INT_GCD_SYM] THEN REWRITE_TAC [INT_GCD_COPRIME_LMUL]);
|miz}));;

let INT_GCD_COPRIME_DIVIDES_LMUL = Miz3_inline.prove
 (`!a b c:int. coprime(a,b) /\ a divides c
                ==> gcd(a * b,c) = abs a * gcd(b,c)`,
  ("@binding:Library/integer.ml:302:4:INT_GCD_COPRIME_DIVIDES_LMUL:0", {miz|forall a b c.
    coprime (a,b) /\ a divides c ==> gcd (a * b,c) = abs a * gcd (b,c)
proof
  forall a b c.
      coprime (a,b) /\ a divides c
      ==> abs (gcd (a * b,c)) = abs (a * gcd (b,c)) [sufficient2] by (REWRITE_TAC [GSYM INT_DIVIDES_ANTISYM_ABS] THEN CONV_TAC INTEGER_RULE);
  forall a b c.
      coprime (a,b) /\ a divides c
      ==> abs (gcd (a * b,c)) = abs a * abs (gcd (b,c)) [sufficient] by REWRITE_TAC [GSYM INT_ABS_MUL], sufficient2;
qed by ONCE_REWRITE_TAC [GSYM INT_ABS_GCD], sufficient;
|miz}));;

let INT_GCD_COPRIME_DIVIDES_RMUL = Miz3_inline.prove
 (`!a b c:int. coprime(b,c) /\ b divides a
               ==> gcd(a,b * c) = abs b * gcd(a,c)`,
 ("@binding:Library/integer.ml:308:4:INT_GCD_COPRIME_DIVIDES_RMUL:0", {miz|forall a b c.
    coprime (b,c) /\ b divides a ==> gcd (a,b * c) = abs b * gcd (a,c) by (ONCE_REWRITE_TAC [INT_GCD_SYM] THEN REWRITE_TAC [INT_GCD_COPRIME_DIVIDES_LMUL]);
|miz}));;

let INT_GCD_COPRIME_EXISTS = Miz3_inline.prove
 (`!a b. ?a' b'. a = a' * gcd(a,b) /\ b = b' * gcd(a,b) /\ coprime(a',b')`,
  ("@binding:Library/integer.ml:314:4:INT_GCD_COPRIME_EXISTS:0", {miz|!a b.
    ?a' b'.
        a = int_mul a' (int_gcd (a,b)) /\
        b = int_mul b' (int_gcd (a,b)) /\
        int_coprime (a',b') [1]
proof
  let a b be int;
  int_gcd (a,b) = (int_of_num 0)
  ==> (?a' b'.
           a = int_mul a' (int_gcd (a,b)) /\
           b = int_mul b' (int_gcd (a,b)) /\
           int_coprime (a',b')) [2]
  proof
    assume int_gcd (a,b) = (int_of_num 0) [3];
    a = (int_of_num 0) /\ b = (int_of_num 0)
    ==> (?a' b'.
    a = int_mul a' (int_gcd (a,b)) /\
    b = int_mul b' (int_gcd (a,b)) /\
    int_coprime (a',b')) [4]
    proof
      assume a = (int_of_num 0) /\ b = (int_of_num 0) [5];
      int_coprime ((int_of_num 1),(int_of_num 1)) [6]
        by MIZ3_HOL_CONTEXT [""] (CONV_TAC INTEGER_RULE),5;
      (int_of_num 0) = int_mul (int_of_num 1) (int_abs (int_of_num 0)) /\
      (int_of_num 0) = int_mul (int_of_num 1) (int_abs (int_of_num 0)) /\
      int_coprime ((int_of_num 1),(int_of_num 1)) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC INT_REDUCE_CONV),5,6;
      a = int_mul (int_of_num 1) (int_gcd (a,b)) /\
      b = int_mul (int_of_num 1) (int_gcd (a,b)) /\
      int_coprime ((int_of_num 1),(int_of_num 1)) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_GCD_0]),5,7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT (EXISTS_TAC (parse_term "&1:int"))),5,8;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [INT_GCD_EQ_0])),3,4;
  ~(int_gcd (a,b) = (int_of_num 0))
  ==> (?a' b'.
           a = int_mul a' (int_gcd (a,b)) /\
           b = int_mul b' (int_gcd (a,b)) /\
           int_coprime (a',b')) [9]
  proof
    assume ~(int_gcd (a,b) = (int_of_num 0)) [10];
    ~(int_gcd (a,b) = (int_of_num 0))
    ==> (?a' b'.
    a = int_mul a' (int_gcd (a,b)) /\
    b = int_mul b' (int_gcd (a,b)) /\
    int_coprime (a',b')) [11] from CONV_TAC INTEGER_RULE;
  qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),10,11;
qed
  by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "gcd(a,b):int = &0")),2,9;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Lemmas about lcms.                                                        *)
(* ------------------------------------------------------------------------- *)

let INT_ABS_LCM = Miz3_inline.prove
 (`!a b. abs(lcm(a,b)) = lcm(a,b)`,
  ("@binding:Library/integer.ml:326:4:INT_ABS_LCM:0", {miz|forall a b. abs (lcm (a,b)) = lcm (a,b) by REWRITE_TAC [INT_ABS; INT_LCM_POS];
|miz}));;

let INT_LCM_EQ_0 = Miz3_inline.prove
 (`!m n. lcm(m,n) = &0 <=> m = &0 \/ n = &0`,
  ("@binding:Library/integer.ml:330:4:INT_LCM_EQ_0:0", {miz|forall m n. lcm (m,n) = &0 <=> m = &0 \/ n = &0
proof
  forall m n. &0 divides lcm (m,n) <=> &0 divides m \/ &0 divides n [sufficient] by (REWRITE_TAC [INT_DIVIDES_LCM_GCD] THEN INTEGER_TAC);
qed by REWRITE_TAC [INTEGER_RULE `n:int = &0 <=> &0 divides n`], sufficient;
|miz}));;

let INT_DIVIDES_LCM = Miz3_inline.prove
 (`!m n r. r divides m \/ r divides n ==> r divides lcm(m,n)`,
  ("@binding:Library/integer.ml:335:4:INT_DIVIDES_LCM:0", {miz|forall m n r. r divides m \/ r divides n ==> r divides lcm (m,n) by (REWRITE_TAC [INT_DIVIDES_LCM_GCD] THEN INTEGER_TAC);
|miz}));;

let INT_LCM_0 = Miz3_inline.prove
 (`(!n. lcm(&0,n) = &0) /\ (!n. lcm(n,&0) = &0)`,
  ("@binding:Library/integer.ml:339:4:INT_LCM_0:0", {miz|(forall n. lcm (&0,n) = &0) /\ (forall n. lcm (n,&0) = &0) by REWRITE_TAC [INT_LCM_EQ_0];
|miz}));;

let INT_LCM_1 = Miz3_inline.prove
 (`(!n. lcm(&1,n) = abs n) /\ (!n. lcm(n,&1) = abs n)`,
  ("@binding:Library/integer.ml:343:4:INT_LCM_1:0", {miz|(!n. int_lcm ((int_of_num 1),n) = int_abs n) /\
(!n. int_lcm (n,(int_of_num 1)) = int_abs n) [1]
proof
  !n.
      (if n = (int_of_num 0)
       then (int_of_num 0)
       else int_abs n div (int_of_num 1)) =
      int_abs n [2]
  proof
    let n be int;
    n = (int_of_num 0) ==> (int_of_num 0) = int_abs n [3]
    proof
      assume n = (int_of_num 0) [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_DIV_1; INT_ABS_NUM]),4;
    ~(n = (int_of_num 0)) ==> int_abs n div (int_of_num 1) = int_abs n [5]
    proof
      assume ~(n = (int_of_num 0)) [6];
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
  ("@binding:Library/integer.ml:349:4:INT_LCM_UNIQUE_ABS:0", {miz|!a b m. (lcm (a,b) = abs m <=>
a divides m /\
b divides m /\
(forall n. a divides n /\ b divides n ==> m divides n))
proof
  let a b m be int;
  (forall d. lcm (a,b) divides d <=> m divides d) <=>
  a divides m /\
  b divides m /\
  (forall n. a divides n /\ b divides n ==> m divides n) [sufficient2] by (REWRITE_TAC [INT_LCM_DIVIDES] THEN MESON_TAC [INT_DIVIDES_REFL; INT_DIVIDES_TRANS]);
  abs (lcm (a,b)) = abs m <=>
  a divides m /\
  b divides m /\
  (forall n. a divides n /\ b divides n ==> m divides n) [sufficient] by REWRITE_TAC [GSYM INT_DIVIDES_ANTISYM_ABS; INT_DIVIDES_ANTISYM_MULTIPLES], sufficient2;
qed by ONCE_REWRITE_TAC [GSYM INT_ABS_LCM], sufficient;
|miz}));;

let INT_LCM_UNIQUE = Miz3_inline.prove
 (`!a b m.
        lcm(a,b) = m <=>
        &0 <= m /\
        a divides m /\
        b divides m /\
        (!n. a divides n /\ b divides n ==> m divides n)`,
  ("@binding:Library/integer.ml:360:4:INT_LCM_UNIQUE:0", {miz|!a b m. (lcm (a,b) = m <=>
&0 <= m /\
a divides m /\
b divides m /\
(forall n. a divides n /\ b divides n ==> m divides n))
proof
  let a b m be int;
  lcm (a,b) = m <=> &0 <= m /\ lcm (a,b) = abs m [sufficient] by (MP_TAC (SPECL [`a:int`; `b:int`] INT_LCM_POS) THEN INT_ARITH_TAC);
qed by REWRITE_TAC [GSYM INT_LCM_UNIQUE_ABS], sufficient;
|miz}));;

let INT_LCM_EQ = Miz3_inline.prove
 (`!x y u v.
        (!m. x divides m /\ y divides m <=> u divides m /\ v divides m)
        ==> lcm(x,y) = lcm(u,v)`,
  ("@binding:Library/integer.ml:370:4:INT_LCM_EQ:0", {miz|forall x y u v.
    (forall m.
         x divides m /\ y divides m <=> u divides m /\ v divides m)
    ==> lcm (x,y) = lcm (u,v)
proof
  let x y u v be int;
  assume forall m. x divides m /\ y divides m <=> u divides m /\ v divides m [hyp];
  abs (lcm (x,y)) = abs (lcm (u,v)) [sufficient] by (REWRITE_TAC [GSYM INT_DIVIDES_ANTISYM_ABS; INT_DIVIDES_ANTISYM_MULTIPLES] THEN ASM_REWRITE_TAC [INT_LCM_DIVIDES]), hyp;
qed by ONCE_REWRITE_TAC [GSYM INT_ABS_LCM], sufficient;
|miz}));;

let INT_LCM_REFL = Miz3_inline.prove
 (`!n. lcm(n,n) = abs n`,
  ("@binding:Library/integer.ml:378:4:INT_LCM_REFL:0", {miz|!n. int_lcm (n,n) = int_abs n [1]
proof
  !n.
      (if n = (int_of_num 0)
       then (int_of_num 0)
       else int_abs (int_mul n n) div int_abs n) =
      int_abs n [2]
  proof
    let n be int;
    n = (int_of_num 0) ==> (int_of_num 0) = int_abs n [3]
    proof
      assume n = (int_of_num 0) [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_ABS_NUM; INT_ABS_MUL]),4;
    ~(n = (int_of_num 0)) ==> int_abs (int_mul n n) div int_abs n = int_abs n [5]
    proof
      assume ~(n = (int_of_num 0)) [6];
      int_mul (int_abs n) (int_abs n) div int_abs n = int_abs n [7]
        by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [INT_DIV_MUL; INT_ABS_ZERO]),6;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_ABS_NUM; INT_ABS_MUL]),6,7;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,5;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_lcm; INT_GCD_REFL; INT_ENTIRE]),2;
|miz}));;

let INT_LCM_SYM = Miz3_inline.prove
 (`!m n. lcm(m,n) = lcm(n,m)`,
  ("@binding:Library/integer.ml:385:4:INT_LCM_SYM:0", {miz|forall m n. lcm (m,n) = lcm (n,m) by REWRITE_TAC [int_lcm; INT_GCD_SYM; INT_MUL_SYM];
|miz}));;

let INT_LCM_ASSOC = Miz3_inline.prove
 (`!m n p. lcm(m,lcm(n,p)) = lcm(lcm(m,n),p)`,
  ("@binding:Library/integer.ml:389:4:INT_LCM_ASSOC:0", {miz|forall m n p. lcm (m,lcm (n,p)) = lcm (lcm (m,n),p)
proof
  let m n p be int;
  forall d. lcm (m,lcm (n,p)) divides d <=> lcm (lcm (m,n),p) divides d [sufficient2] by REWRITE_TAC [INT_LCM_DIVIDES; CONJ_ASSOC];
  abs (lcm (m,lcm (n,p))) = abs (lcm (lcm (m,n),p)) [sufficient] by REWRITE_TAC [GSYM INT_DIVIDES_ANTISYM_ABS; INT_DIVIDES_ANTISYM_MULTIPLES], sufficient2;
qed by ONCE_REWRITE_TAC [GSYM INT_ABS_LCM], sufficient;
|miz}));;

let INT_LCM_LNEG = Miz3_inline.prove
 (`!a b:int. lcm(--a,b) = lcm(a,b)`,
  ("@binding:Library/integer.ml:395:4:INT_LCM_LNEG:0", {miz|forall a b. lcm (--a,b) = lcm (a,b) by SIMP_TAC [int_lcm; INT_MUL_LNEG; INT_ABS_NEG; INT_GCD_LNEG; INT_NEG_EQ_0];
|miz}));;

let INT_LCM_RNEG = Miz3_inline.prove
 (`!a b:int. lcm(a,--b) = lcm(a,b)`,
  ("@binding:Library/integer.ml:399:4:INT_LCM_RNEG:0", {miz|forall a b. lcm (a,--b) = lcm (a,b) by SIMP_TAC [int_lcm; INT_MUL_RNEG; INT_ABS_NEG; INT_GCD_RNEG; INT_NEG_EQ_0];
|miz}));;

let INT_LCM_NEG = Miz3_inline.prove
 (`(!a b. lcm(--a,b) = lcm(a,b)) /\
   (!a b. lcm(a,--b) = lcm(a,b))`,
  ("@binding:Library/integer.ml:403:4:INT_LCM_NEG:0", {miz|(forall a b. lcm (--a,b) = lcm (a,b)) /\
(forall a b. lcm (a,--b) = lcm (a,b)) by REWRITE_TAC [INT_LCM_LNEG; INT_LCM_RNEG];
|miz}));;

let INT_LCM_LABS = Miz3_inline.prove
 (`!a b. lcm(abs a,b) = lcm(a,b)`,
  ("@binding:Library/integer.ml:408:4:INT_LCM_LABS:0", {miz|forall a b. lcm (abs a,b) = lcm (a,b) by (REWRITE_TAC [INT_ABS] THEN MESON_TAC [INT_LCM_LNEG]);
|miz}));;

let INT_LCM_RABS = Miz3_inline.prove
 (`!a b. lcm(a,abs b) = lcm(a,b)`,
  ("@binding:Library/integer.ml:412:4:INT_LCM_RABS:0", {miz|forall a b. lcm (a,abs b) = lcm (a,b) by (REWRITE_TAC [INT_ABS] THEN MESON_TAC [INT_LCM_RNEG]);
|miz}));;

let INT_LCM_ABS = Miz3_inline.prove
 (`(!a b. lcm(abs a,b) = lcm(a,b)) /\
   (!a b. lcm(a,abs b) = lcm(a,b))`,
  ("@binding:Library/integer.ml:416:4:INT_LCM_ABS:0", {miz|(forall a b. lcm (abs a,b) = lcm (a,b)) /\
(forall a b. lcm (a,abs b) = lcm (a,b)) by REWRITE_TAC [INT_LCM_LABS; INT_LCM_RABS];
|miz}));;

let INT_LCM_LMUL = Miz3_inline.prove
 (`!a b c:int. lcm(c * a,c * b) = abs c * lcm(a,b)`,
  ("@binding:Library/integer.ml:421:4:INT_LCM_LMUL:0", {miz|!a b c.
    int_lcm (int_mul c a,int_mul c b) =
    int_mul (int_abs c) (int_lcm (a,b)) [1]
proof
  !c a b.
      int_lcm (int_mul c a,int_mul c b) =
      int_mul (int_abs c) (int_lcm (a,b)) [2]
  proof
    let c a b be int;
    c = (int_of_num 0)
    ==> b = (int_of_num 0)
    ==> a = (int_of_num 0)
    ==> int_lcm (int_mul c a,int_mul c b) = int_mul (int_abs c) (int_lcm (a,b)) [3]
    proof
      assume c = (int_of_num 0) [4];
      assume b = (int_of_num 0) [5];
      assume a = (int_of_num 0) [6];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [INT_MUL_LZERO; INT_MUL_RZERO; INT_ABS_NUM; INT_LCM_0]),6,5,4;
    ~(c = (int_of_num 0))
    ==> b = (int_of_num 0)
    ==> a = (int_of_num 0)
    ==> int_lcm (int_mul c a,int_mul c b) = int_mul (int_abs c) (int_lcm (a,b)) [7]
    proof
      assume ~(c = (int_of_num 0)) [8];
      assume b = (int_of_num 0) [9];
      assume a = (int_of_num 0) [10];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [INT_MUL_LZERO; INT_MUL_RZERO; INT_ABS_NUM; INT_LCM_0]),10,9,8;
    c = (int_of_num 0)
    ==> ~(b = (int_of_num 0))
    ==> a = (int_of_num 0)
    ==> int_lcm (int_mul c a,int_mul c b) = int_mul (int_abs c) (int_lcm (a,b)) [11]
    proof
      assume c = (int_of_num 0) [12];
      assume ~(b = (int_of_num 0)) [13];
      assume a = (int_of_num 0) [14];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [INT_MUL_LZERO; INT_MUL_RZERO; INT_ABS_NUM; INT_LCM_0]),14,13,12;
    ~(c = (int_of_num 0))
    ==> ~(b = (int_of_num 0))
    ==> a = (int_of_num 0)
    ==> int_lcm (int_mul c a,int_mul c b) = int_mul (int_abs c) (int_lcm (a,b)) [15]
    proof
      assume ~(c = (int_of_num 0)) [16];
      assume ~(b = (int_of_num 0)) [17];
      assume a = (int_of_num 0) [18];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [INT_MUL_LZERO; INT_MUL_RZERO; INT_ABS_NUM; INT_LCM_0]),18,17,16;
    c = (int_of_num 0)
    ==> b = (int_of_num 0)
    ==> ~(a = (int_of_num 0))
    ==> int_lcm (int_mul c a,int_mul c b) = int_mul (int_abs c) (int_lcm (a,b)) [19]
    proof
      assume c = (int_of_num 0) [20];
      assume b = (int_of_num 0) [21];
      assume ~(a = (int_of_num 0)) [22];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [INT_MUL_LZERO; INT_MUL_RZERO; INT_ABS_NUM; INT_LCM_0]),22,21,20;
    ~(c = (int_of_num 0))
    ==> b = (int_of_num 0)
    ==> ~(a = (int_of_num 0))
    ==> int_lcm (int_mul c a,int_mul c b) = int_mul (int_abs c) (int_lcm (a,b)) [23]
    proof
      assume ~(c = (int_of_num 0)) [24];
      assume b = (int_of_num 0) [25];
      assume ~(a = (int_of_num 0)) [26];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [INT_MUL_LZERO; INT_MUL_RZERO; INT_ABS_NUM; INT_LCM_0]),26,25,24;
    c = (int_of_num 0)
    ==> ~(b = (int_of_num 0))
    ==> ~(a = (int_of_num 0))
    ==> int_lcm (int_mul c a,int_mul c b) = int_mul (int_abs c) (int_lcm (a,b)) [27]
    proof
      assume c = (int_of_num 0) [28];
      assume ~(b = (int_of_num 0)) [29];
      assume ~(a = (int_of_num 0)) [30];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [INT_MUL_LZERO; INT_MUL_RZERO; INT_ABS_NUM; INT_LCM_0]),30,29,28;
    ~(c = (int_of_num 0))
    ==> ~(b = (int_of_num 0))
    ==> ~(a = (int_of_num 0))
    ==> int_lcm (int_mul c a,int_mul c b) = int_mul (int_abs c) (int_lcm (a,b)) [31]
    proof
      assume ~(c = (int_of_num 0)) [32];
      assume ~(b = (int_of_num 0)) [33];
      assume ~(a = (int_of_num 0)) [34];
      int_abs (int_mul c (int_mul c (int_mul a b))) =
      int_mul (int_abs c) (int_mul (int_abs c) (int_abs (int_mul a b))) [35]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [INT_ABS_MUL; INT_MUL_AC]),34,33,32;
      int_abs (int_mul (int_mul c a) (int_mul c b)) =
      int_mul (int_mul (int_abs c) (int_lcm (a,b)))
      (int_gcd (int_mul c a,int_mul c b)) [36]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC
  [INT_GCD_LMUL;
  INT_MUL_LCM_GCD;
  INT_ARITH (parse_term "(x * a) * x * b:int = x * x * a * b")]),34,33,32,35;
      ~(int_gcd (int_mul c a,int_mul c b) = (int_of_num 0)) /\
      int_mul (int_lcm (int_mul c a,int_mul c b))
      (int_gcd (int_mul c a,int_mul c b)) =
      int_mul (int_mul (int_abs c) (int_lcm (a,b)))
      (int_gcd (int_mul c a,int_mul c b)) [37]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [INT_GCD_EQ_0; INT_ENTIRE; INT_MUL_LCM_GCD]),34,33,32,36;
      ?x.
          ~(x = (int_of_num 0)) /\
          int_mul (int_lcm (int_mul c a,int_mul c b)) x =
          int_mul (int_mul (int_abs c) (int_lcm (a,b))) x [38]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "gcd(c * a:int,c * b)")),34,33,32,37;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (INT_RING (parse_term "!x:int. ~(x = &0) /\\ a * x = b * x ==> a = b"))),34,33,32,38;
  qed
    by MIZ3_HOL_BRANCHES [] 8 (MAP_EVERY ASM_CASES_TAC
  [parse_term "a:int = &0"; parse_term "b:int = &0"; parse_term "c:int = &0"]),3,7,11,15,19,23,27,31;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let INT_LCM_RMUL = Miz3_inline.prove
 (`!a b c:int. lcm(a * c,b * c) = lcm(a,b) * abs c`,
  ("@binding:Library/integer.ml:433:4:INT_LCM_RMUL:0", {miz|forall a b c. lcm (a * c,b * c) = lcm (a,b) * abs c by (ONCE_REWRITE_TAC [INT_MUL_SYM] THEN REWRITE_TAC [INT_LCM_LMUL]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* More lemmas about coprimality.                                            *)
(* ------------------------------------------------------------------------- *)

let INT_COPRIME = Miz3_inline.prove
 (`!a b. coprime(a,b) <=> !d. d divides a /\ d divides b ==> d divides &1`,
  ("@binding:Library/integer.ml:441:4:INT_COPRIME:0", {miz|!a b. (coprime (a,b) <=>
(forall d. d divides a /\ d divides b ==> d divides &1)) by REWRITE_TAC [INT_COPRIME_GCD; INT_GCD_UNIQUE; INT_POS; INT_DIVIDES_1];
|miz}));;

let INT_COPRIME_ALT = Miz3_inline.prove
 (`!a b. coprime(a,b) <=> !d. d divides a /\ d divides b <=> d divides &1`,
  ("@binding:Library/integer.ml:445:4:INT_COPRIME_ALT:0", {miz|!a b. (coprime (a,b) <=>
(forall d. d divides a /\ d divides b <=> d divides &1)) by MESON_TAC [INT_DIVIDES_1; INT_DIVIDES_TRANS; INT_COPRIME];
|miz}));;

let INT_COPRIME_SYM = Miz3_inline.prove
 (`!a b. coprime(a,b) <=> coprime(b,a)`,
  ("@binding:Library/integer.ml:449:4:INT_COPRIME_SYM:0", {miz|forall a b. coprime (a,b) <=> coprime (b,a) by INTEGER_TAC;
|miz}));;

let INT_COPRIME_DIVPROD = Miz3_inline.prove
 (`!d a b. d divides (a * b) /\ coprime(d,a) ==> d divides b`,
  ("@binding:Library/integer.ml:453:4:INT_COPRIME_DIVPROD:0", {miz|forall d a b. d divides a * b /\ coprime (d,a) ==> d divides b by INTEGER_TAC;
|miz}));;

let INT_COPRIME_1 = Miz3_inline.prove
 (`!a. coprime(a,&1) /\ coprime(&1,a)`,
  ("@binding:Library/integer.ml:457:4:INT_COPRIME_1:0", {miz|forall a. coprime (a,&1) /\ coprime (&1,a) by INTEGER_TAC;
|miz}));;

let INT_GCD_COPRIME = Miz3_inline.prove
 (`!a b a' b'. ~(gcd(a,b) = &0) /\ a = a' * gcd(a,b) /\ b = b' * gcd(a,b)
               ==> coprime(a',b')`,
  ("@binding:Library/integer.ml:461:4:INT_GCD_COPRIME:0", {miz|forall a b a' b'.
    ~(gcd (a,b) = &0) /\ a = a' * gcd (a,b) /\ b = b' * gcd (a,b)
    ==> coprime (a',b') by INTEGER_TAC;
|miz}));;

let INT_COPRIME_0 = Miz3_inline.prove
 (`(!a. coprime(a,&0) <=> a divides &1) /\
   (!a. coprime(&0,a) <=> a divides &1)`,
  ("@binding:Library/integer.ml:466:4:INT_COPRIME_0:0", {miz|(forall a. coprime (a,&0) <=> a divides &1) /\
(forall a. coprime (&0,a) <=> a divides &1) by INTEGER_TAC;
|miz}));;

let INT_COPRIME_MUL = Miz3_inline.prove
 (`!d a b. coprime(d,a) /\ coprime(d,b) ==> coprime(d,a * b)`,
  ("@binding:Library/integer.ml:471:4:INT_COPRIME_MUL:0", {miz|forall d a b. coprime (d,a) /\ coprime (d,b) ==> coprime (d,a * b) by INTEGER_TAC;
|miz}));;

let INT_COPRIME_LMUL2 = Miz3_inline.prove
 (`!d a b. coprime(d,a * b) ==> coprime(d,b)`,
  ("@binding:Library/integer.ml:475:4:INT_COPRIME_LMUL2:0", {miz|forall d a b. coprime (d,a * b) ==> coprime (d,b) by INTEGER_TAC;
|miz}));;

let INT_COPRIME_RMUL2 = Miz3_inline.prove
 (`!d a b.  coprime(d,a * b) ==> coprime(d,a)`,
  ("@binding:Library/integer.ml:479:4:INT_COPRIME_RMUL2:0", {miz|forall d a b. coprime (d,a * b) ==> coprime (d,a) by INTEGER_TAC;
|miz}));;

let INT_COPRIME_LMUL = Miz3_inline.prove
 (`!d a b. coprime(a * b,d) <=> coprime(a,d) /\ coprime(b,d)`,
  ("@binding:Library/integer.ml:483:4:INT_COPRIME_LMUL:0", {miz|forall d a b. coprime (a * b,d) <=> coprime (a,d) /\ coprime (b,d) by INTEGER_TAC;
|miz}));;

let INT_COPRIME_RMUL = Miz3_inline.prove
 (`!d a b. coprime(d,a * b) <=> coprime(d,a) /\ coprime(d,b)`,
  ("@binding:Library/integer.ml:487:4:INT_COPRIME_RMUL:0", {miz|forall d a b. coprime (d,a * b) <=> coprime (d,a) /\ coprime (d,b) by INTEGER_TAC;
|miz}));;

let INT_COPRIME_REFL = Miz3_inline.prove
 (`!n. coprime(n,n) <=> n divides &1`,
  ("@binding:Library/integer.ml:491:4:INT_COPRIME_REFL:0", {miz|forall n. coprime (n,n) <=> n divides &1 by INTEGER_TAC;
|miz}));;

let INT_COPRIME_PLUS1 = Miz3_inline.prove
 (`!n. coprime(n + &1,n) /\ coprime(n,n + &1)`,
  ("@binding:Library/integer.ml:495:4:INT_COPRIME_PLUS1:0", {miz|forall n. coprime (n + &1,n) /\ coprime (n,n + &1) by INTEGER_TAC;
|miz}));;

let INT_COPRIME_MINUS1 = Miz3_inline.prove
 (`!n. coprime(n - &1,n) /\ coprime(n,n - &1)`,
  ("@binding:Library/integer.ml:499:4:INT_COPRIME_MINUS1:0", {miz|forall n. coprime (n - &1,n) /\ coprime (n,n - &1) by INTEGER_TAC;
|miz}));;

let INT_COPRIME_RPOW = Miz3_inline.prove
 (`!m n k. coprime(m,n pow k) <=> coprime(m,n) \/ k = 0`,
  ("@binding:Library/integer.ml:503:4:INT_COPRIME_RPOW:0", {miz|forall m n k. coprime (m,n pow k) <=> coprime (m,n) \/ k = 0
proof
  let m be int;
  let n be int;
  coprime (m,n pow 0) <=> coprime (m,n) \/ 0 = 0 [base] by ASM_SIMP_TAC [INT_POW; INT_COPRIME_1; INT_COPRIME_RMUL; NOT_SUC];
  now [step]
    let k be num;
    assume coprime (m,n pow k) <=> coprime (m,n) \/ k = 0 [hyp];
    thus coprime (m,n pow SUC k) <=> coprime (m,n) \/ SUC k = 0 by (ASM_SIMP_TAC [INT_POW; INT_COPRIME_1; INT_COPRIME_RMUL; NOT_SUC] THEN CONV_TAC TAUT), hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let INT_COPRIME_LPOW = Miz3_inline.prove
 (`!m n k. coprime(m pow k,n) <=> coprime(m,n) \/ k = 0`,
  ("@binding:Library/integer.ml:509:4:INT_COPRIME_LPOW:0", {miz|forall m n k. coprime (m pow k,n) <=> coprime (m,n) \/ k = 0 by (ONCE_REWRITE_TAC [INT_COPRIME_SYM] THEN REWRITE_TAC [INT_COPRIME_RPOW]);
|miz}));;

let INT_COPRIME_POW2 = Miz3_inline.prove
 (`!m n k. coprime(m pow k,n pow k) <=> coprime(m,n) \/ k = 0`,
  ("@binding:Library/integer.ml:513:4:INT_COPRIME_POW2:0", {miz|forall m n k. coprime (m pow k,n pow k) <=> coprime (m,n) \/ k = 0 by REWRITE_TAC [INT_COPRIME_RPOW; INT_COPRIME_LPOW; DISJ_ACI];
|miz}));;

let INT_COPRIME_POW = Miz3_inline.prove
 (`!n a d. coprime(d,a) ==> coprime(d,a pow n)`,
  ("@binding:Library/integer.ml:517:4:INT_COPRIME_POW:0", {miz|forall n a d. coprime (d,a) ==> coprime (d,a pow n) by SIMP_TAC [INT_COPRIME_RPOW];
|miz}));;

let INT_COPRIME_POW_IMP = Miz3_inline.prove
 (`!n a b. coprime(a,b) ==> coprime(a pow n,b pow n)`,
  ("@binding:Library/integer.ml:521:4:INT_COPRIME_POW_IMP:0", {miz|forall n a b. coprime (a,b) ==> coprime (a pow n,b pow n) by MESON_TAC [INT_COPRIME_POW; INT_COPRIME_SYM];
|miz}));;

let INT_GCD_POW = Miz3_inline.prove
 (`!(a:int) b n. gcd(a pow n,b pow n) = gcd(a,b) pow n`,
  ("@binding:Library/integer.ml:525:4:INT_GCD_POW:0", {miz|forall a b n. gcd (a pow n,b pow n) = gcd (a,b) pow n
proof
  let a b be int;
  let n be num;
  forall a' b'.
      a = a' * gcd (a,b) /\ b = b' * gcd (a,b) /\ coprime (a',b')
      ==> gcd (a pow n,b pow n) = gcd (a,b) pow n [sufficient2]
  proof
    let a' b' be int;
    assume a = a' * gcd (a,b) /\ b = b' * gcd (a,b) /\ coprime (a',b') [hyp];
    gcd (a' pow n,b' pow n) * abs (gcd (a,b)) pow n =
    gcd (a',b') pow n * abs (gcd (a,b)) pow n [sufficient4] by ASM_SIMP_TAC
      [fst (EQ_IMP_RULE (SPEC_ALL INT_COPRIME_GCD));
      INT_COPRIME_POW2;
      INT_POW_ONE], hyp;
    gcd ((a' * gcd (a,b)) pow n,(b' * gcd (a,b)) pow n) =
    gcd (a' * gcd (a,b),b' * gcd (a,b)) pow n [sufficient3] by REWRITE_TAC [INT_POW_MUL; INT_GCD_RMUL; INT_ABS_POW], sufficient4;
  qed by ONCE_ASM_REWRITE_TAC [], hyp, sufficient3;
  (exists a' b'.
       a = a' * gcd (a,b) /\ b = b' * gcd (a,b) /\ coprime (a',b'))
  ==> gcd (a pow n,b pow n) = gcd (a,b) pow n [sufficient] by REWRITE_TAC [LEFT_IMP_EXISTS_THM], sufficient2;
qed by MP_TAC
  (SPECL [`a:int`; `b:int`] INT_GCD_COPRIME_EXISTS), sufficient;
|miz}));;

let INT_LCM_POW = Miz3_inline.prove
 (`!(a:int) b n. lcm(a pow n,b pow n) = lcm(a,b) pow n`,
  ("@binding:Library/integer.ml:536:4:INT_LCM_POW:0", {miz|!a b n. int_lcm (int_pow a n,int_pow b n) = int_pow (int_lcm (a,b)) n [1]
proof
  let a b be int;
  let n be num;
  n = 0
  ==> int_lcm (int_pow a n,int_pow b n) = int_pow (int_lcm (a,b)) n [2]
  proof
    assume n = 0 [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_POW; INT_LCM_1; INT_POW_ONE; INT_ABS_NUM]),3;
  ~(n = 0)
  ==> int_lcm (int_pow a n,int_pow b n) = int_pow (int_lcm (a,b)) n [4]
  proof
    assume ~(n = 0) [5];
    b = (int_of_num 0)
    ==> a = (int_of_num 0)
    ==> int_lcm (int_pow a n,int_pow b n) = int_pow (int_lcm (a,b)) n [6]
    proof
      assume b = (int_of_num 0) [7];
      assume a = (int_of_num 0) [8];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [INT_POW_ZERO; INT_LCM_0]),5,8,7;
    ~(b = (int_of_num 0))
    ==> a = (int_of_num 0)
    ==> int_lcm (int_pow a n,int_pow b n) = int_pow (int_lcm (a,b)) n [9]
    proof
      assume ~(b = (int_of_num 0)) [10];
      assume a = (int_of_num 0) [11];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [INT_POW_ZERO; INT_LCM_0]),5,11,10;
    b = (int_of_num 0)
    ==> ~(a = (int_of_num 0))
    ==> int_lcm (int_pow a n,int_pow b n) = int_pow (int_lcm (a,b)) n [12]
    proof
      assume b = (int_of_num 0) [13];
      assume ~(a = (int_of_num 0)) [14];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [INT_POW_ZERO; INT_LCM_0]),5,14,13;
    ~(b = (int_of_num 0))
    ==> ~(a = (int_of_num 0))
    ==> int_lcm (int_pow a n,int_pow b n) = int_pow (int_lcm (a,b)) n [15]
    proof
      assume ~(b = (int_of_num 0)) [16];
      assume ~(a = (int_of_num 0)) [17];
      int_abs (int_pow (int_mul a b) n) =
      int_pow (int_mul (int_lcm (a,b)) (int_gcd (a,b))) n [18]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [INT_MUL_LCM_GCD; INT_ABS_POW]),5,17,16;
      int_abs (int_mul (int_pow a n) (int_pow b n)) =
      int_mul (int_pow (int_lcm (a,b)) n)
      (int_gcd (int_pow a n,int_pow b n)) [19]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INT_GCD_POW; GSYM INT_POW_MUL]),5,17,16,18;
      ~(int_gcd (int_pow a n,int_pow b n) = (int_of_num 0)) /\
      int_mul (int_lcm (int_pow a n,int_pow b n))
      (int_gcd (int_pow a n,int_pow b n)) =
      int_mul (int_pow (int_lcm (a,b)) n)
      (int_gcd (int_pow a n,int_pow b n)) [20]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [INT_GCD_EQ_0; INT_POW_EQ_0; INT_MUL_LCM_GCD]),5,17,16,19;
      ?x.
          ~(x = (int_of_num 0)) /\
          int_mul (int_lcm (int_pow a n,int_pow b n)) x =
          int_mul (int_pow (int_lcm (a,b)) n) x [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "gcd((a:int) pow n,b pow n)")),5,17,16,20;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (INT_RING (parse_term "!x:int. ~(x = &0) /\\ a * x = b * x ==> a = b"))),5,17,16,21;
  qed
    by MIZ3_HOL_BRANCHES [""] 4 (MAP_EVERY ASM_CASES_TAC [parse_term "a:int = &0"; parse_term "b:int = &0"]),5,6,9,12,15;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),2,4;
|miz}));;

let INT_DIVISION_DECOMP = Miz3_inline.prove
 (`!a b c. a divides (b * c)
           ==> ?b' c'. (a = b' * c') /\ b' divides b /\ c' divides c`,
  ("@binding:Library/integer.ml:548:4:INT_DIVISION_DECOMP:0", {miz|!a b c.
    int_divides a (int_mul b c)
    ==> (?b' c'.
             a = int_mul b' c' /\ int_divides b' b /\ int_divides c' c) [1]
proof
  let a b c be int;
  assume int_divides a (int_mul b c) [2];
  int_gcd (a,b) = (int_of_num 0)
  ==> (?c'.
           a = int_mul (int_gcd (a,b)) c' /\
           int_divides (int_gcd (a,b)) b /\
           int_divides c' c) [3]
  proof
    assume int_gcd (a,b) = (int_of_num 0) [4];
    int_divides a (int_mul b c)
    ==> a = (int_of_num 0) /\ b = (int_of_num 0)
    ==> (?c'. int_divides (int_of_num 0) (int_of_num 0) /\ int_divides c' c) [5]
      from MESON_TAC [INT_DIVIDES_REFL];
    int_divides a (int_mul b c)
    ==> a = (int_of_num 0) /\ b = (int_of_num 0)
    ==> (?c'.
    (int_of_num 0) = int_mul (int_of_num 0) c' /\
    int_divides (int_of_num 0) (int_of_num 0) /\
    int_divides c' c) [6]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_MUL_LZERO]),5;
    int_divides a (int_mul b c)
    ==> int_gcd (a,b) = (int_of_num 0)
    ==> (?c'.
    a = int_mul (int_gcd (a,b)) c' /\
    int_divides (int_gcd (a,b)) b /\
    int_divides c' c) [7]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [INT_GCD_EQ_0; INT_GCD_0; INT_ABS_NUM]),6;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),2,4,7;
  ~(int_gcd (a,b) = (int_of_num 0))
  ==> (?c'.
           a = int_mul (int_gcd (a,b)) c' /\
           int_divides (int_gcd (a,b)) b /\
           int_divides c' c) [8]
  proof
    assume ~(int_gcd (a,b) = (int_of_num 0)) [9];
    int_divides a (int_mul b c)
    ==> ~(int_gcd (a,b) = (int_of_num 0))
    ==> (?c'.
    a = int_mul (int_gcd (a,b)) c' /\
    int_divides (int_gcd (a,b)) b /\
    int_divides c' c) [10] from INTEGER_TAC;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),2,9,10;
  ?c'.
      a = int_mul (int_gcd (a,b)) c' /\
      int_divides (int_gcd (a,b)) b /\
      int_divides c' c [11]
    by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "gcd(a,b) = &0")),2,3,8;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "gcd(a,b)")),2,11;
|miz}));;

let INT_DIVIDES_MUL = Miz3_inline.prove
 (`!m n r. m divides r /\ n divides r /\ coprime(m,n) ==> (m * n) divides r`,
  ("@binding:Library/integer.ml:556:4:INT_DIVIDES_MUL:0", {miz|forall m n r.
    m divides r /\ n divides r /\ coprime (m,n) ==> m * n divides r by INTEGER_TAC;
|miz}));;

let INT_CHINESE_REMAINDER = Miz3_inline.prove
 (`!a b u v. coprime(a,b) /\ ~(a = &0) /\ ~(b = &0)
             ==> ?x q1 q2. (x = u + q1 * a) /\ (x = v + q2 * b)`,
  ("@binding:Library/integer.ml:560:4:INT_CHINESE_REMAINDER:0", {miz|forall a b u v.
    coprime (a,b) /\ ~(a = &0) /\ ~(b = &0)
    ==> (exists x q1 q2. x = u + q1 * a /\ x = v + q2 * b) by INTEGER_TAC;
|miz}));;

let INT_CHINESE_REMAINDER_USUAL = Miz3_inline.prove
 (`!a b u v. coprime(a,b) ==> ?x. (x == u) (mod a) /\ (x == v) (mod b)`,
  ("@binding:Library/integer.ml:565:4:INT_CHINESE_REMAINDER_USUAL:0", {miz|forall a b u v.
    coprime (a,b) ==> (exists x. (x == u) (mod a) /\ (x == v) (mod b)) by INTEGER_TAC;
|miz}));;

let INT_COPRIME_DIVISORS = Miz3_inline.prove
 (`!a b d e. d divides a /\ e divides b /\ coprime(a,b) ==> coprime(d,e)`,
  ("@binding:Library/integer.ml:569:4:INT_COPRIME_DIVISORS:0", {miz|forall a b d e.
    d divides a /\ e divides b /\ coprime (a,b) ==> coprime (d,e) by INTEGER_TAC;
|miz}));;

let INT_COPRIME_LNEG = Miz3_inline.prove
 (`!a b. coprime(--a,b) <=> coprime(a,b)`,
  ("@binding:Library/integer.ml:573:4:INT_COPRIME_LNEG:0", {miz|forall a b. coprime (--a,b) <=> coprime (a,b) by INTEGER_TAC;
|miz}));;

let INT_COPRIME_RNEG = Miz3_inline.prove
 (`!a b. coprime(a,--b) <=> coprime(a,b)`,
  ("@binding:Library/integer.ml:577:4:INT_COPRIME_RNEG:0", {miz|forall a b. coprime (a,--b) <=> coprime (a,b) by INTEGER_TAC;
|miz}));;

let INT_COPRIME_NEG = Miz3_inline.prove
 (`(!a b. coprime(--a,b) <=> coprime(a,b)) /\
   (!a b. coprime(a,--b) <=> coprime(a,b))`,
  ("@binding:Library/integer.ml:581:4:INT_COPRIME_NEG:0", {miz|(forall a b. coprime (--a,b) <=> coprime (a,b)) /\
(forall a b. coprime (a,--b) <=> coprime (a,b)) by INTEGER_TAC;
|miz}));;

let INT_COPRIME_LABS = Miz3_inline.prove
 (`!a b. coprime(abs a,b) <=> coprime(a,b)`,
  ("@binding:Library/integer.ml:586:4:INT_COPRIME_LABS:0", {miz|forall a b. coprime (abs a,b) <=> coprime (a,b) by (REWRITE_TAC [INT_ABS] THEN MESON_TAC [INT_COPRIME_LNEG]);
|miz}));;

let INT_COPRIME_RABS = Miz3_inline.prove
 (`!a b. coprime(a,abs b) <=> coprime(a,b)`,
  ("@binding:Library/integer.ml:590:4:INT_COPRIME_RABS:0", {miz|forall a b. coprime (a,abs b) <=> coprime (a,b) by (REWRITE_TAC [INT_ABS] THEN MESON_TAC [INT_COPRIME_RNEG]);
|miz}));;

let INT_COPRIME_ABS = Miz3_inline.prove
 (`(!a b. coprime(abs a,b) <=> coprime(a,b)) /\
   (!a b. coprime(a,abs b) <=> coprime(a,b))`,
  ("@binding:Library/integer.ml:594:4:INT_COPRIME_ABS:0", {miz|(forall a b. coprime (abs a,b) <=> coprime (a,b)) /\
(forall a b. coprime (a,abs b) <=> coprime (a,b)) by REWRITE_TAC [INT_COPRIME_LABS; INT_COPRIME_RABS];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* More lemmas about congruences.                                            *)
(* ------------------------------------------------------------------------- *)

let INT_CONG_MOD_0 = Miz3_inline.prove
 (`!x y. (x == y) (mod &0) <=> (x = y)`,
  ("@binding:Library/integer.ml:603:4:INT_CONG_MOD_0:0", {miz|forall x y. (x == y) (mod &0) <=> x = y by INTEGER_TAC;
|miz}));;

let INT_CONG_MOD_1 = Miz3_inline.prove
 (`!x y. (x == y) (mod &1)`,
  ("@binding:Library/integer.ml:607:4:INT_CONG_MOD_1:0", {miz|forall x y. (x == y) (mod &1) by INTEGER_TAC;
|miz}));;

let INT_CONG = Miz3_inline.prove
 (`!x y n. (x == y) (mod n) <=> n divides (x - y)`,
  ("@binding:Library/integer.ml:611:4:INT_CONG:0", {miz|forall x y n. (x == y) (mod n) <=> n divides x - y by INTEGER_TAC;
|miz}));;

let INT_CONG_MOD_ABS = Miz3_inline.prove
 (`!a b n:int. (a == b) (mod (abs n)) <=> (a == b) (mod n)`,
  ("@binding:Library/integer.ml:615:4:INT_CONG_MOD_ABS:0", {miz|forall a b n. (a == b) (mod abs n) <=> (a == b) (mod n) by REWRITE_TAC [INT_CONG; INT_DIVIDES_LABS];
|miz}));;

let INT_CONG_MUL_LCANCEL = Miz3_inline.prove
 (`!a n x y. coprime(a,n) /\ (a * x == a * y) (mod n) ==> (x == y) (mod n)`,
  ("@binding:Library/integer.ml:619:4:INT_CONG_MUL_LCANCEL:0", {miz|forall a n x y.
    coprime (a,n) /\ (a * x == a * y) (mod n) ==> (x == y) (mod n) by INTEGER_TAC;
|miz}));;

let INT_CONG_MUL_RCANCEL = Miz3_inline.prove
 (`!a n x y. coprime(a,n) /\ (x * a == y * a) (mod n) ==> (x == y) (mod n)`,
  ("@binding:Library/integer.ml:623:4:INT_CONG_MUL_RCANCEL:0", {miz|forall a n x y.
    coprime (a,n) /\ (x * a == y * a) (mod n) ==> (x == y) (mod n) by INTEGER_TAC;
|miz}));;

let INT_CONG_MULT_LCANCEL_ALL = (Miz3_inline.theorem "@binding:Library/integer.ml:627:4:INT_CONG_MULT_LCANCEL_ALL:0" {miz|forall a x y n.
    (a * x == a * y) (mod (a * n)) <=> a = &0 \/ (x == y) (mod n) by INTEGER_RULE;
|miz});;

let INT_CONG_LMUL = (Miz3_inline.theorem "@binding:Library/integer.ml:631:4:INT_CONG_LMUL:0" {miz|forall a x y n. (x == y) (mod n) ==> (a * x == a * y) (mod n) by INTEGER_RULE;
|miz});;

let INT_CONG_RMUL = (Miz3_inline.theorem "@binding:Library/integer.ml:634:4:INT_CONG_RMUL:0" {miz|forall x y a n. (x == y) (mod n) ==> (x * a == y * a) (mod n) by INTEGER_RULE;
|miz});;

let INT_CONG_REFL = Miz3_inline.prove
 (`!x n. (x == x) (mod n)`,
  ("@binding:Library/integer.ml:637:4:INT_CONG_REFL:0", {miz|forall x n. (x == x) (mod n) by INTEGER_TAC;
|miz}));;

let INT_EQ_IMP_CONG = Miz3_inline.prove
 (`!a b n. a = b ==> (a == b) (mod n)`,
  ("@binding:Library/integer.ml:641:4:INT_EQ_IMP_CONG:0", {miz|forall a b n. a = b ==> (a == b) (mod n) by INTEGER_TAC;
|miz}));;

let INT_CONG_SYM = Miz3_inline.prove
 (`!x y n. (x == y) (mod n) <=> (y == x) (mod n)`,
  ("@binding:Library/integer.ml:645:4:INT_CONG_SYM:0", {miz|forall x y n. (x == y) (mod n) <=> (y == x) (mod n) by INTEGER_TAC;
|miz}));;

let INT_CONG_TRANS = Miz3_inline.prove
 (`!x y z n. (x == y) (mod n) /\ (y == z) (mod n) ==> (x == z) (mod n)`,
  ("@binding:Library/integer.ml:649:4:INT_CONG_TRANS:0", {miz|forall x y z n.
    (x == y) (mod n) /\ (y == z) (mod n) ==> (x == z) (mod n) by INTEGER_TAC;
|miz}));;

let INT_CONG_ADD = Miz3_inline.prove
 (`!x x' y y'.
     (x == x') (mod n) /\ (y == y') (mod n) ==> (x + y == x' + y') (mod n)`,
  ("@binding:Library/integer.ml:653:4:INT_CONG_ADD:0", {miz|parameter n be int;
forall x x' y y'.
    (x == x') (mod n) /\ (y == y') (mod n)
    ==> (x + y == x' + y') (mod n) by INTEGER_TAC;
|miz}));;

let INT_CONG_SUB = Miz3_inline.prove
 (`!x x' y y'.
     (x == x') (mod n) /\ (y == y') (mod n) ==> (x - y == x' - y') (mod n)`,
  ("@binding:Library/integer.ml:658:4:INT_CONG_SUB:0", {miz|parameter n be int;
forall x x' y y'.
    (x == x') (mod n) /\ (y == y') (mod n)
    ==> (x - y == x' - y') (mod n) by INTEGER_TAC;
|miz}));;

let INT_CONG_MUL = Miz3_inline.prove
 (`!x x' y y'.
     (x == x') (mod n) /\ (y == y') (mod n) ==> (x * y == x' * y') (mod n)`,
  ("@binding:Library/integer.ml:663:4:INT_CONG_MUL:0", {miz|parameter n be int;
forall x x' y y'.
    (x == x') (mod n) /\ (y == y') (mod n)
    ==> (x * y == x' * y') (mod n) by INTEGER_TAC;
|miz}));;

let INT_CONG_POW = Miz3_inline.prove
 (`!n k x y. (x == y) (mod n) ==> (x pow k == y pow k) (mod n)`,
  ("@binding:Library/integer.ml:668:4:INT_CONG_POW:0", {miz|forall n k x y. (x == y) (mod n) ==> (x pow k == y pow k) (mod n)
proof
  let n be int;
  forall x y. (x == y) (mod n) ==> (x pow 0 == y pow 0) (mod n) [base] by ASM_SIMP_TAC [INT_CONG_MUL; INT_POW; INT_CONG_REFL];
  now [step]
    let k be num;
    assume forall x y. (x == y) (mod n) ==> (x pow k == y pow k) (mod n) [hyp];
    thus forall x y. (x == y) (mod n) ==> (x pow SUC k == y pow SUC k) (mod n) by ASM_SIMP_TAC [INT_CONG_MUL; INT_POW; INT_CONG_REFL], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let INT_CONG_MUL_1 = Miz3_inline.prove
 (`!n x y:int.
        (x == &1) (mod n) /\ (y == &1) (mod n)
        ==> (x * y == &1) (mod n)`,
  ("@binding:Library/integer.ml:673:4:INT_CONG_MUL_1:0", {miz|forall n x y.
    (x == &1) (mod n) /\ (y == &1) (mod n) ==> (x * y == &1) (mod n) by MESON_TAC [INT_CONG_MUL; INT_MUL_LID];
|miz}));;

let INT_CONG_POW_1 = Miz3_inline.prove
 (`!a k n:int. (a == &1) (mod n) ==> (a pow k == &1) (mod n)`,
  ("@binding:Library/integer.ml:679:4:INT_CONG_POW_1:0", {miz|forall a k n. (a == &1) (mod n) ==> (a pow k == &1) (mod n) by MESON_TAC [INT_CONG_POW; INT_POW_ONE];
|miz}));;

let INT_CONG_MUL_LCANCEL_EQ = Miz3_inline.prove
 (`!a n x y. coprime(a,n) ==> ((a * x == a * y) (mod n) <=> (x == y) (mod n))`,
  ("@binding:Library/integer.ml:683:4:INT_CONG_MUL_LCANCEL_EQ:0", {miz|forall a n x y.
    coprime (a,n) ==> ((a * x == a * y) (mod n) <=> (x == y) (mod n)) by INTEGER_TAC;
|miz}));;

let INT_CONG_MUL_RCANCEL_EQ = Miz3_inline.prove
 (`!a n x y. coprime(a,n) ==> ((x * a == y * a) (mod n) <=> (x == y) (mod n))`,
  ("@binding:Library/integer.ml:687:4:INT_CONG_MUL_RCANCEL_EQ:0", {miz|forall a n x y.
    coprime (a,n) ==> ((x * a == y * a) (mod n) <=> (x == y) (mod n)) by INTEGER_TAC;
|miz}));;

let INT_CONG_ADD_LCANCEL_EQ = Miz3_inline.prove
 (`!a n x y. (a + x == a + y) (mod n) <=> (x == y) (mod n)`,
  ("@binding:Library/integer.ml:691:4:INT_CONG_ADD_LCANCEL_EQ:0", {miz|forall a n x y. (a + x == a + y) (mod n) <=> (x == y) (mod n) by INTEGER_TAC;
|miz}));;

let INT_CONG_ADD_RCANCEL_EQ = Miz3_inline.prove
 (`!a n x y. (x + a == y + a) (mod n) <=> (x == y) (mod n)`,
  ("@binding:Library/integer.ml:695:4:INT_CONG_ADD_RCANCEL_EQ:0", {miz|forall a n x y. (x + a == y + a) (mod n) <=> (x == y) (mod n) by INTEGER_TAC;
|miz}));;

let INT_CONG_ADD_RCANCEL = Miz3_inline.prove
 (`!a n x y. (x + a == y + a) (mod n) ==> (x == y) (mod n)`,
  ("@binding:Library/integer.ml:699:4:INT_CONG_ADD_RCANCEL:0", {miz|forall a n x y. (x + a == y + a) (mod n) ==> (x == y) (mod n) by INTEGER_TAC;
|miz}));;

let INT_CONG_ADD_LCANCEL = Miz3_inline.prove
 (`!a n x y. (a + x == a + y) (mod n) ==> (x == y) (mod n)`,
  ("@binding:Library/integer.ml:703:4:INT_CONG_ADD_LCANCEL:0", {miz|forall a n x y. (a + x == a + y) (mod n) ==> (x == y) (mod n) by INTEGER_TAC;
|miz}));;

let INT_CONG_ADD_LCANCEL_EQ_0 = Miz3_inline.prove
 (`!a n x y. (a + x == a) (mod n) <=> (x == &0) (mod n)`,
  ("@binding:Library/integer.ml:707:4:INT_CONG_ADD_LCANCEL_EQ_0:0", {miz|!a n x (y:?148340). ((a + x == a) (mod n) <=> (x == &0) (mod n)) by INTEGER_TAC;
|miz}));;

let INT_CONG_ADD_RCANCEL_EQ_0 = Miz3_inline.prove
 (`!a n x y. (x + a == a) (mod n) <=> (x == &0) (mod n)`,
  ("@binding:Library/integer.ml:711:4:INT_CONG_ADD_RCANCEL_EQ_0:0", {miz|!a n x (y:?148376). ((x + a == a) (mod n) <=> (x == &0) (mod n)) by INTEGER_TAC;
|miz}));;

let INT_CONG_INT_DIVIDES_MODULUS = Miz3_inline.prove
 (`!x y m n. (x == y) (mod m) /\ n divides m ==> (x == y) (mod n)`,
  ("@binding:Library/integer.ml:715:4:INT_CONG_INT_DIVIDES_MODULUS:0", {miz|forall x y m n. (x == y) (mod m) /\ n divides m ==> (x == y) (mod n) by INTEGER_TAC;
|miz}));;

let INT_CONG_0_DIVIDES = Miz3_inline.prove
 (`!n x. (x == &0) (mod n) <=> n divides x`,
  ("@binding:Library/integer.ml:719:4:INT_CONG_0_DIVIDES:0", {miz|forall n x. (x == &0) (mod n) <=> n divides x by INTEGER_TAC;
|miz}));;

let INT_CONG_1_DIVIDES = Miz3_inline.prove
 (`!n x. (x == &1) (mod n) ==> n divides (x - &1)`,
  ("@binding:Library/integer.ml:723:4:INT_CONG_1_DIVIDES:0", {miz|forall n x. (x == &1) (mod n) ==> n divides x - &1 by INTEGER_TAC;
|miz}));;

let INT_CONG_DIVIDES = Miz3_inline.prove
 (`!x y n. (x == y) (mod n) ==> (n divides x <=> n divides y)`,
  ("@binding:Library/integer.ml:727:4:INT_CONG_DIVIDES:0", {miz|forall x y n. (x == y) (mod n) ==> (n divides x <=> n divides y) by INTEGER_TAC;
|miz}));;

let INT_CONG_COPRIME = Miz3_inline.prove
 (`!x y n. (x == y) (mod n) ==> (coprime(n,x) <=> coprime(n,y))`,
  ("@binding:Library/integer.ml:731:4:INT_CONG_COPRIME:0", {miz|forall x y n. (x == y) (mod n) ==> (coprime (n,x) <=> coprime (n,y)) by INTEGER_TAC;
|miz}));;

let INT_COPRIME_RREM = Miz3_inline.prove
 (`!m n. coprime(m,n rem m) <=> coprime(m,n)`,
  ("@binding:Library/integer.ml:735:4:INT_COPRIME_RREM:0", {miz|forall m n. coprime (m,n rem m) <=> coprime (m,n) by MESON_TAC [INT_CONG_COPRIME; INT_CONG_RREM; INT_CONG_REFL];
|miz}));;

let INT_COPRIME_LREM = Miz3_inline.prove
 (`!a b. coprime(a rem n,n) <=> coprime(a,n)`,
  ("@binding:Library/integer.ml:739:4:INT_COPRIME_LREM:0", {miz|parameter n be int;
!a (b:?148578). (coprime (a rem n,n) <=> coprime (a,n)) by MESON_TAC [INT_COPRIME_RREM; INT_COPRIME_SYM];
|miz}));;

let INT_CONG_GCD_RIGHT = Miz3_inline.prove
 (`!x y n. (x == y) (mod n) ==> gcd(n,x) = gcd(n,y)`,
  ("@binding:Library/integer.ml:743:4:INT_CONG_GCD_RIGHT:0", {miz|forall x y n. (x == y) (mod n) ==> gcd (n,x) = gcd (n,y) by (REWRITE_TAC [INT_GCD_UNIQUE; INT_GCD_POS] THEN INTEGER_TAC);
|miz}));;

let INT_CONG_GCD_LEFT = Miz3_inline.prove
 (`!x y n. (x == y) (mod n) ==> gcd(x,n) = gcd(y,n)`,
  ("@binding:Library/integer.ml:747:4:INT_CONG_GCD_LEFT:0", {miz|forall x y n. (x == y) (mod n) ==> gcd (x,n) = gcd (y,n) by (REWRITE_TAC [INT_GCD_UNIQUE; INT_GCD_POS] THEN INTEGER_TAC);
|miz}));;

let INT_CONG_TO_1 = Miz3_inline.prove
 (`!a n. (a == &1) (mod n) <=> ?m. a = &1 + m * n`,
  ("@binding:Library/integer.ml:751:4:INT_CONG_TO_1:0", {miz|forall a n. (a == &1) (mod n) <=> (exists m. a = &1 + m * n) by INTEGER_TAC;
|miz}));;

let INT_CONG_SOLVE = Miz3_inline.prove
 (`!a b n. coprime(a,n) ==> ?x. (a * x == b) (mod n)`,
  ("@binding:Library/integer.ml:755:4:INT_CONG_SOLVE:0", {miz|forall a b n. coprime (a,n) ==> (exists x. (a * x == b) (mod n)) by INTEGER_TAC;
|miz}));;

let INT_CONG_SOLVE_EQ = Miz3_inline.prove
 (`!n a b:int. (?x. (a * x == b) (mod n)) <=> gcd(a,n) divides b`,
  ("@binding:Library/integer.ml:759:4:INT_CONG_SOLVE_EQ:0", {miz|forall n a b. (exists x. (a * x == b) (mod n)) <=> gcd (a,n) divides b by INTEGER_TAC;
|miz}));;

let INT_CONG_SOLVE_UNIQUE = Miz3_inline.prove
 (`!a b n. coprime(a,n)
           ==> !x y. (a * x == b) (mod n) /\ (a * y == b) (mod n)
                     ==> (x == y) (mod n)`,
  ("@binding:Library/integer.ml:763:4:INT_CONG_SOLVE_UNIQUE:0", {miz|!a b n. (coprime (a,n)
==> (forall x y.
         (a * x == b) (mod n) /\ (a * y == b) (mod n)
         ==> (x == y) (mod n))) by INTEGER_TAC;
|miz}));;

let INT_CONG_CHINESE = Miz3_inline.prove
 (`coprime(a,b) /\ (x == y) (mod a) /\ (x == y) (mod b)
   ==> (x == y) (mod (a * b))`,
  ("@binding:Library/integer.ml:769:4:INT_CONG_CHINESE:0", {miz|parameter x y a b be int;
coprime (a,b) /\ (x == y) (mod a) /\ (x == y) (mod b)
==> (x == y) (mod (a * b)) by INTEGER_TAC;
|miz}));;

let INT_CHINESE_REMAINDER_COPRIME = Miz3_inline.prove
 (`!a b m n.
        coprime(a,b) /\ ~(a = &0) /\ ~(b = &0) /\ coprime(m,a) /\ coprime(n,b)
        ==> ?x. coprime(x,a * b) /\
                (x == m) (mod a) /\ (x == n) (mod b)`,
  ("@binding:Library/integer.ml:774:4:INT_CHINESE_REMAINDER_COPRIME:0", {miz|!a b m n. (coprime (a,b) /\
~(a = &0) /\
~(b = &0) /\
coprime (m,a) /\
coprime (n,b)
==> (exists x.
         coprime (x,a * b) /\ (x == m) (mod a) /\ (x == n) (mod b))) by INTEGER_TAC;
|miz}));;

let INT_CHINESE_REMAINDER_COPRIME_UNIQUE = Miz3_inline.prove
 (`!a b m n x y.
        coprime(a,b) /\
        (x == m) (mod a) /\ (x == n) (mod b) /\
        (y == m) (mod a) /\ (y == n) (mod b)
        ==> (x == y) (mod (a * b))`,
  ("@binding:Library/integer.ml:781:4:INT_CHINESE_REMAINDER_COPRIME_UNIQUE:0", {miz|forall a b m n x y.
    coprime (a,b) /\
    (x == m) (mod a) /\
    (x == n) (mod b) /\
    (y == m) (mod a) /\
    (y == n) (mod b)
    ==> (x == y) (mod (a * b)) by INTEGER_TAC;
|miz}));;

let SOLVABLE_GCD = Miz3_inline.prove
 (`!a b n. gcd(a,n) divides b ==> ?x. (a * x == b) (mod n)`,
  ("@binding:Library/integer.ml:789:4:SOLVABLE_GCD:0", {miz|forall a b n. gcd (a,n) divides b ==> (exists x. (a * x == b) (mod n)) by INTEGER_TAC;
|miz}));;

let INT_LINEAR_CONG_POS = Miz3_inline.prove
 (`!n a x:int. ~(n = &0) ==> ?y. &0 <= y /\ (a * x == a * y) (mod n)`,
  ("@binding:Library/integer.ml:793:4:INT_LINEAR_CONG_POS:0", {miz|forall n a x.
    ~(n = &0) ==> (exists y. &0 <= y /\ (a * x == a * y) (mod n))
proof
  let n a x be int;
  assume ~(n = &0) [hyp];
  take x + abs (x * n);
  thus &0 <= x + abs (x * n)
  proof
    &0 <= abs x /\ &1 <= abs n [sufficient4] by ASM_INT_ARITH_TAC, hyp;
    abs x * &1 <= abs x * abs n [sufficient3] by MATCH_MP_TAC INT_LE_LMUL, sufficient4;
    abs x * &1 <= abs (x * n) [sufficient2] by REWRITE_TAC [INT_ABS_MUL], sufficient3;
  qed by MATCH_MP_TAC (INT_ARITH `abs(x:int) * &1 <= y ==> &0 <= x + y`), sufficient2;
  thus (a * x == a * (x + abs (x * n))) (mod n)
  proof
    n divides abs (x * n) [sufficient] by (REWRITE_TAC [INT_DIVIDES_RABS] THEN INTEGER_TAC), hyp;
  qed by MATCH_MP_TAC
    (INTEGER_RULE
       `n divides y ==> (a * x:int == a * (x + y)) (mod n)`), sufficient;
end;
|miz}));;

let INT_CONG_SOLVE_POS = Miz3_inline.prove
 (`!a b n:int.
        coprime(a,n) /\ ~(n = &0 /\ abs a = &1)
        ==> ?x. &0 <= x /\ (a * x == b) (mod n)`,
  ("@binding:Library/integer.ml:803:4:INT_CONG_SOLVE_POS:0", {miz|!a b n.
    int_coprime (a,n) /\
    ~(n = (int_of_num 0) /\ int_abs a = (int_of_num 1))
    ==> (?x. int_le (int_of_num 0) x /\ (int_mul a x == b) (int_mod n)) [1]
proof
  let a b n be int;
  n = (int_of_num 0)
  ==> int_coprime (a,n) /\
      ~(n = (int_of_num 0) /\ int_abs a = (int_of_num 1))
  ==> (?x. int_le (int_of_num 0) x /\ (int_mul a x == b) (int_mod n)) [2]
  proof
    assume n = (int_of_num 0) [3];
    (a = (int_of_num 1) \/ a = int_neg (int_of_num 1)) /\
    ~(int_abs a = (int_of_num 1))
    ==> (?x.
    int_le (int_of_num 0) x /\
    (int_mul a x == b) (int_mod (int_of_num 0))) [4]
      by MIZ3_HOL_CONTEXT [""] (INT_ARITH_TAC),3;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_COPRIME_0; INT_DIVIDES_ONE]),3,4;
  ~(n = (int_of_num 0))
  ==> int_coprime (a,n) /\
      ~(n = (int_of_num 0) /\ int_abs a = (int_of_num 1))
  ==> (?x. int_le (int_of_num 0) x /\ (int_mul a x == b) (int_mod n)) [5]
  proof
    assume ~(n = (int_of_num 0)) [6];
    int_coprime (a,n)
    ==> (?x. int_le (int_of_num 0) x /\ (int_mul a x == b) (int_mod n)) [7] by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC
  [INT_LINEAR_CONG_POS; INT_CONG_SOLVE; INT_CONG_TRANS; INT_CONG_SYM]),6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_COPRIME_0; INT_DIVIDES_ONE]),6,7;
qed
  by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n:int = &0")),2,5;
|miz}));;

let INT_CONG_IMP_EQ = Miz3_inline.prove
 (`!x y n:int. abs(x - y) < n /\ (x == y) (mod n) ==> x = y`,
  ("@binding:Library/integer.ml:813:4:INT_CONG_IMP_EQ:0", {miz|forall x y n. abs (x - y) < n /\ (x == y) (mod n) ==> x = y
proof
  let x y n be int;
  now [sufficient]
    assume abs (x - y) < n [hyp];
    thus (x == y) (mod n) ==> x = y
    proof
      now [sufficient3]
        let q be int;
        assume abs (n * q) < n [hyp2];
        thus n * q = &0
        proof
          abs (n * q) < abs n * &1 [fact] by MATCH_MP
            (ARITH_RULE `abs(n * q) < n ==> abs(n * q) < abs n * &1`), hyp2;
          ~(n = &0) /\ ~(q = &0) ==> &0 <= abs n * (abs q - &1) [sufficient8]
          proof
            assume ~(n = &0) /\ ~(q = &0) [hyp3];
            &0 <= abs n /\ &0 <= abs q - &1 [sufficient9] by ASM_INT_ARITH_TAC, hyp3;
          qed by MATCH_MP_TAC INT_LE_MUL, sufficient9;
          ~(n = &0 \/ q = &0) ==> ~ ~(&0 <= abs n * (abs q - &1)) [sufficient7] by REWRITE_TAC [DE_MORGAN_THM], sufficient8;
          ~(&0 <= abs n * (abs q - &1)) ==> n = &0 \/ q = &0 [sufficient6] by ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM], sufficient7;
          abs n * abs q < abs n * &1 ==> n = &0 \/ q = &0 [sufficient5] by REWRITE_TAC
            [INT_ARITH
               `abs n * (q:int) < abs n * &1 <=> ~(&0 <= abs n * (q - &1))`], sufficient6;
          abs (n * q) < abs n * &1 ==> n * q = &0 [sufficient4] by REWRITE_TAC [INT_ABS_MUL; INT_ENTIRE], sufficient5;
        qed by MATCH_MP_TAC, sufficient4, fact;
      end;
      (exists d. x - y = n * d) ==> x - y = &0 [sufficient2] by DISCH_THEN (X_CHOOSE_THEN `q:int` SUBST_ALL_TAC), hyp, sufficient3;
    qed by ONCE_REWRITE_TAC [int_congruent; GSYM INT_SUB_0], sufficient2;
  end;
qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), sufficient;
|miz}));;

let INT_CONG_DIV = Miz3_inline.prove
 (`!m n a b.
        ~(m = &0) /\ (a == m * b) (mod (m * n)) ==> (a div m == b) (mod n)`,
  ("@binding:Library/integer.ml:827:4:INT_CONG_DIV:0", {miz|forall m n a b.
    ~(m = &0) /\ (a == m * b) (mod (m * n)) ==> (a div m == b) (mod n) by METIS_TAC [INT_CONG_DIV2; INT_DIV_MUL; INT_LT_LE];
|miz}));;

let INT_CONG_DIV_COPRIME = Miz3_inline.prove
 (`!m n a b:int.
        coprime(m,n) /\ m divides a /\ (a == m * b) (mod n)
        ==> (a div m == b) (mod n)`,
  ("@binding:Library/integer.ml:832:4:INT_CONG_DIV_COPRIME:0", {miz|!m n a b.
    int_coprime (m,n) /\
    int_divides m a /\
    (a == int_mul m b) (int_mod n)
    ==> (a div m == b) (int_mod n) [1]
proof
  !a m b n.
      int_coprime (m,n) /\
      int_divides m a /\
      (a == int_mul m b) (int_mod n)
      ==> (a div m == b) (int_mod n) [2]
  proof
    let a m b n be int;
    m = (int_of_num 0)
    ==> int_coprime (m,n) /\ int_divides m a /\ (a == int_mul m b) (int_mod n)
    ==> (a div m == b) (int_mod n) [3]
    proof
      assume m = (int_of_num 0) [4];
      int_divides n (int_of_num 1) /\
      int_divides (int_of_num 0) a /\
      (a == int_mul (int_of_num 0) b) (int_mod n)
      ==> (a div (int_of_num 0) == b) (int_mod n) [5]
        by MIZ3_HOL_CONTEXT [""] (INTEGER_TAC),4;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [INT_COPRIME_0; INT_CONG_MOD_1]),4,5;
    ~(m = (int_of_num 0))
    ==> int_coprime (m,n) /\ int_divides m a /\ (a == int_mul m b) (int_mod n)
    ==> (a div m == b) (int_mod n) [6]
    proof
      assume ~(m = (int_of_num 0)) [7];
      (a == int_mul m b) (int_mod n)
      ==> int_divides m a
      ==> int_coprime (m,n)
      ==> (a div m == b) (int_mod n) [8]
      proof
        assume (a == int_mul m b) (int_mod n) [9];
        assume int_divides m a [10];
        assume int_coprime (m,n) [11];
        ~(m = (int_of_num 0))
        ==> int_coprime (m,n)
        ==> int_divides m a
        ==> (a == int_mul m b) (int_mod n)
        ==> ~(m = (int_of_num 0)) /\
            (a == int_mul m b) (int_mod (int_mul m n)) [12]
          from CONV_TAC INTEGER_RULE;
        ~(m = (int_of_num 0)) /\
        (a == int_mul m b) (int_mod (int_mul m n)) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),7,11,10,9,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC INT_CONG_DIV),7,11,10,9,13;
    qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),7,8;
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
  ("@binding:Library/integer.ml:846:4:INT_CRT_STRONG:0", {miz|forall a1 a2 n1 n2.
    (a1 == a2) (mod gcd (n1,n2))
    ==> (exists x. (x == a1) (mod n1) /\ (x == a2) (mod n2)) by INTEGER_TAC;
|miz}));;

let INT_CRT_STRONG_IFF = Miz3_inline.prove
 (`!a1 a2 n1 n2:int.
        (?x. (x == a1) (mod n1) /\ (x == a2) (mod n2)) <=>
        (a1 == a2) (mod (gcd(n1,n2)))`,
  ("@binding:Library/integer.ml:852:4:INT_CRT_STRONG_IFF:0", {miz|forall a1 a2 n1 n2.
    (exists x. (x == a1) (mod n1) /\ (x == a2) (mod n2)) <=>
    (a1 == a2) (mod gcd (n1,n2)) by INTEGER_TAC;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Other miscellaneous lemmas.                                               *)
(* ------------------------------------------------------------------------- *)

let EVEN_SQUARE_MOD4 = Miz3_inline.prove
 (`((&2 * n) pow 2 == &0) (mod &4)`,
  ("@binding:Library/integer.ml:862:4:EVEN_SQUARE_MOD4:0", {miz|parameter n be int;
((&2 * n) pow 2 == &0) (mod &4) by INTEGER_TAC;
|miz}));;

let ODD_SQUARE_MOD4 = Miz3_inline.prove
 (`((&2 * n + &1) pow 2 == &1) (mod &4)`,
  ("@binding:Library/integer.ml:866:4:ODD_SQUARE_MOD4:0", {miz|parameter n be int;
((&2 * n + &1) pow 2 == &1) (mod &4) by INTEGER_TAC;
|miz}));;

let INT_DIVIDES_LE = Miz3_inline.prove
 (`!x y. x divides y ==> abs(x) <= abs(y) \/ y = &0`,
  ("@binding:Library/integer.ml:870:4:INT_DIVIDES_LE:0", {miz|!x y.
    int_divides x y
    ==> int_le (int_abs x) (int_abs y) \/ y = (int_of_num 0) [1]
proof
  !z x y.
      y = int_mul x z
      ==> int_le (int_abs x) (int_abs y) \/ y = (int_of_num 0) [2]
  proof
    let z x y be int;
    x = (int_of_num 0)
    ==> int_le (int_of_num 0)
    (int_mul (int_abs x) (int_sub (int_abs z) (int_of_num 1))) \/
    x = (int_of_num 0) \/
    z = (int_of_num 0) [3]
    proof
      assume x = (int_of_num 0) [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),4;
    ~(x = (int_of_num 0))
    ==> int_le (int_of_num 0)
    (int_mul (int_abs x) (int_sub (int_abs z) (int_of_num 1))) \/
    x = (int_of_num 0) \/
    z = (int_of_num 0) [5]
    proof
      assume ~(x = (int_of_num 0)) [6];
      z = (int_of_num 0)
      ==> int_le (int_of_num 0)
          (int_mul (int_abs x) (int_sub (int_abs z) (int_of_num 1))) \/
          z = (int_of_num 0) [7]
      proof
        assume z = (int_of_num 0) [8];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),6,8;
      ~(z = (int_of_num 0))
      ==> int_le (int_of_num 0)
          (int_mul (int_abs x) (int_sub (int_abs z) (int_of_num 1))) \/
          z = (int_of_num 0) [9]
      proof
        assume ~(z = (int_of_num 0)) [10];
        int_le (int_of_num 0) (int_abs x) /\
        int_le (int_of_num 0) (int_sub (int_abs z) (int_of_num 1)) [11]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_INT_ARITH_TAC),6,10;
        int_le (int_of_num 0)
        (int_mul (int_abs x) (int_sub (int_abs z) (int_of_num 1))) [12]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC INT_LE_MUL),6,10,11;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),6,10,12;
      int_le (int_of_num 0)
      (int_mul (int_abs x) (int_sub (int_abs z) (int_of_num 1))) \/
      z = (int_of_num 0) [13]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "z = &0")),6,7,9;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),6,13;
    int_le (int_of_num 0)
    (int_mul (int_abs x) (int_sub (int_abs z) (int_of_num 1))) \/
    x = (int_of_num 0) \/
    z = (int_of_num 0) [14]
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "x = &0")),3,5;
    int_le (int_abs x) (int_mul (int_abs x) (int_abs z)) \/
    x = (int_of_num 0) \/
    z = (int_of_num 0) [15]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_ARITH (parse_term "x <= x * z <=> &0 <= x * (z - &1)")]),14;
    int_le (int_abs x) (int_abs (int_mul x z)) \/ int_mul x z = (int_of_num 0) [16]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_ABS_MUL; INT_ENTIRE]),15;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN SUBST1_TAC),16;
  !x y x'.
      y = int_mul x x'
      ==> int_le (int_abs x) (int_abs y) \/ y = (int_of_num 0) [17] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "x:int"; parse_term "y:int"; parse_term "z:int"]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_divides; LEFT_IMP_EXISTS_THM]),17;
|miz}));;

let INT_DIVIDES_POW_LE = Miz3_inline.prove
 (`!p m n. &2 <= abs p ==> ((p pow m) divides (p pow n) <=> m <= n)`,
  ("@binding:Library/integer.ml:880:4:INT_DIVIDES_POW_LE:0", {miz|forall p m n. &2 <= abs p ==> (p pow m divides p pow n <=> m <= n)
proof
  let p be int;
  let m n be num;
  assume &2 <= abs p [hyp];
  p pow m divides p pow n ==> m <= n [forward]
  proof
    ~(m <= n) ==> ~(abs (p pow m) <= abs (p pow n)) [sufficient3] by (REWRITE_TAC [INT_NOT_LE; NOT_LE; INT_ABS_POW] THEN ASM_MESON_TAC [INT_POW_MONO_LT; ARITH_RULE `&2 <= x ==> &1 < x`]), hyp;
    abs (p pow m) <= abs (p pow n) ==> m <= n [sufficient2] by ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM], sufficient3;
    abs (p pow m) <= abs (p pow n) \/ p pow n = &0 ==> m <= n [sufficient] by ASM_SIMP_TAC
      [INT_POW_EQ_0; INT_ARITH `&2 <= abs p ==> ~(p = &0)`], hyp, sufficient2;
  qed by DISCH_THEN ((o) MP_TAC (MATCH_MP INT_DIVIDES_LE)), hyp, sufficient;
  m <= n ==> p pow m divides p pow n [backward] by (SIMP_TAC [LE_EXISTS; LEFT_IMP_EXISTS_THM; INT_POW_ADD] THEN INTEGER_TAC), hyp;
qed by EQ_TAC, forward, backward;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Integer primality / irreducibility.                                       *)
(* ------------------------------------------------------------------------- *)

let int_prime = new_definition
 `int_prime p <=> abs(p) > &1 /\
                  !x. x divides p ==> abs(x) = &1 \/ abs(x) = abs(p)`;;

let INT_PRIME_NEG = Miz3_inline.prove
 (`!p. int_prime(--p) <=> int_prime p`,
  ("@binding:Library/integer.ml:898:4:INT_PRIME_NEG:0", {miz|forall p. int_prime (--p) <=> int_prime p by REWRITE_TAC [int_prime; INT_DIVIDES_RNEG; INT_ABS_NEG];
|miz}));;

let INT_PRIME_ABS = Miz3_inline.prove
 (`!p. int_prime(abs p) <=> int_prime p`,
  ("@binding:Library/integer.ml:902:4:INT_PRIME_ABS:0", {miz|!p. int_prime (int_abs p) = int_prime p [1]
proof
  let p be int;
  int_le (int_of_num 0) p ==> int_prime p = int_prime p [2]
  proof
    assume int_le (int_of_num 0) p [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_PRIME_NEG]),3;
  ~int_le (int_of_num 0) p ==> int_prime (int_neg p) = int_prime p [4]
  proof
    assume ~int_le (int_of_num 0) p [5];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_PRIME_NEG]),5;
  int_prime (if int_le (int_of_num 0) p then p else int_neg p) =
  int_prime p [6] by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_ABS]),6;
|miz}));;

let INT_PRIME_GE_2 = Miz3_inline.prove
 (`!p. int_prime p ==> &2 <= abs(p)`,
  ("@binding:Library/integer.ml:907:4:INT_PRIME_GE_2:0", {miz|forall p. int_prime p ==> &2 <= abs p by (REWRITE_TAC [int_prime] THEN INT_ARITH_TAC);
|miz}));;

let INT_PRIME_0 = Miz3_inline.prove
 (`~(int_prime(&0))`,
  ("@binding:Library/integer.ml:911:4:INT_PRIME_0:0", {miz|~int_prime (&0) by (REWRITE_TAC [int_prime] THEN INT_ARITH_TAC);
|miz}));;

let INT_PRIME_1 = Miz3_inline.prove
 (`~(int_prime(&1))`,
  ("@binding:Library/integer.ml:915:4:INT_PRIME_1:0", {miz|~int_prime (&1) by (REWRITE_TAC [int_prime] THEN INT_ARITH_TAC);
|miz}));;

let INT_PRIME_2 = Miz3_inline.prove
 (`int_prime(&2)`,
  ("@binding:Library/integer.ml:919:4:INT_PRIME_2:0", {miz|int_prime (int_of_num 2) [1]
proof
  !x.
      int_divides x (int_of_num 2)
      ==> int_abs x = (int_of_num 1) \/ int_abs x = (int_of_num 2) [2]
  proof
    let x be int;
    x = (int_of_num 0)
    ==> int_divides x (int_of_num 2)
    ==> int_abs x = (int_of_num 1) \/ int_abs x = (int_of_num 2) [3]
    proof
      assume x = (int_of_num 0) [4];
      (int_of_num 2) = (int_of_num 0)
      ==> int_abs (int_of_num 0) = (int_of_num 1) \/
          int_abs (int_of_num 0) = (int_of_num 2) [5]
        by MIZ3_HOL_CONTEXT [""] (CONV_TAC INT_REDUCE_CONV),4;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_DIVIDES_ZERO]),4,5;
    ~(x = (int_of_num 0))
    ==> int_divides x (int_of_num 2)
    ==> int_abs x = (int_of_num 1) \/ int_abs x = (int_of_num 2) [6]
    proof
      assume ~(x = (int_of_num 0)) [7];
      int_le (int_abs x) (int_abs (int_of_num 2)) \/
      (int_of_num 2) = (int_of_num 0)
      ==> int_abs x = (int_of_num 1) \/ int_abs x = (int_of_num 2) [8]
        by MIZ3_HOL_CONTEXT [""] (ASM_INT_ARITH_TAC),7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP INT_DIVIDES_LE))),7,8;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "x = &0")),3,6;
  int_gt (int_abs (int_of_num 2)) (int_of_num 1) /\
  (!x.
       int_divides x (int_of_num 2)
       ==> int_abs x = (int_of_num 1) \/
           int_abs x = int_abs (int_of_num 2)) [9]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC INT_REDUCE_CONV),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_prime]),9;
|miz}));;

let INT_PRIME_FACTOR = Miz3_inline.prove
 (`!x. ~(abs x = &1) ==> ?p. int_prime p /\ p divides x`,
  ("@binding:Library/integer.ml:927:4:INT_PRIME_FACTOR:0", {miz|!x.
    ~(int_abs x = (int_of_num 1))
    ==> (?p. int_prime p /\ int_divides p x) [1]
proof
  !x.
      (!y.
           int_lt (int_abs y) (int_abs x)
           ==> ~(int_abs y = (int_of_num 1))
           ==> (?p. int_prime p /\ int_divides p y))
      ==> ~(int_abs x = (int_of_num 1))
      ==> (?p. int_prime p /\ int_divides p x) [2]
  proof
    let x be int;
    ~(int_abs x = (int_of_num 1))
    ==> (!y.
    int_lt (int_abs y) (int_abs x)
    ==> ~(int_abs y = (int_of_num 1))
    ==> (?p. int_prime p /\ int_divides p y))
    ==> (?p. int_prime p /\ int_divides p x) [3]
    proof
      assume ~(int_abs x = (int_of_num 1)) [4];
      assume !y.
                 int_lt (int_abs y) (int_abs x)
                 ==> ~(int_abs y = (int_of_num 1))
                 ==> (?p. int_prime p /\ int_divides p y) [5];
      int_prime x ==> (?p. int_prime p /\ int_divides p x) [6]
      proof
        assume int_prime x [7];
        (!y.
             int_lt (int_abs y) (int_abs x)
             ==> ~(int_abs y = (int_of_num 1))
             ==> (?p. int_prime p /\ int_divides p y))
        ==> ~(int_abs x = (int_of_num 1))
        ==> int_prime x
        ==> int_divides x x [8] from INTEGER_TAC;
        int_divides x x [9]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),5,4,7,8;
        int_prime x /\ int_divides x x [10]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,7,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "x:int")),5,4,7,10;
      ~int_prime x ==> (?p. int_prime p /\ int_divides p x) [11]
      proof
        assume ~int_prime x [12];
        x = (int_of_num 0) ==> (?p. int_prime p /\ int_divides p x) [13]
        proof
          assume x = (int_of_num 0) [14];
          int_prime (int_of_num 2) /\
          int_divides (int_of_num 2) (int_of_num 0) [15]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [INT_PRIME_2; INT_DIVIDES_0]),5,4,12,14;
          ?p. int_prime p /\ int_divides p (int_of_num 0) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&2")),5,4,12,14,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,12,14,16;
        ~(x = (int_of_num 0)) ==> (?p. int_prime p /\ int_divides p x) [17]
        proof
          assume ~(x = (int_of_num 0)) [18];
          !y.
              ~(int_abs y = int_abs x)
              ==> ~(int_abs y = (int_of_num 1))
              ==> int_divides y x
              ==> (?p. int_prime p /\ int_divides p x) [19]
          proof
            let y be int;
            assume ~(int_abs y = int_abs x) [20];
            assume ~(int_abs y = (int_of_num 1)) [21];
            assume int_divides y x [22];
            int_le (int_abs y) (int_abs x) \/ x = (int_of_num 0)
            ==> int_lt (int_abs y) (int_abs x) [23]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_INT_ARITH_TAC),4,18,21,20;
            int_lt (int_abs y) (int_abs x) [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (MATCH_MP INT_DIVIDES_LE))),4,18,22,21,20,23;
            !p.
                int_prime p /\ int_divides p y
                ==> int_prime p /\ int_divides p x [25]
            proof
              let p be int;
              int_divides y x
              ==> int_prime p /\ int_divides p y
              ==> int_divides p x [26]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (INTEGER_TAC),4,18,21,20;
              int_prime p /\ int_divides p y ==> int_divides p x [27]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "y divides x")),4,18,22,21,20,26;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC []),4,18,22,21,20,27;
            (?p. int_prime p /\ int_divides p y)
            ==> (?p. int_prime p /\ int_divides p x) [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),4,18,22,21,20,25;
            (int_lt (int_abs y) (int_abs x)
             ==> (?p. int_prime p /\ int_divides p y))
            ==> (?p. int_prime p /\ int_divides p x) [29]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ANTS_TAC),4,18,22,21,20,24,28;
            (int_lt (int_abs y) (int_abs x)
             ==> ~(int_abs y = (int_of_num 1))
             ==> (?p. int_prime p /\ int_divides p y))
            ==> (?p. int_prime p /\ int_divides p x) [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,18,22,21,20,29;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "y:int")))),5,4,18,22,21,20,30;
          (?x'.
               int_divides x' x /\
               ~(int_abs x' = (int_of_num 1)) /\
               ~(int_abs x' = int_abs x))
          ==> (?p. int_prime p /\ int_divides p x) [31]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "y:int") STRIP_ASSUME_TAC)),5,4,18,19;
          ~(!x'.
                int_divides x' x
                ==> int_abs x' = (int_of_num 1) \/
                    int_abs x' = int_abs x)
          ==> (?p. int_prime p /\ int_divides p x) [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [NOT_FORALL_THM; NOT_IMP; DE_MORGAN_THM]),5,4,18,31;
          ~(int_gt (int_abs x) (int_of_num 1) /\
            (!x'.
                 int_divides x' x
                 ==> int_abs x' = (int_of_num 1) \/
                     int_abs x' = int_abs x))
          ==> (?p. int_prime p /\ int_divides p x) [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC
  [INT_ARITH (parse_term "~(x = &0) /\\ ~(abs x = &1) ==> abs x > &1")]),5,4,18,32;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [int_prime]))),5,4,12,18,33;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "x = &0")),5,4,12,13,17;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "int_prime x")),5,4,6,11;
  qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),3;
  (!x. int_le (int_of_num 0) (int_abs x)) /\
  (!x.
       (!y.
            int_lt (int_abs y) (int_abs x)
            ==> ~(int_abs y = (int_of_num 1))
            ==> (?p. int_prime p /\ int_divides p y))
       ==> ~(int_abs x = (int_of_num 1))
       ==> (?p. int_prime p /\ int_divides p x)) [34]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_ABS_POS]),2;
  ?m.
      (!x. int_le (int_of_num 0) (m x)) /\
      (!x.
           (!y.
                int_lt (m y) (m x)
                ==> ~(int_abs y = (int_of_num 1))
                ==> (?p. int_prime p /\ int_divides p y))
           ==> ~(int_abs x = (int_of_num 1))
           ==> (?p. int_prime p /\ int_divides p x)) [35]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "abs")),34;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC WF_INT_MEASURE),35;
|miz}));;

let INT_PRIME_FACTOR_LT = Miz3_inline.prove
 (`!n m p. int_prime(p) /\ ~(n = &0) /\ n = p * m ==> abs m < abs n`,
  ("@binding:Library/integer.ml:948:4:INT_PRIME_FACTOR_LT:0", {miz|!n m p.
    int_prime p /\ ~(n = (int_of_num 0)) /\ n = int_mul p m
    ==> int_lt (int_abs m) (int_abs n) [1]
proof
  !p m n.
      n = int_mul p m
      ==> ~(n = (int_of_num 0))
      ==> int_prime p
      ==> int_lt (int_abs m) (int_abs n) [2]
  proof
    let p m n be int;
    assume n = int_mul p m [3];
    assume ~(n = (int_of_num 0)) [4];
    assume int_prime p [5];
    m = (int_of_num 0)
    ==> ~(n = (int_of_num 0))
    ==> int_lt (int_of_num 0) (int_abs m) /\
    int_lt (int_of_num 0) (int_sub (int_abs p) (int_of_num 1)) [6]
    proof
      assume m = (int_of_num 0) [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [INT_MUL_RZERO]),5,3,7;
    ~(m = (int_of_num 0))
    ==> ~(n = (int_of_num 0))
    ==> int_lt (int_of_num 0) (int_abs m) /\
    int_lt (int_of_num 0) (int_sub (int_abs p) (int_of_num 1)) [8]
    proof
      assume ~(m = (int_of_num 0)) [9];
      int_lt (int_of_num 0) (int_abs m) [10]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_INT_ARITH_TAC),5,3,9;
      int_le (int_of_num 2) (int_abs p)
      ==> int_lt (int_of_num 0) (int_sub (int_abs p) (int_of_num 1)) [11]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (INT_ARITH_TAC),5,3,9;
      int_lt (int_of_num 0) (int_sub (int_abs p) (int_of_num 1)) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP INT_PRIME_GE_2))),5,3,9,11;
      int_lt (int_of_num 0) (int_abs m) /\
      int_lt (int_of_num 0) (int_sub (int_abs p) (int_of_num 1)) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),5,3,9,10,12;
      ~(int_mul p m = (int_of_num 0))
      ==> int_lt (int_of_num 0) (int_abs m) /\
          int_lt (int_of_num 0) (int_sub (int_abs p) (int_of_num 1)) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),5,3,9,13;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [INT_MUL_RZERO]),5,3,9,14;
    ~(n = (int_of_num 0))
    ==> int_lt (int_of_num 0) (int_abs m) /\
    int_lt (int_of_num 0) (int_sub (int_abs p) (int_of_num 1)) [15]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "m = &0")),5,3,6,8;
    int_lt (int_of_num 0) (int_abs m) /\
    int_lt (int_of_num 0) (int_sub (int_abs p) (int_of_num 1)) [16]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(n = &0)")),5,4,3,15;
    int_lt (int_of_num 0)
    (int_mul (int_abs m) (int_sub (int_abs p) (int_of_num 1))) [17]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC INT_LT_MUL),5,4,3,16;
    int_lt (int_abs m) (int_mul (int_abs p) (int_abs m)) [18]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (INT_ARITH (parse_term "&0 < m * (p - &1) ==> m < p * m"))),5,4,3,17;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [INT_ABS_MUL]),5,4,3,18;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let INT_PRIME_FACTOR_INDUCT = Miz3_inline.prove
 (`!P. P(&0) /\ P(&1) /\ P(-- &1) /\
       (!p n. int_prime p /\ ~(n = &0) /\ P n ==> P(p * n))
       ==> !n. P n`,
  ("@binding:Library/integer.ml:958:4:INT_PRIME_FACTOR_INDUCT:0", {miz|!P.
    P (int_of_num 0) /\
    P (int_of_num 1) /\
    P (int_neg (int_of_num 1)) /\
    (!p n.
         int_prime p /\ ~(n = (int_of_num 0)) /\ P n
         ==> P (int_mul p n))
    ==> (!n. P n) [1]
proof
  let P be int->bool;
  (!p n.
       int_prime p /\ ~(n = (int_of_num 0)) /\ P n ==> P (int_mul p n))
  ==> P (int_neg (int_of_num 1))
  ==> P (int_of_num 1)
  ==> P (int_of_num 0)
  ==> (!n. P n) [2]
  proof
    assume !p n.
               int_prime p /\ ~(n = (int_of_num 0)) /\ P n
               ==> P (int_mul p n) [3];
    assume P (int_neg (int_of_num 1)) [4];
    assume P (int_of_num 1) [5];
    assume P (int_of_num 0) [6];
    !n. (!y. int_lt (int_abs y) (int_abs n) ==> P y) ==> P n [7]
    proof
      let n be int;
      (!y. int_lt (int_abs y) (int_abs n) ==> P y) ==> P n [8]
      proof
        assume !y. int_lt (int_abs y) (int_abs n) ==> P y [9];
        n = (int_of_num 0) ==> P n [10]
        proof
          assume n = (int_of_num 0) [11];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,9,11;
        ~(n = (int_of_num 0)) ==> P n [12]
        proof
          assume ~(n = (int_of_num 0)) [13];
          int_abs n = (int_of_num 1) ==> P n [14]
          proof
            assume int_abs n = (int_of_num 1) [15];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [INT_ARITH (parse_term "abs x = &a <=> x = &a \\/ x = -- &a")]),6,5,4,3,9,13,15;
          ~(int_abs n = (int_of_num 1)) ==> P n [16]
          proof
            assume ~(int_abs n = (int_of_num 1)) [17];
            !p. int_divides p n ==> int_prime p ==> P n [18]
            proof
              let p be int;
              assume int_divides p n [19];
              assume int_prime p [20];
              !d.
                  int_prime p
                  ==> ~(int_abs (int_mul p d) = (int_of_num 1))
                  ==> ~(int_mul p d = (int_of_num 0))
                  ==> (!y.
                           int_lt (int_abs y) (int_abs (int_mul p d))
                           ==> P y)
                  ==> P (int_mul p d) [21]
              proof
                let d be int;
                assume int_prime p [22];
                assume ~(int_abs (int_mul p d) = (int_of_num 1)) [23];
                assume ~(int_mul p d = (int_of_num 0)) [24];
                assume !y.
                           int_lt (int_abs y) (int_abs (int_mul p d))
                           ==> P y [25];
                int_prime p
                ==> ~(int_abs (int_mul p d) = (int_of_num 1))
                ==> ~(p = (int_of_num 0)) /\ ~(d = (int_of_num 0))
                ==> (int_prime p /\ ~(d = (int_of_num 0)) /\ P d
                     ==> P (int_mul p d))
                ==> P (int_mul p d) [26]
                proof
                  assume int_prime p [27];
                  assume ~(int_abs (int_mul p d) = (int_of_num 1)) [28];
                  assume ~(p = (int_of_num 0)) /\ ~(d = (int_of_num 0)) [29];
                  int_lt (int_abs d) (int_abs (int_mul p d)) [30]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [INT_PRIME_FACTOR_LT; INT_ENTIRE]),6,5,4,29,28,27;
                  P d [31]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),6,5,4,25,29,28,27,30;
                  int_prime p /\ ~(d = (int_of_num 0)) /\ P d [32]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,25,29,28,27,31;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),6,5,4,25,29,28,27,32;
                (int_prime p /\ ~(d = (int_of_num 0)) /\ P d
                 ==> P (int_mul p d))
                ==> P (int_mul p d) [33]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [INT_ENTIRE; DE_MORGAN_THM])),6,5,4,25,24,23,22,26;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPECL [parse_term "p:int"; parse_term "d:int"]))),6,5,4,3,25,24,23,22,33;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "d:int") SUBST_ALL_TAC)
     (GEN_REWRITE_RULE I [int_divides]))),6,5,4,3,9,13,17,20,19,21;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "p:int") STRIP_ASSUME_TAC)
     (MATCH_MP INT_PRIME_FACTOR))),6,5,4,3,9,13,17,18;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "abs n = &1")),6,5,4,3,9,13,14,16;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "n = &0")),6,5,4,3,9,10,12;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_TAC),6,5,4,3,8;
    (!n. int_le (int_of_num 0) (int_abs n)) /\
    (!n. (!y. int_lt (int_abs y) (int_abs n) ==> P y) ==> P n) [34]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [INT_ABS_POS]),6,5,4,3,7;
    ?m.
    (!n. int_le (int_of_num 0) (m n)) /\
    (!n. (!y. int_lt (m y) (m n) ==> P y) ==> P n) [35]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "abs")),6,5,4,3,34;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC WF_INT_MEASURE),6,5,4,3,35;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Infinitude.                                                               *)
(* ------------------------------------------------------------------------- *)

let INT_DIVIDES_FACT = Miz3_inline.prove
 (`!n x. &1 <= abs(x) /\ abs(x) <= &n ==> x divides &(FACT n)`,
  ("@binding:Library/integer.ml:983:4:INT_DIVIDES_FACT:0", {miz|forall n x. &1 <= abs x /\ abs x <= &n ==> x divides &(FACT n)
proof
  forall x. &1 <= abs x /\ abs x <= &0 ==> x divides &(FACT 0) [base] by INT_ARITH_TAC;
  now [step]
    let n be num;
    assume forall x. &1 <= abs x /\ abs x <= &n ==> x divides &(FACT n) [hyp];
    thus forall x.
        &1 <= abs x /\ abs x <= &(SUC n) ==> x divides &(FACT (SUC n))
    proof
      now [first]
        let x be int;
        assume &1 <= abs x [hyp2];
        assume abs x = &(SUC n) [hyp3];
        thus x divides &(SUC n) * &(FACT n)
        proof
          x divides &(SUC n) [sufficient4] by ASM_MESON_TAC [INT_DIVIDES_LABS; INT_DIVIDES_REFL], hyp, hyp2, hyp3;
        qed by MATCH_MP_TAC INT_DIVIDES_RMUL, sufficient4;
      end;
      now [second]
        let x be int;
        assume &1 <= abs x [hyp4];
        assume abs x <= &n [hyp5];
        thus x divides &(SUC n) * &(FACT n) by ASM_SIMP_TAC [INT_DIVIDES_LMUL], hyp, hyp4, hyp5;
      end;
      forall x.
          &1 <= abs x /\ (abs x = &(SUC n) \/ abs x <= &n)
          ==> x divides &(SUC n) * &(FACT n) [sufficient3] by REPEAT STRIP_TAC, hyp, first, second;
      forall x.
          &1 <= abs x /\ (abs x = &n + &1 \/ abs x <= &n)
          ==> x divides &(SUC n * FACT n) [sufficient2] by REWRITE_TAC [INT_OF_NUM_SUC; GSYM INT_OF_NUM_MUL], sufficient3;
      forall x.
          &1 <= abs x /\ (abs x = &(SUC n) \/ abs x < &(SUC n))
          ==> x divides &(SUC n * FACT n) [sufficient] by REWRITE_TAC
        [GSYM INT_OF_NUM_SUC; INT_ARITH `x < &m + &1 <=> x <= &m`], sufficient2;
    qed by REWRITE_TAC [FACT; INT_ARITH `x <= &n <=> x = &n \/ x < &n`], sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let INT_EUCLID_BOUND = Miz3_inline.prove
 (`!n. ?p. int_prime(p) /\ &n < p /\ p <= &(FACT n) + &1`,
  ("@binding:Library/integer.ml:993:4:INT_EUCLID_BOUND:0", {miz|!n.
    ?p.
        int_prime p /\
        int_lt (int_of_num n) p /\
        int_le p (int_add (int_of_num (FACT n)) (int_of_num 1)) [1]
proof
  let n be num;
  !p.
      int_divides p (int_add (int_of_num (FACT n)) (int_of_num 1))
      ==> int_prime p
      ==> (?p.
               int_prime p /\
               int_lt (int_of_num n) p /\
               int_le p (int_add (int_of_num (FACT n)) (int_of_num 1))) [2]
  proof
    let p be int;
    assume int_divides p (int_add (int_of_num (FACT n)) (int_of_num 1)) [3];
    assume int_prime p [4];
    int_le (int_abs p) (int_of_num n) ==> F [5]
    proof
      assume int_le (int_abs p) (int_of_num n) [6];
      int_divides p (int_of_num (FACT n)) ==> F [7]
      proof
        assume int_divides p (int_of_num (FACT n)) [8];
        int_prime p
        ==> int_divides p
            (int_add (int_of_num (FACT n)) (int_of_num 1))
        ==> int_le (int_abs p) (int_of_num n)
        ==> int_divides p (int_of_num (FACT n))
        ==> int_divides p (int_of_num 1) [9] from INTEGER_TAC;
        int_divides p (int_of_num 1) [10]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),4,3,6,8,9;
        ~(p = (int_of_num 1) \/ p = int_neg (int_of_num 1)) [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [INT_PRIME_NEG; INT_PRIME_1]),4,3,6,8;
        int_divides p (int_of_num 1) ==> F [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [INT_DIVIDES_ONE]),4,3,6,8,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "p divides &1") MP_TAC),4,3,6,8,10,12;
      ~int_divides p (int_of_num (FACT n)) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),4,3,6,7;
      (int_le (int_of_num 1) (int_abs p) /\
       int_le (int_abs p) (int_of_num n)
       ==> int_divides p (int_of_num (FACT n)))
      ==> F [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [INT_PRIME_GE_2; INT_ARITH (parse_term "&2 <= p ==> &1 <= p")]),4,3,6,13;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (SPECL [parse_term "n:num"; parse_term "p:int"] INT_DIVIDES_FACT)),4,3,6,14;
    ~int_le (int_abs p) (int_of_num n) [15]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),4,3,5;
    int_lt (int_of_num n) (int_abs p) [16]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM INT_NOT_LE]),4,3,15;
    int_le (int_abs p) (int_abs (int_add (int_of_num (FACT n)) (int_of_num 1))) \/
    int_add (int_of_num (FACT n)) (int_of_num 1) = (int_of_num 0)
    ==> int_le (int_abs p) (int_add (int_of_num (FACT n)) (int_of_num 1)) [17]
      by MIZ3_HOL_CONTEXT [""; ""] (INT_ARITH_TAC),4,3;
    int_le (int_abs p) (int_add (int_of_num (FACT n)) (int_of_num 1)) [18]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP INT_DIVIDES_LE))),4,3,17;
    int_lt (int_of_num n) (int_abs p) /\
    int_le (int_abs p) (int_add (int_of_num (FACT n)) (int_of_num 1)) [19]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,16,18;
    int_prime (int_abs p) /\
    int_lt (int_of_num n) (int_abs p) /\
    int_le (int_abs p) (int_add (int_of_num (FACT n)) (int_of_num 1)) [20]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [INT_PRIME_ABS]),4,3,19;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "abs p")),4,3,20;
  (?p.
       int_prime p /\
       int_divides p (int_add (int_of_num (FACT n)) (int_of_num 1)))
  ==> (?p.
           int_prime p /\
           int_lt (int_of_num n) p /\
           int_le p (int_add (int_of_num (FACT n)) (int_of_num 1))) [21]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "p:int") STRIP_ASSUME_TAC)),2;
  (~(FACT n + 1 = 1)
   ==> (?p. int_prime p /\ int_divides p (int_of_num (FACT n + 1))))
  ==> (?p.
           int_prime p /\
           int_lt (int_of_num n) p /\
           int_le p (int_of_num (FACT n + 1))) [22]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EQ_ADD_RCANCEL_0; FACT_NZ; GSYM INT_OF_NUM_ADD]),21;
  (~(int_abs (int_add (int_of_num (FACT n)) (int_of_num 1)) =
     (int_of_num 1))
   ==> (?p.
            int_prime p /\
            int_divides p
            (int_add (int_of_num (FACT n)) (int_of_num 1))))
  ==> (?p.
           int_prime p /\
           int_lt (int_of_num n) p /\
           int_le p (int_add (int_of_num (FACT n)) (int_of_num 1))) [23]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_OF_NUM_ADD; INT_ABS_NUM; INT_OF_NUM_EQ]),22;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPEC (parse_term "&(FACT n) + &1") INT_PRIME_FACTOR)),23;
|miz}));;

let INT_EUCLID = Miz3_inline.prove
 (`!n. ?p. int_prime(p) /\ p > n`,
  ("@binding:Library/integer.ml:1012:4:INT_EUCLID:0", {miz|forall n. exists p. int_prime p /\ p > n
proof
  forall n.
      (exists n'. n = &n') \/ (exists n'. n = -- &n')
      ==> (exists p. int_prime p /\ p > n) [sufficient2]
  proof
    let n be int;
    now [sufficient7]
      let m be num;
      thus (exists p. int_prime p /\ &m < p /\ p <= &(FACT m) + &1)
      ==> n = &m \/ n = -- &m
      ==> (exists p. int_prime p /\ n < p)
      proof
        now [sufficient8]
          assume n = &m \/ n = -- &m [hyp];
          thus (exists p. int_prime p /\ &m < p /\ p <= &(FACT m) + &1)
          ==> (exists p. int_prime p /\ n < p)
          proof
            forall p. int_prime p /\ &m < p /\ p <= &(FACT m) + &1 ==> &m < p [first] by INT_ARITH_TAC;
            forall p. int_prime p /\ &m < p /\ p <= &(FACT m) + &1 ==> -- &m < p [second] by INT_ARITH_TAC;
            forall p. int_prime p /\ &m < p /\ p <= &(FACT m) + &1 ==> n < p [sufficient10] by FIRST_X_ASSUM (DISJ_CASES_THEN SUBST1_TAC), hyp, first, second;
            forall p.
                int_prime p /\ &m < p /\ p <= &(FACT m) + &1
                ==> int_prime p /\ n < p [sufficient9] by SIMP_TAC [], hyp, sufficient10;
          qed by MATCH_MP_TAC MONO_EXISTS, sufficient9;
        end;
      qed by DISCH_THEN (fun th -> then_ DISCH_TAC (MP_TAC th)), sufficient8;
    end;
    forall n'.
        (exists p. int_prime p /\ &n' < p /\ p <= &(FACT n') + &1)
        ==> n = &n' \/ n = -- &n'
        ==> (exists p. int_prime p /\ n < p) [sufficient6] by X_GEN_TAC `m:num`, sufficient7;
    (forall n. exists p. int_prime p /\ &n < p /\ p <= &(FACT n) + &1)
    ==> (forall n'.
             n = &n' \/ n = -- &n' ==> (exists p. int_prime p /\ n < p)) [sufficient5] by MATCH_MP_TAC MONO_FORALL, sufficient6;
    forall n'. n = &n' \/ n = -- &n' ==> (exists p. int_prime p /\ n < p) [sufficient4] by MP_TAC INT_EUCLID_BOUND, sufficient5;
    (exists n'. n = &n') \/ (exists n'. n = -- &n')
    ==> (exists p. int_prime p /\ n < p) [sufficient3] by ASM_REWRITE_TAC [OR_EXISTS_THM; LEFT_IMP_EXISTS_THM], sufficient4;
  qed by REWRITE_TAC [INT_GT], sufficient3;
  (forall x. (exists n. x = &n) \/ (exists n. x = -- &n))
  ==> (forall n. exists p. int_prime p /\ p > n) [sufficient] by MATCH_MP_TAC MONO_FORALL, sufficient2;
qed by MP_TAC INT_IMAGE, sufficient;
|miz}));;

let INT_PRIMES_INFINITE = Miz3_inline.prove
 (`INFINITE {p | int_prime p}`,
  ("@binding:Library/integer.ml:1022:4:INT_PRIMES_INFINITE:0", {miz|INFINITE {p | int_prime p}
proof
  INFINITE {n | int_prime (&n)} [first]
  proof
    forall n.
        (exists p. int_prime p /\ &n < p /\ p <= &(FACT n) + &1)
        ==> (exists i. &0 <= i /\ int_prime i /\ &n < i) [sufficient6]
    proof
      let n be num;
      forall p.
          int_prime p /\ &n < p /\ p <= &(FACT n) + &1
          ==> &0 <= p /\ int_prime p /\ &n < p [sufficient7]
      proof
        let p be int;
      qed by (SIMP_TAC [] THEN INT_ARITH_TAC);
    qed by MATCH_MP_TAC MONO_EXISTS, sufficient7;
    (forall n. exists p. int_prime p /\ &n < p /\ p <= &(FACT n) + &1)
    ==> (forall a. exists i. &0 <= i /\ int_prime i /\ &a < i) [sufficient5] by MATCH_MP_TAC MONO_FORALL, sufficient6;
    forall a. exists i. &0 <= i /\ int_prime i /\ &a < i [sufficient4] by MP_TAC INT_EUCLID_BOUND, sufficient5;
    forall a. exists x. int_prime (&x) /\ a < x [sufficient3] by REWRITE_TAC [GSYM INT_OF_NUM_LT; INT_EXISTS_POS], sufficient4;
    ~(exists a. forall x. int_prime (&x) ==> x <= a) [sufficient2] by REWRITE_TAC [NOT_EXISTS_THM; NOT_FORALL_THM; NOT_IMP; NOT_LE], sufficient3;
    ~FINITE {n | int_prime (&n)} [sufficient] by REWRITE_TAC [num_FINITE; IN_ELIM_THM], sufficient2;
  qed by REWRITE_TAC [INFINITE; CONTRAPOS_THM], sufficient;
  INFINITE {n | int_prime (&n)} ==> INFINITE {p | int_prime p} [second]
  proof
    FINITE {p | int_prime p} ==> FINITE {n | int_prime (&n)} [sufficient8] by (MP_TAC
      (ISPECL [`&`; `{p | int_prime p}`] FINITE_IMAGE_INJ) THEN REWRITE_TAC [INT_OF_NUM_EQ; IN_ELIM_THM]);
  qed by REWRITE_TAC [INFINITE; CONTRAPOS_THM], sufficient8;
qed by SUBGOAL_THEN `INFINITE {n | int_prime(&n)}` MP_TAC, first, second;
|miz}));;

let INT_COPRIME_PRIME = Miz3_inline.prove
 (`!p a b. coprime(a,b) ==> ~(int_prime(p) /\ p divides a /\ p divides b)`,
  ("@binding:Library/integer.ml:1036:4:INT_COPRIME_PRIME:0", {miz|forall p a b.
    coprime (a,b) ==> ~(int_prime p /\ p divides a /\ p divides b) by (REWRITE_TAC [INT_COPRIME] THEN MESON_TAC [INT_DIVIDES_ONE; INT_PRIME_NEG; INT_PRIME_1]);
|miz}));;

let INT_COPRIME_PRIME_EQ = Miz3_inline.prove
 (`!a b. coprime(a,b) <=> !p. ~(int_prime(p) /\ p divides a /\ p divides b)`,
  ("@binding:Library/integer.ml:1041:4:INT_COPRIME_PRIME_EQ:0", {miz|!a b. (coprime (a,b) <=>
(forall p. ~(int_prime p /\ p divides a /\ p divides b)))
proof
  let a b be int;
  coprime (a,b)
  ==> (forall p. ~(int_prime p /\ p divides a /\ p divides b)) [forward] by MESON_TAC [INT_COPRIME_PRIME];
  (forall p. ~(int_prime p /\ p divides a /\ p divides b))
  ==> coprime (a,b) [backward]
  proof
    now [sufficient5]
      let d be int;
      assume d divides a [hyp];
      assume d divides b [hyp2];
      assume ~(abs d = &1) [hyp3];
      thus exists p. int_prime p /\ p divides a /\ p divides b
      proof
        now [sufficient6]
          let p be int;
          assume int_prime p /\ p divides d [hyp4];
          thus exists p. int_prime p /\ p divides a /\ p divides b by (EXISTS_TAC `p:int` THEN ASM_MESON_TAC [INT_DIVIDES_TRANS]), hyp, hyp2, hyp3, hyp4;
        end;
      qed by FIRST_ASSUM
        ((o) (X_CHOOSE_TAC `p:int`) (MATCH_MP INT_PRIME_FACTOR)), hyp, hyp2, hyp3, sufficient6;
    end;
    (exists d. (d divides a /\ d divides b) /\ ~(abs d = &1))
    ==> (exists p. int_prime p /\ p divides a /\ p divides b) [sufficient4] by DISCH_THEN (X_CHOOSE_THEN `d:int` STRIP_ASSUME_TAC), sufficient5;
    (exists d. ~(d divides a /\ d divides b ==> abs d = &1))
    ==> (exists p. ~ ~(int_prime p /\ p divides a /\ p divides b)) [sufficient3] by REWRITE_TAC [NOT_IMP], sufficient4;
    ~(forall d. d divides a /\ d divides b ==> abs d = &1)
    ==> ~(forall p. ~(int_prime p /\ p divides a /\ p divides b)) [sufficient2] by ONCE_REWRITE_TAC [NOT_FORALL_THM], sufficient3;
    ~coprime (a,b)
    ==> ~(forall p. ~(int_prime p /\ p divides a /\ p divides b)) [sufficient] by REWRITE_TAC [INT_COPRIME; INT_DIVIDES_ONE_ABS], sufficient2;
  qed by ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM], sufficient;
qed by EQ_TAC, forward, backward;
|miz}));;

let INT_PRIME_COPRIME = Miz3_inline.prove
 (`!x p. int_prime(p) ==> p divides x \/ coprime(p,x)`,
  ("@binding:Library/integer.ml:1051:4:INT_PRIME_COPRIME:0", {miz|forall x p. int_prime p ==> p divides x \/ coprime (p,x)
proof
  let x p be int;
  assume int_prime p [hyp];
  now [sufficient4]
    let d be int;
    assume d divides p [hyp2];
    assume d divides x [hyp3];
    assume ~(abs d = &1) [hyp4];
    thus p divides x
    proof
      (d divides p ==> abs d = &1 \/ abs d = abs p) ==> p divides x [sufficient6] by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [INT_DIVIDES_TRANS; INT_DIVIDES_LABS; INT_DIVIDES_RABS]), hyp2, hyp3, hyp4;
      abs p > &1 /\ (forall x. x divides p ==> abs x = &1 \/ abs x = abs p)
      ==> p divides x [sufficient5] by DISCH_THEN ((o) ((o) MP_TAC (SPEC `d:int`)) CONJUNCT2), hyp2, hyp3, hyp4, sufficient6;
    qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [int_prime])), hyp, hyp2, hyp3, hyp4, sufficient5;
  end;
  (exists d. (d divides p /\ d divides x) /\ ~(abs d = &1))
  ==> p divides x [sufficient3] by DISCH_THEN (X_CHOOSE_THEN `d:int` STRIP_ASSUME_TAC), hyp, sufficient4;
  ~(forall d. d divides p /\ d divides x ==> d divides &1)
  ==> p divides x [sufficient2] by REWRITE_TAC [NOT_FORALL_THM; NOT_IMP; INT_DIVIDES_ONE_ABS], sufficient3;
  p divides x \/ (forall d. d divides p /\ d divides x ==> d divides &1) [sufficient] by MATCH_MP_TAC (TAUT `(~b ==> a) ==> a \/ b`), sufficient2;
qed by REWRITE_TAC [INT_COPRIME], sufficient;
|miz}));;

let INT_PRIME_COPRIME_EQ = Miz3_inline.prove
 (`!p n. int_prime p ==> (coprime(p,n) <=> ~(p divides n))`,
  ("@binding:Library/integer.ml:1061:4:INT_PRIME_COPRIME_EQ:0", {miz|forall p n. int_prime p ==> (coprime (p,n) <=> ~(p divides n))
proof
  let p n be int;
  assume int_prime p [hyp];
  (p divides n \/ coprime (p,n)) /\ ~(coprime (p,n) /\ p divides n) [sufficient] by (ASM_SIMP_TAC [INT_PRIME_COPRIME; INT_COPRIME; INT_DIVIDES_ONE_ABS] THEN ASM_MESON_TAC [INT_DIVIDES_REFL; INT_PRIME_1; INT_PRIME_ABS]), hyp;
qed by MATCH_MP_TAC (TAUT `(b \/ a) /\ ~(a /\ b) ==> (a <=> ~b)`), sufficient;
|miz}));;

let INT_COPRIME_PRIMEPOW = Miz3_inline.prove
 (`!p k m. int_prime p /\ ~(k = 0)
           ==> (coprime(m,p pow k) <=> ~(p divides m))`,
  ("@binding:Library/integer.ml:1068:4:INT_COPRIME_PRIMEPOW:0", {miz|forall p k m.
    int_prime p /\ ~(k = 0)
    ==> (coprime (m,p pow k) <=> ~(p divides m))
proof
  forall p k m.
      int_prime p /\ ~(k = 0) ==> (coprime (m,p) <=> ~(p divides m)) [sufficient] by (ONCE_REWRITE_TAC [INT_COPRIME_SYM] THEN SIMP_TAC [INT_PRIME_COPRIME_EQ]);
qed by SIMP_TAC [INT_COPRIME_RPOW], sufficient;
|miz}));;

let INT_COPRIME_BEZOUT = Miz3_inline.prove
 (`!a b. coprime(a,b) <=> ?x y. a * x + b * y = &1`,
  ("@binding:Library/integer.ml:1074:4:INT_COPRIME_BEZOUT:0", {miz|forall a b. coprime (a,b) <=> (exists x y. a * x + b * y = &1) by INTEGER_TAC;
|miz}));;

let INT_COPRIME_BEZOUT_ALT = Miz3_inline.prove
 (`!a b. coprime(a,b) ==> ?x y. a * x = b * y + &1`,
  ("@binding:Library/integer.ml:1078:4:INT_COPRIME_BEZOUT_ALT:0", {miz|forall a b. coprime (a,b) ==> (exists x y. a * x = b * y + &1) by INTEGER_TAC;
|miz}));;

let INT_BEZOUT_PRIME = Miz3_inline.prove
 (`!a p. int_prime p /\ ~(p divides a) ==> ?x y. a * x = p * y + &1`,
  ("@binding:Library/integer.ml:1082:4:INT_BEZOUT_PRIME:0", {miz|forall a p.
    int_prime p /\ ~(p divides a) ==> (exists x y. a * x = p * y + &1) by MESON_TAC [INT_COPRIME_BEZOUT_ALT; INT_COPRIME_SYM; INT_PRIME_COPRIME_EQ];
|miz}));;

let INT_PRIME_DIVPROD = Miz3_inline.prove
 (`!p a b. int_prime(p) /\ p divides (a * b) ==> p divides a \/ p divides b`,
  ("@binding:Library/integer.ml:1086:4:INT_PRIME_DIVPROD:0", {miz|forall p a b.
    int_prime p /\ p divides a * b ==> p divides a \/ p divides b
proof
  forall p a b.
      int_prime p
      ==> ~(p divides a) /\ ~(p divides b)
      ==> ~(p divides a * b) [sufficient] by (SIMP_TAC [GSYM INT_PRIME_COPRIME_EQ] THEN INTEGER_TAC);
qed by ONCE_REWRITE_TAC
  [TAUT `a /\ b ==> c \/ d <=> a ==> (~c /\ ~d ==> ~b)`], sufficient;
|miz}));;

let INT_PRIME_DIVPROD_EQ = Miz3_inline.prove
 (`!p a b. int_prime(p)
           ==> (p divides (a * b) <=> p divides a \/ p divides b)`,
  ("@binding:Library/integer.ml:1091:4:INT_PRIME_DIVPROD_EQ:0", {miz|forall p a b.
    int_prime p ==> (p divides a * b <=> p divides a \/ p divides b) by MESON_TAC [INT_PRIME_DIVPROD; INT_DIVIDES_LMUL; INT_DIVIDES_RMUL];
|miz}));;

let INT_PRIME_DIVPOW = Miz3_inline.prove
 (`!n p x. int_prime(p) /\ p divides (x pow n) ==> p divides x`,
  ("@binding:Library/integer.ml:1096:4:INT_PRIME_DIVPOW:0", {miz|forall n p x. int_prime p /\ p divides x pow n ==> p divides x
proof
  let n be num;
  let p x be int;
  now [sufficient]
    assume int_prime p [hyp];
    thus p divides x pow n ==> p divides x by (ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM] THEN ASM_SIMP_TAC [GSYM INT_PRIME_COPRIME_EQ; INT_COPRIME_POW]), hyp;
  end;
qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), sufficient;
|miz}));;

let INT_PRIME_DIVPOW_N = Miz3_inline.prove
 (`!n p x. int_prime p /\ p divides (x pow n) ==> (p pow n) divides (x pow n)`,
  ("@binding:Library/integer.ml:1102:4:INT_PRIME_DIVPOW_N:0", {miz|forall n p x.
    int_prime p /\ p divides x pow n ==> p pow n divides x pow n by MESON_TAC [INT_PRIME_DIVPOW; INT_DIVIDES_POW];
|miz}));;

let INT_COPRIME_SOS = Miz3_inline.prove
 (`!x y. coprime(x,y) ==> coprime(x * y,x pow 2 + y pow 2)`,
  ("@binding:Library/integer.ml:1106:4:INT_COPRIME_SOS:0", {miz|forall x y. coprime (x,y) ==> coprime (x * y,x pow 2 + y pow 2) by INTEGER_TAC;
|miz}));;

let INT_PRIME_IMP_NZ = Miz3_inline.prove
 (`!p. int_prime p ==> ~(p = &0)`,
  ("@binding:Library/integer.ml:1110:4:INT_PRIME_IMP_NZ:0", {miz|forall p. int_prime p ==> ~(p = &0)
proof
  let p be int;
qed by (DISCH_THEN ((o) MP_TAC (MATCH_MP INT_PRIME_GE_2)) THEN INT_ARITH_TAC);
|miz}));;

let INT_DISTINCT_PRIME_COPRIME = Miz3_inline.prove
 (`!p q. int_prime p /\ int_prime q /\ ~(abs p = abs q) ==> coprime(p,q)`,
  ("@binding:Library/integer.ml:1115:4:INT_DISTINCT_PRIME_COPRIME:0", {miz|forall p q.
    int_prime p /\ int_prime q /\ ~(abs p = abs q) ==> coprime (p,q) by (REWRITE_TAC [GSYM INT_DIVIDES_ANTISYM_ABS] THEN MESON_TAC [INT_COPRIME_SYM; INT_PRIME_COPRIME_EQ]);
|miz}));;

let INT_PRIME_COPRIME_LT = Miz3_inline.prove
 (`!x p. int_prime p /\ &0 < abs x /\ abs x < abs p ==> coprime(x,p)`,
  ("@binding:Library/integer.ml:1120:4:INT_PRIME_COPRIME_LT:0", {miz|forall x p.
    int_prime p /\ &0 < abs x /\ abs x < abs p ==> coprime (x,p)
proof
  forall x p.
      int_prime p /\ &0 < abs x /\ abs x < abs p ==> ~(p divides x) [sufficient2]
  proof
    let x p be int;
    assume int_prime p /\ &0 < abs x /\ abs x < abs p [hyp];
  qed by (DISCH_THEN ((o) MP_TAC (MATCH_MP INT_DIVIDES_LE)) THEN ASM_INT_ARITH_TAC), hyp;
  forall x p.
      int_prime p /\ &0 < abs x /\ abs x < abs p ==> coprime (p,x) [sufficient] by SIMP_TAC [INT_PRIME_COPRIME_EQ], sufficient2;
qed by ONCE_REWRITE_TAC [INT_COPRIME_SYM], sufficient;
|miz}));;

let INT_DIVIDES_PRIME_PRIME = Miz3_inline.prove
 (`!p q. int_prime p /\ int_prime q  ==> (p divides q <=> abs p = abs q)`,
  ("@binding:Library/integer.ml:1126:4:INT_DIVIDES_PRIME_PRIME:0", {miz|forall p q.
    int_prime p /\ int_prime q ==> (p divides q <=> abs p = abs q)
proof
  let p q be int;
  assume int_prime p /\ int_prime q [hyp];
  p divides q ==> abs p = abs q [forward] by (ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM] THEN ASM_SIMP_TAC [GSYM INT_PRIME_COPRIME_EQ; INT_DISTINCT_PRIME_COPRIME]), hyp;
  abs p = abs q ==> p divides q [backward] by SIMP_TAC [GSYM INT_DIVIDES_ANTISYM_ABS];
qed by EQ_TAC, forward, backward;
|miz}));;

let INT_COPRIME_POW_DIVPROD = Miz3_inline.prove
 (`!d a b. (d pow n) divides (a * b) /\ coprime(d,a) ==> (d pow n) divides b`,
  ("@binding:Library/integer.ml:1133:4:INT_COPRIME_POW_DIVPROD:0", {miz|parameter n be num;
forall d a b.
    d pow n divides a * b /\ coprime (d,a) ==> d pow n divides b by MESON_TAC [INT_COPRIME_DIVPROD; INT_COPRIME_POW; INT_COPRIME_SYM];
|miz}));;

let INT_PRIME_COPRIME_CASES = Miz3_inline.prove
 (`!p a b. int_prime p /\ coprime(a,b) ==> coprime(p,a) \/ coprime(p,b)`,
  ("@binding:Library/integer.ml:1137:4:INT_PRIME_COPRIME_CASES:0", {miz|forall p a b.
    int_prime p /\ coprime (a,b) ==> coprime (p,a) \/ coprime (p,b) by MESON_TAC [INT_COPRIME_PRIME; INT_PRIME_COPRIME_EQ];
|miz}));;

let INT_PRIME_DIVPROD_POW = Miz3_inline.prove
 (`!n p a b. int_prime(p) /\ coprime(a,b) /\ (p pow n) divides (a * b)
             ==> (p pow n) divides a \/ (p pow n) divides b`,
  ("@binding:Library/integer.ml:1141:4:INT_PRIME_DIVPROD_POW:0", {miz|forall n p a b.
    int_prime p /\ coprime (a,b) /\ p pow n divides a * b
    ==> p pow n divides a \/ p pow n divides b by MESON_TAC [INT_COPRIME_POW_DIVPROD; INT_PRIME_COPRIME_CASES; INT_MUL_SYM];
|miz}));;

let INT_DIVIDES_POW2_REV = Miz3_inline.prove
 (`!n a b. (a pow n) divides (b pow n) /\ ~(n = 0) ==> a divides b`,
  ("@binding:Library/integer.ml:1146:4:INT_DIVIDES_POW2_REV:0", {miz|!n a b.
    int_divides (int_pow a n) (int_pow b n) /\ ~(n = 0)
    ==> int_divides a b [1]
proof
  let n be num;
  let a b be int;
  int_gcd (a,b) = (int_of_num 0)
  ==> int_divides (int_pow a n) (int_pow b n) /\ ~(n = 0)
  ==> int_divides a b [2]
  proof
    assume int_gcd (a,b) = (int_of_num 0) [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [INT_GCD_EQ_0; INT_DIVIDES_REFL]),3;
  ~(int_gcd (a,b) = (int_of_num 0))
  ==> int_divides (int_pow a n) (int_pow b n) /\ ~(n = 0)
  ==> int_divides a b [4]
  proof
    assume ~(int_gcd (a,b) = (int_of_num 0)) [5];
    !b' a'.
    int_coprime (a',b')
    ==> b = int_mul b' (int_gcd (a,b))
    ==> a = int_mul a' (int_gcd (a,b))
    ==> int_divides (int_pow a n) (int_pow b n) /\ ~(n = 0)
    ==> int_divides a b [6]
    proof
      let b' a' be int;
      assume int_coprime (a',b') [7];
      assume b = int_mul b' (int_gcd (a,b)) [8];
      assume a = int_mul a' (int_gcd (a,b)) [9];
      ~(n = 0)
      ==> int_divides (int_pow a n) (int_pow b n)
      ==> int_divides a b [10]
      proof
        assume ~(n = 0) [11];
        int_divides (int_pow a' n) (int_of_num 1) ==> int_divides a' b' [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [INT_DIVIDES_POW2; INT_DIVIDES_TRANS; INT_DIVIDES_1]),5,9,8,7,11;
        (int_coprime (int_pow a' n,int_pow b' n)
         ==> int_divides (int_pow a' n) (int_of_num 1))
        ==> int_divides a' b' [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [INT_COPRIME_POW2]),5,9,8,7,11,12;
        int_divides (int_pow a' n) (int_pow b' n) ==> int_divides a' b' [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP
        (INTEGER_RULE
           (parse_term "a divides b ==> coprime(a,b) ==> a divides &1"))))),5,9,8,7,11,13;
        int_divides
        (int_mul (int_pow a' n) (int_pow (int_gcd (a,b)) n))
        (int_mul (int_pow b' n) (int_pow (int_gcd (a,b)) n))
        ==> int_divides (int_mul a' (int_gcd (a,b)))
            (int_mul b' (int_gcd (a,b))) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [INT_POW_EQ_0; INT_DIVIDES_RMUL2_EQ]),5,9,8,7,11,14;
        int_divides (int_pow (int_mul a' (int_gcd (a,b))) n)
        (int_pow (int_mul b' (int_gcd (a,b))) n)
        ==> int_divides (int_mul a' (int_gcd (a,b)))
            (int_mul b' (int_gcd (a,b))) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [INT_POW_MUL]),5,9,8,7,11,15;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_ASM_REWRITE_TAC []),5,9,8,7,11,16;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)),5,9,8,7,10;
    (?a' b'.
    a = int_mul a' (int_gcd (a,b)) /\
    b = int_mul b' (int_gcd (a,b)) /\
    int_coprime (a',b'))
    ==> int_divides (int_pow a n) (int_pow b n) /\ ~(n = 0)
    ==> int_divides a b [17] by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),5,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (SPECL [parse_term "a:int"; parse_term "b:int"] INT_GCD_COPRIME_EXISTS)),5,17;
qed
  by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "gcd(a,b) = &0")),2,4;
|miz}));;

let INT_DIVIDES_POW2_EQ = Miz3_inline.prove
 (`!n a b. ~(n = 0) ==> ((a pow n) divides (b pow n) <=> a divides b)`,
  ("@binding:Library/integer.ml:1159:4:INT_DIVIDES_POW2_EQ:0", {miz|forall n a b. ~(n = 0) ==> (a pow n divides b pow n <=> a divides b) by MESON_TAC [INT_DIVIDES_POW2_REV; INT_DIVIDES_POW];
|miz}));;

let INT_POW_MUL_EXISTS = Miz3_inline.prove
 (`!m n p k. ~(m = &0) /\ m pow k * n = p pow k ==> ?q. n = q pow k`,
  ("@binding:Library/integer.ml:1163:4:INT_POW_MUL_EXISTS:0", {miz|!m n p k.
    ~(m = (int_of_num 0)) /\ int_mul (int_pow m k) n = int_pow p k
    ==> (?q. n = int_pow q k) [1]
proof
  !m p n k.
      ~(m = (int_of_num 0)) /\ int_mul (int_pow m k) n = int_pow p k
      ==> (?q. n = int_pow q k) [2]
  proof
    let m p n be int;
    let k be num;
    k = 0
    ==> ~(m = (int_of_num 0)) /\ int_mul (int_pow m k) n = int_pow p k
    ==> (?q. n = int_pow q k) [3]
    proof
      assume k = 0 [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [INT_POW; INT_MUL_LID]),4;
    ~(k = 0)
    ==> ~(m = (int_of_num 0)) /\ int_mul (int_pow m k) n = int_pow p k
    ==> (?q. n = int_pow q k) [5]
    proof
      assume ~(k = 0) [6];
      int_mul (int_pow m k) n = int_pow p k
      ==> ~(m = (int_of_num 0))
      ==> (?q. n = int_pow q k) [7]
      proof
        assume int_mul (int_pow m k) n = int_pow p k [8];
        assume ~(m = (int_of_num 0)) [9];
        int_divides (int_pow m k) (int_pow p k) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [int_divides; INT_MUL_SYM]),6,9,8;
        !x.
            int_mul (int_pow m k) n = int_pow (int_mul m x) k
            ==> (?q. n = int_pow q k) [11]
        proof
          let x be int;
          assume int_mul (int_pow m k) n = int_pow (int_mul m x) k [12];
          int_pow x k = n ==> (?q. n = int_pow q k) [13]
            by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),6,9;
          int_pow (int_mul m x) k = int_mul (int_pow m k) n
          ==> (?q. n = int_pow q k) [14]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [INT_POW_MUL; INT_EQ_MUL_LCANCEL; INT_POW_EQ_0]),6,9,13;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC SYM)),6,9,12,14;
        (?x. p = int_mul m x) ==> (?q. n = int_pow q k) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (CHOOSE_THEN SUBST_ALL_TAC)),6,9,8,11;
        int_divides m p ==> (?q. n = int_pow q k) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [int_divides]),6,9,8,15;
        (int_divides (int_pow m k) (int_pow p k) ==> int_divides m p)
        ==> (?q. n = int_pow q k) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ANTS_TAC),6,9,8,10,16;
        (int_divides (int_pow m k) (int_pow p k) /\ ~(k = 0)
         ==> int_divides m p)
        ==> (?q. n = int_pow q k) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),6,9,8,17;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "k:num"; parse_term "m:int"; parse_term "p:int"]
     INT_DIVIDES_POW2_REV)),6,9,8,18;
    qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),6,7;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "k = 0")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let INT_COPRIME_POW_ABS = Miz3_inline.prove
 (`!n a b c. coprime(a,b) /\ a * b = c pow n
             ==> ?r s. abs a = r pow n /\ abs b = s pow n`,
  ("@binding:Library/integer.ml:1175:4:INT_COPRIME_POW_ABS:0", {miz|!n a b c.
    int_coprime (a,b) /\ int_mul a b = int_pow c n
    ==> (?r s. int_abs a = int_pow r n /\ int_abs b = int_pow s n) [1]
proof
  let n be num;
  n = 0
  ==> (!c a b.
           int_coprime (a,b) /\ int_mul a b = int_pow c n
           ==> (?r s.
                    int_abs a = int_pow r n /\ int_abs b = int_pow s n)) [2]
  proof
    assume n = 0 [3];
    !a b.
    int_coprime (a,b) /\ int_mul a b = (int_of_num 1)
    ==> int_abs a = (int_of_num 1) /\ int_abs b = (int_of_num 1) [4]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC [INT_ABS_MUL_1; INT_ABS_NUM]),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_POW]),3,4;
  ~(n = 0)
  ==> (!c a b.
           int_coprime (a,b) /\ int_mul a b = int_pow c n
           ==> (?r s.
                    int_abs a = int_pow r n /\ int_abs b = int_pow s n)) [5]
  proof
    assume ~(n = 0) [6];
    !a b.
    int_coprime (a,b) /\ int_mul a b = int_pow (int_of_num 0) n
    ==> (?r s. int_abs a = int_pow r n /\ int_abs b = int_pow s n) [7]
    proof
      let a b be int;
      a = (int_of_num 0)
      ==> int_coprime (a,b)
      ==> (?r s. int_abs a = int_pow r n /\ int_abs b = int_pow s n) [8]
      proof
        assume a = (int_of_num 0) [9];
        int_abs b = (int_of_num 1)
        ==> (?r s.
                 (int_of_num 0) = int_pow r n /\
                 (int_of_num 1) = int_pow s n) [10]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [INT_POW_ONE; INT_POW_ZERO]),6,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [INT_COPRIME_0; INT_DIVIDES_ONE_ABS; INT_ABS_NUM]),6,9,10;
      b = (int_of_num 0)
      ==> int_coprime (a,b)
      ==> (?r s. int_abs a = int_pow r n /\ int_abs b = int_pow s n) [11]
      proof
        assume b = (int_of_num 0) [12];
        int_abs a = (int_of_num 1)
        ==> (?r s.
                 (int_of_num 1) = int_pow r n /\
                 (int_of_num 0) = int_pow s n) [13]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [INT_POW_ONE; INT_POW_ZERO]),6,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [INT_COPRIME_0; INT_DIVIDES_ONE_ABS; INT_ABS_NUM]),6,12,13;
      int_coprime (a,b) /\ (a = (int_of_num 0) \/ b = (int_of_num 0))
      ==> (?r s. int_abs a = int_pow r n /\ int_abs b = int_pow s n) [14]
        by MIZ3_HOL_BRANCHES [""] 2 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC DISJ_CASES_TAC)),6,8,11;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_POW_ZERO; INT_ENTIRE]),6,14;
    !a b.
    int_mul a b = int_pow (int_of_num 1) n
    ==> int_coprime (a,b)
    ==> (?r s. int_abs a = int_pow r n /\ int_abs b = int_pow s n) [15]
    proof
      let a b be int;
      assume int_mul a b = int_pow (int_of_num 1) n [16];
      assume int_coprime (a,b) [17];
      int_abs a = (int_of_num 1) /\ int_abs b = (int_of_num 1)
      ==> (?r s.
               (int_of_num 1) = int_pow r n /\
               (int_of_num 1) = int_pow s n) [18]
        by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [INT_POW_ONE]),6,17;
      int_abs (int_mul a b) = int_abs (int_pow (int_of_num 1) n)
      ==> (?r s. int_abs a = int_pow r n /\ int_abs b = int_pow s n) [19]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [INT_POW_ONE; INT_ABS_NUM; INT_ABS_MUL_1]),6,17,18;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (AP_TERM (parse_term "abs:int->int")))),6,17,16,19;
    !a b.
    int_coprime (a,b) /\ int_mul a b = int_pow (int_of_num 1) n
    ==> (?r s. int_abs a = int_pow r n /\ int_abs b = int_pow s n) [20]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),6,15;
    !a b.
    int_mul a b = int_pow (int_neg (int_of_num 1)) n
    ==> int_coprime (a,b)
    ==> (?r s. int_abs a = int_pow r n /\ int_abs b = int_pow s n) [21]
    proof
      let a b be int;
      assume int_mul a b = int_pow (int_neg (int_of_num 1)) n [22];
      assume int_coprime (a,b) [23];
      int_abs a = (int_of_num 1) /\ int_abs b = (int_of_num 1)
      ==> (?r s.
               (int_of_num 1) = int_pow r n /\
               (int_of_num 1) = int_pow s n) [24]
        by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [INT_POW_ONE]),6,23;
      int_abs (int_mul a b) =
      int_abs (int_pow (int_neg (int_of_num 1)) n)
      ==> (?r s. int_abs a = int_pow r n /\ int_abs b = int_pow s n) [25]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [INT_POW_ONE; INT_ABS_POW; INT_ABS_NEG; INT_ABS_NUM; INT_ABS_MUL_1]),6,23,24;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (AP_TERM (parse_term "abs:int->int")))),6,23,22,25;
    !a b.
    int_coprime (a,b) /\ int_mul a b = int_pow (int_neg (int_of_num 1)) n
    ==> (?r s. int_abs a = int_pow r n /\ int_abs b = int_pow s n) [26]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),6,21;
    !c p a b.
    int_mul a b = int_mul (int_pow p n) (int_pow c n)
    ==> int_coprime (a,b)
    ==> (!a b.
       int_coprime (a,b) /\ int_mul a b = int_pow c n
       ==> (?r s. int_abs a = int_pow r n /\ int_abs b = int_pow s n))
    ==> ~(c = (int_of_num 0))
    ==> int_prime p
    ==> (?r s. int_abs a = int_pow r n /\ int_abs b = int_pow s n) [27]
    proof
      let c p a b be int;
      assume int_mul a b = int_mul (int_pow p n) (int_pow c n) [28];
      assume int_coprime (a,b) [29];
      assume !a b.
                 int_coprime (a,b) /\ int_mul a b = int_pow c n
                 ==> (?r s.
                          int_abs a = int_pow r n /\
                          int_abs b = int_pow s n) [30];
      assume ~(c = (int_of_num 0)) [31];
      assume int_prime p [32];
      int_divides (int_pow p n) a \/ int_divides (int_pow p n) b [33]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [INT_PRIME_DIVPROD_POW; int_divides]),6,32,31,30,29,28;
      !d.
          int_mul (int_mul (int_pow p n) d) b =
          int_mul (int_pow p n) (int_pow c n)
          ==> int_coprime (int_mul (int_pow p n) d,b)
          ==> (?r s.
                   int_abs (int_mul (int_pow p n) d) = int_pow r n /\
                   int_abs b = int_pow s n) [34]
      proof
        let d be int;
        assume int_mul (int_mul (int_pow p n) d) b =
               int_mul (int_pow p n) (int_pow c n) [35];
        assume int_coprime (int_mul (int_pow p n) d,b) [36];
        int_coprime (b,d)
        ==> int_coprime (b,p)
        ==> (?r s.
                 int_abs (int_mul (int_pow p n) d) = int_pow r n /\
                 int_abs b = int_pow s n) [37]
        proof
          assume int_coprime (b,d) [38];
          assume int_coprime (b,p) [39];
          (int_mul b d = int_pow c n
           ==> (?r s.
                    int_abs b = int_pow r n /\ int_abs d = int_pow s n))
          ==> (?r s.
                   int_abs (int_mul (int_pow p n) d) = int_pow r n /\
                   int_abs b = int_pow s n) [40] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (thenl_ ANTS_TAC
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
          (int_coprime (b,d) /\ int_mul b d = int_pow c n
           ==> (?r s.
                    int_abs b = int_pow r n /\ int_abs d = int_pow s n))
          ==> (?r s.
                   int_abs (int_mul (int_pow p n) d) = int_pow r n /\
                   int_abs b = int_pow s n) [41]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,32,31,35,39,38,40;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPECL [parse_term "b:int"; parse_term "d:int"]))),6,32,31,30,35,39,38,41;
        int_coprime (b,p) /\ int_coprime (b,d)
        ==> (?r s.
                 int_abs (int_mul (int_pow p n) d) = int_pow r n /\
                 int_abs b = int_pow s n) [42]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),6,32,31,30,35,37;
        int_coprime (b,int_mul (int_pow p n) d)
        ==> (?r s.
                 int_abs (int_mul (int_pow p n) d) = int_pow r n /\
                 int_abs b = int_pow s n) [43]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [INT_COPRIME_RMUL; INT_COPRIME_LMUL; INT_COPRIME_LPOW; INT_COPRIME_RPOW]),6,32,31,30,35,42;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [INT_COPRIME_SYM]))),6,32,31,30,36,35,43;
      !d.
          int_mul a (int_mul (int_pow p n) d) =
          int_mul (int_pow p n) (int_pow c n)
          ==> int_coprime (a,int_mul (int_pow p n) d)
          ==> (?r s.
                   int_abs a = int_pow r n /\
                   int_abs (int_mul (int_pow p n) d) = int_pow s n) [44]
      proof
        let d be int;
        assume int_mul a (int_mul (int_pow p n) d) =
               int_mul (int_pow p n) (int_pow c n) [45];
        assume int_coprime (a,int_mul (int_pow p n) d) [46];
        int_coprime (d,a)
        ==> int_coprime (p,a)
        ==> (?r s.
                 int_abs a = int_pow r n /\
                 int_abs (int_mul (int_pow p n) d) = int_pow s n) [47]
        proof
          assume int_coprime (d,a) [48];
          assume int_coprime (p,a) [49];
          (int_mul d a = int_pow c n
           ==> (?r s.
                    int_abs d = int_pow r n /\ int_abs a = int_pow s n))
          ==> (?r s.
                   int_abs a = int_pow r n /\
                   int_abs (int_mul (int_pow p n) d) = int_pow s n) [50] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (thenl_ ANTS_TAC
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
          (int_coprime (d,a) /\ int_mul d a = int_pow c n
           ==> (?r s.
                    int_abs d = int_pow r n /\ int_abs a = int_pow s n))
          ==> (?r s.
                   int_abs a = int_pow r n /\
                   int_abs (int_mul (int_pow p n) d) = int_pow s n) [51]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,32,31,45,49,48,50;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPECL [parse_term "d:int"; parse_term "a:int"]))),6,32,31,30,45,49,48,51;
        int_coprime (p,a) /\ int_coprime (d,a)
        ==> (?r s.
                 int_abs a = int_pow r n /\
                 int_abs (int_mul (int_pow p n) d) = int_pow s n) [52]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),6,32,31,30,45,47;
        int_coprime (int_mul (int_pow p n) d,a)
        ==> (?r s.
                 int_abs a = int_pow r n /\
                 int_abs (int_mul (int_pow p n) d) = int_pow s n) [53]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [INT_COPRIME_RMUL; INT_COPRIME_LMUL; INT_COPRIME_LPOW; INT_COPRIME_RPOW]),6,32,31,30,45,52;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [INT_COPRIME_SYM]))),6,32,31,30,46,45,53;
      (?x. a = int_mul (int_pow p n) x) \/
      (?x. b = int_mul (int_pow p n) x)
      ==> (?r s. int_abs a = int_pow r n /\ int_abs b = int_pow s n) [54]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (DISCH_THEN
  (DISJ_CASES_THEN (X_CHOOSE_THEN (parse_term "d:int") SUBST_ALL_TAC))),6,32,31,30,29,28,34,44;
      int_divides (int_pow p n) a \/ int_divides (int_pow p n) b
      ==> (?r s. int_abs a = int_pow r n /\ int_abs b = int_pow s n) [55]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [int_divides]),6,32,31,30,29,28,54;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "p pow n divides a \\/ p pow n divides b") MP_TAC),6,32,31,30,29,28,33,55;
    !p c.
    int_prime p /\
    ~(c = (int_of_num 0)) /\
    (!a b.
    int_coprime (a,b) /\ int_mul a b = int_pow c n
    ==> (?r s. int_abs a = int_pow r n /\ int_abs b = int_pow s n))
    ==> (!a b.
       int_coprime (a,b) /\
       int_mul a b = int_mul (int_pow p n) (int_pow c n)
       ==> (?r s. int_abs a = int_pow r n /\ int_abs b = int_pow s n)) [56]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),6,27;
    !p c.
    int_prime p /\
    ~(c = (int_of_num 0)) /\
    (!a b.
    int_coprime (a,b) /\ int_mul a b = int_pow c n
    ==> (?r s. int_abs a = int_pow r n /\ int_abs b = int_pow s n))
    ==> (!a b.
       int_coprime (a,b) /\ int_mul a b = int_pow (int_mul p c) n
       ==> (?r s. int_abs a = int_pow r n /\ int_abs b = int_pow s n)) [57]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_POW_MUL]),6,56;
    (!a b.
    int_coprime (a,b) /\ int_mul a b = int_pow (int_of_num 0) n
    ==> (?r s. int_abs a = int_pow r n /\ int_abs b = int_pow s n)) /\
    (!a b.
    int_coprime (a,b) /\ int_mul a b = int_pow (int_of_num 1) n
    ==> (?r s. int_abs a = int_pow r n /\ int_abs b = int_pow s n)) /\
    (!a b.
    int_coprime (a,b) /\ int_mul a b = int_pow (int_neg (int_of_num 1)) n
    ==> (?r s. int_abs a = int_pow r n /\ int_abs b = int_pow s n)) /\
    (!p c.
    int_prime p /\
    ~(c = (int_of_num 0)) /\
    (!a b.
    int_coprime (a,b) /\ int_mul a b = int_pow c n
    ==> (?r s. int_abs a = int_pow r n /\ int_abs b = int_pow s n))
    ==> (!a b.
        int_coprime (a,b) /\ int_mul a b = int_pow (int_mul p c) n
        ==> (?r s. int_abs a = int_pow r n /\ int_abs b = int_pow s n))) [58]
      by MIZ3_HOL_BRANCHES [""] 4 (REPEAT CONJ_TAC),6,7,20,26,57;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INT_PRIME_FACTOR_INDUCT),6,58;
  !c a b.
      int_coprime (a,b) /\ int_mul a b = int_pow c n
      ==> (?r s. int_abs a = int_pow r n /\ int_abs b = int_pow s n) [59]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),2,5;
  !a c b.
      int_coprime (a,b) /\ int_mul a b = int_pow c n
      ==> (?r s. int_abs a = int_pow r n /\ int_abs b = int_pow s n) [60]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC I [SWAP_FORALL_THM]),59;
qed
  by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC BINDER_CONV [SWAP_FORALL_THM]),60;
|miz}));;

let INT_COPRIME_POW_ODD = Miz3_inline.prove
 (`!n a b c. ODD n /\ coprime(a,b) /\ a * b = c pow n
             ==> ?r s. a = r pow n /\ b = s pow n`,
  ("@binding:Library/integer.ml:1214:4:INT_COPRIME_POW_ODD:0", {miz|forall n a b c.
    ODD n /\ coprime (a,b) /\ a * b = c pow n
    ==> (exists r s. a = r pow n /\ b = s pow n)
proof
  let n be num;
  let a b c be int;
  assume ODD n /\ coprime (a,b) /\ a * b = c pow n [hyp];
  ((exists r. (if &0 <= a then a else --a) = r pow n)
   ==> (exists r. a = r pow n)) /\
  ((exists s. (if &0 <= b then b else --b) = s pow n)
   ==> (exists s. b = s pow n)) [sufficient4] by ASM_MESON_TAC [INT_POW_NEG; INT_NEG_NEG; NOT_ODD], hyp;
  (exists r. (if &0 <= a then a else --a) = r pow n) /\
  (exists s. (if &0 <= b then b else --b) = s pow n)
  ==> (exists r. a = r pow n) /\ (exists s. b = s pow n) [sufficient3] by MATCH_MP_TAC MONO_AND, sufficient4;
  (exists r s.
       (if &0 <= a then a else --a) = r pow n /\
       (if &0 <= b then b else --b) = s pow n)
  ==> (exists r s. a = r pow n /\ b = s pow n) [sufficient2] by REWRITE_TAC [RIGHT_EXISTS_AND_THM; LEFT_EXISTS_AND_THM], sufficient3;
  (coprime (a,b) /\ a * b = c pow n
   ==> (exists r s. abs a = r pow n /\ abs b = s pow n))
  ==> (exists r s. a = r pow n /\ b = s pow n) [sufficient] by ASM_REWRITE_TAC [INT_ABS], hyp, sufficient2;
qed by MP_TAC
  (SPECL
     [`n:num`;
     `a:int`;
     `b:int`;
     `c:int`] INT_COPRIME_POW_ABS), hyp, sufficient;
|miz}));;

let INT_DIVIDES_PRIME_POW_LE = Miz3_inline.prove
 (`!p q m n. int_prime p /\ int_prime q
             ==> ((p pow m) divides (q pow n) <=>
                  m = 0 \/ abs p = abs q /\ m <= n)`,
  ("@binding:Library/integer.ml:1224:4:INT_DIVIDES_PRIME_POW_LE:0", {miz|!p q m n.
    int_prime p /\ int_prime q
    ==> int_divides (int_pow p m) (int_pow q n) =
        (m = 0 \/ int_abs p = int_abs q /\ m <= n) [1]
proof
  !p q m n.
      int_prime q
      ==> int_prime p
      ==> int_divides (int_pow p m) (int_pow q n) =
          (m = 0 \/ int_abs p = int_abs q /\ m <= n) [2]
  proof
    let p q be int;
    let m n be num;
    assume int_prime q [3];
    assume int_prime p [4];
    m = 0
    ==> int_divides (int_pow p m) (int_pow q n) =
    (m = 0 \/ int_abs p = int_abs q /\ m <= n) [5]
    proof
      assume m = 0 [6];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [INT_POW; INT_DIVIDES_1]),4,3,6;
    ~(m = 0)
    ==> int_divides (int_pow p m) (int_pow q n) =
    (m = 0 \/ int_abs p = int_abs q /\ m <= n) [7]
    proof
      assume ~(m = 0) [8];
      int_divides (int_pow (int_abs p) m) (int_pow (int_abs q) n)
      ==> int_abs p = int_abs q /\ m <= n [9]
      proof
        assume int_divides (int_pow (int_abs p) m)
               (int_pow (int_abs q) n) [10];
        int_abs p = int_abs q /\ (int_abs p = int_abs q ==> m <= n) [11] by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC
  [INT_DIVIDES_POW_LE;
  INT_PRIME_GE_2;
  INT_PRIME_DIVPOW;
  INT_ABS_ABS;
  INT_PRIME_ABS;
  INT_DIVIDES_POW2;
  INT_DIVIDES_PRIME_PRIME]),4,3,8,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "a /\\ (a ==> b) ==> a /\\ b"))),4,3,8,10,11;
      int_abs p = int_abs q /\ m <= n
      ==> int_divides (int_pow (int_abs p) m) (int_pow (int_abs q) n) [12] by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC
  [INT_DIVIDES_POW_LE;
  INT_PRIME_GE_2;
  INT_PRIME_DIVPOW;
  INT_ABS_ABS;
  INT_PRIME_ABS;
  INT_DIVIDES_POW2;
  INT_DIVIDES_PRIME_PRIME]),4,3,8;
      int_divides (int_pow (int_abs p) m) (int_pow (int_abs q) n) =
      (int_abs p = int_abs q /\ m <= n) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (EQ_TAC),4,3,8,9,12;
      int_divides (int_abs (int_pow p m)) (int_abs (int_pow q n)) =
      (int_abs p = int_abs q /\ m <= n) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INT_ABS_POW]),4,3,8,13;
      int_divides (int_abs (int_pow p m)) (int_pow q n) =
      (int_abs p = int_abs q /\ m <= n) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM INT_DIVIDES_RABS]),4,3,8,14;
      int_divides (int_pow p m) (int_pow q n) =
      (int_abs p = int_abs q /\ m <= n) [16]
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
  ("@binding:Library/integer.ml:1238:4:INT_EQ_PRIME_POW_ABS:0", {miz|!p q m n.
    int_prime p /\ int_prime q
    ==> (int_pow (int_abs p) m = int_pow (int_abs q) n) =
        (m = 0 /\ n = 0 \/ int_abs p = int_abs q /\ m = n) [1]
proof
  !p q m n.
      int_prime q
      ==> int_prime p
      ==> (int_pow (int_abs p) m = int_pow (int_abs q) n) =
          (m = 0 /\ n = 0 \/ int_abs p = int_abs q /\ m = n) [2]
  proof
    let p q be int;
    let m n be num;
    assume int_prime q [3];
    assume int_prime p [4];
    int_abs p = int_abs q
    ==> ((m = 0 \/ int_abs p = int_abs q /\ m <= n) /\
    (n = 0 \/ int_abs q = int_abs p /\ n <= m)) =
    (m = 0 /\ n = 0 \/ int_abs p = int_abs q /\ m = n) [5]
    proof
      assume int_abs p = int_abs q [6];
      ((m = 0 \/ m <= n) /\ (n = 0 \/ n <= m)) =
      (m = 0 /\ n = 0 \/ m = n) [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),4,3,6;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,6,7;
    ~(int_abs p = int_abs q)
    ==> ((m = 0 \/ int_abs p = int_abs q /\ m <= n) /\
    (n = 0 \/ int_abs q = int_abs p /\ n <= m)) =
    (m = 0 /\ n = 0 \/ int_abs p = int_abs q /\ m = n) [8]
    proof
      assume ~(int_abs p = int_abs q) [9];
    qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),4,3,9;
    ((m = 0 \/ int_abs p = int_abs q /\ m <= n) /\
    (n = 0 \/ int_abs q = int_abs p /\ n <= m)) =
    (m = 0 /\ n = 0 \/ int_abs p = int_abs q /\ m = n) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "abs p = abs q")),4,3,5,8;
    (int_divides (int_pow p m) (int_pow q n) /\
    int_divides (int_pow q n) (int_pow p m)) =
    (m = 0 /\ n = 0 \/ int_abs p = int_abs q /\ m = n) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [INT_DIVIDES_PRIME_POW_LE; INT_PRIME_ABS]),4,3,10;
    (int_abs (int_pow p m) = int_abs (int_pow q n)) =
    (m = 0 /\ n = 0 \/ int_abs p = int_abs q /\ m = n) [12]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM INT_DIVIDES_ANTISYM_ABS]),4,3,11;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM INT_ABS_POW]),4,3,12;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let INT_EQ_PRIME_POW_POS = Miz3_inline.prove
 (`!p q m n. int_prime p /\ int_prime q /\ &0 <= p /\ &0 <= q
             ==> (p pow m = q pow n <=>
                  m = 0 /\ n = 0 \/ p = q /\ m = n)`,
  ("@binding:Library/integer.ml:1247:4:INT_EQ_PRIME_POW_POS:0", {miz|forall p q m n.
    int_prime p /\ int_prime q /\ &0 <= p /\ &0 <= q
    ==> (p pow m = q pow n <=> m = 0 /\ n = 0 \/ p = q /\ m = n)
proof
  let p q be int;
  let m n be num;
  assume int_prime p /\ int_prime q /\ &0 <= p /\ &0 <= q [hyp];
  (int_prime p /\ int_prime q
   ==> (abs p pow m = abs q pow n <=>
        m = 0 /\ n = 0 \/ abs p = abs q /\ m = n))
  ==> (p pow m = q pow n <=> m = 0 /\ n = 0 \/ p = q /\ m = n) [sufficient] by ASM_SIMP_TAC [INT_ABS], hyp;
qed by MP_TAC
  (SPECL
     [`p:int`;
     `q:int`;
     `m:num`;
     `n:num`] INT_EQ_PRIME_POW_ABS), hyp, sufficient;
|miz}));;

let INT_DIVIDES_FACT_PRIME = Miz3_inline.prove
 (`!p. int_prime p ==> !n. p divides &(FACT n) <=> abs p <= &n`,
  ("@binding:Library/integer.ml:1255:4:INT_DIVIDES_FACT_PRIME:0", {miz|!p. (int_prime p ==> (forall n. p divides &(FACT n) <=> abs p <= &n))
proof
  let p be int;
  assume int_prime p [hyp];
  p divides &(FACT 0) <=> abs p <= &0 [base]
  proof
    p divides &1 <=> p = &0 [sufficient2] by ASM_MESON_TAC [INT_DIVIDES_ONE; INT_PRIME_NEG; INT_PRIME_0; INT_PRIME_1], hyp;
    p divides &1 <=> abs p <= &0 [sufficient] by REWRITE_TAC [INT_ARITH `abs x <= &0 <=> x = &0`], sufficient2;
  qed by REWRITE_TAC [FACT], sufficient;
  now [step]
    let n be num;
    assume p divides &(FACT n) <=> abs p <= &n [hyp2];
    thus p divides &(FACT (SUC n)) <=> abs p <= &(SUC n)
    proof
      p divides &n + &1 \/ abs p <= &n <=> abs p <= &n + &1 [sufficient5] by ASM_MESON_TAC
        [INT_DIVIDES_LE;
        INT_ARITH `x <= n ==> x <= n + &1`;
        INT_DIVIDES_REFL;
        INT_DIVIDES_LABS;
        INT_ARITH `p <= n + &1 ==> p <= n \/ p = n + &1`;
        INT_ARITH `~(&n + &1 = &0)`;
        INT_ARITH `abs(&n + &1) = &n + &1`], hyp, hyp2;
      p divides &(SUC n) \/ abs p <= &n <=> abs p <= &(SUC n) [sufficient4] by REWRITE_TAC [GSYM INT_OF_NUM_SUC], sufficient5;
      p divides &(SUC n * FACT n) <=> abs p <= &(SUC n) [sufficient3] by ASM_SIMP_TAC [INT_PRIME_DIVPROD_EQ; GSYM INT_OF_NUM_MUL], hyp, hyp2, sufficient4;
    qed by REWRITE_TAC [FACT], sufficient3;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

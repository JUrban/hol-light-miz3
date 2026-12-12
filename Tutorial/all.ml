(* ========================================================================= *)
(* HOL basics                                                                *)
(* ========================================================================= *)

(Miz3_inline.theorem "@binding:Tutorial/all.ml:5:0:__miz3_expression_5_0:0" {miz|parameter y b a x be num;
(a * x + b * y + a * y) EXP 3 +
(b * x) EXP 3 +
(a * x + b * y + b * x) EXP 3 +
(a * y) EXP 3 =
(a * x + a * y + b * x) EXP 3 +
(b * y) EXP 3 +
(a * y + b * y + b * x) EXP 3 +
(a * x) EXP 3 by ARITH_RULE;
|miz});;

(* ========================================================================= *)
(* Propositional logic                                                       *)
(* ========================================================================= *)

(Miz3_inline.theorem "@binding:Tutorial/all.ml:15:0:__miz3_expression_15_0:0" {miz|parameter internal output input_a input_b be bool;
(~input_a ==> (internal <=> true)) /\
(~input_b ==> (output <=> internal)) /\
(input_a ==> (output <=> false)) /\
(input_b ==> (output <=> false))
==> (output <=> ~(input_a \/ input_b)) by TAUT;
|miz});;

(Miz3_inline.theorem "@binding:Tutorial/all.ml:22:0:__miz3_expression_22_0:0" {miz|parameter m n p q r a s b t d h c v e w u x i l g k f j o1 i1 o2 i2 o3 i3 be bool;
(i1 /\ i2 <=> a) /\
(i1 /\ i3 <=> b) /\
(i2 /\ i3 <=> c) /\
(i1 /\ c <=> d) /\
(m /\ r <=> e) /\
(m /\ w <=> f) /\
(n /\ w <=> g) /\
(p /\ w <=> h) /\
(q /\ w <=> i) /\
(s /\ x <=> j) /\
(t /\ x <=> k) /\
(v /\ x <=> l) /\
(i1 \/ i2 <=> m) /\
(i1 \/ i3 <=> n) /\
(i1 \/ q <=> p) /\
(i2 \/ i3 <=> q) /\
(i3 \/ a <=> r) /\
(a \/ w <=> s) /\
(b \/ w <=> t) /\
(d \/ h <=> u) /\
(c \/ w <=> v) /\
(~e <=> w) /\
(~u <=> x) /\
(i \/ l <=> o1) /\
(g \/ k <=> o2) /\
(f \/ j <=> o3)
==> (o1 <=> ~i1) /\ (o2 <=> ~i2) /\ (o3 <=> ~i3) by TAUT;
|miz});;

(* ========================================================================= *)
(* Abstractions and quantifiers                                              *)
(* ========================================================================= *)

(Miz3_inline.theorem "@binding:Tutorial/all.ml:55:0:__miz3_expression_55_0:0" {miz|parameter Q be ?143284->bool;
parameter P be ?143296->bool;
((exists x. forall y. P x <=> P y) <=>
 (exists x. Q x) <=>
 (forall y. Q y)) <=>
(exists x. forall y. Q x <=> Q y) <=>
(exists x. P x) <=>
(forall y. P y) by MESON [];
|miz});;

(Miz3_inline.theorem "@binding:Tutorial/all.ml:59:0:__miz3_expression_59_0:0" {miz|parameter P Q be ?143398->?143398->bool;
(forall x y z. P x y /\ P y z ==> P x z) /\
(forall x y z. Q x y /\ Q y z ==> Q x z) /\
(forall x y. P x y ==> P y x) /\
(forall x y. P x y \/ Q x y)
==> (forall x y. P x y) \/ (forall x y. Q x y) by MESON [];
|miz});;

let ewd1062 = (Miz3_inline.theorem "@binding:Tutorial/all.ml:66:4:ewd1062:0" {miz|parameter f g be num->num;
(forall x. x <= x) /\
(forall x y z. x <= y /\ y <= z ==> x <= z) /\
(forall x y. f x <= y <=> x <= g y)
==> (forall x y. x <= y ==> f x <= f y) /\
    (forall x y. x <= y ==> g x <= g y) by MESON [];
|miz});;

let ewd1062 = (Miz3_inline.theorem "@binding:Tutorial/all.ml:73:4:ewd1062:0" {miz|parameter f g be ?143579->?143579;
parameter R be ?143579->?143579->bool;
(forall x. R x x) /\
(forall x y z. R x y /\ R y z ==> R x z) /\
(forall x y. R (f x) y <=> R x (g y))
==> (forall x y. R x y ==> R (f x) (f y)) /\
    (forall x y. R x y ==> R (g x) (g y)) by MESON [];
|miz});;

(Miz3_inline.theorem "@binding:Tutorial/all.ml:80:0:__miz3_expression_80_0:0" {miz|parameter f be ?143599->?143600;
parameter g be ?143600->?143599;
(existsunique x. g (f x) = x) <=> (existsunique y. f (g y) = y) by MESON [];
|miz});;

(Miz3_inline.theorem "@binding:Tutorial/all.ml:82:0:__miz3_expression_82_0:0" {miz|parameter n m p be num;
m + n + p = n + m + p by MESON [ADD_ASSOC; ADD_SYM];
|miz});;

(* ========================================================================= *)
(* Tactics and tacticals                                                     *)
(* ========================================================================= *)

g `2 <= n /\ n <= 2 ==> f(2,2) + n < f(n,n) + 7`;;
e DISCH_TAC;;
b();;
e(CONV_TAC(REWRITE_CONV[LE_ANTISYM]));;
e(SIMP_TAC[]);;
e(ONCE_REWRITE_TAC[EQ_SYM_EQ]);;
e DISCH_TAC;;
e(ASM_REWRITE_TAC[]);;
e(CONV_TAC ARITH_RULE);;
let trivial = (Miz3_inline.theorem "@binding:Tutorial/all.ml:97:4:trivial:0" {miz|parameter f be num#num->num;
parameter n be num;
2 <= n /\ n <= 2 ==> f (2,2) + n < f (n,n) + 7
proof
  n = 2 ==> f (n,n) + n < f (n,n) + 7 [sufficient3]
  proof
    assume n = 2 [hyp];
  qed by (ASM_REWRITE_TAC [] THEN CONV_TAC ARITH_RULE), hyp;
  2 = n ==> f (n,n) + n < f (n,n) + 7 [sufficient2] by ONCE_REWRITE_TAC [EQ_SYM_EQ], sufficient3;
  2 = n ==> f (2,2) + n < f (n,n) + 7 [sufficient] by SIMP_TAC [], sufficient2;
qed by CONV_TAC (REWRITE_CONV [LE_ANTISYM]), sufficient;
|miz});;

g `2 <= n /\ n <= 2 ==> f(2,2) + n < f(n,n) + 7`;;
e(CONV_TAC(REWRITE_CONV[LE_ANTISYM]));;
e(SIMP_TAC[]);;
e(ONCE_REWRITE_TAC[EQ_SYM_EQ]);;
e DISCH_TAC;;
e(ASM_REWRITE_TAC[]);;
e(CONV_TAC ARITH_RULE);;
let trivial = (Miz3_inline.theorem "@binding:Tutorial/all.ml:106:4:trivial:0" {miz|parameter f be num#num->num;
parameter n be num;
2 <= n /\ n <= 2 ==> f (2,2) + n < f (n,n) + 7
proof
  n = 2 ==> f (n,n) + n < f (n,n) + 7 [sufficient3]
  proof
    assume n = 2 [hyp];
  qed by (ASM_REWRITE_TAC [] THEN CONV_TAC ARITH_RULE), hyp;
  2 = n ==> f (n,n) + n < f (n,n) + 7 [sufficient2] by ONCE_REWRITE_TAC [EQ_SYM_EQ], sufficient3;
  2 = n ==> f (2,2) + n < f (n,n) + 7 [sufficient] by SIMP_TAC [], sufficient2;
qed by CONV_TAC (REWRITE_CONV [LE_ANTISYM]), sufficient;
|miz});;

g `2 <= n /\ n <= 2 ==> f(2,2) + n < f(n,n) + 7`;;
e(CONV_TAC(REWRITE_CONV[LE_ANTISYM]) THEN
  SIMP_TAC[] THEN ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC ARITH_RULE);;
let trivial = (Miz3_inline.theorem "@binding:Tutorial/all.ml:112:4:trivial:0" {miz|parameter f be num#num->num;
parameter n be num;
2 <= n /\ n <= 2 ==> f (2,2) + n < f (n,n) + 7
proof
  n = 2 ==> f (n,n) + n < f (n,n) + 7 [sufficient3]
  proof
    assume n = 2 [hyp];
  qed by (ASM_REWRITE_TAC [] THEN CONV_TAC ARITH_RULE), hyp;
  2 = n ==> f (n,n) + n < f (n,n) + 7 [sufficient2] by ONCE_REWRITE_TAC [EQ_SYM_EQ], sufficient3;
  2 = n ==> f (2,2) + n < f (n,n) + 7 [sufficient] by SIMP_TAC [], sufficient2;
qed by CONV_TAC (REWRITE_CONV [LE_ANTISYM]), sufficient;
|miz});;

let trivial = Miz3_inline.prove
 (`2 <= n /\ n <= 2 ==> f(2,2) + n < f(n,n) + 7`,
  ("@binding:Tutorial/all.ml:114:4:trivial:0", {miz|parameter f be num#num->num;
parameter n be num;
2 <= n /\ n <= 2 ==> f (2,2) + n < f (n,n) + 7
proof
  n = 2 ==> f (n,n) + n < f (n,n) + 7 [sufficient3]
  proof
    assume n = 2 [hyp];
  qed by (ASM_REWRITE_TAC [] THEN CONV_TAC ARITH_RULE), hyp;
  2 = n ==> f (n,n) + n < f (n,n) + 7 [sufficient2] by ONCE_REWRITE_TAC [EQ_SYM_EQ], sufficient3;
  2 = n ==> f (2,2) + n < f (n,n) + 7 [sufficient] by SIMP_TAC [], sufficient2;
qed by CONV_TAC (REWRITE_CONV [LE_ANTISYM]), sufficient;
|miz}));;

let trivial = Miz3_inline.prove
 (`!x y:real. &0 < x * y ==> (&0 < x <=> &0 < y)`,
  ("@binding:Tutorial/all.ml:120:4:trivial:0", {miz|forall x y. &0 < x * y ==> (&0 < x <=> &0 < y)
proof
  let x y be real;
  (&0 <= x /\ &0 <= --y ==> &0 <= x * --y)
  ==> (&0 <= --x /\ &0 <= y ==> &0 <= --x * y)
  ==> &0 < x * y
  ==> (&0 < x <=> &0 < y) [sufficient2] by REAL_ARITH_TAC;
  (&0 <= --x /\ &0 <= y ==> &0 <= --x * y)
  ==> &0 < x * y
  ==> (&0 < x <=> &0 < y) [sufficient] by MP_TAC
    (SPECL [`x:real`; `--y`]
       (Miz3_import_facts.get "@binding:realax.ml:1743:23:REAL_LE_MUL:0")), sufficient2;
qed by MP_TAC
  (SPECL [`--x`; `y:real`]
     (Miz3_import_facts.get "@binding:realax.ml:1743:23:REAL_LE_MUL:0")), sufficient;
|miz}));;

let trivial = Miz3_inline.prove
 (`!x y:real. &0 < x * y ==> (&0 < x <=> &0 < y)`,
  ("@binding:Tutorial/all.ml:125:4:trivial:0", {miz|forall x y. &0 < x * y ==> (&0 < x <=> &0 < y)
proof
  (forall x y.
       &0 < x * y ==> (&0 < x <=> &0 < y) <=>
       &0 < y * x ==> (&0 < y <=> &0 < x)) /\
  (forall x y. x <= y ==> &0 < x * y ==> (&0 < x <=> &0 < y)) [sufficient]
  proof
    thus forall x y.
        &0 < x * y ==> (&0 < x <=> &0 < y) <=>
        &0 < y * x ==> (&0 < y <=> &0 < x)
    proof
      let x y be real;
      (&0 <= --x /\ &0 <= y ==> &0 <= --x * y)
      ==> (&0 < x * y ==> (&0 < x <=> &0 < y) <=>
           &0 < y * x ==> (&0 < y <=> &0 < x)) [sufficient3] by REAL_ARITH_TAC;
    qed by MP_TAC
      (SPECL [`--x`; `y:real`]
         (Miz3_import_facts.get "@binding:realax.ml:1743:23:REAL_LE_MUL:0")), sufficient3;
    thus forall x y. x <= y ==> &0 < x * y ==> (&0 < x <=> &0 < y)
    proof
      let x y be real;
      (&0 <= --x /\ &0 <= y ==> &0 <= --x * y)
      ==> x <= y
      ==> &0 < x * y
      ==> (&0 < x <=> &0 < y) [sufficient2] by REAL_ARITH_TAC;
    qed by MP_TAC
      (SPECL [`--x`; `y:real`]
         (Miz3_import_facts.get "@binding:realax.ml:1743:23:REAL_LE_MUL:0")), sufficient2;
  end;
qed by MATCH_MP_TAC REAL_WLOG_LE, sufficient;
|miz}));;

let SUM_OF_NUMBERS = Miz3_inline.prove
 (`!n. nsum(1..n) (\i. i) = (n * (n + 1)) DIV 2`,
  ("@binding:Tutorial/all.ml:130:4:SUM_OF_NUMBERS:0", {miz|forall n. nsum (1..n) (\i. i) = (n * (n + 1)) DIV 2
proof
  nsum (1..0) (\i. i) = (0 * (0 + 1)) DIV 2 [base] by (ASM_REWRITE_TAC [NSUM_CLAUSES_NUMSEG] THEN ARITH_TAC);
  now [step]
    let n be num;
    assume nsum (1..n) (\i. i) = (n * (n + 1)) DIV 2 [hyp];
    thus nsum (1..SUC n) (\i. i) = (SUC n * (SUC n + 1)) DIV 2 by (ASM_REWRITE_TAC [NSUM_CLAUSES_NUMSEG] THEN ARITH_TAC), hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let SUM_OF_SQUARES = Miz3_inline.prove
 (`!n. nsum(1..n) (\i. i * i) = (n * (n + 1) * (2 * n + 1)) DIV 6`,
  ("@binding:Tutorial/all.ml:134:4:SUM_OF_SQUARES:0", {miz|forall n. nsum (1..n) (\i. i * i) = (n * (n + 1) * (2 * n + 1)) DIV 6
proof
  nsum (1..0) (\i. i * i) = (0 * (0 + 1) * (2 * 0 + 1)) DIV 6 [base] by (ASM_REWRITE_TAC [NSUM_CLAUSES_NUMSEG] THEN ARITH_TAC);
  now [step]
    let n be num;
    assume nsum (1..n) (\i. i * i) = (n * (n + 1) * (2 * n + 1)) DIV 6 [hyp];
    thus nsum (1..SUC n) (\i. i * i) =
    (SUC n * (SUC n + 1) * (2 * SUC n + 1)) DIV 6 by (ASM_REWRITE_TAC [NSUM_CLAUSES_NUMSEG] THEN ARITH_TAC), hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let SUM_OF_CUBES = Miz3_inline.prove
 (`!n. nsum(1..n) (\i. i*i*i) = (n * n * (n + 1) * (n + 1)) DIV 4`,
  ("@binding:Tutorial/all.ml:138:4:SUM_OF_CUBES:0", {miz|!n. (nsum (1..n) (\i. i * i * i) = (n * n * (n + 1) * (n + 1)) DIV 4)
proof
  nsum (1..0) (\i. i * i * i) = (0 * 0 * (0 + 1) * (0 + 1)) DIV 4 [base] by (ASM_REWRITE_TAC [NSUM_CLAUSES_NUMSEG] THEN ARITH_TAC);
  now [step]
    let n be num;
    assume nsum (1..n) (\i. i * i * i) = (n * n * (n + 1) * (n + 1)) DIV 4 [hyp];
    thus nsum (1..SUC n) (\i. i * i * i) =
    (SUC n * SUC n * (SUC n + 1) * (SUC n + 1)) DIV 4 by (ASM_REWRITE_TAC [NSUM_CLAUSES_NUMSEG] THEN ARITH_TAC), hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

(* ========================================================================= *)
(* HOL's number systems                                                      *)
(* ========================================================================= *)

(Miz3_inline.theorem "@binding:Tutorial/all.ml:146:0:__miz3_expression_146_0:0" {miz|forall x y. abs x - abs y <= abs (x - y) by REAL_ARITH;
|miz});;

(Miz3_inline.theorem "@binding:Tutorial/all.ml:148:0:__miz3_expression_148_0:0" {miz|!(a:int) b a' b' D. ((a pow 2 - D * b pow 2) * (a' pow 2 - D * b' pow 2) =
(a * a' + D * b * b') pow 2 - D * (a * b' + a' * b) pow 2) by INT_ARITH;
|miz});;

(Miz3_inline.theorem "@binding:Tutorial/all.ml:153:0:__miz3_expression_153_0:0" {miz|forall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11.
    x3 = abs x2 - x1 /\
    x4 = abs x3 - x2 /\
    x5 = abs x4 - x3 /\
    x6 = abs x5 - x4 /\
    x7 = abs x6 - x5 /\
    x8 = abs x7 - x6 /\
    x9 = abs x8 - x7 /\
    x10 = abs x9 - x8 /\
    x11 = abs x10 - x9
    ==> x1 = x10 /\ x2 = x11 by REAL_ARITH;
|miz});;

(Miz3_inline.theorem "@binding:Tutorial/all.ml:166:0:__miz3_expression_166_0:0" {miz|forall x y. x < y ==> x < (x + y) / &2 /\ (x + y) / &2 < y by REAL_ARITH;
|miz});;

(Miz3_inline.theorem "@binding:Tutorial/all.ml:168:0:__miz3_expression_168_0:0" {miz|parameter x1 x2 x3 x4 be real;
(x1 pow 2 + x2 pow 2 + x3 pow 2 + x4 pow 2) pow 2 =
&1 / &6 *
((x1 + x2) pow 4 +
 (x1 + x3) pow 4 +
 (x1 + x4) pow 4 +
 (x2 + x3) pow 4 +
 (x2 + x4) pow 4 +
 (x3 + x4) pow 4) +
&1 / &6 *
((x1 - x2) pow 4 +
 (x1 - x3) pow 4 +
 (x1 - x4) pow 4 +
 (x2 - x3) pow 4 +
 (x2 - x4) pow 4 +
 (x3 - x4) pow 4) by REAL_ARITH;
|miz});;

(Miz3_inline.theorem "@binding:Tutorial/all.ml:175:0:__miz3_expression_175_0:0" {miz|parameter x be num;
x < 2 ==> 2 * x + 1 < 4 by ARITH_RULE;
|miz});;

(**** Fails
ARITH_RULE `~(2 * m + 1 = 2 * n)`;;
 ****)

(Miz3_inline.theorem "@binding:Tutorial/all.ml:181:0:__miz3_expression_181_0:0" {miz|parameter x be num;
x < 2 EXP 30 ==> (429496730 * x) DIV 2 EXP 32 = x DIV 10 by ARITH_RULE;
|miz});;

(**** Fails
ARITH_RULE `x <= 2 EXP 30 ==> (429496730 * x) DIV (2 EXP 32) = x DIV 10`;;
 ****)

(**** Fails
ARITH_RULE `1 <= x /\ 1 <= y ==> 1 <= x * y`;;
 ****)

(**** Fails
REAL_ARITH `!x y:real. x = y ==> x * y = y pow 2`;;
 ****)

prioritize_real();;

(Miz3_inline.theorem "@binding:Tutorial/all.ml:197:0:__miz3_expression_197_0:0" {miz|parameter s a b c be real;
s = (a + b + c) / &2
==> s * (s - b) * (s - c) +
    s * (s - c) * (s - a) +
    s * (s - a) * (s - b) - (s - a) * (s - b) * (s - c) =
    a * b * c by REAL_RING;
|miz});;

(Miz3_inline.theorem "@binding:Tutorial/all.ml:203:0:__miz3_expression_203_0:0" {miz|parameter a x be real;
a pow 2 = &2 /\ x pow 2 + a * x + &1 = &0 ==> x pow 4 + &1 = &0 by REAL_RING;
|miz});;

(Miz3_inline.theorem "@binding:Tutorial/all.ml:205:0:__miz3_expression_205_0:0" {miz|parameter c a x y b be real;
a * x pow 2 + b * x + c = &0 /\
a * y pow 2 + b * y + c = &0 /\
~(x = y)
==> a * x * y = c /\ a * (x + y) + b = &0 by REAL_RING;
|miz});;

(Miz3_inline.theorem "@binding:Tutorial/all.ml:211:0:__miz3_expression_211_0:0" {miz|parameter a2 a1 z a0 x q w p be real;
p = (&3 * a1 - a2 pow 2) / &3 /\
q = (&9 * a1 * a2 - &27 * a0 - &2 * a2 pow 3) / &27 /\
x = z + a2 / &3 /\
x * w = w pow 2 - p / &3
==> (z pow 3 + a2 * z pow 2 + a1 * z + a0 = &0 <=>
     (if p = &0
      then x pow 3 = q
      else w pow 3 pow 2 - q * w pow 3 - p pow 3 / &27 = &0)) by REAL_RING;
|miz});;

(Miz3_inline.theorem "@binding:Tutorial/all.ml:220:0:__miz3_expression_220_0:0" {miz|parameter x be real;
&0 < x ==> &1 / x - &1 / (&1 + x) = &1 / (x * (&1 + x)) by REAL_FIELD;
|miz});;

(Miz3_inline.theorem "@binding:Tutorial/all.ml:222:0:__miz3_expression_222_0:0" {miz|parameter c x b s a be real;
s pow 2 = b pow 2 - &4 * a * c
==> (a * x pow 2 + b * x + c = &0 <=>
     (if a = &0
      then if b = &0
           then if c = &0 then true else false
           else x = --c / b
      else x = (--b + s) / (&2 * a) \/ x = (--b + --s) / (&2 * a))) by REAL_FIELD;
|miz});;

(**** This needs an external SDP solver to assist with proof

needs "Examples/sos.ml";;

SOS_RULE `1 <= x /\ 1 <= y ==> 1 <= x * y`;;

REAL_SOS
 `!a1 a2 a3 a4:real.
      &0 <= a1 /\ &0 <= a2 /\ &0 <= a3 /\ &0 <= a4
      ==> a1 pow 2 +
          ((a1 + a2) / &2) pow 2 +
          ((a1 + a2 + a3) / &3) pow 2 +
          ((a1 + a2 + a3 + a4) / &4) pow 2
         <= &4 * (a1 pow 2 + a2 pow 2 + a3 pow 2 + a4 pow 2)`;;

REAL_SOS
 `!a b c:real.
      a >= &0 /\ b >= &0 /\ c >= &0
      ==> &3 / &2 * (b + c) * (a + c) * (a + b) <=
          a * (a + c) * (a + b) +
          b * (b + c) * (a + b) +
          c * (b + c) * (a + c)`;;

SOS_CONV `&2 * x pow 4 + &2 * x pow 3 * y - x pow 2 * y pow 2 + &5 * y pow 4`;;

PURE_SOS
`x pow 4 + &2 * x pow 2 * z + x pow 2 - &2 * x * y * z +
          &2 * y pow 2 * z pow 2 + &2 * y * z pow 2 + &2 * z pow 2 - &2 * x +
          &2 *  y * z + &1 >= &0`;;

*****)

needs "Examples/cooper.ml";;

(Miz3_inline.theorem "@binding:Tutorial/all.ml:265:0:__miz3_expression_265_0:0" {miz|parameter n be num;
ODD n ==> 2 * n DIV 2 < n by COOPER_RULE;
|miz});;

(Miz3_inline.theorem "@binding:Tutorial/all.ml:267:0:__miz3_expression_267_0:0" {miz|forall n. n >= 8 ==> (exists a b. n = 3 * a + 5 * b) by COOPER_RULE;
|miz});;

needs "Rqe/make.ml";;

(Miz3_inline.theorem "@binding:Tutorial/all.ml:271:0:__miz3_expression_271_0:0" {miz|(forall x. &0 <= x ==> (exists y. y pow 2 = x)) <=> true by REAL_QELIM_CONV `!x. &0 <= x ==> ?y. y pow 2 = x`;
|miz});;

(* ========================================================================= *)
(* Inductive definitions                                                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Bug puzzle.                                                               *)
(* ------------------------------------------------------------------------- *)

prioritize_real();;

let move = new_definition
 `move ((ax,ay),(bx,by),(cx,cy)) ((ax',ay'),(bx',by'),(cx',cy')) <=>
        (?a. ax' = ax + a * (cx - bx) /\ ay' = ay + a * (cy - by) /\
             bx' = bx /\ by' = by /\ cx' = cx /\ cy' = cy) \/
        (?b. bx' = bx + b * (ax - cx) /\ by' = by + b * (ay - cy) /\
             ax' = ax /\ ay' = ay /\ cx' = cx /\ cy' = cy) \/
        (?c. ax' = ax /\ ay' = ay /\ bx' = bx /\ by' = by /\
             cx' = cx + c * (bx - ax) /\ cy' = cy + c * (by - ay))`;;

let reachable_RULES,reachable_INDUCT,reachable_CASES =
 new_inductive_definition
  `(!p. reachable p p) /\
   (!p q r. move p q /\ reachable q r ==> reachable p r)`;;

let oriented_area = new_definition
 `oriented_area ((ax,ay),(bx,by),(cx,cy)) =
      ((bx - ax) * (cy - ay) - (cx - ax) * (by - ay)) / &2`;;

let MOVE_INVARIANT = Miz3_inline.prove
 (`!p p'. move p p' ==> oriented_area p = oriented_area p'`,
  ("@binding:Tutorial/all.ml:301:4:MOVE_INVARIANT:0", {miz|forall p p'. move p p' ==> oriented_area p = oriented_area p' by (REWRITE_TAC [FORALL_PAIR_THM; move; oriented_area] THEN CONV_TAC REAL_RING);
|miz}));;

let REACHABLE_INVARIANT = Miz3_inline.prove
 (`!p p'. reachable p p' ==> oriented_area p = oriented_area p'`,
  ("@binding:Tutorial/all.ml:305:4:REACHABLE_INVARIANT:0", {miz|forall p p'. reachable p p' ==> oriented_area p = oriented_area p'
proof
  (forall p. oriented_area p = oriented_area p) /\
  (forall p q r.
       move p q /\ oriented_area q = oriented_area r
       ==> oriented_area p = oriented_area r) [sufficient] by MESON_TAC [MOVE_INVARIANT];
qed by MATCH_MP_TAC reachable_INDUCT, sufficient;
|miz}));;

let IMPOSSIBILITY_B = Miz3_inline.prove
 (`~(reachable ((&0,&0),(&3,&0),(&0,&3)) ((&1,&2),(&2,&5),(-- &2,&3)) \/
     reachable ((&0,&0),(&3,&0),(&0,&3)) ((&1,&2),(-- &2,&3),(&2,&5)) \/
     reachable ((&0,&0),(&3,&0),(&0,&3)) ((&2,&5),(&1,&2),(-- &2,&3)) \/
     reachable ((&0,&0),(&3,&0),(&0,&3)) ((&2,&5),(-- &2,&3),(&1,&2)) \/
     reachable ((&0,&0),(&3,&0),(&0,&3)) ((-- &2,&3),(&1,&2),(&2,&5)) \/
     reachable ((&0,&0),(&3,&0),(&0,&3)) ((-- &2,&3),(&2,&5),(&1,&2)))`,
  ("@binding:Tutorial/all.ml:309:4:IMPOSSIBILITY_B:0", {miz|~(reachable ((&0,&0),(&3,&0),&0,&3) ((&1,&2),(&2,&5),-- &2,&3) \/
  reachable ((&0,&0),(&3,&0),&0,&3) ((&1,&2),(-- &2,&3),&2,&5) \/
  reachable ((&0,&0),(&3,&0),&0,&3) ((&2,&5),(&1,&2),-- &2,&3) \/
  reachable ((&0,&0),(&3,&0),&0,&3) ((&2,&5),(-- &2,&3),&1,&2) \/
  reachable ((&0,&0),(&3,&0),&0,&3) ((-- &2,&3),(&1,&2),&2,&5) \/
  reachable ((&0,&0),(&3,&0),&0,&3) ((-- &2,&3),(&2,&5),&1,&2))
proof
  now [branch]
    assume reachable ((&0,&0),(&3,&0),&0,&3) ((&1,&2),(&2,&5),-- &2,&3) [hyp];
    thus false
    proof
      oriented_area ((&0,&0),(&3,&0),&0,&3) =
      oriented_area ((&1,&2),(&2,&5),-- &2,&3) [fact] by MATCH_MP REACHABLE_INVARIANT, hyp;
      oriented_area ((&0,&0),(&3,&0),&0,&3) =
      oriented_area ((&1,&2),(&2,&5),-- &2,&3)
      ==> false [sufficient] by (REWRITE_TAC [oriented_area] THEN REAL_ARITH_TAC), hyp;
    qed by MATCH_MP_TAC, sufficient, fact;
  end;
  now [branch2]
    assume reachable ((&0,&0),(&3,&0),&0,&3) ((&1,&2),(-- &2,&3),&2,&5) [hyp2];
    thus false
    proof
      oriented_area ((&0,&0),(&3,&0),&0,&3) =
      oriented_area ((&1,&2),(-- &2,&3),&2,&5) [fact2] by MATCH_MP REACHABLE_INVARIANT, hyp2;
      oriented_area ((&0,&0),(&3,&0),&0,&3) =
      oriented_area ((&1,&2),(-- &2,&3),&2,&5)
      ==> false [sufficient2] by (REWRITE_TAC [oriented_area] THEN REAL_ARITH_TAC), hyp2;
    qed by MATCH_MP_TAC, sufficient2, fact2;
  end;
  now [branch3]
    assume reachable ((&0,&0),(&3,&0),&0,&3) ((&2,&5),(&1,&2),-- &2,&3) [hyp3];
    thus false
    proof
      oriented_area ((&0,&0),(&3,&0),&0,&3) =
      oriented_area ((&2,&5),(&1,&2),-- &2,&3) [fact3] by MATCH_MP REACHABLE_INVARIANT, hyp3;
      oriented_area ((&0,&0),(&3,&0),&0,&3) =
      oriented_area ((&2,&5),(&1,&2),-- &2,&3)
      ==> false [sufficient3] by (REWRITE_TAC [oriented_area] THEN REAL_ARITH_TAC), hyp3;
    qed by MATCH_MP_TAC, sufficient3, fact3;
  end;
  now [branch4]
    assume reachable ((&0,&0),(&3,&0),&0,&3) ((&2,&5),(-- &2,&3),&1,&2) [hyp4];
    thus false
    proof
      oriented_area ((&0,&0),(&3,&0),&0,&3) =
      oriented_area ((&2,&5),(-- &2,&3),&1,&2) [fact4] by MATCH_MP REACHABLE_INVARIANT, hyp4;
      oriented_area ((&0,&0),(&3,&0),&0,&3) =
      oriented_area ((&2,&5),(-- &2,&3),&1,&2)
      ==> false [sufficient4] by (REWRITE_TAC [oriented_area] THEN REAL_ARITH_TAC), hyp4;
    qed by MATCH_MP_TAC, sufficient4, fact4;
  end;
  now [branch5]
    assume reachable ((&0,&0),(&3,&0),&0,&3) ((-- &2,&3),(&1,&2),&2,&5) [hyp5];
    thus false
    proof
      oriented_area ((&0,&0),(&3,&0),&0,&3) =
      oriented_area ((-- &2,&3),(&1,&2),&2,&5) [fact5] by MATCH_MP REACHABLE_INVARIANT, hyp5;
      oriented_area ((&0,&0),(&3,&0),&0,&3) =
      oriented_area ((-- &2,&3),(&1,&2),&2,&5)
      ==> false [sufficient5] by (REWRITE_TAC [oriented_area] THEN REAL_ARITH_TAC), hyp5;
    qed by MATCH_MP_TAC, sufficient5, fact5;
  end;
  now [branch6]
    assume reachable ((&0,&0),(&3,&0),&0,&3) ((-- &2,&3),(&2,&5),&1,&2) [hyp6];
    thus false
    proof
      oriented_area ((&0,&0),(&3,&0),&0,&3) =
      oriented_area ((-- &2,&3),(&2,&5),&1,&2) [fact6] by MATCH_MP REACHABLE_INVARIANT, hyp6;
      oriented_area ((&0,&0),(&3,&0),&0,&3) =
      oriented_area ((-- &2,&3),(&2,&5),&1,&2)
      ==> false [sufficient6] by (REWRITE_TAC [oriented_area] THEN REAL_ARITH_TAC), hyp6;
    qed by MATCH_MP_TAC, sufficient6, fact6;
  end;
qed by STRIP_TAC, branch, branch2, branch3, branch4, branch5, branch6;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Verification of a simple concurrent program.                              *)
(* ------------------------------------------------------------------------- *)

let init = new_definition
 `init (x,y,pc1,pc2,sem) <=>
        pc1 = 10 /\ pc2 = 10 /\ x = 0 /\ y = 0 /\ sem = 1`;;

let trans = new_definition
 `trans (x,y,pc1,pc2,sem) (x',y',pc1',pc2',sem') <=>
        pc1 = 10 /\ sem > 0 /\ pc1' = 20 /\ sem' = sem - 1 /\
                   (x',y',pc2') = (x,y,pc2) \/
        pc2 = 10 /\ sem > 0 /\ pc2' = 20 /\ sem' = sem - 1 /\
                   (x',y',pc1') = (x,y,pc1) \/
        pc1 = 20 /\ pc1' = 30 /\ x' = x + 1 /\
                   (y',pc2',sem') = (y,pc2,sem) \/
        pc2 = 20 /\ pc2' = 30 /\ y' = y + 1 /\ x' = x /\
                   pc1' = pc1 /\ sem' = sem \/
        pc1 = 30 /\ pc1' = 10 /\ sem' = sem + 1 /\
                   (x',y',pc2') = (x,y,pc2) \/
        pc2 = 30 /\ pc2' = 10 /\ sem' = sem + 1 /\
                   (x',y',pc1') = (x,y,pc1)`;;

let mutex = new_definition
 `mutex (x,y,pc1,pc2,sem) <=> pc1 = 10 \/ pc2 = 10`;;

let indinv = new_definition
 `indinv (x:num,y:num,pc1,pc2,sem) <=>
        sem + (if pc1 = 10 then 0 else 1) + (if pc2 = 10 then 0 else 1) = 1`;;

needs "Library/rstc.ml";;

let INDUCTIVE_INVARIANT = Miz3_inline.prove
 (`!init invariant transition P.
        (!s. init s ==> invariant s) /\
        (!s s'. invariant s /\ transition s s' ==> invariant s') /\
        (!s. invariant s ==> P s)
        ==> !s s':A. init s /\ RTC transition s s' ==> P s'`,
  ("@binding:Tutorial/all.ml:351:4:INDUCTIVE_INVARIANT:0", {miz|!init (invariant:A->bool) (transition:A->A->bool) (P:A->bool). ((forall s. init s ==> invariant s) /\
(forall s s'. invariant s /\ transition s s' ==> invariant s') /\
(forall s. invariant s ==> P s)
==> (forall s s'. init s /\ RTC transition s s' ==> P s'))
proof
  now [sufficient]
    let invariant init' P be A->bool;
    let transition be A->A->bool;
    thus (forall s. init' s ==> invariant s) /\
    (forall s s'. invariant s /\ transition s s' ==> invariant s') /\
    (forall s. invariant s ==> P s)
    ==> (forall s s'. init' s /\ RTC transition s s' ==> P s')
    proof
      ((forall x y.
            transition x y ==> (\s s'. invariant s ==> invariant s') x y) /\
       (forall x. (\s s'. invariant s ==> invariant s') x x) /\
       (forall x y z.
            (\s s'. invariant s ==> invariant s') x y /\
            (\s s'. invariant s ==> invariant s') y z
            ==> (\s s'. invariant s ==> invariant s') x z)
       ==> (forall x y.
                RTC transition x y
                ==> (\s s'. invariant s ==> invariant s') x y))
      ==> (forall s. init' s ==> invariant s) /\
          (forall s s'. invariant s /\ transition s s' ==> invariant s') /\
          (forall s. invariant s ==> P s)
      ==> (forall s s'. init' s /\ RTC transition s s' ==> P s') [sufficient2] by MESON_TAC [];
    qed by MP_TAC
      (ISPECL
         [`transition:A->A->bool`;
         `\s s':A. invariant s ==> invariant s'`] RTC_INDUCT), sufficient2;
  end;
qed by REPEAT GEN_TAC, sufficient;
|miz}));;

let MUTEX = Miz3_inline.prove
 (`!s s'. init s /\ RTC trans s s' ==> mutex s'`,
  ("@binding:Tutorial/all.ml:362:4:MUTEX:0", {miz|forall s s'. init s /\ RTC trans s s' ==> mutex s'
proof
  exists invariant.
      (forall s. init s ==> invariant s) /\
      (forall s s'. invariant s /\ trans s s' ==> invariant s') /\
      (forall s. invariant s ==> mutex s) [sufficient]
  proof
    take indinv;
  qed by (REWRITE_TAC [init; trans; indinv; mutex; FORALL_PAIR_THM; PAIR_EQ] THEN ARITH_TAC);
qed by MATCH_MP_TAC INDUCTIVE_INVARIANT, sufficient;
|miz}));;

(* ========================================================================= *)
(* Wellfounded induction                                                     *)
(* ========================================================================= *)

let NSQRT_2 = Miz3_inline.prove
 (`!p q. p * p = 2 * q * q ==> q = 0`,
  ("@binding:Tutorial/all.ml:372:4:NSQRT_2:0", {miz|forall p q. p * p = 2 * q * q ==> q = 0
proof
  forall p q.
      (forall m q. m < p ==> m * m = 2 * q * q ==> q = 0)
      ==> p * p = 2 * q * q
      ==> q = 0 [sufficient2]
  proof
    let p q be num;
    assume forall m q. m < p ==> m * m = 2 * q * q ==> q = 0 [hyp];
    assume p * p = 2 * q * q [hyp2];
    EVEN (p * p) <=> EVEN (2 * q * q) [fact] by AP_TERM `EVEN`, hyp2;
    now [sufficient6]
      let m be num;
      assume forall m' q. m' < 2 * m ==> m' * m' = 2 * q * q ==> q = 0 [hyp3];
      assume (2 * m) * 2 * m = 2 * q * q [hyp4];
      thus q = 0
      proof
        q < 2 * m ==> q * q = 2 * m * m ==> m = 0 [fact2] by SPECL [`q:num`; `m:num`], hyp3;
        2 * m <= q ==> q = 0 [sufficient8] by ASM_MESON_TAC
          [LE_MULT2; MULT_EQ_0; ARITH_RULE `2 * x <= x <=> x = 0`], hyp4;
        (q < 2 * m ==> q * q = 2 * m * m ==> m = 0) ==> q = 0 [sufficient7] by ASM_REWRITE_TAC
          [ARITH_RULE
             `q < 2 * m ==> q * q = 2 * m * m ==> m = 0 <=>
            (2 * m) * 2 * m = 2 * q * q ==> 2 * m <= q`], hyp4, sufficient8;
      qed by MATCH_MP_TAC, sufficient7, fact2;
    end;
    (exists m. p = 2 * m) ==> q = 0 [sufficient5] by DISCH_THEN (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC), hyp, hyp2, sufficient6;
    EVEN p ==> q = 0 [sufficient4] by REWRITE_TAC [EVEN_EXISTS], sufficient5;
    (EVEN (p * p) <=> EVEN (2 * q * q)) ==> q = 0 [sufficient3] by REWRITE_TAC [EVEN_MULT; ARITH], sufficient4;
  qed by MATCH_MP_TAC, sufficient3, fact;
  forall p.
      (forall m. m < p ==> (forall q. m * m = 2 * q * q ==> q = 0))
      ==> (forall q. p * p = 2 * q * q ==> q = 0) [sufficient] by REWRITE_TAC [RIGHT_IMP_FORALL_THM], sufficient2;
qed by MATCH_MP_TAC num_WF, sufficient;
|miz}));;

(* ========================================================================= *)
(* Changing proof style                                                      *)
(* ========================================================================= *)

let fix ts = MAP_EVERY X_GEN_TAC ts;;

let assume lab t =
  DISCH_THEN(fun th -> if concl th = t then LABEL_TAC lab th
                       else failwith "assume");;

let we're finished tac = tac;;

let suffices_to_prove q tac = SUBGOAL_THEN q (fun th -> MP_TAC th THEN tac);;

let note(lab,t) tac =
  SUBGOAL_THEN t MP_TAC THENL [tac; ALL_TAC] THEN
  DISCH_THEN(fun th -> LABEL_TAC lab th);;

let have t = note("",t);;

let cases (lab,t) tac =
  SUBGOAL_THEN t MP_TAC THENL [tac; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (LABEL_TAC lab));;

let consider (x,lab,t) tac =
  let tm = mk_exists(x,t) in
  SUBGOAL_THEN tm (X_CHOOSE_THEN x (LABEL_TAC lab)) THENL [tac; ALL_TAC];;

let trivial = MESON_TAC[];;
let algebra = CONV_TAC NUM_RING;;
let arithmetic = ARITH_TAC;;

let by labs tac = MAP_EVERY (fun l -> USE_THEN l MP_TAC) labs THEN tac;;

let using ths tac = MAP_EVERY MP_TAC ths THEN tac;;

let so constr arg tac = constr arg (FIRST_ASSUM MP_TAC THEN tac);;

let NSQRT_2 = Miz3_inline.prove
 (`!p q. p * p = 2 * q * q ==> q = 0`,
  ("@binding:Tutorial/all.ml:422:4:NSQRT_2:0", {miz|!p q. p * p = 2 * q * q ==> q = 0 [1]
proof
  !p.
      (!m. m < p ==> (!q. m * m = 2 * q * q ==> q = 0))
      ==> (!q. p * p = 2 * q * q ==> q = 0) [2]
  proof
    let p be num;
    (!m. m < p ==> (!q. m * m = 2 * q * q ==> q = 0))
    ==> (!q. p * p = 2 * q * q ==> q = 0) [3]
    proof
      assume !m. m < p ==> (!q. m * m = 2 * q * q ==> q = 0) [4];
      !q. p * p = 2 * q * q ==> q = 0 [5]
      proof
        let q be num;
        p * p = 2 * q * q ==> q = 0 [6]
        proof
          assume p * p = 2 * q * q [7];
          EVEN (p * p) = EVEN (2 * q * q) ==> q = 0 [8]
          proof
            assume EVEN (p * p) = EVEN (2 * q * q) [9];
            EVEN p ==> q = 0 [10]
            proof
              assume EVEN p [11];
              !m. p = 2 * m ==> q = 0 [12]
              proof
                let m be num;
                assume p = 2 * m [13];
                q < p ==> q = 0 [14]
                proof
                  assume q < p [15];
                  (q * q = 2 * m * m ==> m = 0) ==> q = 0 [16]
                  proof
                    assume q * q = 2 * m * m ==> m = 0 [17];
                  qed
                    by MIZ3_HOL_CONTEXT ["A"; "B"; ""; ""; "C"; "D"; ""] (exec_tactic "so we're finished (by [\"B\"; \"C\"] algebra)"),4,7,9,11,13,15,17;
                qed
                  by MIZ3_HOL_BRANCHES ["A"; "B"; ""; ""; "C"; "D"] 1 (exec_tactic "so have (parse_term \"q * q = 2 * m * m ==> m = 0\") (by [\"A\"] trivial)"),4,7,9,11,13,15,16;
                p <= q ==> q = 0 [18]
                proof
                  assume p <= q [19];
                  p * p <= q * q ==> q = 0 [20]
                  proof
                    assume p * p <= q * q [21];
                    q * q = 0 ==> q = 0 [22]
                    proof
                      assume q * q = 0 [23];
                    qed
                      by MIZ3_HOL_CONTEXT ["A"; "B"; ""; ""; "C"; "D"; ""; ""] (so we're finished algebra),4,7,9,11,13,19,21,23;
                  qed
                    by MIZ3_HOL_BRANCHES ["A"; "B"; ""; ""; "C"; "D"; ""] 1 (exec_tactic "so have (parse_term \"q * q = 0\") (by [\"B\"] arithmetic)"),4,7,9,11,13,19,21,22;
                qed
                  by MIZ3_HOL_BRANCHES ["A"; "B"; ""; ""; "C"; "D"] 1 (so have (parse_term "p * p <= q * q") (using [LE_MULT2] trivial)),4,7,9,11,13,19,20;
              qed
                by MIZ3_HOL_BRANCHES ["A"; "B"; ""; ""; "C"] 2 (exec_tactic "cases (\"D\", (parse_term \"q < p \\\\/ p <= q\")) arithmetic"),4,7,9,11,13,14,18;
            qed
              by MIZ3_HOL_BRANCHES ["A"; "B"; ""; ""] 1 (exec_tactic "so consider ((parse_term \"m:num\"), \"C\", (parse_term \"p = 2 * m\"))\n  (using [EVEN_EXISTS] trivial)"),4,7,9,11,12;
          qed
            by MIZ3_HOL_BRANCHES ["A"; "B"; ""] 1 (so have (parse_term "EVEN(p)") (using [ARITH; EVEN_MULT] trivial)),4,7,9,10;
        qed
          by MIZ3_HOL_BRANCHES ["A"; "B"] 1 (so have (parse_term "EVEN(p * p) <=> EVEN(2 * q * q)") trivial),4,7,8;
      qed
        by MIZ3_HOL_BRANCHES ["A"] 1 (exec_tactic "assume \"B\" (parse_term \"p * p = 2 * q * q\")"),4,6;
    qed by MIZ3_HOL_BRANCHES ["A"] 1 (fix [parse_term "q:num"]),4,5;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "assume \"A\" (parse_term \"!m. m < p ==> !q. m * m = 2 * q * q ==> q = 0\")"),3;
qed by MIZ3_HOL_BRANCHES [] 1 (suffices_to_prove
  (parse_term
     "!p. (!m. m < p ==> (!q. m * m = 2 * q * q ==> q = 0))\n        ==> (!q. p * p = 2 * q * q ==> q = 0)")
  (MATCH_ACCEPT_TAC num_WF)),2;
|miz}));;

(* ========================================================================= *)
(* Recursive definitions                                                     *)
(* ========================================================================= *)

let fib = define
 `fib n = if n = 0 \/ n = 1 then 1 else fib(n - 1) + fib(n - 2)`;;

let fib2 = define
 `(fib2 0 = 1) /\
  (fib2 1 = 1) /\
  (fib2 (n + 2) = fib2(n) + fib2(n + 1))`;;

let halve = define `halve (2 * n) = n`;;

let unknown = define `unknown n = unknown(n + 1)`;;

define
 `!n. collatz(n) = if n <= 1 then n
                   else if EVEN(n) then collatz(n DIV 2)
                   else collatz(3 * n + 1)`;;

let fusc_def = define
 `(fusc (2 * n) = if n = 0 then 0 else fusc(n)) /\
  (fusc (2 * n + 1) = if n = 0 then 1 else fusc(n) + fusc(n + 1))`;;

let fusc = Miz3_inline.prove
 (`fusc 0 = 0 /\
   fusc 1 = 1 /\
   fusc (2 * n) = fusc(n) /\
   fusc (2 * n + 1) = fusc(n) + fusc(n + 1)`,
  ("@binding:Tutorial/all.ml:468:4:fusc:0", {miz|parameter n be num;
fusc 0 = 0 /\
fusc 1 = 1 /\
fusc (2 * n) = fusc n /\
fusc (2 * n + 1) = fusc n + fusc (n + 1) [1]
proof
  n = 0
  ==> fusc 0 = 0 /\
      fusc 1 = 1 /\
      0 = fusc n /\
      (if T then 1 else fusc n + fusc (n + 1)) = fusc n + fusc (n + 1) [2]
  proof
    assume n = 0 [3];
    fusc (2 * 0) = (if 0 = 0 then 0 else fusc 0) /\
    fusc (2 * 0 + 1) = (if 0 = 0 then 1 else fusc 0 + fusc (0 + 1))
    ==> fusc 0 = 0 /\ fusc 1 = 1 /\ 0 = fusc 0 /\ 1 = fusc 0 + fusc (0 + 1) [4]
      by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),3;
    fusc 0 = 0 /\ fusc 1 = 1 /\ 0 = fusc 0 /\ 1 = fusc 0 + fusc (0 + 1) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (INST [((parse_term "0"), (parse_term "n:num"))] fusc_def)),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,5;
  ~(n = 0)
  ==> fusc 0 = 0 /\
      fusc 1 = 1 /\
      fusc n = fusc n /\
      (if F then 1 else fusc n + fusc (n + 1)) = fusc n + fusc (n + 1) [6]
  proof
    assume ~(n = 0) [7];
    fusc (2 * 0) = (if 0 = 0 then 0 else fusc 0) /\
    fusc (2 * 0 + 1) = (if 0 = 0 then 1 else fusc 0 + fusc (0 + 1))
    ==> fusc 0 = 0 /\ fusc 1 = 1 [8]
      by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),7;
    fusc 0 = 0 /\ fusc 1 = 1 [9]
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (INST [((parse_term "0"), (parse_term "n:num"))] fusc_def)),7,8;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),7,9;
  fusc 0 = 0 /\
  fusc 1 = 1 /\
  (if n = 0 then 0 else fusc n) = fusc n /\
  (if n = 0 then 1 else fusc n + fusc (n + 1)) = fusc n + fusc (n + 1) [10]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [fusc_def]),10;
|miz}));;

let binom = define
 `(!n. binom(n,0) = 1) /\
  (!k. binom(0,SUC(k)) = 0) /\
  (!n k. binom(SUC(n),SUC(k)) = binom(n,SUC(k)) + binom(n,k))`;;

let BINOM_LT = Miz3_inline.prove
 (`!n k. n < k ==> (binom(n,k) = 0)`,
  ("@binding:Tutorial/all.ml:481:4:BINOM_LT:0", {miz|forall n k. n < k ==> binom (n,k) = 0
proof
  forall k. 0 < k ==> binom (0,k) = 0 [base]
  proof
    0 < 0 ==> binom (0,0) = 0 [base2] by REWRITE_TAC [binom; ARITH; LT_SUC; LT];
    now [step]
      let k be num;
      thus 0 < SUC k ==> binom (0,SUC k) = 0 by REWRITE_TAC [binom; ARITH; LT_SUC; LT];
    end;
  qed by INDUCT_TAC, base2, step;
  now [step2]
    let n be num;
    assume forall k. n < k ==> binom (n,k) = 0 [hyp2];
    thus forall k. SUC n < k ==> binom (SUC n,k) = 0
    proof
      SUC n < 0 ==> binom (SUC n,0) = 0 [base3] by REWRITE_TAC [binom; ARITH; LT_SUC; LT];
      now [step3]
        let k be num;
        assume SUC n < k ==> binom (SUC n,k) = 0 [hyp3];
        thus SUC n < SUC k ==> binom (SUC n,SUC k) = 0 by (REWRITE_TAC [binom; ARITH; LT_SUC; LT] THEN ASM_SIMP_TAC [ARITH_RULE `n < k ==> n < SUC(k)`; ARITH]), hyp2, hyp3;
      end;
    qed by INDUCT_TAC, base3, step3;
  end;
qed by INDUCT_TAC, base, step2;
|miz}));;

let BINOM_REFL = Miz3_inline.prove
 (`!n. binom(n,n) = 1`,
  ("@binding:Tutorial/all.ml:486:4:BINOM_REFL:0", {miz|forall n. binom (n,n) = 1
proof
  binom (0,0) = 1 [base] by ASM_SIMP_TAC [binom; BINOM_LT; LT; ARITH];
  now [step]
    let n be num;
    assume binom (n,n) = 1 [hyp];
    thus binom (SUC n,SUC n) = 1 by ASM_SIMP_TAC [binom; BINOM_LT; LT; ARITH], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let BINOM_FACT = Miz3_inline.prove
 (`!n k. FACT n * FACT k * binom(n+k,k) = FACT(n + k)`,
  ("@binding:Tutorial/all.ml:490:4:BINOM_FACT:0", {miz|forall n k. FACT n * FACT k * binom (n + k,k) = FACT (n + k)
proof
  forall k. FACT 0 * FACT k * binom (0 + k,k) = FACT (0 + k) [base] by REWRITE_TAC [FACT; ADD_CLAUSES; MULT_CLAUSES; BINOM_REFL];
  now [step]
    let n be num;
    assume forall k. FACT n * FACT k * binom (n + k,k) = FACT (n + k) [hyp];
    thus forall k.
        FACT (SUC n) * FACT k * binom (SUC n + k,k) = FACT (SUC n + k)
    proof
      (n * FACT n + FACT n) * FACT 0 * binom (SUC (n + 0),0) =
      (n + 0) * FACT (n + 0) + FACT (n + 0) [base2] by REWRITE_TAC [ADD_CLAUSES; FACT; MULT_CLAUSES; binom];
      now [step2]
        let k be num;
        assume (n * FACT n + FACT n) * FACT k * binom (SUC (n + k),k) =
        (n + k) * FACT (n + k) + FACT (n + k) [hyp2];
        thus (n * FACT n + FACT n) * FACT (SUC k) * binom (SUC (n + SUC k),SUC k) =
        (n + SUC k) * FACT (n + SUC k) + FACT (n + SUC k)
        proof
          FACT n * FACT (SUC k) * binom (n + SUC k,SUC k) = FACT (n + SUC k) [fact] by SPEC `SUC k`, hyp;
          (n * FACT n + FACT n) * FACT k * binom (SUC (n + k),k) =
          (n + k) * FACT (n + k) + FACT (n + k)
          ==> FACT n * FACT (SUC k) * binom (n + SUC k,SUC k) = FACT (n + SUC k)
          ==> (n * FACT n + FACT n) *
              (k * FACT k + FACT k) *
              ((binom (n + k,SUC k) + binom (n + k,k)) + binom (SUC (n + k),k)) =
              ((n + k) * ((n + k) * FACT (n + k) + FACT (n + k)) +
               (n + k) * FACT (n + k) +
               FACT (n + k)) +
              (n + k) * FACT (n + k) +
              FACT (n + k) [sufficient4] by (REWRITE_TAC [ADD_CLAUSES; FACT; binom] THEN CONV_TAC NUM_RING);
          FACT n * FACT (SUC k) * binom (n + SUC k,SUC k) = FACT (n + SUC k)
          ==> (n * FACT n + FACT n) *
              (k * FACT k + FACT k) *
              ((binom (n + k,SUC k) + binom (n + k,k)) + binom (SUC (n + k),k)) =
              ((n + k) * ((n + k) * FACT (n + k) + FACT (n + k)) +
               (n + k) * FACT (n + k) +
               FACT (n + k)) +
              (n + k) * FACT (n + k) +
              FACT (n + k) [sufficient3] by MATCH_MP_TAC, sufficient4, hyp2;
          (n * FACT n + FACT n) *
          (k * FACT k + FACT k) *
          ((binom (n + k,SUC k) + binom (n + k,k)) + binom (SUC (n + k),k)) =
          ((n + k) * ((n + k) * FACT (n + k) + FACT (n + k)) +
           (n + k) * FACT (n + k) +
           FACT (n + k)) +
          (n + k) * FACT (n + k) +
          FACT (n + k) [sufficient2] by MATCH_MP_TAC, sufficient3, fact;
        qed by REWRITE_TAC [ADD_CLAUSES; FACT; MULT_CLAUSES; binom], sufficient2;
      end;
      forall k.
          (n * FACT n + FACT n) * FACT k * binom (SUC (n + k),k) =
          (n + k) * FACT (n + k) + FACT (n + k) [sufficient] by INDUCT_TAC, base2, step2;
    qed by REWRITE_TAC [FACT; ADD_CLAUSES; MULT_CLAUSES; BINOM_REFL], sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let BINOMIAL_THEOREM = Miz3_inline.prove
 (`!n. (x + y) EXP n = nsum(0..n) (\k. binom(n,k) * x EXP k * y EXP (n - k))`,
  ("@binding:Tutorial/all.ml:497:4:BINOMIAL_THEOREM:0", {miz|parameter x y be num;
!n. ((x + y) EXP n = nsum (0..n) (\k. binom (n,k) * x EXP k * y EXP (n - k)))
proof
  (x + y) EXP 0 = nsum (0..0) (\k. binom (0,k) * x EXP k * y EXP (0 - k)) [base] by (ASM_REWRITE_TAC [EXP] THEN REWRITE_TAC [NSUM_SING_NUMSEG; binom; SUB_REFL; EXP; MULT_CLAUSES]);
  now [step]
    let n be num;
    assume (x + y) EXP n = nsum (0..n) (\k. binom (n,k) * x EXP k * y EXP (n - k)) [hyp];
    thus (x + y) EXP SUC n =
    nsum (0..SUC n) (\k. binom (SUC n,k) * x EXP k * y EXP (SUC n - k))
    proof
      nsum (0..n) (\x'. x * binom (n,x') * x EXP x' * y EXP (n - x')) =
      nsum (0..n) (\i. binom (n,i) * (x * x EXP i) * y EXP (SUC n - SUC i)) /\
      nsum (0..n) (\x'. y * binom (n,x') * x EXP x' * y EXP (n - x')) =
      y EXP SUC n +
      nsum (0..n)
      (\i. binom (n,SUC i) * (x * x EXP i) * y EXP (SUC n - SUC i)) [sufficient5]
      proof
        thus nsum (0..n) (\x'. x * binom (n,x') * x EXP x' * y EXP (n - x')) =
        nsum (0..n) (\i. binom (n,i) * (x * x EXP i) * y EXP (SUC n - SUC i)) by REWRITE_TAC [MULT_AC; SUB_SUC];
        thus nsum (0..n) (\x'. y * binom (n,x') * x EXP x' * y EXP (n - x')) =
        y EXP SUC n +
        nsum (0..n)
        (\i. binom (n,SUC i) * (x * x EXP i) * y EXP (SUC n - SUC i))
        proof
          y * y EXP n +
          nsum (1..n) (\x'. y * binom (n,x') * x EXP x' * y EXP (n - x')) =
          y * y EXP n +
          nsum (SUC 0..n) (\i. binom (n,i) * x EXP i * y EXP (SUC n - i)) [sufficient10] by (SIMP_TAC
            [ARITH; ARITH_RULE `k <= n ==> SUC n - k = SUC(n - k)`; EXP] THEN REWRITE_TAC [MULT_AC]), hyp;
          y * binom (n,0) * x EXP 0 * y EXP (n - 0) +
          nsum (0 + 1..n) (\x'. y * binom (n,x') * x EXP x' * y EXP (n - x')) =
          y EXP SUC n +
          nsum (SUC 0..n) (\i. binom (n,i) * x EXP i * y EXP (SUC n - i)) +
          binom (n,SUC n) * x EXP SUC n * y EXP (SUC n - SUC n) [sufficient9] by SIMP_TAC [BINOM_LT; LT; MULT_CLAUSES; ADD_CLAUSES; SUB_0; EXP; binom], hyp, sufficient10;
          nsum (0..n) (\x'. y * binom (n,x') * x EXP x' * y EXP (n - x')) =
          y EXP SUC n +
          nsum (SUC 0..n) (\i. binom (n,i) * x EXP i * y EXP (SUC n - i)) +
          binom (n,SUC n) * x EXP SUC n * y EXP (SUC n - SUC n) [sufficient8] by SIMP_TAC [NSUM_CLAUSES_LEFT; LE_0], hyp, sufficient9;
          nsum (0..n) (\x'. y * binom (n,x') * x EXP x' * y EXP (n - x')) =
          y EXP (n + 1) +
          nsum (0 + 1..n + 1) (\i. binom (n,i) * x EXP i * y EXP ((n + 1) - i)) [sufficient7] by REWRITE_TAC [NSUM_CLAUSES_NUMSEG; GSYM ADD1; LE_SUC; LE_0], sufficient8;
          nsum (0..n) (\x'. y * binom (n,x') * x EXP x' * y EXP (n - x')) =
          y EXP SUC n +
          nsum (0..n) (\i. binom (n,SUC i) * x EXP SUC i * y EXP (SUC n - SUC i)) [sufficient6] by SIMP_TAC
            [ADD1;
            SYM (REWRITE_CONV [NSUM_OFFSET] `nsum(m+1..n+1) (\i. f i)`)], hyp, sufficient7;
        qed by REWRITE_TAC [GSYM EXP], sufficient6;
      end;
      nsum (0..n) (\x'. x * binom (n,x') * x EXP x' * y EXP (n - x')) +
      nsum (0..n) (\x'. y * binom (n,x') * x EXP x' * y EXP (n - x')) =
      y EXP SUC n +
      nsum (0..n)
      (\i. binom (n,SUC i) * (x * x EXP i) * y EXP (SUC n - SUC i)) +
      nsum (0..n) (\i. binom (n,i) * (x * x EXP i) * y EXP (SUC n - SUC i)) [sufficient4] by MATCH_MP_TAC
        (ARITH_RULE
           `(a:num) = (e:num) /\ (b:num) = (c:num) + (d:num)
      ==> (a:num) + (b:num) = (c:num) + (d:num) + (e:num)`), sufficient5;
      nsum (0..n) (\x'. (x + y) * binom (n,x') * x EXP x' * y EXP (n - x')) =
      1 * 1 * y EXP (SUC n - 0) +
      nsum (0..n)
      (\i.
           (binom (n,SUC i) + binom (n,i)) *
           (x * x EXP i) *
           y EXP (SUC n - SUC i)) [sufficient3] by REWRITE_TAC [RIGHT_ADD_DISTRIB; NSUM_ADD_NUMSEG; MULT_CLAUSES; SUB_0], sufficient4;
      (x + y) * nsum (0..n) (\k. binom (n,k) * x EXP k * y EXP (n - k)) =
      binom (n + 1,0) * x EXP 0 * y EXP ((n + 1) - 0) +
      nsum (0..n)
      (\i. binom (n + 1,i + 1) * x EXP (i + 1) * y EXP ((n + 1) - (i + 1))) [sufficient2] by ASM_REWRITE_TAC [EXP; binom; GSYM ADD1; GSYM NSUM_LMUL], hyp, sufficient3;
      (x + y) * nsum (0..n) (\k. binom (n,k) * x EXP k * y EXP (n - k)) =
      nsum (0..SUC n) (\k. binom (SUC n,k) * x EXP k * y EXP (SUC n - k)) [sufficient] by SIMP_TAC
        [NSUM_CLAUSES_LEFT;
        ADD1;
        ARITH_RULE `0 <= n + 1`;
        NSUM_OFFSET], hyp, sufficient2;
    qed by ASM_REWRITE_TAC [EXP], hyp, sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

(* ========================================================================= *)
(* Sets and functions                                                        *)
(* ========================================================================= *)

let SURJECTIVE_IFF_RIGHT_INVERSE = Miz3_inline.prove
 (`(!y. ?x. g x = y) <=> (?f. g o f = I)`,
  ("@binding:Tutorial/all.ml:517:4:SURJECTIVE_IFF_RIGHT_INVERSE:0", {miz|parameter g be ?234559->?234572;
(forall y. exists x. g x = y) <=> (exists f. g o f = I) by (REWRITE_TAC [FUN_EQ_THM; o_DEF; I_DEF] THEN MESON_TAC []);
|miz}));;

let INJECTIVE_IFF_LEFT_INVERSE = Miz3_inline.prove
 (`(!x y. f x = f y ==> x = y) <=> (?g. g o f = I)`,
  ("@binding:Tutorial/all.ml:521:4:INJECTIVE_IFF_LEFT_INVERSE:0", {miz|parameter f be ?234648->?234628;
(forall x y. f x = f y ==> x = y) <=> (exists g. g o f = I)
proof
  (forall y. exists u. forall x. f x = y ==> u = x) <=>
  (exists g. forall x. g (f x) = x) [sufficient] by MESON_TAC [];
qed by exec_tactic "let lemma =\n  MESON []\n    (parse_term\n       \"(!x x'. f x = f x' ==> x = x') <=> (!y:B. ?u:A. !x. f x = y ==> u = x)\") in\nREWRITE_TAC [lemma; FUN_EQ_THM; o_DEF; I_DEF]", sufficient;
|miz}));;

let cantor = new_definition
 `cantor(x,y) = ((x + y) EXP 2 + 3 * x + y) DIV 2`;;

(**** Needs external SDP solver

needs "Examples/sos.ml";;

let CANTOR_LEMMA = prove
 (`cantor(x,y) = cantor(x',y') ==> x + y = x' + y'`,
  REWRITE_TAC[cantor] THEN CONV_TAC SOS_RULE);;

****)

let CANTOR_LEMMA_LEMMA = Miz3_inline.prove
 (`x + y < x' + y' ==> cantor(x,y) < cantor(x',y')`,
  ("@binding:Tutorial/all.ml:540:4:CANTOR_LEMMA_LEMMA:0", {miz|parameter x y x' y' be num;
x + y < x' + y' ==> cantor (x,y) < cantor (x',y')
proof
  x + y + 1 <= x' + y' ==> cantor (x,y) < cantor (x',y') [sufficient]
  proof
    assume x + y + 1 <= x' + y' [hyp];
    exists n.
        ((x + y) EXP 2 + (x + y) + 2 * x) + 2 <= n /\
        n <= (x' + y') EXP 2 + (x' + y') + 2 * x' [sufficient4]
    proof
      take (x + y + 1) EXP 2 + x + y + 1;
      thus ((x + y) EXP 2 + (x + y) + 2 * x) + 2 <= (x + y + 1) EXP 2 + x + y + 1 by ARITH_TAC, hyp;
      thus (x + y + 1) EXP 2 + x + y + 1 <= (x' + y') EXP 2 + (x' + y') + 2 * x'
      proof
        (x + y + 1) EXP 2 <= (x' + y') EXP 2 /\ x + y + 1 <= x' + y' [sufficient5] by ASM_SIMP_TAC [EXP_2; LE_MULT2], hyp;
      qed by MATCH_MP_TAC
        (ARITH_RULE `a:num <= b /\ c <= d ==> a + c <= b + d + e`), sufficient5;
    end;
    ((x + y) EXP 2 + (x + y) + 2 * x) + 2 <=
    (x' + y') EXP 2 + (x' + y') + 2 * x' [sufficient3] by MATCH_MP_TAC LE_TRANS, sufficient4;
    ((x + y) EXP 2 + (x + y) + 2 * x) DIV 2 <
    ((x' + y') EXP 2 + (x' + y') + 2 * x') DIV 2 [sufficient2] by MATCH_MP_TAC (ARITH_RULE `x + 2 <= y ==> x DIV 2 < y DIV 2`), sufficient3;
  qed by REWRITE_TAC [cantor; ARITH_RULE `3 * x + y = (x + y) + 2 * x`], sufficient2;
qed by REWRITE_TAC [ARITH_RULE `x + y < z <=> x + y + 1 <= z`], sufficient;
|miz}));;

let CANTOR_LEMMA = Miz3_inline.prove
 (`cantor(x,y) = cantor(x',y') ==> x + y = x' + y'`,
  ("@binding:Tutorial/all.ml:550:4:CANTOR_LEMMA:0", {miz|parameter x y x' y' be num;
cantor (x,y) = cantor (x',y') ==> x + y = x' + y' by MESON_TAC [LT_CASES; LT_REFL; CANTOR_LEMMA_LEMMA];
|miz}));;

let CANTOR_INJ = Miz3_inline.prove
 (`!w z. cantor w = cantor z ==> w = z`,
  ("@binding:Tutorial/all.ml:554:4:CANTOR_INJ:0", {miz|forall w z. cantor w = cantor z ==> w = z
proof
  forall p1 p2 p1' p2'.
      cantor (p1,p2) = cantor (p1',p2') ==> p1 = p1' /\ p2 = p2' [sufficient]
  proof
    let p1 p2 p1' p2' be num;
    now [sufficient2]
      assume p1 + p2 = p1' + p2' [hyp];
      thus cantor (p1,p2) = cantor (p1',p2') ==> p1 = p1' /\ p2 = p2'
      proof
        p1 + p2 = p1' + p2'
        ==> ((p1' + p2') EXP 2 + p1' + p2') DIV 2 + p1 =
            ((p1' + p2') EXP 2 + p1' + p2') DIV 2 + p1'
        ==> p1 = p1' /\ p2 = p2' [sufficient5] by ARITH_TAC;
        ((p1' + p2') EXP 2 + p1' + p2') DIV 2 + p1 =
        ((p1' + p2') EXP 2 + p1' + p2') DIV 2 + p1'
        ==> p1 = p1' /\ p2 = p2' [sufficient4] by MATCH_MP_TAC, sufficient5, hyp;
        ((p1' + p2') EXP 2 + (p1' + p2') + 2 * p1) DIV 2 =
        ((p1' + p2') EXP 2 + (p1' + p2') + 2 * p1') DIV 2
        ==> p1 = p1' /\ p2 = p2' [sufficient3] by REWRITE_TAC
          [ARITH_RULE `(a + b + 2 * x) DIV 2 = (a + b) DIV 2 + x`], sufficient4;
      qed by ASM_REWRITE_TAC
        [cantor; ARITH_RULE `3 * x + y = (x + y) + 2 * x`], hyp, sufficient3;
    end;
  qed by DISCH_THEN
    (fun th -> then_ (MP_TAC th) (ASSUME_TAC (MATCH_MP CANTOR_LEMMA th))), sufficient2;
qed by REWRITE_TAC [FORALL_PAIR_THM; PAIR_EQ], sufficient;
|miz}));;

let CANTOR_THM = Miz3_inline.prove
 (`~(?f:(A->bool)->A. (!x y. f(x) = f(y) ==> x = y))`,
  ("@binding:Tutorial/all.ml:562:4:CANTOR_THM:0", {miz|~(exists (f :(A->bool)->A).
      forall x y. (f :(A->bool)->A) x = (f :(A->bool)->A) y ==> x = y)
proof
  now [sufficient2]
    let g be A->A->bool;
    let f be (A->bool)->A;
    assume forall x x'. g (f x) x' <=> x x' [hyp];
    thus false
    proof
      forall x. g (f (\x. ~g x x)) x <=> ~g x x [fact] by SPEC `\x:A. ~(g x x)`, hyp;
    qed by MESON_TAC, fact;
  end;
  ~(exists f (g :A->A->bool).
        forall x x'. (g :A->A->bool) (f x) x' <=> x x') [sufficient] by STRIP_TAC, sufficient2;
qed by REWRITE_TAC [INJECTIVE_IFF_LEFT_INVERSE; FUN_EQ_THM; I_DEF; o_DEF], sufficient;
|miz}));;

(* ========================================================================= *)
(* Inductive datatypes                                                       *)
(* ========================================================================= *)

let line_INDUCT,line_RECURSION = define_type
 "line = Line_1 | Line_2 | Line_3 | Line_4 |
         Line_5 | Line_6 | Line_7";;

let point_INDUCT,point_RECURSION = define_type
 "point = Point_1 | Point_2 | Point_3 | Point_4 |
          Point_5 | Point_6 | Point_7";;

let fano_incidence =
  [1,1; 1,2; 1,3; 2,1; 2,4; 2,5; 3,1; 3,6; 3,7; 4,2; 4,4;
   4,6; 5,2; 5,5; 5,7; 6,3; 6,4; 6,7; 7,3; 7,5; 7,6];;

let fano_point i = mk_const("Point_"^string_of_int i,[]);;
let fano_line i = mk_const("Line_"^string_of_int i,[]);;
let p = `p:point` and l = `l:line` ;;

let fano_clause (i,j) = mk_conj(mk_eq(p,fano_point i),mk_eq(l,fano_line j));;

parse_as_infix("ON",(11,"right"));;

let ON = new_definition
 (mk_eq(`((ON):point->line->bool) p l`,
        list_mk_disj(map fano_clause fano_incidence)));;

let ON_CLAUSES = Miz3_inline.prove
 (list_mk_conj(allpairs
    (fun i j -> mk_eq(mk_comb(mk_comb(`(ON)`,fano_point i),fano_line j),
                      if mem (i,j) fano_incidence then `T` else `F`))
    (1--7) (1--7)),
  ("@binding:Tutorial/all.ml:596:4:ON_CLAUSES:0", {miz|(Point_1 ON Line_1 <=> true) /\
(Point_1 ON Line_2 <=> true) /\
(Point_1 ON Line_3 <=> true) /\
(Point_1 ON Line_4 <=> false) /\
(Point_1 ON Line_5 <=> false) /\
(Point_1 ON Line_6 <=> false) /\
(Point_1 ON Line_7 <=> false) /\
(Point_2 ON Line_1 <=> true) /\
(Point_2 ON Line_2 <=> false) /\
(Point_2 ON Line_3 <=> false) /\
(Point_2 ON Line_4 <=> true) /\
(Point_2 ON Line_5 <=> true) /\
(Point_2 ON Line_6 <=> false) /\
(Point_2 ON Line_7 <=> false) /\
(Point_3 ON Line_1 <=> true) /\
(Point_3 ON Line_2 <=> false) /\
(Point_3 ON Line_3 <=> false) /\
(Point_3 ON Line_4 <=> false) /\
(Point_3 ON Line_5 <=> false) /\
(Point_3 ON Line_6 <=> true) /\
(Point_3 ON Line_7 <=> true) /\
(Point_4 ON Line_1 <=> false) /\
(Point_4 ON Line_2 <=> true) /\
(Point_4 ON Line_3 <=> false) /\
(Point_4 ON Line_4 <=> true) /\
(Point_4 ON Line_5 <=> false) /\
(Point_4 ON Line_6 <=> true) /\
(Point_4 ON Line_7 <=> false) /\
(Point_5 ON Line_1 <=> false) /\
(Point_5 ON Line_2 <=> true) /\
(Point_5 ON Line_3 <=> false) /\
(Point_5 ON Line_4 <=> false) /\
(Point_5 ON Line_5 <=> true) /\
(Point_5 ON Line_6 <=> false) /\
(Point_5 ON Line_7 <=> true) /\
(Point_6 ON Line_1 <=> false) /\
(Point_6 ON Line_2 <=> false) /\
(Point_6 ON Line_3 <=> true) /\
(Point_6 ON Line_4 <=> true) /\
(Point_6 ON Line_5 <=> false) /\
(Point_6 ON Line_6 <=> false) /\
(Point_6 ON Line_7 <=> true) /\
(Point_7 ON Line_1 <=> false) /\
(Point_7 ON Line_2 <=> false) /\
(Point_7 ON Line_3 <=> true) /\
(Point_7 ON Line_4 <=> false) /\
(Point_7 ON Line_5 <=> true) /\
(Point_7 ON Line_6 <=> true) /\
(Point_7 ON Line_7 <=> false) by REWRITE_TAC [ON; distinctness "line"; distinctness "point"];
|miz}));;

let FORALL_POINT = Miz3_inline.prove
 (`(!p. P p) <=> P Point_1 /\ P Point_2 /\ P Point_3 /\ P Point_4 /\
                 P Point_5 /\ P Point_6 /\ P Point_7`,
  ("@binding:Tutorial/all.ml:603:4:FORALL_POINT:0", {miz|parameter P be point->bool;
(forall p. P p) <=>
P Point_1 /\
P Point_2 /\
P Point_3 /\
P Point_4 /\
P Point_5 /\
P Point_6 /\
P Point_7
proof
  (forall p. P p)
  ==> P Point_1 /\
      P Point_2 /\
      P Point_3 /\
      P Point_4 /\
      P Point_5 /\
      P Point_6 /\
      P Point_7 [forward] by SIMP_TAC [];
  P Point_1 /\
  P Point_2 /\
  P Point_3 /\
  P Point_4 /\
  P Point_5 /\
  P Point_6 /\
  P Point_7
  ==> (forall p. P p) [backward] by REWRITE_TAC [point_INDUCT];
qed by EQ_TAC, forward, backward;
|miz}));;

let FORALL_LINE = Miz3_inline.prove
 (`(!p. P p) <=> P Line_1 /\ P Line_2 /\ P Line_3 /\ P Line_4 /\
                 P Line_5 /\ P Line_6 /\ P Line_7`,
  ("@binding:Tutorial/all.ml:608:4:FORALL_LINE:0", {miz|parameter P be line->bool;
(forall p. P p) <=>
P Line_1 /\
P Line_2 /\
P Line_3 /\
P Line_4 /\
P Line_5 /\
P Line_6 /\
P Line_7
proof
  (forall p. P p)
  ==> P Line_1 /\
      P Line_2 /\
      P Line_3 /\
      P Line_4 /\
      P Line_5 /\
      P Line_6 /\
      P Line_7 [forward] by SIMP_TAC [];
  P Line_1 /\
  P Line_2 /\
  P Line_3 /\
  P Line_4 /\
  P Line_5 /\
  P Line_6 /\
  P Line_7
  ==> (forall p. P p) [backward] by REWRITE_TAC [line_INDUCT];
qed by EQ_TAC, forward, backward;
|miz}));;

let EXISTS_POINT = Miz3_inline.prove
 (`(?p. P p) <=> P Point_1 \/ P Point_2 \/ P Point_3 \/ P Point_4 \/
                 P Point_5 \/ P Point_6 \/ P Point_7`,
  ("@binding:Tutorial/all.ml:613:4:EXISTS_POINT:0", {miz|parameter P be point->bool;
(exists p. P p) <=>
P Point_1 \/
P Point_2 \/
P Point_3 \/
P Point_4 \/
P Point_5 \/
P Point_6 \/
P Point_7
proof
  ~(exists p. P p) <=>
  ~(P Point_1 \/
    P Point_2 \/
    P Point_3 \/
    P Point_4 \/
    P Point_5 \/
    P Point_6 \/
    P Point_7) [sufficient] by REWRITE_TAC [DE_MORGAN_THM; NOT_EXISTS_THM; FORALL_POINT];
qed by MATCH_MP_TAC (TAUT `(~p <=> ~q) ==> (p <=> q)`), sufficient;
|miz}));;

let EXISTS_LINE = Miz3_inline.prove
 (`(?p. P p) <=> P Line_1 \/ P Line_2 \/ P Line_3 \/ P Line_4 \/
                 P Line_5 \/ P Line_6 \/ P Line_7`,
  ("@binding:Tutorial/all.ml:619:4:EXISTS_LINE:0", {miz|parameter P be line->bool;
(exists p. P p) <=>
P Line_1 \/
P Line_2 \/
P Line_3 \/
P Line_4 \/
P Line_5 \/
P Line_6 \/
P Line_7
proof
  ~(exists p. P p) <=>
  ~(P Line_1 \/
    P Line_2 \/
    P Line_3 \/
    P Line_4 \/
    P Line_5 \/
    P Line_6 \/
    P Line_7) [sufficient] by REWRITE_TAC [DE_MORGAN_THM; NOT_EXISTS_THM; FORALL_LINE];
qed by MATCH_MP_TAC (TAUT `(~p <=> ~q) ==> (p <=> q)`), sufficient;
|miz}));;

let FANO_TAC =
  GEN_REWRITE_TAC DEPTH_CONV
   [FORALL_POINT; EXISTS_LINE; EXISTS_POINT; FORALL_LINE] THEN
  GEN_REWRITE_TAC DEPTH_CONV
   (basic_rewrites() @
    [ON_CLAUSES; distinctness "point"; distinctness "line"]);;

let FANO_RULE tm = prove(tm,FANO_TAC);;

let AXIOM_1 = (Miz3_inline.theorem "@binding:Tutorial/all.ml:634:4:AXIOM_1:0" {miz|!p p'. (~(p = p')
==> (exists l.
         p ON l /\
         p' ON l /\
         (forall l'. p ON l' /\ p' ON l' ==> l' = l))) by FANO_RULE;
|miz});;

let AXIOM_2 = (Miz3_inline.theorem "@binding:Tutorial/all.ml:638:4:AXIOM_2:0" {miz|forall l l'. exists p. p ON l /\ p ON l' by FANO_RULE;
|miz});;

let AXIOM_3 = (Miz3_inline.theorem "@binding:Tutorial/all.ml:641:4:AXIOM_3:0" {miz|exists p p' p''.
    ~(p = p') /\
    ~(p' = p'') /\
    ~(p = p'') /\
    ~(exists l. p ON l /\ p' ON l /\ p'' ON l) by FANO_RULE;
|miz});;

let AXIOM_4 = (Miz3_inline.theorem "@binding:Tutorial/all.ml:645:4:AXIOM_4:0" {miz|!l. (exists p p' p''.
    ~(p = p') /\
    ~(p' = p'') /\
    ~(p = p'') /\
    p ON l /\
    p' ON l /\
    p'' ON l) by FANO_RULE;
|miz});;

(* ========================================================================= *)
(* Semantics of programming languages                                        *)
(* ========================================================================= *)

let string_INDUCT,string_RECURSION =
  define_type "string = String (int list)";;

let expression_INDUCT,expression_RECURSION = define_type
"expression = Literal num
            | Variable string
            | Plus expression expression
            | Times expression expression";;

let command_INDUCT,command_RECURSION = define_type
  "command = Assign string expression
           | Sequence command command
           | If expression command command
           | While expression command";;

parse_as_infix(";;",(18,"right"));;
parse_as_infix(":=",(20,"right"));;
override_interface(";;",`Sequence`);;
override_interface(":=",`Assign`);;
overload_interface("+",`Plus`);;
overload_interface("*",`Times`);;

let value = define
 `(value (Literal n) s = n) /\
  (value (Variable x) s = s(x)) /\
  (value (e1 + e2) s = value e1 s + value e2 s) /\
  (value (e1 * e2) s = value e1 s * value e2 s)`;;

let sem_RULES,sem_INDUCT,sem_CASES = new_inductive_definition
  `(!x e s s'. s'(x) = value e s /\ (!y. ~(y = x) ==> s'(y) = s(y))
               ==> sem (x := e) s s') /\
   (!c1 c2 s s' s''. sem(c1) s s' /\ sem(c2) s' s'' ==> sem(c1 ;; c2) s s'') /\
   (!e c1 c2 s s'. ~(value e s = 0) /\ sem(c1) s s' ==> sem(If e c1 c2) s s') /\
   (!e c1 c2 s s'. value e s = 0 /\ sem(c2) s s' ==> sem(If e c1 c2) s s') /\
   (!e c s. value e s = 0 ==> sem(While e c) s s) /\
   (!e c s s' s''. ~(value e s = 0) /\ sem(c) s s' /\ sem(While e c) s' s''
                   ==> sem(While e c) s s'')`;;

(**** Fails
  define
   `sem(While e c) s s' <=> if value e s = 0 then (s' = s)
                            else ?s''. sem c s s'' /\ sem(While e c) s'' s'`;;
****)

let DETERMINISM = Miz3_inline.prove
 (`!c s s' s''. sem c s s' /\ sem c s s'' ==> (s' = s'')`,
  ("@binding:Tutorial/all.ml:697:4:DETERMINISM:0", {miz|forall c s s' s''. sem c s s' /\ sem c s s'' ==> s' = s''
proof
  forall x e s s'.
      s' x = value e s /\ (forall y. ~(y = x) ==> s' y = s y)
      ==> (forall s''. sem (x := e) s s'' ==> s' = s'') [branch]
  proof
    let x be (char)list;
    let e be expression;
    let s s' be (char)list->num;
    assume s' x = value e s /\ (forall y. ~(y = x) ==> s' y = s y) [hyp];
    forall s''.
        (exists x' e'.
             (x = x' /\ e = e') /\
             s'' x' = value e' s /\
             (forall y. ~(y = x') ==> s'' y = s y))
        ==> s' = s'' [sufficient4] by (REWRITE_TAC [FUN_EQ_THM] THEN ASM_MESON_TAC []), hyp;
    forall s''.
        (exists x' e'.
             x := e = x' := e' /\
             s'' x' = value e' s /\
             (forall y. ~(y = x') ==> s'' y = s y)) \/
        (exists c1 c2 s'.
             x := e = c1 ;; c2 /\ sem c1 s s' /\ sem c2 s' s'') \/
        (exists e' c1 c2.
             x := e = If e' c1 c2 /\ ~(value e' s = 0) /\ sem c1 s s'') \/
        (exists e' c1 c2.
             x := e = If e' c1 c2 /\ value e' s = 0 /\ sem c2 s s'') \/
        (exists e' c. x := e = While e' c /\ s'' = s /\ value e' s = 0) \/
        (exists e' c s'.
             x := e = While e' c /\
             ~(value e' s = 0) /\
             sem c s s' /\
             sem (While e' c) s' s'')
        ==> s' = s'' [sufficient3] by REWRITE_TAC [distinctness "command"; injectivity "command"], sufficient4;
  qed by ONCE_REWRITE_TAC [sem_CASES], sufficient3;
  forall c1 c2 s s' s''.
      (forall s''. sem c1 s s'' ==> s' = s'') /\
      (forall s'''. sem c2 s' s''' ==> s'' = s''')
      ==> (forall s'''. sem (c1 ;; c2) s s''' ==> s'' = s''') [branch2]
  proof
    let c1 c2 be command;
    let s s' s'' be (char)list->num;
    assume (forall s''. sem c1 s s'' ==> s' = s'') /\
    (forall s'''. sem c2 s' s''' ==> s'' = s''') [hyp2];
    forall s'''.
        (exists c1' c2' s'.
             (c1 = c1' /\ c2 = c2') /\ sem c1' s s' /\ sem c2' s' s''')
        ==> s'' = s''' [sufficient6] by (REWRITE_TAC [FUN_EQ_THM] THEN ASM_MESON_TAC []), hyp2;
    forall s'''.
        (exists x e.
             c1 ;; c2 = x := e /\
             s''' x = value e s /\
             (forall y. ~(y = x) ==> s''' y = s y)) \/
        (exists c1' c2' s'.
             c1 ;; c2 = c1' ;; c2' /\ sem c1' s s' /\ sem c2' s' s''') \/
        (exists e c1' c2'.
             c1 ;; c2 = If e c1' c2' /\ ~(value e s = 0) /\ sem c1' s s''') \/
        (exists e c1' c2'.
             c1 ;; c2 = If e c1' c2' /\ value e s = 0 /\ sem c2' s s''') \/
        (exists e c. c1 ;; c2 = While e c /\ s''' = s /\ value e s = 0) \/
        (exists e c s'.
             c1 ;; c2 = While e c /\
             ~(value e s = 0) /\
             sem c s s' /\
             sem (While e c) s' s''')
        ==> s'' = s''' [sufficient5] by REWRITE_TAC [distinctness "command"; injectivity "command"], sufficient6;
  qed by ONCE_REWRITE_TAC [sem_CASES], sufficient5;
  forall e c1 c2 s s'.
      ~(value e s = 0) /\ (forall s''. sem c1 s s'' ==> s' = s'')
      ==> (forall s''. sem (If e c1 c2) s s'' ==> s' = s'') [branch3]
  proof
    let e be expression;
    let c1 c2 be command;
    let s s' be (char)list->num;
    assume ~(value e s = 0) /\ (forall s''. sem c1 s s'' ==> s' = s'') [hyp3];
    forall s''.
        (exists e' c1' c2'.
             (e = e' /\ c1 = c1' /\ c2 = c2') /\
             ~(value e' s = 0) /\
             sem c1' s s'') \/
        (exists e' c1' c2'.
             (e = e' /\ c1 = c1' /\ c2 = c2') /\
             value e' s = 0 /\
             sem c2' s s'')
        ==> s' = s'' [sufficient8] by (REWRITE_TAC [FUN_EQ_THM] THEN ASM_MESON_TAC []), hyp3;
    forall s''.
        (exists x e'.
             If e c1 c2 = x := e' /\
             s'' x = value e' s /\
             (forall y. ~(y = x) ==> s'' y = s y)) \/
        (exists c1' c2' s'.
             If e c1 c2 = c1' ;; c2' /\ sem c1' s s' /\ sem c2' s' s'') \/
        (exists e' c1' c2'.
             If e c1 c2 = If e' c1' c2' /\
             ~(value e' s = 0) /\
             sem c1' s s'') \/
        (exists e' c1' c2'.
             If e c1 c2 = If e' c1' c2' /\ value e' s = 0 /\ sem c2' s s'') \/
        (exists e' c. If e c1 c2 = While e' c /\ s'' = s /\ value e' s = 0) \/
        (exists e' c s'.
             If e c1 c2 = While e' c /\
             ~(value e' s = 0) /\
             sem c s s' /\
             sem (While e' c) s' s'')
        ==> s' = s'' [sufficient7] by REWRITE_TAC [distinctness "command"; injectivity "command"], sufficient8;
  qed by ONCE_REWRITE_TAC [sem_CASES], sufficient7;
  forall e c1 c2 s s'.
      value e s = 0 /\ (forall s''. sem c2 s s'' ==> s' = s'')
      ==> (forall s''. sem (If e c1 c2) s s'' ==> s' = s'') [branch4]
  proof
    let e be expression;
    let c1 c2 be command;
    let s s' be (char)list->num;
    assume value e s = 0 /\ (forall s''. sem c2 s s'' ==> s' = s'') [hyp4];
    forall s''.
        (exists e' c1' c2'.
             (e = e' /\ c1 = c1' /\ c2 = c2') /\
             ~(value e' s = 0) /\
             sem c1' s s'') \/
        (exists e' c1' c2'.
             (e = e' /\ c1 = c1' /\ c2 = c2') /\
             value e' s = 0 /\
             sem c2' s s'')
        ==> s' = s'' [sufficient10] by (REWRITE_TAC [FUN_EQ_THM] THEN ASM_MESON_TAC []), hyp4;
    forall s''.
        (exists x e'.
             If e c1 c2 = x := e' /\
             s'' x = value e' s /\
             (forall y. ~(y = x) ==> s'' y = s y)) \/
        (exists c1' c2' s'.
             If e c1 c2 = c1' ;; c2' /\ sem c1' s s' /\ sem c2' s' s'') \/
        (exists e' c1' c2'.
             If e c1 c2 = If e' c1' c2' /\
             ~(value e' s = 0) /\
             sem c1' s s'') \/
        (exists e' c1' c2'.
             If e c1 c2 = If e' c1' c2' /\ value e' s = 0 /\ sem c2' s s'') \/
        (exists e' c. If e c1 c2 = While e' c /\ s'' = s /\ value e' s = 0) \/
        (exists e' c s'.
             If e c1 c2 = While e' c /\
             ~(value e' s = 0) /\
             sem c s s' /\
             sem (While e' c) s' s'')
        ==> s' = s'' [sufficient9] by REWRITE_TAC [distinctness "command"; injectivity "command"], sufficient10;
  qed by ONCE_REWRITE_TAC [sem_CASES], sufficient9;
  forall e c s.
      value e s = 0 ==> (forall s''. sem (While e c) s s'' ==> s = s'') [branch5]
  proof
    let e be expression;
    let c be command;
    let s be (char)list->num;
    assume value e s = 0 [hyp5];
    forall s''.
        (exists e' c'. (e = e' /\ c = c') /\ s'' = s /\ value e' s = 0) \/
        (exists e' c' s'.
             (e = e' /\ c = c') /\
             ~(value e' s = 0) /\
             sem c' s s' /\
             sem (While e' c') s' s'')
        ==> s = s'' [sufficient12] by (REWRITE_TAC [FUN_EQ_THM] THEN ASM_MESON_TAC []), hyp5;
    forall s''.
        (exists x e'.
             While e c = x := e' /\
             s'' x = value e' s /\
             (forall y. ~(y = x) ==> s'' y = s y)) \/
        (exists c1 c2 s'.
             While e c = c1 ;; c2 /\ sem c1 s s' /\ sem c2 s' s'') \/
        (exists e' c1 c2.
             While e c = If e' c1 c2 /\ ~(value e' s = 0) /\ sem c1 s s'') \/
        (exists e' c1 c2.
             While e c = If e' c1 c2 /\ value e' s = 0 /\ sem c2 s s'') \/
        (exists e' c'.
             While e c = While e' c' /\ s'' = s /\ value e' s = 0) \/
        (exists e' c' s'.
             While e c = While e' c' /\
             ~(value e' s = 0) /\
             sem c' s s' /\
             sem (While e' c') s' s'')
        ==> s = s'' [sufficient11] by REWRITE_TAC [distinctness "command"; injectivity "command"], sufficient12;
  qed by ONCE_REWRITE_TAC [sem_CASES], sufficient11;
  forall e c s s' s''.
      ~(value e s = 0) /\
      (forall s''. sem c s s'' ==> s' = s'') /\
      (forall s'''. sem (While e c) s' s''' ==> s'' = s''')
      ==> (forall s'''. sem (While e c) s s''' ==> s'' = s''') [branch6]
  proof
    let e be expression;
    let c be command;
    let s s' s'' be (char)list->num;
    assume ~(value e s = 0) /\
    (forall s''. sem c s s'' ==> s' = s'') /\
    (forall s'''. sem (While e c) s' s''' ==> s'' = s''') [hyp6];
    forall s'''.
        (exists e' c'. (e = e' /\ c = c') /\ s''' = s /\ value e' s = 0) \/
        (exists e' c' s'.
             (e = e' /\ c = c') /\
             ~(value e' s = 0) /\
             sem c' s s' /\
             sem (While e' c') s' s''')
        ==> s'' = s''' [sufficient14] by (REWRITE_TAC [FUN_EQ_THM] THEN ASM_MESON_TAC []), hyp6;
    forall s'''.
        (exists x e'.
             While e c = x := e' /\
             s''' x = value e' s /\
             (forall y. ~(y = x) ==> s''' y = s y)) \/
        (exists c1 c2 s'.
             While e c = c1 ;; c2 /\ sem c1 s s' /\ sem c2 s' s''') \/
        (exists e' c1 c2.
             While e c = If e' c1 c2 /\ ~(value e' s = 0) /\ sem c1 s s''') \/
        (exists e' c1 c2.
             While e c = If e' c1 c2 /\ value e' s = 0 /\ sem c2 s s''') \/
        (exists e' c'.
             While e c = While e' c' /\ s''' = s /\ value e' s = 0) \/
        (exists e' c' s'.
             While e c = While e' c' /\
             ~(value e' s = 0) /\
             sem c' s s' /\
             sem (While e' c') s' s''')
        ==> s'' = s''' [sufficient13] by REWRITE_TAC [distinctness "command"; injectivity "command"], sufficient14;
  qed by ONCE_REWRITE_TAC [sem_CASES], sufficient13;
  (forall x e s s'.
       s' x = value e s /\ (forall y. ~(y = x) ==> s' y = s y)
       ==> (forall s''. sem (x := e) s s'' ==> s' = s'')) /\
  (forall c1 c2 s s' s''.
       (forall s''. sem c1 s s'' ==> s' = s'') /\
       (forall s'''. sem c2 s' s''' ==> s'' = s''')
       ==> (forall s'''. sem (c1 ;; c2) s s''' ==> s'' = s''')) /\
  (forall e c1 c2 s s'.
       ~(value e s = 0) /\ (forall s''. sem c1 s s'' ==> s' = s'')
       ==> (forall s''. sem (If e c1 c2) s s'' ==> s' = s'')) /\
  (forall e c1 c2 s s'.
       value e s = 0 /\ (forall s''. sem c2 s s'' ==> s' = s'')
       ==> (forall s''. sem (If e c1 c2) s s'' ==> s' = s'')) /\
  (forall e c s.
       value e s = 0 ==> (forall s''. sem (While e c) s s'' ==> s = s'')) /\
  (forall e c s s' s''.
       ~(value e s = 0) /\
       (forall s''. sem c s s'' ==> s' = s'') /\
       (forall s'''. sem (While e c) s' s''' ==> s'' = s''')
       ==> (forall s'''. sem (While e c) s s''' ==> s'' = s''')) [sufficient2] by REPEAT CONJ_TAC, branch, branch2, branch3, branch4, branch5, branch6;
  forall c s s'. sem c s s' ==> (forall s''. sem c s s'' ==> s' = s'') [sufficient] by MATCH_MP_TAC sem_INDUCT, sufficient2;
qed by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let wlp = new_definition
 `wlp c q s <=> !s'. sem c s s' ==> q s'`;;

let terminates = new_definition
 `terminates c s <=> ?s'. sem c s s'`;;

let wp = new_definition
 `wp c q s <=> terminates c s /\ wlp c q s`;;

let WP_TOTAL = Miz3_inline.prove
 (`!c. (wp c EMPTY = EMPTY)`,
  ("@binding:Tutorial/all.ml:714:4:WP_TOTAL:0", {miz|forall c. wp c {} = {} by (REWRITE_TAC [FUN_EQ_THM; wp; wlp; terminates; EMPTY] THEN MESON_TAC []);
|miz}));;

let WP_MONOTONIC = Miz3_inline.prove
 (`q SUBSET r ==> wp c q SUBSET wp c r`,
  ("@binding:Tutorial/all.ml:718:4:WP_MONOTONIC:0", {miz|parameter q r be ((char)list->num)->bool;
parameter c be command;
q SUBSET r ==> wp c q SUBSET wp c r by (REWRITE_TAC [SUBSET; IN; wp; wlp; terminates] THEN MESON_TAC []);
|miz}));;

let WP_DISJUNCTIVE = Miz3_inline.prove
 (`(wp c p) UNION (wp c q) = wp c (p UNION q)`,
  ("@binding:Tutorial/all.ml:722:4:WP_DISJUNCTIVE:0", {miz|parameter c be command;
parameter p q be ((char)list->num)->bool;
wp c p UNION wp c q = wp c (p UNION q) by (REWRITE_TAC [FUN_EQ_THM; IN; wp; wlp; IN_ELIM_THM; UNION; terminates] THEN MESON_TAC [DETERMINISM]);
|miz}));;

let WP_SEQ = Miz3_inline.prove
 (`!c1 c2 q. wp (c1 ;; c2) = wp c1 o wp c2`,
  ("@binding:Tutorial/all.ml:727:4:WP_SEQ:0", {miz|!c1 c2 (q:?235732). (wp (c1 ;; c2) = wp c1 o wp c2)
proof
  now [sufficient2]
    let c1 c2 be command;
    let x' be (char)list->num;
    let x be ((char)list->num)->bool;
    thus (exists s'. sem (c1 ;; c2) x' s') /\
    (forall s'. sem (c1 ;; c2) x' s' ==> x s') <=>
    (exists s'. sem c1 x' s') /\
    (forall s'.
         sem c1 x' s'
         ==> (exists s''. sem c2 s' s'') /\
             (forall s''. sem c2 s' s'' ==> x s''))
    proof
      (exists s'.
           (exists x e.
                c1 ;; c2 = x := e /\
                s' x = value e x' /\
                (forall y. ~(y = x) ==> s' y = x' y)) \/
           (exists c1' c2' s''.
                c1 ;; c2 = c1' ;; c2' /\ sem c1' x' s'' /\ sem c2' s'' s') \/
           (exists e c1' c2'.
                c1 ;; c2 = If e c1' c2' /\ ~(value e x' = 0) /\ sem c1' x' s') \/
           (exists e c1' c2'.
                c1 ;; c2 = If e c1' c2' /\ value e x' = 0 /\ sem c2' x' s') \/
           (exists e c. c1 ;; c2 = While e c /\ s' = x' /\ value e x' = 0) \/
           (exists e c s''.
                c1 ;; c2 = While e c /\
                ~(value e x' = 0) /\
                sem c x' s'' /\
                sem (While e c) s'' s')) /\
      (forall s'.
           (exists x e.
                c1 ;; c2 = x := e /\
                s' x = value e x' /\
                (forall y. ~(y = x) ==> s' y = x' y)) \/
           (exists c1' c2' s''.
                c1 ;; c2 = c1' ;; c2' /\ sem c1' x' s'' /\ sem c2' s'' s') \/
           (exists e c1' c2'.
                c1 ;; c2 = If e c1' c2' /\ ~(value e x' = 0) /\ sem c1' x' s') \/
           (exists e c1' c2'.
                c1 ;; c2 = If e c1' c2' /\ value e x' = 0 /\ sem c2' x' s') \/
           (exists e c. c1 ;; c2 = While e c /\ s' = x' /\ value e x' = 0) \/
           (exists e c s''.
                c1 ;; c2 = While e c /\
                ~(value e x' = 0) /\
                sem c x' s'' /\
                sem (While e c) s'' s')
           ==> x s') <=>
      (exists s'. sem c1 x' s') /\
      (forall s'.
           sem c1 x' s'
           ==> (exists s''. sem c2 s' s'') /\
               (forall s''. sem c2 s' s'' ==> x s'')) [sufficient3] by (REWRITE_TAC [injectivity "command"; distinctness "command"] THEN MESON_TAC [DETERMINISM]);
    qed by GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [sem_CASES], sufficient3;
  end;
  forall c1 c2 x x'.
      (exists s'. sem (c1 ;; c2) x' s') /\
      (forall s'. sem (c1 ;; c2) x' s' ==> x s') <=>
      (exists s'. sem c1 x' s') /\
      (forall s'.
           sem c1 x' s'
           ==> (exists s''. sem c2 s' s'') /\
               (forall s''. sem c2 s' s'' ==> x s'')) [sufficient] by REPEAT GEN_TAC, sufficient2;
qed by REWRITE_TAC [wp; wlp; terminates; FUN_EQ_THM; o_THM], sufficient;
|miz}));;

let correct = new_definition
 `correct p c q <=> p SUBSET (wp c q)`;;

let CORRECT_PRESTRENGTH = Miz3_inline.prove
 (`!p p' c q. p SUBSET p' /\ correct p' c q ==> correct p c q`,
  ("@binding:Tutorial/all.ml:737:4:CORRECT_PRESTRENGTH:0", {miz|forall p p' c q. p SUBSET p' /\ correct p' c q ==> correct p c q by REWRITE_TAC [correct; SUBSET_TRANS];
|miz}));;

let CORRECT_POSTWEAK = Miz3_inline.prove
 (`!p c q q'. correct p c q' /\ q' SUBSET q ==> correct p c q`,
  ("@binding:Tutorial/all.ml:741:4:CORRECT_POSTWEAK:0", {miz|forall p c q q'. correct p c q' /\ q' SUBSET q ==> correct p c q by (REWRITE_TAC [correct] THEN MESON_TAC [WP_MONOTONIC; SUBSET_TRANS]);
|miz}));;

let CORRECT_SEQ = Miz3_inline.prove
 (`!p q r c1 c2.
        correct p c1 r /\ correct r c2 q ==> correct p (c1 ;; c2) q`,
  ("@binding:Tutorial/all.ml:745:4:CORRECT_SEQ:0", {miz|forall p q r c1 c2.
    correct p c1 r /\ correct r c2 q ==> correct p (c1 ;; c2) q by (REWRITE_TAC [correct; WP_SEQ; o_THM] THEN MESON_TAC [WP_MONOTONIC; SUBSET_TRANS]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Need a fresh HOL session here; now doing shallow embedding.               *)
(* ------------------------------------------------------------------------- *)

let assign = new_definition
  `Assign (f:S->S) (q:S->bool) = q o f`;;

parse_as_infix(";;",(18,"right"));;

let sequence = new_definition
 `(c1:(S->bool)->(S->bool)) ;; (c2:(S->bool)->(S->bool)) = c1 o c2`;;

let if_def = new_definition
 `If e (c:(S->bool)->(S->bool)) q = {s | if e s then c q s else q s}`;;

let ite_def = new_definition
 `Ite e (c1:(S->bool)->(S->bool)) c2 q =
    {s | if e s then c1 q s else c2 q s}`;;

let while_RULES,while_INDUCT,while_CASES = new_inductive_definition
         `!q s. If e (c ;; while e c) q s ==> while e c q s`;;

let while_def = new_definition
 `While e c q =
    {s | !w. (!s:S. (if e(s) then c w s else q s) ==> w s) ==> w s}`;;

let monotonic = new_definition
 `monotonic c <=> !q q'. q SUBSET q' ==> (c q) SUBSET (c q')`;;

let MONOTONIC_ASSIGN = Miz3_inline.prove
 (`monotonic (Assign f)`,
  ("@binding:Tutorial/all.ml:780:4:MONOTONIC_ASSIGN:0", {miz|parameter f be ?143103->?143103;
monotonic (Assign f) by SIMP_TAC [monotonic; assign; SUBSET; o_THM; IN];
|miz}));;

let MONOTONIC_IF = Miz3_inline.prove
 (`monotonic c ==> monotonic (If e c)`,
  ("@binding:Tutorial/all.ml:784:4:MONOTONIC_IF:0", {miz|parameter e be ?143109->bool;
parameter c be (?143109->bool)->?143109->bool;
monotonic c ==> monotonic (If e c) by (REWRITE_TAC [monotonic; if_def] THEN SET_TAC []);
|miz}));;

let MONOTONIC_ITE = Miz3_inline.prove
 (`monotonic c1 /\ monotonic c2 ==> monotonic (Ite e c1 c2)`,
  ("@binding:Tutorial/all.ml:788:4:MONOTONIC_ITE:0", {miz|parameter e be ?143126->bool;
parameter c1 c2 be (?143126->bool)->?143126->bool;
monotonic c1 /\ monotonic c2 ==> monotonic (Ite e c1 c2) by (REWRITE_TAC [monotonic; ite_def] THEN SET_TAC []);
|miz}));;

let MONOTONIC_SEQ = Miz3_inline.prove
 (`monotonic c1 /\ monotonic c2 ==> monotonic (c1 ;; c2)`,
  ("@binding:Tutorial/all.ml:792:4:MONOTONIC_SEQ:0", {miz|parameter c1 c2 be (?143144->bool)->?143144->bool;
monotonic c1 /\ monotonic c2 ==> monotonic (c1 ;; c2) by (REWRITE_TAC [monotonic; sequence; o_THM] THEN SET_TAC []);
|miz}));;

let MONOTONIC_WHILE = Miz3_inline.prove
 (`monotonic c ==> monotonic(While e c)`,
  ("@binding:Tutorial/all.ml:796:4:MONOTONIC_WHILE:0", {miz|parameter e be ?143156->bool;
parameter c be (?143156->bool)->?143156->bool;
monotonic c ==> monotonic (While e c) by (REWRITE_TAC [monotonic; while_def] THEN SET_TAC []);
|miz}));;

let WHILE_THM = Miz3_inline.prove
 (`!e c q:S->bool.
    monotonic c
    ==> (!s. If e (c ;; While e c) q s ==> While e c q s) /\
        (!w'. (!s. If e (c ;; (\q. w')) q s ==> w' s)
              ==> (!a. While e c q a ==> w' a)) /\
        (!s. While e c q s <=> If e (c ;; While e c) q s)`,
  ("@binding:Tutorial/all.ml:800:4:WHILE_THM:0", {miz|!(e:S->bool) c q. (monotonic c
==> (forall s. If e (c ;; While e c) q s ==> While e c q s) /\
    (forall w'.
         (forall s. If e (c ;; (\q. w')) q s ==> w' s)
         ==> (forall a. While e c q a ==> w' a)) /\
    (forall s. While e c q s <=> If e (c ;; While e c) q s))
proof
  let e be S->bool;
  let c be (S->bool)->S->bool;
  let q be S->bool;
  assume monotonic c [hyp];
  monotonic c
  ==> (forall w w'.
           (forall s. w s ==> w' s)
           ==> (forall s.
                    (if e s then c w s else q s)
                    ==> (if e s then c w' s else q s))) [sufficient5] by (REWRITE_TAC [monotonic] THEN SET_TAC []);
  forall w w'.
      (forall s. w s ==> w' s)
      ==> (forall s.
               (if e s then c w s else q s)
               ==> (if e s then c w' s else q s)) [sufficient4] by MATCH_MP_TAC, sufficient5, hyp;
  While e c q =
  (\s.
       forall w'.
           (forall a. (if e a then c w' a else q a) ==> w' a) ==> w' s) /\
  (forall w w'.
       (forall s. w s ==> w' s)
       ==> (forall s.
                (if e s then c w s else q s)
                ==> (if e s then c w' s else q s))) [sufficient3] by REWRITE_TAC [FUN_EQ_THM; while_def; IN_ELIM_THM], sufficient4;
  (forall e c (w :S->bool) q.
       (w :S->bool) =
       (\a.
            forall w'.
                (forall a. (if e a then c w' a else q a) ==> w' a)
                ==> w' a) /\
       (forall (w :S->bool) w'.
            (forall a. (w :S->bool) a ==> w' a)
            ==> (forall a.
                     (if e a then c (w :S->bool) a else q a)
                     ==> (if e a then c w' a else q a)))
       ==> (forall s.
                (if e s then c (w :S->bool) s else q s)
                ==> (w :S->bool) s) /\
           (forall w'.
                (forall s. (if e s then c w' s else q s) ==> w' s)
                ==> (forall a. (w :S->bool) a ==> w' a)) /\
           (forall a.
                (w :S->bool) a <=>
                (if e a then c (w :S->bool) a else q a)))
  ==> (forall s.
           (if e s then c (While e c q) s else q s) ==> While e c q s) /\
      (forall w'.
           (forall s. (if e s then c w' s else q s) ==> w' s)
           ==> (forall a. While e c q a ==> w' a)) /\
      (forall s.
           While e c q s <=> (if e s then c (While e c q) s else q s)) [sufficient2] by DISCH_THEN MATCH_MP_TAC, hyp, sufficient3;
  (forall e c (w :S->bool) q.
       (w :S->bool) =
       (\a.
            forall w'.
                (forall a. (if e a then c w' a else q a) ==> w' a)
                ==> w' a)
       ==> (forall (w :S->bool) w'.
                (forall a. (w :S->bool) a ==> w' a)
                ==> (forall a.
                         (if e a then c (w :S->bool) a else q a)
                         ==> (if e a then c w' a else q a)))
       ==> (forall s.
                (if e s then c (w :S->bool) s else q s)
                ==> (w :S->bool) s) /\
           (forall w'.
                (forall s. (if e s then c w' s else q s) ==> w' s)
                ==> (forall a. (w :S->bool) a ==> w' a)) /\
           (forall a.
                (w :S->bool) a <=>
                (if e a then c (w :S->bool) a else q a)))
  ==> (forall s. If e (c ;; While e c) q s ==> While e c q s) /\
      (forall w'.
           (forall s. If e (c ;; (\q. w')) q s ==> w' s)
           ==> (forall a. While e c q a ==> w' a)) /\
      (forall s. While e c q s <=> If e (c ;; While e c) q s) [sufficient] by REWRITE_TAC [if_def; sequence; o_THM; IN_ELIM_THM; IMP_IMP], sufficient2;
qed by (o) ((o) ((o) MP_TAC GEN_ALL) DISCH_ALL)
  derive_nonschematic_inductive_relations
  `!s:S. (if e s then c w s else q s) ==> w s`, hyp, sufficient;
|miz}));;

let WHILE_FIX = Miz3_inline.prove
 (`!e c. monotonic c ==> (While e c = If e (c ;; While e c))`,
  ("@binding:Tutorial/all.ml:815:4:WHILE_FIX:0", {miz|!(e:?143308->bool) c. (monotonic c ==> While e c = If e (c ;; While e c)) by (REWRITE_TAC [FUN_EQ_THM] THEN MESON_TAC [WHILE_THM]);
|miz}));;

let correct = new_definition
 `correct p c q <=> p SUBSET (c q)`;;

let CORRECT_PRESTRENGTH = Miz3_inline.prove
 (`!p p' c q. p SUBSET p' /\ correct p' c q ==> correct p c q`,
  ("@binding:Tutorial/all.ml:822:4:CORRECT_PRESTRENGTH:0", {miz|!p p' (c:?143343->?143342->bool) q. (p SUBSET p' /\ correct p' c q ==> correct p c q) by REWRITE_TAC [correct; SUBSET_TRANS];
|miz}));;

let CORRECT_POSTWEAK = Miz3_inline.prove
 (`!p c q q'. monotonic c /\ correct p c q' /\ q' SUBSET q ==> correct p c q`,
  ("@binding:Tutorial/all.ml:826:4:CORRECT_POSTWEAK:0", {miz|!p (c:(?143375->bool)->?143376->bool) q q'. (monotonic c /\ correct p c q' /\ q' SUBSET q ==> correct p c q) by (REWRITE_TAC [correct; monotonic] THEN SET_TAC []);
|miz}));;

let CORRECT_ASSIGN = Miz3_inline.prove
 (`!p f q. (p SUBSET (q o f)) ==> correct p (Assign f) q`,
  ("@binding:Tutorial/all.ml:830:4:CORRECT_ASSIGN:0", {miz|!(p:?143412->bool) f q. (p SUBSET q o f ==> correct p (Assign f) q) by REWRITE_TAC [correct; assign];
|miz}));;

let CORRECT_SEQ = Miz3_inline.prove
 (`!p q r c1 c2.
        monotonic c1 /\ correct p c1 r /\ correct r c2 q
        ==> correct p (c1 ;; c2) q`,
  ("@binding:Tutorial/all.ml:834:4:CORRECT_SEQ:0", {miz|!(p:?143448->bool) q r c1 c2. (monotonic c1 /\ correct p c1 r /\ correct r c2 q
==> correct p (c1 ;; c2) q) by (REWRITE_TAC [correct; sequence; monotonic; o_THM] THEN SET_TAC []);
|miz}));;

let CORRECT_ITE = Miz3_inline.prove
 (`!p e c1 c2 q.
       correct (p INTER e) c1 q /\ correct (p INTER (UNIV DIFF e)) c2 q
       ==> correct p (Ite e c1 c2) q`,
  ("@binding:Tutorial/all.ml:840:4:CORRECT_ITE:0", {miz|!p e c1 c2 q. (correct (p INTER e) c1 q /\ correct (p INTER ((:?143523) DIFF e)) c2 q
==> correct p (Ite e c1 c2) q) by (REWRITE_TAC [correct; ite_def] THEN SET_TAC []);
|miz}));;

let CORRECT_IF = Miz3_inline.prove
 (`!p e c q.
       correct (p INTER e) c q /\ p INTER (UNIV DIFF e) SUBSET q
       ==> correct p (If e c) q`,
  ("@binding:Tutorial/all.ml:846:4:CORRECT_IF:0", {miz|!p e c q. (correct (p INTER e) c q /\ p INTER ((:?143570) DIFF e) SUBSET q
==> correct p (If e c) q) by (REWRITE_TAC [correct; if_def] THEN SET_TAC []);
|miz}));;

let CORRECT_WHILE = Miz3_inline.prove
 (`!(<<) p c q e invariant.
      monotonic c /\
      WF(<<) /\
      p SUBSET invariant /\
      (UNIV DIFF e) INTER invariant SUBSET q /\
      (!X:S. correct (invariant INTER e INTER (\s. X = s)) c
                     (invariant INTER (\s. s << X)))
      ==> correct p (While e c) q`,
  ("@binding:Tutorial/all.ml:852:4:CORRECT_WHILE:0", {miz|!v p c q e invariant. (monotonic c /\
WF v /\
p SUBSET invariant /\
((:S) DIFF e) INTER invariant SUBSET q /\
(forall X.
     correct (invariant INTER e INTER (\s. X = s)) c
     (invariant INTER (\s. v s X)))
==> correct p (While e c) q)
proof
  forall v p (c :(S->bool)->S->bool) q e invariant.
      monotonic (c :(S->bool)->S->bool) /\
      WF v /\
      (forall x. p x ==> invariant x) /\
      (forall x. ~e x /\ invariant x ==> q x) /\
      (forall X x.
           invariant x /\ e x /\ X = x
           ==> (c :(S->bool)->S->bool) (invariant INTER (\s. v s X)) x)
      ==> (forall x. p x ==> While e (c :(S->bool)->S->bool) q x) [sufficient]
  proof
    let << be S->S->bool;
    let p be S->bool;
    let c be (S->bool)->S->bool;
    let q e invariant be S->bool;
    assume monotonic c /\
    WF (<<) /\
    (forall x. p x ==> invariant x) /\
    (forall x. ~e x /\ invariant x ==> q x) /\
    (forall X x.
         invariant x /\ e x /\ X = x ==> c (invariant INTER (\s. s << X)) x) [hyp];
    monotonic c [part] by MESON_TAC, hyp;
    WF (<<) [part2] by MESON_TAC, hyp;
    forall x. p x ==> invariant x [part3] by MESON_TAC, hyp;
    forall x. ~e x /\ invariant x ==> q x [part4] by MESON_TAC, hyp;
    forall X x.
        invariant x /\ e x /\ X = x ==> c (invariant INTER (\s. s << X)) x [part5] by MESON_TAC, hyp;
    forall s. invariant s ==> While e c q s [first]
    proof
      forall s.
          (forall y. y << s ==> invariant y ==> While e c q y)
          ==> invariant s
          ==> While e c q s [sufficient2]
      proof
        let s be S;
        assume forall y. y << s ==> invariant y ==> While e c q y [hyp2];
        assume invariant s [hyp3];
        if e s then c (While e c q) s else q s [sufficient4]
        proof
          cases;
          suppose e s [case_hyp];
            invariant s /\ e s /\ s = s ==> c (invariant INTER (\s'. s' << s)) s [fact] by SPECL [`s:S`; `s:S`], part5;
            (forall q q' x. (forall x. q x ==> q' x) ==> c q x ==> c q' x)
            ==> c (invariant INTER (\s'. s' << s)) s
            ==> c (While e c q) s [sufficient8] by (DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC [INTER; IN_ELIM_THM; IN]), part2, part3, part4, hyp2, hyp3, case_hyp;
            (forall q q'. q SUBSET q' ==> c q SUBSET c q')
            ==> c (invariant INTER (\s'. s' << s)) s
            ==> c (While e c q) s [sufficient7] by REWRITE_TAC [SUBSET; IN; RIGHT_IMP_FORALL_THM], sufficient8;
            c (invariant INTER (\s'. s' << s)) s ==> c (While e c q) s [sufficient6] by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [monotonic])), part, part2, part3, part4, hyp2, hyp3, case_hyp, sufficient7;
            (invariant s /\ e s /\ s = s ==> c (invariant INTER (\s'. s' << s)) s)
            ==> c (While e c q) s [sufficient5] by ASM_REWRITE_TAC [], part, part2, part3, part4, hyp2, hyp3, case_hyp, sufficient6;
            c (While e c q) s [reduced] by MATCH_MP_TAC, sufficient5, fact;
          qed by REWRITE_TAC, case_hyp, reduced;
          suppose ~e s [case_hyp2];
            q s [reduced2] by ASM_MESON_TAC [], part, part2, part3, part4, part5, hyp2, hyp3, case_hyp2;
          qed by REWRITE_TAC, case_hyp2, reduced2;
        end;
        If e (c ;; While e c) q s [sufficient3] by REWRITE_TAC [if_def; sequence; o_THM; IN_ELIM_THM], sufficient4;
      qed by FIRST_ASSUM (fun th -> ONCE_REWRITE_TAC [MATCH_MP WHILE_FIX th]), part, part2, part3, part4, part5, hyp2, hyp3, sufficient3;
    qed by FIRST_ASSUM ((o) MATCH_MP_TAC (REWRITE_RULE [WF_IND])), part, part2, part3, part4, part5, sufficient2;
    (forall s. invariant s ==> While e c q s)
    ==> (forall x. p x ==> While e c q x) [second] by ASM_MESON_TAC [], part, part2, part3, part4, part5;
  qed by SUBGOAL_THEN `!s:S. invariant s ==> While e c q s` MP_TAC, part, part2, part3, part4, part5, first, second;
qed by REWRITE_TAC [correct; SUBSET; IN_INTER; IN_UNIV; IN_DIFF; IN], sufficient;
|miz}));;

let assert_def = new_definition
 `assert (p:S->bool) (q:S->bool) = q`;;

let variant_def = new_definition
 `variant ((<<):S->S->bool) (q:S->bool) = q`;;

let CORRECT_SEQ_VC = Miz3_inline.prove
 (`!p q r c1 c2.
        monotonic c1 /\ correct p c1 r /\ correct r c2 q
        ==> correct p (c1 ;; assert r ;; c2) q`,
  ("@binding:Tutorial/all.ml:881:4:CORRECT_SEQ_VC:0", {miz|!(p:?143739->bool) q r c1 c2. (monotonic c1 /\ correct p c1 r /\ correct r c2 q
==> correct p (c1 ;; assert r ;; c2) q) by (REWRITE_TAC [correct; sequence; monotonic; assert_def; o_THM] THEN SET_TAC []);
|miz}));;

let CORRECT_WHILE_VC = Miz3_inline.prove
 (`!(<<) p c q e invariant.
      monotonic c /\
      WF(<<) /\
      p SUBSET invariant /\
      (UNIV DIFF e) INTER invariant SUBSET q /\
      (!X:S. correct (invariant INTER e INTER (\s. X = s)) c
                     (invariant INTER (\s. s << X)))
      ==> correct p (While e (assert invariant ;; variant(<<) ;; c)) q`,
  ("@binding:Tutorial/all.ml:887:4:CORRECT_WHILE_VC:0", {miz|!v p c q e invariant. (monotonic c /\
WF v /\
p SUBSET invariant /\
((:S) DIFF e) INTER invariant SUBSET q /\
(forall X.
     correct (invariant INTER e INTER (\s. X = s)) c
     (invariant INTER (\s. v s X)))
==> correct p (While e (assert invariant ;; variant v ;; c)) q)
proof
  let << be S->S->bool;
  let p be S->bool;
  let c be (S->bool)->S->bool;
  let q e invariant be S->bool;
  assume monotonic c /\
  WF (<<) /\
  p SUBSET invariant /\
  ((:S) DIFF e) INTER invariant SUBSET q /\
  (forall X.
       correct (invariant INTER e INTER (\s. X = s)) c
       (invariant INTER (\s. s << X))) [hyp];
qed by (REWRITE_TAC [sequence; variant_def; assert_def; o_DEF; ETA_AX] THEN ASM_MESON_TAC [CORRECT_WHILE]), hyp;
|miz}));;

let MONOTONIC_ASSERT = Miz3_inline.prove
 (`monotonic (assert p)`,
  ("@binding:Tutorial/all.ml:900:4:MONOTONIC_ASSERT:0", {miz|parameter p be ?143843->bool;
monotonic (assert p) by REWRITE_TAC [assert_def; monotonic];
|miz}));;

let MONOTONIC_VARIANT = Miz3_inline.prove
 (`monotonic (variant p)`,
  ("@binding:Tutorial/all.ml:904:4:MONOTONIC_VARIANT:0", {miz|parameter p be ?143849->?143849->bool;
monotonic (variant p) by REWRITE_TAC [variant_def; monotonic];
|miz}));;

let MONO_TAC =
  REPEAT(MATCH_MP_TAC MONOTONIC_WHILE ORELSE
         (MAP_FIRST MATCH_MP_TAC
           [MONOTONIC_SEQ; MONOTONIC_IF; MONOTONIC_ITE] THEN CONJ_TAC)) THEN
  MAP_FIRST MATCH_ACCEPT_TAC
   [MONOTONIC_ASSIGN; MONOTONIC_ASSERT; MONOTONIC_VARIANT];;

let VC_TAC =
  FIRST
   [MATCH_MP_TAC CORRECT_SEQ_VC THEN CONJ_TAC THENL [MONO_TAC; CONJ_TAC];
    MATCH_MP_TAC CORRECT_ITE THEN CONJ_TAC;
    MATCH_MP_TAC CORRECT_IF THEN CONJ_TAC;
    MATCH_MP_TAC CORRECT_WHILE_VC THEN REPEAT CONJ_TAC THENL
     [MONO_TAC; TRY(MATCH_ACCEPT_TAC WF_MEASURE); ALL_TAC; ALL_TAC;
      REWRITE_TAC[FORALL_PAIR_THM; MEASURE] THEN REPEAT GEN_TAC];
    MATCH_MP_TAC CORRECT_ASSIGN];;

needs "Library/prime.ml";;

(* ------------------------------------------------------------------------- *)
(* x = m, y = n;                                                             *)
(* while (!(x == 0 || y == 0))                                               *)
(*  { if (x < y) y = y - x;                                                  *)
(*    else x = x - y;                                                        *)
(*  }                                                                        *)
(* if (x == 0) x = y;                                                        *)
(* ------------------------------------------------------------------------- *)

g `correct
    (\(m,n,x,y). T)
    (Assign (\(m,n,x,y). m,n,m,n) ;;         // x,y := m,n
     assert (\(m,n,x,y). x = m /\ y = n) ;;
     While (\(m,n,x,y). ~(x = 0 \/ y = 0))
      (assert (\(m,n,x,y). gcd(x,y) = gcd(m,n)) ;;
       variant(MEASURE(\(m,n,x,y). x + y)) ;;
       Ite (\(m,n,x,y). x < y)
           (Assign (\(m,n,x,y). m,n,x,y - x))
           (Assign (\(m,n,x,y). m,n,x - y,y))) ;;
     assert (\(m,n,x,y). (x = 0 \/ y = 0) /\ gcd(x,y) = gcd(m,n)) ;;
     If (\(m,n,x,y). x = 0) (Assign (\(m,n,x,y). (m,n,y,y))))
  (\(m,n,x,y). gcd(m,n) = x)`;;

e(REPEAT VC_TAC);;

b();;
e(REPEAT VC_TAC THEN REWRITE_TAC[SUBSET; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `n:num`; `x:num`; `y:num`] THEN
  REWRITE_TAC[IN; INTER; UNIV; DIFF; o_DEF; IN_ELIM_THM; PAIR_EQ] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN SIMP_TAC[]);;

e(SIMP_TAC[GCD_SUB; LT_IMP_LE]);;
e ARITH_TAC;;

e(SIMP_TAC[GCD_SUB; NOT_LT] THEN ARITH_TAC);;

e(MESON_TAC[GCD_0]);;

e(MESON_TAC[GCD_0; GCD_SYM]);;

parse_as_infix("refines",(12,"right"));;

let refines = new_definition
 `c2 refines c1 <=> !q. c1(q) SUBSET c2(q)`;;

let REFINES_REFL = Miz3_inline.prove
 (`!c. c refines c`,
  ("@binding:Tutorial/all.ml:972:4:REFINES_REFL:0", {miz|!(c:?158206->?158207->bool). (c refines c) by REWRITE_TAC [refines; SUBSET_REFL];
|miz}));;

let REFINES_TRANS = Miz3_inline.prove
 (`!c1 c2 c3. c3 refines c2 /\ c2 refines c1 ==> c3 refines c1`,
  ("@binding:Tutorial/all.ml:976:4:REFINES_TRANS:0", {miz|!(c1:?158227->?158228->bool) c2 c3. (c3 refines c2 /\ c2 refines c1 ==> c3 refines c1) by (REWRITE_TAC [refines] THEN MESON_TAC [SUBSET_TRANS]);
|miz}));;

let REFINES_CORRECT = Miz3_inline.prove
 (`correct p c1 q /\ c2 refines c1 ==> correct p c2 q`,
  ("@binding:Tutorial/all.ml:980:4:REFINES_CORRECT:0", {miz|parameter c1 c2 be ?158242->?158245->bool;
parameter p be ?158245->bool;
parameter q be ?158242;
correct p c1 q /\ c2 refines c1 ==> correct p c2 q by (REWRITE_TAC [correct; refines] THEN MESON_TAC [SUBSET_TRANS]);
|miz}));;

let REFINES_WHILE = Miz3_inline.prove
 (`c' refines c ==> While e c' refines While e c`,
  ("@binding:Tutorial/all.ml:984:4:REFINES_WHILE:0", {miz|parameter c' c be (?158272->bool)->?158272->bool;
parameter e be ?158272->bool;
c' refines c ==> While e c' refines While e c by (REWRITE_TAC [refines; while_def; SUBSET; IN_ELIM_THM; IN] THEN MESON_TAC []);
|miz}));;

let specification = new_definition
 `specification(p,q) r = if q SUBSET r then p else {}`;;

let REFINES_SPECIFICATION = Miz3_inline.prove
 (`c refines specification(p,q) ==> correct p c q`,
  ("@binding:Tutorial/all.ml:991:4:REFINES_SPECIFICATION:0", {miz|parameter p be ?158300->bool;
parameter c be (?158299->bool)->?158300->bool;
parameter q be ?158299->bool;
c refines specification (p,q) ==> correct p c q by (REWRITE_TAC [specification; correct; refines] THEN MESON_TAC [SUBSET_REFL; SUBSET_EMPTY]);
|miz}));;

(* ========================================================================= *)
(* Number theory                                                             *)
(* ========================================================================= *)

needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/binomial.ml";;

prioritize_num();;

let FERMAT_PRIME_CONV n =
  let tm = subst [mk_small_numeral n,`x:num`] `prime(2 EXP (2 EXP x) + 1)` in
  (RAND_CONV NUM_REDUCE_CONV THENC PRIME_CONV) tm;;

(Miz3_inline.theorem "@binding:Tutorial/all.ml:1010:0:__miz3_expression_1010_0:0" {miz|prime (2 EXP (2 EXP 0) + 1) = T [1] by ACCEPT_TAC (FERMAT_PRIME_CONV 0);
|miz});;
(Miz3_inline.theorem "@binding:Tutorial/all.ml:1011:0:__miz3_expression_1011_0:0" {miz|prime (2 EXP (2 EXP 1) + 1) = T [1] by ACCEPT_TAC (FERMAT_PRIME_CONV 1);
|miz});;
(Miz3_inline.theorem "@binding:Tutorial/all.ml:1012:0:__miz3_expression_1012_0:0" {miz|prime (2 EXP (2 EXP 2) + 1) = T [1] by ACCEPT_TAC (FERMAT_PRIME_CONV 2);
|miz});;
(Miz3_inline.theorem "@binding:Tutorial/all.ml:1013:0:__miz3_expression_1013_0:0" {miz|prime (2 EXP (2 EXP 3) + 1) = T [1] by ACCEPT_TAC (FERMAT_PRIME_CONV 3);
|miz});;
(Miz3_inline.theorem "@binding:Tutorial/all.ml:1014:0:__miz3_expression_1014_0:0" {miz|prime (2 EXP (2 EXP 4) + 1) = T [1] by ACCEPT_TAC (FERMAT_PRIME_CONV 4);
|miz});;
(Miz3_inline.theorem "@binding:Tutorial/all.ml:1015:0:__miz3_expression_1015_0:0" {miz|prime (2 EXP (2 EXP 5) + 1) = F [1] by ACCEPT_TAC (FERMAT_PRIME_CONV 5);
|miz});;
(Miz3_inline.theorem "@binding:Tutorial/all.ml:1016:0:__miz3_expression_1016_0:0" {miz|prime (2 EXP (2 EXP 6) + 1) = F [1] by ACCEPT_TAC (FERMAT_PRIME_CONV 6);
|miz});;
(Miz3_inline.theorem "@binding:Tutorial/all.ml:1017:0:__miz3_expression_1017_0:0" {miz|prime (2 EXP (2 EXP 7) + 1) = F [1] by ACCEPT_TAC (FERMAT_PRIME_CONV 7);
|miz});;
(Miz3_inline.theorem "@binding:Tutorial/all.ml:1018:0:__miz3_expression_1018_0:0" {miz|prime (2 EXP (2 EXP 8) + 1) = F [1] by ACCEPT_TAC (FERMAT_PRIME_CONV 8);
|miz});;

let CONG_TRIVIAL = Miz3_inline.prove
 (`!x y. n divides x /\ n divides y ==> (x == y) (mod n)`,
  ("@binding:Tutorial/all.ml:1020:4:CONG_TRIVIAL:0", {miz|parameter n be num;
forall x y. n divides x /\ n divides y ==> (x == y) (mod n) by MESON_TAC [CONG_0; CONG_SYM; CONG_TRANS];
|miz}));;

let LITTLE_CHECK_CONV tm =
  EQT_ELIM((RATOR_CONV(LAND_CONV NUM_EXP_CONV) THENC CONG_CONV) tm);;

(Miz3_inline.theorem "@binding:Tutorial/all.ml:1027:0:__miz3_expression_1027_0:0" {miz|(9 EXP 8 == 9) (mod 3) by LITTLE_CHECK_CONV;
|miz});;
(Miz3_inline.theorem "@binding:Tutorial/all.ml:1028:0:__miz3_expression_1028_0:0" {miz|(9 EXP 3 == 9) (mod 3) by LITTLE_CHECK_CONV;
|miz});;
(Miz3_inline.theorem "@binding:Tutorial/all.ml:1029:0:__miz3_expression_1029_0:0" {miz|(10 EXP 7 == 10) (mod 7) by LITTLE_CHECK_CONV;
|miz});;
(Miz3_inline.theorem "@binding:Tutorial/all.ml:1030:0:__miz3_expression_1030_0:0" {miz|(2 EXP 7 == 2) (mod 7) by LITTLE_CHECK_CONV;
|miz});;
(Miz3_inline.theorem "@binding:Tutorial/all.ml:1031:0:__miz3_expression_1031_0:0" {miz|(777 EXP 13 == 777) (mod 13) by LITTLE_CHECK_CONV;
|miz});;

let DIVIDES_FACT_PRIME = Miz3_inline.prove
 (`!p. prime p ==> !n. p divides (FACT n) <=> p <= n`,
  ("@binding:Tutorial/all.ml:1033:4:DIVIDES_FACT_PRIME:0", {miz|forall p. prime p ==> (forall n. p divides FACT n <=> p <= n)
proof
  let p be num;
  assume prime p [hyp];
  p divides FACT 0 <=> p <= 0 [base] by (REWRITE_TAC [FACT; LE] THEN ASM_MESON_TAC [DIVIDES_ONE; PRIME_0; PRIME_1]), hyp;
  now [step]
    let n be num;
    assume p divides FACT n <=> p <= n [hyp2];
    thus p divides FACT (SUC n) <=> p <= SUC n
    proof
      p divides SUC n * FACT n <=> p = SUC n \/ p <= n [sufficient] by ASM_MESON_TAC
        [PRIME_DIVPROD_EQ;
        DIVIDES_LE;
        NOT_SUC;
        DIVIDES_REFL;
        ARITH_RULE `~(p <= n) /\ p <= SUC n ==> p = SUC n`], hyp, hyp2;
    qed by REWRITE_TAC [FACT; LE], sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let DIVIDES_BINOM_PRIME = Miz3_inline.prove
 (`!n p. prime p /\ 0 < n /\ n < p ==> p divides binom(p,n)`,
  ("@binding:Tutorial/all.ml:1040:4:DIVIDES_BINOM_PRIME:0", {miz|forall n p. prime p /\ 0 < n /\ n < p ==> p divides binom (p,n)
proof
  let n p be num;
  assume prime p /\ 0 < n /\ n < p [hyp];
  (p <= p - n \/ p <= n \/ p divides binom (p,n) <=> p <= p)
  ==> p divides binom (p,n) [sufficient2] by (ASM_REWRITE_TAC [GSYM NOT_LT; LT_REFL] THEN ASM_SIMP_TAC [ARITH_RULE `0 < n /\ n < p ==> p - n < p`]), hyp;
  (p divides FACT (p - n) * FACT n * binom (p - n + n,n) <=>
   p divides FACT (p - n + n))
  ==> p divides binom (p,n) [sufficient] by ASM_SIMP_TAC [DIVIDES_FACT_PRIME; PRIME_DIVPROD_EQ; SUB_ADD; LT_IMP_LE], hyp, sufficient2;
qed by MP_TAC
  (AP_TERM `(divides) p`
     (SPECL [`(p:num) - (n:num)`; `n:num`] BINOM_FACT)), hyp, sufficient;
|miz}));;

let DIVIDES_NSUM = Miz3_inline.prove
 (`!m n. (!i. m <= i /\ i <= n ==> p divides f(i)) ==> p divides nsum(m..n) f`,
  ("@binding:Tutorial/all.ml:1048:4:DIVIDES_NSUM:0", {miz|parameter p be num;
parameter f be num->num;
!m n. ((forall i. m <= i /\ i <= n ==> p divides f i)
==> p divides nsum (m..n) f)
proof
  let m be num;
  (forall i. m <= i /\ i <= 0 ==> p divides f i)
  ==> p divides nsum (m..0) f [base] by (ASM_REWRITE_TAC [NSUM_CLAUSES_NUMSEG] THEN ASM_MESON_TAC [LE; LE_TRANS; DIVIDES_0; DIVIDES_ADD; LE_REFL]);
  now [step]
    let n be num;
    assume (forall i. m <= i /\ i <= n ==> p divides f i)
    ==> p divides nsum (m..n) f [hyp];
    thus (forall i. m <= i /\ i <= SUC n ==> p divides f i)
    ==> p divides nsum (m..SUC n) f by (ASM_REWRITE_TAC [NSUM_CLAUSES_NUMSEG] THEN ASM_MESON_TAC [LE; LE_TRANS; DIVIDES_0; DIVIDES_ADD; LE_REFL]), hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let FLT_LEMMA = Miz3_inline.prove
 (`!p a b. prime p ==> ((a + b) EXP p == a EXP p + b EXP p) (mod p)`,
  ("@binding:Tutorial/all.ml:1053:4:FLT_LEMMA:0", {miz|forall p a b. prime p ==> ((a + b) EXP p == a EXP p + b EXP p) (mod p)
proof
  let p a b be num;
  assume prime p [hyp];
  1 <= p /\ 0 < p [first]
  proof
    ~(p = 0) [fact] by MATCH_MP PRIME_IMP_NZ, hyp;
    ~(p = 0) ==> 1 <= p /\ 0 < p [sufficient2] by ARITH_TAC, hyp;
  qed by MATCH_MP_TAC, sufficient2, fact;
  now [second]
    assume 1 <= p [hyp2];
    assume 0 < p [hyp3];
    thus (nsum (0..p) (\k. binom (p,k) * a EXP k * b EXP (p - k)) ==
     a EXP p + b EXP p)
    (mod p)
    proof
      forall i.
          1 <= i /\ i <= p - 1
          ==> p divides (\k. binom (p,k) * a EXP k * b EXP (p - k)) i [sufficient8] by ASM_MESON_TAC
        [DIVIDES_RMUL;
        DIVIDES_BINOM_PRIME;
        ARITH_RULE
          `0 < p /\ 1 <= i /\ i <= p - 1 ==> 0 < i /\ i < p`], hyp, hyp2, hyp3;
      p divides nsum (1..p - 1) (\k. binom (p,k) * a EXP k * b EXP (p - k)) [sufficient7] by MATCH_MP_TAC DIVIDES_NSUM, sufficient8;
      (nsum (1..p - 1) (\k. binom (p,k) * a EXP k * b EXP (p - k)) == 0)
      (mod p) [sufficient6] by REWRITE_TAC [CONG_0], sufficient7;
      ((b EXP p +
        nsum (1..p - 1) (\k. binom (p,k) * a EXP k * b EXP (p - k))) +
       a EXP p ==
       (b EXP p + 0) + a EXP p)
      (mod p) [sufficient5] by REPEAT (then_ (MATCH_MP_TAC CONG_ADD) (REWRITE_TAC [CONG_REFL])), hyp, hyp2, hyp3, sufficient6;
      ((b EXP p +
        nsum (1..p - 1) (\k. binom (p,k) * a EXP k * b EXP (p - k))) +
       a EXP p ==
       a EXP p + b EXP p)
      (mod p) [sufficient4] by GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `a + b = (b + 0) + a`], hyp, hyp2, hyp3, sufficient5;
      ((binom (p,0) * a EXP 0 * b EXP (p - 0) +
        nsum (1..p - 1) (\k. binom (p,k) * a EXP k * b EXP (p - k))) +
       binom (p,p) * a EXP p * b EXP (p - p) ==
       a EXP p + b EXP p)
      (mod p) [sufficient3] by REWRITE_TAC [SUB_0; SUB_REFL; EXP; binom; BINOM_REFL; MULT_CLAUSES], sufficient4;
    qed by ASM_SIMP_TAC [NSUM_CLAUSES_LEFT; LE_0; ARITH; NSUM_CLAUSES_RIGHT], hyp, hyp2, hyp3, sufficient3;
  end;
  (nsum (0..p) (\k. binom (p,k) * a EXP k * b EXP (p - k)) ==
   a EXP p + b EXP p)
  (mod p) [sufficient] by SUBGOAL_THEN `1 <= p /\ 0 < p` STRIP_ASSUME_TAC, hyp, first, second;
qed by REWRITE_TAC [BINOMIAL_THEOREM], sufficient;
|miz}));;

let FERMAT_LITTLE = Miz3_inline.prove
 (`!p a. prime p ==> (a EXP p == a) (mod p)`,
  ("@binding:Tutorial/all.ml:1066:4:FERMAT_LITTLE:0", {miz|forall p a. prime p ==> (a EXP p == a) (mod p)
proof
  let p be num;
  prime p ==> (forall a. (a EXP p == a) (mod p)) [sufficient]
  proof
    assume prime p [hyp];
    (0 EXP p == 0) (mod p) [base] by ASM_MESON_TAC [EXP_EQ_0; CONG_REFL; PRIME_0], hyp;
    now [step]
      let a be num;
      assume (a EXP p == a) (mod p) [hyp2];
      thus (SUC a EXP p == SUC a) (mod p) by ASM_MESON_TAC [ADD1; FLT_LEMMA; EXP_ONE; CONG_ADD; CONG_TRANS; CONG_REFL], hyp, hyp2;
    end;
  qed by INDUCT_TAC, base, step;
qed by REWRITE_TAC [RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let FERMAT_LITTLE_COPRIME = Miz3_inline.prove
 (`!p a. prime p /\ coprime(a,p) ==> (a EXP (p - 1) == 1) (mod p)`,
  ("@binding:Tutorial/all.ml:1073:4:FERMAT_LITTLE_COPRIME:0", {miz|forall p a. prime p /\ coprime (a,p) ==> (a EXP (p - 1) == 1) (mod p)
proof
  let p a be num;
  assume prime p /\ coprime (a,p) [hyp];
  exists a'. coprime (a',p) /\ (a' * a EXP (p - 1) == a' * 1) (mod p) [sufficient]
  proof
    take a;
    (a EXP SUC (p - 1) == a * 1) (mod p) [sufficient2] by ASM_SIMP_TAC [PRIME_IMP_NZ; ARITH_RULE `~(p = 0) ==> SUC(p - 1) = p`; FERMAT_LITTLE; MULT_CLAUSES], hyp;
  qed by ASM_REWRITE_TAC [GSYM (CONJUNCT2 EXP)], hyp, sufficient2;
qed by MATCH_MP_TAC CONG_MULT_LCANCEL, sufficient;
|miz}));;

let FERMAT_LITTLE_VARIANT = Miz3_inline.prove
 (`!p a. prime p ==> (a EXP (1 + m * (p - 1)) == a) (mod p)`,
  ("@binding:Tutorial/all.ml:1080:4:FERMAT_LITTLE_VARIANT:0", {miz|parameter m be num;
forall p a. prime p ==> (a EXP (1 + m * (p - 1)) == a) (mod p)
proof
  let p a be num;
  assume prime p [hyp];
  now [first]
    assume p divides a [hyp2];
    thus (a EXP (1 + m * (p - 1)) == a) (mod p) by ASM_MESON_TAC [CONG_TRIVIAL; ADD_AC; ADD1; DIVIDES_REXP_SUC], hyp, hyp2;
  end;
  now [second]
    assume coprime (p,a) [hyp3];
    thus (a EXP (1 + m * (p - 1)) == a) (mod p)
    proof
      (a == a) (mod p) /\ (a EXP (m * (p - 1)) == 1) (mod p) [sufficient3] by (REWRITE_TAC [GSYM EXP_EXP; CONG_REFL] THEN ASM_MESON_TAC [COPRIME_SYM; COPRIME_EXP; PHI_PRIME; FERMAT_LITTLE_COPRIME]), hyp, hyp3;
      (a * a EXP (m * (p - 1)) == a * 1) (mod p) [sufficient2] by MATCH_MP_TAC CONG_MULT, sufficient3;
      (a EXP (1 + m * (p - 1)) == a * 1) (mod p) [sufficient] by REWRITE_TAC [EXP_ADD; EXP_1], sufficient2;
    qed by GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `a = a * 1`], hyp, hyp3, sufficient;
  end;
qed by FIRST_ASSUM
  ((o) ((o) DISJ_CASES_TAC (SPEC `a:num`))
     (MATCH_MP PRIME_COPRIME_STRONG)), hyp, first, second;
|miz}));;

let RSA = Miz3_inline.prove
 (`prime p /\ prime q /\ ~(p = q) /\
   (d * e == 1) (mod ((p - 1) * (q - 1))) /\
   plaintext < p * q /\ (ciphertext = (plaintext EXP e) MOD (p * q))
   ==> (plaintext = (ciphertext EXP d) MOD (p * q))`,
  ("@binding:Tutorial/all.ml:1091:4:RSA:0", {miz|parameter e plaintext ciphertext d p q be num;
prime p /\
prime q /\
~(p = q) /\
(d * e == 1) (mod ((p - 1) * (q - 1))) /\
plaintext < p * q /\
ciphertext = plaintext EXP e MOD (p * q)
==> plaintext = ciphertext EXP d MOD (p * q)
proof
  assume prime p /\
  prime q /\
  ~(p = q) /\
  (d * e == 1) (mod ((p - 1) * (q - 1))) /\
  plaintext < p * q /\
  ciphertext = plaintext EXP e MOD (p * q) [hyp];
  prime p [part] by MESON_TAC, hyp;
  prime q [part2] by MESON_TAC, hyp;
  ~(p = q) [part3] by MESON_TAC, hyp;
  (d * e == 1) (mod ((p - 1) * (q - 1))) [part4] by MESON_TAC, hyp;
  plaintext < p * q [part5] by MESON_TAC, hyp;
  ciphertext = plaintext EXP e MOD (p * q) [part6] by MESON_TAC, hyp;
  (plaintext == plaintext EXP (e * d)) (mod (p * q)) [first]
  proof
    now [first2]
      assume d * e = 0 /\ (p - 1) * (q - 1) = 1 [hyp2];
      thus (plaintext == plaintext EXP (d * e)) (mod (p * q)) by ASM_MESON_TAC [MULT_EQ_1; ARITH_RULE `p - 1 = 1 <=> p = 2`], part, part2, part3, part5, part6, hyp2;
    end;
    now [second]
      assume exists m. d * e = 1 + m * (p - 1) * (q - 1) [hyp3];
      thus (plaintext == plaintext EXP (d * e)) (mod (p * q))
      proof
        coprime (p,q) /\
        (plaintext == plaintext EXP (d * e)) (mod p) /\
        (plaintext == plaintext EXP (d * e)) (mod q) [sufficient4] by (ASM_SIMP_TAC [DISTINCT_PRIME_COPRIME] THEN ASM_MESON_TAC [FERMAT_LITTLE_VARIANT; MULT_AC; CONG_SYM]), part, part2, part3, part5, part6, hyp3;
      qed by MATCH_MP_TAC CONG_CHINESE, sufficient4;
    end;
    (plaintext == plaintext EXP (d * e)) (mod (p * q)) [sufficient3] by FIRST_X_ASSUM ((o) DISJ_CASES_TAC (GEN_REWRITE_RULE I [CONG_TO_1])), part, part2, part3, part4, part5, part6, first2, second;
  qed by GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [MULT_SYM], part, part2, part3, part4, part5, part6, sufficient3;
  (plaintext == plaintext EXP (e * d)) (mod (p * q))
  ==> plaintext = plaintext EXP (e * d) MOD (p * q) [second2] by part, part2, part3, part4, part5, part6 from ASM_SIMP_TAC [CONG; MULT_EQ_0; PRIME_IMP_NZ; MOD_LT];
  plaintext = plaintext EXP (e * d) MOD (p * q) [sufficient2] by SUBGOAL_THEN
    `(plaintext == plaintext EXP (e * d)) (mod (p * q))` MP_TAC, part, part2, part3, part4, part5, part6, first, second2;
  plaintext = (plaintext EXP e MOD (p * q)) EXP d MOD (p * q) [sufficient] by ASM_SIMP_TAC [MOD_EXP_MOD; MULT_EQ_0; PRIME_IMP_NZ; EXP_EXP], part, part2, part3, part4, part5, part6, sufficient2;
qed by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, part6, sufficient;
|miz}));;

(* ========================================================================= *)
(* Real analysis                                                             *)
(* ========================================================================= *)

needs "Library/analysis.ml";;
needs "Library/transc.ml";;

let cheb = define
 `(!x. cheb 0 x = &1) /\
  (!x. cheb 1 x = x) /\
  (!n x. cheb (n + 2) x = &2 * x * cheb (n + 1) x - cheb n x)`;;

let CHEB_INDUCT = Miz3_inline.prove
 (`!P. P 0 /\ P 1 /\ (!n. P n /\ P(n + 1) ==> P(n + 2)) ==> !n. P n`,
  ("@binding:Tutorial/all.ml:1118:4:CHEB_INDUCT:0", {miz|!P. (P 0 /\ P 1 /\ (forall n. P n /\ P (n + 1) ==> P (n + 2))
==> (forall n. P n))
proof
  let P be num->bool;
  assume P 0 /\ P 1 /\ (forall n. P n /\ P (n + 1) ==> P (n + 2)) [hyp];
  P 0 /\ P (0 + 1) [base] by ASM_SIMP_TAC [ADD1; GSYM ADD_ASSOC; ARITH], hyp;
  now [step]
    let n be num;
    assume P n /\ P (n + 1) [hyp2];
    thus P (SUC n) /\ P (SUC n + 1) by (ASM_SIMP_TAC [ADD1; GSYM ADD_ASSOC] THEN ASM_SIMP_TAC [ARITH]), hyp, hyp2;
  end;
  forall n. P n /\ P (n + 1) [sufficient] by INDUCT_TAC, base, step;
qed by SUBGOAL_THEN `!n. P n /\ P(n + 1)` (fun th -> MESON_TAC [th]), hyp, sufficient;
|miz}));;

let CHEB_COS = Miz3_inline.prove
 (`!n x. cheb n (cos x) = cos(&n * x)`,
  ("@binding:Tutorial/all.ml:1125:4:CHEB_COS:0", {miz|forall n x. cheb n (cos x) = cos (&n * x)
proof
  forall n.
      (forall x. cheb n (cos x) = cos (&n * x)) /\
      (forall x. cheb (n + 1) (cos x) = cos (&(n + 1) * x))
      ==> (forall x.
               &2 * cos x * cheb (n + 1) (cos x) - cheb n (cos x) =
               cos (&(n + 2) * x)) [sufficient2]
  proof
    let n be num;
    assume (forall x. cheb n (cos x) = cos (&n * x)) /\
    (forall x. cheb (n + 1) (cos x) = cos (&(n + 1) * x)) [hyp];
    let x be real;
    &2 * cos x * (cos (&n * x) * cos x - sin (&n * x) * sin x) -
    cos (&n * x) =
    cos (&n * x) * (cos x pow 2 - sin x pow 2) -
    sin (&n * x) * &2 * sin x * cos x [sufficient4] by (MP_TAC (SPEC `x:real` SIN_CIRCLE) THEN CONV_TAC REAL_RING), hyp;
    &2 * cos x * cos (&n * x + x) - cos (&n * x) = cos (&n * x + &2 * x) [sufficient3] by REWRITE_TAC [COS_ADD; COS_DOUBLE; SIN_DOUBLE], sufficient4;
  qed by ASM_REWRITE_TAC [GSYM REAL_OF_NUM_ADD; REAL_MUL_LID; REAL_ADD_RDISTRIB], hyp, sufficient3;
  (forall x. cheb 0 (cos x) = cos (&0 * x)) /\
  (forall x. cheb 1 (cos x) = cos (&1 * x)) /\
  (forall n.
       (forall x. cheb n (cos x) = cos (&n * x)) /\
       (forall x. cheb (n + 1) (cos x) = cos (&(n + 1) * x))
       ==> (forall x. cheb (n + 2) (cos x) = cos (&(n + 2) * x))) [sufficient] by REWRITE_TAC [cheb; REAL_MUL_LZERO; REAL_MUL_LID; COS_0], sufficient2;
qed by MATCH_MP_TAC CHEB_INDUCT, sufficient;
|miz}));;

let CHEB_RIPPLE = Miz3_inline.prove
 (`!x. abs(x) <= &1 ==> abs(cheb n x) <= &1`,
  ("@binding:Tutorial/all.ml:1134:4:CHEB_RIPPLE:0", {miz|parameter n be num;
forall x. abs x <= &1 ==> abs (cheb n x) <= &1 by (REWRITE_TAC [GSYM REAL_BOUNDS_LE] THEN MESON_TAC [CHEB_COS; ACS_COS; COS_BOUNDS]);
|miz}));;

let NUM_ADD2_CONV =
  let add_tm = `(+):num->num->num`
  and two_tm = `2` in
  fun tm ->
    let m = mk_numeral(dest_numeral tm -/ num 2) in
    let tm' = mk_comb(mk_comb(add_tm,m),two_tm) in
    SYM(NUM_ADD_CONV tm');;

let CHEB_CONV =
  let [pth0;pth1;pth2] = CONJUNCTS cheb in
  let rec conv tm =
   (GEN_REWRITE_CONV I [pth0; pth1] ORELSEC
    (LAND_CONV NUM_ADD2_CONV THENC
     GEN_REWRITE_CONV I [pth2] THENC
     COMB2_CONV
      (funpow 3 RAND_CONV ((LAND_CONV NUM_ADD_CONV) THENC conv))
      conv THENC
     REAL_POLY_CONV)) tm in
  conv;;

(Miz3_inline.theorem "@binding:Tutorial/all.ml:1159:0:__miz3_expression_1159_0:0" {miz|parameter x be real;
cheb 8 x =
&128 * x pow 8 +
-- &256 * x pow 6 +
&160 * x pow 4 +
-- &32 * x pow 2 +
&1 by CHEB_CONV `cheb 8 x`;
|miz});;

let CHEB_2N1 = prove
 (`!n x. ((x - &1) * (cheb (2 * n + 1) x - &1) =
          (cheb (n + 1) x - cheb n x) pow 2) /\
         (&2 * (x pow 2 - &1) * (cheb (2 * n + 2) x - &1) =
          (cheb (n + 2) x - cheb n x) pow 2)`,
  ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN GEN_TAC THEN
  MATCH_MP_TAC CHEB_INDUCT THEN REWRITE_TAC[ARITH; cheb; CHEB_2; CHEB_3] THEN
  REPEAT(CHANGED_TAC
   (REWRITE_TAC[GSYM ADD_ASSOC; LEFT_ADD_DISTRIB; ARITH] THEN
    REWRITE_TAC[ARITH_RULE `n + 5 = (n + 3) + 2`;
                ARITH_RULE `n + 4 = (n + 2) + 2`;
                ARITH_RULE `n + 3 = (n + 1) + 2`;

                cheb])) THEN
  CONV_TAC REAL_RING);;

let IVT_LEMMA1 = Miz3_inline.prove
 (`!f. (!x. f contl x)
       ==> !x y. f(x) <= &0 /\ &0 <= f(y) ==> ?x. f(x) = &0`,
  ("@binding:Tutorial/all.ml:1177:4:IVT_LEMMA1:0", {miz|forall f.
    (forall x. f contl x)
    ==> (forall x y. f x <= &0 /\ &0 <= f y ==> (exists x. f x = &0)) by ASM_MESON_TAC [IVT; IVT2; REAL_LE_TOTAL];
|miz}));;

let IVT_LEMMA2 = Miz3_inline.prove
 (`!f. (!x. f contl x) /\ (?x. f(x) <= x) /\ (?y. y <= f(y)) ==> ?x. f(x) = x`,
  ("@binding:Tutorial/all.ml:1182:4:IVT_LEMMA2:0", {miz|!f. ((forall x. f contl x) /\ (exists x. f x <= x) /\ (exists y. y <= f y)
==> (exists x. f x = x))
proof
  now [sufficient]
    let y x be real;
    let f be real->real;
    assume forall x. f contl x [hyp];
    assume f x <= x [hyp2];
    assume y <= f y [hyp3];
    thus exists x. f x = x
    proof
      (forall x y.
           f x - x <= &0 /\ &0 <= f y - y ==> (exists x. f x - x = &0))
      ==> (exists x. f x = x) [sufficient3] by (SIMP_TAC [REAL_LE_SUB_LADD; REAL_LE_SUB_RADD; REAL_SUB_0; REAL_ADD_LID] THEN ASM_MESON_TAC []), hyp, hyp2, hyp3;
      ((forall x. (\x. f x - x) contl x)
       ==> (forall x y.
                (\x. f x - x) x <= &0 /\ &0 <= (\x. f x - x) y
                ==> (exists x. (\x. f x - x) x = &0)))
      ==> (exists x. f x = x) [sufficient2] by ASM_SIMP_TAC [CONT_SUB; CONT_X], hyp, hyp2, hyp3, sufficient3;
    qed by MP_TAC (SPEC `\x. f x - x` IVT_LEMMA1), hyp, hyp2, hyp3, sufficient2;
  end;
qed by REPEAT STRIP_TAC, sufficient;
|miz}));;

let SARKOVSKII_TRIVIAL = Miz3_inline.prove
 (`!f:real->real. (!x. f contl x) /\ (?x. f(f(f(x))) = x) ==> ?x. f(x) = x`,
  ("@binding:Tutorial/all.ml:1189:4:SARKOVSKII_TRIVIAL:0", {miz|forall f.
    (forall x. f contl x) /\ (exists x. f (f (f x)) = x)
    ==> (exists x. f x = x)
proof
  now [sufficient]
    let x be real;
    let f be real->real;
    assume forall x. f contl x [hyp];
    assume f (f (f x)) = x [hyp2];
    thus exists x. f x = x
    proof
      (exists x. f x <= x) /\ (exists y. y <= f y) [sufficient3]
      proof
        thus exists x. f x <= x
        proof
          f (f (f x)) = x
          ==> f x <= x \/ f (f x) <= f x \/ f (f (f x)) <= f (f x) [sufficient7] by REAL_ARITH_TAC, hyp;
          f x <= x \/ f (f x) <= f x \/ f (f (f x)) <= f (f x) [sufficient6] by MATCH_MP_TAC, sufficient7, hyp2;
        qed by MATCH_MP_TAC
          (MESON [] `P x \/ P (f x) \/ P (f(f x)) ==> ?x:real. P x`), sufficient6;
        thus exists y. y <= f y
        proof
          f (f (f x)) = x
          ==> x <= f x \/ f x <= f (f x) \/ f (f x) <= f (f (f x)) [sufficient5] by REAL_ARITH_TAC, hyp;
          x <= f x \/ f x <= f (f x) \/ f (f x) <= f (f (f x)) [sufficient4] by MATCH_MP_TAC, sufficient5, hyp2;
        qed by MATCH_MP_TAC
          (MESON [] `P x \/ P (f x) \/ P (f(f x)) ==> ?x:real. P x`), sufficient4;
      end;
      (forall x. f contl x) /\ (exists x. f x <= x) /\ (exists y. y <= f y) [sufficient2] by ASM_REWRITE_TAC [], hyp, hyp2, sufficient3;
    qed by MATCH_MP_TAC IVT_LEMMA2, sufficient2;
  end;
qed by REPEAT STRIP_TAC, sufficient;
|miz}));;

(* ========================================================================= *)
(* Embedding of logics                                                       *)
(* ========================================================================= *)

let string_INDUCT,string_RECURSION = define_type
 "string = String num";;

parse_as_infix("&&",(16,"right"));;
parse_as_infix("||",(15,"right"));;
parse_as_infix("-->",(14,"right"));;
parse_as_infix("<->",(13,"right"));;

parse_as_prefix "Not";;
parse_as_prefix "Box";;
parse_as_prefix "Diamond";;

let form_INDUCT,form_RECURSION = define_type
 "form = False
       | True
       | Atom string
       | Not form
       | && form form
       | || form form
       | --> form form
       | <-> form form
       | Box form
       | Diamond form";;

let holds = define
 `(holds (W,R) V False w <=> F) /\
  (holds (W,R) V True w <=> T) /\
  (holds (W,R) V (Atom a) w <=> V a w) /\
  (holds (W,R) V (Not p) w <=> ~(holds (W,R) V p w)) /\
  (holds (W,R) V (p && q) w <=> holds (W,R) V p w /\ holds (W,R) V q w) /\
  (holds (W,R) V (p || q) w <=> holds (W,R) V p w \/ holds (W,R) V q w) /\
  (holds (W,R) V (p --> q) w <=> holds (W,R) V p w ==> holds (W,R) V q w) /\
  (holds (W,R) V (p <-> q) w <=> holds (W,R) V p w <=> holds (W,R) V q w) /\
  (holds (W,R) V (Box p) w <=>
        !w'. w' IN W /\ R w w' ==> holds (W,R) V p w') /\
  (holds (W,R) V (Diamond p) w <=>
        ?w'. w' IN W /\ R w w' /\ holds (W,R) V p w')`;;

let holds_in = new_definition
 `holds_in (W,R) p = !V w. w IN W ==> holds (W,R) V p w`;;

parse_as_infix("|=",(11,"right"));;

let valid = new_definition
 `L |= p <=> !f. L f ==> holds_in f p`;;

let S4 = new_definition
 `S4(W,R) <=> ~(W = {}) /\ (!x y. R x y ==> x IN W /\ y IN W) /\
              (!x. x IN W ==> R x x) /\
              (!x y z. R x y /\ R y z ==> R x z)`;;

let LTL = new_definition
 `LTL(W,R) <=> (W = UNIV) /\ !x y:num. R x y <=> x <= y`;;

let GL = new_definition
 `GL(W,R) <=> ~(W = {}) /\ (!x y. R x y ==> x IN W /\ y IN W) /\
              WF(\x y. R y x) /\ (!x y z:num. R x y /\ R y z ==> R x z)`;;

let MODAL_TAC =
  REWRITE_TAC[valid; FORALL_PAIR_THM; holds_in; holds] THEN MESON_TAC[];;

let MODAL_RULE tm = prove(tm,MODAL_TAC);;

let TAUT_1 = (Miz3_inline.theorem "@binding:Tutorial/all.ml:1263:4:TAUT_1:0" {miz|parameter L be (?194988->bool)#(?194988->?194988->bool)->bool;
L |= Box True by MODAL_RULE;
|miz});;
let TAUT_2 = (Miz3_inline.theorem "@binding:Tutorial/all.ml:1264:4:TAUT_2:0" {miz|parameter L be (?194993->bool)#(?194993->?194993->bool)->bool;
parameter A B be form;
L |= Box (A --> B) --> Box A --> Box B by MODAL_RULE;
|miz});;
let TAUT_3 = (Miz3_inline.theorem "@binding:Tutorial/all.ml:1265:4:TAUT_3:0" {miz|parameter L be (?195006->bool)#(?195006->?195006->bool)->bool;
parameter A B be form;
L |= Diamond (A --> B) --> Box A --> Diamond B by MODAL_RULE;
|miz});;
let TAUT_4 = (Miz3_inline.theorem "@binding:Tutorial/all.ml:1266:4:TAUT_4:0" {miz|parameter L be (?195019->bool)#(?195019->?195019->bool)->bool;
parameter A B be form;
L |= Box (A --> B) --> Diamond A --> Diamond B by MODAL_RULE;
|miz});;
let TAUT_5 = (Miz3_inline.theorem "@binding:Tutorial/all.ml:1267:4:TAUT_5:0" {miz|parameter L be (?195032->bool)#(?195032->?195032->bool)->bool;
parameter A B be form;
L |= Box (A && B) --> Box A && Box B by MODAL_RULE;
|miz});;
let TAUT_6 = (Miz3_inline.theorem "@binding:Tutorial/all.ml:1268:4:TAUT_6:0" {miz|parameter L be (?195045->bool)#(?195045->?195045->bool)->bool;
parameter A B be form;
L |= Diamond (A || B) --> Diamond A || Diamond B by MODAL_RULE;
|miz});;

let HOLDS_FORALL_LEMMA = Miz3_inline.prove
 (`!W R P. (!A V. P(holds (W,R) V A)) <=> (!p:W->bool. P p)`,
  ("@binding:Tutorial/all.ml:1270:4:HOLDS_FORALL_LEMMA:0", {miz|!W R (P :(W->bool)->bool).
    (!A V. (P :(W->bool)->bool) (holds (W,R) V A)) =
    (!p. (P :(W->bool)->bool) p) [1]
proof
  let W be W->bool;
  let R be W->W->bool;
  let P be (W->bool)->bool;
  (!A V. P (holds (W,R) V A)) ==> (!p. P p) [2]
  proof
    assume !A V. P (holds (W,R) V A) [3];
    !p. P p [4]
    proof
      let p be W->bool;
      !a. P (holds (W,R) (\a. p) (Atom a)) ==> P p [5]
      proof
        let a be (char)list;
        P (\x. p x) ==> P p [6] from REWRITE_TAC [ETA_AX];
        P (\x. holds (W,R) (\a. p) (Atom a) x) ==> P p [7]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [holds]),6;
      qed
        by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [GSYM ETA_AX]),7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM
  ((o) MP_TAC
     (SPECL [parse_term "Atom a"; parse_term "\\a:string. (p:W->bool)"]))),3,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (GEN_TAC),3,4;
  (!p. P p) ==> (!A V. P (holds (W,R) V A)) [8] from SIMP_TAC [];
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,8;
|miz}));;

let MODAL_SCHEMA_TAC =
  REWRITE_TAC[holds_in; holds] THEN MP_TAC HOLDS_FORALL_LEMMA THEN
  REPEAT(MATCH_MP_TAC MONO_FORALL THEN GEN_TAC) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]);;

let MODAL_REFL = Miz3_inline.prove
 (`!W R. (!w:W. w IN W ==> R w w) <=> !A. holds_in (W,R) (Box A --> A)`,
  ("@binding:Tutorial/all.ml:1282:4:MODAL_REFL:0", {miz|!(W:W->bool) R. ((forall w. w IN W ==> R w w) <=>
(forall A. holds_in (W,R) (Box A --> A)))
proof
  now [sufficient]
    let W be W->bool;
    let R be W->W->bool;
    thus (forall w. w IN W ==> R w w) <=>
    (forall p w.
         w IN W ==> (forall w'. w' IN W /\ R w w' ==> p w') ==> p w) by MESON_TAC [];
  end;
qed by MODAL_SCHEMA_TAC, sufficient;
|miz}));;

let MODAL_TRANS = Miz3_inline.prove
 (`!W R. (!w w' w'':W. w IN W /\ w' IN W /\ w'' IN W /\
                       R w w' /\ R w' w'' ==> R w w'') <=>
         (!A. holds_in (W,R) (Box A --> Box(Box A)))`,
  ("@binding:Tutorial/all.ml:1286:4:MODAL_TRANS:0", {miz|!(W:W->bool) R. ((forall w w' w''.
     w IN W /\ w' IN W /\ w'' IN W /\ R w w' /\ R w' w'' ==> R w w'') <=>
(forall A. holds_in (W,R) (Box A --> Box Box A)))
proof
  now [sufficient]
    let W be W->bool;
    let R be W->W->bool;
    thus (forall w w' w''.
         w IN W /\ w' IN W /\ w'' IN W /\ R w w' /\ R w' w'' ==> R w w'') <=>
    (forall p w.
         w IN W
         ==> (forall w'. w' IN W /\ R w w' ==> p w')
         ==> (forall w'.
                  w' IN W /\ R w w'
                  ==> (forall w''. w'' IN W /\ R w' w'' ==> p w''))) by MESON_TAC [];
  end;
qed by MODAL_SCHEMA_TAC, sufficient;
|miz}));;

let MODAL_SERIAL = Miz3_inline.prove
 (`!W R. (!w:W. w IN W ==> ?w'. w' IN W /\ R w w') <=>
         (!A. holds_in (W,R) (Box A --> Diamond A))`,
  ("@binding:Tutorial/all.ml:1292:4:MODAL_SERIAL:0", {miz|!(W:W->bool) R. ((forall w. w IN W ==> (exists w'. w' IN W /\ R w w')) <=>
(forall A. holds_in (W,R) (Box A --> Diamond A)))
proof
  now [sufficient]
    let W be W->bool;
    let R be W->W->bool;
    thus (forall w. w IN W ==> (exists w'. w' IN W /\ R w w')) <=>
    (forall p w.
         w IN W
         ==> (forall w'. w' IN W /\ R w w' ==> p w')
         ==> (exists w'. w' IN W /\ R w w' /\ p w')) by MESON_TAC [];
  end;
qed by MODAL_SCHEMA_TAC, sufficient;
|miz}));;

let MODAL_SYM = Miz3_inline.prove
 (`!W R. (!w w':W. w IN W /\ w' IN W /\ R w w' ==> R w' w) <=>
         (!A. holds_in (W,R) (A --> Box(Diamond A)))`,
  ("@binding:Tutorial/all.ml:1297:4:MODAL_SYM:0", {miz|!(W:W->bool) R. ((forall w w'. w IN W /\ w' IN W /\ R w w' ==> R w' w) <=>
(forall A. holds_in (W,R) (A --> Box Diamond A)))
proof
  now [sufficient]
    let W be W->bool;
    let R be W->W->bool;
    thus (forall w w'. w IN W /\ w' IN W /\ R w w' ==> R w' w) <=>
    (forall p w.
         w IN W
         ==> p w
         ==> (forall w'.
                  w' IN W /\ R w w'
                  ==> (exists w''. w'' IN W /\ R w' w'' /\ p w'')))
    proof
      (forall w w'. w IN W /\ w' IN W /\ R w w' ==> R w' w)
      ==> (forall p w.
               w IN W
               ==> p w
               ==> (forall w'.
                        w' IN W /\ R w w'
                        ==> (exists w''. w'' IN W /\ R w' w'' /\ p w''))) [forward] by MESON_TAC [];
      now [backward]
        assume forall p w.
            w IN W
            ==> p w
            ==> (forall w'.
                     w' IN W /\ R w w'
                     ==> (exists w''. w'' IN W /\ R w' w'' /\ p w'')) [hyp];
        let w w' be W;
        assume w IN W /\ w' IN W /\ R w w' [hyp2];
        thus R w' w
        proof
          w IN W
          ==> (\v. v = w) w
          ==> (forall w''.
                   w'' IN W /\ R w w''
                   ==> (exists w'''. w''' IN W /\ R w'' w''' /\ (\v. v = w) w''')) [fact] by SPECL [`\v:W. v = w`; `w:W`], hyp;
          (w IN W
           ==> (\v. v = w) w
           ==> (forall w''.
                    w'' IN W /\ R w w''
                    ==> (exists w'''.
                             w''' IN W /\ R w'' w''' /\ (\v. v = w) w''')))
          ==> R w' w [sufficient2] by ASM_MESON_TAC [], hyp2;
        qed by MATCH_MP_TAC, sufficient2, fact;
      end;
    qed by EQ_TAC, forward, backward;
  end;
qed by MODAL_SCHEMA_TAC, sufficient;
|miz}));;

let MODAL_WFTRANS = Miz3_inline.prove
 (`!W R. (!x y z:W. x IN W /\ y IN W /\ z IN W /\ R x y /\ R y z ==> R x z) /\
         WF(\x y. x IN W /\ y IN W /\ R y x) <=>
         (!A. holds_in (W,R) (Box(Box A --> A) --> Box A))`,
  ("@binding:Tutorial/all.ml:1303:4:MODAL_WFTRANS:0", {miz|!W R.
    ((!(x :W) y z.
          (x :W) IN W /\ y IN W /\ z IN W /\ R (x :W) y /\ R y z
          ==> R (x :W) z) /\
     WF (\(x :W) y. (x :W) IN W /\ y IN W /\ R y (x :W))) =
    (!A. holds_in (W,R) (Box (Box A --> A) --> Box A)) [1]
proof
  !W R.
      ((!(x :W) y z.
            (x :W) IN W /\ y IN W /\ z IN W /\ R (x :W) y /\ R y z
            ==> R (x :W) z) /\
       WF (\(x :W) y. (x :W) IN W /\ y IN W /\ R y (x :W))) =
      (!p w.
           w IN W
           ==> (!w'.
                    w' IN W /\ R w w'
                    ==> (!w''. w'' IN W /\ R w' w'' ==> p w'')
                    ==> p w')
           ==> (!w'. w' IN W /\ R w w' ==> p w')) [2]
  proof
    let W be W->bool;
    let R be W->W->bool;
    (!P. (!x. (!y. y IN W /\ x IN W /\ R x y ==> P y) ==> P x) ==> (!x. P x))
    ==> (!x y z. x IN W /\ y IN W /\ z IN W /\ R x y /\ R y z ==> R x z)
    ==> (!p w.
    w IN W
    ==> (!w'.
            w' IN W /\ R w w'
            ==> (!w''. w'' IN W /\ R w' w'' ==> p w'')
            ==> p w')
    ==> (!w'. w' IN W /\ R w w' ==> p w')) [3]
    proof
      assume !P.
                 (!x. (!y. y IN W /\ x IN W /\ R x y ==> P y) ==> P x)
                 ==> (!x. P x) [4];
      assume !x y z.
                 x IN W /\ y IN W /\ z IN W /\ R x y /\ R y z ==> R x z [5];
      !w p.
          w IN W
          ==> (!w'.
                   w' IN W /\ R w w'
                   ==> (!w''. w'' IN W /\ R w' w'' ==> p w'')
                   ==> p w')
          ==> (!w'. w' IN W /\ R w w' ==> p w') [6]
      proof
        let w be W;
        let p be W->bool;
        (!w'.
             w' IN W /\ R w w'
             ==> (!w''. w'' IN W /\ R w' w'' ==> p w'')
             ==> p w')
        ==> w IN W
        ==> (!w'. w' IN W /\ R w w' ==> p w') [7]
        proof
          assume !w'.
                     w' IN W /\ R w w'
                     ==> (!w''. w'' IN W /\ R w' w'' ==> p w'')
                     ==> p w' [8];
          assume w IN W [9];
          !w'.
              (!y.
                   y IN W /\ w' IN W /\ R w' y
                   ==> y IN W /\ R w y
                   ==> p y)
              ==> w' IN W /\ R w w'
              ==> p w' [10]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),5,9,8;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),5,4,9,8,10;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT DISCH_TAC),5,4,7;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT GEN_TAC),5,4,6;
    (!x y z. x IN W /\ y IN W /\ z IN W /\ R x y /\ R y z ==> R x z) /\
    (!P. (!x. (!y. y IN W /\ x IN W /\ R x y ==> P y) ==> P x) ==> (!x. P x))
    ==> (!p w.
    w IN W
    ==> (!w'.
            w' IN W /\ R w w'
            ==> (!w''. w'' IN W /\ R w' w'' ==> p w'')
            ==> p w')
    ==> (!w'. w' IN W /\ R w w' ==> p w')) [11]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
    (!p w.
    w IN W
    ==> (!w'.
        w' IN W /\ R w w'
        ==> (!w''. w'' IN W /\ R w' w'' ==> p w'')
        ==> p w')
    ==> (!w'. w' IN W /\ R w w' ==> p w'))
    ==> (!x y z. x IN W /\ y IN W /\ z IN W /\ R x y /\ R y z ==> R x z) /\
    (!P. (!x. (!y. y IN W /\ x IN W /\ R x y ==> P y) ==> P x) ==> (!x. P x)) [12]
    proof
      assume !p w.
                 w IN W
                 ==> (!w'.
                          w' IN W /\ R w w'
                          ==> (!w''. w'' IN W /\ R w' w'' ==> p w'')
                          ==> p w')
                 ==> (!w'. w' IN W /\ R w w' ==> p w') [13];
      !w y z. w IN W /\ y IN W /\ z IN W /\ R w y /\ R y z ==> R w z [14]
      proof
        let w be W;
        (w IN W
         ==> (!w''.
                  w'' IN W /\ R w w''
                  ==> (!w'''.
                           w''' IN W /\ R w'' w'''
                           ==> (\v.
                                    v IN W /\
                                    R w v /\
                                    (!w''.
                                         w'' IN W /\ R v w''
                                         ==> R w w''))
                               w''')
                  ==> (\v.
                           v IN W /\
                           R w v /\
                           (!w''. w'' IN W /\ R v w'' ==> R w w''))
                      w'')
         ==> (!w''.
                  w'' IN W /\ R w w''
                  ==> (\v.
                           v IN W /\
                           R w v /\
                           (!w''. w'' IN W /\ R v w'' ==> R w w''))
                      w''))
        ==> (!y z.
                 w IN W /\ y IN W /\ z IN W /\ R w y /\ R y z ==> R w z) [15]
          from MIZ3_HOL_RAW (fun () -> (fun _ -> (ASM_MESON_TAC [])));
      qed by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPECL
        [parse_term
           "\\v:W. v IN W /\\ R w v /\\ !w''. w'' IN W /\\ R v w'' ==> R w w''";
        parse_term "w:W"]))),13,15;
      !x y z. x IN W /\ y IN W /\ z IN W /\ R x y /\ R y z ==> R x z [16]
        by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "w:W")),13,14;
      !P.
          (!x. (!y. y IN W /\ x IN W /\ R x y ==> P y) ==> P x)
          ==> (!x. P x) [17]
      proof
        let P be W->bool;
        (!x. (!y. y IN W /\ x IN W /\ R x y ==> P y) ==> P x)
        ==> (!x. P x) [18]
        proof
          assume !x. (!y. y IN W /\ x IN W /\ R x y ==> P y) ==> P x [19];
          !w.
              (w IN W
               ==> (!w'.
                        w' IN W /\ R w w'
                        ==> (!w''.
                                 w'' IN W /\ R w' w''
                                 ==> (\x. !w. x IN W /\ R w x ==> P x)
                                     w'')
                        ==> (\x. !w. x IN W /\ R w x ==> P x) w')
               ==> (!w'.
                        w' IN W /\ R w w'
                        ==> (\x. !w. x IN W /\ R w x ==> P x) w'))
              ==> P w [20]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [])),19;
          (!w.
               w IN W
               ==> (!w'.
                        w' IN W /\ R w w'
                        ==> (!w''.
                                 w'' IN W /\ R w' w''
                                 ==> (\x. !w. x IN W /\ R w x ==> P x)
                                     w'')
                        ==> (\x. !w. x IN W /\ R w x ==> P x) w')
               ==> (!w'.
                        w' IN W /\ R w w'
                        ==> (\x. !w. x IN W /\ R w x ==> P x) w'))
          ==> (!x. P x) [21]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_FORALL)),19,20;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (SPEC (parse_term "\\x:W. !w:W. x IN W /\\ R w x ==> P x")))),13,19,21;
      qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),13,18;
    qed by MIZ3_HOL_BRANCHES [""] 2 (REPEAT CONJ_TAC),13,16,17;
    ((!x y z. x IN W /\ y IN W /\ z IN W /\ R x y /\ R y z ==> R x z) /\
    (!P. (!x. (!y. y IN W /\ x IN W /\ R x y ==> P y) ==> P x) ==> (!x. P x))) =
    (!p w.
    w IN W
    ==> (!w'.
        w' IN W /\ R w w'
        ==> (!w''. w'' IN W /\ R w' w'' ==> p w'')
        ==> p w')
    ==> (!w'. w' IN W /\ R w w' ==> p w')) [22]
      by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),11,12;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [WF_IND]),22;
qed by MIZ3_HOL_BRANCHES [] 1 (MODAL_SCHEMA_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Need a fresh HOL session here: doing shallow embedding.                   *)
(* ------------------------------------------------------------------------- *)

parse_as_prefix "Not";;
parse_as_infix("&&",(16,"right"));;
parse_as_infix("||",(15,"right"));;
parse_as_infix("-->",(14,"right"));;
parse_as_infix("<->",(13,"right"));;

let false_def = define `False = \t:num. F`;;
let true_def = define `True = \t:num. T`;;
let not_def = define `Not p = \t:num. ~(p t)`;;
let and_def = define `p && q = \t:num. p t /\ q t`;;
let or_def = define `p || q = \t:num. p t \/ q t`;;
let imp_def = define `p --> q = \t:num. p t ==> q t`;;
let iff_def = define `p <-> q = \t:num. p t <=> q t`;;

let forever = define `forever p = \t:num. !t'. t <= t' ==> p t'`;;
let sometime = define `sometime p = \t:num. ?t'. t <= t' /\ p t'`;;

let next = define `next p = \t:num. p(t + 1)`;;

parse_as_infix("until",(17,"right"));;

let until = define
  `p until q =
    \t:num. ?t'. t <= t' /\ (!t''. t <= t'' /\ t'' < t' ==> p t'') /\ q t'`;;

(* ========================================================================= *)
(* HOL as a functional programming language                                  *)
(* ========================================================================= *)

type ite = False | True | Atomic of int | Ite of ite*ite*ite;;

let rec norm e =
  match e with
    Ite(False,y,z) -> norm z
  | Ite(True,y,z) -> norm y
  | Ite(Atomic i,y,z) -> Ite(Atomic i,norm y,norm z)
  | Ite(Ite(u,v,w),y,z) -> norm(Ite(u,Ite(v,y,z),Ite(w,y,z)))
  | _ -> e;;

let ite_INDUCT,ite_RECURSION = define_type
 "ite = False | True | Atomic num | Ite ite ite ite";;

let eth = (Miz3_inline.undisch_theorem "@binding:Tutorial/all.ml:1363:4:eth:0" {miz|(exists v.
     WF v /\
     (forall u v' w y z.
          true
          ==> (forall y'.
                   v y' (Ite u (Ite v' y z) (Ite w y z))
                   ==> v y' (Ite (Ite u v' w) y z))) /\
     (forall y z.
          true ==> (forall y'. v y' z ==> v y' (Ite False y z))) /\
     (forall y z. true ==> (forall y'. v y' y ==> v y' (Ite True y z))) /\
     (forall i y z. true ==> v z (Ite (Atomic i) y z)) /\
     (forall i y z. true ==> v y (Ite (Atomic i) y z)))
==> (exists norm.
         norm False = False /\
         norm True = True /\
         (forall i. norm (Atomic i) = Atomic i) /\
         (forall y z. norm (Ite False y z) = norm z) /\
         (forall y z. norm (Ite True y z) = norm y) /\
         (forall i y z.
              norm (Ite (Atomic i) y z) =
              Ite (Atomic i) (norm y) (norm z)) /\
         (forall u v w y z.
              norm (Ite (Ite u v w) y z) =
              norm (Ite u (Ite v y z) (Ite w y z)))) by DISCH_ALL
  (prove_general_recursive_function_exists
     `?norm. (norm False = False) /\
         (norm True = True) /\
         (!i. norm (Atomic i) = Atomic i) /\
         (!y z. norm (Ite False y z) = norm z) /\
         (!y z. norm (Ite True y z) = norm y) /\
         (!i y z. norm (Ite (Atomic i) y z) =
                    Ite (Atomic i) (norm y) (norm z)) /\
         (!u v w y z. norm (Ite (Ite u v w) y z) =
                        norm (Ite u (Ite v y z) (Ite w y z)))`);
|miz});;

let sizeof = define
 `(sizeof False = 1) /\
  (sizeof True = 1) /\
  (sizeof(Atomic i) = 1) /\
  (sizeof(Ite x y z) = sizeof x * (1 + sizeof y + sizeof z))`;;

let eth' =
  (Miz3_inline.theorem "@binding:Tutorial/all.ml:1380:4:eth':0" {miz|exists norm.
    norm False = False /\
    norm True = True /\
    (forall i. norm (Atomic i) = Atomic i) /\
    (forall y z. norm (Ite False y z) = norm z) /\
    (forall y z. norm (Ite True y z) = norm y) /\
    (forall i y z.
         norm (Ite (Atomic i) y z) = Ite (Atomic i) (norm y) (norm z)) /\
    (forall u v w y z.
         norm (Ite (Ite u v w) y z) =
         norm (Ite u (Ite v y z) (Ite w y z)))
proof
  exists v.
      WF v /\
      (forall u v' w y z.
           true
           ==> (forall y'.
                    v y' (Ite u (Ite v' y z) (Ite w y z))
                    ==> v y' (Ite (Ite u v' w) y z))) /\
      (forall y z. true ==> (forall y'. v y' z ==> v y' (Ite False y z))) /\
      (forall y z. true ==> (forall y'. v y' y ==> v y' (Ite True y z))) /\
      (forall i y z. true ==> v z (Ite (Atomic i) y z)) /\
      (forall i y z. true ==> v y (Ite (Atomic i) y z)) [fact]
  proof
    take MEASURE sizeof;
  qed by (REWRITE_TAC [WF_MEASURE; MEASURE_LE; MEASURE; sizeof] THEN ARITH_TAC);
qed by ACCEPT_TAC eth, fact;
|miz});;

let norm = new_specification ["norm"] eth';;

let SIZEOF_INDUCT = (Miz3_inline.theorem "@binding:Tutorial/all.ml:1389:4:SIZEOF_INDUCT:0" {miz|!P. ((forall x. (forall y. sizeof y < sizeof x ==> P y) ==> P x)
==> (forall x. P x)) by REWRITE_RULE [WF_IND; MEASURE] (ISPEC `sizeof` WF_MEASURE);
|miz});;

let SIZEOF_NZ = Miz3_inline.prove
 (`!e. ~(sizeof e = 0)`,
  ("@binding:Tutorial/all.ml:1391:4:SIZEOF_NZ:0", {miz|forall e. ~(sizeof e = 0)
proof
  ~(sizeof False = 0) /\
  ~(sizeof True = 0) /\
  (forall a. ~(sizeof (Atomic a) = 0)) /\
  (forall a0 a1 a2.
       ~(sizeof a0 = 0) /\ ~(sizeof a1 = 0) /\ ~(sizeof a2 = 0)
       ==> ~(sizeof (Ite a0 a1 a2) = 0)) [sufficient] by SIMP_TAC [sizeof; ADD_EQ_0; MULT_EQ_0; ARITH];
qed by MATCH_MP_TAC ite_INDUCT, sufficient;
|miz}));;

let ITE_INDUCT = Miz3_inline.prove
 (`!P. P False /\
       P True /\
       (!i. P(Atomic i)) /\
       (!y z. P z ==> P(Ite False y z)) /\
       (!y z. P y ==> P(Ite True y z)) /\
       (!i y z. P y /\ P z ==> P (Ite (Atomic i) y z)) /\
       (!u v w x y z. P(Ite u (Ite v y z) (Ite w y z))
                      ==> P(Ite (Ite u v w) y z))
       ==> !e. P e`,
  ("@binding:Tutorial/all.ml:1395:4:ITE_INDUCT:0", {miz|!P. (P False /\
P True /\
(forall i. P (Atomic i)) /\
(forall y z. P z ==> P (Ite False y z)) /\
(forall y z. P y ==> P (Ite True y z)) /\
(forall i y z. P y /\ P z ==> P (Ite (Atomic i) y z)) /\
(forall u v w (x :?143263) y z.
     P (Ite u (Ite v y z) (Ite w y z)) ==> P (Ite (Ite u v w) y z))
==> (forall e. P e))
proof
  let P be ite->bool;
  assume P False /\
  P True /\
  (forall i. P (Atomic i)) /\
  (forall y z. P z ==> P (Ite False y z)) /\
  (forall y z. P y ==> P (Ite True y z)) /\
  (forall i y z. P y /\ P z ==> P (Ite (Atomic i) y z)) /\
  (forall u v w (x :?143263) y z.
       P (Ite u (Ite v y z) (Ite w y z)) ==> P (Ite (Ite u v w) y z)) [hyp];
  P False [part] by MESON_TAC, hyp;
  P True [part2] by MESON_TAC, hyp;
  forall i. P (Atomic i) [part3] by MESON_TAC, hyp;
  forall y z. P z ==> P (Ite False y z) [part4] by MESON_TAC, hyp;
  forall y z. P y ==> P (Ite True y z) [part5] by MESON_TAC, hyp;
  forall i y z. P y /\ P z ==> P (Ite (Atomic i) y z) [part6] by MESON_TAC, hyp;
  forall u v w (x :?143263) y z.
      P (Ite u (Ite v y z) (Ite w y z)) ==> P (Ite (Ite u v w) y z) [part7] by MESON_TAC, hyp;
  now [branch]
    let a1 a2 be ite;
    assume (forall y. sizeof y < sizeof False ==> P y) ==> P False [hyp2];
    assume (forall y. sizeof y < sizeof a1 ==> P y) ==> P a1 [hyp3];
    assume (forall y. sizeof y < sizeof a2 ==> P y) ==> P a2 [hyp4];
    assume forall y. sizeof y < sizeof (Ite False a1 a2) ==> P y [hyp5];
    thus P a2
    proof
      sizeof a2 < sizeof (Ite False a1 a2) [sufficient6] by (REWRITE_TAC [sizeof] THEN TRY ARITH_TAC);
      sizeof a2 < sizeof (Ite False a1 a2) [sufficient5] by POP_ASSUM_LIST (K ALL_TAC), hyp2, hyp3, hyp4, sufficient6;
    qed by FIRST_X_ASSUM MATCH_MP_TAC, hyp2, hyp3, hyp4, hyp5, sufficient5;
  end;
  now [branch2]
    let a2 a1 be ite;
    assume (forall y. sizeof y < sizeof True ==> P y) ==> P True [hyp6];
    assume (forall y. sizeof y < sizeof a1 ==> P y) ==> P a1 [hyp7];
    assume (forall y. sizeof y < sizeof a2 ==> P y) ==> P a2 [hyp8];
    assume forall y. sizeof y < sizeof (Ite True a1 a2) ==> P y [hyp9];
    thus P a1
    proof
      sizeof a1 < sizeof (Ite True a1 a2) [sufficient8] by (REWRITE_TAC [sizeof] THEN TRY ARITH_TAC);
      sizeof a1 < sizeof (Ite True a1 a2) [sufficient7] by POP_ASSUM_LIST (K ALL_TAC), hyp6, hyp7, hyp8, sufficient8;
    qed by FIRST_X_ASSUM MATCH_MP_TAC, hyp6, hyp7, hyp8, hyp9, sufficient7;
  end;
  now [branch3]
    let a be num;
    let a1 a2 be ite;
    assume (forall y. sizeof y < sizeof (Atomic a) ==> P y) ==> P (Atomic a) [hyp10];
    assume (forall y. sizeof y < sizeof a1 ==> P y) ==> P a1 [hyp11];
    assume (forall y. sizeof y < sizeof a2 ==> P y) ==> P a2 [hyp12];
    assume forall y. sizeof y < sizeof (Ite (Atomic a) a1 a2) ==> P y [hyp13];
    thus P a1 /\ P a2
    proof
      thus P a1
      proof
        sizeof a1 < 1 * (1 + sizeof a1 + sizeof a2) [sufficient14] by TRY ARITH_TAC;
        sizeof a1 < sizeof (Ite (Atomic a) a1 a2) [sufficient13] by REWRITE_TAC [sizeof], sufficient14;
        sizeof a1 < sizeof (Ite (Atomic a) a1 a2) [sufficient12] by POP_ASSUM_LIST (K ALL_TAC), hyp10, hyp11, hyp12, sufficient13;
      qed by FIRST_X_ASSUM MATCH_MP_TAC, hyp10, hyp11, hyp12, hyp13, sufficient12;
      thus P a2
      proof
        sizeof a2 < 1 * (1 + sizeof a1 + sizeof a2) [sufficient11] by TRY ARITH_TAC;
        sizeof a2 < sizeof (Ite (Atomic a) a1 a2) [sufficient10] by REWRITE_TAC [sizeof], sufficient11;
        sizeof a2 < sizeof (Ite (Atomic a) a1 a2) [sufficient9] by POP_ASSUM_LIST (K ALL_TAC), hyp10, hyp11, hyp12, sufficient10;
      qed by FIRST_X_ASSUM MATCH_MP_TAC, hyp10, hyp11, hyp12, hyp13, sufficient9;
    end;
  end;
  now [branch4]
    let a0 a1 a2 a1' a2' be ite;
    assume forall a1 a2.
        ((forall y. sizeof y < sizeof a0 ==> P y) ==> P a0) /\
        ((forall y. sizeof y < sizeof a1 ==> P y) ==> P a1) /\
        ((forall y. sizeof y < sizeof a2 ==> P y) ==> P a2)
        ==> (forall y. sizeof y < sizeof (Ite a0 a1 a2) ==> P y)
        ==> P (Ite a0 a1 a2) [hyp14];
    assume forall a1' a2.
        ((forall y. sizeof y < sizeof a1 ==> P y) ==> P a1) /\
        ((forall y. sizeof y < sizeof a1' ==> P y) ==> P a1') /\
        ((forall y. sizeof y < sizeof a2 ==> P y) ==> P a2)
        ==> (forall y. sizeof y < sizeof (Ite a1 a1' a2) ==> P y)
        ==> P (Ite a1 a1' a2) [hyp15];
    assume forall a1 a2'.
        ((forall y. sizeof y < sizeof a2 ==> P y) ==> P a2) /\
        ((forall y. sizeof y < sizeof a1 ==> P y) ==> P a1) /\
        ((forall y. sizeof y < sizeof a2' ==> P y) ==> P a2')
        ==> (forall y. sizeof y < sizeof (Ite a2 a1 a2') ==> P y)
        ==> P (Ite a2 a1 a2') [hyp16];
    assume (forall y. sizeof y < sizeof (Ite a0 a1 a2) ==> P y)
    ==> P (Ite a0 a1 a2) [hyp17];
    assume (forall y. sizeof y < sizeof a1' ==> P y) ==> P a1' [hyp18];
    assume (forall y. sizeof y < sizeof a2' ==> P y) ==> P a2' [hyp19];
    assume forall y. sizeof y < sizeof (Ite (Ite a0 a1 a2) a1' a2') ==> P y [hyp20];
    thus P (Ite a0 (Ite a1 a1' a2') (Ite a2 a1' a2'))
    proof
      ~(sizeof a0 * sizeof a1' = 0) /\ ~(sizeof a0 * sizeof a2' = 0) [sufficient21] by REWRITE_TAC [MULT_EQ_0; SIZEOF_NZ];
      sizeof a0 * sizeof a2 <
      (sizeof a0 * sizeof a1' + sizeof a0 * sizeof a2) +
      sizeof a0 * sizeof a2' [sufficient20] by MATCH_MP_TAC
        (ARITH_RULE `~(b = 0) /\ ~(c = 0) ==> a < (b + a) + c`), sufficient21;
      sizeof a0 * sizeof a2 +
      sizeof a0 * sizeof a1 * sizeof a1' +
      sizeof a0 * sizeof a1 * sizeof a2' +
      sizeof a0 * sizeof a1' * sizeof a2 +
      sizeof a0 * sizeof a2 * sizeof a2' +
      sizeof a0 <
      sizeof a0 * sizeof a1' +
      sizeof a0 * sizeof a2 +
      sizeof a0 * sizeof a2' +
      sizeof a0 * sizeof a1 * sizeof a1' +
      sizeof a0 * sizeof a1 * sizeof a2' +
      sizeof a0 * sizeof a1' * sizeof a2 +
      sizeof a0 * sizeof a2 * sizeof a2' +
      sizeof a0 [sufficient19] by REWRITE_TAC [ADD_ASSOC; LT_ADD_RCANCEL], sufficient20;
      sizeof a0 +
      (sizeof a0 * sizeof a1 +
       sizeof a0 * sizeof a1 * sizeof a1' +
       sizeof a0 * sizeof a1 * sizeof a2') +
      sizeof a0 * sizeof a2 +
      sizeof a0 * sizeof a2 * sizeof a1' +
      sizeof a0 * sizeof a2 * sizeof a2' <
      (sizeof a0 + sizeof a0 * sizeof a1 + sizeof a0 * sizeof a2) +
      (sizeof a0 * sizeof a1' +
       (sizeof a0 * sizeof a1) * sizeof a1' +
       (sizeof a0 * sizeof a2) * sizeof a1') +
      sizeof a0 * sizeof a2' +
      (sizeof a0 * sizeof a1) * sizeof a2' +
      (sizeof a0 * sizeof a2) * sizeof a2' [sufficient18] by REWRITE_TAC [MULT_AC; ADD_AC; LT_ADD_LCANCEL], sufficient19;
      sizeof a0 *
      (1 +
       sizeof a1 * (1 + sizeof a1' + sizeof a2') +
       sizeof a2 * (1 + sizeof a1' + sizeof a2')) <
      (sizeof a0 * (1 + sizeof a1 + sizeof a2)) *
      (1 + sizeof a1' + sizeof a2') [sufficient17] by REWRITE_TAC [LEFT_ADD_DISTRIB; RIGHT_ADD_DISTRIB; MULT_CLAUSES], sufficient18;
      sizeof (Ite a0 (Ite a1 a1' a2') (Ite a2 a1' a2')) <
      sizeof (Ite (Ite a0 a1 a2) a1' a2') [sufficient16] by REWRITE_TAC [sizeof], sufficient17;
      sizeof (Ite a0 (Ite a1 a1' a2') (Ite a2 a1' a2')) <
      sizeof (Ite (Ite a0 a1 a2) a1' a2') [sufficient15] by POP_ASSUM_LIST (K ALL_TAC), hyp14, hyp15, hyp16, hyp17, hyp18, hyp19, sufficient16;
    qed by FIRST_X_ASSUM MATCH_MP_TAC, hyp14, hyp15, hyp16, hyp17, hyp18, hyp19, hyp20, sufficient15;
  end;
  (forall a1 a2.
       ((forall y. sizeof y < sizeof False ==> P y) ==> P False) /\
       ((forall y. sizeof y < sizeof a1 ==> P y) ==> P a1) /\
       ((forall y. sizeof y < sizeof a2 ==> P y) ==> P a2)
       ==> (forall y. sizeof y < sizeof (Ite False a1 a2) ==> P y)
       ==> P (Ite False a1 a2)) /\
  (forall a1 a2.
       ((forall y. sizeof y < sizeof True ==> P y) ==> P True) /\
       ((forall y. sizeof y < sizeof a1 ==> P y) ==> P a1) /\
       ((forall y. sizeof y < sizeof a2 ==> P y) ==> P a2)
       ==> (forall y. sizeof y < sizeof (Ite True a1 a2) ==> P y)
       ==> P (Ite True a1 a2)) /\
  (forall a a1 a2.
       ((forall y. sizeof y < sizeof (Atomic a) ==> P y)
        ==> P (Atomic a)) /\
       ((forall y. sizeof y < sizeof a1 ==> P y) ==> P a1) /\
       ((forall y. sizeof y < sizeof a2 ==> P y) ==> P a2)
       ==> (forall y. sizeof y < sizeof (Ite (Atomic a) a1 a2) ==> P y)
       ==> P (Ite (Atomic a) a1 a2)) /\
  (forall a0 a1 a2.
       (forall a1 a2.
            ((forall y. sizeof y < sizeof a0 ==> P y) ==> P a0) /\
            ((forall y. sizeof y < sizeof a1 ==> P y) ==> P a1) /\
            ((forall y. sizeof y < sizeof a2 ==> P y) ==> P a2)
            ==> (forall y. sizeof y < sizeof (Ite a0 a1 a2) ==> P y)
            ==> P (Ite a0 a1 a2)) /\
       (forall a1' a2.
            ((forall y. sizeof y < sizeof a1 ==> P y) ==> P a1) /\
            ((forall y. sizeof y < sizeof a1' ==> P y) ==> P a1') /\
            ((forall y. sizeof y < sizeof a2 ==> P y) ==> P a2)
            ==> (forall y. sizeof y < sizeof (Ite a1 a1' a2) ==> P y)
            ==> P (Ite a1 a1' a2)) /\
       (forall a1 a2'.
            ((forall y. sizeof y < sizeof a2 ==> P y) ==> P a2) /\
            ((forall y. sizeof y < sizeof a1 ==> P y) ==> P a1) /\
            ((forall y. sizeof y < sizeof a2' ==> P y) ==> P a2')
            ==> (forall y. sizeof y < sizeof (Ite a2 a1 a2') ==> P y)
            ==> P (Ite a2 a1 a2'))
       ==> (forall a1' a2'.
                ((forall y. sizeof y < sizeof (Ite a0 a1 a2) ==> P y)
                 ==> P (Ite a0 a1 a2)) /\
                ((forall y. sizeof y < sizeof a1' ==> P y) ==> P a1') /\
                ((forall y. sizeof y < sizeof a2' ==> P y) ==> P a2')
                ==> (forall y.
                         sizeof y < sizeof (Ite (Ite a0 a1 a2) a1' a2')
                         ==> P y)
                ==> P (Ite (Ite a0 a1 a2) a1' a2'))) [sufficient4] by POP_ASSUM_LIST
    (fun ths -> then_ (REPEAT STRIP_TAC) (FIRST (mapfilter MATCH_MP_TAC ths))), part, part2, part3, part4, part5, part6, part7, branch, branch2, branch3, branch4;
  forall a0 a1 a2.
      ((forall y. sizeof y < sizeof a0 ==> P y) ==> P a0) /\
      ((forall y. sizeof y < sizeof a1 ==> P y) ==> P a1) /\
      ((forall y. sizeof y < sizeof a2 ==> P y) ==> P a2)
      ==> (forall y. sizeof y < sizeof (Ite a0 a1 a2) ==> P y)
      ==> P (Ite a0 a1 a2) [sufficient3] by MATCH_MP_TAC ite_INDUCT, sufficient4;
  ((forall y. sizeof y < sizeof False ==> P y) ==> P False) /\
  ((forall y. sizeof y < sizeof True ==> P y) ==> P True) /\
  (forall a.
       (forall y. sizeof y < sizeof (Atomic a) ==> P y) ==> P (Atomic a)) /\
  (forall a0 a1 a2.
       ((forall y. sizeof y < sizeof a0 ==> P y) ==> P a0) /\
       ((forall y. sizeof y < sizeof a1 ==> P y) ==> P a1) /\
       ((forall y. sizeof y < sizeof a2 ==> P y) ==> P a2)
       ==> (forall y. sizeof y < sizeof (Ite a0 a1 a2) ==> P y)
       ==> P (Ite a0 a1 a2)) [sufficient2] by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, part6, part7, sufficient3;
  forall e. (forall y. sizeof y < sizeof e ==> P y) ==> P e [sufficient] by MATCH_MP_TAC ite_INDUCT, sufficient2;
qed by MATCH_MP_TAC SIZEOF_INDUCT, sufficient;
|miz}));;

let normalized = define
 `(normalized False <=> T) /\
  (normalized True <=> T) /\
  (normalized(Atomic a) <=> T) /\
  (normalized(Ite False x y) <=> F) /\
  (normalized(Ite True x y) <=> F) /\
  (normalized(Ite (Atomic a) x y) <=> normalized x /\ normalized y) /\
  (normalized(Ite (Ite u v w) x y) <=> F)`;;

let NORMALIZED_NORM = Miz3_inline.prove
 (`!e. normalized(norm e)`,
  ("@binding:Tutorial/all.ml:1427:4:NORMALIZED_NORM:0", {miz|forall e. normalized (norm e)
proof
  normalized (norm False) /\
  normalized (norm True) /\
  (forall i. normalized (norm (Atomic i))) /\
  (forall y z. normalized (norm z) ==> normalized (norm (Ite False y z))) /\
  (forall y z. normalized (norm y) ==> normalized (norm (Ite True y z))) /\
  (forall i y z.
       normalized (norm y) /\ normalized (norm z)
       ==> normalized (norm (Ite (Atomic i) y z))) /\
  (forall u v w (x:?143263) y z.
       normalized (norm (Ite u (Ite v y z) (Ite w y z)))
       ==> normalized (norm (Ite (Ite u v w) y z))) [sufficient] by REWRITE_TAC [norm; normalized];
qed by MATCH_MP_TAC ITE_INDUCT, sufficient;
|miz}));;

let NORMALIZED_INDUCT = Miz3_inline.prove
 (`P False /\
   P True /\
   (!i. P (Atomic i)) /\
   (!i x y. P x /\ P y ==> P (Ite (Atomic i) x y))
   ==> !e. normalized e ==> P e`,
  ("@binding:Tutorial/all.ml:1431:4:NORMALIZED_INDUCT:0", {miz|parameter P be ite->bool;
P False /\
P True /\
(forall i. P (Atomic i)) /\
(forall i x y. P x /\ P y ==> P (Ite (Atomic i) x y))
==> (forall e. normalized e ==> P e)
proof
  assume P False /\
  P True /\
  (forall i. P (Atomic i)) /\
  (forall i x y. P x /\ P y ==> P (Ite (Atomic i) x y)) [hyp];
  (forall a1 a2.
       (normalized False ==> P False) /\
       (normalized a1 ==> P a1) /\
       (normalized a2 ==> P a2)
       ==> normalized (Ite False a1 a2)
       ==> P (Ite False a1 a2)) /\
  (forall a1 a2.
       (normalized True ==> P True) /\
       (normalized a1 ==> P a1) /\
       (normalized a2 ==> P a2)
       ==> normalized (Ite True a1 a2)
       ==> P (Ite True a1 a2)) /\
  (forall a a1 a2.
       (normalized (Atomic a) ==> P (Atomic a)) /\
       (normalized a1 ==> P a1) /\
       (normalized a2 ==> P a2)
       ==> normalized (Ite (Atomic a) a1 a2)
       ==> P (Ite (Atomic a) a1 a2)) /\
  (forall a0 a1 a2.
       (forall a1 a2.
            (normalized a0 ==> P a0) /\
            (normalized a1 ==> P a1) /\
            (normalized a2 ==> P a2)
            ==> normalized (Ite a0 a1 a2)
            ==> P (Ite a0 a1 a2)) /\
       (forall a1' a2.
            (normalized a1 ==> P a1) /\
            (normalized a1' ==> P a1') /\
            (normalized a2 ==> P a2)
            ==> normalized (Ite a1 a1' a2)
            ==> P (Ite a1 a1' a2)) /\
       (forall a1 a2'.
            (normalized a2 ==> P a2) /\
            (normalized a1 ==> P a1) /\
            (normalized a2' ==> P a2')
            ==> normalized (Ite a2 a1 a2')
            ==> P (Ite a2 a1 a2'))
       ==> (forall a1' a2'.
                (normalized (Ite a0 a1 a2) ==> P (Ite a0 a1 a2)) /\
                (normalized a1' ==> P a1') /\
                (normalized a2' ==> P a2')
                ==> normalized (Ite (Ite a0 a1 a2) a1' a2')
                ==> P (Ite (Ite a0 a1 a2) a1' a2'))) [sufficient3] by ASM_MESON_TAC [normalized], hyp;
  forall a0 a1 a2.
      (normalized a0 ==> P a0) /\
      (normalized a1 ==> P a1) /\
      (normalized a2 ==> P a2)
      ==> normalized (Ite a0 a1 a2)
      ==> P (Ite a0 a1 a2) [sufficient2] by MATCH_MP_TAC ite_INDUCT, sufficient3;
  (normalized False ==> P False) /\
  (normalized True ==> P True) /\
  (forall a. normalized (Atomic a) ==> P (Atomic a)) /\
  (forall a0 a1 a2.
       (normalized a0 ==> P a0) /\
       (normalized a1 ==> P a1) /\
       (normalized a2 ==> P a2)
       ==> normalized (Ite a0 a1 a2)
       ==> P (Ite a0 a1 a2)) [sufficient] by ASM_REWRITE_TAC [normalized], hyp, sufficient2;
qed by MATCH_MP_TAC ite_INDUCT, sufficient;
|miz}));;

let holds = define
 `(holds v False <=> F) /\
  (holds v True <=> T) /\
  (holds v (Atomic i) <=> v(i)) /\
  (holds v (Ite b x y) <=> if holds v b then holds v x else holds v y)`;;

let HOLDS_NORM = Miz3_inline.prove
 (`!e v. holds v (norm e) <=> holds v e`,
  ("@binding:Tutorial/all.ml:1446:4:HOLDS_NORM:0", {miz|forall e v. holds v (norm e) <=> holds v e
proof
  now [sufficient3]
    let u v w y z be ite;
    let v' be num->bool;
    assume forall v'.
        holds v' (norm (Ite u (Ite v y z) (Ite w y z))) <=>
        (if holds v' u
         then if holds v' v then holds v' y else holds v' z
         else if holds v' w then holds v' y else holds v' z) [hyp];
    thus (if holds v' u
     then if holds v' v then holds v' y else holds v' z
     else if holds v' w then holds v' y else holds v' z) <=>
    (if if holds v' u then holds v' v else holds v' w
     then holds v' y
     else holds v' z) by CONV_TAC TAUT, hyp;
  end;
  forall u v w y z.
      (forall v'.
           holds v' (norm (Ite u (Ite v y z) (Ite w y z))) <=>
           (if holds v' u
            then if holds v' v then holds v' y else holds v' z
            else if holds v' w then holds v' y else holds v' z))
      ==> (forall v'.
               (if holds v' u
                then if holds v' v then holds v' y else holds v' z
                else if holds v' w then holds v' y else holds v' z) <=>
               (if if holds v' u then holds v' v else holds v' w
                then holds v' y
                else holds v' z)) [sufficient2] by REPEAT STRIP_TAC, sufficient3;
  (forall v. holds v (norm False) <=> holds v False) /\
  (forall v. holds v (norm True) <=> holds v True) /\
  (forall i v. holds v (norm (Atomic i)) <=> holds v (Atomic i)) /\
  (forall y z.
       (forall v. holds v (norm z) <=> holds v z)
       ==> (forall v.
                holds v (norm (Ite False y z)) <=>
                holds v (Ite False y z))) /\
  (forall y z.
       (forall v. holds v (norm y) <=> holds v y)
       ==> (forall v.
                holds v (norm (Ite True y z)) <=> holds v (Ite True y z))) /\
  (forall i y z.
       (forall v. holds v (norm y) <=> holds v y) /\
       (forall v. holds v (norm z) <=> holds v z)
       ==> (forall v.
                holds v (norm (Ite (Atomic i) y z)) <=>
                holds v (Ite (Atomic i) y z))) /\
  (forall u v w (x:?143263) y z.
       (forall v'.
            holds v' (norm (Ite u (Ite v y z) (Ite w y z))) <=>
            holds v' (Ite u (Ite v y z) (Ite w y z)))
       ==> (forall v'.
                holds v' (norm (Ite (Ite u v w) y z)) <=>
                holds v' (Ite (Ite u v w) y z))) [sufficient] by SIMP_TAC [holds; norm], sufficient2;
qed by MATCH_MP_TAC ITE_INDUCT, sufficient;
|miz}));;

let taut = define
 `(taut (t,f) False <=> F) /\
  (taut (t,f) True <=> T) /\
  (taut (t,f) (Atomic i) <=> MEM i t) /\
  (taut (t,f) (Ite (Atomic i) x y) <=>
      if MEM i t then taut (t,f) x
      else if MEM i f then taut (t,f) y
      else taut (CONS i t,f) x /\ taut (t,CONS i f) y)`;;

let tautology = define `tautology e = taut([],[]) (norm e)`;;

let NORMALIZED_TAUT = Miz3_inline.prove
 (`!e. normalized e
       ==> !f t. (!a. ~(MEM a t /\ MEM a f))
                 ==> (taut (t,f) e <=>
                      !v. (!a. MEM a t ==> v(a)) /\ (!a. MEM a f ==> ~v(a))
                          ==> holds v e)`,
  ("@binding:Tutorial/all.ml:1462:4:NORMALIZED_TAUT:0", {miz|!e. (normalized e
==> (forall f t.
         (forall a. ~(MEM a t /\ MEM a f))
         ==> (taut (t,f) e <=>
              (forall v.
                   (forall a. MEM a t ==> v a) /\
                   (forall a. MEM a f ==> ~v a)
                   ==> holds v e))))
proof
  forall f t.
      (forall a.
           ~((MEM :num->(num)list->bool) a t /\
             (MEM :num->(num)list->bool) a f))
      ==> (exists v.
               (forall a. (MEM :num->(num)list->bool) a t ==> v a) /\
               (forall a. (MEM :num->(num)list->bool) a f ==> ~v a)) [branch]
  proof
    let f t be (num)list;
    assume forall a. ~(MEM a t /\ MEM a f) [hyp];
    take \a. MEM a t;
  qed by ASM_MESON_TAC [], hyp;
  forall i f t.
      (forall a.
           ~((MEM :num->(num)list->bool) a t /\
             (MEM :num->(num)list->bool) a f))
      ==> ((MEM :num->(num)list->bool) i t <=>
           (forall v.
                (forall a. (MEM :num->(num)list->bool) a t ==> v a) /\
                (forall a. (MEM :num->(num)list->bool) a f ==> ~v a)
                ==> v i)) [branch2]
  proof
    let i be num;
    let f t be (num)list;
    assume forall a. ~(MEM a t /\ MEM a f) [hyp2];
    MEM i t
    ==> (forall v.
             (forall a. MEM a t ==> v a) /\ (forall a. MEM a f ==> ~v a)
             ==> v i) [forward] by ASM_MESON_TAC [], hyp2;
    (forall v.
         (forall a. MEM a t ==> v a) /\ (forall a. MEM a f ==> ~v a)
         ==> v i)
    ==> MEM i t [backward]
    proof
      (forall a. MEM a t ==> MEM a t) /\ (forall a. MEM a f ==> ~MEM a t) [sufficient4] by ASM_MESON_TAC [], hyp2;
    qed by DISCH_THEN MATCH_MP_TAC, hyp2, sufficient4;
  qed by EQ_TAC, forward, backward;
  forall i x y.
      (forall f t.
           (forall a. ~(MEM a t /\ MEM a f))
           ==> (taut (t,f) x <=>
                (forall v.
                     (forall a. MEM a t ==> v a) /\
                     (forall a. MEM a f ==> ~v a)
                     ==> holds v x))) /\
      (forall f t.
           (forall a. ~(MEM a t /\ MEM a f))
           ==> (taut (t,f) y <=>
                (forall v.
                     (forall a. MEM a t ==> v a) /\
                     (forall a. MEM a f ==> ~v a)
                     ==> holds v y)))
      ==> (forall f t.
               (forall a. ~(MEM a t /\ MEM a f))
               ==> ((if MEM i t
                     then taut (t,f) x
                     else if MEM i f
                          then taut (t,f) y
                          else taut (CONS i t,f) x /\ taut (t,CONS i f) y) <=>
                    (forall v.
                         (forall a. MEM a t ==> v a) /\
                         (forall a. MEM a f ==> ~v a)
                         ==> (if v i then holds v x else holds v y)))) [branch3]
  proof
    let i be num;
    let x y be ite;
    assume (forall f t.
         (forall a. ~(MEM a t /\ MEM a f))
         ==> (taut (t,f) x <=>
              (forall v.
                   (forall a. MEM a t ==> v a) /\
                   (forall a. MEM a f ==> ~v a)
                   ==> holds v x))) /\
    (forall f t.
         (forall a. ~(MEM a t /\ MEM a f))
         ==> (taut (t,f) y <=>
              (forall v.
                   (forall a. MEM a t ==> v a) /\
                   (forall a. MEM a f ==> ~v a)
                   ==> holds v y))) [hyp3];
    let f t be (num)list;
    assume forall a. ~(MEM a t /\ MEM a f) [hyp4];
    now [sufficient5]
      assume ~MEM i t [hyp5];
      assume ~MEM i f [hyp6];
      thus taut (CONS i t,f) x /\ taut (t,CONS i f) y <=>
      (forall v.
           (forall a. MEM a t ==> v a) /\ (forall a. MEM a f ==> ~v a)
           ==> (if v i then holds v x else holds v y))
      proof
        now [sufficient9]
          let v be num->bool;
          thus ((forall a. (a = i \/ MEM a t ==> v a) /\ (MEM a f ==> ~v a))
           ==> holds v x) /\
          ((forall a. (MEM a t ==> v a) /\ (a = i \/ MEM a f ==> ~v a))
           ==> holds v y) <=>
          (forall a. (MEM a t ==> v a) /\ (MEM a f ==> ~v a))
          ==> (if v i then holds v x else holds v y) by MESON_TAC [], hyp3, hyp4, hyp5, hyp6;
        end;
        (\v.
             ((forall a. (a = i \/ MEM a t ==> v a) /\ (MEM a f ==> ~v a))
              ==> holds v x) /\
             ((forall a. (MEM a t ==> v a) /\ (a = i \/ MEM a f ==> ~v a))
              ==> holds v y)) =
        (\v.
             (forall a. (MEM a t ==> v a) /\ (MEM a f ==> ~v a))
             ==> (if v i then holds v x else holds v y)) [sufficient8] by ABS_TAC, hyp3, hyp4, hyp5, hyp6, sufficient9;
        (forall v.
             ((forall a. (a = i \/ MEM a t ==> v a) /\ (MEM a f ==> ~v a))
              ==> holds v x) /\
             ((forall a. (MEM a t ==> v a) /\ (a = i \/ MEM a f ==> ~v a))
              ==> holds v y)) <=>
        (forall v.
             (forall a. (MEM a t ==> v a) /\ (MEM a f ==> ~v a))
             ==> (if v i then holds v x else holds v y)) [sufficient7] by AP_TERM_TAC, sufficient8;
        (forall v.
             (forall a. a = i \/ MEM a t ==> v a) /\
             (forall a. MEM a f ==> ~v a)
             ==> holds v x) /\
        (forall v.
             (forall a. MEM a t ==> v a) /\
             (forall a. a = i \/ MEM a f ==> ~v a)
             ==> holds v y) <=>
        (forall v.
             (forall a. MEM a t ==> v a) /\ (forall a. MEM a f ==> ~v a)
             ==> (if v i then holds v x else holds v y)) [sufficient6] by ASM_REWRITE_TAC [AND_FORALL_THM], hyp3, hyp4, hyp5, hyp6, sufficient7;
      qed by ASM_SIMP_TAC
        [MEM;
        RIGHT_OR_DISTRIB;
        LEFT_OR_DISTRIB;
        MESON [] `(!a. ~(MEM a t /\ a = i)) <=> ~(MEM i t)`;
        MESON [] `(!a. ~(a = i /\ MEM a f)) <=> ~(MEM i f)`], hyp3, hyp4, hyp5, hyp6, sufficient6;
    end;
  qed by REPEAT (then_ COND_CASES_TAC (ASM_SIMP_TAC [])), hyp3, hyp4, sufficient5;
  (forall f t.
       (forall a.
            ~((MEM :num->(num)list->bool) a t /\
              (MEM :num->(num)list->bool) a f))
       ==> (exists v.
                (forall a. (MEM :num->(num)list->bool) a t ==> v a) /\
                (forall a. (MEM :num->(num)list->bool) a f ==> ~v a))) /\
  (forall i f t.
       (forall a.
            ~((MEM :num->(num)list->bool) a t /\
              (MEM :num->(num)list->bool) a f))
       ==> ((MEM :num->(num)list->bool) i t <=>
            (forall v.
                 (forall a. (MEM :num->(num)list->bool) a t ==> v a) /\
                 (forall a. (MEM :num->(num)list->bool) a f ==> ~v a)
                 ==> v i))) /\
  (forall i x y.
       (forall f t.
            (forall a.
                 ~((MEM :num->(num)list->bool) a t /\
                   (MEM :num->(num)list->bool) a f))
            ==> (taut (t,f) x <=>
                 (forall v.
                      (forall a. (MEM :num->(num)list->bool) a t ==> v a) /\
                      (forall a.
                           (MEM :num->(num)list->bool) a f ==> ~v a)
                      ==> holds v x))) /\
       (forall f t.
            (forall a.
                 ~((MEM :num->(num)list->bool) a t /\
                   (MEM :num->(num)list->bool) a f))
            ==> (taut (t,f) y <=>
                 (forall v.
                      (forall a. (MEM :num->(num)list->bool) a t ==> v a) /\
                      (forall a.
                           (MEM :num->(num)list->bool) a f ==> ~v a)
                      ==> holds v y)))
       ==> (forall f t.
                (forall a.
                     ~((MEM :num->(num)list->bool) a t /\
                       (MEM :num->(num)list->bool) a f))
                ==> ((if (MEM :num->(num)list->bool) i t
                      then taut (t,f) x
                      else if (MEM :num->(num)list->bool) i f
                           then taut (t,f) y
                           else taut (CONS i t,f) x /\
                                taut (t,CONS i f) y) <=>
                     (forall v.
                          (forall a.
                               (MEM :num->(num)list->bool) a t ==> v a) /\
                          (forall a.
                               (MEM :num->(num)list->bool) a f ==> ~v a)
                          ==> (if v i then holds v x else holds v y))))) [sufficient3] by REPEAT CONJ_TAC, branch, branch2, branch3;
  (forall f t.
       (forall a.
            ~((MEM :num->(num)list->bool) a t /\
              (MEM :num->(num)list->bool) a f))
       ==> ~(forall v.
                 ~((forall a. (MEM :num->(num)list->bool) a t ==> v a) /\
                   (forall a. (MEM :num->(num)list->bool) a f ==> ~v a)))) /\
  (forall i f t.
       (forall a.
            ~((MEM :num->(num)list->bool) a t /\
              (MEM :num->(num)list->bool) a f))
       ==> ((MEM :num->(num)list->bool) i t <=>
            (forall v.
                 (forall a. (MEM :num->(num)list->bool) a t ==> v a) /\
                 (forall a. (MEM :num->(num)list->bool) a f ==> ~v a)
                 ==> v i))) /\
  (forall i x y.
       (forall f t.
            (forall a.
                 ~((MEM :num->(num)list->bool) a t /\
                   (MEM :num->(num)list->bool) a f))
            ==> (taut (t,f) x <=>
                 (forall v.
                      (forall a. (MEM :num->(num)list->bool) a t ==> v a) /\
                      (forall a.
                           (MEM :num->(num)list->bool) a f ==> ~v a)
                      ==> holds v x))) /\
       (forall f t.
            (forall a.
                 ~((MEM :num->(num)list->bool) a t /\
                   (MEM :num->(num)list->bool) a f))
            ==> (taut (t,f) y <=>
                 (forall v.
                      (forall a. (MEM :num->(num)list->bool) a t ==> v a) /\
                      (forall a.
                           (MEM :num->(num)list->bool) a f ==> ~v a)
                      ==> holds v y)))
       ==> (forall f t.
                (forall a.
                     ~((MEM :num->(num)list->bool) a t /\
                       (MEM :num->(num)list->bool) a f))
                ==> ((if (MEM :num->(num)list->bool) i t
                      then taut (t,f) x
                      else if (MEM :num->(num)list->bool) i f
                           then taut (t,f) y
                           else taut (CONS i t,f) x /\
                                taut (t,CONS i f) y) <=>
                     (forall v.
                          (forall a.
                               (MEM :num->(num)list->bool) a t ==> v a) /\
                          (forall a.
                               (MEM :num->(num)list->bool) a f ==> ~v a)
                          ==> (if v i then holds v x else holds v y))))) [sufficient2] by REWRITE_TAC [NOT_FORALL_THM], sufficient3;
  (forall f t.
       (forall a. ~(MEM a t /\ MEM a f))
       ==> (taut (t,f) False <=>
            (forall v.
                 (forall a. MEM a t ==> v a) /\
                 (forall a. MEM a f ==> ~v a)
                 ==> holds v False))) /\
  (forall f t.
       (forall a. ~(MEM a t /\ MEM a f))
       ==> (taut (t,f) True <=>
            (forall v.
                 (forall a. MEM a t ==> v a) /\
                 (forall a. MEM a f ==> ~v a)
                 ==> holds v True))) /\
  (forall i f t.
       (forall a. ~(MEM a t /\ MEM a f))
       ==> (taut (t,f) (Atomic i) <=>
            (forall v.
                 (forall a. MEM a t ==> v a) /\
                 (forall a. MEM a f ==> ~v a)
                 ==> holds v (Atomic i)))) /\
  (forall i x y.
       (forall f t.
            (forall a. ~(MEM a t /\ MEM a f))
            ==> (taut (t,f) x <=>
                 (forall v.
                      (forall a. MEM a t ==> v a) /\
                      (forall a. MEM a f ==> ~v a)
                      ==> holds v x))) /\
       (forall f t.
            (forall a. ~(MEM a t /\ MEM a f))
            ==> (taut (t,f) y <=>
                 (forall v.
                      (forall a. MEM a t ==> v a) /\
                      (forall a. MEM a f ==> ~v a)
                      ==> holds v y)))
       ==> (forall f t.
                (forall a. ~(MEM a t /\ MEM a f))
                ==> (taut (t,f) (Ite (Atomic i) x y) <=>
                     (forall v.
                          (forall a. MEM a t ==> v a) /\
                          (forall a. MEM a f ==> ~v a)
                          ==> holds v (Ite (Atomic i) x y))))) [sufficient] by REWRITE_TAC [holds; taut], sufficient2;
qed by MATCH_MP_TAC NORMALIZED_INDUCT, sufficient;
|miz}));;

let TAUTOLOGY = Miz3_inline.prove
 (`!e. tautology e <=> !v. holds v e`,
  ("@binding:Tutorial/all.ml:1480:4:TAUTOLOGY:0", {miz|forall e. tautology e <=> (forall v. holds v e) by MESON_TAC [tautology; HOLDS_NORM; NORMALIZED_TAUT; MEM; NORMALIZED_NORM];
|miz}));;

let HOLDS_BACK = Miz3_inline.prove
 (`!v. (F <=> holds v False) /\
       (T <=> holds v True) /\
       (!i. v i <=> holds v (Atomic i)) /\
       (!p. ~holds v p <=> holds v (Ite p False True)) /\
       (!p q. (holds v p /\ holds v q) <=> holds v (Ite p q False)) /\
       (!p q. (holds v p \/ holds v q) <=> holds v (Ite p True q)) /\
       (!p q. (holds v p <=> holds v q) <=>
                   holds v (Ite p q (Ite q False True))) /\
       (!p q. holds v p ==> holds v q <=> holds v (Ite p q True))`,
  ("@binding:Tutorial/all.ml:1484:4:HOLDS_BACK:0", {miz|!v. ((false <=> holds v False) /\
(true <=> holds v True) /\
(forall i. v i <=> holds v (Atomic i)) /\
(forall p. ~holds v p <=> holds v (Ite p False True)) /\
(forall p q. holds v p /\ holds v q <=> holds v (Ite p q False)) /\
(forall p q. holds v p \/ holds v q <=> holds v (Ite p True q)) /\
(forall p q.
     (holds v p <=> holds v q) <=> holds v (Ite p q (Ite q False True))) /\
(forall p q. holds v p ==> holds v q <=> holds v (Ite p q True))) by (REWRITE_TAC [holds] THEN CONV_TAC TAUT);
|miz}));;

let COND_CONV = GEN_REWRITE_CONV I [COND_CLAUSES];;
let AND_CONV = GEN_REWRITE_CONV I [TAUT `(F /\ a <=> F) /\ (T /\ a <=> a)`];;
let OR_CONV = GEN_REWRITE_CONV I [TAUT `(F \/ a <=> a) /\ (T \/ a <=> T)`];;

let rec COMPUTE_DEPTH_CONV conv tm =
  if is_cond tm then
   (RATOR_CONV(LAND_CONV(COMPUTE_DEPTH_CONV conv)) THENC
    COND_CONV THENC
    COMPUTE_DEPTH_CONV conv) tm
  else if is_conj tm then
   (LAND_CONV (COMPUTE_DEPTH_CONV conv) THENC
    AND_CONV THENC
    COMPUTE_DEPTH_CONV conv) tm
  else if is_disj tm then
   (LAND_CONV (COMPUTE_DEPTH_CONV conv) THENC
    OR_CONV THENC
    COMPUTE_DEPTH_CONV conv) tm
  else
   (SUB_CONV (COMPUTE_DEPTH_CONV conv) THENC
    TRY_CONV(conv THENC COMPUTE_DEPTH_CONV conv)) tm;;

g `!v. v 1 \/ v 2 \/ v 3 \/ v 4 \/ v 5 \/ v 6 \/
       ~v 1 \/ ~v 2 \/ ~v 3 \/ ~v 4 \/ ~v 5 \/ ~v 6`;;

e(MP_TAC HOLDS_BACK THEN MATCH_MP_TAC MONO_FORALL THEN
  GEN_TAC THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  SPEC_TAC(`v:num->bool`,`v:num->bool`) THEN
  REWRITE_TAC[GSYM TAUTOLOGY; tautology]);;

time e (GEN_REWRITE_TAC COMPUTE_DEPTH_CONV [norm; taut; MEM; ARITH_EQ]);;

ignore(b()); time e (REWRITE_TAC[norm; taut; MEM; ARITH_EQ]);;

(* ========================================================================= *)
(* Vectors                                                                   *)
(* ========================================================================= *)

needs "Multivariate/vectors.ml";;

needs "Examples/solovay.ml";;

g `orthogonal (A - B) (C - B)
   ==> norm(C - A) pow 2 = norm(B - A) pow 2 + norm(C - B) pow 2`;;

e SOLOVAY_VECTOR_TAC;;
e(CONV_TAC REAL_RING);;

g`!x y:real^N. x dot y <= norm x * norm y`;;
e SOLOVAY_VECTOR_TAC;;

(**** Needs external SDP solver
needs "Examples/sos.ml";;

e(CONV_TAC REAL_SOS);;

let EXAMPLE_0 = prove
 (`!a x y:real^N. (y - x) dot (a - y) >= &0 ==> norm(y - a) <= norm(x - a)`,
  SOLOVAY_VECTOR_TAC THEN CONV_TAC REAL_SOS);;
****)

needs "Rqe/make.ml";;
let EXAMPLE_10 = Miz3_inline.prove
 (`!x:real^N y.
        x dot y > &0
        ==> ?u. &0 < u /\
                !v. &0 < v /\ v <= u ==> norm(v % y - x) < norm x`,
  ("@binding:Tutorial/all.ml:1557:4:EXAMPLE_10:0", {miz|!(x :real^N) y.
    real_gt ((x :real^N) dot y) (real_of_num 0)
    ==> (?u.
             real_lt (real_of_num 0) u /\
             (!v.
                  real_lt (real_of_num 0) v /\ real_le v u
                  ==> real_lt
                      (vector_norm (vector_sub (v % y) (x :real^N)))
                      (vector_norm (x :real^N)))) [1]
proof
  !c h c'.
      real_le (real_of_num 0) c' /\
      real_le (real_of_num 0) c /\
      real_lt (real_of_num 0) (real_mul h c')
      ==> (?u.
               real_lt (real_of_num 0) u /\
               (!v.
                    real_lt (real_of_num 0) v /\ real_le v u
                    ==> real_lt
                        (real_sub
                         (real_mul v
                         (real_sub
                          (real_mul v
                          (real_add (real_mul h (real_mul h c')) c))
                         (real_mul h c')))
                        (real_sub (real_mul v (real_mul h c')) c'))
                        c')) [2]
  proof
    let c h c' be real;
    !c' h c.
    real_le (real_of_num 0) c' /\
    real_le (real_of_num 0) c /\
    real_lt (real_of_num 0) (real_mul h c')
    ==> (?u.
       real_lt (real_of_num 0) u /\
       (!v.
            real_lt (real_of_num 0) v /\ real_le v u
            ==> real_lt
                (real_sub
                 (real_mul v
                 (real_sub
                  (real_mul v
                  (real_add (real_mul h (real_mul h c')) c))
                 (real_mul h c')))
                (real_sub (real_mul v (real_mul h c')) c'))
                c')) [3] by CONV_TAC REAL_QELIM_CONV;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (W (fun (asl, w) -> MAP_EVERY (fun v -> SPEC_TAC (v, v)) (frees w))),3;
qed by MIZ3_HOL_BRANCHES [] 1 (SOLOVAY_VECTOR_TAC),2;
|miz}));;

let FORALL_3 = Miz3_inline.prove
 (`(!i. 1 <= i /\ i <= 3 ==> P i) <=> P 1 /\ P 2 /\ P 3`,
  ("@binding:Tutorial/all.ml:1566:4:FORALL_3:0", {miz|parameter P be num->bool;
(forall i. 1 <= i /\ i <= 3 ==> P i) <=> P 1 /\ P 2 /\ P 3 by MESON_TAC
  [ARITH_RULE
     `1 <= i /\ i <= 3 <=> (i = 1) \/ (i = 2) \/ (i = 3)`];
|miz}));;

let SUM_3 = Miz3_inline.prove
 (`!t. sum(1..3) t = t(1) + t(2) + t(3)`,
  ("@binding:Tutorial/all.ml:1570:4:SUM_3:0", {miz|forall t. sum (1..3) t = t 1 + t 2 + t 3
proof
  forall t.
      (if 1 <= SUC (SUC 1)
       then (if 1 <= SUC 1
             then sum (1..1) t + t (SUC 1)
             else sum (1..1) t) +
            t (SUC (SUC 1))
       else if 1 <= SUC 1 then sum (1..1) t + t (SUC 1) else sum (1..1) t) =
      t 1 + t (SUC 1) + t (SUC (SUC 1)) [sufficient] by REWRITE_TAC [SUM_SING_NUMSEG; ARITH; REAL_ADD_ASSOC];
qed by REWRITE_TAC
  [num_CONV `3`; num_CONV `2`; SUM_CLAUSES_NUMSEG], sufficient;
|miz}));;

let VECTOR_3 = Miz3_inline.prove
 (`(vector [x;y;z] :real^3)$1 = x /\
   (vector [x;y;z] :real^3)$2 = y /\
   (vector [x;y;z] :real^3)$3 = z`,
  ("@binding:Tutorial/all.ml:1575:4:VECTOR_3:0", {miz|parameter x y z be real;
(vector :(real)list->real^3) [x; y; z]$1 = x /\
(vector :(real)list->real^3) [x; y; z]$2 = y /\
(vector :(real)list->real^3) [x; y; z]$3 = z
proof
  EL 0 [x; y; z] = x /\ EL 1 [x; y; z] = y /\ EL 2 [x; y; z] = z [sufficient] by REWRITE_TAC
    [num_CONV `2`; num_CONV `1`; EL; HD; TL];
qed by SIMP_TAC [vector; LAMBDA_BETA; DIMINDEX_3; LENGTH; ARITH], sufficient;
|miz}));;

let DOT_VECTOR = Miz3_inline.prove
 (`(vector [x1;y1;z1] :real^3) dot (vector [x2;y2;z2]) =
       x1 * x2 + y1 * y2 + z1 * z2`,
  ("@binding:Tutorial/all.ml:1582:4:DOT_VECTOR:0", {miz|parameter x1 x2 y1 y2 z1 z2 be real;
(vector :(real)list->real^3) [x1; y1; z1] dot
(vector :(real)list->real^3) [x2; y2; z2] =
x1 * x2 + y1 * y2 + z1 * z2 by REWRITE_TAC [dot; DIMINDEX_3; SUM_3; VECTOR_3];
|miz}));;

let VECTOR_ZERO = Miz3_inline.prove
 (`(vector [x;y;z] :real^3 = vec 0) <=> x = &0 /\ y = &0 /\ z = &0`,
  ("@binding:Tutorial/all.ml:1587:4:VECTOR_ZERO:0", {miz|parameter x y z be real;
(vector :(real)list->real^3) [x; y; z] = vec 0 <=>
x = &0 /\ y = &0 /\ z = &0 by SIMP_TAC [CART_EQ; DIMINDEX_3; FORALL_3; VEC_COMPONENT; VECTOR_3; ARITH];
|miz}));;

let ORTHOGONAL_VECTOR = Miz3_inline.prove
 (`orthogonal (vector [x1;y1;z1] :real^3) (vector [x2;y2;z2]) =
        (x1 * x2 + y1 * y2 + z1 * z2 = &0)`,
  ("@binding:Tutorial/all.ml:1591:4:ORTHOGONAL_VECTOR:0", {miz|parameter x1 x2 y1 y2 z1 z2 be real;
(orthogonal :real^3->real^3->bool) (vector [x1; y1; z1])
(vector [x2; y2; z2]) <=>
x1 * x2 + y1 * y2 + z1 * z2 = &0 by REWRITE_TAC [orthogonal; DOT_VECTOR];
|miz}));;

parse_as_infix("cross",(20,"right"));;

let cross = new_definition
 `(a:real^3) cross (b:real^3) =
    vector [a$2 * b$3 - a$3 * b$2;
            a$3 * b$1 - a$1 * b$3;
            a$1 * b$2 - a$2 * b$1] :real^3`;;

let VEC3_TAC =
  SIMP_TAC[CART_EQ; LAMBDA_BETA; FORALL_3; SUM_3; DIMINDEX_3; VECTOR_3;
           vector_add; vec; dot; cross; orthogonal; basis; ARITH] THEN
  CONV_TAC REAL_RING;;

let VEC3_RULE tm = prove(tm,VEC3_TAC);;

let ORTHOGONAL_CROSS = (Miz3_inline.theorem "@binding:Tutorial/all.ml:1611:4:ORTHOGONAL_CROSS:0" {miz|!x y. (orthogonal (x cross y) x /\
orthogonal (x cross y) y /\
orthogonal x (x cross y) /\
orthogonal y (x cross y)) by VEC3_RULE;
|miz});;

let LEMMA_0 = (Miz3_inline.theorem "@binding:Tutorial/all.ml:1615:4:LEMMA_0:0" {miz|~((basis :num->real^3) 1 = vec 0) /\
~((basis :num->real^3) 2 = vec 0) /\
~((basis :num->real^3) 3 = vec 0) by VEC3_RULE;
|miz});;

let LEMMA_1 = (Miz3_inline.theorem "@binding:Tutorial/all.ml:1620:4:LEMMA_1:0" {miz|forall u v. u dot (u cross v) = &0 by VEC3_RULE;
|miz});;

let LEMMA_2 = (Miz3_inline.theorem "@binding:Tutorial/all.ml:1622:4:LEMMA_2:0" {miz|forall u v. v dot (u cross v) = &0 by VEC3_RULE;
|miz});;

let LEMMA_3 = (Miz3_inline.theorem "@binding:Tutorial/all.ml:1624:4:LEMMA_3:0" {miz|!(u:real^3). (vec 0 dot u = &0) by VEC3_RULE;
|miz});;

let LEMMA_4 = (Miz3_inline.theorem "@binding:Tutorial/all.ml:1626:4:LEMMA_4:0" {miz|!(u:real^3). (u dot vec 0 = &0) by VEC3_RULE;
|miz});;

let LEMMA_5 = (Miz3_inline.theorem "@binding:Tutorial/all.ml:1628:4:LEMMA_5:0" {miz|forall x. x cross x = vec 0 by VEC3_RULE;
|miz});;

let LEMMA_6 = (Miz3_inline.theorem "@binding:Tutorial/all.ml:1630:4:LEMMA_6:0" {miz|!u. (~(u = vec 0)
==> ~(u cross basis 1 = vec 0) \/
    ~(u cross basis 2 = vec 0) \/
    ~(u cross basis 3 = vec 0)) by VEC3_RULE;
|miz});;

let LEMMA_7 = (Miz3_inline.theorem "@binding:Tutorial/all.ml:1636:4:LEMMA_7:0" {miz|forall u v w. u cross v = vec 0 ==> u dot (v cross w) = &0 by VEC3_RULE;
|miz});;

let NORMAL_EXISTS = Miz3_inline.prove
 (`!u v:real^3. ?w. ~(w = vec 0) /\ orthogonal u w /\ orthogonal v w`,
  ("@binding:Tutorial/all.ml:1639:4:NORMAL_EXISTS:0", {miz|!(u:real^3) v. (exists w. ~(w = vec 0) /\ orthogonal u w /\ orthogonal v w)
proof
  let u v be real^3;
  cases;
  suppose u = vec 0 [case_hyp];
    cases;
    suppose v = vec 0 [case_hyp2];
      cases;
      suppose u cross v = vec 0 [case_hyp3];
      qed by (ASM_REWRITE_TAC [orthogonal] THEN ASM_MESON_TAC
        [LEMMA_0; LEMMA_1; LEMMA_2; LEMMA_3; LEMMA_4; LEMMA_5; LEMMA_6; LEMMA_7]), case_hyp, case_hyp2, case_hyp3;
      suppose ~(u cross v = vec 0) [case_hyp4];
      qed by (ASM_REWRITE_TAC [orthogonal] THEN ASM_MESON_TAC
        [LEMMA_0; LEMMA_1; LEMMA_2; LEMMA_3; LEMMA_4; LEMMA_5; LEMMA_6; LEMMA_7]), case_hyp, case_hyp2, case_hyp4;
    end;
    suppose ~(v = vec 0) [case_hyp5];
      cases;
      suppose u cross v = vec 0 [case_hyp6];
      qed by (ASM_REWRITE_TAC [orthogonal] THEN ASM_MESON_TAC
        [LEMMA_0; LEMMA_1; LEMMA_2; LEMMA_3; LEMMA_4; LEMMA_5; LEMMA_6; LEMMA_7]), case_hyp, case_hyp5, case_hyp6;
      suppose ~(u cross v = vec 0) [case_hyp7];
      qed by (ASM_REWRITE_TAC [orthogonal] THEN ASM_MESON_TAC
        [LEMMA_0; LEMMA_1; LEMMA_2; LEMMA_3; LEMMA_4; LEMMA_5; LEMMA_6; LEMMA_7]), case_hyp, case_hyp5, case_hyp7;
    end;
  end;
  suppose ~(u = vec 0) [case_hyp8];
    cases;
    suppose v = vec 0 [case_hyp9];
      cases;
      suppose u cross v = vec 0 [case_hyp10];
      qed by (ASM_REWRITE_TAC [orthogonal] THEN ASM_MESON_TAC
        [LEMMA_0; LEMMA_1; LEMMA_2; LEMMA_3; LEMMA_4; LEMMA_5; LEMMA_6; LEMMA_7]), case_hyp8, case_hyp9, case_hyp10;
      suppose ~(u cross v = vec 0) [case_hyp11];
      qed by (ASM_REWRITE_TAC [orthogonal] THEN ASM_MESON_TAC
        [LEMMA_0; LEMMA_1; LEMMA_2; LEMMA_3; LEMMA_4; LEMMA_5; LEMMA_6; LEMMA_7]), case_hyp8, case_hyp9, case_hyp11;
    end;
    suppose ~(v = vec 0) [case_hyp12];
      cases;
      suppose u cross v = vec 0 [case_hyp13];
      qed by (ASM_REWRITE_TAC [orthogonal] THEN ASM_MESON_TAC
        [LEMMA_0; LEMMA_1; LEMMA_2; LEMMA_3; LEMMA_4; LEMMA_5; LEMMA_6; LEMMA_7]), case_hyp8, case_hyp12, case_hyp13;
      suppose ~(u cross v = vec 0) [case_hyp14];
      qed by (ASM_REWRITE_TAC [orthogonal] THEN ASM_MESON_TAC
        [LEMMA_0; LEMMA_1; LEMMA_2; LEMMA_3; LEMMA_4; LEMMA_5; LEMMA_6; LEMMA_7]), case_hyp8, case_hyp12, case_hyp14;
    end;
  end;
end;
|miz}));;

(* ========================================================================= *)
(* Custom tactics                                                            *)
(* ========================================================================= *)

let points =
[((0, -1), (0, -1), (2, 0)); ((0, -1), (0, 0), (2, 0));
 ((0, -1), (0, 1), (2, 0)); ((0, -1), (2, 0), (0, -1));
 ((0, -1), (2, 0), (0, 0)); ((0, -1), (2, 0), (0, 1));
 ((0, 0), (0, -1), (2, 0)); ((0, 0), (0, 0), (2, 0));
 ((0, 0), (0, 1), (2, 0)); ((0, 0), (2, 0), (-2, 0));
 ((0, 0), (2, 0), (0, -1)); ((0, 0), (2, 0), (0, 0));
 ((0, 0), (2, 0), (0, 1)); ((0, 0), (2, 0), (2, 0));
 ((0, 1), (0, -1), (2, 0)); ((0, 1), (0, 0), (2, 0));
 ((0, 1), (0, 1), (2, 0)); ((0, 1), (2, 0), (0, -1));
 ((0, 1), (2, 0), (0, 0)); ((0, 1), (2, 0), (0, 1));
 ((2, 0), (-2, 0), (0, 0)); ((2, 0), (0, -1), (0, -1));
 ((2, 0), (0, -1), (0, 0)); ((2, 0), (0, -1), (0, 1));
 ((2, 0), (0, 0), (-2, 0)); ((2, 0), (0, 0), (0, -1));
 ((2, 0), (0, 0), (0, 0)); ((2, 0), (0, 0), (0, 1));
 ((2, 0), (0, 0), (2, 0)); ((2, 0), (0, 1), (0, -1));
 ((2, 0), (0, 1), (0, 0)); ((2, 0), (0, 1), (0, 1));
 ((2, 0), (2, 0), (0, 0))];;

let ortho =
  let mult (x1,y1) (x2,y2) = (x1 * x2 + 2 * y1 * y2,x1 * y2 + y1 * x2)
  and add (x1,y1) (x2,y2) = (x1 + x2,y1 + y2) in
  let dot (x1,y1,z1) (x2,y2,z2) =
    end_itlist add [mult x1 x2; mult y1 y2; mult z1 z2] in
  fun (v1,v2) -> dot v1 v2 = (0,0);;

let opairs = filter ortho (allpairs (fun a b -> a,b) points points);;

let otrips = filter (fun (a,b,c) -> ortho(a,b) && ortho(a,c))
                    (allpairs (fun a (b,c) -> a,b,c) points opairs);;

let hol_of_value =
  let tm0 = `&0` and tm1 = `&2` and tm2 = `-- &2`
  and tm3 = `sqrt(&2)` and tm4 = `--sqrt(&2)` in
  function 0,0 -> tm0 | 2,0 -> tm1 | -2,0 -> tm2 | 0,1 -> tm3 | 0,-1 -> tm4;;

let hol_of_point =
  let ptm = `vector:(real)list->real^3` in
  fun (x,y,z) -> mk_comb(ptm,mk_flist(map hol_of_value [x;y;z]));;

let SQRT_2_POW = Miz3_inline.prove
 (`sqrt(&2) pow 2 = &2`,
  ("@binding:Tutorial/all.ml:1691:4:SQRT_2_POW:0", {miz|sqrt (&2) pow 2 = &2 by SIMP_TAC [SQRT_POW_2; REAL_POS];
|miz}));;

let PROVE_NONTRIVIAL =
  let ptm = `~(x :real^3 = vec 0)` and xtm = `x:real^3` in
  fun x -> prove(vsubst [hol_of_point x,xtm] ptm,
                 GEN_REWRITE_TAC RAND_CONV [VECTOR_ZERO] THEN
                 MP_TAC SQRT_2_POW THEN CONV_TAC REAL_RING);;

let PROVE_ORTHOGONAL =
  let ptm = `orthogonal:real^3->real^3->bool` in
  fun (x,y) ->
   prove(list_mk_comb(ptm,[hol_of_point x;hol_of_point y]),
         ONCE_REWRITE_TAC[ORTHOGONAL_VECTOR] THEN
         MP_TAC SQRT_2_POW THEN CONV_TAC REAL_RING);;

let ppoint = let p = `P:real^3->bool` in fun v -> mk_comb(p,hol_of_point v);;

let DEDUCE_POINT_TAC pts =
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC (map hol_of_point pts) THEN
  ASM_REWRITE_TAC[];;

let rec KOCHEN_SPECKER_TAC set_0 set_1 =
  if intersect set_0 set_1 <> [] then
    let p = ppoint(hd(intersect set_0 set_1)) in
    let th1 = ASSUME(mk_neg p) and th2 = ASSUME p in
    ACCEPT_TAC(EQ_MP (EQF_INTRO th1) th2)
  else
    let prf_1 = filter (fun (a,b) -> mem a set_0) opairs
    and prf_0 = filter (fun (a,b,c) -> mem a set_1 && mem b set_1) otrips in
    let new_1 = map snd prf_1 and new_0 = map (fun (a,b,c) -> c) prf_0 in
    let set_0' = union new_0 set_0 and set_1' = union new_1 set_1 in
    let del_0 = subtract set_0' set_0 and del_1 = subtract set_1' set_1 in
    if del_0 <> [] || del_1 <> [] then
       let prv_0 x =
         let a,b,_ = find (fun (a,b,c) -> c = x) prf_0 in DEDUCE_POINT_TAC [a;b]
       and prv_1 x =
         let a,_ = find (fun (a,c) -> c = x) prf_1 in DEDUCE_POINT_TAC [a] in
      let newuns = list_mk_conj
        (map ppoint del_1 @ map (mk_neg o ppoint) del_0)
      and tacs = map prv_1 del_1 @ map prv_0 del_0 in
      SUBGOAL_THEN newuns STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THENL tacs; ALL_TAC] THEN
      KOCHEN_SPECKER_TAC set_0' set_1'
    else
      let v = find (fun i -> not(mem i set_0) && not(mem i set_1)) points in
      ASM_CASES_TAC (ppoint v) THENL
       [KOCHEN_SPECKER_TAC set_0 (v::set_1);
        KOCHEN_SPECKER_TAC (v::set_0) set_1];;

let KOCHEN_SPECKER_LEMMA = Miz3_inline.prove
 (`!P. (!x y:real^3. ~(x = vec 0) /\ ~(y = vec 0) /\ orthogonal x y /\
                     ~(P x) ==> P y) /\
       (!x y z. ~(x = vec 0) /\ ~(y = vec 0) /\ ~(z = vec 0) /\
                orthogonal x y /\ orthogonal x z /\ orthogonal y z /\
                P x /\ P y ==> ~(P z))
       ==> F`,
  ("@binding:Tutorial/all.ml:1743:4:KOCHEN_SPECKER_LEMMA:0", {miz|!P.
    (!x y.
         ~(x = (vec :num->real^3) 0) /\
         ~(y = (vec :num->real^3) 0) /\
         orthogonal x y /\
         ~P x
         ==> P y) /\
    (!x y z.
         ~(x = (vec :num->real^3) 0) /\
         ~(y = (vec :num->real^3) 0) /\
         ~(z = (vec :num->real^3) 0) /\
         orthogonal x y /\
         orthogonal x z /\
         orthogonal y z /\
         P x /\
         P y
         ==> ~P z)
    ==> F [1]
proof
  !P.
      (!x y z.
           ~(x = (vec :num->real^3) 0) /\
           ~(y = (vec :num->real^3) 0) /\
           ~(z = (vec :num->real^3) 0) /\
           orthogonal x y /\
           orthogonal x z /\
           orthogonal y z /\
           P x /\
           P y
           ==> ~P z)
      ==> (!x y.
               ~(x = (vec :num->real^3) 0) /\
               ~(y = (vec :num->real^3) 0) /\
               orthogonal x y /\
               ~P x
               ==> P y)
      ==> F [2]
  proof
    let P be real^3->bool;
    assume !x y z.
               ~(x = vec 0) /\
               ~(y = vec 0) /\
               ~(z = vec 0) /\
               orthogonal x y /\
               orthogonal x z /\
               orthogonal y z /\
               P x /\
               P y
               ==> ~P z [3];
    assume !x y.
               ~(x = vec 0) /\ ~(y = vec 0) /\ orthogonal x y /\ ~P x
               ==> P y [4];
    ~((vector :(real)list->real^3)
    [(real_of_num 2); (real_of_num 2); (real_of_num 0)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [(real_of_num 2); sqrt (real_of_num 2); sqrt (real_of_num 2)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [(real_of_num 2); sqrt (real_of_num 2); (real_of_num 0)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [(real_of_num 2); sqrt (real_of_num 2); real_neg (sqrt (real_of_num 2))] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [(real_of_num 2); (real_of_num 0); (real_of_num 2)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [(real_of_num 2); (real_of_num 0); sqrt (real_of_num 2)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [(real_of_num 2); (real_of_num 0); (real_of_num 0)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [(real_of_num 2); (real_of_num 0); real_neg (sqrt (real_of_num 2))] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [(real_of_num 2); (real_of_num 0); real_neg (real_of_num 2)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [(real_of_num 2); real_neg (sqrt (real_of_num 2)); sqrt (real_of_num 2)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [(real_of_num 2); real_neg (sqrt (real_of_num 2)); (real_of_num 0)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [(real_of_num 2); real_neg (sqrt (real_of_num 2));
    real_neg (sqrt (real_of_num 2))] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [(real_of_num 2); real_neg (real_of_num 2); (real_of_num 0)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [sqrt (real_of_num 2); (real_of_num 2); sqrt (real_of_num 2)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [sqrt (real_of_num 2); (real_of_num 2); (real_of_num 0)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [sqrt (real_of_num 2); (real_of_num 2); real_neg (sqrt (real_of_num 2))] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [sqrt (real_of_num 2); sqrt (real_of_num 2); (real_of_num 2)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [sqrt (real_of_num 2); (real_of_num 0); (real_of_num 2)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [sqrt (real_of_num 2); real_neg (sqrt (real_of_num 2)); (real_of_num 2)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [(real_of_num 0); (real_of_num 2); (real_of_num 2)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [(real_of_num 0); (real_of_num 2); sqrt (real_of_num 2)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [(real_of_num 0); (real_of_num 2); (real_of_num 0)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [(real_of_num 0); (real_of_num 2); real_neg (sqrt (real_of_num 2))] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [(real_of_num 0); (real_of_num 2); real_neg (real_of_num 2)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [(real_of_num 0); sqrt (real_of_num 2); (real_of_num 2)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [(real_of_num 0); (real_of_num 0); (real_of_num 2)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [(real_of_num 0); real_neg (sqrt (real_of_num 2)); (real_of_num 2)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [real_neg (sqrt (real_of_num 2)); (real_of_num 2); sqrt (real_of_num 2)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [real_neg (sqrt (real_of_num 2)); (real_of_num 2); (real_of_num 0)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
    real_neg (sqrt (real_of_num 2))] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [real_neg (sqrt (real_of_num 2)); sqrt (real_of_num 2); (real_of_num 2)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [real_neg (sqrt (real_of_num 2)); (real_of_num 0); (real_of_num 2)] =
    vec 0)
    ==> ~((vector :(real)list->real^3)
    [real_neg (sqrt (real_of_num 2)); real_neg (sqrt (real_of_num 2));
    (real_of_num 2)] =
    vec 0)
    ==> F [5]
    proof
      assume ~((vector :(real)list->real^3)
               [(real_of_num 2); (real_of_num 2); (real_of_num 0)] =
               vec 0) [6];
      assume ~((vector :(real)list->real^3)
               [(real_of_num 2); sqrt (real_of_num 2);
                sqrt (real_of_num 2)] =
               vec 0) [7];
      assume ~((vector :(real)list->real^3)
               [(real_of_num 2); sqrt (real_of_num 2); (real_of_num 0)] =
               vec 0) [8];
      assume ~((vector :(real)list->real^3)
               [(real_of_num 2); sqrt (real_of_num 2);
                real_neg (sqrt (real_of_num 2))] =
               vec 0) [9];
      assume ~((vector :(real)list->real^3)
               [(real_of_num 2); (real_of_num 0); (real_of_num 2)] =
               vec 0) [10];
      assume ~((vector :(real)list->real^3)
               [(real_of_num 2); (real_of_num 0); sqrt (real_of_num 2)] =
               vec 0) [11];
      assume ~((vector :(real)list->real^3)
               [(real_of_num 2); (real_of_num 0); (real_of_num 0)] =
               vec 0) [12];
      assume ~((vector :(real)list->real^3)
               [(real_of_num 2); (real_of_num 0);
                real_neg (sqrt (real_of_num 2))] =
               vec 0) [13];
      assume ~((vector :(real)list->real^3)
               [(real_of_num 2); (real_of_num 0);
                real_neg (real_of_num 2)] =
               vec 0) [14];
      assume ~((vector :(real)list->real^3)
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                sqrt (real_of_num 2)] =
               vec 0) [15];
      assume ~((vector :(real)list->real^3)
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                (real_of_num 0)] =
               vec 0) [16];
      assume ~((vector :(real)list->real^3)
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                real_neg (sqrt (real_of_num 2))] =
               vec 0) [17];
      assume ~((vector :(real)list->real^3)
               [(real_of_num 2); real_neg (real_of_num 2);
                (real_of_num 0)] =
               vec 0) [18];
      assume ~((vector :(real)list->real^3)
               [sqrt (real_of_num 2); (real_of_num 2);
                sqrt (real_of_num 2)] =
               vec 0) [19];
      assume ~((vector :(real)list->real^3)
               [sqrt (real_of_num 2); (real_of_num 2); (real_of_num 0)] =
               vec 0) [20];
      assume ~((vector :(real)list->real^3)
               [sqrt (real_of_num 2); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))] =
               vec 0) [21];
      assume ~((vector :(real)list->real^3)
               [sqrt (real_of_num 2); sqrt (real_of_num 2);
                (real_of_num 2)] =
               vec 0) [22];
      assume ~((vector :(real)list->real^3)
               [sqrt (real_of_num 2); (real_of_num 0); (real_of_num 2)] =
               vec 0) [23];
      assume ~((vector :(real)list->real^3)
               [sqrt (real_of_num 2); real_neg (sqrt (real_of_num 2));
                (real_of_num 2)] =
               vec 0) [24];
      assume ~((vector :(real)list->real^3)
               [(real_of_num 0); (real_of_num 2); (real_of_num 2)] =
               vec 0) [25];
      assume ~((vector :(real)list->real^3)
               [(real_of_num 0); (real_of_num 2); sqrt (real_of_num 2)] =
               vec 0) [26];
      assume ~((vector :(real)list->real^3)
               [(real_of_num 0); (real_of_num 2); (real_of_num 0)] =
               vec 0) [27];
      assume ~((vector :(real)list->real^3)
               [(real_of_num 0); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))] =
               vec 0) [28];
      assume ~((vector :(real)list->real^3)
               [(real_of_num 0); (real_of_num 2);
                real_neg (real_of_num 2)] =
               vec 0) [29];
      assume ~((vector :(real)list->real^3)
               [(real_of_num 0); sqrt (real_of_num 2); (real_of_num 2)] =
               vec 0) [30];
      assume ~((vector :(real)list->real^3)
               [(real_of_num 0); (real_of_num 0); (real_of_num 2)] =
               vec 0) [31];
      assume ~((vector :(real)list->real^3)
               [(real_of_num 0); real_neg (sqrt (real_of_num 2));
                (real_of_num 2)] =
               vec 0) [32];
      assume ~((vector :(real)list->real^3)
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                sqrt (real_of_num 2)] =
               vec 0) [33];
      assume ~((vector :(real)list->real^3)
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                (real_of_num 0)] =
               vec 0) [34];
      assume ~((vector :(real)list->real^3)
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))] =
               vec 0) [35];
      assume ~((vector :(real)list->real^3)
               [real_neg (sqrt (real_of_num 2)); sqrt (real_of_num 2);
                (real_of_num 2)] =
               vec 0) [36];
      assume ~((vector :(real)list->real^3)
               [real_neg (sqrt (real_of_num 2)); (real_of_num 0);
                (real_of_num 2)] =
               vec 0) [37];
      assume ~((vector :(real)list->real^3)
               [real_neg (sqrt (real_of_num 2));
                real_neg (sqrt (real_of_num 2)); (real_of_num 2)] =
               vec 0) [38];
      (orthogonal :real^3->real^3->bool)
      (vector [(real_of_num 2); (real_of_num 2); (real_of_num 0)])
      (vector
      [(real_of_num 2); real_neg (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 2); (real_of_num 2); (real_of_num 0)])
          (vector
          [sqrt (real_of_num 2); real_neg (sqrt (real_of_num 2));
           (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 2); (real_of_num 2); (real_of_num 0)])
          (vector [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 2); (real_of_num 2); (real_of_num 0)])
          (vector
          [real_neg (sqrt (real_of_num 2)); sqrt (real_of_num 2);
           (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); sqrt (real_of_num 2); sqrt (real_of_num 2)])
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); sqrt (real_of_num 2); sqrt (real_of_num 2)])
          (vector
          [(real_of_num 0); (real_of_num 2); real_neg (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); sqrt (real_of_num 2); sqrt (real_of_num 2)])
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); sqrt (real_of_num 2); sqrt (real_of_num 2)])
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 0);
           (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); sqrt (real_of_num 2); (real_of_num 0)])
          (vector [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); sqrt (real_of_num 2); (real_of_num 0)])
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); sqrt (real_of_num 2); (real_of_num 0)])
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); sqrt (real_of_num 2); (real_of_num 0)])
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); sqrt (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); sqrt (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
          (vector
          [sqrt (real_of_num 2); (real_of_num 0); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); sqrt (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); sqrt (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 2)])
          (vector
          [(real_of_num 2); (real_of_num 0); real_neg (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 2)])
          (vector
          [sqrt (real_of_num 2); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 2)])
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 2)])
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); (real_of_num 0); sqrt (real_of_num 2)])
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); (real_of_num 0); sqrt (real_of_num 2)])
          (vector
          [real_neg (sqrt (real_of_num 2)); sqrt (real_of_num 2);
           (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); (real_of_num 0); sqrt (real_of_num 2)])
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 0);
           (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); (real_of_num 0); sqrt (real_of_num 2)])
          (vector
          [real_neg (sqrt (real_of_num 2));
           real_neg (sqrt (real_of_num 2)); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
          (vector
          [(real_of_num 0); (real_of_num 2); sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
          (vector
          [(real_of_num 0); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
          (vector
          [(real_of_num 0); (real_of_num 2); real_neg (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
          (vector
          [(real_of_num 0); sqrt (real_of_num 2); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
          (vector [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
          (vector
          [(real_of_num 0); real_neg (sqrt (real_of_num 2));
           (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); (real_of_num 0);
           real_neg (sqrt (real_of_num 2))])
          (vector
          [sqrt (real_of_num 2); sqrt (real_of_num 2); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); (real_of_num 0);
           real_neg (sqrt (real_of_num 2))])
          (vector
          [sqrt (real_of_num 2); (real_of_num 0); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); (real_of_num 0);
           real_neg (sqrt (real_of_num 2))])
          (vector
          [sqrt (real_of_num 2); real_neg (sqrt (real_of_num 2));
           (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); (real_of_num 0);
           real_neg (sqrt (real_of_num 2))])
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); (real_of_num 0); real_neg (real_of_num 2)])
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); (real_of_num 0); real_neg (real_of_num 2)])
          (vector
          [sqrt (real_of_num 2); (real_of_num 2); sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); (real_of_num 0); real_neg (real_of_num 2)])
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); (real_of_num 0); real_neg (real_of_num 2)])
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           sqrt (real_of_num 2)])
          (vector
          [(real_of_num 2); sqrt (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           sqrt (real_of_num 2)])
          (vector
          [sqrt (real_of_num 2); (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           sqrt (real_of_num 2)])
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           sqrt (real_of_num 2)])
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 0);
           (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           (real_of_num 0)])
          (vector
          [sqrt (real_of_num 2); (real_of_num 2); sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           (real_of_num 0)])
          (vector
          [sqrt (real_of_num 2); (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           (real_of_num 0)])
          (vector
          [sqrt (real_of_num 2); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           (real_of_num 0)])
          (vector [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           real_neg (sqrt (real_of_num 2))])
          (vector
          [(real_of_num 2); sqrt (real_of_num 2); sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           real_neg (sqrt (real_of_num 2))])
          (vector
          [sqrt (real_of_num 2); (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           real_neg (sqrt (real_of_num 2))])
          (vector
          [sqrt (real_of_num 2); (real_of_num 0); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           real_neg (sqrt (real_of_num 2))])
          (vector
          [(real_of_num 0); (real_of_num 2); real_neg (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); real_neg (real_of_num 2); (real_of_num 0)])
          (vector [(real_of_num 2); (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); real_neg (real_of_num 2); (real_of_num 0)])
          (vector
          [sqrt (real_of_num 2); sqrt (real_of_num 2); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); real_neg (real_of_num 2); (real_of_num 0)])
          (vector [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 2); real_neg (real_of_num 2); (real_of_num 0)])
          (vector
          [real_neg (sqrt (real_of_num 2));
           real_neg (sqrt (real_of_num 2)); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); (real_of_num 2); sqrt (real_of_num 2)])
          (vector
          [(real_of_num 2); (real_of_num 0); real_neg (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); (real_of_num 2); sqrt (real_of_num 2)])
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); (real_of_num 2); sqrt (real_of_num 2)])
          (vector
          [(real_of_num 0); real_neg (sqrt (real_of_num 2));
           (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); (real_of_num 2); sqrt (real_of_num 2)])
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); (real_of_num 2); (real_of_num 0)])
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); (real_of_num 2); (real_of_num 0)])
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); (real_of_num 2); (real_of_num 0)])
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); (real_of_num 2); (real_of_num 0)])
          (vector [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
          (vector
          [(real_of_num 0); sqrt (real_of_num 2); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); sqrt (real_of_num 2); (real_of_num 2)])
          (vector
          [(real_of_num 2); (real_of_num 0);
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); sqrt (real_of_num 2); (real_of_num 2)])
          (vector
          [(real_of_num 2); real_neg (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); sqrt (real_of_num 2); (real_of_num 2)])
          (vector
          [(real_of_num 0); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); sqrt (real_of_num 2); (real_of_num 2)])
          (vector
          [real_neg (sqrt (real_of_num 2));
           real_neg (sqrt (real_of_num 2)); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); (real_of_num 0); (real_of_num 2)])
          (vector
          [(real_of_num 2); sqrt (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); (real_of_num 0); (real_of_num 2)])
          (vector
          [(real_of_num 2); (real_of_num 0);
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); (real_of_num 0); (real_of_num 2)])
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); (real_of_num 0); (real_of_num 2)])
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); real_neg (sqrt (real_of_num 2));
           (real_of_num 2)])
          (vector [(real_of_num 2); (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); real_neg (sqrt (real_of_num 2));
           (real_of_num 2)])
          (vector
          [(real_of_num 2); (real_of_num 0);
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); real_neg (sqrt (real_of_num 2));
           (real_of_num 2)])
          (vector
          [(real_of_num 0); (real_of_num 2); sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [sqrt (real_of_num 2); real_neg (sqrt (real_of_num 2));
           (real_of_num 2)])
          (vector
          [real_neg (sqrt (real_of_num 2)); sqrt (real_of_num 2);
           (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 2)])
          (vector
          [(real_of_num 2); sqrt (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 2)])
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 2)])
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 2)])
          (vector
          [(real_of_num 0); (real_of_num 2); real_neg (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 0); (real_of_num 2); sqrt (real_of_num 2)])
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 0); (real_of_num 2); sqrt (real_of_num 2)])
          (vector
          [sqrt (real_of_num 2); real_neg (sqrt (real_of_num 2));
           (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 0); (real_of_num 2); sqrt (real_of_num 2)])
          (vector
          [(real_of_num 0); real_neg (sqrt (real_of_num 2));
           (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 0); (real_of_num 2); sqrt (real_of_num 2)])
          (vector
          [real_neg (sqrt (real_of_num 2));
           real_neg (sqrt (real_of_num 2)); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
          (vector
          [(real_of_num 2); (real_of_num 0); sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
          (vector
          [(real_of_num 2); (real_of_num 0);
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
          (vector
          [(real_of_num 2); (real_of_num 0); real_neg (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
          (vector
          [sqrt (real_of_num 2); (real_of_num 0); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
          (vector [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 0);
           (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 0); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 0); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
          (vector
          [sqrt (real_of_num 2); sqrt (real_of_num 2); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 0); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
          (vector
          [(real_of_num 0); sqrt (real_of_num 2); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 0); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
          (vector
          [real_neg (sqrt (real_of_num 2)); sqrt (real_of_num 2);
           (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 0); (real_of_num 2); real_neg (real_of_num 2)])
          (vector
          [(real_of_num 2); sqrt (real_of_num 2); sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 0); (real_of_num 2); real_neg (real_of_num 2)])
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 0); (real_of_num 2); real_neg (real_of_num 2)])
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 0); (real_of_num 2); real_neg (real_of_num 2)])
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 0); sqrt (real_of_num 2); (real_of_num 2)])
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 0); sqrt (real_of_num 2); (real_of_num 2)])
          (vector
          [sqrt (real_of_num 2); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 0); sqrt (real_of_num 2); (real_of_num 2)])
          (vector
          [(real_of_num 0); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 0); sqrt (real_of_num 2); (real_of_num 2)])
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
          (vector [(real_of_num 2); (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
          (vector
          [(real_of_num 2); sqrt (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
          (vector
          [(real_of_num 2); real_neg (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
          (vector
          [sqrt (real_of_num 2); (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 0); real_neg (sqrt (real_of_num 2));
           (real_of_num 2)])
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 0); real_neg (sqrt (real_of_num 2));
           (real_of_num 2)])
          (vector
          [sqrt (real_of_num 2); (real_of_num 2); sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 0); real_neg (sqrt (real_of_num 2));
           (real_of_num 2)])
          (vector
          [(real_of_num 0); (real_of_num 2); sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [(real_of_num 0); real_neg (sqrt (real_of_num 2));
           (real_of_num 2)])
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           sqrt (real_of_num 2)])
          (vector
          [(real_of_num 2); sqrt (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           sqrt (real_of_num 2)])
          (vector [(real_of_num 2); (real_of_num 0); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           sqrt (real_of_num 2)])
          (vector
          [sqrt (real_of_num 2); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           sqrt (real_of_num 2)])
          (vector
          [(real_of_num 0); real_neg (sqrt (real_of_num 2));
           (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           (real_of_num 0)])
          (vector
          [(real_of_num 2); sqrt (real_of_num 2); sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           (real_of_num 0)])
          (vector
          [(real_of_num 2); sqrt (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           (real_of_num 0)])
          (vector
          [(real_of_num 2); sqrt (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           (real_of_num 0)])
          (vector [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
          (vector
          [(real_of_num 2); sqrt (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
          (vector
          [(real_of_num 2); (real_of_num 0); real_neg (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
          (vector
          [sqrt (real_of_num 2); (real_of_num 2); sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
          (vector
          [(real_of_num 0); sqrt (real_of_num 2); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2)); sqrt (real_of_num 2);
           (real_of_num 2)])
          (vector [(real_of_num 2); (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2)); sqrt (real_of_num 2);
           (real_of_num 2)])
          (vector
          [(real_of_num 2); (real_of_num 0); sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2)); sqrt (real_of_num 2);
           (real_of_num 2)])
          (vector
          [sqrt (real_of_num 2); real_neg (sqrt (real_of_num 2));
           (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2)); sqrt (real_of_num 2);
           (real_of_num 2)])
          (vector
          [(real_of_num 0); (real_of_num 2);
           real_neg (sqrt (real_of_num 2))])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 0);
           (real_of_num 2)])
          (vector
          [(real_of_num 2); sqrt (real_of_num 2); sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 0);
           (real_of_num 2)])
          (vector
          [(real_of_num 2); (real_of_num 0); sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 0);
           (real_of_num 2)])
          (vector
          [(real_of_num 2); real_neg (sqrt (real_of_num 2));
           sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2)); (real_of_num 0);
           (real_of_num 2)])
          (vector [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2));
           real_neg (sqrt (real_of_num 2)); (real_of_num 2)])
          (vector
          [(real_of_num 2); (real_of_num 0); sqrt (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2));
           real_neg (sqrt (real_of_num 2)); (real_of_num 2)])
          (vector
          [(real_of_num 2); real_neg (real_of_num 2); (real_of_num 0)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2));
           real_neg (sqrt (real_of_num 2)); (real_of_num 2)])
          (vector
          [sqrt (real_of_num 2); sqrt (real_of_num 2); (real_of_num 2)])
      ==> (orthogonal :real^3->real^3->bool)
          (vector
          [real_neg (sqrt (real_of_num 2));
           real_neg (sqrt (real_of_num 2)); (real_of_num 2)])
          (vector
          [(real_of_num 0); (real_of_num 2); sqrt (real_of_num 2)])
      ==> F [39]
      proof
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 2); (real_of_num 0)])
               (vector
               [(real_of_num 2); real_neg (real_of_num 2);
                (real_of_num 0)]) [40];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 2); (real_of_num 0)])
               (vector
               [sqrt (real_of_num 2); real_neg (sqrt (real_of_num 2));
                (real_of_num 2)]) [41];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 2); (real_of_num 0)])
               (vector
               [(real_of_num 0); (real_of_num 0); (real_of_num 2)]) [42];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 2); (real_of_num 0)])
               (vector
               [real_neg (sqrt (real_of_num 2)); sqrt (real_of_num 2);
                (real_of_num 2)]) [43];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); sqrt (real_of_num 2);
                sqrt (real_of_num 2)])
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                real_neg (sqrt (real_of_num 2))]) [44];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); sqrt (real_of_num 2);
                sqrt (real_of_num 2)])
               (vector
               [(real_of_num 0); (real_of_num 2);
                real_neg (real_of_num 2)]) [45];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); sqrt (real_of_num 2);
                sqrt (real_of_num 2)])
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                (real_of_num 0)]) [46];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); sqrt (real_of_num 2);
                sqrt (real_of_num 2)])
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 0);
                (real_of_num 2)]) [47];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); sqrt (real_of_num 2); (real_of_num 0)])
               (vector
               [(real_of_num 0); (real_of_num 0); (real_of_num 2)]) [48];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); sqrt (real_of_num 2); (real_of_num 0)])
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                sqrt (real_of_num 2)]) [49];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); sqrt (real_of_num 2); (real_of_num 0)])
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                (real_of_num 0)]) [50];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); sqrt (real_of_num 2); (real_of_num 0)])
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))]) [51];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); sqrt (real_of_num 2);
                real_neg (sqrt (real_of_num 2))])
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                sqrt (real_of_num 2)]) [52];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); sqrt (real_of_num 2);
                real_neg (sqrt (real_of_num 2))])
               (vector
               [sqrt (real_of_num 2); (real_of_num 0); (real_of_num 2)]) [53];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); sqrt (real_of_num 2);
                real_neg (sqrt (real_of_num 2))])
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 2)]) [54];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); sqrt (real_of_num 2);
                real_neg (sqrt (real_of_num 2))])
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                (real_of_num 0)]) [55];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 2)])
               (vector
               [(real_of_num 2); (real_of_num 0);
                real_neg (real_of_num 2)]) [56];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 2)])
               (vector
               [sqrt (real_of_num 2); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))]) [57];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 2)])
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 0)]) [58];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 2)])
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                sqrt (real_of_num 2)]) [59];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0); sqrt (real_of_num 2)])
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 0)]) [60];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0); sqrt (real_of_num 2)])
               (vector
               [real_neg (sqrt (real_of_num 2)); sqrt (real_of_num 2);
                (real_of_num 2)]) [61];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0); sqrt (real_of_num 2)])
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 0);
                (real_of_num 2)]) [62];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0); sqrt (real_of_num 2)])
               (vector
               [real_neg (sqrt (real_of_num 2));
                real_neg (sqrt (real_of_num 2)); (real_of_num 2)]) [63];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 2)]) [64];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
               (vector
               [(real_of_num 0); (real_of_num 2); sqrt (real_of_num 2)]) [65];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 0)]) [66];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
               (vector
               [(real_of_num 0); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))]) [67];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
               (vector
               [(real_of_num 0); (real_of_num 2);
                real_neg (real_of_num 2)]) [68];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
               (vector
               [(real_of_num 0); sqrt (real_of_num 2); (real_of_num 2)]) [69];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
               (vector
               [(real_of_num 0); (real_of_num 0); (real_of_num 2)]) [70];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 0)])
               (vector
               [(real_of_num 0); real_neg (sqrt (real_of_num 2));
                (real_of_num 2)]) [71];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0);
                real_neg (sqrt (real_of_num 2))])
               (vector
               [sqrt (real_of_num 2); sqrt (real_of_num 2);
                (real_of_num 2)]) [72];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0);
                real_neg (sqrt (real_of_num 2))])
               (vector
               [sqrt (real_of_num 2); (real_of_num 0); (real_of_num 2)]) [73];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0);
                real_neg (sqrt (real_of_num 2))])
               (vector
               [sqrt (real_of_num 2); real_neg (sqrt (real_of_num 2));
                (real_of_num 2)]) [74];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0);
                real_neg (sqrt (real_of_num 2))])
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 0)]) [75];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0);
                real_neg (real_of_num 2)])
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 2)]) [76];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0);
                real_neg (real_of_num 2)])
               (vector
               [sqrt (real_of_num 2); (real_of_num 2);
                sqrt (real_of_num 2)]) [77];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0);
                real_neg (real_of_num 2)])
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 0)]) [78];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); (real_of_num 0);
                real_neg (real_of_num 2)])
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))]) [79];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                sqrt (real_of_num 2)])
               (vector
               [(real_of_num 2); sqrt (real_of_num 2);
                real_neg (sqrt (real_of_num 2))]) [80];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                sqrt (real_of_num 2)])
               (vector
               [sqrt (real_of_num 2); (real_of_num 2); (real_of_num 0)]) [81];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                sqrt (real_of_num 2)])
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 2)]) [82];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                sqrt (real_of_num 2)])
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 0);
                (real_of_num 2)]) [83];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                (real_of_num 0)])
               (vector
               [sqrt (real_of_num 2); (real_of_num 2);
                sqrt (real_of_num 2)]) [84];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                (real_of_num 0)])
               (vector
               [sqrt (real_of_num 2); (real_of_num 2); (real_of_num 0)]) [85];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                (real_of_num 0)])
               (vector
               [sqrt (real_of_num 2); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))]) [86];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                (real_of_num 0)])
               (vector
               [(real_of_num 0); (real_of_num 0); (real_of_num 2)]) [87];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                real_neg (sqrt (real_of_num 2))])
               (vector
               [(real_of_num 2); sqrt (real_of_num 2);
                sqrt (real_of_num 2)]) [88];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                real_neg (sqrt (real_of_num 2))])
               (vector
               [sqrt (real_of_num 2); (real_of_num 2); (real_of_num 0)]) [89];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                real_neg (sqrt (real_of_num 2))])
               (vector
               [sqrt (real_of_num 2); (real_of_num 0); (real_of_num 2)]) [90];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                real_neg (sqrt (real_of_num 2))])
               (vector
               [(real_of_num 0); (real_of_num 2);
                real_neg (real_of_num 2)]) [91];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); real_neg (real_of_num 2);
                (real_of_num 0)])
               (vector
               [(real_of_num 2); (real_of_num 2); (real_of_num 0)]) [92];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); real_neg (real_of_num 2);
                (real_of_num 0)])
               (vector
               [sqrt (real_of_num 2); sqrt (real_of_num 2);
                (real_of_num 2)]) [93];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); real_neg (real_of_num 2);
                (real_of_num 0)])
               (vector
               [(real_of_num 0); (real_of_num 0); (real_of_num 2)]) [94];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 2); real_neg (real_of_num 2);
                (real_of_num 0)])
               (vector
               [real_neg (sqrt (real_of_num 2));
                real_neg (sqrt (real_of_num 2)); (real_of_num 2)]) [95];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); (real_of_num 2);
                sqrt (real_of_num 2)])
               (vector
               [(real_of_num 2); (real_of_num 0);
                real_neg (real_of_num 2)]) [96];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); (real_of_num 2);
                sqrt (real_of_num 2)])
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                (real_of_num 0)]) [97];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); (real_of_num 2);
                sqrt (real_of_num 2)])
               (vector
               [(real_of_num 0); real_neg (sqrt (real_of_num 2));
                (real_of_num 2)]) [98];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); (real_of_num 2);
                sqrt (real_of_num 2)])
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))]) [99];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); (real_of_num 2); (real_of_num 0)])
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                sqrt (real_of_num 2)]) [100];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); (real_of_num 2); (real_of_num 0)])
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                (real_of_num 0)]) [101];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); (real_of_num 2); (real_of_num 0)])
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                real_neg (sqrt (real_of_num 2))]) [102];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); (real_of_num 2); (real_of_num 0)])
               (vector
               [(real_of_num 0); (real_of_num 0); (real_of_num 2)]) [103];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))])
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 2)]) [104];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))])
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                (real_of_num 0)]) [105];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))])
               (vector
               [(real_of_num 0); sqrt (real_of_num 2); (real_of_num 2)]) [106];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))])
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                sqrt (real_of_num 2)]) [107];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); sqrt (real_of_num 2);
                (real_of_num 2)])
               (vector
               [(real_of_num 2); (real_of_num 0);
                real_neg (sqrt (real_of_num 2))]) [108];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); sqrt (real_of_num 2);
                (real_of_num 2)])
               (vector
               [(real_of_num 2); real_neg (real_of_num 2);
                (real_of_num 0)]) [109];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); sqrt (real_of_num 2);
                (real_of_num 2)])
               (vector
               [(real_of_num 0); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))]) [110];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); sqrt (real_of_num 2);
                (real_of_num 2)])
               (vector
               [real_neg (sqrt (real_of_num 2));
                real_neg (sqrt (real_of_num 2)); (real_of_num 2)]) [111];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); (real_of_num 0); (real_of_num 2)])
               (vector
               [(real_of_num 2); sqrt (real_of_num 2);
                real_neg (sqrt (real_of_num 2))]) [112];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); (real_of_num 0); (real_of_num 2)])
               (vector
               [(real_of_num 2); (real_of_num 0);
                real_neg (sqrt (real_of_num 2))]) [113];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); (real_of_num 0); (real_of_num 2)])
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                real_neg (sqrt (real_of_num 2))]) [114];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); (real_of_num 0); (real_of_num 2)])
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 0)]) [115];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); real_neg (sqrt (real_of_num 2));
                (real_of_num 2)])
               (vector
               [(real_of_num 2); (real_of_num 2); (real_of_num 0)]) [116];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); real_neg (sqrt (real_of_num 2));
                (real_of_num 2)])
               (vector
               [(real_of_num 2); (real_of_num 0);
                real_neg (sqrt (real_of_num 2))]) [117];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); real_neg (sqrt (real_of_num 2));
                (real_of_num 2)])
               (vector
               [(real_of_num 0); (real_of_num 2); sqrt (real_of_num 2)]) [118];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [sqrt (real_of_num 2); real_neg (sqrt (real_of_num 2));
                (real_of_num 2)])
               (vector
               [real_neg (sqrt (real_of_num 2)); sqrt (real_of_num 2);
                (real_of_num 2)]) [119];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 2)])
               (vector
               [(real_of_num 2); sqrt (real_of_num 2);
                real_neg (sqrt (real_of_num 2))]) [120];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 2)])
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 0)]) [121];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 2)])
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                sqrt (real_of_num 2)]) [122];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 2)])
               (vector
               [(real_of_num 0); (real_of_num 2);
                real_neg (real_of_num 2)]) [123];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2); sqrt (real_of_num 2)])
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 0)]) [124];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2); sqrt (real_of_num 2)])
               (vector
               [sqrt (real_of_num 2); real_neg (sqrt (real_of_num 2));
                (real_of_num 2)]) [125];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2); sqrt (real_of_num 2)])
               (vector
               [(real_of_num 0); real_neg (sqrt (real_of_num 2));
                (real_of_num 2)]) [126];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2); sqrt (real_of_num 2)])
               (vector
               [real_neg (sqrt (real_of_num 2));
                real_neg (sqrt (real_of_num 2)); (real_of_num 2)]) [127];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 2)]) [128];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
               (vector
               [(real_of_num 2); (real_of_num 0); sqrt (real_of_num 2)]) [129];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 0)]) [130];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
               (vector
               [(real_of_num 2); (real_of_num 0);
                real_neg (sqrt (real_of_num 2))]) [131];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
               (vector
               [(real_of_num 2); (real_of_num 0);
                real_neg (real_of_num 2)]) [132];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
               (vector
               [sqrt (real_of_num 2); (real_of_num 0); (real_of_num 2)]) [133];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
               (vector
               [(real_of_num 0); (real_of_num 0); (real_of_num 2)]) [134];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 0)])
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 0);
                (real_of_num 2)]) [135];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))])
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 0)]) [136];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))])
               (vector
               [sqrt (real_of_num 2); sqrt (real_of_num 2);
                (real_of_num 2)]) [137];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))])
               (vector
               [(real_of_num 0); sqrt (real_of_num 2); (real_of_num 2)]) [138];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))])
               (vector
               [real_neg (sqrt (real_of_num 2)); sqrt (real_of_num 2);
                (real_of_num 2)]) [139];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2);
                real_neg (real_of_num 2)])
               (vector
               [(real_of_num 2); sqrt (real_of_num 2);
                sqrt (real_of_num 2)]) [140];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2);
                real_neg (real_of_num 2)])
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 0)]) [141];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2);
                real_neg (real_of_num 2)])
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                real_neg (sqrt (real_of_num 2))]) [142];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 2);
                real_neg (real_of_num 2)])
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 2)]) [143];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); sqrt (real_of_num 2); (real_of_num 2)])
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 0)]) [144];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); sqrt (real_of_num 2); (real_of_num 2)])
               (vector
               [sqrt (real_of_num 2); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))]) [145];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); sqrt (real_of_num 2); (real_of_num 2)])
               (vector
               [(real_of_num 0); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))]) [146];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); sqrt (real_of_num 2); (real_of_num 2)])
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))]) [147];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
               (vector
               [(real_of_num 2); (real_of_num 2); (real_of_num 0)]) [148];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
               (vector
               [(real_of_num 2); sqrt (real_of_num 2); (real_of_num 0)]) [149];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 0)]) [150];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                (real_of_num 0)]) [151];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
               (vector
               [(real_of_num 2); real_neg (real_of_num 2);
                (real_of_num 0)]) [152];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
               (vector
               [sqrt (real_of_num 2); (real_of_num 2); (real_of_num 0)]) [153];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 0)]) [154];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); (real_of_num 0); (real_of_num 2)])
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                (real_of_num 0)]) [155];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); real_neg (sqrt (real_of_num 2));
                (real_of_num 2)])
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 0)]) [156];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); real_neg (sqrt (real_of_num 2));
                (real_of_num 2)])
               (vector
               [sqrt (real_of_num 2); (real_of_num 2);
                sqrt (real_of_num 2)]) [157];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); real_neg (sqrt (real_of_num 2));
                (real_of_num 2)])
               (vector
               [(real_of_num 0); (real_of_num 2); sqrt (real_of_num 2)]) [158];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [(real_of_num 0); real_neg (sqrt (real_of_num 2));
                (real_of_num 2)])
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                sqrt (real_of_num 2)]) [159];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                sqrt (real_of_num 2)])
               (vector
               [(real_of_num 2); sqrt (real_of_num 2); (real_of_num 0)]) [160];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                sqrt (real_of_num 2)])
               (vector
               [(real_of_num 2); (real_of_num 0); (real_of_num 2)]) [161];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                sqrt (real_of_num 2)])
               (vector
               [sqrt (real_of_num 2); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))]) [162];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                sqrt (real_of_num 2)])
               (vector
               [(real_of_num 0); real_neg (sqrt (real_of_num 2));
                (real_of_num 2)]) [163];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                (real_of_num 0)])
               (vector
               [(real_of_num 2); sqrt (real_of_num 2);
                sqrt (real_of_num 2)]) [164];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                (real_of_num 0)])
               (vector
               [(real_of_num 2); sqrt (real_of_num 2); (real_of_num 0)]) [165];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                (real_of_num 0)])
               (vector
               [(real_of_num 2); sqrt (real_of_num 2);
                real_neg (sqrt (real_of_num 2))]) [166];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                (real_of_num 0)])
               (vector
               [(real_of_num 0); (real_of_num 0); (real_of_num 2)]) [167];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))])
               (vector
               [(real_of_num 2); sqrt (real_of_num 2); (real_of_num 0)]) [168];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))])
               (vector
               [(real_of_num 2); (real_of_num 0);
                real_neg (real_of_num 2)]) [169];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))])
               (vector
               [sqrt (real_of_num 2); (real_of_num 2);
                sqrt (real_of_num 2)]) [170];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))])
               (vector
               [(real_of_num 0); sqrt (real_of_num 2); (real_of_num 2)]) [171];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2)); sqrt (real_of_num 2);
                (real_of_num 2)])
               (vector
               [(real_of_num 2); (real_of_num 2); (real_of_num 0)]) [172];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2)); sqrt (real_of_num 2);
                (real_of_num 2)])
               (vector
               [(real_of_num 2); (real_of_num 0); sqrt (real_of_num 2)]) [173];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2)); sqrt (real_of_num 2);
                (real_of_num 2)])
               (vector
               [sqrt (real_of_num 2); real_neg (sqrt (real_of_num 2));
                (real_of_num 2)]) [174];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2)); sqrt (real_of_num 2);
                (real_of_num 2)])
               (vector
               [(real_of_num 0); (real_of_num 2);
                real_neg (sqrt (real_of_num 2))]) [175];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 0);
                (real_of_num 2)])
               (vector
               [(real_of_num 2); sqrt (real_of_num 2);
                sqrt (real_of_num 2)]) [176];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 0);
                (real_of_num 2)])
               (vector
               [(real_of_num 2); (real_of_num 0); sqrt (real_of_num 2)]) [177];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 0);
                (real_of_num 2)])
               (vector
               [(real_of_num 2); real_neg (sqrt (real_of_num 2));
                sqrt (real_of_num 2)]) [178];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2)); (real_of_num 0);
                (real_of_num 2)])
               (vector
               [(real_of_num 0); (real_of_num 2); (real_of_num 0)]) [179];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2));
                real_neg (sqrt (real_of_num 2)); (real_of_num 2)])
               (vector
               [(real_of_num 2); (real_of_num 0); sqrt (real_of_num 2)]) [180];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2));
                real_neg (sqrt (real_of_num 2)); (real_of_num 2)])
               (vector
               [(real_of_num 2); real_neg (real_of_num 2);
                (real_of_num 0)]) [181];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2));
                real_neg (sqrt (real_of_num 2)); (real_of_num 2)])
               (vector
               [sqrt (real_of_num 2); sqrt (real_of_num 2);
                (real_of_num 2)]) [182];
        assume (orthogonal :real^3->real^3->bool)
               (vector
               [real_neg (sqrt (real_of_num 2));
                real_neg (sqrt (real_of_num 2)); (real_of_num 2)])
               (vector
               [(real_of_num 0); (real_of_num 2); sqrt (real_of_num 2)]) [183];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (KOCHEN_SPECKER_TAC [] []),4,3,38,37,36,35,34,33,32,31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,183,182,181,180,179,178,177,176,175,174,173,172,171,170,169,168,167,166,165,164,163,162,161,160,159,158,157,156,155,154,153,152,151,150,149,148,147,146,145,144,143,142,141,140,139,138,137,136,135,134,133,132,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,113,112,111,110,109,108,107,106,105,104,103,102,101,100,99,98,97,96,95,94,93,92,91,90,89,88,87,86,85,84,83,82,81,80,79,78,77,76,75,74,73,72,71,70,69,68,67,66,65,64,63,62,61,60,59,58,57,56,55,54,53,52,51,50,49,48,47,46,45,44,43,42,41,40;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY ((o) ASSUME_TAC PROVE_ORTHOGONAL) opairs),4,3,38,37,36,35,34,33,32,31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,39;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MAP_EVERY ((o) ASSUME_TAC PROVE_NONTRIVIAL) points),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let NONTRIVIAL_CROSS = Miz3_inline.prove
 (`!x y. orthogonal x y /\ ~(x = vec 0) /\ ~(y = vec 0)
         ==> ~(x cross y = vec 0)`,
  ("@binding:Tutorial/all.ml:1755:4:NONTRIVIAL_CROSS:0", {miz|forall x y.
    orthogonal x y /\ ~(x = vec 0) /\ ~(y = vec 0)
    ==> ~(x cross y = vec 0) by (REWRITE_TAC [GSYM DOT_EQ_0] THEN VEC3_TAC);
|miz}));;

let KOCHEN_SPECKER_PARADOX = Miz3_inline.prove
 (`~(?spin:real^3->num.
        !x y z. ~(x = vec 0) /\ ~(y = vec 0) /\ ~(z = vec 0) /\
                orthogonal x y /\ orthogonal x z /\ orthogonal y z
                ==> (spin x = 0) /\ (spin y = 1) /\ (spin z = 1) \/
                    (spin x = 1) /\ (spin y = 0) /\ (spin z = 1) \/
                    (spin x = 1) /\ (spin y = 1) /\ (spin z = 0))`,
  ("@binding:Tutorial/all.ml:1760:4:KOCHEN_SPECKER_PARADOX:0", {miz|~(exists spin.
      forall x y z.
          ~(x = (vec :num->real^3) 0) /\
          ~(y = (vec :num->real^3) 0) /\
          ~(z = (vec :num->real^3) 0) /\
          orthogonal x y /\
          orthogonal x z /\
          orthogonal y z
          ==> spin x = 0 /\ spin y = 1 /\ spin z = 1 \/
              spin x = 1 /\ spin y = 0 /\ spin z = 1 \/
              spin x = 1 /\ spin y = 1 /\ spin z = 0)
proof
  now [sufficient]
    let spin be real^3->num;
    assume forall x y z.
        ~(x = vec 0) /\
        ~(y = vec 0) /\
        ~(z = vec 0) /\
        orthogonal x y /\
        orthogonal x z /\
        orthogonal y z
        ==> spin x = 0 /\ spin y = 1 /\ spin z = 1 \/
            spin x = 1 /\ spin y = 0 /\ spin z = 1 \/
            spin x = 1 /\ spin y = 1 /\ spin z = 0 [hyp];
    thus false
    proof
      (forall x y.
           ~(x = vec 0) /\ ~(y = vec 0) /\ orthogonal x y /\ ~(spin x = 1)
           ==> spin y = 1) /\
      (forall x y z.
           ~(x = vec 0) /\
           ~(y = vec 0) /\
           ~(z = vec 0) /\
           orthogonal x y /\
           orthogonal x z /\
           orthogonal y z /\
           spin x = 1 /\
           spin y = 1
           ==> ~(spin z = 1)) [sufficient3]
      proof
        thus forall x y.
            ~(x = vec 0) /\ ~(y = vec 0) /\ orthogonal x y /\ ~(spin x = 1)
            ==> spin y = 1
        proof
          now [sufficient8]
            let x y be real^3;
            thus (forall z.
                 ~(x = vec 0) /\
                 ~(y = vec 0) /\
                 ~(z = vec 0) /\
                 orthogonal x y /\
                 orthogonal x z /\
                 orthogonal y z
                 ==> spin x = 0 /\ spin y = 1 /\ spin z = 1 \/
                     spin x = 1 /\ spin y = 0 /\ spin z = 1 \/
                     spin x = 1 /\ spin y = 1 /\ spin z = 0)
            ==> ~(x = vec 0) /\ ~(y = vec 0) /\ orthogonal x y /\ ~(spin x = 1)
            ==> spin y = 1
            proof
              now [sufficient9]
                assume ~(x = vec 0) [hyp10];
                assume ~(y = vec 0) [hyp11];
                assume orthogonal x y [hyp12];
                assume ~(spin x = 1) [hyp13];
                thus (forall z.
                     ~(x = vec 0) /\
                     ~(y = vec 0) /\
                     ~(z = vec 0) /\
                     orthogonal x y /\
                     orthogonal x z /\
                     orthogonal y z
                     ==> spin x = 0 /\ spin y = 1 /\ spin z = 1 \/
                         spin x = 1 /\ spin y = 0 /\ spin z = 1 \/
                         spin x = 1 /\ spin y = 1 /\ spin z = 0)
                ==> spin y = 1 by ASM_MESON_TAC
                  [ARITH_RULE `~(1 = 0)`; NONTRIVIAL_CROSS; ORTHOGONAL_CROSS], hyp10, hyp11, hyp12, hyp13;
              end;
            qed by DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th)), sufficient9;
          end;
          (forall x y z.
               ~(x = vec 0) /\
               ~(y = vec 0) /\
               ~(z = vec 0) /\
               orthogonal x y /\
               orthogonal x z /\
               orthogonal y z
               ==> spin x = 0 /\ spin y = 1 /\ spin z = 1 \/
                   spin x = 1 /\ spin y = 0 /\ spin z = 1 \/
                   spin x = 1 /\ spin y = 1 /\ spin z = 0)
          ==> (forall x y.
                   ~(x = vec 0) /\
                   ~(y = vec 0) /\
                   orthogonal x y /\
                   ~(spin x = 1)
                   ==> spin y = 1) [sufficient7] by REPEAT (then_ (MATCH_MP_TAC MONO_FORALL) GEN_TAC), sufficient8;
        qed by MATCH_MP_TAC, sufficient7, hyp;
        thus forall x y z.
            ~(x = vec 0) /\
            ~(y = vec 0) /\
            ~(z = vec 0) /\
            orthogonal x y /\
            orthogonal x z /\
            orthogonal y z /\
            spin x = 1 /\
            spin y = 1
            ==> ~(spin z = 1)
        proof
          now [sufficient5]
            let x y z be real^3;
            thus (~(x = vec 0) /\
             ~(y = vec 0) /\
             ~(z = vec 0) /\
             orthogonal x y /\
             orthogonal x z /\
             orthogonal y z
             ==> spin x = 0 /\ spin y = 1 /\ spin z = 1 \/
                 spin x = 1 /\ spin y = 0 /\ spin z = 1 \/
                 spin x = 1 /\ spin y = 1 /\ spin z = 0)
            ==> ~(x = vec 0) /\
                ~(y = vec 0) /\
                ~(z = vec 0) /\
                orthogonal x y /\
                orthogonal x z /\
                orthogonal y z /\
                spin x = 1 /\
                spin y = 1
            ==> ~(spin z = 1)
            proof
              now [sufficient6]
                assume ~(x = vec 0) [hyp2];
                assume ~(y = vec 0) [hyp3];
                assume ~(z = vec 0) [hyp4];
                assume orthogonal x y [hyp5];
                assume orthogonal x z [hyp6];
                assume orthogonal y z [hyp7];
                assume spin x = 1 [hyp8];
                assume spin y = 1 [hyp9];
                thus (~(x = vec 0) /\
                 ~(y = vec 0) /\
                 ~(z = vec 0) /\
                 orthogonal x y /\
                 orthogonal x z /\
                 orthogonal y z
                 ==> spin x = 0 /\ spin y = 1 /\ spin z = 1 \/
                     spin x = 1 /\ spin y = 0 /\ spin z = 1 \/
                     spin x = 1 /\ spin y = 1 /\ spin z = 0)
                ==> ~(spin z = 1) by ASM_MESON_TAC
                  [ARITH_RULE `~(1 = 0)`; NONTRIVIAL_CROSS; ORTHOGONAL_CROSS], hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9;
              end;
            qed by DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th)), sufficient6;
          end;
          (forall x y z.
               ~(x = vec 0) /\
               ~(y = vec 0) /\
               ~(z = vec 0) /\
               orthogonal x y /\
               orthogonal x z /\
               orthogonal y z
               ==> spin x = 0 /\ spin y = 1 /\ spin z = 1 \/
                   spin x = 1 /\ spin y = 0 /\ spin z = 1 \/
                   spin x = 1 /\ spin y = 1 /\ spin z = 0)
          ==> (forall x y z.
                   ~(x = vec 0) /\
                   ~(y = vec 0) /\
                   ~(z = vec 0) /\
                   orthogonal x y /\
                   orthogonal x z /\
                   orthogonal y z /\
                   spin x = 1 /\
                   spin y = 1
                   ==> ~(spin z = 1)) [sufficient4] by REPEAT (then_ (MATCH_MP_TAC MONO_FORALL) GEN_TAC), sufficient5;
        qed by MATCH_MP_TAC, sufficient4, hyp;
      end;
      ((forall x y.
            ~(x = vec 0) /\
            ~(y = vec 0) /\
            orthogonal x y /\
            ~(\x. spin x = 1) x
            ==> (\x. spin x = 1) y) /\
       (forall x y z.
            ~(x = vec 0) /\
            ~(y = vec 0) /\
            ~(z = vec 0) /\
            orthogonal x y /\
            orthogonal x z /\
            orthogonal y z /\
            (\x. spin x = 1) x /\
            (\x. spin x = 1) y
            ==> ~(\x. spin x = 1) z)
       ==> false)
      ==> false [sufficient2] by ASM_REWRITE_TAC [], hyp, sufficient3;
    qed by MP_TAC (SPEC `\x:real^3. spin(x) = 1` KOCHEN_SPECKER_LEMMA), hyp, sufficient2;
  end;
qed by REPEAT STRIP_TAC, sufficient;
|miz}));;

(* ========================================================================= *)
(* Defining new types                                                        *)
(* ========================================================================= *)

let direction_tybij = new_type_definition "direction" ("mk_dir","dest_dir")
 (MESON[LEMMA_0] `?x:real^3. ~(x = vec 0)`);;

parse_as_infix("||",(11,"right"));;
parse_as_infix("_|_",(11,"right"));;

let perpdir = new_definition
 `x _|_ y <=> orthogonal (dest_dir x) (dest_dir y)`;;

let pardir = new_definition
 `x || y <=> (dest_dir x) cross (dest_dir y) = vec 0`;;

let DIRECTION_CLAUSES = Miz3_inline.prove
 (`((!x. P(dest_dir x)) <=> (!x. ~(x = vec 0) ==> P x)) /\
   ((?x. P(dest_dir x)) <=> (?x. ~(x = vec 0) /\ P x))`,
  ("@binding:Tutorial/all.ml:1790:4:DIRECTION_CLAUSES:0", {miz|parameter P be real^3->bool;
((forall x. P (dest_dir x)) <=> (forall x. ~(x = vec 0) ==> P x)) /\
((exists x. P (dest_dir x)) <=> (exists x. ~(x = vec 0) /\ P x)) by MESON_TAC [direction_tybij];
|miz}));;

let [PARDIR_REFL; PARDIR_SYM; PARDIR_TRANS] = [(Miz3_inline.theorem "@binding:Tutorial/all.ml:1795:5:PARDIR_REFL:0" {miz|!x. x || x [1]
proof
  (!x. ~(x = vec 0) ==> x cross x = vec 0) /\
  (!x.
       ~(x = vec 0)
       ==> (!y.
                ~(y = vec 0)
                ==> (x cross y = vec 0) = y cross x = vec 0)) /\
  (!x.
       ~(x = vec 0)
       ==> (!y.
                ~(y = vec 0)
                ==> (!z.
                         ~(z = vec 0)
                         ==> x cross y = vec 0 /\ y cross z = vec 0
                         ==> x cross z = vec 0))) [2] by VEC3_TAC;
  (!x. x || x) /\
  (!x y. (x || y) = (y || x)) /\
  (!x y z. x || y /\ y || z ==> x || z) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [pardir; DIRECTION_CLAUSES]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!x. x || x) /\\\n   (!x y. x || y <=> y || x) /\\\n   (!x y z. x || y /\\ y || z ==> x || z)") (fun th -> ACCEPT_TAC (List.nth (CONJUNCTS th) 0))),3;
|miz});(Miz3_inline.theorem "@binding:Tutorial/all.ml:1795:18:PARDIR_SYM:0" {miz|!x y. (x || y) = (y || x) [1]
proof
  (!x. ~(x = vec 0) ==> x cross x = vec 0) /\
  (!x.
       ~(x = vec 0)
       ==> (!y.
                ~(y = vec 0)
                ==> (x cross y = vec 0) = y cross x = vec 0)) /\
  (!x.
       ~(x = vec 0)
       ==> (!y.
                ~(y = vec 0)
                ==> (!z.
                         ~(z = vec 0)
                         ==> x cross y = vec 0 /\ y cross z = vec 0
                         ==> x cross z = vec 0))) [2] by VEC3_TAC;
  (!x. x || x) /\
  (!x y. (x || y) = (y || x)) /\
  (!x y z. x || y /\ y || z ==> x || z) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [pardir; DIRECTION_CLAUSES]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!x. x || x) /\\\n   (!x y. x || y <=> y || x) /\\\n   (!x y z. x || y /\\ y || z ==> x || z)") (fun th -> ACCEPT_TAC (List.nth (CONJUNCTS th) 1))),3;
|miz});(Miz3_inline.theorem "@binding:Tutorial/all.ml:1795:30:PARDIR_TRANS:0" {miz|!x y z. x || y /\ y || z ==> x || z [1]
proof
  (!x. ~(x = vec 0) ==> x cross x = vec 0) /\
  (!x.
       ~(x = vec 0)
       ==> (!y.
                ~(y = vec 0)
                ==> (x cross y = vec 0) = y cross x = vec 0)) /\
  (!x.
       ~(x = vec 0)
       ==> (!y.
                ~(y = vec 0)
                ==> (!z.
                         ~(z = vec 0)
                         ==> x cross y = vec 0 /\ y cross z = vec 0
                         ==> x cross z = vec 0))) [2] by VEC3_TAC;
  (!x. x || x) /\
  (!x y. (x || y) = (y || x)) /\
  (!x y z. x || y /\ y || z ==> x || z) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [pardir; DIRECTION_CLAUSES]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!x. x || x) /\\\n   (!x y. x || y <=> y || x) /\\\n   (!x y z. x || y /\\ y || z ==> x || z)") (fun th -> ACCEPT_TAC (List.nth (CONJUNCTS th) 2))),3;
|miz})];;

let DIRECTION_AXIOM_1 = Miz3_inline.prove
 (`!p p'. ~(p || p') ==> ?l. p _|_ l /\ p' _|_ l /\
                             !l'. p _|_ l' /\ p' _|_ l' ==> l' || l`,
  ("@binding:Tutorial/all.ml:1801:4:DIRECTION_AXIOM_1:0", {miz|!p p'.
    ~(p || p')
    ==> (?l.
             p _|_ l /\
             p' _|_ l /\
             (!l'. p _|_ l' /\ p' _|_ l' ==> l' || l)) [1]
proof
  !p p'.
      ~(p cross p' = vec 0)
      ==> ~(p' = vec 0)
      ==> ~(p = vec 0)
      ==> (?l.
               ~(l = vec 0) /\
               orthogonal p l /\
               orthogonal p' l /\
               (!l'.
                    ~(l' = vec 0)
                    ==> orthogonal p l' /\ orthogonal p' l'
                    ==> l' cross l = vec 0)) [2]
  proof
    let p p' be real^3;
    assume ~(p cross p' = vec 0) [3];
    assume ~(p' = vec 0) [4];
    assume ~(p = vec 0) [5];
    ~(p cross p' = vec 0) /\ ~(p' = vec 0) /\ ~(p = vec 0)
    ==> (!w.
    ~(w = vec 0) /\ orthogonal p w /\ orthogonal p' w
    ==> ~(w = vec 0) /\
       orthogonal p w /\
       orthogonal p' w /\
       (!l'.
            ~(l' = vec 0)
            ==> orthogonal p l' /\ orthogonal p' l'
            ==> l' cross w = vec 0)) [6] from VEC3_TAC;
    !w.
    ~(w = vec 0) /\ orthogonal p w /\ orthogonal p' w
    ==> ~(w = vec 0) /\
    orthogonal p w /\
    orthogonal p' w /\
    (!l'.
       ~(l' = vec 0)
       ==> orthogonal p l' /\ orthogonal p' l'
       ==> l' cross w = vec 0) [7]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),5,4,3,6;
    (?w. ~(w = vec 0) /\ orthogonal p w /\ orthogonal p' w)
    ==> (?l.
    ~(l = vec 0) /\
    orthogonal p l /\
    orthogonal p' l /\
    (!l'.
        ~(l' = vec 0)
        ==> orthogonal p l' /\ orthogonal p' l'
        ==> l' cross l = vec 0)) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),5,4,3,7;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (SPECL [parse_term "p:real^3"; parse_term "p':real^3"] NORMAL_EXISTS)),5,4,3,8;
  !p.
      ~(p = vec 0)
      ==> (!p'.
               ~(p' = vec 0)
               ==> ~(p cross p' = vec 0)
               ==> (?l.
                        ~(l = vec 0) /\
                        orthogonal p l /\
                        orthogonal p' l /\
                        (!l'.
                             ~(l' = vec 0)
                             ==> orthogonal p l' /\ orthogonal p' l'
                             ==> l' cross l = vec 0))) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [perpdir; pardir; DIRECTION_CLAUSES]),9;
|miz}));;

let DIRECTION_AXIOM_2 = Miz3_inline.prove
 (`!l l'. ?p. p _|_ l /\ p _|_ l'`,
  ("@binding:Tutorial/all.ml:1809:4:DIRECTION_AXIOM_2:0", {miz|forall l l'. exists p. p _|_ l /\ p _|_ l' by (REWRITE_TAC [perpdir; DIRECTION_CLAUSES] THEN MESON_TAC [NORMAL_EXISTS; ORTHOGONAL_SYM]);
|miz}));;

let DIRECTION_AXIOM_3 = Miz3_inline.prove
 (`?p p' p''.
        ~(p || p') /\ ~(p' || p'') /\ ~(p || p'') /\
        ~(?l. p _|_ l /\ p' _|_ l /\ p'' _|_ l)`,
  ("@binding:Tutorial/all.ml:1814:4:DIRECTION_AXIOM_3:0", {miz|exists p p' p''.
    ~(p || p') /\
    ~(p' || p'') /\
    ~(p || p'') /\
    ~(exists l. p _|_ l /\ p' _|_ l /\ p'' _|_ l)
proof
  ~((basis :num->real^3) 1 cross (basis :num->real^3) 2 = vec 0) /\
  ~((basis :num->real^3) 2 cross (basis :num->real^3) 3 = vec 0) /\
  ~((basis :num->real^3) 1 cross (basis :num->real^3) 3 = vec 0) /\
  ~(exists l.
        ~(l = vec 0) /\
        orthogonal ((basis :num->real^3) 1) l /\
        orthogonal ((basis :num->real^3) 2) l /\
        orthogonal ((basis :num->real^3) 3) l) [sufficient2] by VEC3_TAC;
  exists p.
      ~(p = vec 0) /\
      (exists p'.
           ~(p' = vec 0) /\
           (exists p''.
                ~(p'' = vec 0) /\
                ~(p cross p' = vec 0) /\
                ~(p' cross p'' = vec 0) /\
                ~(p cross p'' = vec 0) /\
                ~(exists l.
                      ~(l = vec 0) /\
                      orthogonal p l /\
                      orthogonal p' l /\
                      orthogonal p'' l))) [sufficient] by MAP_EVERY (fun t -> then_ (EXISTS_TAC t) (REWRITE_TAC [LEMMA_0]))
    [`basis 1 :real^3`;
    `basis 2 : real^3`;
    `basis 3 :real^3`], sufficient2;
qed by REWRITE_TAC [perpdir; pardir; DIRECTION_CLAUSES], sufficient;
|miz}));;

let CROSS_0 = (Miz3_inline.theorem "@binding:Tutorial/all.ml:1823:4:CROSS_0:0" {miz|parameter x be real^3;
x cross vec 0 = vec 0 /\ vec 0 cross x = vec 0 by VEC3_RULE;
|miz});;

let DIRECTION_AXIOM_4_WEAK = Miz3_inline.prove
 (`!l. ?p p'. ~(p || p') /\ p _|_ l /\ p' _|_ l`,
  ("@binding:Tutorial/all.ml:1825:4:DIRECTION_AXIOM_4_WEAK:0", {miz|forall l. exists p p'. ~(p || p') /\ p _|_ l /\ p' _|_ l
proof
  forall l.
      ~(l = vec 0)
      ==> (exists p.
               ~(p = vec 0) /\
               (exists p'.
                    ~(p' = vec 0) /\
                    ~(p cross p' = vec 0) /\
                    orthogonal p l /\
                    orthogonal p' l)) [sufficient]
  proof
    let l be real^3;
    assume ~(l = vec 0) [hyp];
    orthogonal (l cross basis 1) l /\
    orthogonal (l cross basis 2) l /\
    ~((l cross basis 1) cross l cross basis 2 = vec 0) \/
    orthogonal (l cross basis 1) l /\
    orthogonal (l cross basis 3) l /\
    ~((l cross basis 1) cross l cross basis 3 = vec 0) \/
    orthogonal (l cross basis 2) l /\
    orthogonal (l cross basis 3) l /\
    ~((l cross basis 2) cross l cross basis 3 = vec 0) [first]
    proof
      ~(l = vec 0)
      ==> orthogonal (l cross basis 1) l /\
          orthogonal (l cross basis 2) l /\
          ~((l cross basis 1) cross l cross basis 2 = vec 0) \/
          orthogonal (l cross basis 1) l /\
          orthogonal (l cross basis 3) l /\
          ~((l cross basis 1) cross l cross basis 3 = vec 0) \/
          orthogonal (l cross basis 2) l /\
          orthogonal (l cross basis 3) l /\
          ~((l cross basis 2) cross l cross basis 3 = vec 0) [sufficient2] by VEC3_TAC;
    qed by MATCH_MP_TAC, sufficient2, hyp;
    orthogonal (l cross basis 1) l /\
    orthogonal (l cross basis 2) l /\
    ~((l cross basis 1) cross l cross basis 2 = vec 0) \/
    orthogonal (l cross basis 1) l /\
    orthogonal (l cross basis 3) l /\
    ~((l cross basis 1) cross l cross basis 3 = vec 0) \/
    orthogonal (l cross basis 2) l /\
    orthogonal (l cross basis 3) l /\
    ~((l cross basis 2) cross l cross basis 3 = vec 0)
    ==> (exists p.
             ~(p = vec 0) /\
             (exists p'.
                  ~(p' = vec 0) /\
                  ~(p cross p' = vec 0) /\
                  orthogonal p l /\
                  orthogonal p' l)) [second] by MESON_TAC [CROSS_0], hyp;
  qed by SUBGOAL_THEN
    `orthogonal (l cross basis 1) l /\ orthogonal (l cross basis 2) l /\
      ~((l cross basis 1) cross (l cross basis 2) = vec 0) \/
      orthogonal (l cross basis 1) l /\ orthogonal (l cross basis 3) l /\
      ~((l cross basis 1) cross (l cross basis 3) = vec 0) \/
      orthogonal (l cross basis 2) l /\ orthogonal (l cross basis 3) l /\
      ~((l cross basis 2) cross (l cross basis 3) = vec 0)`
    MP_TAC, hyp, first, second;
qed by REWRITE_TAC [DIRECTION_CLAUSES; pardir; perpdir], sufficient;
|miz}));;

let ORTHOGONAL_COMBINE = Miz3_inline.prove
 (`!x a b. a _|_ x /\ b _|_ x /\ ~(a || b)
           ==> ?c. c _|_ x /\ ~(a || c) /\ ~(b || c)`,
  ("@binding:Tutorial/all.ml:1837:4:ORTHOGONAL_COMBINE:0", {miz|!x a b.
    a _|_ x /\ b _|_ x /\ ~(a || b)
    ==> (?c. c _|_ x /\ ~(a || c) /\ ~(b || c)) [1]
proof
  !x a b.
      ~(a cross b = vec 0)
      ==> orthogonal b x
      ==> orthogonal a x
      ==> ~(b = vec 0)
      ==> ~(a = vec 0)
      ==> ~(x = vec 0)
      ==> (?c.
               ~(c = vec 0) /\
               orthogonal c x /\
               ~(a cross c = vec 0) /\
               ~(b cross c = vec 0)) [2]
  proof
    let x a b be real^3;
    assume ~(a cross b = vec 0) [3];
    assume orthogonal b x [4];
    assume orthogonal a x [5];
    assume ~(b = vec 0) [6];
    assume ~(a = vec 0) [7];
    assume ~(x = vec 0) [8];
    ~(a cross b = vec 0) /\
    orthogonal b x /\
    orthogonal a x /\
    ~(b = vec 0) /\
    ~(a = vec 0) /\
    ~(x = vec 0)
    ==> ~(vector_add a b = vec 0) /\
    orthogonal (vector_add a b) x /\
    ~(a cross vector_add a b = vec 0) /\
    ~(b cross vector_add a b = vec 0) [9] from VEC3_TAC;
    ~(vector_add a b = vec 0) /\
    orthogonal (vector_add a b) x /\
    ~(a cross vector_add a b = vec 0) /\
    ~(b cross vector_add a b = vec 0) [10]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),8,7,6,5,4,3,9;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "a + b:real^3")),8,7,6,5,4,3,10;
  !x.
      ~(x = vec 0)
      ==> (!a.
               ~(a = vec 0)
               ==> (!b.
                        ~(b = vec 0)
                        ==> orthogonal a x /\
                            orthogonal b x /\
                            ~(a cross b = vec 0)
                        ==> (?c.
                                 ~(c = vec 0) /\
                                 orthogonal c x /\
                                 ~(a cross c = vec 0) /\
                                 ~(b cross c = vec 0)))) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [DIRECTION_CLAUSES; pardir; perpdir]),11;
|miz}));;

let DIRECTION_AXIOM_4 = Miz3_inline.prove
 (`!l. ?p p' p''. ~(p || p') /\ ~(p' || p'') /\ ~(p || p'') /\
                  p _|_ l /\ p' _|_ l /\ p'' _|_ l`,
  ("@binding:Tutorial/all.ml:1844:4:DIRECTION_AXIOM_4:0", {miz|!l. (exists p p' p''.
    ~(p || p') /\
    ~(p' || p'') /\
    ~(p || p'') /\
    p _|_ l /\
    p' _|_ l /\
    p'' _|_ l) by MESON_TAC [DIRECTION_AXIOM_4_WEAK; ORTHOGONAL_COMBINE];
|miz}));;

let line_tybij = define_quotient_type "line" ("mk_line","dest_line") `(||)`;;

let PERPDIR_WELLDEF = Miz3_inline.prove
 (`!x y x' y'. x || x' /\ y || y' ==> (x _|_ y <=> x' _|_ y')`,
  ("@binding:Tutorial/all.ml:1851:4:PERPDIR_WELLDEF:0", {miz|!x y x' y'. x || x' /\ y || y' ==> (x _|_ y) = (x' _|_ y') [1]
proof
  !x.
      ~(x = vec 0)
      ==> (!y.
               ~(y = vec 0)
               ==> (!x'.
                        ~(x' = vec 0)
                        ==> (!y'.
                                 ~(y' = vec 0)
                                 ==> x cross x' = vec 0 /\
                                     y cross y' = vec 0
                                 ==> orthogonal x y = orthogonal x' y'))) [2]
    by VEC3_TAC;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [perpdir; pardir; DIRECTION_CLAUSES]),2;
|miz}));;

let perpl,perpl_th =
  lift_function (snd line_tybij) (PARDIR_REFL,PARDIR_TRANS)
                "perpl" PERPDIR_WELLDEF;;

let line_lift_thm = lift_theorem line_tybij
 (PARDIR_REFL,PARDIR_SYM,PARDIR_TRANS) [perpl_th];;

let LINE_AXIOM_1 = (Miz3_inline.theorem "@binding:Tutorial/all.ml:1862:4:LINE_AXIOM_1:0" {miz|!p p'. (~(p = p')
==> (exists l.
         perpl p l /\
         perpl p' l /\
         (forall l'. perpl p l' /\ perpl p' l' ==> l' = l))) by line_lift_thm DIRECTION_AXIOM_1;
|miz});;
let LINE_AXIOM_2 = (Miz3_inline.theorem "@binding:Tutorial/all.ml:1863:4:LINE_AXIOM_2:0" {miz|forall l l'. exists p. perpl p l /\ perpl p l' by line_lift_thm DIRECTION_AXIOM_2;
|miz});;
let LINE_AXIOM_3 = (Miz3_inline.theorem "@binding:Tutorial/all.ml:1864:4:LINE_AXIOM_3:0" {miz|exists p p' p''.
    ~(p = p') /\
    ~(p' = p'') /\
    ~(p = p'') /\
    ~(exists l. perpl p l /\ perpl p' l /\ perpl p'' l) by line_lift_thm DIRECTION_AXIOM_3;
|miz});;
let LINE_AXIOM_4 = (Miz3_inline.theorem "@binding:Tutorial/all.ml:1865:4:LINE_AXIOM_4:0" {miz|!l. (exists p p' p''.
    ~(p = p') /\
    ~(p' = p'') /\
    ~(p = p'') /\
    perpl p l /\
    perpl p' l /\
    perpl p'' l) by line_lift_thm DIRECTION_AXIOM_4;
|miz});;

let point_tybij = new_type_definition "point" ("mk_point","dest_point")
 (Miz3_inline.prove(`?x:line. T`,("@binding:Tutorial/all.ml:1868:1:__miz3_local_70277:0", {miz|exists (x :line). true by REWRITE_TAC [];
|miz})));;

parse_as_infix("on",(11,"right"));;

let on = new_definition `p on l <=> perpl (dest_point p) l`;;

let POINT_CLAUSES = Miz3_inline.prove
 (`((p = p') <=> (dest_point p = dest_point p')) /\
   ((!p. P (dest_point p)) <=> (!l. P l)) /\
   ((?p. P (dest_point p)) <=> (?l. P l))`,
  ("@binding:Tutorial/all.ml:1874:4:POINT_CLAUSES:0", {miz|parameter p p' be point;
parameter P be line->bool;
(p = p' <=> dest_point p = dest_point p') /\
((forall p. P (dest_point p)) <=> (forall l. P l)) /\
((exists p. P (dest_point p)) <=> (exists l. P l)) by MESON_TAC [point_tybij];
|miz}));;

let POINT_TAC th = REWRITE_TAC[on; POINT_CLAUSES] THEN ACCEPT_TAC th;;

let AXIOM_1 = Miz3_inline.prove
 (`!p p'. ~(p = p') ==> ?l. p on l /\ p' on l /\
          !l'. p on l' /\ p' on l' ==> (l' = l)`,
  ("@binding:Tutorial/all.ml:1882:4:AXIOM_1:0", {miz|!p p'. (~(p = p')
==> (exists l.
         p on l /\
         p' on l /\
         (forall l'. p on l' /\ p' on l' ==> l' = l))) by POINT_TAC LINE_AXIOM_1;
|miz}));;

let AXIOM_2 = Miz3_inline.prove
 (`!l l'. ?p. p on l /\ p on l'`,
  ("@binding:Tutorial/all.ml:1887:4:AXIOM_2:0", {miz|forall l l'. exists p. p on l /\ p on l' by POINT_TAC LINE_AXIOM_2;
|miz}));;

let AXIOM_3 = Miz3_inline.prove
 (`?p p' p''. ~(p = p') /\ ~(p' = p'') /\ ~(p = p'') /\
    ~(?l. p on l /\ p' on l /\ p'' on l)`,
  ("@binding:Tutorial/all.ml:1891:4:AXIOM_3:0", {miz|exists p p' p''.
    ~(p = p') /\
    ~(p' = p'') /\
    ~(p = p'') /\
    ~(exists l. p on l /\ p' on l /\ p'' on l) by POINT_TAC LINE_AXIOM_3;
|miz}));;

let AXIOM_4 = Miz3_inline.prove
 (`!l. ?p p' p''. ~(p = p') /\ ~(p' = p'') /\ ~(p = p'') /\
    p on l /\ p' on l /\ p'' on l`,
  ("@binding:Tutorial/all.ml:1896:4:AXIOM_4:0", {miz|!l. (exists p p' p''.
    ~(p = p') /\
    ~(p' = p'') /\
    ~(p = p'') /\
    p on l /\
    p' on l /\
    p'' on l) by POINT_TAC LINE_AXIOM_4;
|miz}));;

(* ========================================================================= *)
(* Custom inference rules                                                    *)
(* ========================================================================= *)

let near_ring_axioms =
  `(!x. 0 + x = x) /\
   (!x. neg x + x = 0) /\
   (!x y z. (x + y) + z = x + y + z) /\
   (!x y z. (x * y) * z = x * y * z) /\
   (!x y z. (x + y) * z = (x * z) + (y * z))`;;

(**** Works eventually but takes a very long time
MESON[]
 `(!x. 0 + x = x) /\
  (!x. neg x + x = 0) /\
  (!x y z. (x + y) + z = x + y + z) /\
  (!x y z. (x * y) * z = x * y * z) /\
  (!x y z. (x + y) * z = (x * z) + (y * z))
  ==> !a. 0 * a = 0`;;
 ****)

let is_realvar w x = is_var x && not(mem x w);;

let rec real_strip w tm =
  if mem tm w then tm,[] else
  let l,r = dest_comb tm in
  let f,args = real_strip w l in f,args@[r];;

let weight lis (f,n) (g,m) =
  let i = index f lis and j = index g lis in
  i > j || i = j && n > m;;

let rec lexord ord l1 l2 =
  match (l1,l2) with
    (h1::t1,h2::t2) -> if ord h1 h2 then length t1 = length t2
                       else h1 = h2 && lexord ord t1 t2
  | _ -> false;;

let rec lpo_gt w s t =
  if is_realvar w t then not(s = t) && mem t (frees s)
  else if is_realvar w s || is_abs s || is_abs t then false else
  let f,fargs = real_strip w s and g,gargs = real_strip w t in
  exists (fun si -> lpo_ge w si t) fargs ||
        forall (lpo_gt w s) gargs &&
        (f = g && lexord (lpo_gt w) fargs gargs ||
         weight w (f,length fargs) (g,length gargs))
and lpo_ge w s t = (s = t) || lpo_gt w s t;;

let rec istriv w env x t =
  if is_realvar w t then t = x || defined env t && istriv w env x (apply env t)
  else if is_const t then false else
  let f,args = strip_comb t in
  exists (istriv w env x) args && failwith "cyclic";;

let rec unify w env tp =
  match tp with
   ((Var(_,_) as x),t) | (t,(Var(_,_) as x)) when not(mem x w) ->
        if defined env x then unify w env (apply env x,t)
        else if istriv w env x t then env else (x|->t) env
  | (Comb(f,x),Comb(g,y)) -> unify w (unify w env (x,y)) (f,g)
  | (s,t) -> if s = t then env else failwith "unify: not unifiable";;

let fullunify w (s,t) =
  let env = unify w undefined (s,t) in
  let th = map (fun (x,t) -> (t,x)) (graph env) in
  let rec subs t =
    let t' = vsubst th t in
    if t' = t then t else subs t' in
  map (fun (t,x) -> (subs t,x)) th;;

let rec listcases fn rfn lis acc =
  match lis with
    [] -> acc
  | h::t -> fn h (fun i h' -> rfn i (h'::map REFL t)) @
            listcases fn (fun i t' -> rfn i (REFL h::t')) t acc;;

let LIST_MK_COMB f ths = rev_itlist (fun s t -> MK_COMB(t,s)) ths (REFL f);;

let rec overlaps w th tm rfn =
  let l,r = dest_eq(concl th) in
  if not (is_comb tm) then [] else
  let f,args = strip_comb tm in
  listcases (overlaps w th) (fun i a -> rfn i (LIST_MK_COMB f a)) args
            (try [rfn (fullunify w (l,tm)) th] with Failure _ -> []);;

let crit1 w eq1 eq2 =
  let l1,r1 = dest_eq(concl eq1)
  and l2,r2 = dest_eq(concl eq2) in
  overlaps w eq1 l2 (fun i th -> TRANS (SYM(INST i th)) (INST i eq2));;

let fixvariables s th =
  let fvs = subtract (frees(concl th)) (freesl(hyp th)) in
  let gvs = map2 (fun v n -> mk_var(s^string_of_int n,type_of v))
                 fvs (1--length fvs) in
  INST (zip gvs fvs) th;;

let renamepair (th1,th2) = fixvariables "x" th1,fixvariables "y" th2;;

let critical_pairs w tha thb =
  let th1,th2 = renamepair (tha,thb) in crit1 w th1 th2 @ crit1 w th2 th1;;

let normalize_and_orient w eqs th =
  let th' = GEN_REWRITE_RULE TOP_DEPTH_CONV eqs th in
  let s',t' = dest_eq(concl th') in
  if lpo_ge w s' t' then th' else if lpo_ge w t' s' then SYM th'
  else failwith "Can't orient equation";;

let status(eqs,crs) eqs0 =
  if eqs = eqs0 && (length crs) mod 1000 <> 0 then () else
  (print_string(string_of_int(length eqs)^" equations and "^
                string_of_int(length crs)^" pending critical pairs");
   print_newline());;

let left_reducible eqs eq =
  can (CHANGED_CONV(GEN_REWRITE_CONV (LAND_CONV o ONCE_DEPTH_CONV) eqs))
      (concl eq);;

let rec complete w (eqs,crits) =
  match crits with
    (eq::ocrits) ->
        let trip =
          try let eq' = normalize_and_orient w eqs eq in
              let s',t' = dest_eq(concl eq') in
              if s' = t' then (eqs,ocrits) else
              let crits',eqs' = partition(left_reducible [eq']) eqs in
              let eqs'' = eq'::eqs' in
              eqs'',
              ocrits @ crits' @ itlist ((@) o critical_pairs w eq') eqs'' []
          with Failure _ ->
              if exists (can (normalize_and_orient w eqs)) ocrits
              then (eqs,ocrits@[eq])
              else failwith "complete: no orientable equations" in
        status trip eqs; complete w trip
  | [] -> eqs;;

let complete_equations wts eqs =
  let eqs' = map (normalize_and_orient wts []) eqs in
  complete wts ([],eqs');;

complete_equations [`1`; `( * ):num->num->num`; `i:num->num`]
  [SPEC_ALL(ASSUME `!a b. i(a) * a * b = b`)];;

complete_equations [`c:A`; `f:A->A`]
 (map SPEC_ALL (CONJUNCTS (ASSUME
   `((f(f(f(f(f c))))) = c:A) /\ (f(f(f c)) = c)`)));;

let eqs = map SPEC_ALL (CONJUNCTS (ASSUME
  `(!x. 1 * x = x) /\ (!x. i(x) * x = 1) /\
   (!x y z. (x * y) * z = x * y * z)`)) in
map concl (complete_equations [`1`; `( * ):num->num->num`; `i:num->num`] eqs);;

let COMPLETE_TAC w th =
  let eqs = map SPEC_ALL (CONJUNCTS(SPEC_ALL th)) in
  let eqs' = complete_equations w eqs in
  MAP_EVERY (ASSUME_TAC o GEN_ALL) eqs';;

g `(!x. 1 * x = x) /\
   (!x. i(x) * x = 1) /\
   (!x y z. (x * y) * z = x * y * z)
   ==> !x y. i(y) * i(i(i(x * i(y)))) * x = 1`;;

e (DISCH_THEN(COMPLETE_TAC [`1`; `( * ):num->num->num`; `i:num->num`]));;
e(ASM_REWRITE_TAC[]);;

g `(!x. 0 + x = x) /\
     (!x. neg x + x = 0) /\
     (!x y z. (x + y) + z = x + y + z) /\
     (!x y z. (x * y) * z = x * y * z) /\
     (!x y z. (x + y) * z = (x * z) + (y * z))
     ==> (neg 0  * (x * y + z + neg(neg(w + z))) + neg(neg b + neg a) =
          a + b)`;;

e (DISCH_THEN(COMPLETE_TAC
     [`0`; `(+):num->num->num`; `neg:num->num`; `( * ):num->num->num`]));;
e(ASM_REWRITE_TAC[]);;

(**** Could have done this instead
e (DISCH_THEN(COMPLETE_TAC
      [`0`; `(+):num->num->num`; `( * ):num->num->num`; `neg:num->num`]));;
****)

(* ========================================================================= *)
(* Linking external tools                                                    *)
(* ========================================================================= *)

let maximas e =
  let filename = Filename.temp_file "maxima" ".out" in
  let s =
    "echo 'linel:10000; display2d:false;" ^ e ^
    ";' | maxima | grep '^(%o3)' | sed -e 's/^(%o3) //' >" ^
    filename in
  if Sys.command s <> 0 then failwith "maxima" else
  let fd = open_in filename in
  let data = input_line fd in
  close_in fd; Sys.remove filename; data;;

prioritize_real();;
let maxima_ops = ["+",`(+)`; "-",`(-)`; "*",`( * )`;  "/",`(/)`; "^",`(pow)`];;
let maxima_funs = ["sin",`sin`; "cos",`cos`];;

let mk_uneg = curry mk_comb `(--)`;;

let dest_uneg =
  let ntm = `(--)` in
  fun tm -> let op,t = dest_comb tm in
            if op = ntm then t else failwith "dest_uneg";;

let mk_pow = let f = mk_binop `(pow)` in fun x y -> f x (rand y);;
let mk_realvar = let real_ty = `:real` in fun x -> mk_var(x,real_ty);;

let rec string_of_hol tm =
  if is_ratconst tm then "("^string_of_num(rat_of_term tm)^")"
  else if is_numeral tm then string_of_num(dest_numeral tm)
  else if is_var tm then fst(dest_var tm)
  else if can dest_uneg tm then "-(" ^ string_of_hol(rand tm) ^ ")" else
  let lop,r = dest_comb tm in
  try let op,l = dest_comb lop in
      "("^string_of_hol l^" "^ rev_assoc op maxima_ops^" "^string_of_hol r^")"
  with Failure _ -> rev_assoc lop maxima_funs ^ "(" ^ string_of_hol r ^ ")";;

string_of_hol `(x + sin(-- &2 * x)) pow 2 - cos(x - &22 / &7)`;;

let lexe s = map (function Resword s -> s | Ident s -> s) (lex(explode s));;

let parse_bracketed prs inp =
  match prs inp with
    ast,")"::rst -> ast,rst
  | _ -> failwith "Closing bracket expected";;

let rec parse_ginfix op opup sof prs inp =
  match prs inp with
    e1,hop::rst when hop = op -> parse_ginfix op opup (opup sof e1) prs rst
  | e1,rest -> sof e1,rest;;

let parse_general_infix op =
  let opcon = if op = "^" then mk_pow else mk_binop (assoc op maxima_ops) in
  let constr = if op <> "^" && snd(get_infix_status op) = "right"
               then fun f e1 e2 -> f(opcon e1 e2)
               else fun f e1 e2 -> opcon(f e1) e2 in
  parse_ginfix op constr (fun x -> x);;

let rec parse_atomic_expression inp =
  match inp with
   [] -> failwith "expression expected"
  | "(" :: rest -> parse_bracketed parse_expression rest
  | s :: rest when forall isnum (explode s) ->
        term_of_rat(num_of_string s),rest
  | s :: "(" :: rest when forall isalnum (explode s) ->
        let e,rst = parse_bracketed parse_expression rest in
        mk_comb(assoc s maxima_funs,e),rst
  | s :: rest when forall isalnum (explode s) -> mk_realvar s,rest
and parse_exp inp = parse_general_infix "^" parse_atomic_expression inp
and parse_neg inp =
  match inp with
   | "-" :: rest -> let e,rst = parse_neg rest in mk_uneg e,rst
   | _ -> parse_exp inp
and parse_expression inp =
  itlist parse_general_infix (map fst maxima_ops) parse_neg inp;;

let hol_of_string = fst o parse_expression o lexe;;

hol_of_string "sin(x) - cos(-(- - 1 + x))";;

let FACTOR_CONV tm =
  let s = "factor("^string_of_hol tm^")" in
  let tm' = hol_of_string(maximas s) in
  REAL_RING(mk_eq(tm,tm'));;

(Miz3_inline.theorem "@binding:Tutorial/all.ml:2169:0:__miz3_expression_2169_0:0" {miz|&1234567890 = &2 * &3 pow 2 * &5 * &3607 * &3803 by FACTOR_CONV `&1234567890`;
|miz});;

(Miz3_inline.theorem "@binding:Tutorial/all.ml:2171:0:__miz3_expression_2171_0:0" {miz|parameter x be real;
x pow 6 - &1 =
(x - &1) * (x + &1) * (x pow 2 - x + &1) * (x pow 2 + x + &1) by FACTOR_CONV `x pow 6 - &1`;
|miz});;

(Miz3_inline.theorem "@binding:Tutorial/all.ml:2173:0:__miz3_expression_2173_0:0" {miz|parameter x r be real;
r * (r * x * (&1 - x)) * (&1 - r * x * (&1 - x)) - x =
--(x *
   (r * x - r + &1) *
   (r pow 2 * x pow 2 - r pow 2 * x - r * x + r + &1)) by FACTOR_CONV
  `r * (r * x * (&1 - x)) * (&1 - r * x * (&1 - x)) - x`;
|miz});;

let ANTIDERIV_CONV tm =
  let x,bod = dest_abs tm in
  let s = "integrate("^string_of_hol bod^","^fst(dest_var x)^")" in
  let tm' = mk_abs(x,hol_of_string(maximas s)) in
  let th1 = CONV_RULE (NUM_REDUCE_CONV THENC REAL_RAT_REDUCE_CONV)
                      (SPEC x (DIFF_CONV tm')) in
  let th2 = REAL_RING(mk_eq(lhand(concl th1),bod)) in
  GEN x (GEN_REWRITE_RULE LAND_CONV [th2] th1);;

(Miz3_inline.theorem "@binding:Tutorial/all.ml:2184:0:__miz3_expression_2184_0:0" {miz|!x. (((\x. x pow 3 / &3 + (&87 * x pow 2) / &2 + &25 * x) diffl
 (x + &5) pow 2 + &77 * x)
x) by ANTIDERIV_CONV `\x. (x + &5) pow 2 + &77 * x`;
|miz});;

(Miz3_inline.theorem "@binding:Tutorial/all.ml:2186:0:__miz3_expression_2186_0:0" {miz|forall x. ((\x. x pow 12 / &12 - cos x) diffl sin x + x pow 11) x by ANTIDERIV_CONV `\x. sin(x) + x pow 11`;
|miz});;

(**** This one fails
ANTIDERIV_CONV `\x. sin(x) pow 3`;;
 ****)

let SIN_N_CLAUSES = Miz3_inline.prove
 (`(sin(&(NUMERAL(BIT0 n)) * x) =
    &2 * sin(&(NUMERAL n) * x) * cos(&(NUMERAL n) * x)) /\
   (sin(&(NUMERAL(BIT1 n)) * x) =
        sin(&(NUMERAL(BIT0 n)) * x) * cos(x) +
        sin(x) * cos(&(NUMERAL(BIT0 n)) * x)) /\
   (cos(&(NUMERAL(BIT0 n)) * x) =
        cos(&(NUMERAL n) * x) pow 2 - sin(&(NUMERAL n) * x) pow 2) /\
   (cos(&(NUMERAL(BIT1 n)) * x) =
        cos(&(NUMERAL(BIT0 n)) * x) * cos(x) -
        sin(x) * sin(&(NUMERAL(BIT0 n)) * x))`,
  ("@binding:Tutorial/all.ml:2192:4:SIN_N_CLAUSES:0", {miz|parameter n be num;
parameter x be real;
sin (&(NUMERAL (BIT0 n)) * x) =
&2 * sin (&(NUMERAL n) * x) * cos (&(NUMERAL n) * x) /\
sin (&(NUMERAL (BIT1 n)) * x) =
sin (&(NUMERAL (BIT0 n)) * x) * cos x +
sin x * cos (&(NUMERAL (BIT0 n)) * x) /\
cos (&(NUMERAL (BIT0 n)) * x) =
cos (&(NUMERAL n) * x) pow 2 - sin (&(NUMERAL n) * x) pow 2 /\
cos (&(NUMERAL (BIT1 n)) * x) =
cos (&(NUMERAL (BIT0 n)) * x) * cos x -
sin x * sin (&(NUMERAL (BIT0 n)) * x)
proof
  sin ((&n + &n) * x) =
  sin (&n * x) * cos (&n * x) + sin (&n * x) * cos (&n * x) /\
  sin (((&n + &n) + &1) * x) =
  sin ((&n + &n) * x) * cos x + sin x * cos ((&n + &n) * x) /\
  cos ((&n + &n) * x) =
  cos (&n * x) * cos (&n * x) - sin (&n * x) * sin (&n * x) /\
  cos (((&n + &n) + &1) * x) =
  cos ((&n + &n) * x) * cos x - sin x * sin ((&n + &n) * x) [sufficient3] by (REWRITE_TAC [REAL_ADD_RDISTRIB; SIN_ADD; COS_ADD; REAL_MUL_LID] THEN CONV_TAC REAL_RING);
  sin (&(n + n) * x) =
  sin (&n * x) * cos (&n * x) + sin (&n * x) * cos (&n * x) /\
  sin (&(SUC (n + n)) * x) =
  sin (&(n + n) * x) * cos x + sin x * cos (&(n + n) * x) /\
  cos (&(n + n) * x) =
  cos (&n * x) * cos (&n * x) - sin (&n * x) * sin (&n * x) /\
  cos (&(SUC (n + n)) * x) =
  cos (&(n + n) * x) * cos x - sin x * sin (&(n + n) * x) [sufficient2] by REWRITE_TAC [ADD1; GSYM REAL_OF_NUM_ADD], sufficient3;
  sin (&(NUMERAL (BIT0 n)) * x) =
  sin (&(NUMERAL n) * x) * cos (&(NUMERAL n) * x) +
  sin (&(NUMERAL n) * x) * cos (&(NUMERAL n) * x) /\
  sin (&(NUMERAL (BIT1 n)) * x) =
  sin (&(NUMERAL (BIT0 n)) * x) * cos x +
  sin x * cos (&(NUMERAL (BIT0 n)) * x) /\
  cos (&(NUMERAL (BIT0 n)) * x) =
  cos (&(NUMERAL n) * x) * cos (&(NUMERAL n) * x) -
  sin (&(NUMERAL n) * x) * sin (&(NUMERAL n) * x) /\
  cos (&(NUMERAL (BIT1 n)) * x) =
  cos (&(NUMERAL (BIT0 n)) * x) * cos x -
  sin x * sin (&(NUMERAL (BIT0 n)) * x) [sufficient] by REWRITE_TAC [NUMERAL; BIT0; BIT1], sufficient2;
qed by REWRITE_TAC [REAL_MUL_2; REAL_POW_2], sufficient;
|miz}));;

let TRIG_IDENT_TAC x =
  REWRITE_TAC[SIN_N_CLAUSES; SIN_ADD; COS_ADD] THEN
  REWRITE_TAC[REAL_MUL_LZERO; SIN_0; COS_0; REAL_MUL_RZERO] THEN
  MP_TAC(SPEC x SIN_CIRCLE) THEN CONV_TAC REAL_RING;;

let ANTIDERIV_CONV tm =
  let x,bod = dest_abs tm in
  let s = "expand(integrate("^string_of_hol bod^","^fst(dest_var x)^"))" in
  let tm' = mk_abs(x,hol_of_string(maximas s)) in
  let th1 = CONV_RULE (NUM_REDUCE_CONV THENC REAL_RAT_REDUCE_CONV)
                      (SPEC x (DIFF_CONV tm')) in
  let th2 = prove(mk_eq(lhand(concl th1),bod),TRIG_IDENT_TAC x) in
  GEN x (GEN_REWRITE_RULE LAND_CONV [th2] th1);;

(Miz3_inline.theorem "@binding:Tutorial/all.ml:2223:0:__miz3_expression_2223_0:0" {miz|forall x. ((\x. cos x pow 3 / &3 - cos x) diffl sin x pow 3) x by ANTIDERIV_CONV `\x. sin(x) pow 3`;
|miz});;

(Miz3_inline.theorem "@binding:Tutorial/all.ml:2225:0:__miz3_expression_2225_0:0" {miz|!x. (((\x.
      sin (&8 * x) / &2048 -
      sin (&4 * x) / &256 -
      sin (&2 * x) pow 5 / &320 +
      sin x +
      (&3 * x) / &256) diffl
 sin x * sin x pow 5 * cos x pow 4 + cos x)
x) by ANTIDERIV_CONV
  `\x. sin(x) * sin(x) pow 5 * cos(x) pow 4 + cos(x)`;
|miz});;

let FCT1_WEAK = Miz3_inline.prove
 (`(!x. (f diffl f'(x)) x) ==> !x. &0 <= x ==> defint(&0,x) f' (f x - f(&0))`,
  ("@binding:Tutorial/all.ml:2227:4:FCT1_WEAK:0", {miz|parameter f' f be real->real;
(forall x. (f diffl f' x) x)
==> (forall x. &0 <= x ==> defint (&0,x) f' (f x - f (&0))) by MESON_TAC [FTC1];
|miz}));;

let INTEGRAL_CONV tm =
  let th1 = MATCH_MP FCT1_WEAK (ANTIDERIV_CONV tm) in
  (CONV_RULE REAL_RAT_REDUCE_CONV o
   REWRITE_RULE[SIN_0; COS_0; REAL_MUL_LZERO; REAL_MUL_RZERO] o
   CONV_RULE REAL_RAT_REDUCE_CONV o BETA_RULE) th1;;

(Miz3_inline.theorem "@binding:Tutorial/all.ml:2237:0:__miz3_expression_2237_0:0" {miz|!x. (&0 <= x
==> defint (&0,x) (\x. sin x pow 13)
    ((--(cos x pow 13 / &13) +
      (&6 * cos x pow 11) / &11 - (&5 * cos x pow 9) / &3 +
      (&20 * cos x pow 7) / &7 - &3 * cos x pow 5 +
      &2 * cos x pow 3 - cos x) -
     -- &1024 / &3003)) by INTEGRAL_CONV `\x. sin(x) pow 13`;
|miz});;

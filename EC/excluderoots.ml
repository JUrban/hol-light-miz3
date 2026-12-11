(* ========================================================================= *)
(* Prove that a congruence x^3 + a * x + b == 0 (mod p) has no solution      *)
(* (fails with an exception if it does). This is essentually done via a      *)
(* computation of gcd(x^p - x,x^3 + a * x + b) over F_p[x].                  *)
(*                                                                           *)
(* This can be used to show that a Weierstrass curve y^2 = x^3 + a * x + b   *)
(* has no 2-torsion points, since such points would necessarily have y = 0   *)
(* because the negation in the curve group of (x,y) is (x,-y).               *)
(* ========================================================================= *)

needs "Library/pocklington.ml";;

let num_modinv =
  let rec gcdex(m,n) =
    if n </ m then let (x,y) = gcdex(n,m) in (y,x)
    else if m =/ num 0 then (num 0,num 1) else
    let q = quo_num n m in
    let r = n -/ q */ m in
    let (x,y) = gcdex(r,m) in (y -/ q */ x,x) in
  fun p n -> let (x,y) = gcdex(n,p) in
             if mod_num (x */ n) p =/ num_1 then mod_num x p
             else failwith "num_modinv";;

let EXCLUDE_MODULAR_CUBIC_ROOTS =
  let lemma_flt = Miz3_inline.prove
   (`((x pow 3 + a * x + b:int == &0) (mod &p)
      ==> (x pow p == c2 * x pow 2 + c1 * x + c0) (mod &p))
     ==> prime p
         ==> ~(b rem &p = &0)
             ==> ((x pow 3 + a * x + b == &0) (mod &p)
                 ==> (&0 == c2 * x pow 2 + (c1 - &1) * x + c0) (mod &p))`,
    ("@binding:EC/excluderoots.ml:25:18:__miz3_local_1191:0", {miz|parameter a b c2 c1 x c0 be int;
parameter p be num;
((x pow 3 + a * x + b == &0) (mod &p)
 ==> (x pow p == c2 * x pow 2 + c1 * x + c0) (mod &p))
==> prime p
==> ~(b rem &p = &0)
==> (x pow 3 + a * x + b == &0) (mod &p)
==> (&0 == c2 * x pow 2 + (c1 - &1) * x + c0) (mod &p)
proof
  now [sufficient]
    assume prime p [hyp];
    assume ~(b rem &p = &0) [hyp2];
    assume (x pow 3 + a * x + b == &0) (mod &p) [hyp3];
    thus ((x pow 3 + a * x + b == &0) (mod &p)
     ==> (x pow p == c2 * x pow 2 + c1 * x + c0) (mod &p))
    ==> (&0 == c2 * x pow 2 + (c1 - &1) * x + c0) (mod &p)
    proof
      coprime (b,&p) ==> coprime (x,&p) [fact] by MATCH_MP
        (INTEGER_RULE
           `(x pow 3 + a * x + b:int == &0) (mod p)
            ==> coprime(b,p) ==> coprime(x,p)`), hyp3;
      coprime (b,&p) [first]
      proof
        &0 <= b rem &p /\ b rem &p < &p [first2] by (ASM_REWRITE_TAC [INT_REM_POS_EQ; INT_LT_REM_EQ] THEN ASM_SIMP_TAC [INT_OF_NUM_EQ; PRIME_IMP_NZ; INT_OF_NUM_LT; LE_1]), hyp;
        &0 <= b rem &p /\ b rem &p < &p
        ==> ~(b rem &p = &0)
        ==> coprime (b rem &p,&p) [second]
        proof
          forall n.
              (&n :int) < &p ==> ~((&n :int) = &0) ==> coprime ((&n :int),&p) [sufficient9]
          proof
            let n be num;
            n < p ==> ~(n = 0) ==> coprime (&n,&p) [sufficient10]
            proof
              assume n < p [hyp4];
              assume ~(n = 0) [hyp5];
              ~(p divides n) [sufficient13] by (DISCH_THEN ((o) MP_TAC (MATCH_MP DIVIDES_LE)) THEN ASM_ARITH_TAC), hyp, hyp4, hyp5;
              coprime (p,n) [sufficient12] by ASM_SIMP_TAC [PRIME_COPRIME_EQ], hyp, hyp4, hyp5, sufficient13;
              coprime (n,p) [sufficient11] by ONCE_REWRITE_TAC [COPRIME_SYM], sufficient12;
            qed by REWRITE_TAC [GSYM num_coprime], sufficient11;
          qed by REWRITE_TAC [INT_OF_NUM_EQ; INT_OF_NUM_LT], sufficient10;
          forall x. &0 <= x /\ x < &p ==> ~(x = &0) ==> coprime (x,&p) [sufficient8] by REWRITE_TAC [GSYM INT_FORALL_POS; IMP_CONJ], sufficient9;
        qed by SPEC_TAC (`b rem &p`, `x:int`), hyp, sufficient8;
        ~(b rem &p = &0) ==> coprime (b rem &p,&p) [sufficient7] by SUBGOAL_THEN `&0 <= b rem &p /\ b rem &p < &p` MP_TAC, hyp, first2, second;
        coprime (b rem &p,&p) [sufficient6] by MATCH_MP_TAC, sufficient7, hyp2;
        (b rem &p == b) (mod &p) /\ coprime (b rem &p,&p) [sufficient5] by REWRITE_TAC [INT_REM_MOD_SELF], sufficient6;
      qed by MATCH_MP_TAC
        (INTEGER_RULE
           `(b rem p == b) (mod p) /\ coprime(b rem p,p) ==> coprime(b,p)`), sufficient5;
      coprime (x,&p) ==> (x pow p == x) (mod &p) [second2]
      proof
        &0 <= x rem &p /\ x rem &p < &p [first3] by (ASM_REWRITE_TAC [INT_REM_POS_EQ; INT_LT_REM_EQ] THEN ASM_SIMP_TAC [INT_OF_NUM_EQ; PRIME_IMP_NZ; INT_OF_NUM_LT; LE_1]), hyp, hyp2;
        &0 <= x rem &p /\ x rem &p < &p
        ==> coprime (x rem &p,&p)
        ==> (x rem &p) pow p rem &p = x rem &p [second3]
        proof
          forall n. n < p ==> coprime (n,p) ==> &n pow p rem &p = &n [sufficient20]
          proof
            let n be num;
            assume n < p [hyp6];
            assume coprime (n,p) [hyp7];
            (n * n EXP (p - 1) == n) (mod p) ==> n EXP p MOD p = n [sufficient24] by ASM_SIMP_TAC [GSYM (CONJUNCT2 EXP); CONG; MOD_LT; PRIME_IMP_NZ; ARITH_RULE `~(p = 0) ==> SUC(p - 1) = p`], hyp, hyp6;
            (n EXP (p - 1) == 1) (mod p) ==> n EXP p MOD p = n [sufficient23] by DISCH_THEN
              ((o) MP_TAC
                 (MATCH_MP
                    (NUMBER_RULE
                       `(x EXP a == 1) (mod p) ==> (x * x EXP a == x) (mod p)`))), hyp, hyp2, hyp6, hyp7, sufficient24;
            (prime p /\ coprime (n,p) ==> (n EXP (p - 1) == 1) (mod p))
            ==> n EXP p MOD p = n [sufficient22] by ASM_REWRITE_TAC [], hyp, hyp2, hyp6, hyp7, sufficient23;
            n EXP p MOD p = n [sufficient21] by MP_TAC (SPECL [`n:num`; `p:num`] FERMAT_LITTLE_PRIME), hyp, hyp2, hyp6, hyp7, sufficient22;
          qed by REWRITE_TAC [INT_OF_NUM_POW; INT_OF_NUM_REM; INT_OF_NUM_EQ], sufficient21;
          forall n.
              (&n :int) < &p
              ==> coprime ((&n :int),&p)
              ==> (&n :int) pow p rem &p = (&n :int) [sufficient19] by REWRITE_TAC [INT_POW_REM; GSYM num_coprime; INT_OF_NUM_LT], sufficient20;
          forall x. &0 <= x /\ x < &p ==> coprime (x,&p) ==> x pow p rem &p = x [sufficient18] by REWRITE_TAC [GSYM INT_FORALL_POS; IMP_CONJ], sufficient19;
        qed by SPEC_TAC (`x rem &p`, `x:int`), hyp, hyp2, sufficient18;
        coprime (x rem &p,&p) ==> (x rem &p) pow p rem &p = x rem &p [sufficient17] by SUBGOAL_THEN `&0 <= x rem &p /\ x rem &p < &p` MP_TAC, hyp, hyp2, first3, second3;
        coprime (x rem &p,&p) ==> x pow p rem &p = x rem &p [sufficient16] by ONCE_REWRITE_TAC [GSYM INT_POW_REM], sufficient17;
        coprime (x rem &p,&p) ==> (x pow p == x) (mod &p) [sufficient15] by REWRITE_TAC [GSYM INT_REM_EQ], sufficient16;
        ((x rem &p == x) (mod &p) ==> coprime (x rem &p,&p))
        ==> (x pow p == x) (mod &p) [sufficient14] by REWRITE_TAC [INT_REM_MOD_SELF], sufficient15;
      qed by DISCH_THEN
        ((o) MP_TAC
           (MATCH_MP
              (INTEGER_RULE
                 `coprime(b,p) ==> (b rem p == b) (mod p) ==> coprime(b rem p,p)`))), hyp, hyp2, sufficient14;
      (coprime (b,&p) ==> coprime (x,&p)) ==> (x pow p == x) (mod &p) [sufficient4] by ANTS_TAC, hyp, hyp2, first, second2;
      (x pow p == x) (mod &p) [sufficient3] by MATCH_MP_TAC, sufficient4, fact;
      (x pow p == c2 * x pow 2 + c1 * x + c0) (mod &p)
      ==> (&0 == c2 * x pow 2 + (c1 - &1) * x + c0) (mod &p) [sufficient2] by MATCH_MP_TAC
        (INTEGER_RULE
           `(xp == x) (mod p)
            ==> (xp:int == c2 * x pow 2 + c1 * x + c0) (mod p)
                 ==> (&0 == c2 * x pow 2 + (c1 - &1) * x + c0) (mod p)`), sufficient3;
    qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, sufficient2;
  end;
qed by DISCH_THEN (fun th -> then_ (REPEAT DISCH_TAC) (MP_TAC th)), sufficient;
|miz}))
  and lemma_tolin = Miz3_inline.prove
   (`(x pow 3 + a * x + b == &0) (mod p) /\
     (&0 == &1 * x pow 2 + c1 * x + c0) (mod p)
     ==> (&0:int == &0 * x pow 2 +
                    (a + c1 pow 2 - c0) * x + (b + c0 * c1)) (mod p)`,
    ("@binding:EC/excluderoots.ml:70:20:__miz3_local_3744:0", {miz|parameter a x b c0 c1 p be int;
(x pow 3 + a * x + b == &0) (mod p) /\
(&0 == &1 * x pow 2 + c1 * x + c0) (mod p)
==> (&0 == &0 * x pow 2 + (a + c1 pow 2 - c0) * x + b + c0 * c1)
    (mod p) by INTEGER_TAC;
|miz}))
  and lemma_toconst = Miz3_inline.prove
   (`(x pow 3 + a * x + b == &0) (mod p) /\
     (&0:int == &0 * x pow 2 + &1 * x + c0) (mod p)
     ==> (&0:int == --c0 pow 3 - a * c0 + b) (mod p)`,
    ("@binding:EC/excluderoots.ml:76:22:__miz3_local_3987:0", {miz|parameter x a c0 b p be int;
(x pow 3 + a * x + b == &0) (mod p) /\
(&0 == &0 * x pow 2 + &1 * x + c0) (mod p)
==> (&0 == --c0 pow 3 - a * c0 + b) (mod p) by INTEGER_TAC;
|miz}))
  and lemma_3_2 = Miz3_inline.prove
   (`(x pow 3 + a * x + b:int == &0) (mod p)
     ==> (y == c3 * x pow 3 + c2 * x pow 2 + c1 * x + c0) (mod p)
         ==> (y == c2 * x pow 2 + (c1 - a * c3) * x + (c0 - b * c3)) (mod p)`,
    ("@binding:EC/excluderoots.ml:81:18:__miz3_local_4179:0", {miz|parameter y c2 c1 a x c0 b c3 p be int;
(x pow 3 + a * x + b == &0) (mod p)
==> (y == c3 * x pow 3 + c2 * x pow 2 + c1 * x + c0) (mod p)
==> (y == c2 * x pow 2 + (c1 - a * c3) * x + c0 - b * c3) (mod p) by INTEGER_TAC;
|miz}))
  and lemma_4_3 = Miz3_inline.prove
   (`(x pow 3 + a * x + b:int == &0) (mod p)
     ==> (y == c4 * x pow 4 + c3 * x pow 3 + c2 * x pow 2 + c1 * x + c0) (mod p)
         ==> (y == c3 * x pow 3 + (c2 - a * c4) * x pow 2 +
                   (c1 - b * c4) * x + c0) (mod p)`,
    ("@binding:EC/excluderoots.ml:86:18:__miz3_local_4410:0", {miz|parameter y c3 c2 a c1 b c4 x c0 p be int;
(x pow 3 + a * x + b == &0) (mod p)
==> (y == c4 * x pow 4 + c3 * x pow 3 + c2 * x pow 2 + c1 * x + c0)
    (mod p)
==> (y ==
     c3 * x pow 3 + (c2 - a * c4) * x pow 2 + (c1 - b * c4) * x + c0)
    (mod p) by INTEGER_TAC;
|miz}))
  and lemma_rem = Miz3_inline.prove
   (`(y:int == c2 * x pow 2 + c1 * x + c0) (mod p)
     ==> (y == c2 rem p * x pow 2 + c1 rem p * x + c0 rem p) (mod p)`,
    ("@binding:EC/excluderoots.ml:92:18:__miz3_local_4690:0", {miz|parameter y c2 c1 x c0 p be int;
(y == c2 * x pow 2 + c1 * x + c0) (mod p)
==> (y == c2 rem p * x pow 2 + c1 rem p * x + c0 rem p) (mod p)
proof
  (c2 == c2 rem p) (mod p) /\
  (c1 == c1 rem p) (mod p) /\
  (c0 == c0 rem p) (mod p) [sufficient] by (REWRITE_TAC [INT_CONG_RREM] THEN CONV_TAC INTEGER_RULE);
qed by MATCH_MP_TAC
  (INTEGER_RULE
     `(c2:int == c2') (mod p) /\ (c1 == c1') (mod p) /\ (c0 == c0') (mod p)
      ==> (y:int == c2 * x pow 2 + c1 * x + c0) (mod p)
          ==> (y:int == c2' * x pow 2 + c1' * x + c0') (mod p)`), sufficient;
|miz}))
  and lemma_mulx = Miz3_inline.prove
   (`((x:int) pow n == c2 * x pow 2 + c1 * x + c0) (mod p)
     ==> (x pow (n + 1) == c2 * x pow 3 + c1 * x pow 2 + c0 * x + &0) (mod p)`,
    ("@binding:EC/excluderoots.ml:100:19:__miz3_local_5128:0", {miz|parameter n be num;
parameter c2 c1 c0 x p be int;
(x pow n == c2 * x pow 2 + c1 * x + c0) (mod p)
==> (x pow (n + 1) == c2 * x pow 3 + c1 * x pow 2 + c0 * x + &0)
    (mod p) by (REWRITE_TAC [INT_POW_ADD] THEN INTEGER_TAC);
|miz}))
  and lemma_sqr = Miz3_inline.prove
   (`((x:int) pow n == c2 * x pow 2 + c1 * x + c0) (mod p)
     ==> (x pow (2 * n) ==
          (c2 pow 2) * x pow 4 + (&2 * c1 * c2) * x pow 3 +
          (c1 pow 2 + &2 * c0 * c2) * x pow 2 +
          (&2 * c0 * c1) * x +
          c0 pow 2) (mod p)`,
    ("@binding:EC/excluderoots.ml:104:18:__miz3_local_5338:0", {miz|parameter n be num;
parameter c2 c1 x c0 p be int;
(x pow n == c2 * x pow 2 + c1 * x + c0) (mod p)
==> (x pow (2 * n) ==
     c2 pow 2 * x pow 4 +
     (&2 * c1 * c2) * x pow 3 +
     (c1 pow 2 + &2 * c0 * c2) * x pow 2 +
     (&2 * c0 * c1) * x +
     c0 pow 2)
    (mod p) by (REWRITE_TAC [MULT_2; INT_POW_ADD] THEN INTEGER_TAC);
|miz}))
  and lemma_mulc = Miz3_inline.prove
   (`(y:int == c2 * x pow 2 + c1 * x + c0) (mod p)
     ==> !c. (c * y == (c * c2) * x pow 2 + (c * c1) * x + c * c0) (mod p)`,
    ("@binding:EC/excluderoots.ml:113:19:__miz3_local_5677:0", {miz|parameter y c2 c1 x c0 p be int;
(y == c2 * x pow 2 + c1 * x + c0) (mod p)
==> (forall c.
         (c * y == (c * c2) * x pow 2 + (c * c1) * x + c * c0) (mod p)) by INTEGER_TAC;
|miz}))
  and pth0 = INTEGER_RULE `!p. ((x:int) pow 0 == &0 * x pow 2 + &0 * x + &1)
                               (mod &p)` in
  fun tm primeth ->
    let th = ASSUME tm in
    let rule_3_2 = MATCH_MP(MATCH_MP lemma_3_2 th)
    and rule_4_3 = MATCH_MP(MATCH_MP lemma_4_3 th)
    and rule_mulx = MATCH_MP lemma_mulx
    and rule_mulc = MATCH_MP lemma_mulc
    and rule_sqr = MATCH_MP lemma_sqr
    and rule_rem = MATCH_MP lemma_rem in
    let qtm = rand(concl primeth) in
    let q = dest_numeral qtm in
    let th0 = SPEC qtm pth0 in
    let rec power_rule n =
      if n =/ num_0 then th0 else
      let m = quo_num n num_2 in
      let th1 = power_rule m in
      let th2 = (CONV_RULE INT_REDUCE_CONV o
                 CONV_RULE NUM_REDUCE_CONV o
                 rule_rem o rule_3_2 o rule_4_3 o rule_sqr) th1 in
      if mod_num n num_2 =/ num_0 then th2 else
      (CONV_RULE INT_REDUCE_CONV o
       CONV_RULE NUM_REDUCE_CONV o
       rule_rem o rule_3_2 o rule_mulx) th2 in
    let th1 = DISCH tm (power_rule q) in
    let th2 = MP (MATCH_MP lemma_flt th1) primeth in
    let th3 = MP th2 (EQT_ELIM(INT_REDUCE_CONV(lhand(concl th2)))) in
    let th4 = (CONV_RULE INT_REDUCE_CONV o rule_rem) (UNDISCH th3) in
    let hc = dest_intconst(lhand(lhand(rand(rator(concl th4))))) in
    let th8 =
      if hc =/ num_0 then th4 else
      let th5 = SPEC (mk_intconst(num_modinv q hc)) (rule_mulc th4) in
      let th6 = (CONV_RULE INT_REDUCE_CONV o rule_rem) th5 in
      let th7 = MATCH_MP lemma_tolin (CONJ (ASSUME tm) th6) in
      (CONV_RULE INT_REDUCE_CONV o rule_rem) th7 in
    let lc = dest_intconst(lhand(lhand(rand(rand(rator(concl th8)))))) in
    let th9 = SPEC (mk_intconst(num_modinv q lc)) (rule_mulc th8) in
    let tha = (CONV_RULE INT_REDUCE_CONV o rule_rem) th9 in
    let thb = MATCH_MP lemma_toconst (CONJ (ASSUME tm) tha) in
    let thc = CONV_RULE INT_REDUCE_CONV (REWRITE_RULE[GSYM INT_REM_EQ] thb) in
    NOT_INTRO(DISCH tm thc);;

let EXCLUDE_MODULAR_CUBIC_ROOTS_TAC primeth defths =
  X_GEN_TAC `x:int` THEN
  GEN_REWRITE_TAC ONCE_DEPTH_CONV
   [INT_ARITH `x pow 3 - &3 * x + b:int = x pow 3 + (-- &3) * x + b /\
               x pow 3 + &c = x pow 3 + &0 * x + &c`] THEN
  REWRITE_TAC defths THEN
  W(fun (asl,w) -> ACCEPT_TAC
    (EXCLUDE_MODULAR_CUBIC_ROOTS (rand w)
      (ONCE_REWRITE_RULE defths primeth)));;

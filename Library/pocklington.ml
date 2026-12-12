(* ========================================================================= *)
(* HOL primality proving via Pocklington-optimized  Pratt certificates.      *)
(* ========================================================================= *)

needs "Library/iter.ml";;
needs "Library/prime.ml";;

prioritize_num();;

let num_0 = num 0;;
let num_1 = num 1;;
let num_2 = num 2;;

(* ------------------------------------------------------------------------- *)
(* Mostly for compatibility. Should eliminate this eventually.               *)
(* ------------------------------------------------------------------------- *)

let nat_mod_lemma = Miz3_inline.prove
 (`!x y n:num. (x == y) (mod n) /\ y <= x ==> ?q. x = y + n * q`,
  ("@binding:Library/pocklington.ml:18:4:nat_mod_lemma:0", {miz|forall x y n. (x == y) (mod n) /\ y <= x ==> (exists q. x = y + n * q)
proof
  let x y n be num;
  now [sufficient2]
    assume y <= x [hyp];
    thus (&x == &y) (mod (&n :int)) ==> (exists q. x = y + n * q)
    proof
      &n divides &(x - y) ==> (exists q. x - y = n * q) [sufficient4] by REWRITE_TAC [GSYM num_divides; divides];
      &n divides &x - &y ==> (exists q. x = y + n * q) [sufficient3] by ASM_SIMP_TAC
        [INT_OF_NUM_SUB;
        ARITH_RULE `x <= y ==> (y:num = x + d <=> y - x = d)`], hyp, sufficient4;
    qed by ONCE_REWRITE_TAC
      [INTEGER_RULE `(x == y) (mod &n) <=> &n divides (x - y)`], sufficient3;
  end;
  (&x == &y) (mod (&n :int)) /\ y <= x ==> (exists q. x = y + n * q) [sufficient] by DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC), sufficient2;
qed by REWRITE_TAC [num_congruent], sufficient;
|miz}));;

let nat_mod = Miz3_inline.prove
 (`!x y n:num. (mod n) x y <=> ?q1 q2. x + n * q1 = y + n * q2`,
  ("@binding:Library/pocklington.ml:28:4:nat_mod:0", {miz|!x y n. (((((=) :bool->bool->bool)
  ((((num_mod :num->num->num->bool) (n :num)) (x :num)) (y :num)))
 (((?) :(num->bool)->bool)
  (\(q1 :num).
   (((?) :(num->bool)->bool)
    (\(q2 :num).
     ((((=) :num->num->bool)
       ((((+) :num->num->num) (x :num))
        ((((*) :num->num->num) (n :num)) (q1 :num))))
      ((((+) :num->num->num) (y :num))
       ((((*) :num->num->num) (n :num)) (q2 :num))))))))))
proof
  let x y n be num;
  (x == y) (mod n) ==> (exists q1 q2. x + n * q1 = y + n * q2) [forward]
  proof
    (x == y) (mod n) /\ y <= x ==> (exists q1 q2. x + n * q1 = y + n * q2) [first] by MESON_TAC [nat_mod_lemma; ARITH_RULE `x + y * 0 = x`];
    (x == y) (mod n) /\ x <= y ==> (exists q1 q2. x + n * q1 = y + n * q2) [second]
    proof
      (y == x) (mod n) /\ x <= y ==> (exists q1 q2. x + n * q1 = y + n * q2) [sufficient4] by MESON_TAC [nat_mod_lemma; ARITH_RULE `x + y * 0 = x`];
    qed by ONCE_REWRITE_TAC
      [NUMBER_RULE `(x:num == y) (mod n) <=> (y == x) (mod n)`], sufficient4;
    (x == y) (mod n) /\ y <= x \/ (x == y) (mod n) /\ x <= y
    ==> (exists q1 q2. x + n * q1 = y + n * q2) [sufficient3] by DISCH_THEN (DISJ_CASES_THEN MP_TAC), first, second;
    x <= y \/ y <= x
    ==> (x == y) (mod n)
    ==> (exists q1 q2. x + n * q1 = y + n * q2) [sufficient2] by REWRITE_TAC
      [TAUT `a \/ b ==> c ==> d <=> (c /\ b) \/ (c /\ a) ==> d`], sufficient3;
  qed by MP_TAC (SPECL [`x:num`; `y:num`] LE_CASES), sufficient2;
  (exists q1 q2. x + n * q1 = y + n * q2) ==> (x == y) (mod n) [backward] by NUMBER_TAC;
  (x == y) (mod n) <=> (exists q1 q2. x + n * q1 = y + n * q2) [sufficient] by EQ_TAC, forward, backward;
qed by GEN_REWRITE_TAC LAND_CONV [GSYM cong], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Lemmas about previously defined terms.                                    *)
(* ------------------------------------------------------------------------- *)

let FINITE_NUMBER_SEGMENT = Miz3_inline.prove
 (`!n. { m | 0 < m /\ m < n } HAS_SIZE (n - 1)`,
  ("@binding:Library/pocklington.ml:44:4:FINITE_NUMBER_SEGMENT:0", {miz|forall n. {m | 0 < m /\ m < n} HAS_SIZE n - 1 by thenl_ INDUCT_TAC
  [then_
     (then_
        (thenl_
           (SUBGOAL_THEN `{m | 0 < m /\ m < 0} = EMPTY`
              SUBST1_TAC)
           [REWRITE_TAC [EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY; LT]; ALL_TAC])
        (REWRITE_TAC [HAS_SIZE; FINITE_RULES; CARD_CLAUSES]))
     (CONV_TAC NUM_REDUCE_CONV);
  thenl_ (ASM_CASES_TAC `n = 0`)
    [then_
       (then_
          (then_
             (thenl_
                (SUBGOAL_THEN
                   `{m | 0 < m /\ m < SUC n} = EMPTY`
                   SUBST1_TAC)
                [then_
                   (ASM_REWRITE_TAC [EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY])
                   ARITH_TAC;
                ALL_TAC]) (ASM_REWRITE_TAC [])) (CONV_TAC NUM_REDUCE_CONV))
       (REWRITE_TAC [HAS_SIZE_0]);
    then_
      (then_
         (then_
            (then_
               (then_
                  (then_
                     (thenl_
                        (SUBGOAL_THEN
                           `{m | 0 < m /\ m < SUC n} = n INSERT {m | 0 < m /\ m < n}`
                           SUBST1_TAC)
                        [then_
                           (then_
                              (REWRITE_TAC
                                 [EXTENSION; IN_ELIM_THM; IN_INSERT])
                              (UNDISCH_TAC `~(n = 0)`))
                           ARITH_TAC;
                        ALL_TAC]) (UNDISCH_TAC `~(n = 0)`))
                  (POP_ASSUM MP_TAC))
               (SIMP_TAC [FINITE_RULES; HAS_SIZE; CARD_CLAUSES])) DISCH_TAC)
         (REWRITE_TAC [IN_ELIM_THM; LT_REFL])) ARITH_TAC]];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Congruences.                                                              *)
(* ------------------------------------------------------------------------- *)

let CONG_MOD_0 = Miz3_inline.prove
 (`!x y. (x == y) (mod 0) <=> (x = y)`,
  ("@binding:Library/pocklington.ml:71:4:CONG_MOD_0:0", {miz|forall x y. (x == y) (mod 0) <=> x = y by NUMBER_TAC;
|miz}));;

let CONG_MOD_1 = Miz3_inline.prove
 (`!x y. (x == y) (mod 1)`,
  ("@binding:Library/pocklington.ml:75:4:CONG_MOD_1:0", {miz|forall x y. (x == y) (mod 1) by NUMBER_TAC;
|miz}));;

let CONG_MOD_2 = Miz3_inline.prove
 (`!a b. (a == b) (mod 2) <=> (EVEN a <=> EVEN b)`,
  ("@binding:Library/pocklington.ml:79:4:CONG_MOD_2:0", {miz|forall a b. (a == b) (mod 2) <=> EVEN a <=> EVEN b by then_
  (then_
     (then_
        (then_
           (then_ (then_ (REPEAT GEN_TAC) (REWRITE_TAC [CONG; MOD_2_CASES]))
              (ASM_CASES_TAC `EVEN a`)) (ASM_REWRITE_TAC []))
        (ASM_CASES_TAC `EVEN b`)) (ASM_REWRITE_TAC []))
  (CONV_TAC NUM_REDUCE_CONV);
|miz}));;

let CONG_MOD_2_ALT = Miz3_inline.prove
 (`!a b. (a == b) (mod 2) <=> (ODD a <=> ODD b)`,
  ("@binding:Library/pocklington.ml:86:4:CONG_MOD_2_ALT:0", {miz|forall a b. (a == b) (mod 2) <=> ODD a <=> ODD b by (REWRITE_TAC [CONG_MOD_2; GSYM NOT_ODD] THEN MESON_TAC []);
|miz}));;

let CONG_0 = Miz3_inline.prove
 (`!x n. ((x == 0) (mod n) <=> n divides x)`,
  ("@binding:Library/pocklington.ml:90:4:CONG_0:0", {miz|forall x n. (x == 0) (mod n) <=> n divides x by NUMBER_TAC;
|miz}));;

let CONG_SUB_CASES = Miz3_inline.prove
 (`!x y n. (x == y) (mod n) <=>
           if x <= y then (y - x == 0) (mod n)
           else (x - y == 0) (mod n)`,
  ("@binding:Library/pocklington.ml:94:4:CONG_SUB_CASES:0", {miz|forall x y n.
    (x == y) (mod n) <=>
    (if x <= y then (y - x == 0) (mod n) else (x - y == 0) (mod n)) by then_
  (then_
     (then_
        (thenl_
           (then_ (then_ (REPEAT GEN_TAC) (REWRITE_TAC [cong; nat_mod]))
              COND_CASES_TAC)
           [GEN_REWRITE_TAC LAND_CONV [SWAP_EXISTS_THM]; ALL_TAC])
        (REPEAT (then_ AP_TERM_TAC ABS_TAC))) (POP_ASSUM MP_TAC)) ARITH_TAC;
|miz}));;

let CONG_MINUS1 = Miz3_inline.prove
 (`!a n. (a == n - 1) (mod n) <=> n = 0 /\ a = 0 \/ n divides (a + 1)`,
  ("@binding:Library/pocklington.ml:104:4:CONG_MINUS1:0", {miz|forall a n. (a == n - 1) (mod n) <=> n = 0 /\ a = 0 \/ n divides a + 1 by thenl_ (then_ (REPEAT GEN_TAC) (ASM_CASES_TAC `n = 0`))
  [then_ (ASM_REWRITE_TAC [SUB_0; CONG_MOD_0; DIVIDES_ZERO]) ARITH_TAC;
  then_
    (then_
       (ONCE_REWRITE_TAC
          [NUMBER_RULE
             `(a == b) (mod n) <=> (a + 1 == b + 1) (mod n)`])
       (ASM_SIMP_TAC [SUB_ADD; LE_1])) (CONV_TAC NUMBER_RULE)];
|miz}));;

let CONG_MINUS1_SQUARED = Miz3_inline.prove
 (`!p. ((p - 1) EXP 2 == 1) (mod p) <=> ~(p = 0)`,
  ("@binding:Library/pocklington.ml:112:4:CONG_MINUS1_SQUARED:0", {miz|forall p. ((p - 1) EXP 2 == 1) (mod p) <=> ~(p = 0) by then_
  (then_
     (then_
        (then_ (then_ GEN_TAC (ASM_CASES_TAC `p = 0`))
           (ASM_REWRITE_TAC [CONG_MOD_0; ARITH]))
        (ONCE_REWRITE_TAC
           [NUMBER_RULE
              `(n EXP 2 == m) (mod p) <=> ((n + 1) EXP 2 == m + 2 * n + 1) (mod p)`]))
     (ASM_SIMP_TAC
        [SUB_ADD;
        LE_1;
        NUMBER_RULE
          `(p EXP 2 == 1 + 2 * n + 1) (mod p) <=> p divides (2 * (n + 1))`]))
  (CONV_TAC NUMBER_RULE);
|miz}));;

let CONG_CASES = Miz3_inline.prove
 (`!x y n. (x == y) (mod n) <=> (?q. x = q * n + y) \/ (?q. y = q * n + x)`,
  ("@binding:Library/pocklington.ml:122:4:CONG_CASES:0", {miz|forall x y n.
    (x == y) (mod n) <=>
    (exists q. x = q * n + y) \/ (exists q. y = q * n + x)
proof
  let x y n be num;
  (x == y) (mod n)
  ==> (exists q. x = q * n + y) \/ (exists q. y = q * n + x) [forward]
  proof
    forall q1 q2.
        x + n * q1 = y + n * q2
        ==> (exists q. x = q * n + y) \/ (exists q. y = q * n + x) [sufficient]
    proof
      let q1 q2 be num;
      x = n * q2 - n * q1 + y \/ y = n * q1 - n * q2 + x
      ==> (exists q. x = q * n + y) \/ (exists q. y = q * n + x) [sufficient2] by (REWRITE_TAC [GSYM LEFT_SUB_DISTRIB] THEN MESON_TAC [MULT_SYM]);
    qed by DISCH_THEN
      ((o) MP_TAC
         (MATCH_MP
            (ARITH_RULE
               `x + a = y + b ==> x = (b - a) + y \/ y = (a - b) + x`))), sufficient2;
  qed by REWRITE_TAC [cong; nat_mod; LEFT_IMP_EXISTS_THM], sufficient;
  (exists q. x = q * n + y) \/ (exists q. y = q * n + x)
  ==> (x == y) (mod n) [backward]
  proof
    now [first]
      let q be num;
      assume x = q * n + y [hyp];
      thus (x == y) (mod n) by (ASM_REWRITE_TAC [] THEN NUMBER_TAC), hyp;
    end;
    now [second]
      let q be num;
      assume y = q * n + x [hyp2];
      thus (x == y) (mod n) by (ASM_REWRITE_TAC [] THEN NUMBER_TAC), hyp2;
    end;
  qed by STRIP_TAC, first, second;
qed by EQ_TAC, forward, backward;
|miz}));;

let CONG_CASE = Miz3_inline.prove
 (`!n a x:num. a < n ==> ((x == a) (mod n) <=> ?q. x = q * n + a)`,
  ("@binding:Library/pocklington.ml:132:4:CONG_CASE:0", {miz|forall n a x.
    a < n ==> ((x == a) (mod n) <=> (exists q. x = q * n + a))
proof
  let n a x be num;
  assume a < n [hyp];
  (exists q. x = q * n + a \/ a = q * n + x)
  ==> (exists q. x = q * n + a) [forward]
  proof
    (x = 0 * n + a \/ a = 0 * n + x ==> x = 0 * n + a) /\
    (forall q.
         (x = q * n + a \/ a = q * n + x ==> x = q * n + a)
         ==> x = SUC q * n + a \/ a = SUC q * n + x
         ==> x = SUC q * n + a) [sufficient3] by (SIMP_TAC [MULT_CLAUSES; ADD_CLAUSES] THEN ASM_ARITH_TAC), hyp;
    forall q. x = q * n + a \/ a = q * n + x ==> x = q * n + a [sufficient2] by MATCH_MP_TAC num_INDUCTION, sufficient3;
  qed by MATCH_MP_TAC MONO_EXISTS, sufficient2;
  (exists q. x = q * n + a)
  ==> (exists q. x = q * n + a \/ a = q * n + x) [backward]
  proof
    forall q. x = q * n + a ==> x = q * n + a \/ a = q * n + x [sufficient4] by SIMP_TAC [];
  qed by MATCH_MP_TAC MONO_EXISTS, sufficient4;
  (exists q. x = q * n + a \/ a = q * n + x) <=>
  (exists q. x = q * n + a) [sufficient] by EQ_TAC, forward, backward;
qed by REWRITE_TAC [CONG_CASES; OR_EXISTS_THM], sufficient;
|miz}));;

let CONG_MULT_LCANCEL = Miz3_inline.prove
 (`!a n x y. coprime(a,n) /\ (a * x == a * y) (mod n) ==> (x == y) (mod n)`,
  ("@binding:Library/pocklington.ml:139:4:CONG_MULT_LCANCEL:0", {miz|forall a n x y.
    coprime (a,n) /\ (a * x == a * y) (mod n) ==> (x == y) (mod n) by NUMBER_TAC;
|miz}));;

let CONG_MULT_RCANCEL = Miz3_inline.prove
 (`!a n x y. coprime(a,n) /\ (x * a == y * a) (mod n) ==> (x == y) (mod n)`,
  ("@binding:Library/pocklington.ml:143:4:CONG_MULT_RCANCEL:0", {miz|forall a n x y.
    coprime (a,n) /\ (x * a == y * a) (mod n) ==> (x == y) (mod n) by NUMBER_TAC;
|miz}));;

let CONG_REFL = Miz3_inline.prove
 (`!x n. (x == x) (mod n)`,
  ("@binding:Library/pocklington.ml:147:4:CONG_REFL:0", {miz|forall x n. (x == x) (mod n) by NUMBER_TAC;
|miz}));;

let EQ_IMP_CONG = Miz3_inline.prove
 (`!a b n. a = b ==> (a == b) (mod n)`,
  ("@binding:Library/pocklington.ml:151:4:EQ_IMP_CONG:0", {miz|forall a b n. a = b ==> (a == b) (mod n) by SIMP_TAC [CONG_REFL];
|miz}));;

let CONG_SYM = Miz3_inline.prove
 (`!x y n. (x == y) (mod n) <=> (y == x) (mod n)`,
  ("@binding:Library/pocklington.ml:155:4:CONG_SYM:0", {miz|forall x y n. (x == y) (mod n) <=> (y == x) (mod n) by NUMBER_TAC;
|miz}));;

let CONG_TRANS = Miz3_inline.prove
 (`!x y z n. (x == y) (mod n) /\ (y == z) (mod n) ==> (x == z) (mod n)`,
  ("@binding:Library/pocklington.ml:159:4:CONG_TRANS:0", {miz|forall x y z n.
    (x == y) (mod n) /\ (y == z) (mod n) ==> (x == z) (mod n) by NUMBER_TAC;
|miz}));;

let CONG_ADD = Miz3_inline.prove
 (`!x x' y y'.
     (x == x') (mod n) /\ (y == y') (mod n) ==> (x + y == x' + y') (mod n)`,
  ("@binding:Library/pocklington.ml:163:4:CONG_ADD:0", {miz|parameter n be num;
forall x x' y y'.
    (x == x') (mod n) /\ (y == y') (mod n)
    ==> (x + y == x' + y') (mod n) by NUMBER_TAC;
|miz}));;

let CONG_MULT = Miz3_inline.prove
 (`!x x' y y'.
     (x == x') (mod n) /\ (y == y') (mod n) ==> (x * y == x' * y') (mod n)`,
  ("@binding:Library/pocklington.ml:168:4:CONG_MULT:0", {miz|parameter n be num;
forall x x' y y'.
    (x == x') (mod n) /\ (y == y') (mod n)
    ==> (x * y == x' * y') (mod n) by NUMBER_TAC;
|miz}));;

let CONG_MULT_1 = Miz3_inline.prove
 (`!n x y. (x == 1) (mod n) /\ (y == 1) (mod n) ==> (x * y == 1) (mod n)`,
  ("@binding:Library/pocklington.ml:173:4:CONG_MULT_1:0", {miz|forall n x y.
    (x == 1) (mod n) /\ (y == 1) (mod n) ==> (x * y == 1) (mod n) by NUMBER_TAC;
|miz}));;

let CONG_EXP = Miz3_inline.prove
 (`!n k x y. (x == y) (mod n) ==> (x EXP k == y EXP k) (mod n)`,
  ("@binding:Library/pocklington.ml:177:4:CONG_EXP:0", {miz|forall n k x y. (x == y) (mod n) ==> (x EXP k == y EXP k) (mod n)
proof
  let n be num;
  forall x y. (x == y) (mod n) ==> (x EXP 0 == y EXP 0) (mod n) [base] by ASM_SIMP_TAC [CONG_MULT; EXP; CONG_REFL];
  now [step]
    let k be num;
    assume forall x y. (x == y) (mod n) ==> (x EXP k == y EXP k) (mod n) [hyp];
    thus forall x y. (x == y) (mod n) ==> (x EXP SUC k == y EXP SUC k) (mod n) by ASM_SIMP_TAC [CONG_MULT; EXP; CONG_REFL], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let CONG_EXP_1 = Miz3_inline.prove
 (`!x n k. (x == 1) (mod n) ==> (x EXP k == 1) (mod n)`,
  ("@binding:Library/pocklington.ml:181:4:CONG_EXP_1:0", {miz|forall x n k. (x == 1) (mod n) ==> (x EXP k == 1) (mod n)
proof
  let x n k be num;
qed by (DISCH_THEN ((o) ((o) MP_TAC (SPEC `k:num`)) (MATCH_MP CONG_EXP)) THEN REWRITE_TAC [EXP_ONE]);
|miz}));;

let CONG_SUB = Miz3_inline.prove
 (`!x x' y y'.
     (x == x') (mod n) /\ (y == y') (mod n) /\ y <= x /\ y' <= x'
     ==> (x - y == x' - y') (mod n)`,
  ("@binding:Library/pocklington.ml:187:4:CONG_SUB:0", {miz|parameter n be num;
forall x x' y y'.
    (x == x') (mod n) /\ (y == y') (mod n) /\ y <= x /\ y' <= x'
    ==> (x - y == x' - y') (mod n)
proof
  let x x' y y' be num;
  forall q1 q2 q1' q2'.
      x + n * q1 = x' + n * q2 /\
      y + n * q1' = y' + n * q2' /\
      y <= x /\
      y' <= x'
      ==> (exists q1 q2. x - y + n * q1 = x' - y' + n * q2) [sufficient3]
  proof
    let q1 q2 q1' q2' be num;
    x - y + n * q1 + n * q2' = x' - y' + n * q2 + n * q1'
    ==> (exists q1 q2. x - y + n * q1 = x' - y' + n * q2) [sufficient4] by (REWRITE_TAC [GSYM LEFT_ADD_DISTRIB] THEN MESON_TAC []);
  qed by DISCH_THEN
    ((o) MP_TAC
       (MATCH_MP
          (ARITH_RULE
             `(x + a = x' + a') /\ (y + b = y' + b') /\ y <= x /\ y' <= x'
      ==> ((x - y) + (a + b') = (x' - y') + (a' + b))`))), sufficient4;
  (exists q1 q2 q1' q2'.
       x + n * q1 = x' + n * q2 /\
       y + n * q1' = y' + n * q2' /\
       y <= x /\
       y' <= x')
  ==> (exists q1 q2. x - y + n * q1 = x' - y' + n * q2) [sufficient2] by REWRITE_TAC [LEFT_IMP_EXISTS_THM], sufficient3;
  (exists q1 q2. x + n * q1 = x' + n * q2) /\
  (exists q1 q2. y + n * q1 = y' + n * q2) /\
  y <= x /\
  y' <= x'
  ==> (exists q1 q2. x - y + n * q1 = x' - y' + n * q2) [sufficient] by REWRITE_TAC [LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM], sufficient2;
qed by REWRITE_TAC [cong; nat_mod], sufficient;
|miz}));;

let CONG_MULT_LCANCEL_EQ = Miz3_inline.prove
 (`!a n x y. coprime(a,n) ==> ((a * x == a * y) (mod n) <=> (x == y) (mod n))`,
  ("@binding:Library/pocklington.ml:199:4:CONG_MULT_LCANCEL_EQ:0", {miz|forall a n x y.
    coprime (a,n) ==> ((a * x == a * y) (mod n) <=> (x == y) (mod n)) by NUMBER_TAC;
|miz}));;

let CONG_MULT_RCANCEL_EQ = Miz3_inline.prove
 (`!a n x y. coprime(a,n) ==> ((x * a == y * a) (mod n) <=> (x == y) (mod n))`,
  ("@binding:Library/pocklington.ml:203:4:CONG_MULT_RCANCEL_EQ:0", {miz|forall a n x y.
    coprime (a,n) ==> ((x * a == y * a) (mod n) <=> (x == y) (mod n)) by NUMBER_TAC;
|miz}));;

let CONG_ADD_LCANCEL_EQ = Miz3_inline.prove
 (`!a n x y. (a + x == a + y) (mod n) <=> (x == y) (mod n)`,
  ("@binding:Library/pocklington.ml:207:4:CONG_ADD_LCANCEL_EQ:0", {miz|forall a n x y. (a + x == a + y) (mod n) <=> (x == y) (mod n) by NUMBER_TAC;
|miz}));;

let CONG_ADD_RCANCEL_EQ = Miz3_inline.prove
 (`!a n x y. (x + a == y + a) (mod n) <=> (x == y) (mod n)`,
  ("@binding:Library/pocklington.ml:211:4:CONG_ADD_RCANCEL_EQ:0", {miz|forall a n x y. (x + a == y + a) (mod n) <=> (x == y) (mod n) by NUMBER_TAC;
|miz}));;

let CONG_ADD_RCANCEL = Miz3_inline.prove
 (`!a n x y. (x + a == y + a) (mod n) ==> (x == y) (mod n)`,
  ("@binding:Library/pocklington.ml:215:4:CONG_ADD_RCANCEL:0", {miz|forall a n x y. (x + a == y + a) (mod n) ==> (x == y) (mod n) by NUMBER_TAC;
|miz}));;

let CONG_ADD_LCANCEL = Miz3_inline.prove
 (`!a n x y. (a + x == a + y) (mod n) ==> (x == y) (mod n)`,
  ("@binding:Library/pocklington.ml:219:4:CONG_ADD_LCANCEL:0", {miz|forall a n x y. (a + x == a + y) (mod n) ==> (x == y) (mod n) by NUMBER_TAC;
|miz}));;

let CONG_ADD_LCANCEL_EQ_0 = Miz3_inline.prove
 (`!a n x. (a + x == a) (mod n) <=> (x == 0) (mod n)`,
  ("@binding:Library/pocklington.ml:223:4:CONG_ADD_LCANCEL_EQ_0:0", {miz|forall a n x. (a + x == a) (mod n) <=> (x == 0) (mod n) by NUMBER_TAC;
|miz}));;

let CONG_ADD_RCANCEL_EQ_0 = Miz3_inline.prove
 (`!a n x. (x + a == a) (mod n) <=> (x == 0) (mod n)`,
  ("@binding:Library/pocklington.ml:227:4:CONG_ADD_RCANCEL_EQ_0:0", {miz|forall a n x. (x + a == a) (mod n) <=> (x == 0) (mod n) by NUMBER_TAC;
|miz}));;

let CONG_MULT_LCANCEL_ALL = Miz3_inline.prove
 (`!a x y n. (a * x == a * y) (mod (a * n)) <=> a = 0 \/ (x == y) (mod n)`,
  ("@binding:Library/pocklington.ml:231:4:CONG_MULT_LCANCEL_ALL:0", {miz|forall a x y n.
    (a * x == a * y) (mod (a * n)) <=> a = 0 \/ (x == y) (mod n) by then_
  (then_
     (then_ (then_ (REPEAT GEN_TAC) (ASM_CASES_TAC `a = 0`))
        (ASM_REWRITE_TAC [])) (POP_ASSUM MP_TAC)) NUMBER_TAC;
|miz}));;

let CONG_LMUL = (Miz3_inline.theorem "@binding:Library/pocklington.ml:236:4:CONG_LMUL:0" {miz|forall a x y n. (x == y) (mod n) ==> (a * x == a * y) (mod n) by NUMBER_RULE;
|miz});;

let CONG_RMUL = (Miz3_inline.theorem "@binding:Library/pocklington.ml:239:4:CONG_RMUL:0" {miz|forall x y a n. (x == y) (mod n) ==> (x * a == y * a) (mod n) by NUMBER_RULE;
|miz});;

let CONG_IMP_EQ = Miz3_inline.prove
 (`!x y n. x < n /\ y < n /\ (x == y) (mod n) ==> x = y`,
  ("@binding:Library/pocklington.ml:242:4:CONG_IMP_EQ:0", {miz|forall x y n. x < n /\ y < n /\ (x == y) (mod n) ==> x = y by then_
  (then_ (then_ (REPEAT GEN_TAC) (ASM_CASES_TAC `n = 0`))
     (ASM_REWRITE_TAC [LT])) (ASM_MESON_TAC [CONG; MOD_LT]);
|miz}));;

let CONG_DIVIDES_MODULUS = Miz3_inline.prove
 (`!x y m n. (x == y) (mod m) /\ n divides m ==> (x == y) (mod n)`,
  ("@binding:Library/pocklington.ml:247:4:CONG_DIVIDES_MODULUS:0", {miz|forall x y m n. (x == y) (mod m) /\ n divides m ==> (x == y) (mod n) by NUMBER_TAC;
|miz}));;

let CONG_0_DIVIDES = Miz3_inline.prove
 (`!n x. (x == 0) (mod n) <=> n divides x`,
  ("@binding:Library/pocklington.ml:251:4:CONG_0_DIVIDES:0", {miz|forall n x. (x == 0) (mod n) <=> n divides x by NUMBER_TAC;
|miz}));;

let CONG_1_DIVIDES = Miz3_inline.prove
 (`!n x. (x == 1) (mod n) ==> n divides (x - 1)`,
  ("@binding:Library/pocklington.ml:255:4:CONG_1_DIVIDES:0", {miz|forall n x. (x == 1) (mod n) ==> n divides x - 1 by then_
  (then_
     (then_
        (then_
           (then_
              (then_
                 (then_ (REPEAT GEN_TAC)
                    (REWRITE_TAC [divides; cong; nat_mod]))
                 (REWRITE_TAC [LEFT_IMP_EXISTS_THM])) (REPEAT GEN_TAC))
           (DISCH_THEN
              ((o) MP_TAC
                 (MATCH_MP
                    (ARITH_RULE
                       `(x + q1 = 1 + q2) ==> ~(x = 0) ==> (x - 1 = q2 - q1)`)))))
        (ASM_CASES_TAC `x = 0`))
     (ASM_REWRITE_TAC [ARITH; GSYM LEFT_SUB_DISTRIB]))
  (ASM_MESON_TAC [MULT_CLAUSES]);
|miz}));;

let CONG_1_DIVIDES_EQ = Miz3_inline.prove
 (`!n x. (x == 1) (mod n) <=> (x = 0 ==> n = 1) /\ n divides (x - 1)`,
  ("@binding:Library/pocklington.ml:265:4:CONG_1_DIVIDES_EQ:0", {miz|forall n x. (x == 1) (mod n) <=> (x = 0 ==> n = 1) /\ n divides x - 1 by thenl_
  (then_ (then_ (REPEAT GEN_TAC) (ASM_CASES_TAC `x = 0`))
     (ASM_REWRITE_TAC []))
  [then_
     (then_
        (REWRITE_TAC
           [NUMBER_RULE `(0 == a) (mod n) <=> n divides a`])
        (CONV_TAC NUM_REDUCE_CONV)) (REWRITE_TAC [DIVIDES_ONE; DIVIDES_0]);
  then_
    (then_
       (then_ (ONCE_REWRITE_TAC [CONG_SYM])
          (ONCE_REWRITE_TAC [CONG_SUB_CASES])) (ASM_SIMP_TAC [LE_1]))
    (CONV_TAC NUMBER_RULE)];
|miz}));;

let CONG_DIVIDES = Miz3_inline.prove
 (`!x y n. (x == y) (mod n) ==> (n divides x <=> n divides y)`,
  ("@binding:Library/pocklington.ml:273:4:CONG_DIVIDES:0", {miz|forall x y n. (x == y) (mod n) ==> (n divides x <=> n divides y) by NUMBER_TAC;
|miz}));;

let CONG_COPRIME = Miz3_inline.prove
 (`!x y n. (x == y) (mod n) ==> (coprime(n,x) <=> coprime(n,y))`,
  ("@binding:Library/pocklington.ml:277:4:CONG_COPRIME:0", {miz|forall x y n. (x == y) (mod n) ==> (coprime (n,x) <=> coprime (n,y)) by NUMBER_TAC;
|miz}));;

let CONG_GCD_RIGHT = Miz3_inline.prove
 (`!x y n. (x == y) (mod n) ==> gcd(n,x) = gcd(n,y)`,
  ("@binding:Library/pocklington.ml:281:4:CONG_GCD_RIGHT:0", {miz|forall x y n. (x == y) (mod n) ==> gcd (n,x) = gcd (n,y) by NUMBER_TAC;
|miz}));;

let CONG_GCD_LEFT = Miz3_inline.prove
 (`!x y n. (x == y) (mod n) ==> gcd(x,n) = gcd(y,n)`,
  ("@binding:Library/pocklington.ml:285:4:CONG_GCD_LEFT:0", {miz|forall x y n. (x == y) (mod n) ==> gcd (x,n) = gcd (y,n) by NUMBER_TAC;
|miz}));;

let CONG_MOD = Miz3_inline.prove
 (`!a n. (a MOD n == a) (mod n)`,
  ("@binding:Library/pocklington.ml:289:4:CONG_MOD:0", {miz|!a n. (a MOD n == a) (num_mod n) [1]
proof
  let a n be num;
  n = 0 ==> (a MOD n == a) (num_mod n) [2]
  proof
    assume n = 0 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [CONG_REFL; MOD_ZERO]),3;
  ~(n = 0) ==> (a MOD n == a) (num_mod n) [4]
  proof
    assume ~(n = 0) [5];
    a MOD n < n ==> a = a DIV n * n + a MOD n ==> (a MOD n == a) (num_mod n) [6]
    proof
      assume a MOD n < n [7];
      a MOD n + n * a DIV n = (a DIV n * n + a MOD n) + n * 0 [8]
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; ADD_AC; MULT_AC]),5,7;
      ?q1 q2. a MOD n + n * q1 = (a DIV n * n + a MOD n) + n * q2 [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "a DIV n"; parse_term "0"]),5,7,8;
      (a MOD n == a DIV n * n + a MOD n) (num_mod n) [10]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [cong; nat_mod]),5,7,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (fun th -> GEN_REWRITE_TAC ((o) RATOR_CONV RAND_CONV) [th])),5,7,10;
    a = a DIV n * n + a MOD n /\ a MOD n < n ==> (a MOD n == a) (num_mod n) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)),5,6;
    (!m. m = m DIV n * n + m MOD n /\ m MOD n < n) ==> (a MOD n == a) (num_mod n) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "a:num")))),5,11;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP DIVISION))),5,12;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),2,4;
|miz}));;

let MOD_MULT_CONG = Miz3_inline.prove
 (`!a b x y. ((x MOD (a * b) == y) (mod a) <=> (x == y) (mod a))`,
  ("@binding:Library/pocklington.ml:301:4:MOD_MULT_CONG:0", {miz|forall a b x y. (x MOD (a * b) == y) (mod a) <=> (x == y) (mod a)
proof
  let a b x y be num;
  exists m. (x MOD (a * b) == x) (mod m) /\ a divides m [sufficient2]
  proof
    take a * b;
  qed by ASM_SIMP_TAC [CONG_MOD; MULT_EQ_0; DIVIDES_RMUL; DIVIDES_REFL];
  (x MOD (a * b) == x) (mod a) [sufficient] by MATCH_MP_TAC CONG_DIVIDES_MODULUS, sufficient2;
qed by SUBGOAL_THEN `(x MOD (a * b) == x) (mod a)`
  (fun th -> MESON_TAC [th; CONG_TRANS; CONG_SYM]), sufficient;
|miz}));;

let CONG_MOD_LT = Miz3_inline.prove
 (`!y. y < n ==> (x MOD n = y <=> (x == y) (mod n))`,
  ("@binding:Library/pocklington.ml:308:4:CONG_MOD_LT:0", {miz|parameter x n be num;
forall y. y < n ==> (x MOD n = y <=> (x == y) (mod n)) by MESON_TAC [MOD_LT; CONG; LT];
|miz}));;

let MOD_UNIQUE = Miz3_inline.prove
 (`!m n p. m MOD n = p <=> ((n = 0 /\ m = p) \/ p < n) /\ (m == p) (mod n)`,
  ("@binding:Library/pocklington.ml:312:4:MOD_UNIQUE:0", {miz|forall m n p.
    m MOD n = p <=> (n = 0 /\ m = p \/ p < n) /\ (m == p) (mod n) by then_
  (then_
     (thenl_
        (then_ (then_ (REPEAT GEN_TAC) (ASM_CASES_TAC `n = 0`))
           (ASM_REWRITE_TAC [CONG_MOD_0; LT]))
        [ASM_MESON_TAC [DIVISION_0]; ALL_TAC]) (ASM_SIMP_TAC [CONG]))
  (ASM_MESON_TAC [DIVISION; MOD_LT]);
|miz}));;

let CONG_DIV = Miz3_inline.prove
 (`!m n a b.
        ~(m = 0) /\ (a == m * b) (mod (m * n)) ==> (a DIV m == b) (mod n)`,
  ("@binding:Library/pocklington.ml:319:4:CONG_DIV:0", {miz|forall m n a b.
    ~(m = 0) /\ (a == m * b) (mod (m * n)) ==> (a DIV m == b) (mod n) by MESON_TAC [CONG_DIV2; DIV_MULT];
|miz}));;

let CONG_DIV_COPRIME = Miz3_inline.prove
 (`!m n a b.
        coprime(m,n) /\ m divides a /\ (a == m * b) (mod n)
        ==> (a DIV m == b) (mod n)`,
  ("@binding:Library/pocklington.ml:324:4:CONG_DIV_COPRIME:0", {miz|forall m n a b.
    coprime (m,n) /\ m divides a /\ (a == m * b) (mod n)
    ==> (a DIV m == b) (mod n) by then_
  (then_
     (then_
        (then_
           (then_
              (then_
                 (then_ (REPEAT GEN_TAC) (ASM_CASES_TAC `m = 0`))
                 (ASM_SIMP_TAC [COPRIME_0; CONG_MOD_1])) STRIP_TAC)
           (ASM_REWRITE_TAC [])) (MATCH_MP_TAC CONG_DIV))
     (REPEAT (POP_ASSUM MP_TAC))) (CONV_TAC NUMBER_RULE);
|miz}));;

let CONG_SQUARE_1_PRIME_POWER = Miz3_inline.prove
 (`!p k x.
        prime p /\ ~(p = 2)
        ==> ((x EXP 2 == 1) (mod (p EXP k)) <=>
             (x == 1) (mod (p EXP k)) \/ (x == p EXP k - 1) (mod (p EXP k)))`,
  ("@binding:Library/pocklington.ml:333:4:CONG_SQUARE_1_PRIME_POWER:0", {miz|forall p k x.
    prime p /\ ~(p = 2)
    ==> ((x EXP 2 == 1) (mod (p EXP k)) <=>
         (x == 1) (mod (p EXP k)) \/ (x == p EXP k - 1) (mod (p EXP k))) by thenl_
  (then_
     (then_
        (then_
           (then_
              (then_
                 (then_
                    (then_
                       (then_
                          (then_
                             (then_
                                (then_
                                   (then_ (REPEAT GEN_TAC)
                                      (ASM_CASES_TAC `k = 0`))
                                   (ASM_REWRITE_TAC [EXP; CONG_MOD_1]))
                                (ASM_CASES_TAC `p = 0`))
                             (ASM_REWRITE_TAC [PRIME_0]))
                          (ASM_CASES_TAC `p = 1`))
                       (ASM_REWRITE_TAC [PRIME_1])) STRIP_TAC)
                 (ASM_REWRITE_TAC [CONG_MINUS1; CONG_1_DIVIDES_EQ]))
              (ASM_REWRITE_TAC [EXP_EQ_0; EXP_EQ_1]))
           (ASM_CASES_TAC `x = 0`))
        (ASM_REWRITE_TAC [ADD_CLAUSES; DIVIDES_ONE; EXP_EQ_1; ARITH]))
     (SUBGOAL_THEN `x EXP 2 - 1 = (x - 1) * (x + 1)` SUBST1_TAC))
  [then_
     (then_
        (then_ (REWRITE_TAC [GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_MUL])
           (ASM_SIMP_TAC [GSYM INT_OF_NUM_SUB; EXP_EQ_0; LE_1]))
        (REWRITE_TAC [GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_POW]))
     INT_ARITH_TAC;
  then_
    (then_
       (then_
          (then_
             (then_
                (then_ (MATCH_MP_TAC PRIME_DIVPROD_POW_GEN_EQ)
                   (ASM_REWRITE_TAC [])) (ONCE_REWRITE_TAC [GCD_SYM]))
             (REWRITE_TAC [DIVIDES_GCD]))
          (DISCH_THEN ((o) MP_TAC (MATCH_MP DIVIDES_SUB))))
       (ASM_SIMP_TAC
          [ARITH_RULE `~(x = 0) ==> (x + 1) - (x - 1) = 2`]))
    (ASM_SIMP_TAC [DIVIDES_PRIME_PRIME; PRIME_2])];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Some things when we know more about the order.                            *)
(* ------------------------------------------------------------------------- *)

let CONG_LT = Miz3_inline.prove
 (`!x y n. y < n ==> ((x == y) (mod n) <=> ?d. x = d * n + y)`,
  ("@binding:Library/pocklington.ml:361:4:CONG_LT:0", {miz|forall x y n.
    y < n ==> ((x == y) (mod n) <=> (exists d. x = d * n + y)) by thenl_
  (then_
     (then_
        (then_
           (then_
              (then_
                 (thenl_
                    (then_
                       (then_
                          (thenl_
                             (then_
                                (then_
                                   (then_
                                      (then_
                                         (REWRITE_TAC
                                            [GSYM INT_OF_NUM_EQ;
                                            GSYM INT_OF_NUM_LT;
                                            GSYM INT_OF_NUM_ADD;
                                            GSYM INT_OF_NUM_MUL])
                                         (REWRITE_TAC
                                            [num_congruent; int_congruent]))
                                      (REWRITE_TAC
                                         [INT_ARITH
                                            `x = m * n + y <=> x - y:int = n * m`]))
                                   (REPEAT STRIP_TAC)) EQ_TAC)
                             [ALL_TAC; MESON_TAC []])
                          (DISCH_THEN (X_CHOOSE_TAC `d:int`)))
                       (DISJ_CASES_TAC (SPEC `d:int` INT_IMAGE)))
                    [ASM_MESON_TAC []; ALL_TAC])
                 (FIRST_X_ASSUM
                    (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC)))
              (FIRST_X_ASSUM
                 ((o) SUBST_ALL_TAC
                    (MATCH_MP
                       (INT_ARITH
                          `x - y:int = n * --m ==> y = x + n * m`)))))
           (POP_ASSUM MP_TAC))
        (DISJ_CASES_TAC (ARITH_RULE `m = 0 \/ 1 <= m`)))
     (ASM_REWRITE_TAC
        [INT_MUL_RZERO; INT_ARITH `x - (x + a):int = --a`]))
  [then_ (then_ STRIP_TAC (EXISTS_TAC `0`)) INT_ARITH_TAC;
  then_
    (then_
       (then_ (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [LE_EXISTS])))
          (DISCH_THEN (X_CHOOSE_THEN `p:num` SUBST1_TAC)))
       (REWRITE_TAC [INT_OF_NUM_ADD; INT_OF_NUM_MUL; INT_OF_NUM_LT]))
    ARITH_TAC];
|miz}));;

let CONG_LE = Miz3_inline.prove
 (`!x y n. y <= x ==> ((x == y) (mod n) <=> ?q. x = q * n + y)`,
  ("@binding:Library/pocklington.ml:381:4:CONG_LE:0", {miz|forall x y n.
    y <= x ==> ((x == y) (mod n) <=> (exists q. x = q * n + y))
proof
  forall x y n.
      y <= x ==> ((x - y == 0) (mod n) <=> (exists q. x - y = q * n)) [sufficient3] by (REWRITE_TAC [CONG_0; divides] THEN MESON_TAC [MULT_SYM]);
  forall x y n.
      y <= x
      ==> ((if y <= x then (x - y == 0) (mod n) else (y - x == 0) (mod n)) <=>
           (exists q. x = q * n + y)) [sufficient2] by SIMP_TAC [ARITH_RULE `y <= x ==> (x = a + y <=> x - y = a)`], sufficient3;
  forall x y n.
      y <= x ==> ((y == x) (mod n) <=> (exists q. x = q * n + y)) [sufficient] by ONCE_REWRITE_TAC [CONG_SUB_CASES], sufficient2;
qed by ONCE_REWRITE_TAC [CONG_SYM], sufficient;
|miz}));;

let CONG_TO_1 = Miz3_inline.prove
 (`!a n. (a == 1) (mod n) <=> a = 0 /\ n = 1 \/ ?m. a = 1 + m * n`,
  ("@binding:Library/pocklington.ml:387:4:CONG_TO_1:0", {miz|forall a n.
    (a == 1) (mod n) <=> a = 0 /\ n = 1 \/ (exists m. a = 1 + m * n) by then_
  (thenl_
     (then_
        (then_
           (thenl_
              (then_
                 (then_ (REPEAT STRIP_TAC)
                    (ASM_CASES_TAC `n = 1`))
                 (ASM_REWRITE_TAC [CONG_MOD_1]))
              [MESON_TAC
                 [ARITH_RULE `n = 0 \/ n = 1 + (n - 1) * 1`];
              ALL_TAC])
           (DISJ_CASES_TAC
              (ARITH_RULE `a = 0 \/ ~(a = 0) /\ 1 <= a`)))
        (ASM_SIMP_TAC [CONG_LE])) [ALL_TAC; MESON_TAC [ADD_SYM; MULT_SYM]])
  (ASM_MESON_TAC
     [CONG_SYM; CONG_0; DIVIDES_ONE; ARITH_RULE `~(0 = 1 + a)`]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* In particular two common cases.                                           *)
(* ------------------------------------------------------------------------- *)

let EVEN_MOD_2 = Miz3_inline.prove
 (`EVEN n <=> (n == 0) (mod 2)`,
  ("@binding:Library/pocklington.ml:400:4:EVEN_MOD_2:0", {miz|parameter n be num;
EVEN n <=> (n == 0) (mod 2) by SIMP_TAC [EVEN_EXISTS; CONG_LT; ARITH; ADD_CLAUSES; MULT_AC];
|miz}));;

let ODD_MOD_2 = Miz3_inline.prove
 (`ODD n <=> (n == 1) (mod 2)`,
  ("@binding:Library/pocklington.ml:404:4:ODD_MOD_2:0", {miz|parameter n be num;
ODD n <=> (n == 1) (mod 2) by SIMP_TAC [ODD_EXISTS; CONG_LT; ARITH; ADD_CLAUSES; ADD1; MULT_AC];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Conversion to evaluate congruences.                                       *)
(* ------------------------------------------------------------------------- *)

let CONG_CONV =
  let pth = Miz3_inline.prove
   (`(x == y) (mod n) <=>
     if x <= y then n divides (y - x) else n divides (x - y)`,
    ("@binding:Library/pocklington.ml:413:12:__miz3_local_16328:0", {miz|parameter n x y be num;
(x == y) (mod n) <=>
(if x <= y then n divides y - x else n divides x - y) by (ONCE_REWRITE_TAC [CONG_SUB_CASES] THEN REWRITE_TAC [CONG_0_DIVIDES]);
|miz})) in
  GEN_REWRITE_CONV I [pth] THENC
  RATOR_CONV(LAND_CONV NUM_LE_CONV) THENC
  GEN_REWRITE_CONV I [COND_CLAUSES] THENC
  RAND_CONV NUM_SUB_CONV THENC
  DIVIDES_CONV;;

(* ------------------------------------------------------------------------- *)
(* Some basic theorems about solving congruences.                            *)
(* ------------------------------------------------------------------------- *)

let CONG_SOLVE_EQ = Miz3_inline.prove
 (`!n a b. (?x. (a * x == b) (mod n)) <=> gcd(a,n) divides b`,
  ("@binding:Library/pocklington.ml:427:4:CONG_SOLVE_EQ:0", {miz|forall n a b. (exists x. (a * x == b) (mod n)) <=> gcd (a,n) divides b by then_
  (then_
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
                                   (thenl_ (then_ (REPEAT GEN_TAC) EQ_TAC)
                                      [NUMBER_TAC; ALL_TAC])
                                   (ASM_CASES_TAC `a = 0`))
                                (ASM_REWRITE_TAC [MULT_CLAUSES; GCD_0]))
                             [NUMBER_TAC;
                             REWRITE_TAC [divides; LEFT_IMP_EXISTS_THM]])
                          (X_GEN_TAC `c:num`))
                       (DISCH_THEN SUBST1_TAC))
                    (FIRST_ASSUM
                       ((o) ((o) MP_TAC (SPEC `n:num`))
                          (MATCH_MP BEZOUT_GCD_STRONG))))
                 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]))
              (MAP_EVERY X_GEN_TAC [`x:num`; `y:num`]))
           STRIP_TAC) (EXISTS_TAC `c * x:num`))
     (POP_ASSUM MP_TAC)) (CONV_TAC NUMBER_RULE);
|miz}));;

let CONG_SOLVE_LT_EQ = Miz3_inline.prove
 (`!n a b. (?x. x < n /\ (a * x == b) (mod n)) <=>
           ~(n = 0) /\ gcd(a,n) divides b`,
  ("@binding:Library/pocklington.ml:438:4:CONG_SOLVE_LT_EQ:0", {miz|forall n a b.
    (exists x. x < n /\ (a * x == b) (mod n)) <=>
    ~(n = 0) /\ gcd (a,n) divides b by then_
  (then_
     (then_
        (then_
           (then_
              (then_
                 (then_
                    (then_ (REPEAT STRIP_TAC)
                       (ASM_CASES_TAC `n = 0`))
                    (ASM_REWRITE_TAC [CONJUNCT1 LT]))
                 (REWRITE_TAC [GSYM CONG_SOLVE_EQ]))
              (MATCH_MP_TAC
                 (MESON [DIVISION]
                    `~(n = 0) /\ (!y. P y ==> P(y MOD n))
    ==> ((?y. y < n /\ P y) <=> (?y. P y))`)))
           (ASM_REWRITE_TAC [])) (X_GEN_TAC `x:num`))
     (MATCH_MP_TAC
        (NUMBER_RULE
           `(x == y) (mod n) ==> (a * x == b) (mod n) ==> (a * y == b) (mod n)`)))
  (ASM_SIMP_TAC [CONG_RMOD; CONG_REFL]);
|miz}));;

let CONG_SOLVE = Miz3_inline.prove
 (`!a b n. coprime(a,n) ==> ?x. (a * x == b) (mod n)`,
  ("@binding:Library/pocklington.ml:450:4:CONG_SOLVE:0", {miz|forall a b n. coprime (a,n) ==> (exists x. (a * x == b) (mod n)) by (REWRITE_TAC [CONG_SOLVE_EQ] THEN CONV_TAC NUMBER_RULE);
|miz}));;

let CONG_SOLVE_UNIQUE = Miz3_inline.prove
 (`!a b n. coprime(a,n) /\ ~(n = 0) ==> ?!x. x < n /\ (a * x == b) (mod n)`,
  ("@binding:Library/pocklington.ml:454:4:CONG_SOLVE_UNIQUE:0", {miz|forall a b n.
    coprime (a,n) /\ ~(n = 0)
    ==> (existsunique x. x < n /\ (a * x == b) (mod n))
proof
  let a b n be num;
  assume coprime (a,n) /\ ~(n = 0) [hyp];
  (exists x. (a * x == b) (mod n))
  ==> (exists x.
           (x < n /\ (a * x == b) (mod n)) /\
           (forall y. y < n /\ (a * y == b) (mod n) ==> y = x)) [sufficient3]
  proof
    assume exists x. (a * x == b) (mod n) [given];
    consider x such that (a * x == b) (mod n) [given_fact] by MESON_TAC, given;
    take x MOD n;
    (x MOD n < n /\ (a * x MOD n == b) (mod n)) /\
    (x MOD n < n /\ (a * x MOD n == b) (mod n)
     ==> (forall y. y < n /\ (a * y == b) (mod n) ==> y = x MOD n)) [sufficient4]
    proof
      thus x MOD n < n /\ (a * x MOD n == b) (mod n)
      proof
        exists y. (a * x MOD n == y) (mod n) /\ (y == b) (mod n) [sufficient9]
        proof
          take a * x;
          (a == a) (mod n) /\ (x MOD n == x) (mod n) [sufficient11] by (REWRITE_TAC [CONG_REFL] THEN ASM_SIMP_TAC [CONG; MOD_MOD_REFL]), hyp, given_fact;
          (a * x MOD n == a * x) (mod n) [sufficient10] by MATCH_MP_TAC CONG_MULT, sufficient11;
        qed by ASM_REWRITE_TAC [], hyp, given_fact, sufficient10;
        (a * x MOD n == b) (mod n) [sufficient8] by MATCH_MP_TAC CONG_TRANS, sufficient9;
      qed by ASM_SIMP_TAC [DIVISION], hyp, given_fact, sufficient8;
      thus x MOD n < n /\ (a * x MOD n == b) (mod n)
      ==> (forall y. y < n /\ (a * y == b) (mod n) ==> y = x MOD n)
      proof
        assume x MOD n < n /\ (a * x MOD n == b) (mod n) [hyp2];
        let y be num;
        assume y < n /\ (a * y == b) (mod n) [hyp3];
        exists y'. y = y' /\ y' = x MOD n [sufficient5]
        proof
          take y MOD n;
          thus y = y MOD n by ASM_SIMP_TAC [MOD_LT], hyp, given_fact, hyp2, hyp3;
          thus y MOD n = x MOD n
          proof
            exists a. coprime (a,n) /\ (a * y == a * x) (mod n) [sufficient7] by (EXISTS_TAC `a:num` THEN ASM_MESON_TAC [CONG_TRANS; CONG_SYM]), hyp, given_fact, hyp2, hyp3;
            (y == x) (mod n) [sufficient6] by MATCH_MP_TAC CONG_MULT_LCANCEL, sufficient7;
          qed by ASM_SIMP_TAC [GSYM CONG], hyp, given_fact, hyp2, hyp3, sufficient6;
        end;
      qed by MATCH_MP_TAC EQ_TRANS, sufficient5;
    end;
  qed by MATCH_MP_TAC (TAUT `a /\ (a ==> b) ==> a /\ b`), sufficient4;
  (coprime (a,n) ==> (exists x. (a * x == b) (mod n)))
  ==> (exists x.
           (x < n /\ (a * x == b) (mod n)) /\
           (forall y. y < n /\ (a * y == b) (mod n) ==> y = x)) [sufficient2] by ASM_REWRITE_TAC [], hyp, sufficient3;
  exists x.
      (x < n /\ (a * x == b) (mod n)) /\
      (forall y. y < n /\ (a * y == b) (mod n) ==> y = x) [sufficient] by MP_TAC
    (SPECL [`a:num`; `b:num`; `n:num`]
       CONG_SOLVE), hyp, sufficient2;
qed by REWRITE_TAC [EXISTS_UNIQUE], sufficient;
|miz}));;

let CONG_SOLVE_UNIQUE_NONTRIVIAL = Miz3_inline.prove
 (`!a p x. prime p /\ coprime(p,a) /\ 0 < x /\ x < p
           ==> ?!y. 0 < y /\ y < p /\ (x * y == a) (mod p)`,
  ("@binding:Library/pocklington.ml:472:4:CONG_SOLVE_UNIQUE_NONTRIVIAL:0", {miz|!a p x.
    prime p /\ num_coprime (p,a) /\ 0 < x /\ x < p
    ==> (?!y. 0 < y /\ y < p /\ (x * y == a) (num_mod p)) [1]
proof
  !x a p.
      prime p /\ num_coprime (p,a) /\ 0 < x /\ x < p
      ==> (?!y. 0 < y /\ y < p /\ (x * y == a) (num_mod p)) [2]
  proof
    let x a p be num;
    p = 0
    ==> prime p /\ num_coprime (p,a) /\ 0 < x /\ x < p
    ==> (?!y. 0 < y /\ y < p /\ (x * y == a) (num_mod p)) [3]
    proof
      assume p = 0 [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [PRIME_0]),4;
    ~(p = 0)
    ==> prime p /\ num_coprime (p,a) /\ 0 < x /\ x < p
    ==> (?!y. 0 < y /\ y < p /\ (x * y == a) (num_mod p)) [5]
    proof
      assume ~(p = 0) [6];
      x < p
      ==> 0 < x
      ==> num_coprime (p,a)
      ==> prime p
      ==> (?!y. 0 < y /\ y < p /\ (x * y == a) (num_mod p)) [7]
      proof
        assume x < p [8];
        assume 0 < x [9];
        assume num_coprime (p,a) [10];
        assume prime p [11];
        ~(p = 0) /\ ~(p = 1) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_1]),6,11,10,9,8;
        1 < p [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "1 < p <=> ~(p = 0) /\\ ~(p = 1)")]),6,11,10,9,8,12;
        1 < p ==> (?!y. 0 < y /\ y < p /\ (x * y == a) (num_mod p)) [14]
        proof
          assume 1 < p [15];
          x = 1
          ==> (prime p
               ==> x = 1 \/ num_divides p x \/ num_coprime (p,x))
          ==> num_coprime (p,x) [16]
          proof
            assume x = 1 [17];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [COPRIME_1]),6,11,10,9,8,15,17;
          ~(x = 1)
          ==> (prime p
               ==> x = 1 \/ num_divides p x \/ num_coprime (p,x))
          ==> num_coprime (p,x) [18]
          proof
            assume ~(x = 1) [19];
            num_divides p x \/ num_coprime (p,x) ==> num_coprime (p,x) [20]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [COPRIME_SYM; NOT_LT; DIVIDES_LE; LT_REFL]),6,11,10,9,8,15,19;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [COPRIME_1]),6,11,10,9,8,15,19,20;
          (prime p ==> x = 1 \/ num_divides p x \/ num_coprime (p,x))
          ==> num_coprime (p,x) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "x = 1")),6,11,10,9,8,15,16,18;
          num_coprime (p,x) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPECL [parse_term "x:num"; parse_term "p:num"] PRIME_COPRIME)),6,11,10,9,8,15,21;
          num_coprime (x,p) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COPRIME_SYM]),6,11,10,9,8,15,22;
          num_coprime (x,p) /\ ~(p = 0) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,11,10,9,8,15,23,6;
          !r.
              (\x'. x' < p /\ (x * x' == a) (num_mod p)) r =
              (\y. 0 < y /\ y < p /\ (x * y == a) (num_mod p)) r [25]
          proof
            let r be num;
            r = 0
            ==> (r < p /\ (x * r == a) (num_mod p)) =
                (~(r = 0) /\ r < p /\ (x * r == a) (num_mod p)) [26]
            proof
              assume r = 0 [27];
              ~num_divides p a [28]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIVIDES_REFL; PRIME_1; coprime]),6,11,10,9,8,15,27;
              ~(a == 0) (num_mod p) [29]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONG_0]),6,11,10,9,8,15,27,28;
              ~(0 == a) (num_mod p) [30]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [CONG_SYM]),6,11,10,9,8,15,27,29;
              ~(0 < p /\ (0 == a) (num_mod p)) [31]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "~(p = 0) ==> 0 < p")]),6,11,10,9,8,15,27,30;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES]),6,11,10,9,8,15,27,31;
            ~(r = 0)
            ==> (r < p /\ (x * r == a) (num_mod p)) =
                (~(r = 0) /\ r < p /\ (x * r == a) (num_mod p)) [32]
            proof
              assume ~(r = 0) [33];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [MULT_CLAUSES]),6,11,10,9,8,15,33;
            (r < p /\ (x * r == a) (num_mod p)) =
            (~(r = 0) /\ r < p /\ (x * r == a) (num_mod p)) [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "r = 0")),6,11,10,9,8,15,26,32;
            (r < p /\ (x * r == a) (num_mod p)) =
            (0 < r /\ r < p /\ (x * r == a) (num_mod p)) [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "0 < r <=> ~(r = 0)")]),6,11,10,9,8,15,34;
          qed
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),6,11,10,9,8,15,35;
          !x'.
              (\x'. x' < p /\ (x * x' == a) (num_mod p)) x' =
              (\y. 0 < y /\ y < p /\ (x * y == a) (num_mod p)) x' [36]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "r:num"))),6,11,10,9,8,15,25;
          (\x'. x' < p /\ (x * x' == a) (num_mod p)) =
          (\y. 0 < y /\ y < p /\ (x * y == a) (num_mod p)) [37]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC I [FUN_EQ_THM]),6,11,10,9,8,15,36;
          (?!x'. x' < p /\ (x * x' == a) (num_mod p)) =
          (?!y. 0 < y /\ y < p /\ (x * y == a) (num_mod p)) [38]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),6,11,10,9,8,15,37;
          (?!x'. x' < p /\ (x * x' == a) (num_mod p))
          ==> (?!y. 0 < y /\ y < p /\ (x * y == a) (num_mod p)) [39]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP),6,11,10,9,8,15,38;
          (num_coprime (x,p) /\ ~(p = 0)
           ==> (?!x'. x' < p /\ (x * x' == a) (num_mod p)))
          ==> (?!y. 0 < y /\ y < p /\ (x * y == a) (num_mod p)) [40]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),6,11,10,9,8,15,24,39;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "x:num"; parse_term "a:num"; parse_term "p:num"]
     CONG_SOLVE_UNIQUE)),6,11,10,9,8,15,40;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "1 < p") ASSUME_TAC),6,11,10,9,8,13,14;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),6,7;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "p = 0")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let CONG_UNIQUE_INVERSE_PRIME = Miz3_inline.prove
 (`!p x. prime p /\ 0 < x /\ x < p
         ==> ?!y. 0 < y /\ y < p /\ (x * y == 1) (mod p)`,
  ("@binding:Library/pocklington.ml:497:4:CONG_UNIQUE_INVERSE_PRIME:0", {miz|!p x. (prime p /\ 0 < x /\ x < p
==> (existsunique y. 0 < y /\ y < p /\ (x * y == 1) (mod p)))
proof
  let p x be num;
  assume prime p /\ 0 < x /\ x < p [hyp];
  prime p /\ coprime (p,1) /\ 0 < x /\ x < p [sufficient] by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [COPRIME_1; COPRIME_SYM]), hyp;
qed by MATCH_MP_TAC CONG_SOLVE_UNIQUE_NONTRIVIAL, sufficient;
|miz}));;

let COUNT_CONG_SOLVE_SIMPLE = Miz3_inline.prove
 (`!m n b. {x | x < m * n /\ (x == b) (mod n)} HAS_SIZE
           (if n = 0 then 0 else m)`,
  ("@binding:Library/pocklington.ml:503:4:COUNT_CONG_SOLVE_SIMPLE:0", {miz|forall m n b.
    {x | x < m * n /\ (x == b) (mod n)} HAS_SIZE
    (if n = 0 then 0 else m) by thenl_
  (then_
     (then_ (then_ (REPEAT GEN_TAC) COND_CASES_TAC)
        (ASM_REWRITE_TAC [MULT_CLAUSES; LT; HAS_SIZE_0; EMPTY_GSPEC]))
     (SUBGOAL_THEN
        `{x | x < m * n /\ (x == b) (mod n)} =
    IMAGE (\i. i * n + b MOD n) {i | i < m}`
        SUBST1_TAC))
  [thenl_
     (then_
        (then_
           (REWRITE_TAC [GSYM SUBSET_ANTISYM_EQ; SUBSET; FORALL_IN_IMAGE])
           (REWRITE_TAC [IN_ELIM_THM; IN_IMAGE])) CONJ_TAC)
     [then_
        (then_
           (then_
              (then_
                 (then_ (X_GEN_TAC `x:num`) (REWRITE_TAC [CONG]))
                 (DISCH_THEN ((o) STRIP_ASSUME_TAC GSYM)))
              (EXISTS_TAC `x DIV n`))
           (ASM_SIMP_TAC [RDIV_LT_EQ; DIVISION_SIMP]))
        (ASM_MESON_TAC [MULT_SYM]);
     then_
       (then_
          (then_
             (then_ (then_ (X_GEN_TAC `i:num`) DISCH_TAC)
                (REWRITE_TAC
                   [CONG_LMOD;
                   CONG_REFL;
                   NUMBER_RULE
                     `(x * n + c:num == b) (mod n) <=> (c == b) (mod n)`]))
             (MATCH_MP_TAC
                (ARITH_RULE
                   `b < n /\ (i + 1) * n <= m * n ==> i * n + b < m * n`)))
          (ASM_REWRITE_TAC [MOD_LT_EQ; LE_MULT_RCANCEL])) ASM_ARITH_TAC];
  then_
    (then_ (MATCH_MP_TAC HAS_SIZE_IMAGE_INJ)
       (REWRITE_TAC [IN_ELIM_THM; HAS_SIZE_NUMSEG_LT]))
    (ASM_SIMP_TAC [EQ_ADD_RCANCEL; EQ_MULT_RCANCEL])];
|miz}));;

let COUNT_CONG_SOLVE_GEN = Miz3_inline.prove
 (`!m n a b.
        {x | x < m * n /\ (a * x == b) (mod n)} HAS_SIZE
        (if ~(n = 0) /\ gcd(n,a) divides b then m * gcd(n,a) else 0)`,
  ("@binding:Library/pocklington.ml:527:4:COUNT_CONG_SOLVE_GEN:0", {miz|!m n a b.
    {x | x < m * n /\ (a * x == b) (num_mod n)} HAS_SIZE
    (if ~(n = 0) /\ num_divides (num_gcd (n,a)) b
     then m * num_gcd (n,a)
     else 0) [1]
proof
  !b m n a.
      {x | x < m * n /\ (a * x == b) (num_mod n)} HAS_SIZE
      (if ~(n = 0) /\ num_divides (num_gcd (n,a)) b
       then m * num_gcd (n,a)
       else 0) [2]
  proof
    let b m n a be num;
    n = 0
    ==> m = 0
    ==> {x | x < m * n /\ (a * x == b) (num_mod n)} HAS_SIZE
    (if ~(n = 0) /\ num_divides (num_gcd (n,a)) b
     then m * num_gcd (n,a)
     else 0) [3]
    proof
      assume n = 0 [4];
      assume m = 0 [5];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LT; EMPTY_GSPEC; HAS_SIZE_0; MULT_CLAUSES; COND_ID]),5,4;
    ~(n = 0)
    ==> m = 0
    ==> {x | x < m * n /\ (a * x == b) (num_mod n)} HAS_SIZE
    (if ~(n = 0) /\ num_divides (num_gcd (n,a)) b
     then m * num_gcd (n,a)
     else 0) [6]
    proof
      assume ~(n = 0) [7];
      assume m = 0 [8];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LT; EMPTY_GSPEC; HAS_SIZE_0; MULT_CLAUSES; COND_ID]),8,7;
    n = 0
    ==> ~(m = 0)
    ==> {x | x < m * n /\ (a * x == b) (num_mod n)} HAS_SIZE
    (if ~(n = 0) /\ num_divides (num_gcd (n,a)) b
     then m * num_gcd (n,a)
     else 0) [9]
    proof
      assume n = 0 [10];
      assume ~(m = 0) [11];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LT; EMPTY_GSPEC; HAS_SIZE_0; MULT_CLAUSES; COND_ID]),11,10;
    ~(n = 0)
    ==> ~(m = 0)
    ==> {x | x < m * n /\ (a * x == b) (num_mod n)} HAS_SIZE
    (if ~(n = 0) /\ num_divides (num_gcd (n,a)) b
     then m * num_gcd (n,a)
     else 0) [12]
    proof
      assume ~(n = 0) [13];
      assume ~(m = 0) [14];
      num_divides (num_gcd (n,a)) b
      ==> {x | x < m * n /\ (a * x == b) (num_mod n)} HAS_SIZE
          m * num_gcd (n,a) [15]
      proof
        assume num_divides (num_gcd (n,a)) b [16];
        num_divides (num_gcd (a,n)) b [17]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [GCD_SYM]),14,13,16;
        !z.
            (a * z == b) (num_mod n)
            ==> {x | x < m * n /\ (a * x == b) (num_mod n)} HAS_SIZE
                m * num_gcd (n,a) [18]
        proof
          let z be num;
          !d.
              n = num_gcd (n,a) * d
              ==> {x | x < m * n /\ (a * x == a * z) (num_mod n)} HAS_SIZE
                  m * num_gcd (n,a) [19]
          proof
            let d be num;
            num_gcd (n,a) * d = n
            ==> {x | x < m * n /\ (a * x == a * z) (num_mod n)} HAS_SIZE
                m * num_gcd (n,a) [20]
            proof
              assume num_gcd (n,a) * d = n [21];
              ~(m = 0)
              ==> ~(n = 0)
              ==> num_divides (num_gcd (n,a)) b
              ==> num_gcd (n,a) * d = n
              ==> (!x.
                       (a * x == a * z) (num_mod n) =
                       (x == z) (num_mod d)) [22]
                from CONV_TAC NUMBER_RULE;
              !x. (a * x == a * z) (num_mod n) = (x == z) (num_mod d) [23]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),14,13,16,21,22;
              (if d = 0 then 0 else m * num_gcd (n,a)) =
              m * num_gcd (n,a) [24]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [MULT_CLAUSES]),14,13,16,21;
              (if d = 0 then 0 else m * num_gcd (n,a)) =
              m * num_gcd (num_gcd (n,a) * d,a) [25]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),14,13,16,21,24;
              FINITE
              {x | x < (m * num_gcd (n,a)) * d /\ (x == z) (num_mod d)} /\
              CARD
              {x | x < (m * num_gcd (n,a)) * d /\ (x == z) (num_mod d)} =
              m * num_gcd (num_gcd (n,a) * d,a) [26]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [REWRITE_RULE [HAS_SIZE] COUNT_CONG_SOLVE_SIMPLE]),14,13,16,21,25;
              {x | x < m * num_gcd (n,a) * d /\ (x == z) (num_mod d)} HAS_SIZE
              m * num_gcd (num_gcd (n,a) * d,a) [27]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [MULT_ASSOC; HAS_SIZE]),14,13,16,21,26;
              {x | x < m * n /\ (x == z) (num_mod d)} HAS_SIZE
              m * num_gcd (n,a) [28]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXPAND_TAC "n"),14,13,16,21,27;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!x:num. (a * x == a * z) (mod n) <=> (x == z) (mod d)")
  (fun th -> REWRITE_TAC [th])),14,13,16,21,23,28;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) ASSUME_TAC SYM)),14,13,16,20;
          !x.
              n = num_gcd (n,a) * x
              ==> {x | x < m * n /\ (a * x == a * z) (num_mod n)} HAS_SIZE
                  m * num_gcd (n,a) [29]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "d:num")),14,13,16,19;
          num_divides (num_gcd (n,a)) n
          ==> {x | x < m * n /\ (a * x == a * z) (num_mod n)} HAS_SIZE
              m * num_gcd (n,a) [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [divides; LEFT_IMP_EXISTS_THM]),14,13,16,29;
          {x | x < m * n /\ (a * x == a * z) (num_mod n)} HAS_SIZE
          m * num_gcd (n,a) [31]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (NUMBER_RULE (parse_term "gcd(n:num,a) divides n"))),14,13,16,30;
          {x | x < m * n /\ (a * x) MOD n = (a * z) MOD n} HAS_SIZE
          m * num_gcd (n,a) [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM CONG]),14,13,16,31;
          (a * z) MOD n = b MOD n
          ==> {x | x < m * n /\ (a * x) MOD n = b MOD n} HAS_SIZE
              m * num_gcd (n,a) [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (fun th -> REWRITE_TAC [SYM th])),14,13,16,32;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [CONG]),14,13,16,33;
        (?x. (a * x == b) (num_mod n))
        ==> {x | x < m * n /\ (a * x == b) (num_mod n)} HAS_SIZE
            m * num_gcd (n,a) [34]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "z:num") MP_TAC)),14,13,16,18;
        (num_divides (num_gcd (a,n)) b
         ==> (?x. (a * x == b) (num_mod n)))
        ==> {x | x < m * n /\ (a * x == b) (num_mod n)} HAS_SIZE
            m * num_gcd (n,a) [35]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ANTS_TAC),14,13,16,17,34;
        (?x. (a * x == b) (num_mod n)) = num_divides (num_gcd (a,n)) b
        ==> {x | x < m * n /\ (a * x == b) (num_mod n)} HAS_SIZE
            m * num_gcd (n,a) [36]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) ((o) MP_TAC snd) EQ_IMP_RULE)),14,13,16,35;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "n:num"; parse_term "a:num"; parse_term "b:num"]
     CONG_SOLVE_EQ)),14,13,16,36;
      ~num_divides (num_gcd (n,a)) b
      ==> {x | x < m * n /\ (a * x == b) (num_mod n)} HAS_SIZE 0 [37]
      proof
        assume ~num_divides (num_gcd (n,a)) b [38];
        ~(?x. x < m * n /\ (a * x == b) (num_mod n)) [39]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [CONG_SOLVE_EQ; GCD_SYM]),14,13,38;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC
  [HAS_SIZE_0; SET_RULE (parse_term "{x | P x} = {} <=> ~(?x. P x)")]),14,13,38,39;
      {x | x < m * n /\ (a * x == b) (num_mod n)} HAS_SIZE
      (if num_divides (num_gcd (n,a)) b then m * num_gcd (n,a) else 0) [40]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),14,13,15,37;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [LT; EMPTY_GSPEC; HAS_SIZE_0; MULT_CLAUSES; COND_ID]),14,13,40;
  qed
    by MIZ3_HOL_BRANCHES [] 4 (MAP_EVERY ASM_CASES_TAC [parse_term "m = 0"; parse_term "n = 0"]),3,6,9,12;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let COUNT_CONG_SOLVE = Miz3_inline.prove
 (`!n a b. {x | x < n /\ (a * x == b) (mod n)} HAS_SIZE
           (if ~(n = 0) /\ gcd(n,a) divides b then gcd(n,a) else 0)`,
  ("@binding:Library/pocklington.ml:553:4:COUNT_CONG_SOLVE:0", {miz|forall n a b.
    {x | x < n /\ (a * x == b) (mod n)} HAS_SIZE
    (if ~(n = 0) /\ gcd (n,a) divides b then gcd (n,a) else 0) by (MP_TAC (SPEC `1` COUNT_CONG_SOLVE_GEN) THEN REWRITE_TAC [MULT_CLAUSES; ARITH_EQ]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Forms of the Chinese remainder theorem.                                   *)
(* ------------------------------------------------------------------------- *)

let CONG_CHINESE = Miz3_inline.prove
 (`coprime(a,b) /\ (x == y) (mod a) /\ (x == y) (mod b)
   ==> (x == y) (mod (a * b))`,
  ("@binding:Library/pocklington.ml:563:4:CONG_CHINESE:0", {miz|parameter x y a b be num;
coprime (a,b) /\ (x == y) (mod a) /\ (x == y) (mod b)
==> (x == y) (mod (a * b)) by (ONCE_REWRITE_TAC [CONG_SUB_CASES] THEN MESON_TAC [CONG_0; DIVIDES_MUL]);
|miz}));;

let CHINESE_REMAINDER_UNIQUE = Miz3_inline.prove
 (`!a b m n.
        coprime(a,b) /\ ~(a = 0) /\ ~(b = 0)
        ==> ?!x. x < a * b /\ (x == m) (mod a) /\ (x == n) (mod b)`,
  ("@binding:Library/pocklington.ml:568:4:CHINESE_REMAINDER_UNIQUE:0", {miz|!a b m n. (coprime (a,b) /\ ~(a = 0) /\ ~(b = 0)
==> (existsunique x. x < a * b /\ (x == m) (mod a) /\ (x == n) (mod b)))
proof
  let a b m n be num;
  assume coprime (a,b) /\ ~(a = 0) /\ ~(b = 0) [hyp];
  (exists x. x < a * b /\ (x == m) (mod a) /\ (x == n) (mod b)) /\
  (forall x x'.
       (x < a * b /\ (x == m) (mod a) /\ (x == n) (mod b)) /\
       x' < a * b /\
       (x' == m) (mod a) /\
       (x' == n) (mod b)
       ==> x = x') [sufficient]
  proof
    thus exists x. x < a * b /\ (x == m) (mod a) /\ (x == n) (mod b)
    proof
      forall x q1 q2.
          x = m + q1 * a /\ x = n + q2 * b
          ==> (exists x. x < a * b /\ (x == m) (mod a) /\ (x == n) (mod b)) [sufficient4]
      proof
        let x q1 q2 be num;
        assume x = m + q1 * a /\ x = n + q2 * b [hyp3];
        take x MOD (a * b);
        thus x MOD (a * b) < a * b by ASM_MESON_TAC [DIVISION; MULT_EQ_0], hyp, hyp3;
        thus (x MOD (a * b) == m) (mod a) /\ (x MOD (a * b) == n) (mod b)
        proof
          (x MOD (a * b) == m) (mod a) /\ (x MOD (b * a) == n) (mod b) [sufficient5]
          proof
            thus (x MOD (a * b) == m) (mod a)
            proof
              (m + a * q1 == m) (mod a) [sufficient11] by (REWRITE_TAC [cong; nat_mod; GSYM ADD_ASSOC; GSYM LEFT_ADD_DISTRIB] THEN MESON_TAC []), hyp;
              (m + q1 * a == m) (mod a) [sufficient10] by ONCE_REWRITE_TAC [MULT_SYM], sufficient11;
              ((m + q1 * a) MOD (a * b) == m) (mod a) [sufficient9] by ASM_SIMP_TAC [MOD_MULT_CONG], hyp, sufficient10;
            qed by FIRST_X_ASSUM ((o) SUBST1_TAC CONJUNCT1), hyp, hyp3, sufficient9;
            thus (x MOD (b * a) == n) (mod b)
            proof
              (n + b * q2 == n) (mod b) [sufficient8] by (REWRITE_TAC [cong; nat_mod; GSYM ADD_ASSOC; GSYM LEFT_ADD_DISTRIB] THEN MESON_TAC []), hyp;
              (n + q2 * b == n) (mod b) [sufficient7] by ONCE_REWRITE_TAC [MULT_SYM], sufficient8;
              ((n + q2 * b) MOD (b * a) == n) (mod b) [sufficient6] by ASM_SIMP_TAC [MOD_MULT_CONG], hyp, sufficient7;
            qed by FIRST_X_ASSUM ((o) SUBST1_TAC CONJUNCT2), hyp, hyp3, sufficient6;
          end;
        qed by GEN_REWRITE_TAC ((o) RAND_CONV ONCE_DEPTH_CONV) [MULT_SYM], hyp, hyp3, sufficient5;
      end;
      (coprime (a,b) /\ ~(a = 0) /\ ~(b = 0)
       ==> (exists x q1 q2. x = m + q1 * a /\ x = n + q2 * b))
      ==> (exists x. x < a * b /\ (x == m) (mod a) /\ (x == n) (mod b)) [sufficient3] by ASM_REWRITE_TAC [LEFT_IMP_EXISTS_THM], hyp, sufficient4;
    qed by MP_TAC
      (SPECL
         [`a:num`;
         `b:num`;
         `m:num`;
         `n:num`] CHINESE_REMAINDER), hyp, sufficient3;
    thus forall x x'.
        (x < a * b /\ (x == m) (mod a) /\ (x == n) (mod b)) /\
        x' < a * b /\
        (x' == m) (mod a) /\
        (x' == n) (mod b)
        ==> x = x'
    proof
      let x x' be num;
      assume (x < a * b /\ (x == m) (mod a) /\ (x == n) (mod b)) /\
      x' < a * b /\
      (x' == m) (mod a) /\
      (x' == n) (mod b) [hyp2];
      exists n. x < n /\ x' < n /\ (x == x') (mod n) [sufficient2]
      proof
        take a * b;
      qed by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [CONG_CHINESE; CONG_SYM; CONG_TRANS]), hyp, hyp2;
    qed by MATCH_MP_TAC CONG_IMP_EQ, sufficient2;
  end;
qed by REWRITE_TAC [EXISTS_UNIQUE_THM], sufficient;
|miz}));;

let CHINESE_REMAINDER_COPRIME_UNIQUE = Miz3_inline.prove
 (`!a b m n.
        coprime(a,b) /\ ~(a = 0) /\ ~(b = 0) /\ coprime(m,a) /\ coprime(n,b)
        ==> ?!x. coprime(x,a * b) /\ x < a * b /\
                 (x == m) (mod a) /\ (x == n) (mod b)`,
  ("@binding:Library/pocklington.ml:589:4:CHINESE_REMAINDER_COPRIME_UNIQUE:0", {miz|!a b m n. (coprime (a,b) /\ ~(a = 0) /\ ~(b = 0) /\ coprime (m,a) /\ coprime (n,b)
==> (existsunique x.
         coprime (x,a * b) /\
         x < a * b /\
         (x == m) (mod a) /\
         (x == n) (mod b)))
proof
  let a b m n be num;
  assume coprime (a,b) /\ ~(a = 0) /\ ~(b = 0) /\ coprime (m,a) /\ coprime (n,b) [hyp];
  forall x.
      x < a * b /\ (x == m) (mod a) /\ (x == n) (mod b)
      ==> coprime (x,a * b) [sufficient3] by ASM_MESON_TAC [CONG_COPRIME; COPRIME_SYM; COPRIME_MUL], hyp;
  (existsunique x. x < a * b /\ (x == m) (mod a) /\ (x == n) (mod b))
  ==> (existsunique x.
           coprime (x,a * b) /\
           x < a * b /\
           (x == m) (mod a) /\
           (x == n) (mod b)) [sufficient2] by MATCH_MP_TAC
    (MESON []
       `(!x. P(x) ==> Q(x)) ==> (?!x. P x) ==> ?!x. Q(x) /\ P(x)`), sufficient3;
  (coprime (a,b) /\ ~(a = 0) /\ ~(b = 0)
   ==> (existsunique x.
            x < a * b /\ (x == m) (mod a) /\ (x == n) (mod b)))
  ==> (existsunique x.
           coprime (x,a * b) /\
           x < a * b /\
           (x == m) (mod a) /\
           (x == n) (mod b)) [sufficient] by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by MP_TAC
  (SPECL
     [`a:num`;
     `b:num`;
     `m:num`;
     `n:num`] CHINESE_REMAINDER_UNIQUE), hyp, sufficient;
|miz}));;

let CHINESE_REMAINDER_USUAL = Miz3_inline.prove
 (`!a b u v:num. coprime(a,b) ==> ?x. (x == u) (mod a) /\ (x == v) (mod b)`,
  ("@binding:Library/pocklington.ml:601:4:CHINESE_REMAINDER_USUAL:0", {miz|forall a b u v.
    coprime (a,b) ==> (exists x. (x == u) (mod a) /\ (x == v) (mod b)) by then_
  (then_
     (then_
        (then_
           (then_
              (then_
                 (then_
                    (then_
                       (then_
                          (then_
                             (then_
                                (then_
                                   (then_ (REPEAT GEN_TAC)
                                      (ASM_CASES_TAC `a = 0`))
                                   (ASM_SIMP_TAC
                                      [CONG_MOD_1;
                                      COPRIME_0;
                                      CONG_MOD_0;
                                      EXISTS_REFL]))
                                (ASM_CASES_TAC `b = 0`))
                             (ASM_SIMP_TAC
                                [CONG_MOD_1;
                                COPRIME_0;
                                CONG_MOD_0;
                                EXISTS_REFL])) DISCH_TAC)
                       (MP_TAC
                          (ISPECL
                             [`a:num`;
                             `b:num`;
                             `u:num`;
                             `v:num`] CHINESE_REMAINDER)))
                    (ASM_REWRITE_TAC [])) (MATCH_MP_TAC MONO_EXISTS))
              (REWRITE_TAC [LEFT_IMP_EXISTS_THM])) (REPEAT GEN_TAC))
        (MATCH_MP_TAC MONO_AND)) (SIMP_TAC [])) (CONV_TAC NUMBER_RULE);
|miz}));;

let CONG_CHINESE_EQ = Miz3_inline.prove
 (`!a b x y.
     coprime(a,b)
     ==> ((x == y) (mod (a * b)) <=> (x == y) (mod a) /\ (x == y) (mod b))`,
  ("@binding:Library/pocklington.ml:613:4:CONG_CHINESE_EQ:0", {miz|forall a b x y.
    coprime (a,b)
    ==> ((x == y) (mod (a * b)) <=>
         (x == y) (mod a) /\ (x == y) (mod b)) by NUMBER_TAC;
|miz}));;

let CHINESE_REMAINDER_COUNT = Miz3_inline.prove
 (`!P Q R a b m n.
        coprime(a,b) /\
        (!x. x < a * b ==> (R x <=> P (x MOD a) /\ Q (x MOD b))) /\
        {x | x < a /\ P x} HAS_SIZE m /\ {x | x < b /\ Q x} HAS_SIZE n
        ==> {x | x < a * b /\ R x} HAS_SIZE (m * n)`,
  ("@binding:Library/pocklington.ml:619:4:CHINESE_REMAINDER_COUNT:0", {miz|!P Q R a b m n.
    num_coprime (a,b) /\
    (!x. x < a * b ==> R x = (P (x MOD a) /\ Q (x MOD b))) /\
    {x | x < a /\ P x} HAS_SIZE m /\
    {x | x < b /\ Q x} HAS_SIZE n
    ==> {x | x < a * b /\ R x} HAS_SIZE m * n [1]
proof
  let P Q R be num->bool;
  let a b m n be num;
  (!x. x < a * b ==> R x = (P (x MOD a) /\ Q (x MOD b)))
  ==> num_coprime (a,b)
  ==> {x | x < a /\ P x} HAS_SIZE m /\ {x | x < b /\ Q x} HAS_SIZE n
  ==> {x | x < a * b /\ R x} HAS_SIZE m * n [2]
  proof
    assume !x. x < a * b ==> R x = (P (x MOD a) /\ Q (x MOD b)) [3];
    assume num_coprime (a,b) [4];
    a = 0
    ==> {x | x < a /\ P x} CROSS {x | x < b /\ Q x} HAS_SIZE m * n
    ==> {x | x < a * b /\ R x} HAS_SIZE m * n [5]
    proof
      assume a = 0 [6];
    qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC
  [LT;
  EMPTY_GSPEC;
  CROSS_EMPTY;
  MULT_CLAUSES;
  HAS_SIZE;
  CARD_CLAUSES;
  FINITE_EMPTY]),4,3,6;
    ~(a = 0)
    ==> {x | x < a /\ P x} CROSS {x | x < b /\ Q x} HAS_SIZE m * n
    ==> {x | x < a * b /\ R x} HAS_SIZE m * n [7]
    proof
      assume ~(a = 0) [8];
      b = 0
      ==> {x | x < a /\ P x} CROSS {x | x < b /\ Q x} HAS_SIZE m * n
      ==> {x | x < a * b /\ R x} HAS_SIZE m * n [9]
      proof
        assume b = 0 [10];
      qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC
  [LT;
  EMPTY_GSPEC;
  CROSS_EMPTY;
  MULT_CLAUSES;
  HAS_SIZE;
  CARD_CLAUSES;
  FINITE_EMPTY]),4,3,8,10;
      ~(b = 0)
      ==> {x | x < a /\ P x} CROSS {x | x < b /\ Q x} HAS_SIZE m * n
      ==> {x | x < a * b /\ R x} HAS_SIZE m * n [11]
      proof
        assume ~(b = 0) [12];
        !f.
            (!m n.
                 f m n < a * b /\
                 (f m n == m) (num_mod a) /\
                 (f m n == n) (num_mod b))
            ==> {x | x < a /\ P x} CROSS {x | x < b /\ Q x} HAS_SIZE
                m * n
            ==> {x | x < a * b /\ R x} HAS_SIZE m * n [13]
        proof
          let f be num->num->num;
          assume !m n.
                     f m n < a * b /\
                     (f m n == m) (num_mod a) /\
                     (f m n == n) (num_mod b) [14];
          !p1 p2 p1' p2'.
              ((p1 < a /\ P p1) /\ p2 < b /\ Q p2) /\
              ((p1' < a /\ P p1') /\ p2' < b /\ Q p2') /\
              f p1 p2 = f p1' p2'
              ==> p1 = p1' /\ p2 = p2' [15]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [CONG_IMP_EQ; CONG_SYM; CONG_TRANS]),4,3,8,12,14;
          (!m n.
               f m n < a * b /\
               f m n MOD a = m MOD a /\
               f m n MOD b = n MOD b)
          ==> (!p1 p2.
                   (p1 < a /\ P p1) /\ p2 < b /\ Q p2
                   ==> f p1 p2 < a * b /\ R (f p1 p2)) [16]
          proof
            assume !m n.
                       f m n < a * b /\
                       f m n MOD a = m MOD a /\
                       f m n MOD b = n MOD b [17];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [MOD_LT]),4,3,8,12,17;
          !p1 p2.
              (p1 < a /\ P p1) /\ p2 < b /\ Q p2
              ==> f p1 p2 < a * b /\ R (f p1 p2) [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [CONG])),4,3,8,12,14,16;
          !x.
              x < a * b /\ R x
              ==> (?p1 p2.
                       x = f p1 p2 /\
                       (p1 < a /\ P p1) /\
                       p2 < b /\
                       Q p2) [19]
          proof
            let x be num;
            Q (x MOD b)
            ==> P (x MOD a)
            ==> x < a * b
            ==> (?p1 p2.
                     x = f p1 p2 /\ (p1 < a /\ P p1) /\ p2 < b /\ Q p2) [20]
            proof
              assume Q (x MOD b) [21];
              assume P (x MOD a) [22];
              assume x < a * b [23];
              (x == f (x MOD a) (x MOD b)) (num_mod a) /\
              (x == f (x MOD a) (x MOD b)) (num_mod b) [24]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MOD_LT; MOD_LT_EQ; CONG]),4,3,8,12,14,23,22,21;
              (x == f (x MOD a) (x MOD b)) (num_mod (a * b)) [25]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [NUMBER_RULE
     (parse_term
        "coprime(a,b)\n       ==> ((x == y) (mod (a * b)) <=>\n            (x == y) (mod a) /\\ (x == y) (mod b))")]),4,3,8,12,14,23,22,21,24;
              x < a * b /\
              f (x MOD a) (x MOD b) < a * b /\
              (x == f (x MOD a) (x MOD b)) (num_mod (a * b)) [26]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,8,12,14,23,22,21,25;
              ?n.
                  x < n /\
                  f (x MOD a) (x MOD b) < n /\
                  (x == f (x MOD a) (x MOD b)) (num_mod n) [27]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "a * b:num")),4,3,8,12,14,23,22,21,26;
              x = f (x MOD a) (x MOD b) [28]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONG_IMP_EQ),4,3,8,12,14,23,22,21,27;
              (x MOD a < a /\ P (x MOD a)) /\
              x MOD b < b /\
              Q (x MOD b) [29]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MOD_LT; MOD_LT_EQ]),4,3,8,12,14,23,22,21;
              x = f (x MOD a) (x MOD b) /\
              (x MOD a < a /\ P (x MOD a)) /\
              x MOD b < b /\
              Q (x MOD b) [30]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,8,12,14,23,22,21,28,29;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "x MOD a"; parse_term "x MOD b"]),4,3,8,12,14,23,22,21,30;
            x < a * b
            ==> P (x MOD a)
            ==> Q (x MOD b)
            ==> (?p1 p2.
                     x = f p1 p2 /\ (p1 < a /\ P p1) /\ p2 < b /\ Q p2) [31]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),4,3,8,12,14,20;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [IMP_CONJ]),4,3,8,12,14,31;
          (!p1 p2 p1' p2'.
               ((p1 < a /\ P p1) /\ p2 < b /\ Q p2) /\
               ((p1' < a /\ P p1') /\ p2' < b /\ Q p2') /\
               f p1 p2 = f p1' p2'
               ==> p1 = p1' /\ p2 = p2') /\
          (!p1 p2.
               (p1 < a /\ P p1) /\ p2 < b /\ Q p2
               ==> f p1 p2 < a * b /\ R (f p1 p2)) /\
          (!x.
               x < a * b /\ R x
               ==> (?p1 p2.
                        x = f p1 p2 /\
                        (p1 < a /\ P p1) /\
                        p2 < b /\
                        Q p2)) [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),4,3,8,12,14,15,18,19;
          (!p1 p2 p1' p2'.
               ((p1 < a /\ P p1) /\ p2 < b /\ Q p2) /\
               ((p1' < a /\ P p1') /\ p2' < b /\ Q p2') /\
               f p1 p2 = f p1' p2'
               ==> p1,p2 = p1',p2') /\
          (!p1 p2.
               (p1 < a /\ P p1) /\ p2 < b /\ Q p2
               ==> f p1 p2 < a * b /\ R (f p1 p2)) /\
          (!x.
               x < a * b /\ R x
               ==> (?p1 p2.
                        x = f p1 p2 /\
                        p1 IN {x | x < a /\ P x} /\
                        p2 IN {x | x < b /\ Q x})) [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; PAIR_EQ]),4,3,8,12,14,32;
          (!p1 p2 p1' p2'.
               ((p1 < a /\ P p1) /\ p2 < b /\ Q p2) /\
               ((p1' < a /\ P p1') /\ p2' < b /\ Q p2') /\
               f p1 p2 = f p1' p2'
               ==> p1,p2 = p1',p2') /\
          (!p1 p2.
               (p1 < a /\ P p1) /\ p2 < b /\ Q p2
               ==> f p1 p2 < a * b /\ R (f p1 p2)) /\
          (!x.
               x < a * b /\ R x
               ==> x IN
                   IMAGE (\(m,n). f m n)
                   ({x | x < a /\ P x} CROSS {x | x < b /\ Q x})) [34]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXISTS_PAIR_THM; IN_IMAGE; IN_CROSS]),4,3,8,12,14,33;
          (!x y.
               x IN {x | x < a /\ P x} CROSS {x | x < b /\ Q x} /\
               y IN {x | x < a /\ P x} CROSS {x | x < b /\ Q x} /\
               (\(m,n). f m n) x = (\(m,n). f m n) y
               ==> x = y) /\
          (!x.
               x IN {x | x < a /\ P x} CROSS {x | x < b /\ Q x}
               ==> (\(m,n). f m n) x IN {x | x < a * b /\ R x}) /\
          (!x.
               x IN {x | x < a * b /\ R x}
               ==> x IN
                   IMAGE (\(m,n). f m n)
                   ({x | x < a /\ P x} CROSS {x | x < b /\ Q x})) [35]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM]),4,3,8,12,14,34;
          (!x y.
               x IN {x | x < a /\ P x} CROSS {x | x < b /\ Q x} /\
               y IN {x | x < a /\ P x} CROSS {x | x < b /\ Q x} /\
               (\(m,n). f m n) x = (\(m,n). f m n) y
               ==> x = y) /\
          IMAGE (\(m,n). f m n)
          ({x | x < a /\ P x} CROSS {x | x < b /\ Q x}) =
          {x | x < a * b /\ R x} [36]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM SUBSET_ANTISYM_EQ; SUBSET; FORALL_IN_IMAGE]),4,3,8,12,14,35;
          ?f.
              (!x y.
                   x IN {x | x < a /\ P x} CROSS {x | x < b /\ Q x} /\
                   y IN {x | x < a /\ P x} CROSS {x | x < b /\ Q x} /\
                   f x = f y
                   ==> x = y) /\
              IMAGE f ({x | x < a /\ P x} CROSS {x | x < b /\ Q x}) =
              {x | x < a * b /\ R x} [37]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\(m,n). (f:num->num->num) m n")),4,3,8,12,14,36;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (MESON [HAS_SIZE_IMAGE_INJ_EQ]
     (parse_term
        "!f. (!x y. x IN s /\\ y IN s /\\ f x = f y ==> x = y) /\\\n        IMAGE f s = t\n        ==> s HAS_SIZE p ==> t HAS_SIZE p"))),4,3,8,12,14,37;
        (?!f.
             !m n.
                 f m n < a * b /\
                 (f m n == m) (num_mod a) /\
                 (f m n == n) (num_mod b))
        ==> {x | x < a /\ P x} CROSS {x | x < b /\ Q x} HAS_SIZE m * n
        ==> {x | x < a * b /\ R x} HAS_SIZE m * n [38]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) (X_CHOOSE_TAC (parse_term "f:num->num->num")) EXISTENCE)),4,3,8,12,13;
        (!m n.
             num_coprime (a,b) /\ ~(a = 0) /\ ~(b = 0)
             ==> (?!x.
                      x < a * b /\
                      (x == m) (num_mod a) /\
                      (x == n) (num_mod b)))
        ==> {x | x < a /\ P x} CROSS {x | x < b /\ Q x} HAS_SIZE m * n
        ==> {x | x < a * b /\ R x} HAS_SIZE m * n [39]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [UNIQUE_SKOLEM_THM]),4,3,8,12,38;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "a:num"; parse_term "b:num"] CHINESE_REMAINDER_UNIQUE)),4,3,8,12,39;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "b = 0")),4,3,8,9,11;
    {x | x < a /\ P x} CROSS {x | x < b /\ Q x} HAS_SIZE m * n
    ==> {x | x < a * b /\ R x} HAS_SIZE m * n [40]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "a = 0")),4,3,5,7;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP HAS_SIZE_CROSS))),4,3,40;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REPLICATE_TAC 2 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),2;
|miz}));;

let CHINESE_REMAINDER_COPRIME_COUNT = Miz3_inline.prove
 (`!P Q R a b m n.
        coprime(a,b) /\
        (!x. x < a * b ==> (R x <=> P (x MOD a) /\ Q (x MOD b))) /\
        {x | x < a /\ coprime(a,x) /\ P x} HAS_SIZE m /\
        {x | x < b /\ coprime(b,x) /\ Q x} HAS_SIZE n
        ==> {x | x < a * b /\ coprime(a * b,x) /\ R x} HAS_SIZE (m * n)`,
  ("@binding:Library/pocklington.ml:661:4:CHINESE_REMAINDER_COPRIME_COUNT:0", {miz|forall P Q R a b m n.
    coprime (a,b) /\
    (forall x. x < a * b ==> (R x <=> P (x MOD a) /\ Q (x MOD b))) /\
    {x | x < a /\ coprime (a,x) /\ P x} HAS_SIZE m /\
    {x | x < b /\ coprime (b,x) /\ Q x} HAS_SIZE n
    ==> {x | x < a * b /\ coprime (a * b,x) /\ R x} HAS_SIZE m * n
proof
  let P Q R be num->bool;
  let a b m n be num;
  assume coprime (a,b) /\
  (forall x. x < a * b ==> (R x <=> P (x MOD a) /\ Q (x MOD b))) /\
  {x | x < a /\ coprime (a,x) /\ P x} HAS_SIZE m /\
  {x | x < b /\ coprime (b,x) /\ Q x} HAS_SIZE n [hyp];
  exists P Q.
      coprime (a,b) /\
      (forall x.
           x < a * b
           ==> (coprime (a * b,x) /\ R x <=> P (x MOD a) /\ Q (x MOD b))) /\
      {x | x < a /\ P x} HAS_SIZE m /\
      {x | x < b /\ Q x} HAS_SIZE n [sufficient]
  proof
    take \x. coprime (a,x) /\ P x;
    take \x. coprime (b,x) /\ Q x;
    forall x.
        x < a * b
        ==> ((coprime (a,x) /\ coprime (b,x)) /\ P (x MOD a) /\ Q (x MOD b) <=>
             (coprime (a,x) /\ P (x MOD a)) /\ coprime (b,x) /\ Q (x MOD b)) [sufficient2] by MESON_TAC [], hyp;
  qed by ASM_SIMP_TAC
    [COPRIME_RMOD;
    NUMBER_RULE
      `coprime(a:num,b)
      ==> (coprime(a * b,x) <=> coprime(a,x) /\ coprime(b,x))`], hyp, sufficient2;
qed by MATCH_MP_TAC CHINESE_REMAINDER_COUNT, sufficient;
|miz}));;

let COUNT_ROOTS_MODULO_COPRIME = Miz3_inline.prove
 (`!a b k m n.
        coprime(a,b) /\
        {x | x < a /\ (x EXP k == 1) (mod a)} HAS_SIZE m /\
        {x | x < b /\ (x EXP k == 1) (mod b)} HAS_SIZE n
        ==> {x | x < a * b /\ (x EXP k == 1) (mod (a * b))} HAS_SIZE (m * n)`,
  ("@binding:Library/pocklington.ml:676:4:COUNT_ROOTS_MODULO_COPRIME:0", {miz|forall a b k m n.
    coprime (a,b) /\
    {x | x < a /\ (x EXP k == 1) (mod a)} HAS_SIZE m /\
    {x | x < b /\ (x EXP k == 1) (mod b)} HAS_SIZE n
    ==> {x | x < a * b /\ (x EXP k == 1) (mod (a * b))} HAS_SIZE m * n
proof
  let a b k m n be num;
  assume coprime (a,b) /\
  {x | x < a /\ (x EXP k == 1) (mod a)} HAS_SIZE m /\
  {x | x < b /\ (x EXP k == 1) (mod b)} HAS_SIZE n [hyp];
  exists P Q.
      coprime (a,b) /\
      (forall x.
           x < a * b
           ==> ((x EXP k == 1) (mod (a * b)) <=>
                P (x MOD a) /\ Q (x MOD b))) /\
      {x | x < a /\ P x} HAS_SIZE m /\
      {x | x < b /\ Q x} HAS_SIZE n [sufficient]
  proof
    take \x. (x EXP k == 1) (mod a);
    take \x. (x EXP k == 1) (mod b);
    forall x.
        x < a * b
        ==> ((x EXP k == 1) (mod a) /\ (x EXP k == 1) (mod b) <=>
             ((x MOD a) EXP k == 1) (mod a) /\
             ((x MOD b) EXP k == 1) (mod b)) [sufficient2] by REWRITE_TAC [CONG; MOD_EXP_MOD];
  qed by ASM_SIMP_TAC
    [NUMBER_RULE
       `coprime(a,b)
         ==> ((x == y) (mod (a * b)) <=>
              (x == y) (mod a) /\ (x == y) (mod b))`], hyp, sufficient2;
qed by MATCH_MP_TAC CHINESE_REMAINDER_COUNT, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A "multiplicative inverse (or nearest equivalent) modulo n" function.     *)
(* ------------------------------------------------------------------------- *)

let inverse_mod = new_definition
 `inverse_mod n x =
    if n <= 1 then 1
    else @y. y < n /\ (x * y == gcd(n,x)) (mod n)`;;

let INVERSE_MOD_BOUND,INVERSE_MOD_RMUL_GEN = ((Miz3_inline.theorem "@binding:Library/pocklington.ml:700:4:INVERSE_MOD_BOUND:0" {miz|!n x. (inverse_mod n x < n) = (2 <= n) [1]
proof
  !x n.
      ((if n <= 1
        then 1
        else @y. y < n /\ (x * y == num_gcd (n,x)) (num_mod n)) <
       n) =
      (2 <= n) /\
      (x *
       (if n <= 1
        then 1
        else @y. y < n /\ (x * y == num_gcd (n,x)) (num_mod n)) ==
       num_gcd (n,x))
      (num_mod n) [2]
  proof
    let x n be num;
    n <= 1
    ==> ((if n <= 1 then 1 else @y. y < n /\ (x * y == num_gcd (n,x)) (num_mod n)) <
    n) =
    (2 <= n) /\
    (x *
    (if n <= 1 then 1 else @y. y < n /\ (x * y == num_gcd (n,x)) (num_mod n)) ==
    num_gcd (n,x))
    (num_mod n) [3]
    proof
      assume n <= 1 [4];
      n = 0
      ==> ((if n <= 1
            then 1
            else @y. y < n /\ (x * y == num_gcd (n,x)) (num_mod n)) <
           n) =
          (2 <= n) /\
          (x *
           (if n <= 1
            then 1
            else @y. y < n /\ (x * y == num_gcd (n,x)) (num_mod n)) ==
           num_gcd (n,x))
          (num_mod n) [5]
      proof
        assume n = 0 [6];
        (x * 1 == num_gcd (0,x)) (num_mod 0) [7]
          by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [CONG_MOD_0; CONG_MOD_1; GCD_0; MULT_CLAUSES]),6;
        ((if 0 <= 1
          then 1
          else @y. y < 0 /\ (x * y == num_gcd (0,x)) (num_mod 0)) <
         0) =
        (2 <= 0) /\
        (x *
         (if 0 <= 1
          then 1
          else @y. y < 0 /\ (x * y == num_gcd (0,x)) (num_mod 0)) ==
         num_gcd (0,x))
        (num_mod 0) [8]
          by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC NUM_REDUCE_CONV),6,7;
      qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),6,8;
      n = 1
      ==> ((if n <= 1
            then 1
            else @y. y < n /\ (x * y == num_gcd (n,x)) (num_mod n)) <
           n) =
          (2 <= n) /\
          (x *
           (if n <= 1
            then 1
            else @y. y < n /\ (x * y == num_gcd (n,x)) (num_mod n)) ==
           num_gcd (n,x))
          (num_mod n) [9]
      proof
        assume n = 1 [10];
        (x * 1 == num_gcd (1,x)) (num_mod 1) [11]
          by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [CONG_MOD_0; CONG_MOD_1; GCD_0; MULT_CLAUSES]),10;
        ((if 1 <= 1
          then 1
          else @y. y < 1 /\ (x * y == num_gcd (1,x)) (num_mod 1)) <
         1) =
        (2 <= 1) /\
        (x *
         (if 1 <= 1
          then 1
          else @y. y < 1 /\ (x * y == num_gcd (1,x)) (num_mod 1)) ==
         num_gcd (1,x))
        (num_mod 1) [12]
          by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC NUM_REDUCE_CONV),10,11;
      qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),10,12;
    qed
      by MIZ3_HOL_BRANCHES [""] 2 (FIRST_X_ASSUM
  ((o) DISJ_CASES_TAC
     (MATCH_MP (ARITH_RULE (parse_term "n <= 1 ==> n = 0 \\/ n = 1"))))),4,5,9;
    ~(n <= 1)
    ==> ((if n <= 1 then 1 else @y. y < n /\ (x * y == num_gcd (n,x)) (num_mod n)) <
    n) =
    (2 <= n) /\
    (x *
    (if n <= 1 then 1 else @y. y < n /\ (x * y == num_gcd (n,x)) (num_mod n)) ==
    num_gcd (n,x))
    (num_mod n) [13]
    proof
      assume ~(n <= 1) [14];
      ~(n = 0) [15] by MIZ3_HOL_CONTEXT [""] (ASM_ARITH_TAC),14;
      ~(n = 0) /\ num_divides (num_gcd (x,n)) (num_gcd (n,x)) [16]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GCD_SYM; DIVIDES_REFL]),14,15;
      ?y. y < n /\ (x * y == num_gcd (n,x)) (num_mod n) [17]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [CONG_SOLVE_LT_EQ]),14,16;
      (@y. y < n /\ (x * y == num_gcd (n,x)) (num_mod n)) < n /\
      (x * (@y. y < n /\ (x * y == num_gcd (n,x)) (num_mod n)) ==
       num_gcd (n,x))
      (num_mod n) [18]
        by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC SELECT_CONV),14,17;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ARITH_RULE (parse_term "2 <= n <=> ~(n <= 1)")]),14,18;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n <= 1")),3,13;
  !n x.
      ((if n <= 1
        then 1
        else @y. y < n /\ (x * y == num_gcd (n,x)) (num_mod n)) <
       n) =
      (2 <= n) /\
      (x *
       (if n <= 1
        then 1
        else @y. y < n /\ (x * y == num_gcd (n,x)) (num_mod n)) ==
       num_gcd (n,x))
      (num_mod n) [19]
    by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "n:num"; parse_term "x:num"]),2;
  !n x.
      (inverse_mod n x < n) = (2 <= n) /\
      (x * inverse_mod n x == num_gcd (n,x)) (num_mod n) [20]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [inverse_mod]),19;
  (!n x. (inverse_mod n x < n) = (2 <= n)) /\
  (!n x. (x * inverse_mod n x == num_gcd (n,x)) (num_mod n)) [21]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),20;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!n x. inverse_mod n x < n <=> 2 <= n) /\\\n   (!n x. (x * inverse_mod n x == gcd(n,x)) (mod n))") (ACCEPT_TAC o CONJUNCT1)),21;
|miz}),(Miz3_inline.theorem "@binding:Library/pocklington.ml:700:22:INVERSE_MOD_RMUL_GEN:0" {miz|!n x. (x * inverse_mod n x == num_gcd (n,x)) (num_mod n) [1]
proof
  !x n.
      ((if n <= 1
        then 1
        else @y. y < n /\ (x * y == num_gcd (n,x)) (num_mod n)) <
       n) =
      (2 <= n) /\
      (x *
       (if n <= 1
        then 1
        else @y. y < n /\ (x * y == num_gcd (n,x)) (num_mod n)) ==
       num_gcd (n,x))
      (num_mod n) [2]
  proof
    let x n be num;
    n <= 1
    ==> ((if n <= 1 then 1 else @y. y < n /\ (x * y == num_gcd (n,x)) (num_mod n)) <
    n) =
    (2 <= n) /\
    (x *
    (if n <= 1 then 1 else @y. y < n /\ (x * y == num_gcd (n,x)) (num_mod n)) ==
    num_gcd (n,x))
    (num_mod n) [3]
    proof
      assume n <= 1 [4];
      n = 0
      ==> ((if n <= 1
            then 1
            else @y. y < n /\ (x * y == num_gcd (n,x)) (num_mod n)) <
           n) =
          (2 <= n) /\
          (x *
           (if n <= 1
            then 1
            else @y. y < n /\ (x * y == num_gcd (n,x)) (num_mod n)) ==
           num_gcd (n,x))
          (num_mod n) [5]
      proof
        assume n = 0 [6];
        (x * 1 == num_gcd (0,x)) (num_mod 0) [7]
          by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [CONG_MOD_0; CONG_MOD_1; GCD_0; MULT_CLAUSES]),6;
        ((if 0 <= 1
          then 1
          else @y. y < 0 /\ (x * y == num_gcd (0,x)) (num_mod 0)) <
         0) =
        (2 <= 0) /\
        (x *
         (if 0 <= 1
          then 1
          else @y. y < 0 /\ (x * y == num_gcd (0,x)) (num_mod 0)) ==
         num_gcd (0,x))
        (num_mod 0) [8]
          by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC NUM_REDUCE_CONV),6,7;
      qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),6,8;
      n = 1
      ==> ((if n <= 1
            then 1
            else @y. y < n /\ (x * y == num_gcd (n,x)) (num_mod n)) <
           n) =
          (2 <= n) /\
          (x *
           (if n <= 1
            then 1
            else @y. y < n /\ (x * y == num_gcd (n,x)) (num_mod n)) ==
           num_gcd (n,x))
          (num_mod n) [9]
      proof
        assume n = 1 [10];
        (x * 1 == num_gcd (1,x)) (num_mod 1) [11]
          by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [CONG_MOD_0; CONG_MOD_1; GCD_0; MULT_CLAUSES]),10;
        ((if 1 <= 1
          then 1
          else @y. y < 1 /\ (x * y == num_gcd (1,x)) (num_mod 1)) <
         1) =
        (2 <= 1) /\
        (x *
         (if 1 <= 1
          then 1
          else @y. y < 1 /\ (x * y == num_gcd (1,x)) (num_mod 1)) ==
         num_gcd (1,x))
        (num_mod 1) [12]
          by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC NUM_REDUCE_CONV),10,11;
      qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),10,12;
    qed
      by MIZ3_HOL_BRANCHES [""] 2 (FIRST_X_ASSUM
  ((o) DISJ_CASES_TAC
     (MATCH_MP (ARITH_RULE (parse_term "n <= 1 ==> n = 0 \\/ n = 1"))))),4,5,9;
    ~(n <= 1)
    ==> ((if n <= 1 then 1 else @y. y < n /\ (x * y == num_gcd (n,x)) (num_mod n)) <
    n) =
    (2 <= n) /\
    (x *
    (if n <= 1 then 1 else @y. y < n /\ (x * y == num_gcd (n,x)) (num_mod n)) ==
    num_gcd (n,x))
    (num_mod n) [13]
    proof
      assume ~(n <= 1) [14];
      ~(n = 0) [15] by MIZ3_HOL_CONTEXT [""] (ASM_ARITH_TAC),14;
      ~(n = 0) /\ num_divides (num_gcd (x,n)) (num_gcd (n,x)) [16]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GCD_SYM; DIVIDES_REFL]),14,15;
      ?y. y < n /\ (x * y == num_gcd (n,x)) (num_mod n) [17]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [CONG_SOLVE_LT_EQ]),14,16;
      (@y. y < n /\ (x * y == num_gcd (n,x)) (num_mod n)) < n /\
      (x * (@y. y < n /\ (x * y == num_gcd (n,x)) (num_mod n)) ==
       num_gcd (n,x))
      (num_mod n) [18]
        by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC SELECT_CONV),14,17;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ARITH_RULE (parse_term "2 <= n <=> ~(n <= 1)")]),14,18;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n <= 1")),3,13;
  !n x.
      ((if n <= 1
        then 1
        else @y. y < n /\ (x * y == num_gcd (n,x)) (num_mod n)) <
       n) =
      (2 <= n) /\
      (x *
       (if n <= 1
        then 1
        else @y. y < n /\ (x * y == num_gcd (n,x)) (num_mod n)) ==
       num_gcd (n,x))
      (num_mod n) [19]
    by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "n:num"; parse_term "x:num"]),2;
  !n x.
      (inverse_mod n x < n) = (2 <= n) /\
      (x * inverse_mod n x == num_gcd (n,x)) (num_mod n) [20]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [inverse_mod]),19;
  (!n x. (inverse_mod n x < n) = (2 <= n)) /\
  (!n x. (x * inverse_mod n x == num_gcd (n,x)) (num_mod n)) [21]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),20;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!n x. inverse_mod n x < n <=> 2 <= n) /\\\n   (!n x. (x * inverse_mod n x == gcd(n,x)) (mod n))") (ACCEPT_TAC o CONJUNCT2)),21;
|miz}));;

let INVERSE_MOD_LMUL_GEN = Miz3_inline.prove
 (`!n x. (inverse_mod n x * x == gcd(n,x)) (mod n)`,
  ("@binding:Library/pocklington.ml:713:4:INVERSE_MOD_LMUL_GEN:0", {miz|forall n x. (inverse_mod n x * x == gcd (n,x)) (mod n) by (ONCE_REWRITE_TAC [MULT_SYM] THEN REWRITE_TAC [INVERSE_MOD_RMUL_GEN]);
|miz}));;

let INVERSE_MOD_RMUL_EQ = Miz3_inline.prove
 (`!n x. (x * inverse_mod n x == 1) (mod n) <=> coprime(n,x)`,
  ("@binding:Library/pocklington.ml:717:4:INVERSE_MOD_RMUL_EQ:0", {miz|forall n x. (x * inverse_mod n x == 1) (mod n) <=> coprime (n,x)
proof
  let n x be num;
  (x * inverse_mod n x == 1) (mod n) ==> coprime (n,x) [forward] by NUMBER_TAC;
  coprime (n,x) ==> (x * inverse_mod n x == 1) (mod n) [backward]
  proof
    gcd (n,x) = 1 ==> (x * inverse_mod n x == 1) (mod n) [sufficient] by (DISCH_THEN ((o) SUBST1_TAC SYM) THEN REWRITE_TAC [INVERSE_MOD_RMUL_GEN]);
  qed by REWRITE_TAC [COPRIME_GCD], sufficient;
qed by EQ_TAC, forward, backward;
|miz}));;

let INVERSE_MOD_LMUL_EQ = Miz3_inline.prove
 (`!n x. (inverse_mod n x * x == 1) (mod n) <=> coprime(n,x)`,
  ("@binding:Library/pocklington.ml:723:4:INVERSE_MOD_LMUL_EQ:0", {miz|forall n x. (inverse_mod n x * x == 1) (mod n) <=> coprime (n,x) by (ONCE_REWRITE_TAC [MULT_SYM] THEN REWRITE_TAC [INVERSE_MOD_RMUL_EQ]);
|miz}));;

let INVERSE_MOD_LMUL = Miz3_inline.prove
 (`!n x. coprime(n,x) ==> (inverse_mod n x * x == 1) (mod n)`,
  ("@binding:Library/pocklington.ml:727:4:INVERSE_MOD_LMUL:0", {miz|forall n x. coprime (n,x) ==> (inverse_mod n x * x == 1) (mod n) by REWRITE_TAC [INVERSE_MOD_LMUL_EQ];
|miz}));;

let INVERSE_MOD_RMUL = Miz3_inline.prove
 (`!n x. coprime(n,x) ==> (x * inverse_mod n x == 1) (mod n)`,
  ("@binding:Library/pocklington.ml:731:4:INVERSE_MOD_RMUL:0", {miz|forall n x. coprime (n,x) ==> (x * inverse_mod n x == 1) (mod n) by REWRITE_TAC [INVERSE_MOD_RMUL_EQ];
|miz}));;

let INVERSE_MOD_UNIQUE = Miz3_inline.prove
 (`!n a x.
        (a * x == 1) (mod n) /\ x <= n /\ ~(n = 1 /\ x = 0)
        ==> inverse_mod n a = x`,
  ("@binding:Library/pocklington.ml:735:4:INVERSE_MOD_UNIQUE:0", {miz|!n a x.
    (a * x == 1) (num_mod n) /\ x <= n /\ ~(n = 1 /\ x = 0)
    ==> inverse_mod n a = x [1]
proof
  let n a x be num;
  n = 0
  ==> (a * x == 1) (num_mod n) /\ x <= n /\ ~(n = 1 /\ x = 0)
  ==> inverse_mod n a = x [2]
  proof
    assume n = 0 [3];
    (a = 1 /\ x = 1) /\ x <= 0 /\ ~(0 = 1 /\ x = 0) ==> inverse_mod 0 a = x [4]
      by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),3;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [CONG_MOD_0; MULT_EQ_1]),3,4;
  ~(n = 0)
  ==> (a * x == 1) (num_mod n) /\ x <= n /\ ~(n = 1 /\ x = 0)
  ==> inverse_mod n a = x [5]
  proof
    assume ~(n = 0) [6];
    x = n
    ==> (a * x == 1) (num_mod n) /\ x <= n /\ ~(n = 1 /\ x = 0)
    ==> inverse_mod n a = x [7]
    proof
      assume x = n [8];
      n = 1 /\ n <= n ==> inverse_mod n a = n [9]
        by MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC [inverse_mod; LE_REFL]),6,8;
      num_divides n 1 /\ n <= n ==> inverse_mod n a = n [10]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [DIVIDES_ONE]),6,8,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC
  [NUMBER_RULE (parse_term "(a * n == z) (mod n) <=> n divides z")]),6,8,10;
    ~(x = n)
    ==> (a * x == 1) (num_mod n) /\ x <= n /\ ~(n = 1 /\ x = 0)
    ==> inverse_mod n a = x [11]
    proof
      assume ~(x = n) [12];
      ~(n = 1 /\ x = 0)
      ==> x <= n
      ==> (a * x == 1) (num_mod n)
      ==> inverse_mod n a = x [13]
      proof
        assume ~(n = 1 /\ x = 0) [14];
        assume x <= n [15];
        assume (a * x == 1) (num_mod n) [16];
        ~(n = 1) ==> inverse_mod n a = x [17]
        proof
          assume ~(n = 1) [18];
          (a * x == 1) (num_mod n) ==> num_coprime (n,a) [19]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (CONV_TAC NUMBER_RULE),6,12,15,18;
          num_coprime (n,a) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(a * x == 1) (mod n)")),6,12,16,15,18,19;
          (a * inverse_mod n a == 1) (num_mod n) /\
          (a * x == 1) (num_mod n) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [INVERSE_MOD_RMUL_EQ]),6,12,16,15,18,20;
          (inverse_mod n a == x) (num_mod n) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (NUMBER_RULE
     (parse_term
        "(a * x == 1) (mod n) /\\ (a * y == 1) (mod n) ==> (x == y) (mod n)"))),6,12,16,15,18,21;
          2 <= n /\ x < n /\ (inverse_mod n a == x) (num_mod n) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT (thenl_ CONJ_TAC [ASM_ARITH_TAC; ALL_TAC])),6,12,16,15,18,22;
          inverse_mod n a < n /\
          x < n /\
          (inverse_mod n a == x) (num_mod n) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [INVERSE_MOD_BOUND]),6,12,16,15,18,23;
          ?n'.
              inverse_mod n a < n' /\
              x < n' /\
              (inverse_mod n a == x) (num_mod n') [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "n:num")),6,12,16,15,18,24;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONG_IMP_EQ),6,12,16,15,18,25;
        (~(x = n) /\ x <= n ==> ~(n = 1)) ==> inverse_mod n a = x [26]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,12,16,15,17;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (MATCH_MP
        (ARITH_RULE
           (parse_term
              "~(n = 1 /\\ x = 0) ==> ~(x = n) /\\ x <= n ==> ~(n = 1)"))))),6,12,16,15,14,26;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT STRIP_TAC),6,12,13;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "x:num = n")),6,7,11;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),2,5;
|miz}));;

let INVERSE_MOD_1 = Miz3_inline.prove
 (`!n. inverse_mod n 1 = 1`,
  ("@binding:Library/pocklington.ml:757:4:INVERSE_MOD_1:0", {miz|forall n. inverse_mod n 1 = 1 by then_
  (then_
     (thenl_ (then_ GEN_TAC (ASM_CASES_TAC `n <= 1`))
        [ASM_REWRITE_TAC [inverse_mod]; MATCH_MP_TAC INVERSE_MOD_UNIQUE])
     (ASM_SIMP_TAC [ARITH_RULE `~(n <= 1) ==> 1 <= n`; ARITH_EQ]))
  NUMBER_TAC;
|miz}));;

let INVERSE_MOD_CONG = Miz3_inline.prove
 (`!n x y. (x == y) (mod n) ==> inverse_mod n x = inverse_mod n y`,
  ("@binding:Library/pocklington.ml:764:4:INVERSE_MOD_CONG:0", {miz|forall n x y. (x == y) (mod n) ==> inverse_mod n x = inverse_mod n y by then_
  (then_
     (then_
        (then_
           (then_
              (then_
                 (then_
                    (then_
                       (then_ (REPEAT STRIP_TAC) (REWRITE_TAC [inverse_mod]))
                       COND_CASES_TAC) (ASM_REWRITE_TAC []))
                 (FIRST_ASSUM ((o) SUBST1_TAC (MATCH_MP CONG_GCD_RIGHT))))
              AP_TERM_TAC) ABS_TAC) AP_TERM_TAC)
     (UNDISCH_TAC `(x:num == y) (mod n)`))
  (CONV_TAC NUMBER_RULE);
|miz}));;

let INVERSE_MOD_INVERSE_MOD_CONG = Miz3_inline.prove
 (`!n x. coprime(n,x) ==> (inverse_mod n (inverse_mod n x) == x) (mod n)`,
  ("@binding:Library/pocklington.ml:772:4:INVERSE_MOD_INVERSE_MOD_CONG:0", {miz|forall n x.
    coprime (n,x) ==> (inverse_mod n (inverse_mod n x) == x) (mod n)
proof
  let n x be num;
  assume coprime (n,x) [hyp];
  exists x'.
      (x * x' == 1) (mod n) /\
      (x' * inverse_mod n (inverse_mod n x) == 1) (mod n) [sufficient]
  proof
    take inverse_mod n x;
    (x * inverse_mod n x == 1) (mod n) /\
    ((x * inverse_mod n x == 1) (mod n)
     ==> (inverse_mod n x * inverse_mod n (inverse_mod n x) == 1) (mod n)) [sufficient2]
    proof
      thus (x * inverse_mod n x == 1) (mod n) by ASM_REWRITE_TAC [INVERSE_MOD_RMUL_EQ], hyp;
      thus (x * inverse_mod n x == 1) (mod n)
      ==> (inverse_mod n x * inverse_mod n (inverse_mod n x) == 1) (mod n) by (GEN_REWRITE_TAC RAND_CONV [INVERSE_MOD_RMUL_EQ] THEN CONV_TAC NUMBER_RULE), hyp;
    end;
  qed by MATCH_MP_TAC (TAUT `p /\ (p ==> q) ==> p /\ q`), sufficient2;
qed by MATCH_MP_TAC
  (NUMBER_RULE
     `!x'. (x * x' == 1) (mod n) /\ (x' * x'' == 1) (mod n)
         ==> (x'' == x) (mod n)`), sufficient;
|miz}));;

let INVERSE_MOD_INVERSE_MOD = Miz3_inline.prove
 (`!n x. coprime(n,x) /\ 1 <= x /\ x <= n
         ==> inverse_mod n (inverse_mod n x) = x`,
  ("@binding:Library/pocklington.ml:784:4:INVERSE_MOD_INVERSE_MOD:0", {miz|!n x. (coprime (n,x) /\ 1 <= x /\ x <= n
==> inverse_mod n (inverse_mod n x) = x)
proof
  let n x be num;
  assume coprime (n,x) /\ 1 <= x /\ x <= n [hyp];
  (inverse_mod n x * x == 1) (mod n) /\ x <= n /\ ~(n = 1 /\ x = 0) [sufficient] by ASM_SIMP_TAC [INVERSE_MOD_LMUL_EQ; LE_1], hyp;
qed by MATCH_MP_TAC INVERSE_MOD_UNIQUE, sufficient;
|miz}));;

let INVERSE_MOD_NONZERO_ALT = Miz3_inline.prove
 (`!n a. ~(n divides a) ==> ~(inverse_mod n a = 0)`,
  ("@binding:Library/pocklington.ml:790:4:INVERSE_MOD_NONZERO_ALT:0", {miz|forall n a. ~(n divides a) ==> ~(inverse_mod n a = 0)
proof
  let n a be num;
  inverse_mod n a = 0 ==> n divides a [sufficient]
  proof
    assume inverse_mod n a = 0 [hyp];
    (a * inverse_mod n a == gcd (n,a)) (mod n) ==> n divides a [sufficient2] by (ASM_REWRITE_TAC
      [NUMBER_RULE `(a * 0 == b) (mod n) <=> n divides b`] THEN SIMP_TAC [DIVIDES_GCD]), hyp;
  qed by MP_TAC (SPECL [`n:num`; `a:num`] INVERSE_MOD_RMUL_GEN), hyp, sufficient2;
qed by REWRITE_TAC [CONTRAPOS_THM], sufficient;
|miz}));;

let INVERSE_MOD_NONZERO = Miz3_inline.prove
 (`!n a. coprime(n,a) ==> ~(inverse_mod n a = 0)`,
  ("@binding:Library/pocklington.ml:797:4:INVERSE_MOD_NONZERO:0", {miz|forall n a. coprime (n,a) ==> ~(inverse_mod n a = 0) by thenl_ (then_ (REPEAT GEN_TAC) (ASM_CASES_TAC `n = 1`))
  [ASM_REWRITE_TAC [inverse_mod; ARITH];
  then_ (then_ DISCH_TAC (MATCH_MP_TAC INVERSE_MOD_NONZERO_ALT))
    (ASM_SIMP_TAC
       [DIVIDES_ONE;
       NUMBER_RULE
         `coprime(n,a) ==> (n divides a <=> n divides 1)`])];
|miz}));;

let INVERSE_MOD_BOUND_LE = Miz3_inline.prove
 (`!n a. inverse_mod n a <= n <=> ~(n = 0)`,
  ("@binding:Library/pocklington.ml:805:4:INVERSE_MOD_BOUND_LE:0", {miz|forall n a. inverse_mod n a <= n <=> ~(n = 0)
proof
  let n be num;
  forall a. (2 < n \/ 2 = n) \/ inverse_mod n a = n <=> ~(n = 0) [sufficient] by (REWRITE_TAC [inverse_mod] THEN ARITH_TAC);
qed by REWRITE_TAC [LE_LT; INVERSE_MOD_BOUND], sufficient;
|miz}));;

let INVERSE_MOD_INVERSION = Miz3_inline.prove
 (`!m n. coprime(m,n)
         ==> m * inverse_mod n m + n * inverse_mod m n = m * n + 1`,
  ("@binding:Library/pocklington.ml:810:4:INVERSE_MOD_INVERSION:0", {miz|!m n.
    num_coprime (m,n)
    ==> m * inverse_mod n m + n * inverse_mod m n = m * n + 1 [1]
proof
  let m n be num;
  m = 0
  ==> num_coprime (m,n)
  ==> m * inverse_mod n m + n * inverse_mod m n = m * n + 1 [2]
  proof
    assume m = 0 [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [COPRIME_0; inverse_mod; MULT_CLAUSES; ADD_CLAUSES; ARITH]),3;
  ~(m = 0)
  ==> num_coprime (m,n)
  ==> m * inverse_mod n m + n * inverse_mod m n = m * n + 1 [4]
  proof
    assume ~(m = 0) [5];
    n = 0
    ==> num_coprime (m,n)
    ==> m * inverse_mod n m + n * inverse_mod m n = m * n + 1 [6]
    proof
      assume n = 0 [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [COPRIME_0; inverse_mod; MULT_CLAUSES; ADD_CLAUSES; ARITH]),5,7;
    ~(n = 0)
    ==> num_coprime (m,n)
    ==> m * inverse_mod n m + n * inverse_mod m n = m * n + 1 [8]
    proof
      assume ~(n = 0) [9];
      num_coprime (m,n)
      ==> m * inverse_mod n m + n * inverse_mod m n = m * n + 1 [10]
      proof
        assume num_coprime (m,n) [11];
        num_coprime (m,n) /\ num_coprime (n,m) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [COPRIME_SYM]),5,9,11;
        (m * inverse_mod n m + n * inverse_mod m n == 1) (num_mod m) /\
        (m * inverse_mod n m + n * inverse_mod m n == 1) (num_mod n) [13] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC
  [NUMBER_RULE (parse_term "(m * x + a == 1) (mod m) <=> (a == 1) (mod m)");
  NUMBER_RULE (parse_term "(a + m * x == 1) (mod m) <=> (a == 1) (mod m)");
  INVERSE_MOD_RMUL_EQ;
  INVERSE_MOD_LMUL_EQ]),5,9,11,12;
        num_coprime (m,n) /\
        (m * inverse_mod n m + n * inverse_mod m n == 1) (num_mod m) /\
        (m * inverse_mod n m + n * inverse_mod m n == 1) (num_mod n) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),5,9,11,13;
        (m * inverse_mod n m + n * inverse_mod m n == 1)
        (num_mod (m * n)) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC CONG_CHINESE),5,9,11,14;
        m = 1
        ==> ((m = 0 \/ inverse_mod n m = 0) /\
             (n = 0 \/ inverse_mod m n = 0)) /\
            m = 1 /\
            n = 1
        ==> m * inverse_mod n m + n * inverse_mod m n = m * n + 1 [16]
        proof
          assume m = 1 [17];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [inverse_mod; ARITH]),5,9,11,17;
        ~(m = 1)
        ==> ((m = 0 \/ inverse_mod n m = 0) /\
             (n = 0 \/ inverse_mod m n = 0)) /\
            m = 1 /\
            n = 1
        ==> m * inverse_mod n m + n * inverse_mod m n = m * n + 1 [18]
        proof
          assume ~(m = 1) [19];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [inverse_mod; ARITH]),5,9,11,19;
        ((m = 0 \/ inverse_mod n m = 0) /\
         (n = 0 \/ inverse_mod m n = 0)) /\
        m = 1 /\
        n = 1
        ==> m * inverse_mod n m + n * inverse_mod m n = m * n + 1 [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "m = 1")),5,9,11,16,18;
        !q.
            m * inverse_mod n m + n * inverse_mod m n = 1 + q * m * n
            ==> m * inverse_mod n m + n * inverse_mod m n = m * n + 1 [21]
        proof
          let q be num;
          q = 0
          ==> m * inverse_mod n m + n * inverse_mod m n = 1 + q * m * n
          ==> m * inverse_mod n m + n * inverse_mod m n = m * n + 1 [22]
          proof
            assume q = 0 [23];
            n = 1
            ==> m = 1
            ==> inverse_mod n m = 0 /\ n = 1 /\ inverse_mod m n = 1 \/
                (m = 1 /\ inverse_mod n m = 1) /\ inverse_mod m n = 0
            ==> m * inverse_mod n m + n * inverse_mod m n = m * n + 1 [24]
            proof
              assume n = 1 [25];
              assume m = 1 [26];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [COPRIME_0; inverse_mod; ARITH]),5,9,11,23,26,25;
            ~(n = 1)
            ==> m = 1
            ==> inverse_mod n m = 0 /\ n = 1 /\ inverse_mod m n = 1 \/
                (m = 1 /\ inverse_mod n m = 1) /\ inverse_mod m n = 0
            ==> m * inverse_mod n m + n * inverse_mod m n = m * n + 1 [27]
            proof
              assume ~(n = 1) [28];
              assume m = 1 [29];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [COPRIME_0; inverse_mod; ARITH]),5,9,11,23,29,28;
            n = 1
            ==> ~(m = 1)
            ==> inverse_mod n m = 0 /\ n = 1 /\ inverse_mod m n = 1 \/
                (m = 1 /\ inverse_mod n m = 1) /\ inverse_mod m n = 0
            ==> m * inverse_mod n m + n * inverse_mod m n = m * n + 1 [30]
            proof
              assume n = 1 [31];
              assume ~(m = 1) [32];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [COPRIME_0; inverse_mod; ARITH]),5,9,11,23,32,31;
            ~(n = 1)
            ==> ~(m = 1)
            ==> inverse_mod n m = 0 /\ n = 1 /\ inverse_mod m n = 1 \/
                (m = 1 /\ inverse_mod n m = 1) /\ inverse_mod m n = 0
            ==> m * inverse_mod n m + n * inverse_mod m n = m * n + 1 [33]
            proof
              assume ~(n = 1) [34];
              assume ~(m = 1) [35];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [COPRIME_0; inverse_mod; ARITH]),5,9,11,23,35,34;
            inverse_mod n m = 0 /\ n = 1 /\ inverse_mod m n = 1 \/
            (m = 1 /\ inverse_mod n m = 1) /\ inverse_mod m n = 0
            ==> m * inverse_mod n m + n * inverse_mod m n = m * n + 1 [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 4 (MAP_EVERY ASM_CASES_TAC [parse_term "m = 1"; parse_term "n = 1"]),5,9,11,23,24,27,30,33;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [MULT_CLAUSES;
  ADD_CLAUSES;
  MULT_EQ_0;
  MULT_EQ_1;
  ARITH_RULE (parse_term "a + b = 1 <=> a = 0 /\\ b = 1 \\/ a = 1 /\\ b = 0")]),5,9,11,23,36;
          ~(q = 0)
          ==> m * inverse_mod n m + n * inverse_mod m n = 1 + q * m * n
          ==> m * inverse_mod n m + n * inverse_mod m n = m * n + 1 [37]
          proof
            assume ~(q = 0) [38];
            q = 1
            ==> m * inverse_mod n m + n * inverse_mod m n =
                1 + q * m * n
            ==> m * inverse_mod n m + n * inverse_mod m n = m * n + 1 [39]
            proof
              assume q = 1 [40];
              m * inverse_mod n m + n * inverse_mod m n = 1 + 1 * m * n
              ==> m * inverse_mod n m + n * inverse_mod m n = m * n + 1 [41]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ARITH_TAC),5,9,11,38,40;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,9,11,38,40,41;
            ~(q = 1)
            ==> m * inverse_mod n m + n * inverse_mod m n =
                1 + q * m * n
            ==> m * inverse_mod n m + n * inverse_mod m n = m * n + 1 [42]
            proof
              assume ~(q = 1) [43];
              2 <= q \/ m * n = 0 [44]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_ARITH_TAC),5,9,11,38,43;
              2 * m * n <= q * m * n [45]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [LE_MULT_RCANCEL]),5,9,11,38,43,44;
              m * inverse_mod n m <= m * n /\
              n * inverse_mod m n <= n * m /\
              2 * m * n <= q * m * n [46]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LE_MULT_LCANCEL; INVERSE_MOD_BOUND_LE]),5,9,11,38,43,45;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE
     (parse_term
        "m * x <= m * n /\\ n * y <= n * m /\\ 2 * m * n <= q * m * n\n    ==> m * x + n * y = 1 + q * m * n ==> u:num = v"))),5,9,11,38,43,46;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "q = 1")),5,9,11,38,39,42;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "q = 0")),5,9,11,22,37;
        (?m'.
             m * inverse_mod n m + n * inverse_mod m n = 1 + m' * m * n)
        ==> m * inverse_mod n m + n * inverse_mod m n = m * n + 1 [47]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "q:num") MP_TAC)),5,9,11,21;
        ((m = 0 \/ inverse_mod n m = 0) /\
         (n = 0 \/ inverse_mod m n = 0)) /\
        m = 1 /\
        n = 1 \/
        (?m'.
             m * inverse_mod n m + n * inverse_mod m n = 1 + m' * m * n)
        ==> m * inverse_mod n m + n * inverse_mod m n = m * n + 1 [48]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN MP_TAC)),5,9,11,20,47;
        (m * inverse_mod n m + n * inverse_mod m n == 1)
        (num_mod (m * n))
        ==> m * inverse_mod n m + n * inverse_mod m n = m * n + 1 [49]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [CONG_TO_1; ADD_EQ_0; MULT_EQ_0; MULT_EQ_1]),5,9,11,48;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(m * inverse_mod n m + n * inverse_mod m n == 1) (mod (m * n))") MP_TAC),5,9,11,15,49;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),5,9,10;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n = 0")),5,6,8;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "m = 0")),2,4;
|miz}));;

let INVERSE_MOD_CONV =
  let rec gcdex(m,n) =
    if n </ m then let (x,y) = gcdex(n,m) in (y,x)
    else if m =/ num 0 then (num 0,num 1) else
    let q = quo_num n m in
    let r = n -/ q */ m in
    let (x,y) = gcdex(r,m) in (y -/ q */ x,x) in
  let pth_01,pth = (CONJ_PAIR o prove)
   (`(inverse_mod 0 n = 1 /\ inverse_mod 1 n = 1) /\
     (MAX 2 p <= n /\ (m * p) MOD n = 1 ==> inverse_mod n m = p)`,
    CONJ_TAC THENL [REWRITE_TAC[inverse_mod; ARITH]; STRIP_TAC] THEN
    MATCH_MP_TAC INVERSE_MOD_UNIQUE THEN ONCE_REWRITE_TAC[CONG_SYM] THEN
    ASM_REWRITE_TAC[CONG; MOD_EQ_SELF] THEN ASM_ARITH_TAC)
  and dest_iterm = dest_binop `inverse_mod`
  and m_tm = `m:num` and n_tm = `n:num` and p_tm = `p:num` in
  let baseconv = GEN_REWRITE_CONV I [pth_01] in
  fun tm ->
   let ntm,mtm = dest_iterm tm in
   let n = dest_numeral ntm and m = dest_numeral mtm in
   if n <=/ num_1 then baseconv tm else
   let (x,y) = gcdex(m,n) in
   let d = x */ m +/ y */ n in
   if d <>/ num_1 then failwith "INVERSE_MOD_CONV: not coprime" else
   let p = mod_num x n in
   let th = INST[mtm,m_tm; ntm,n_tm; mk_numeral p,p_tm] pth in
   MP th (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th))));;

(* ------------------------------------------------------------------------- *)
(* Square-free natural numbers.                                              *)
(* ------------------------------------------------------------------------- *)

let squarefree = new_definition
 `squarefree n <=> !m. m EXP 2 divides n ==> m = 1`;;

let SQUAREFREE_0 = Miz3_inline.prove
 (`~squarefree 0`,
  ("@binding:Library/pocklington.ml:880:4:SQUAREFREE_0:0", {miz|~squarefree 0 by (REWRITE_TAC [squarefree; DIVIDES_0] THEN MESON_TAC [ARITH_RULE `~(1 = 0)`]);
|miz}));;

let SQUAREFREE_1 = Miz3_inline.prove
 (`squarefree 1`,
  ("@binding:Library/pocklington.ml:884:4:SQUAREFREE_1:0", {miz|squarefree 1 by REWRITE_TAC [squarefree; DIVIDES_ONE; EXP_EQ_1; ARITH_EQ];
|miz}));;

let SQUAREFREE_IMP_NZ = Miz3_inline.prove
 (`!n. squarefree n ==> ~(n = 0)`,
  ("@binding:Library/pocklington.ml:888:4:SQUAREFREE_IMP_NZ:0", {miz|forall n. squarefree n ==> ~(n = 0) by MESON_TAC [SQUAREFREE_0];
|miz}));;

let SQUAREFREE_PRIME,SQUAREFREE_PRIME_DIVISOR = ((Miz3_inline.theorem "@binding:Library/pocklington.ml:892:4:SQUAREFREE_PRIME:0" {miz|!n. squarefree n = (!p. prime p ==> ~num_divides (p EXP 2) n) [1]
proof
  !n.
      (!m. num_divides (m EXP 2) n ==> m = 1) =
      (!p. prime p ==> ~num_divides (p EXP 2) n) /\
      (!m. num_divides (m EXP 2) n ==> m = 1) =
      (!p. prime p /\ num_divides p n ==> ~num_divides (p EXP 2) n) [2]
  proof
    let n be num;
    (!p. prime p ==> ~num_divides (p EXP 2) n)
    ==> (!p. prime p /\ num_divides p n ==> ~num_divides (p EXP 2) n) [3]
      by MESON_TAC [];
    (!m. num_divides (m EXP 2) n ==> m = 1)
    ==> (!p. prime p ==> ~num_divides (p EXP 2) n) [4]
      from MESON_TAC [PRIME_1];
    (!p. prime p /\ num_divides p n ==> ~num_divides (p EXP 2) n)
    ==> (!m. num_divides (m EXP 2) n ==> m = 1) [5]
    proof
      assume !p.
                 prime p /\ num_divides p n
                 ==> ~num_divides (p EXP 2) n [6];
      !m. num_divides (m EXP 2) n ==> m = 1 [7]
      proof
        let m be num;
        num_divides (m EXP 2) n ==> m = 1 [8]
        proof
          assume num_divides (m EXP 2) n [9];
          m = 1 ==> m = 1 [10]
          proof
            assume m = 1 [11];
          qed by ACCEPT_TAC,11;
          ~(m = 1) ==> m = 1 [12]
          proof
            assume ~(m = 1) [13];
            !p. num_divides p m ==> prime p ==> F [14]
            proof
              let p be num;
              assume num_divides p m [15];
              assume prime p [16];
              num_divides p m
              ==> num_divides (m EXP 2) n
              ==> num_divides p n /\ num_divides (p EXP 2) n [17]
                by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC NUMBER_RULE),13,16;
              num_divides p n /\ num_divides (p EXP 2) n [18]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "m EXP 2 divides n"; parse_term "(p:num) divides m"]),9,13,16,15,17;
              (prime p /\ num_divides p n ==> ~num_divides (p EXP 2) n)
              ==> F [19]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [NOT_IMP]),9,13,16,15,18;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "p:num")))),6,9,13,16,15,19;
            ~(?p. prime p /\ num_divides p m) [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "p:num") STRIP_ASSUME_TAC)),6,9,13,14;
            (~(m = 1) ==> (?p. prime p /\ num_divides p m)) ==> F [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),6,9,13,20;
            F [22]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (SPEC (parse_term "m:num") PRIME_FACTOR)),6,9,13,21;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),6,9,13,22;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "m = 1")),6,9,10,12;
      qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),6,8;
    qed by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "m:num")),6,7;
    ((!m. num_divides (m EXP 2) n ==> m = 1)
    ==> (!p. prime p ==> ~num_divides (p EXP 2) n)) /\
    ((!p. prime p /\ num_divides p n ==> ~num_divides (p EXP 2) n)
    ==> (!m. num_divides (m EXP 2) n ==> m = 1)) [23]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),4,5;
    ((!p. prime p ==> ~num_divides (p EXP 2) n)
    ==> (!p. prime p /\ num_divides p n ==> ~num_divides (p EXP 2) n)) /\
    ((!m. num_divides (m EXP 2) n ==> m = 1)
    ==> (!p. prime p ==> ~num_divides (p EXP 2) n)) /\
    ((!p. prime p /\ num_divides p n ==> ~num_divides (p EXP 2) n)
    ==> (!m. num_divides (m EXP 2) n ==> m = 1)) [24]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),3,23;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(q ==> r) /\\ (p ==> q) /\\ (r ==> p)\n    ==> (p <=> q) /\\ (p <=> r)"))),24;
  (!n. squarefree n = (!p. prime p ==> ~num_divides (p EXP 2) n)) /\
  (!n.
       squarefree n =
       (!p. prime p /\ num_divides p n ==> ~num_divides (p EXP 2) n)) [25]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM; squarefree]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!n. squarefree n <=> !p. prime p ==> ~(p EXP 2 divides n)) /\\\n   (!n. squarefree n <=> !p. prime p /\\ p divides n ==> ~(p EXP 2 divides n))") (ACCEPT_TAC o CONJUNCT1)),25;
|miz}),(Miz3_inline.theorem "@binding:Library/pocklington.ml:892:21:SQUAREFREE_PRIME_DIVISOR:0" {miz|!n.
    squarefree n =
    (!p. prime p /\ num_divides p n ==> ~num_divides (p EXP 2) n) [1]
proof
  !n.
      (!m. num_divides (m EXP 2) n ==> m = 1) =
      (!p. prime p ==> ~num_divides (p EXP 2) n) /\
      (!m. num_divides (m EXP 2) n ==> m = 1) =
      (!p. prime p /\ num_divides p n ==> ~num_divides (p EXP 2) n) [2]
  proof
    let n be num;
    (!p. prime p ==> ~num_divides (p EXP 2) n)
    ==> (!p. prime p /\ num_divides p n ==> ~num_divides (p EXP 2) n) [3]
      by MESON_TAC [];
    (!m. num_divides (m EXP 2) n ==> m = 1)
    ==> (!p. prime p ==> ~num_divides (p EXP 2) n) [4]
      from MESON_TAC [PRIME_1];
    (!p. prime p /\ num_divides p n ==> ~num_divides (p EXP 2) n)
    ==> (!m. num_divides (m EXP 2) n ==> m = 1) [5]
    proof
      assume !p.
                 prime p /\ num_divides p n
                 ==> ~num_divides (p EXP 2) n [6];
      !m. num_divides (m EXP 2) n ==> m = 1 [7]
      proof
        let m be num;
        num_divides (m EXP 2) n ==> m = 1 [8]
        proof
          assume num_divides (m EXP 2) n [9];
          m = 1 ==> m = 1 [10]
          proof
            assume m = 1 [11];
          qed by ACCEPT_TAC,11;
          ~(m = 1) ==> m = 1 [12]
          proof
            assume ~(m = 1) [13];
            !p. num_divides p m ==> prime p ==> F [14]
            proof
              let p be num;
              assume num_divides p m [15];
              assume prime p [16];
              num_divides p m
              ==> num_divides (m EXP 2) n
              ==> num_divides p n /\ num_divides (p EXP 2) n [17]
                by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC NUMBER_RULE),13,16;
              num_divides p n /\ num_divides (p EXP 2) n [18]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "m EXP 2 divides n"; parse_term "(p:num) divides m"]),9,13,16,15,17;
              (prime p /\ num_divides p n ==> ~num_divides (p EXP 2) n)
              ==> F [19]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [NOT_IMP]),9,13,16,15,18;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "p:num")))),6,9,13,16,15,19;
            ~(?p. prime p /\ num_divides p m) [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "p:num") STRIP_ASSUME_TAC)),6,9,13,14;
            (~(m = 1) ==> (?p. prime p /\ num_divides p m)) ==> F [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),6,9,13,20;
            F [22]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (SPEC (parse_term "m:num") PRIME_FACTOR)),6,9,13,21;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),6,9,13,22;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "m = 1")),6,9,10,12;
      qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),6,8;
    qed by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "m:num")),6,7;
    ((!m. num_divides (m EXP 2) n ==> m = 1)
    ==> (!p. prime p ==> ~num_divides (p EXP 2) n)) /\
    ((!p. prime p /\ num_divides p n ==> ~num_divides (p EXP 2) n)
    ==> (!m. num_divides (m EXP 2) n ==> m = 1)) [23]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),4,5;
    ((!p. prime p ==> ~num_divides (p EXP 2) n)
    ==> (!p. prime p /\ num_divides p n ==> ~num_divides (p EXP 2) n)) /\
    ((!m. num_divides (m EXP 2) n ==> m = 1)
    ==> (!p. prime p ==> ~num_divides (p EXP 2) n)) /\
    ((!p. prime p /\ num_divides p n ==> ~num_divides (p EXP 2) n)
    ==> (!m. num_divides (m EXP 2) n ==> m = 1)) [24]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),3,23;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(q ==> r) /\\ (p ==> q) /\\ (r ==> p)\n    ==> (p <=> q) /\\ (p <=> r)"))),24;
  (!n. squarefree n = (!p. prime p ==> ~num_divides (p EXP 2) n)) /\
  (!n.
       squarefree n =
       (!p. prime p /\ num_divides p n ==> ~num_divides (p EXP 2) n)) [25]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM; squarefree]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!n. squarefree n <=> !p. prime p ==> ~(p EXP 2 divides n)) /\\\n   (!n. squarefree n <=> !p. prime p /\\ p divides n ==> ~(p EXP 2 divides n))") (ACCEPT_TAC o CONJUNCT2)),25;
|miz}));;

let SQUAREFREE_INDEX = Miz3_inline.prove
 (`!n. squarefree n <=> ~(n = 0) /\ !m. index m n <= 1`,
  ("@binding:Library/pocklington.ml:909:4:SQUAREFREE_INDEX:0", {miz|forall n. squarefree n <=> ~(n = 0) /\ (forall m. index m n <= 1) by then_
  (then_
     (then_
        (then_
           (then_
              (then_
                 (then_
                    (thenl_
                       (then_
                          (then_ GEN_TAC
                             (REWRITE_TAC
                                [squarefree; PRIMEPOW_DIVIDES_INDEX]))
                          (ASM_CASES_TAC `n = 0`))
                       [ASM_MESON_TAC [ARITH_RULE `~(1 = 0)`];
                       ASM_REWRITE_TAC
                         [TAUT `p \/ q ==> p <=> q ==> p`]])
                    AP_TERM_TAC) (GEN_REWRITE_TAC I [FUN_EQ_THM]))
              (X_GEN_TAC `m:num`))
           (ASM_CASES_TAC `m = 1`))
        (ASM_REWRITE_TAC [ARITH_RULE `~(2 <= n) <=> n <= 1`]))
     (ASM_REWRITE_TAC [index_def])) (CONV_TAC NUM_REDUCE_CONV);
|miz}));;

let SQUAREFREE_PRIME_INDEX = Miz3_inline.prove
 (`!n. squarefree n <=>
       ~(n = 0) /\ !p. prime p ==> index p n <= 1`,
  ("@binding:Library/pocklington.ml:920:4:SQUAREFREE_PRIME_INDEX:0", {miz|!n. (squarefree n <=> ~(n = 0) /\ (forall p. prime p ==> index p n <= 1)) by then_
  (then_
     (then_
        (then_ (then_ GEN_TAC (REWRITE_TAC [SQUAREFREE_PRIME]))
           (REWRITE_TAC [PRIMEPOW_DIVIDES_INDEX]))
        (ASM_CASES_TAC `n = 0`))
     (ASM_REWRITE_TAC
        [DE_MORGAN_THM; ARITH_RULE `~(2 <= n) <=> n <= 1`]))
  (ASM_MESON_TAC [PRIME_1; PRIME_2]);
|miz}));;

let SQUAREFREE_COPRIME,SQUAREFREE_COPRIME_DIVISORS = ((Miz3_inline.theorem "@binding:Library/pocklington.ml:929:4:SQUAREFREE_COPRIME:0" {miz|!n. squarefree n = (!a b. a * b = n ==> num_coprime (a,b)) [1]
proof
  !n.
      (!m. num_divides (m EXP 2) n ==> m = 1) =
      (!a b. a * b = n ==> num_coprime (a,b)) /\
      (!m. num_divides (m EXP 2) n ==> m = 1) =
      (!a b. num_divides (a * b) n ==> num_coprime (a,b)) [2]
  proof
    let n be num;
    (!a b. num_divides (a * b) n ==> num_coprime (a,b))
    ==> (!m. num_divides (m * m) n ==> m = 1) [3]
      by MESON_TAC [COPRIME_REFL];
    (!a b. num_divides (a * b) n ==> num_coprime (a,b))
    ==> (!m. num_divides (m EXP 2) n ==> m = 1) [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXP_2]),3;
    (!a b. a * b = n ==> num_coprime (a,b))
    ==> (!a b. (?x. n = a * b * x) ==> num_coprime (a,b)) [5]
      from MESON_TAC [COPRIME_RMUL];
    (!a b. a * b = n ==> num_coprime (a,b))
    ==> (!a b. num_divides (a * b) n ==> num_coprime (a,b)) [6]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [divides; GSYM MULT_ASSOC]),5;
    (!m. num_divides (m * m) n ==> m = 1)
    ==> (!a b. a * b = n ==> (!d. num_divides d a /\ num_divides d b ==> d = 1)) [7]
      from MESON_TAC [DIVIDES_MUL2];
    (!m. num_divides (m EXP 2) n ==> m = 1)
    ==> (!a b. a * b = n ==> num_coprime (a,b)) [8]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [coprime; EXP_2]),7;
    ((!a b. num_divides (a * b) n ==> num_coprime (a,b))
    ==> (!m. num_divides (m EXP 2) n ==> m = 1)) /\
    ((!a b. a * b = n ==> num_coprime (a,b))
    ==> (!a b. num_divides (a * b) n ==> num_coprime (a,b))) /\
    ((!m. num_divides (m EXP 2) n ==> m = 1)
    ==> (!a b. a * b = n ==> num_coprime (a,b))) [9]
      by MIZ3_HOL_BRANCHES [] 3 (REPEAT CONJ_TAC),4,6,8;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(r ==> p) /\\ (q ==> r) /\\ (p ==> q)\n    ==> (p <=> q) /\\ (p <=> r)"))),9;
  (!n. squarefree n = (!a b. a * b = n ==> num_coprime (a,b))) /\
  (!n.
       squarefree n =
       (!a b. num_divides (a * b) n ==> num_coprime (a,b))) [10]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [squarefree; AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!n. squarefree n <=> !a b. a * b = n ==> coprime(a,b)) /\\\n   (!n. squarefree n <=> !a b. a * b divides n ==> coprime(a,b))") (ACCEPT_TAC o CONJUNCT1)),10;
|miz}),(Miz3_inline.theorem "@binding:Library/pocklington.ml:929:23:SQUAREFREE_COPRIME_DIVISORS:0" {miz|!n. squarefree n = (!a b. num_divides (a * b) n ==> num_coprime (a,b)) [1]
proof
  !n.
      (!m. num_divides (m EXP 2) n ==> m = 1) =
      (!a b. a * b = n ==> num_coprime (a,b)) /\
      (!m. num_divides (m EXP 2) n ==> m = 1) =
      (!a b. num_divides (a * b) n ==> num_coprime (a,b)) [2]
  proof
    let n be num;
    (!a b. num_divides (a * b) n ==> num_coprime (a,b))
    ==> (!m. num_divides (m * m) n ==> m = 1) [3]
      by MESON_TAC [COPRIME_REFL];
    (!a b. num_divides (a * b) n ==> num_coprime (a,b))
    ==> (!m. num_divides (m EXP 2) n ==> m = 1) [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXP_2]),3;
    (!a b. a * b = n ==> num_coprime (a,b))
    ==> (!a b. (?x. n = a * b * x) ==> num_coprime (a,b)) [5]
      from MESON_TAC [COPRIME_RMUL];
    (!a b. a * b = n ==> num_coprime (a,b))
    ==> (!a b. num_divides (a * b) n ==> num_coprime (a,b)) [6]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [divides; GSYM MULT_ASSOC]),5;
    (!m. num_divides (m * m) n ==> m = 1)
    ==> (!a b. a * b = n ==> (!d. num_divides d a /\ num_divides d b ==> d = 1)) [7]
      from MESON_TAC [DIVIDES_MUL2];
    (!m. num_divides (m EXP 2) n ==> m = 1)
    ==> (!a b. a * b = n ==> num_coprime (a,b)) [8]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [coprime; EXP_2]),7;
    ((!a b. num_divides (a * b) n ==> num_coprime (a,b))
    ==> (!m. num_divides (m EXP 2) n ==> m = 1)) /\
    ((!a b. a * b = n ==> num_coprime (a,b))
    ==> (!a b. num_divides (a * b) n ==> num_coprime (a,b))) /\
    ((!m. num_divides (m EXP 2) n ==> m = 1)
    ==> (!a b. a * b = n ==> num_coprime (a,b))) [9]
      by MIZ3_HOL_BRANCHES [] 3 (REPEAT CONJ_TAC),4,6,8;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(r ==> p) /\\ (q ==> r) /\\ (p ==> q)\n    ==> (p <=> q) /\\ (p <=> r)"))),9;
  (!n. squarefree n = (!a b. a * b = n ==> num_coprime (a,b))) /\
  (!n.
       squarefree n =
       (!a b. num_divides (a * b) n ==> num_coprime (a,b))) [10]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [squarefree; AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!n. squarefree n <=> !a b. a * b = n ==> coprime(a,b)) /\\\n   (!n. squarefree n <=> !a b. a * b divides n ==> coprime(a,b))") (ACCEPT_TAC o CONJUNCT2)),10;
|miz}));;

let SQUAREFREE_DIVISOR = Miz3_inline.prove
 (`!m n. squarefree n /\ m divides n ==> squarefree m`,
  ("@binding:Library/pocklington.ml:941:4:SQUAREFREE_DIVISOR:0", {miz|forall m n. squarefree n /\ m divides n ==> squarefree m by then_
  (then_
     (then_ (then_ (REWRITE_TAC [squarefree]) (REPEAT STRIP_TAC))
        (FIRST_X_ASSUM MATCH_MP_TAC)) (REPEAT (POP_ASSUM MP_TAC)))
  (CONV_TAC NUMBER_RULE);
|miz}));;

let PRIME_IMP_SQUAREFREE = Miz3_inline.prove
 (`!p. prime p ==> squarefree p`,
  ("@binding:Library/pocklington.ml:947:4:PRIME_IMP_SQUAREFREE:0", {miz|forall p. prime p ==> squarefree p
proof
  let p be num;
  assume prime p [hyp];
  forall p'. prime p' ==> p' = p ==> ~(p EXP 2 divides p) [sufficient]
  proof
    let p' be num;
    ~(p EXP 2 divides p EXP 1) [sufficient3] by (ASM_SIMP_TAC [DIVIDES_EXP_LE; PRIME_GE_2] THEN CONV_TAC NUM_REDUCE_CONV), hyp;
    ~(p EXP 2 divides p) [sufficient2] by GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM EXP_1], hyp, sufficient3;
  qed by REPLICATE_TAC 2 (DISCH_THEN (K ALL_TAC)), hyp, sufficient2;
qed by ASM_SIMP_TAC [SQUAREFREE_PRIME_DIVISOR; DIVIDES_PRIME_PRIME; IMP_CONJ], hyp, sufficient;
|miz}));;

let SQUAREFREE_MUL = Miz3_inline.prove
 (`!m n. squarefree(m * n) <=> coprime(m,n) /\ squarefree m /\ squarefree n`,
  ("@binding:Library/pocklington.ml:956:4:SQUAREFREE_MUL:0", {miz|!m n. (squarefree (m * n) <=> coprime (m,n) /\ squarefree m /\ squarefree n) by thenl_
  (then_
     (thenl_
        (then_ (REPEAT GEN_TAC)
           (ASM_CASES_TAC `coprime(m:num,n)`))
        [ASM_REWRITE_TAC []; ASM_MESON_TAC [SQUAREFREE_COPRIME]]) EQ_TAC)
  [then_ (REWRITE_TAC [squarefree]) (MESON_TAC [DIVIDES_LMUL; DIVIDES_RMUL]);
  ASM_SIMP_TAC [SQUAREFREE_PRIME; PRIME_DIVPROD_POW_EQ]];
|miz}));;

let SQUAREFREE_EXP = Miz3_inline.prove
 (`!n k. squarefree(n EXP k) <=> n = 1 \/ k = 0 \/ squarefree n /\ k = 1`,
  ("@binding:Library/pocklington.ml:964:4:SQUAREFREE_EXP:0", {miz|forall n k.
    squarefree (n EXP k) <=> n = 1 \/ k = 0 \/ squarefree n /\ k = 1 by then_
  (then_
     (then_
        (then_
           (then_
              (then_
                 (then_
                    (then_
                       (then_
                          (then_
                             (then_ (REPEAT GEN_TAC)
                                (ASM_CASES_TAC `n = 1`))
                             (ASM_REWRITE_TAC [EXP_ONE; SQUAREFREE_1]))
                          (ASM_CASES_TAC `k = 0`))
                       (ASM_REWRITE_TAC [EXP; SQUAREFREE_1]))
                    (ASM_CASES_TAC `k = 1`))
                 (ASM_REWRITE_TAC [EXP_1])) (REWRITE_TAC [squarefree]))
           (DISCH_THEN ((o) MP_TAC (SPEC `n:num`))))
        (ASM_REWRITE_TAC [])) (MATCH_MP_TAC DIVIDES_EXP_LE_IMP))
  ASM_ARITH_TAC;
|miz}));;

let SQUAREFREE_DIVIDES = Miz3_inline.prove
 (`!q n. squarefree q
         ==> (q divides n <=> !p. prime p /\ p divides q ==> p divides n)`,
  ("@binding:Library/pocklington.ml:974:4:SQUAREFREE_DIVIDES:0", {miz|!q n. (squarefree q
==> (q divides n <=>
     (forall p. prime p /\ p divides q ==> p divides n))) by then_
  (then_
     (then_
        (then_
           (then_
              (then_
                 (then_
                    (then_
                       (then_
                          (then_
                             (then_
                                (then_
                                   (then_
                                      (REWRITE_TAC [SQUAREFREE_PRIME_INDEX])
                                      (REPEAT STRIP_TAC))
                                   (ASM_SIMP_TAC
                                      [IMP_CONJ; DIVIDES_INDEX; PRIME_IMP_NZ]))
                                (ASM_CASES_TAC `n = 0`))
                             (ASM_SIMP_TAC [INDEX_PRIME])) AP_TERM_TAC)
                       (GEN_REWRITE_TAC I [FUN_EQ_THM]))
                    (X_GEN_TAC `p:num`))
                 (FIRST_X_ASSUM ((o) MP_TAC (SPEC `p:num`))))
              (ASM_CASES_TAC `prime p`))
           (ASM_REWRITE_TAC
              [MESON [LE_0]
                 `(if p then 1 else 0) <= x <=> p ==> 1 <= x`]))
        (ONCE_REWRITE_TAC
           [TAUT `p ==> q ==> r <=> q ==> p ==> r`]))
     (ASM_REWRITE_TAC [FORALL_UNWIND_THM1])) ARITH_TAC;
|miz}));;

let SQUAREFREE_DIVEXP = Miz3_inline.prove
 (`!n q x. squarefree q /\ q divides x EXP n ==> q divides x`,
  ("@binding:Library/pocklington.ml:987:4:SQUAREFREE_DIVEXP:0", {miz|forall n q x. squarefree q /\ q divides x EXP n ==> q divides x by SIMP_TAC [IMP_CONJ; SQUAREFREE_DIVIDES; PRIME_DIVEXP_EQ];
|miz}));;

let SQUAREFREE_DIVEXP_EQ = Miz3_inline.prove
 (`!n q x. squarefree q /\ ~(n = 0) ==> (q divides x EXP n <=> q divides x)`,
  ("@binding:Library/pocklington.ml:991:4:SQUAREFREE_DIVEXP_EQ:0", {miz|forall n q x.
    squarefree q /\ ~(n = 0) ==> (q divides x EXP n <=> q divides x) by MESON_TAC [DIVIDES_REXP; SQUAREFREE_DIVEXP];
|miz}));;

let SQUAREFREE,SQUAREFREE_ALT = ((Miz3_inline.theorem "@binding:Library/pocklington.ml:995:4:SQUAREFREE:0" {miz|!n.
    squarefree n =
    (~(n = 0) /\ (!m k. num_divides n (m EXP k) ==> num_divides n m)) [1]
proof
  !n.
      squarefree n =
      (~(n = 0) /\ (!m k. num_divides n (m EXP k) ==> num_divides n m)) /\
      squarefree n =
      (~(n = 0) /\ (!m. num_divides n (m EXP 2) ==> num_divides n m)) [2]
  proof
    let n be num;
    (squarefree n
    ==> ~(n = 0) /\ (!m k. num_divides n (m EXP k) ==> num_divides n m)) /\
    (~(n = 0) /\ (!m k. num_divides n (m EXP k) ==> num_divides n m)
    ==> ~(n = 0) /\ (!m. num_divides n (m EXP 2) ==> num_divides n m)) [3]
      by MESON_TAC [SQUAREFREE_DIVEXP; SQUAREFREE_0];
    (!m. num_divides n (m EXP 2) ==> num_divides n m)
    ==> ~(n = 0)
    ==> squarefree n [4]
    proof
      assume !m. num_divides n (m EXP 2) ==> num_divides n m [5];
      assume ~(n = 0) [6];
      !p. prime p ==> ~num_divides (p EXP 2) n [7]
      proof
        let p be num;
        num_divides (p EXP 2) n ==> prime p ==> F [8]
        proof
          assume num_divides (p EXP 2) n [9];
          assume prime p [10];
          !r.
              prime p
              ==> (!m.
                       num_divides (p EXP 2 * r) (m EXP 2)
                       ==> num_divides (p EXP 2 * r) m)
              ==> ~(p EXP 2 * r = 0)
              ==> F [11]
          proof
            let r be num;
            assume prime p [12];
            assume !m.
                       num_divides (p EXP 2 * r) (m EXP 2)
                       ==> num_divides (p EXP 2 * r) m [13];
            assume ~(p EXP 2 * r = 0) [14];
            prime p
            ==> ~(p = 0) /\ ~(r = 0)
            ==> (num_divides (p EXP 2 * r) ((p * r) EXP 2)
                 ==> num_divides (p EXP 2 * r) (p * r))
            ==> F [15]
            proof
              assume prime p [16];
              assume ~(p = 0) /\ ~(r = 0) [17];
              num_divides (p * r) (r * p * r) [18]
                by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC NUMBER_RULE),17,16;
              ~(p = 1) [19]
                by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [PRIME_1]),17,16;
              ~num_divides (p * r) (1 * r) [20]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [DIVIDES_RMUL2_EQ; DIVIDES_ONE]),17,16,19;
              ~num_divides (p * r) r [21] by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV)
  [ARITH_RULE (parse_term "r = 1 * r")]),17,16,20;
              num_divides (p * r) (r * p * r) /\ ~num_divides (p * r) r [22]
                by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),17,16,18,21;
            qed
              by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [EXP_2; GSYM MULT_ASSOC; DIVIDES_LMUL2_EQ; NOT_IMP]),17,16,22;
            (num_divides (p EXP 2 * r) ((p * r) EXP 2)
             ==> num_divides (p EXP 2 * r) (p * r))
            ==> F [23]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [MULT_EQ_0; EXP_EQ_0; ARITH_EQ; DE_MORGAN_THM])),14,12,15;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "p * r:num")))),14,13,12,23;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "r:num") SUBST_ALL_TAC)
     (GEN_REWRITE_RULE I [divides]))),6,5,10,9,11;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT STRIP_TAC),6,5,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SQUAREFREE_PRIME]),6,5,7;
    ~(n = 0) /\ (!m. num_divides n (m EXP 2) ==> num_divides n m)
    ==> squarefree n [24] by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),4;
    ((squarefree n
    ==> ~(n = 0) /\ (!m k. num_divides n (m EXP k) ==> num_divides n m)) /\
    (~(n = 0) /\ (!m k. num_divides n (m EXP k) ==> num_divides n m)
    ==> ~(n = 0) /\ (!m. num_divides n (m EXP 2) ==> num_divides n m))) /\
    (~(n = 0) /\ (!m. num_divides n (m EXP 2) ==> num_divides n m)
    ==> squarefree n) [25] by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),3,24;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "((p ==> q) /\\ (q ==> r)) /\\ (r ==> p) ==> (p <=> q) /\\ (p <=> r)"))),25;
  (!n.
       squarefree n =
       (~(n = 0) /\
        (!m k. num_divides n (m EXP k) ==> num_divides n m))) /\
  (!n.
       squarefree n =
       (~(n = 0) /\ (!m. num_divides n (m EXP 2) ==> num_divides n m))) [26]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!n. squarefree n <=> ~(n = 0) /\\ !m k. n divides m EXP k ==> n divides m) /\\\n   (!n. squarefree n <=> ~(n = 0) /\\ !m. n divides m EXP 2 ==> n divides m)") (ACCEPT_TAC o CONJUNCT1)),26;
|miz}),(Miz3_inline.theorem "@binding:Library/pocklington.ml:995:15:SQUAREFREE_ALT:0" {miz|!n.
    squarefree n =
    (~(n = 0) /\ (!m. num_divides n (m EXP 2) ==> num_divides n m)) [1]
proof
  !n.
      squarefree n =
      (~(n = 0) /\ (!m k. num_divides n (m EXP k) ==> num_divides n m)) /\
      squarefree n =
      (~(n = 0) /\ (!m. num_divides n (m EXP 2) ==> num_divides n m)) [2]
  proof
    let n be num;
    (squarefree n
    ==> ~(n = 0) /\ (!m k. num_divides n (m EXP k) ==> num_divides n m)) /\
    (~(n = 0) /\ (!m k. num_divides n (m EXP k) ==> num_divides n m)
    ==> ~(n = 0) /\ (!m. num_divides n (m EXP 2) ==> num_divides n m)) [3]
      by MESON_TAC [SQUAREFREE_DIVEXP; SQUAREFREE_0];
    (!m. num_divides n (m EXP 2) ==> num_divides n m)
    ==> ~(n = 0)
    ==> squarefree n [4]
    proof
      assume !m. num_divides n (m EXP 2) ==> num_divides n m [5];
      assume ~(n = 0) [6];
      !p. prime p ==> ~num_divides (p EXP 2) n [7]
      proof
        let p be num;
        num_divides (p EXP 2) n ==> prime p ==> F [8]
        proof
          assume num_divides (p EXP 2) n [9];
          assume prime p [10];
          !r.
              prime p
              ==> (!m.
                       num_divides (p EXP 2 * r) (m EXP 2)
                       ==> num_divides (p EXP 2 * r) m)
              ==> ~(p EXP 2 * r = 0)
              ==> F [11]
          proof
            let r be num;
            assume prime p [12];
            assume !m.
                       num_divides (p EXP 2 * r) (m EXP 2)
                       ==> num_divides (p EXP 2 * r) m [13];
            assume ~(p EXP 2 * r = 0) [14];
            prime p
            ==> ~(p = 0) /\ ~(r = 0)
            ==> (num_divides (p EXP 2 * r) ((p * r) EXP 2)
                 ==> num_divides (p EXP 2 * r) (p * r))
            ==> F [15]
            proof
              assume prime p [16];
              assume ~(p = 0) /\ ~(r = 0) [17];
              num_divides (p * r) (r * p * r) [18]
                by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC NUMBER_RULE),17,16;
              ~(p = 1) [19]
                by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [PRIME_1]),17,16;
              ~num_divides (p * r) (1 * r) [20]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [DIVIDES_RMUL2_EQ; DIVIDES_ONE]),17,16,19;
              ~num_divides (p * r) r [21] by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV)
  [ARITH_RULE (parse_term "r = 1 * r")]),17,16,20;
              num_divides (p * r) (r * p * r) /\ ~num_divides (p * r) r [22]
                by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),17,16,18,21;
            qed
              by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [EXP_2; GSYM MULT_ASSOC; DIVIDES_LMUL2_EQ; NOT_IMP]),17,16,22;
            (num_divides (p EXP 2 * r) ((p * r) EXP 2)
             ==> num_divides (p EXP 2 * r) (p * r))
            ==> F [23]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [MULT_EQ_0; EXP_EQ_0; ARITH_EQ; DE_MORGAN_THM])),14,12,15;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "p * r:num")))),14,13,12,23;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "r:num") SUBST_ALL_TAC)
     (GEN_REWRITE_RULE I [divides]))),6,5,10,9,11;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT STRIP_TAC),6,5,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SQUAREFREE_PRIME]),6,5,7;
    ~(n = 0) /\ (!m. num_divides n (m EXP 2) ==> num_divides n m)
    ==> squarefree n [24] by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),4;
    ((squarefree n
    ==> ~(n = 0) /\ (!m k. num_divides n (m EXP k) ==> num_divides n m)) /\
    (~(n = 0) /\ (!m k. num_divides n (m EXP k) ==> num_divides n m)
    ==> ~(n = 0) /\ (!m. num_divides n (m EXP 2) ==> num_divides n m))) /\
    (~(n = 0) /\ (!m. num_divides n (m EXP 2) ==> num_divides n m)
    ==> squarefree n) [25] by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),3,24;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "((p ==> q) /\\ (q ==> r)) /\\ (r ==> p) ==> (p <=> q) /\\ (p <=> r)"))),25;
  (!n.
       squarefree n =
       (~(n = 0) /\
        (!m k. num_divides n (m EXP k) ==> num_divides n m))) /\
  (!n.
       squarefree n =
       (~(n = 0) /\ (!m. num_divides n (m EXP 2) ==> num_divides n m))) [26]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!n. squarefree n <=> ~(n = 0) /\\ !m k. n divides m EXP k ==> n divides m) /\\\n   (!n. squarefree n <=> ~(n = 0) /\\ !m. n divides m EXP 2 ==> n divides m)") (ACCEPT_TAC o CONJUNCT2)),26;
|miz}));;

let SQUAREFREE_GCD = Miz3_inline.prove
 (`!m n. squarefree m \/ squarefree n ==> squarefree(gcd(m,n))`,
  ("@binding:Library/pocklington.ml:1012:4:SQUAREFREE_GCD:0", {miz|forall m n. squarefree m \/ squarefree n ==> squarefree (gcd (m,n)) by MESON_TAC [SQUAREFREE_DIVISOR; GCD];
|miz}));;

let SQUAREFREE_GCD_SQUARE = Miz3_inline.prove
 (`!n. squarefree n <=> !x. gcd(x EXP 2,n) divides x`,
  ("@binding:Library/pocklington.ml:1016:4:SQUAREFREE_GCD_SQUARE:0", {miz|!n. squarefree n = (!x. num_divides (num_gcd (x EXP 2,n)) x) [1]
proof
  let n be num;
  n = 0 ==> squarefree n = (!x. num_divides (num_gcd (x EXP 2,n)) x) [2]
  proof
    assume n = 0 [3];
    ~(2 MOD 2 EXP 2 = 0) [4] by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),3;
    num_divides (2 EXP 2) 2 ==> F [5]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [DIVIDES_MOD]),3,4;
    ~(!x. num_divides (x EXP 2) x) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "2")))),3,5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [SQUAREFREE_0; GCD_0]),3,6;
  ~(n = 0) ==> squarefree n = (!x. num_divides (num_gcd (x EXP 2,n)) x) [7]
  proof
    assume ~(n = 0) [8];
    !p.
    (\p. prime p ==> index p n <= 1) p =
    (\p.
    !x.
       ~(x = 0)
       ==> prime p
       ==> MIN (2 * index p x) (index p n) <= index p x)
    p [9]
    proof
      let p be num;
      prime p
      ==> (\p. prime p ==> index p n <= 1) p =
          (\p.
               !x.
                   ~(x = 0)
                   ==> prime p
                   ==> MIN (2 * index p x) (index p n) <= index p x)
          p [10]
      proof
        assume prime p [11];
        index p n <= 1
        ==> (!x.
                 ~(x = 0)
                 ==> MIN (2 * index p x) (index p n) <= index p x) [12]
          by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),8,11;
        MIN (2 * 1) (index p n) <= 1 ==> index p n <= 1 [13]
          by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),8,11;
        (~(p = 0) ==> MIN (2 * index p p) (index p n) <= index p p)
        ==> index p n <= 1 [14]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [INDEX_PRIME; PRIME_IMP_NZ]),8,11,13;
        (!x. ~(x = 0) ==> MIN (2 * index p x) (index p n) <= index p x)
        ==> index p n <= 1 [15]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "p:num")))),8,11,14;
        (index p n <= 1) =
        (!x. ~(x = 0) ==> MIN (2 * index p x) (index p n) <= index p x) [16]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (EQ_TAC),8,11,12,15;
      qed
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [])),8,11,16;
      ~prime p
      ==> (\p. prime p ==> index p n <= 1) p =
          (\p.
               !x.
                   ~(x = 0)
                   ==> prime p
                   ==> MIN (2 * index p x) (index p n) <= index p x)
          p [17]
      proof
        assume ~prime p [18];
      qed
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [])),8,18;
    qed
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "prime p"))),8,10,17;
    !x.
    (\p. prime p ==> index p n <= 1) x =
    (\p.
    !x.
       ~(x = 0)
       ==> prime p
       ==> MIN (2 * index p x) (index p n) <= index p x)
    x [19]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "p:num"))),8,9;
    (\p. prime p ==> index p n <= 1) =
    (\p.
    !x.
    ~(x = 0)
    ==> prime p
    ==> MIN (2 * index p x) (index p n) <= index p x) [20]
      by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC I [FUN_EQ_THM]),8,19;
    (!p. prime p ==> index p n <= 1) =
    (!p x. ~(x = 0) ==> prime p ==> MIN (2 * index p x) (index p n) <= index p x) [21]
      by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),8,20;
    (!p. prime p ==> index p n <= 1) =
    (!x p. ~(x = 0) ==> prime p ==> MIN (2 * index p x) (index p n) <= index p x) [22]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),8,21;
    (!p. prime p ==> index p n <= 1) =
    (!x.
    x = 0 \/
    ~(num_gcd (x EXP 2,n) = 0) /\
    (!p. prime p ==> index p (num_gcd (x EXP 2,n)) <= index p x)) [23] by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC
  [GCD_ZERO;
  INDEX_GCD;
  INDEX_EXP;
  EXP_EQ_0;
  RIGHT_IMP_FORALL_THM;
  TAUT (parse_term "p \\/ q <=> ~p ==> q")]),8,22;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [DIVIDES_INDEX; SQUAREFREE_PRIME_INDEX]),8,23;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),2,7;
|miz}));;

let SQUAREFREE_NPRODUCT = Miz3_inline.prove
 (`!s. FINITE s
       ==> (squarefree(nproduct s (\n. n)) <=>
            pairwise (\a b. coprime(a,b)) s /\ !n. n IN s ==> squarefree n)`,
  ("@binding:Library/pocklington.ml:1031:4:SQUAREFREE_NPRODUCT:0", {miz|!s. (FINITE s
==> (squarefree (nproduct s (\n. n)) <=>
     pairwise (\a b. coprime (a,b)) s /\
     (forall n. n IN s ==> squarefree n)))
proof
  forall x s.
      (squarefree (nproduct s (\n. n)) <=>
       pairwise (\a b. coprime (a,b)) s /\
       (forall n. n IN s ==> squarefree n)) /\
      ~(x IN s) /\
      FINITE s
      ==> (coprime (x,nproduct s (\n. n)) /\
           squarefree x /\
           squarefree (nproduct s (\n. n)) <=>
           ((forall y.
                 y IN s /\ ~(y = x) ==> coprime (x,y) /\ coprime (y,x)) /\
            pairwise (\a b. coprime (a,b)) s) /\
           squarefree x /\
           (forall n. n IN s ==> squarefree n)) [sufficient3] by (SIMP_TAC [pairwise; COPRIME_NPRODUCT_EQ] THEN MESON_TAC [COPRIME_SYM]);
  forall x s.
      (squarefree (nproduct s (\n. n)) <=>
       pairwise (\a b. coprime (a,b)) s /\
       (forall n. n IN s ==> squarefree n)) /\
      ~(x IN s) /\
      FINITE s
      ==> (squarefree (x * nproduct s (\n. n)) <=>
           pairwise (\a b. coprime (a,b)) (x INSERT s) /\
           (forall n. n IN x INSERT s ==> squarefree n)) [sufficient2] by REWRITE_TAC [PAIRWISE_INSERT; SQUAREFREE_MUL; FORALL_IN_INSERT], sufficient3;
  (squarefree (nproduct {} (\n. n)) <=>
   pairwise (\a b. coprime (a,b)) {} /\
   (forall n. n IN {} ==> squarefree n)) /\
  (forall x s.
       (squarefree (nproduct s (\n. n)) <=>
        pairwise (\a b. coprime (a,b)) s /\
        (forall n. n IN s ==> squarefree n)) /\
       ~(x IN s) /\
       FINITE s
       ==> (squarefree (nproduct (x INSERT s) (\n. n)) <=>
            pairwise (\a b. coprime (a,b)) (x INSERT s) /\
            (forall n. n IN x INSERT s ==> squarefree n))) [sufficient] by SIMP_TAC [NPRODUCT_CLAUSES; PAIRWISE_EMPTY; NOT_IN_EMPTY; SQUAREFREE_1], sufficient2;
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let SQUAREFREE_EXPAND = Miz3_inline.prove
 (`!n. squarefree n
       ==> nproduct {p | prime p /\ p divides n} (\p. p) = n`,
  ("@binding:Library/pocklington.ml:1040:4:SQUAREFREE_EXPAND:0", {miz|!n. (squarefree n ==> nproduct {p | prime p /\ p divides n} (\p. p) = n)
proof
  forall n.
      ~(n = 0) /\ (forall m. index m n <= 1)
      ==> nproduct {p | prime p /\ p divides n} (\p. p) = n [sufficient]
  proof
    let n be num;
    assume ~(n = 0) /\ (forall m. index m n <= 1) [hyp];
    ~(n = 0) [part] by MESON_TAC, hyp;
    forall m. index m n <= 1 [part2] by MESON_TAC, hyp;
    now [sufficient8]
      let p be num;
      thus prime p /\ p divides n ==> p = p EXP index p n
      proof
        assume prime p /\ p divides n [hyp2];
        prime p [part3] by MESON_TAC, hyp2;
        p divides n [part4] by MESON_TAC, hyp2;
        now [first]
          assume p = 1 [hyp3];
          thus p = p EXP index p n by (ASM_REWRITE_TAC [EXP_1] THEN ASM_MESON_TAC [PRIME_1]), part, part3, part4, hyp3;
        end;
        now [second]
          assume index p n = 1 [hyp4];
          thus p = p EXP index p n by ASM_REWRITE_TAC [EXP_1], hyp4;
        end;
        p = 1 \/ index p n = 1 ==> p = p EXP index p n [sufficient10] by STRIP_TAC, part, part3, part4, first, second;
        index p n <= 1 ==> p = p EXP index p n [sufficient9] by ASM_REWRITE_TAC
          [ARITH_RULE `n <= 1 <=> n = 0 \/ n = 1`; INDEX_EQ_0], part, part3, part4, sufficient10;
      qed by FIRST_X_ASSUM
        ((o) ((o) MP_TAC (SPEC `p:num`))
           (REWRITE_RULE [SQUAREFREE_INDEX])), part, part2, part3, part4, sufficient9;
    end;
    forall x. prime x /\ x divides n ==> x = x EXP index x n [sufficient7] by X_GEN_TAC `p:num`, part, part2, sufficient8;
    forall x.
        x IN {p | prime p /\ p divides n}
        ==> (\p. p) x = (\p. p EXP index p n) x [sufficient6] by REWRITE_TAC [IN_ELIM_THM], sufficient7;
    iterate (*) {p | prime p /\ p divides n} (\p. p) =
    iterate (*) {p | prime p /\ p divides n} (\p. p EXP index p n) [sufficient5] by MATCH_MP_TAC (MATCH_MP ITERATE_EQ MONOIDAL_MUL), sufficient6;
    nproduct {p | prime p /\ p divides n} (\p. p) =
    nproduct {p | prime p /\ p divides n} (\p. p EXP index p n) [sufficient4] by REWRITE_TAC [nproduct], sufficient5;
    nproduct {p | prime p /\ p divides n} (\p. p EXP index p n) = n
    ==> nproduct {p | prime p /\ p divides n} (\p. p) = n [sufficient3] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] EQ_TRANS), sufficient4;
    (~(n = 0)
     ==> nproduct {p | prime p /\ p divides n} (\p. p EXP index p n) = n)
    ==> nproduct {p | prime p /\ p divides n} (\p. p) = n [sufficient2] by ASM_REWRITE_TAC [], part, part2, sufficient3;
  qed by W
    ((o)
       ((o) ((o) MP_TAC (PART_MATCH ((o) rand rand) PRIME_FACTORIZATION)) rand)
       snd), part, part2, sufficient2;
qed by REWRITE_TAC [SQUAREFREE_INDEX], sufficient;
|miz}));;

let SQUAREFREE_EXPAND_EQ = Miz3_inline.prove
 (`!n. squarefree n <=>
       ~(n = 0) /\ nproduct {p | prime p /\ p divides n} (\p. p) = n`,
  ("@binding:Library/pocklington.ml:1053:4:SQUAREFREE_EXPAND_EQ:0", {miz|!n. (squarefree n <=>
~(n = 0) /\ nproduct {p | prime p /\ p divides n} (\p. p) = n) by then_
  (then_
     (then_
        (then_
           (then_
              (then_
                 (thenl_ (then_ GEN_TAC (ASM_CASES_TAC `n = 0`))
                    [ASM_MESON_TAC [SQUAREFREE_0]; ASM_REWRITE_TAC []])
                 EQ_TAC) (REWRITE_TAC [SQUAREFREE_EXPAND]))
           (DISCH_THEN ((o) SUBST1_TAC SYM)))
        (ASM_SIMP_TAC [SQUAREFREE_NPRODUCT; FINITE_SPECIAL_DIVISORS]))
     (SIMP_TAC [IN_ELIM_THM; PRIME_IMP_SQUAREFREE; pairwise]))
  (MESON_TAC [COPRIME_PRIME_PRIME]);
|miz}));;

let SQUAREFREE_DECOMPOSITION = Miz3_inline.prove
 (`!n. ?m r. squarefree m /\ m * r EXP 2 = n`,
  ("@binding:Library/pocklington.ml:1064:4:SQUAREFREE_DECOMPOSITION:0", {miz|forall n. exists m r. squarefree m /\ m * r EXP 2 = n
proof
  exists m r. squarefree m /\ m * r EXP 2 = 0 [branch]
  proof
    squarefree 1 /\ 1 * 0 EXP 2 = 0 [sufficient2] by (REWRITE_TAC [SQUAREFREE_1] THEN CONV_TAC NUM_REDUCE_CONV);
  qed by MAP_EVERY EXISTS_TAC [`1`; `0`], sufficient2;
  forall a b.
      1 < a /\
      1 < b /\
      coprime (a,b) /\
      (exists m r. squarefree m /\ m * r EXP 2 = a) /\
      (exists m r. squarefree m /\ m * r EXP 2 = b)
      ==> (exists m r. squarefree m /\ m * r EXP 2 = a * b) [branch2]
  proof
    now [sufficient4]
      let ma na mb nb a b be num;
      thus 1 < a
      ==> 1 < b
      ==> coprime (a,b)
      ==> squarefree ma
      ==> ma * na EXP 2 = a
      ==> squarefree mb
      ==> mb * nb EXP 2 = b
      ==> (exists m r. squarefree m /\ m * r EXP 2 = a * b)
      proof
        assume 1 < a [hyp];
        assume 1 < b [hyp2];
        assume coprime (a,b) [hyp3];
        assume squarefree ma [hyp4];
        assume ma * na EXP 2 = a [hyp5];
        assume squarefree mb [hyp6];
        assume mb * nb EXP 2 = b [hyp7];
        (coprime (ma,mb) /\ coprime (ma,nb EXP 2)) /\
        coprime (na EXP 2,mb) /\
        coprime (na EXP 2,nb EXP 2)
        ==> (exists m r.
                 squarefree m /\ m * r EXP 2 = (ma * na EXP 2) * mb * nb EXP 2) [sufficient7]
        proof
          assume (coprime (ma,mb) /\ coprime (ma,nb EXP 2)) /\
          coprime (na EXP 2,mb) /\
          coprime (na EXP 2,nb EXP 2) [hyp8];
          squarefree (ma * mb) /\
          (ma * mb) * (na * nb) EXP 2 = (ma * na EXP 2) * mb * nb EXP 2 [sufficient8] by (ASM_REWRITE_TAC [SQUAREFREE_MUL] THEN ARITH_TAC), hyp, hyp2, hyp4, hyp6, hyp8;
        qed by MAP_EVERY EXISTS_TAC [`ma * mb:num`; `na * nb:num`], hyp, hyp2, hyp4, hyp6, hyp8, sufficient8;
        coprime (ma * na EXP 2,mb * nb EXP 2)
        ==> (exists m r.
                 squarefree m /\ m * r EXP 2 = (ma * na EXP 2) * mb * nb EXP 2) [sufficient6] by REWRITE_TAC [COPRIME_LMUL; COPRIME_RMUL], sufficient7;
        coprime (a,b) ==> (exists m r. squarefree m /\ m * r EXP 2 = a * b) [sufficient5] by REPEAT (FIRST_X_ASSUM ((o) SUBST1_TAC SYM)), hyp, hyp2, hyp4, hyp5, hyp6, hyp7, sufficient6;
      qed by MATCH_MP_TAC, sufficient5, hyp3;
    end;
    forall a b m r m' r'.
        1 < a
        ==> 1 < b
        ==> coprime (a,b)
        ==> squarefree m
        ==> m * r EXP 2 = a
        ==> squarefree m'
        ==> m' * r' EXP 2 = b
        ==> (exists m r. squarefree m /\ m * r EXP 2 = a * b) [sufficient3] by MAP_EVERY X_GEN_TAC
      [`a:num`;
      `b:num`;
      `ma:num`;
      `na:num`;
      `mb:num`;
      `nb:num`], sufficient4;
  qed by REWRITE_TAC [IMP_CONJ; RIGHT_IMP_FORALL_THM; LEFT_IMP_EXISTS_THM], sufficient3;
  forall p k.
      prime p ==> (exists m r. squarefree m /\ m * r EXP 2 = p EXP k) [branch3]
  proof
    let p k be num;
    assume prime p [hyp9];
    (p = 1 \/ k MOD 2 = 0 \/ k MOD 2 = 1) /\
    p EXP (k MOD 2) * p EXP (k DIV 2) EXP 2 = p EXP k [sufficient10]
    proof
      thus p = 1 \/ k MOD 2 = 0 \/ k MOD 2 = 1 by ARITH_TAC, hyp9;
      thus p EXP (k MOD 2) * p EXP (k DIV 2) EXP 2 = p EXP k
      proof
        p EXP (k MOD 2 + k DIV 2 * 2) = p EXP k [sufficient11] by (AP_TERM_TAC THEN ARITH_TAC), hyp9;
      qed by REWRITE_TAC [EXP_EXP; GSYM EXP_ADD], sufficient11;
    end;
    squarefree (p EXP (k MOD 2)) /\
    p EXP (k MOD 2) * p EXP (k DIV 2) EXP 2 = p EXP k [sufficient9] by ASM_SIMP_TAC [SQUAREFREE_EXP; PRIME_IMP_SQUAREFREE], hyp9, sufficient10;
  qed by MAP_EVERY EXISTS_TAC
    [`p EXP (k MOD 2)`; `p EXP (k DIV 2)`], hyp9, sufficient9;
  (exists m r. squarefree m /\ m * r EXP 2 = 0) /\
  (forall a b.
       1 < a /\
       1 < b /\
       coprime (a,b) /\
       (exists m r. squarefree m /\ m * r EXP 2 = a) /\
       (exists m r. squarefree m /\ m * r EXP 2 = b)
       ==> (exists m r. squarefree m /\ m * r EXP 2 = a * b)) /\
  (forall p k.
       prime p ==> (exists m r. squarefree m /\ m * r EXP 2 = p EXP k)) [sufficient] by REPEAT CONJ_TAC, branch, branch2, branch3;
qed by MATCH_MP_TAC INDUCT_COPRIME_ALT, sufficient;
|miz}));;

let CONG_MOD_SQUAREFREE = Miz3_inline.prove
 (`!n a b. squarefree n /\
           (!p. prime p /\ p divides n ==> (a == b) (mod p))
           ==> (a == b) (mod n)`,
  ("@binding:Library/pocklington.ml:1083:4:CONG_MOD_SQUAREFREE:0", {miz|forall n a b.
    squarefree n /\
    (forall p. prime p /\ p divides n ==> (a == b) (mod p))
    ==> (a == b) (mod n) by then_
  (then_
     (then_
        (then_
           (then_
              (then_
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
                                               (then_
                                                  (REPLICATE_TAC 2
                                                     (then_
                                                        (GEN_REWRITE_TAC I
                                                           [SWAP_FORALL_THM])
                                                        GEN_TAC))
                                                  (MATCH_MP_TAC
                                                     COMPLETE_FACTOR_INDUCT))
                                               (REWRITE_TAC
                                                  [CONG_MOD_1; SQUAREFREE_0]))
                                            CONJ_TAC)
                                         [MESON_TAC [DIVIDES_PRIME_PRIME];
                                         ALL_TAC])
                                      (MAP_EVERY X_GEN_TAC
                                         [`m:num`;
                                         `n:num`]))
                                   (ASM_CASES_TAC `squarefree m`))
                                (ASM_REWRITE_TAC [SQUAREFREE_MUL]))
                             (ASM_CASES_TAC `squarefree n`))
                          (ASM_REWRITE_TAC []))
                       (SIMP_TAC
                          [NUMBER_RULE
                             `coprime(m:num,n)
    ==> ((a == b) (mod (m * n)) <=>
         (a == b) (mod m) /\ (a == b) (mod n))`]))
                    STRIP_TAC) DISCH_TAC) CONJ_TAC)
           (FIRST_X_ASSUM MATCH_MP_TAC)) (REPEAT STRIP_TAC))
     (FIRST_X_ASSUM ((o) MATCH_MP_TAC CONJUNCT2)))
  (ASM_MESON_TAC [DIVIDES_LMUL; DIVIDES_RMUL]);
|miz}));;

let CONG_MOD_SQUAREFREE_EQ = Miz3_inline.prove
 (`!n a b. squarefree n
           ==> ((a == b) (mod n) <=>
               !p. prime p /\ p divides n ==> (a == b) (mod p))`,
  ("@binding:Library/pocklington.ml:1102:4:CONG_MOD_SQUAREFREE_EQ:0", {miz|forall n a b.
    squarefree n
    ==> ((a == b) (mod n) <=>
         (forall p. prime p /\ p divides n ==> (a == b) (mod p)))
proof
  let n a b be num;
  assume squarefree n [hyp];
  (a == b) (mod n)
  ==> (forall p. prime p /\ p divides n ==> (a == b) (mod p)) [forward] by CONV_TAC NUMBER_RULE, hyp;
  (forall p. prime p /\ p divides n ==> (a == b) (mod p))
  ==> (a == b) (mod n) [backward] by ASM_MESON_TAC [CONG_MOD_SQUAREFREE], hyp;
qed by EQ_TAC, forward, backward;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Euler totient function.                                                   *)
(* ------------------------------------------------------------------------- *)

let phi = new_definition
  `phi(n) = CARD { m | 0 < m /\ m <= n /\ coprime(m,n) }`;;

let PHI_ALT = Miz3_inline.prove
 (`phi(n) = CARD { m | coprime(m,n) /\ m < n}`,
  ("@binding:Library/pocklington.ml:1116:4:PHI_ALT:0", {miz|parameter n be num;
phi n = CARD {m | coprime (m,n) /\ m < n} by thenl_
  (then_
     (then_
        (then_
           (then_
              (then_
                 (thenl_
                    (then_
                       (thenl_
                          (then_ (REWRITE_TAC [phi])
                             (ASM_CASES_TAC `n = 0`))
                          [then_
                             (then_ AP_TERM_TAC
                                (ASM_REWRITE_TAC [EXTENSION; IN_ELIM_THM]))
                             (MESON_TAC [LT; NOT_LT]);
                          ALL_TAC]) (ASM_CASES_TAC `n = 1`))
                    [then_
                       (then_
                          (then_
                             (then_
                                (thenl_
                                   (SUBGOAL_THEN
                                      `({m | 0 < m /\ m <= n /\ coprime (m,n)} = {1}) /\
      ({m | coprime (m,n) /\ m < n} = {0})`
                                      (CONJUNCTS_THEN SUBST1_TAC))
                                   [ALL_TAC;
                                   SIMP_TAC
                                     [CARD_CLAUSES;
                                     FINITE_RULES;
                                     NOT_IN_EMPTY]])
                                (ASM_REWRITE_TAC
                                   [EXTENSION; IN_ELIM_THM; IN_SING]))
                             (REWRITE_TAC [COPRIME_1])) (REPEAT STRIP_TAC))
                       ARITH_TAC;
                    ALL_TAC]) AP_TERM_TAC)
              (ASM_REWRITE_TAC [EXTENSION; IN_ELIM_THM]))
           (X_GEN_TAC `m:num`))
        (ASM_CASES_TAC `m = 0`)) (ASM_REWRITE_TAC [LT]))
  [ASM_MESON_TAC [COPRIME_0; COPRIME_SYM];
  ASM_MESON_TAC [LE_LT; COPRIME_REFL; LT_NZ]];
|miz}));;

let PHI_FINITE_LEMMA = Miz3_inline.prove
 (`!n. FINITE {m | coprime(m,n) /\ m < n}`,
  ("@binding:Library/pocklington.ml:1139:4:PHI_FINITE_LEMMA:0", {miz|forall n. FINITE {m | coprime (m,n) /\ m < n}
proof
  let n be num;
  exists t. FINITE t /\ {m | coprime (m,n) /\ m < n} SUBSET t [sufficient]
  proof
    take 0..n;
  qed by (REWRITE_TAC [FINITE_NUMSEG; SUBSET; IN_NUMSEG; IN_ELIM_THM] THEN ARITH_TAC);
qed by MATCH_MP_TAC FINITE_SUBSET, sufficient;
|miz}));;

let PHI_ANOTHER = Miz3_inline.prove
 (`!n. ~(n = 1) ==> (phi(n) = CARD {m | 0 < m /\ m < n /\ coprime(m,n)})`,
  ("@binding:Library/pocklington.ml:1144:4:PHI_ANOTHER:0", {miz|!n. (~(n = 1) ==> phi n = CARD {m | 0 < m /\ m < n /\ coprime (m,n)})
proof
  let n be num;
  assume ~(n = 1) [hyp];
  {m | 0 < m /\ m <= n /\ coprime (m,n)} =
  {m | 0 < m /\ m < n /\ coprime (m,n)} [sufficient2] by (REWRITE_TAC [EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC [LE_LT; COPRIME_REFL; COPRIME_1; LT_NZ]), hyp;
  CARD {m | 0 < m /\ m <= n /\ coprime (m,n)} =
  CARD {m | 0 < m /\ m < n /\ coprime (m,n)} [sufficient] by AP_TERM_TAC, sufficient2;
qed by REWRITE_TAC [phi], sufficient;
|miz}));;

let PHI_LIMIT = Miz3_inline.prove
 (`!n. phi(n) <= n`,
  ("@binding:Library/pocklington.ml:1150:4:PHI_LIMIT:0", {miz|forall n. phi n <= n
proof
  let n be num;
  {m | coprime (m,n) /\ m < n} SUBSET {m | m < n} /\ FINITE {m | m < n} [sufficient3] by (ASM_REWRITE_TAC [FINITE_NUMSEG_LT] THEN SIMP_TAC [SUBSET; IN_ELIM_THM]);
  CARD {m | coprime (m,n) /\ m < n} <= CARD {m | m < n} [sufficient2] by MATCH_MP_TAC CARD_SUBSET, sufficient3;
  CARD {m | coprime (m,n) /\ m < n} <= n [sufficient] by GEN_REWRITE_TAC RAND_CONV [GSYM CARD_NUMSEG_LT], sufficient2;
qed by REWRITE_TAC [PHI_ALT], sufficient;
|miz}));;

let PHI_LIMIT_STRONG = Miz3_inline.prove
 (`!n. ~(n = 1) ==> phi(n) <= n - 1`,
  ("@binding:Library/pocklington.ml:1157:4:PHI_LIMIT_STRONG:0", {miz|forall n. ~(n = 1) ==> phi n <= n - 1
proof
  let n be num;
  assume ~(n = 1) [hyp];
  now [sufficient3]
    assume FINITE {m | 0 < m /\ m < n} [hyp2];
    thus CARD {m | 0 < m /\ m < n /\ coprime (m,n)} <= CARD {m | 0 < m /\ m < n}
    proof
      {m | 0 < m /\ m < n /\ coprime (m,n)} SUBSET {m | 0 < m /\ m < n} /\
      FINITE {m | 0 < m /\ m < n} [sufficient4] by (ASM_REWRITE_TAC [] THEN SIMP_TAC [SUBSET; IN_ELIM_THM]), hyp, hyp2;
    qed by MATCH_MP_TAC CARD_SUBSET, sufficient4;
  end;
  FINITE {m | 0 < m /\ m < n} /\ CARD {m | 0 < m /\ m < n} = n - 1
  ==> CARD {m | 0 < m /\ m < n /\ coprime (m,n)} <= n - 1 [sufficient2] by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ((o) SUBST1_TAC SYM)), hyp, sufficient3;
  {m | 0 < m /\ m < n} HAS_SIZE n - 1 ==> phi n <= n - 1 [sufficient] by ASM_SIMP_TAC [PHI_ANOTHER; HAS_SIZE], hyp, sufficient2;
qed by MP_TAC (SPEC `n:num` FINITE_NUMBER_SEGMENT), hyp, sufficient;
|miz}));;

let PHI_0 = Miz3_inline.prove
 (`phi 0 = 0`,
  ("@binding:Library/pocklington.ml:1166:4:PHI_0:0", {miz|phi 0 = 0
proof
  phi 0 <= 0 ==> phi 0 = 0 [sufficient] by ARITH_TAC;
qed by MP_TAC (SPEC `0` PHI_LIMIT), sufficient;
|miz}));;

let PHI_1 = Miz3_inline.prove
 (`phi 1 = 1`,
  ("@binding:Library/pocklington.ml:1170:4:PHI_1:0", {miz|phi 1 = 1 by REWRITE_TAC [PHI_ALT; COPRIME_1; CARD_NUMSEG_LT];
|miz}));;

let PHI_LOWERBOUND_1_STRONG = Miz3_inline.prove
 (`!n. 1 <= n ==> 1 <= phi(n)`,
  ("@binding:Library/pocklington.ml:1174:4:PHI_LOWERBOUND_1_STRONG:0", {miz|forall n. 1 <= n ==> 1 <= phi n
proof
  let n be num;
  assume 1 <= n [hyp];
  1 = CARD {1} [first] by SIMP_TAC [CARD_CLAUSES; NOT_IN_EMPTY; FINITE_RULES; ARITH];
  CARD {1} <= phi n [second]
  proof
    {1} SUBSET {m | 0 < m /\ m <= n /\ coprime (m,n)} /\
    FINITE {m | 0 < m /\ m <= n /\ coprime (m,n)} [sufficient2]
    proof
      thus {1} SUBSET {m | 0 < m /\ m <= n /\ coprime (m,n)}
      proof
        forall x. x = 1 ==> 0 < 1 /\ 1 <= n [sufficient5]
        proof
          let x be num;
          1 <= n ==> x = 1 ==> 0 < 1 /\ 1 <= n [sufficient6] by ARITH_TAC;
        qed by MATCH_MP_TAC, sufficient6, hyp;
        forall x. x = 1 ==> 0 < 1 /\ 1 <= n /\ coprime (1,n) [sufficient4] by REWRITE_TAC [ONCE_REWRITE_RULE [COPRIME_SYM] COPRIME_1], sufficient5;
      qed by SIMP_TAC [SUBSET; IN_INSERT; NOT_IN_EMPTY; IN_ELIM_THM], hyp, sufficient4;
      thus FINITE {m | 0 < m /\ m <= n /\ coprime (m,n)}
      proof
        exists t. FINITE t /\ {m | 0 < m /\ m <= n /\ coprime (m,n)} SUBSET t [sufficient3]
        proof
          take {b | b <= n};
        qed by (REWRITE_TAC [CARD_NUMSEG_LE; FINITE_NUMSEG_LE] THEN SIMP_TAC [SUBSET; IN_ELIM_THM]), hyp;
      qed by MATCH_MP_TAC FINITE_SUBSET, sufficient3;
    end;
    CARD {1} <= CARD {m | 0 < m /\ m <= n /\ coprime (m,n)} [sufficient] by MATCH_MP_TAC CARD_SUBSET, sufficient2;
  qed by REWRITE_TAC [phi], sufficient;
qed by SUBGOAL_THEN `1 = CARD {1}` SUBST1_TAC, hyp, first, second;
|miz}));;

let PHI_LOWERBOUND_1 = Miz3_inline.prove
 (`!n. 2 <= n ==> 1 <= phi(n)`,
  ("@binding:Library/pocklington.ml:1187:4:PHI_LOWERBOUND_1:0", {miz|forall n. 2 <= n ==> 1 <= phi n by MESON_TAC
  [PHI_LOWERBOUND_1_STRONG; LE_TRANS; ARITH_RULE `1 <= 2`];
|miz}));;

let PHI_LOWERBOUND_2 = Miz3_inline.prove
 (`!n. 3 <= n ==> 2 <= phi(n)`,
  ("@binding:Library/pocklington.ml:1191:4:PHI_LOWERBOUND_2:0", {miz|forall n. 3 <= n ==> 2 <= phi n
proof
  let n be num;
  assume 3 <= n [hyp];
  2 = CARD {1, n - 1} [first]
  proof
    2 = (if 1 = n - 1 then 1 else 2) [sufficient] by ASM_SIMP_TAC [ARITH_RULE (parse_term "3 <= n ==> ~(1 = n - 1)")], hyp;
  qed by SIMP_TAC [CARD_CLAUSES; IN_INSERT; NOT_IN_EMPTY; FINITE_RULES; ARITH], hyp, sufficient;
  CARD {1, n - 1} <= phi n [second]
  proof
    {1, n - 1} SUBSET {m | 0 < m /\ m <= n /\ coprime (m,n)} /\
    FINITE {m | 0 < m /\ m <= n /\ coprime (m,n)} [sufficient3]
    proof
      thus {1, n - 1} SUBSET {m | 0 < m /\ m <= n /\ coprime (m,n)}
      proof
        forall x. x = 1 \/ x = n - 1 ==> 0 < x /\ x <= n /\ coprime (x,n) [sufficient5]
        proof
          let x be num;
          now [first2]
            assume x = 1 [hyp2];
            thus 0 < x /\ x <= n /\ coprime (x,n) by (ASM_REWRITE_TAC [COPRIME_1] THEN ASM_SIMP_TAC
              [ARITH;
              ARITH_RULE (parse_term "3 <= n ==> 0 < n - 1 /\\ n - 1 <= n /\\ 1 <= n")]), hyp, hyp2;
          end;
          now [second2]
            assume x = n - 1 [hyp3];
            thus 0 < x /\ x <= n /\ coprime (x,n)
            proof
              forall d. d divides n - 1 /\ d divides n ==> d = 1 [sufficient8]
              proof
                let d be num;
                assume d divides n - 1 /\ d divides n [hyp4];
                1 = n - (n - 1) [first3]
                proof
                  3 <= n ==> 1 = n - (n - 1) [sufficient13] by ARITH_TAC, hyp3, hyp4;
                qed by MATCH_MP_TAC, sufficient13, hyp;
                d divides n - (n - 1) [second3] by ASM_SIMP_TAC [DIVIDES_SUB], hyp4;
                d divides 1 [sufficient12] by SUBGOAL_THEN (parse_term "1 = n - (n - 1)") SUBST1_TAC, hyp, hyp3, hyp4, first3, second3;
                d divides n /\ d divides 1 [sufficient11] by ASM_REWRITE_TAC [], hyp, hyp3, hyp4, sufficient12;
                (forall d. d divides n /\ d divides 1 ==> d = 1) ==> d = 1 [sufficient10] by DISCH_THEN MATCH_MP_TAC, hyp, hyp3, hyp4, sufficient11;
                coprime (n,1) ==> d = 1 [sufficient9] by REWRITE_TAC [coprime], sufficient10;
              qed by MP_TAC (SPEC (parse_term "n:num") (CONJUNCT1 COPRIME_1)), hyp, hyp3, hyp4, sufficient9;
              coprime (n - 1,n) [sufficient7] by REWRITE_TAC [coprime], sufficient8;
              0 < n - 1 /\ n - 1 <= n /\ coprime (n - 1,n) [sufficient6] by ASM_SIMP_TAC
                [ARITH;
                ARITH_RULE (parse_term "3 <= n ==> 0 < n - 1 /\\ n - 1 <= n /\\ 1 <= n")], hyp, hyp3, sufficient7;
            qed by ASM_REWRITE_TAC [COPRIME_1], hyp, hyp3, sufficient6;
          end;
        qed by STRIP_TAC, hyp, first2, second2;
      qed by SIMP_TAC [SUBSET; IN_INSERT; NOT_IN_EMPTY; IN_ELIM_THM], hyp, sufficient5;
      thus FINITE {m | 0 < m /\ m <= n /\ coprime (m,n)}
      proof
        exists t. FINITE t /\ {m | 0 < m /\ m <= n /\ coprime (m,n)} SUBSET t [sufficient4]
        proof
          take {b | b <= n};
        qed by (REWRITE_TAC [CARD_NUMSEG_LE; FINITE_NUMSEG_LE] THEN SIMP_TAC [SUBSET; IN_ELIM_THM]), hyp;
      qed by MATCH_MP_TAC FINITE_SUBSET, sufficient4;
    end;
    CARD {1, n - 1} <= CARD {m | 0 < m /\ m <= n /\ coprime (m,n)} [sufficient2] by MATCH_MP_TAC CARD_SUBSET, sufficient3;
  qed by REWRITE_TAC [phi], sufficient2;
qed by SUBGOAL_THEN (parse_term "2 = CARD {1,(n-1)}") SUBST1_TAC, hyp, first, second;
|miz}));;

let PHI_EQ_0 = Miz3_inline.prove
 (`!n. phi n = 0 <=> n = 0`,
  ("@binding:Library/pocklington.ml:1212:4:PHI_EQ_0:0", {miz|forall n. phi n = 0 <=> n = 0
proof
  let n be num;
  phi n = 0 ==> n = 0 [forward] by (MP_TAC (SPEC `n:num` PHI_LOWERBOUND_1_STRONG) THEN ARITH_TAC);
  n = 0 ==> phi n = 0 [backward] by SIMP_TAC [PHI_0];
qed by EQ_TAC, forward, backward;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Value on primes and prime powers.                                         *)
(* ------------------------------------------------------------------------- *)

let PHI_PRIME_EQ = Miz3_inline.prove
 (`!n. (phi n = n - 1) /\ ~(n = 0) /\ ~(n = 1) <=> prime n`,
  ("@binding:Library/pocklington.ml:1221:4:PHI_PRIME_EQ:0", {miz|forall n. phi n = n - 1 /\ ~(n = 0) /\ ~(n = 1) <=> prime n by then_
  (then_
     (then_
        (then_
           (then_
              (then_
                 (thenl_
                    (then_
                       (then_
                          (then_
                             (then_
                                (then_
                                   (then_
                                      (then_
                                         (then_
                                            (then_
                                               (then_
                                                  (then_ GEN_TAC
                                                     (REWRITE_TAC [PRIME]))
                                                  (ASM_CASES_TAC
                                                     `n = 0`))
                                               (ASM_REWRITE_TAC []))
                                            (ASM_CASES_TAC
                                               `n = 1`))
                                         (ASM_REWRITE_TAC [PHI_1; ARITH]))
                                      (MP_TAC
                                         (SPEC `n:num`
                                            FINITE_NUMBER_SEGMENT)))
                                   (ASM_SIMP_TAC [PHI_ANOTHER; HAS_SIZE]))
                                (DISCH_THEN
                                   (CONJUNCTS_THEN2 ASSUME_TAC
                                      ((o) SUBST1_TAC SYM))))
                             (MATCH_MP_TAC EQ_TRANS))
                          (EXISTS_TAC
                             `{m | 0 < m /\ m < n /\ coprime (m,n)} = {m | 0 < m /\ m < n}`))
                       CONJ_TAC)
                    [ALL_TAC;
                    then_
                      (then_
                         (then_
                            (then_ (REWRITE_TAC [EXTENSION; IN_ELIM_THM])
                               AP_TERM_TAC) ABS_TAC)
                         (REWRITE_TAC [COPRIME_SYM])) (CONV_TAC TAUT)])
                 EQ_TAC) (SIMP_TAC [])) DISCH_TAC)
        (MATCH_MP_TAC CARD_SUBSET_EQ)) (ASM_REWRITE_TAC []))
  (SIMP_TAC [SUBSET; IN_ELIM_THM]);
|miz}));;

let PHI_PRIME = Miz3_inline.prove
 (`!p. prime p ==> phi p = p - 1`,
  ("@binding:Library/pocklington.ml:1240:4:PHI_PRIME:0", {miz|forall p. prime p ==> phi p = p - 1 by MESON_TAC [PHI_PRIME_EQ];
|miz}));;

let PHI_PRIMEPOW_SUC = Miz3_inline.prove
 (`!p k. prime(p) ==> phi(p EXP (k + 1)) = p EXP (k + 1) - p EXP k`,
  ("@binding:Library/pocklington.ml:1244:4:PHI_PRIMEPOW_SUC:0", {miz|!p k. prime p ==> phi (p EXP (k + 1)) = p EXP (k + 1) - p EXP k [1]
proof
  let p k be num;
  assume prime p [2];
  !x.
      num_divides p x /\ x < p * p EXP k
      ==> x IN IMAGE (\x. p * x) {m | m < p EXP k} [3]
  proof
    let x be num;
    x < p * p EXP k
    ==> (?x'. x = p * x')
    ==> x IN IMAGE (\x. p * x) {m | m < p EXP k} [4]
    proof
      assume x < p * p EXP k [5];
      !n.
          p * n < p * p EXP k
          ==> p * n IN IMAGE (\x. p * x) {m | m < p EXP k} [6]
      proof
        let n be num;
        assume p * n < p * p EXP k [7];
        p * n < p * p EXP k ==> p * n = p * n /\ n < p EXP k [8]
          by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [LT_MULT_LCANCEL; PRIME_IMP_NZ]),2;
        p * n = p * n /\ n < p EXP k [9]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "p * n < p * p EXP k")),2,7,8;
        ?x. p * n = p * x /\ x < p EXP k [10]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "n:num")),2,7,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IN_IMAGE; IN_ELIM_THM]),2,7,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "n:num") SUBST_ALL_TAC)),2,5,6;
    (?x'. x = p * x') /\ x < p * p EXP k
    ==> x IN IMAGE (\x. p * x) {m | m < p EXP k} [11]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)),2,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [divides]),2,11;
  !x. x < p EXP k ==> num_divides p (p * x) [12]
    by MIZ3_HOL_CONTEXT [""] (NUMBER_TAC),2;
  (!x.
       num_divides p x /\ x < p * p EXP k
       ==> x IN IMAGE (\x. p * x) {m | m < p EXP k}) /\
  (!x. x < p EXP k ==> num_divides p (p * x)) [13]
    by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),2,3,12;
  (!x.
       x IN {m | num_divides p m /\ m < p EXP (k + 1)}
       ==> x IN IMAGE (\x. p * x) {m | m < p EXP k}) /\
  (!x.
       x IN {m | m < p EXP k}
       ==> p * x IN {m | num_divides p m /\ m < p EXP (k + 1)}) [14]
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [IN_ELIM_THM; GSYM ADD1; EXP; LT_MULT_LCANCEL; PRIME_IMP_NZ]),2,13;
  {m | num_divides p m /\ m < p EXP (k + 1)} =
  IMAGE (\x. p * x) {m | m < p EXP k} [15] by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [EXTENSION;
  TAUT (parse_term "(a <=> b) <=> (a ==> b) /\\ (b ==> a)");
  FORALL_AND_THM;
  FORALL_IN_IMAGE]),2,14;
  CARD {m | num_divides p m /\ m < p EXP (k + 1)} = p EXP k [16] by MIZ3_HOL_BRANCHES [""] 1 (SUBGOAL_THEN
  (parse_term
     "{m | p divides m /\\ m < p EXP (k + 1)} =\n                IMAGE (\\x. p * x) {m | m < p EXP k}")
  (fun th ->
     ASM_SIMP_TAC
       [th;
       CARD_IMAGE_INJ;
       EQ_MULT_LCANCEL;
       PRIME_IMP_NZ;
       FINITE_NUMSEG_LT;
       CARD_NUMSEG_LT])),2,15;
  p EXP (k + 1) - CARD {m | num_divides p m /\ m < p EXP (k + 1)} =
  p EXP (k + 1) - p EXP k [17]
    by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),2,16;
  CARD {m | m < p EXP (k + 1)} -
  CARD {m | num_divides p m /\ m < p EXP (k + 1)} =
  p EXP (k + 1) - p EXP k [18]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [CARD_NUMSEG_LT]),2,17;
  CARD
  ({m | m < p EXP (k + 1)} DIFF
   {m | num_divides p m /\ m < p EXP (k + 1)}) =
  p EXP (k + 1) - p EXP k [19]
    by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM; CARD_DIFF]),2,18;
  CARD {m | ~num_divides p m /\ m < p EXP (k + 1)} =
  p EXP (k + 1) - p EXP k [20]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [SET_RULE
     (parse_term "{n | ~(P n) /\\ Q n} = {n | Q n} DIFF {n | P n /\\ Q n}")]),2,19;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [PHI_ALT; COPRIME_PRIMEPOW; ADD_EQ_0; ARITH]),2,20;
|miz}));;

let PHI_PRIMEPOW = Miz3_inline.prove
 (`!p k. prime p
         ==> phi(p EXP k) = if k = 0 then 1 else p EXP k - p EXP (k - 1)`,
  ("@binding:Library/pocklington.ml:1267:4:PHI_PRIMEPOW:0", {miz|!p k. (prime p
==> phi (p EXP k) = (if k = 0 then 1 else p EXP k - p EXP (k - 1)))
proof
  forall p.
      prime p
      ==> (forall k.
               phi (p EXP k) =
               (if k = 0 then 1 else p EXP k - p EXP (k - 1))) [sufficient]
  proof
    let p be num;
    assume prime p [hyp];
    phi (p EXP 0) = (if 0 = 0 then 1 else p EXP 0 - p EXP (0 - 1)) [base] by REWRITE_TAC [NOT_SUC; CONJUNCT1 EXP; PHI_1];
    now [step]
      let k be num;
      assume phi (p EXP k) = (if k = 0 then 1 else p EXP k - p EXP (k - 1)) [hyp2];
      thus phi (p EXP SUC k) =
      (if SUC k = 0 then 1 else p EXP SUC k - p EXP (SUC k - 1)) by (REWRITE_TAC [NOT_SUC; CONJUNCT1 EXP; PHI_1] THEN ASM_SIMP_TAC [ADD1; PHI_PRIMEPOW_SUC; ADD_SUB]), hyp, hyp2;
    end;
  qed by INDUCT_TAC, base, step;
qed by REWRITE_TAC [RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let PHI_PRIMEPOW_ALT = Miz3_inline.prove
 (`!p k. prime p
         ==> phi(p EXP k) = if k = 0 then 1 else p EXP (k - 1) * (p - 1)`,
  ("@binding:Library/pocklington.ml:1274:4:PHI_PRIMEPOW_ALT:0", {miz|!p k. (prime p
==> phi (p EXP k) = (if k = 0 then 1 else p EXP (k - 1) * (p - 1))) by then_
  (then_
     (then_
        (then_
           (then_ (then_ (REPEAT STRIP_TAC) COND_CASES_TAC)
              (ASM_SIMP_TAC [PHI_PRIMEPOW])) (ONCE_REWRITE_TAC [MULT_SYM]))
        (REWRITE_TAC [RIGHT_SUB_DISTRIB]))
     (REWRITE_TAC [MULT_CLAUSES; GSYM (CONJUNCT2 EXP)]))
  (ASM_SIMP_TAC [ARITH_RULE `~(k = 0) ==> SUC(k - 1) = k`]);
|miz}));;

let PHI_2 = Miz3_inline.prove
 (`phi 2 = 1`,
  ("@binding:Library/pocklington.ml:1282:4:PHI_2:0", {miz|phi 2 = 1 by (SIMP_TAC [PHI_PRIME; PRIME_2] THEN CONV_TAC NUM_REDUCE_CONV);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Multiplicativity property.                                                *)
(* ------------------------------------------------------------------------- *)

let PHI_MULTIPLICATIVE = Miz3_inline.prove
 (`!a b. coprime(a,b) ==> phi(a * b) = phi(a) * phi(b)`,
  ("@binding:Library/pocklington.ml:1290:4:PHI_MULTIPLICATIVE:0", {miz|forall a b. coprime (a,b) ==> phi (a * b) = phi a * phi b by then_
  (then_
     (then_
        (then_
           (then_
              (then_
                 (then_
                    (thenl_
                       (then_
                          (then_
                             (then_
                                (then_
                                   (then_
                                      (then_
                                         (then_
                                            (then_
                                               (then_ (REPEAT STRIP_TAC)
                                                  (MAP_EVERY ASM_CASES_TAC
                                                     [`a = 0`;
                                                     `b = 0`]))
                                               (ASM_REWRITE_TAC
                                                  [PHI_0; MULT_CLAUSES]))
                                            (SIMP_TAC
                                               [PHI_ALT;
                                               GSYM CARD_PRODUCT;
                                               PHI_FINITE_LEMMA]))
                                         (CONV_TAC SYM_CONV))
                                      (MATCH_MP_TAC CARD_IMAGE_INJ_EQ))
                                   (EXISTS_TAC
                                      `\p. p MOD a,p MOD b`))
                                (REWRITE_TAC
                                   [PHI_FINITE_LEMMA; IN_ELIM_PAIR_THM]))
                             (ASM_SIMP_TAC
                                [IN_ELIM_THM; COPRIME_LMOD; DIVISION]))
                          CONJ_TAC)
                       [MESON_TAC [COPRIME_LMUL2; COPRIME_RMUL2]; ALL_TAC])
                    (X_GEN_TAC `pp:num#num`))
                 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]))
              (MAP_EVERY X_GEN_TAC [`m:num`; `n:num`]))
           STRIP_TAC) (ASM_REWRITE_TAC [PAIR_EQ; GSYM CONJ_ASSOC]))
     (MP_TAC
        (SPECL
           [`a:num`;
           `b:num`;
           `m:num`;
           `n:num`] CHINESE_REMAINDER_COPRIME_UNIQUE)))
  (ASM_SIMP_TAC [CONG; MOD_LT]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Even-ness of phi for most arguments.                                      *)
(* ------------------------------------------------------------------------- *)

let EVEN_PHI = Miz3_inline.prove
 (`!n. 3 <= n ==> EVEN(phi n)`,
  ("@binding:Library/pocklington.ml:1311:4:EVEN_PHI:0", {miz|forall n. 3 <= n ==> EVEN (phi n) by thenl_
  (then_
     (then_
        (then_
           (then_
              (then_
                 (thenl_
                    (then_
                       (then_
                          (then_
                             (REWRITE_TAC
                                [ARITH_RULE
                                   `3 <= n <=> 1 < n /\ ~(n = 2)`;
                                IMP_CONJ])
                             (MATCH_MP_TAC INDUCT_COPRIME_STRONG))
                          (SIMP_TAC
                             [PHI_PRIMEPOW;
                             PHI_MULTIPLICATIVE;
                             EVEN_MULT;
                             EVEN_SUB])) CONJ_TAC)
                    [MESON_TAC
                       [COPRIME_REFL; ARITH_RULE `~(2 = 1)`];
                    ALL_TAC]) (REWRITE_TAC [EVEN_EXP])) (REPEAT GEN_TAC))
           STRIP_TAC) (FIRST_ASSUM ((o) DISJ_CASES_TAC (MATCH_MP PRIME_ODD))))
     (ASM_REWRITE_TAC []))
  [then_ (then_ (ASM_CASES_TAC `k = 1`) (ASM_REWRITE_TAC []))
     ASM_ARITH_TAC;
  ASM_REWRITE_TAC [GSYM NOT_ODD]];
|miz}));;

let EVEN_PHI_EQ = Miz3_inline.prove
 (`!n. EVEN(phi n) <=> n = 0 \/ 3 <= n`,
  ("@binding:Library/pocklington.ml:1322:4:EVEN_PHI_EQ:0", {miz|forall n. EVEN (phi n) <=> n = 0 \/ 3 <= n
proof
  let n be num;
  EVEN (phi n) ==> n = 0 \/ 3 <= n [forward]
  proof
    now [first]
      assume n = 1 [hyp];
      thus ~EVEN (phi n) by (ASM_REWRITE_TAC [PHI_1; PHI_2] THEN CONV_TAC NUM_REDUCE_CONV), hyp;
    end;
    now [second]
      assume n = 2 [hyp2];
      thus ~EVEN (phi n) by (ASM_REWRITE_TAC [PHI_1; PHI_2] THEN CONV_TAC NUM_REDUCE_CONV), hyp2;
    end;
    n = 1 \/ n = 2 ==> ~EVEN (phi n) [sufficient2] by STRIP_TAC, first, second;
    ~(n = 0 \/ 3 <= n) ==> ~EVEN (phi n) [sufficient] by REWRITE_TAC
      [ARITH_RULE `~(n = 0 \/ 3 <= n) <=> n = 1 \/ n = 2`], sufficient2;
  qed by ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM], sufficient;
  n = 0 \/ 3 <= n ==> EVEN (phi n) [backward]
  proof
    now [first2]
      assume n = 0 [hyp3];
      thus EVEN (phi n) by ASM_SIMP_TAC [PHI_0; EVEN_PHI; EVEN], hyp3;
    end;
    now [second2]
      assume 3 <= n [hyp4];
      thus EVEN (phi n) by ASM_SIMP_TAC [PHI_0; EVEN_PHI; EVEN], hyp4;
    end;
  qed by STRIP_TAC, first2, second2;
qed by EQ_TAC, forward, backward;
|miz}));;

let ODD_PHI_EQ = Miz3_inline.prove
 (`!n. ODD(phi n) <=> n = 1 \/ n = 2`,
  ("@binding:Library/pocklington.ml:1330:4:ODD_PHI_EQ:0", {miz|forall n. ODD (phi n) <=> n = 1 \/ n = 2 by (REWRITE_TAC [GSYM NOT_EVEN; EVEN_PHI_EQ] THEN ARITH_TAC);
|miz}));;

let PHI_EQ_PRIME = Miz3_inline.prove
 (`!p. phi p = p - 1 <=> p = 0 \/ prime p`,
  ("@binding:Library/pocklington.ml:1334:4:PHI_EQ_PRIME:0", {miz|forall p. phi p = p - 1 <=> p = 0 \/ prime p by thenl_
  (then_
     (then_
        (then_
           (thenl_
              (then_
                 (then_
                    (then_
                       (then_
                          (then_
                             (then_
                                (then_ GEN_TAC
                                   (ASM_CASES_TAC `p = 0`))
                                (ASM_REWRITE_TAC [PHI_0; ARITH]))
                             (ASM_CASES_TAC `p = 1`))
                          (ASM_REWRITE_TAC [PHI_1; PRIME_1; ARITH])) EQ_TAC)
                    (REWRITE_TAC [PHI_PRIME]))
                 (SUBGOAL_THEN `1 < p` MP_TAC))
              [ASM_ARITH_TAC; POP_ASSUM_LIST (K ALL_TAC)])
           (SPEC_TAC (`p:num`, `n:num`)))
        (MATCH_MP_TAC INDUCT_COPRIME_STRONG)) CONJ_TAC)
  [then_
     (then_
        (then_
           (then_
              (then_
                 (then_
                    (then_
                       (then_
                          (then_
                             (then_
                                (MAP_EVERY X_GEN_TAC
                                   [`m:num`; `n:num`])
                                STRIP_TAC)
                             (ASM_SIMP_TAC [PHI_MULTIPLICATIVE]))
                          (MATCH_MP_TAC (TAUT `~p ==> p ==> q`)))
                       (MATCH_MP_TAC
                          (ARITH_RULE
                             `~(m = 0 /\ n = 0) /\ (m + 1) * (n + 1) <= k ==> ~(m * n = k - 1)`)))
                    (ASM_SIMP_TAC
                       [PHI_EQ_0;
                       ARITH_RULE `1 < n ==> ~(n = 0)`]))
                 (MATCH_MP_TAC LE_MULT2)) CONJ_TAC)
           (MATCH_MP_TAC
              (ARITH_RULE
                 `~(n = 0) /\ m <= n - 1 ==> m + 1 <= n`)))
        (thenl_ CONJ_TAC [ALL_TAC; MATCH_MP_TAC PHI_LIMIT_STRONG]))
     ASM_ARITH_TAC;
  then_
    (then_
       (then_
          (then_
             (then_
                (then_
                   (MAP_EVERY X_GEN_TAC
                      [`p:num`; `k:num`])
                   (SIMP_TAC [PHI_PRIMEPOW; PRIME_EXP])) (REPEAT STRIP_TAC))
             (FIRST_X_ASSUM
                ((o) MP_TAC
                   (MATCH_MP
                      (ARITH_RULE
                         `p EXP k - p EXP k1 = p EXP k - 1
      ==> ~(p EXP k = 0) /\ p EXP k1 <= p EXP k ==> p EXP k1 = 1`)))))
          (REWRITE_TAC
             [EXP_EQ_0;
             LE_EXP;
             EXP_EQ_1;
             ARITH_RULE `k - 1 <= k`]))
       (ASM_REWRITE_TAC
          [ARITH_RULE `k - 1 = 0 <=> k = 0 \/ k = 1`]))
    (ASM_MESON_TAC [PRIME_0; PRIME_1])];
|miz}));;

let PHI_LIMIT_COMPOSITE = Miz3_inline.prove
 (`!n. ~prime n /\ ~(n = 0) /\ ~(n = 1) ==> phi n < n - 1`,
  ("@binding:Library/pocklington.ml:1362:4:PHI_LIMIT_COMPOSITE:0", {miz|forall n. ~prime n /\ ~(n = 0) /\ ~(n = 1) ==> phi n < n - 1
proof
  let n be num;
  assume ~prime n /\ ~(n = 0) /\ ~(n = 1) [hyp];
qed by ASM_SIMP_TAC [LT_LE; PHI_LIMIT_STRONG; PHI_EQ_PRIME], hyp;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Some iteration theorems.                                                  *)
(* ------------------------------------------------------------------------- *)

let NPRODUCT_MOD = Miz3_inline.prove
 (`!s a:A->num n.
        FINITE s /\ ~(n = 0)
        ==> (nproduct s (\m. a(m) MOD n) == nproduct s a) (mod n)`,
  ("@binding:Library/pocklington.ml:1370:4:NPRODUCT_MOD:0", {miz|!(s:A->bool) a n. (FINITE s /\ ~(n = 0)
==> (nproduct s (\m. a m MOD n) == nproduct s a) (mod n))
proof
  let s be A->bool;
  let a be A->num;
  let n be num;
  assume FINITE s /\ ~(n = 0) [hyp];
  (forall f g (s :A->bool).
       FINITE (s :A->bool) /\
       (forall x. x IN (s :A->bool) ==> (f x == g x) (mod n))
       ==> (iterate (*) (s :A->bool) f == iterate (*) (s :A->bool) g)
           (mod n))
  ==> (iterate (*) (s :A->bool) (\m. a m MOD n) ==
       iterate (*) (s :A->bool) a)
      (mod n) [sufficient3] by (DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC [CONG_MOD]), hyp;
  ((\x y. (x == y) (mod n)) (neutral (*)) (neutral (*)) /\
   (forall x1 y1 x2 y2.
        (\x y. (x == y) (mod n)) x1 x2 /\ (\x y. (x == y) (mod n)) y1 y2
        ==> (\x y. (x == y) (mod n)) (x1 * y1) (x2 * y2))
   ==> (forall f g (s :A->bool).
            FINITE (s :A->bool) /\
            (forall x.
                 x IN (s :A->bool)
                 ==> (\x y. (x == y) (mod n)) (f x) (g x))
            ==> (\x y. (x == y) (mod n)) (iterate (*) (s :A->bool) f)
                (iterate (*) (s :A->bool) g)))
  ==> (iterate (*) (s :A->bool) (\m. a m MOD n) ==
       iterate (*) (s :A->bool) a)
      (mod n) [sufficient2] by SIMP_TAC [NEUTRAL_MUL; CONG_MULT; CONG_REFL], hyp, sufficient3;
  (iterate (*) s (\m. a m MOD n) == iterate (*) s a) (mod n) [sufficient] by MP_TAC
    (SPEC `\x y. (x == y) (mod n)`
       (MATCH_MP ITERATE_RELATED MONOIDAL_MUL)), hyp, sufficient2;
qed by REWRITE_TAC [nproduct], sufficient;
|miz}));;

let NPRODUCT_CMUL = Miz3_inline.prove
 (`!s a c.
        FINITE s
        ==> nproduct s (\m. c * a(m)) = c EXP (CARD s) * nproduct s a`,
  ("@binding:Library/pocklington.ml:1380:4:NPRODUCT_CMUL:0", {miz|!(s:?165578->bool) a c. (FINITE s ==> nproduct s (\m. c * a m) = c EXP CARD s * nproduct s a)
proof
  (forall a c.
       iterate (*) ({} :?165578->bool) (\(m :?165578). c * a m) =
       c EXP CARD ({} :?165578->bool) * iterate (*) ({} :?165578->bool) a) /\
  (forall x s.
       (forall a c.
            iterate (*) s (\(m :?165578). c * a m) =
            c EXP CARD s * iterate (*) s a) /\
       ~(x IN s) /\
       FINITE s
       ==> (forall a c.
                iterate (*) (x INSERT s) (\(m :?165578). c * a m) =
                c EXP CARD (x INSERT s) * iterate (*) (x INSERT s) a)) [sufficient2] by (ASM_SIMP_TAC
    [ITERATE_CLAUSES;
    MONOIDAL_MUL;
    NEUTRAL_MUL;
    CARD_CLAUSES;
    EXP;
    MULT_CLAUSES] THEN REWRITE_TAC [MULT_AC]);
  (!(s :?165578->bool).
   FINITE s
   ==> (forall a c.
            iterate (*) s (\m. c * a m) = c EXP CARD s * iterate (*) s a)) [sufficient] by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [nproduct; RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let ITERATE_OVER_COPRIME = Miz3_inline.prove
 (`!op f n k.
        monoidal(op) /\ coprime(k,n) /\
        (!x y. (x == y) (mod n) ==> f x = f y)
        ==> iterate op {d | coprime(d,n) /\ d < n} (\m. f(k * m)) =
            iterate op {d | coprime(d,n) /\ d < n} f`,
  ("@binding:Library/pocklington.ml:1390:4:ITERATE_OVER_COPRIME:0", {miz|!(op:?165762->?165762->?165762) f n k. (monoidal op /\
coprime (k,n) /\
(forall x y. (x == y) (mod n) ==> f x = f y)
==> iterate op {d | coprime (d,n) /\ d < n} (\m. f (k * m)) =
    iterate op {d | coprime (d,n) /\ d < n} f) by exec_tactic "let lemma =\n  prove\n    (`~(n = 0) ==> ((a * x MOD n == b) (mod n) <=> (a * x == b) (mod n))`,\n      (MESON_TAC [CONG_REFL; CONG_SYM; CONG_TRANS; CONG_MULT; CONG_MOD])) in\nthen_\n  (then_\n     (then_\n        (then_\n           (then_\n              (then_\n                 (then_\n                    (then_\n                       (thenl_\n                          (then_\n                             (then_\n                                (thenl_\n                                   (then_ (REPEAT GEN_TAC)\n                                      (ASM_CASES_TAC `n = 0`))\n                                   [ASM_SIMP_TAC\n                                      [LT;\n                                      SET_RULE `{x | F} = {}`;\n                                      ITERATE_CLAUSES];\n                                   ALL_TAC]) STRIP_TAC)\n                             (SUBGOAL_THEN\n                                `?m. (k * m == 1) (mod n)`\n                                CHOOSE_TAC))\n                          [ASM_MESON_TAC [CONG_SOLVE; MULT_SYM; CONG_SYM];\n                          ALL_TAC])\n                       (FIRST_ASSUM\n                          ((o) MATCH_MP_TAC\n                             (MATCH_MP ITERATE_EQ_GENERAL_INVERSES))))\n                    (MAP_EVERY EXISTS_TAC\n                       [`\\x. (k * x) MOD n`;\n                       `\\x. (m * x) MOD n`]))\n                 (REWRITE_TAC [IN_ELIM_THM]))\n              (ASM_SIMP_TAC\n                 [COPRIME_LMOD;\n                 CONG_MOD_LT;\n                 CONG_LMOD;\n                 DIVISION;\n                 lemma;\n                 COPRIME_LMUL])) (REPEAT STRIP_TAC))\n        (TRY (then_ (FIRST_X_ASSUM MATCH_MP_TAC) (ASM_SIMP_TAC [CONG_LMOD]))))\n     (UNDISCH_TAC `(k * m == 1) (mod n)`))\n  (CONV_TAC NUMBER_RULE)";
|miz}));;

let ITERATE_ITERATE_DIVISORS = Miz3_inline.prove
 (`!op:A->A->A f x.
        monoidal op
        ==> iterate op (1..x) (\n. iterate op {d | d divides n} (f n)) =
            iterate op (1..x)
                       (\n. iterate op (1..(x DIV n)) (\k. f (k * n) n))`,
  ("@binding:Library/pocklington.ml:1412:4:ITERATE_ITERATE_DIVISORS:0", {miz|!(op:A->A->A) f x. (monoidal op
==> iterate op (1..x) (\n. iterate op {d | d divides n} (f n)) =
    iterate op (1..x) (\n. iterate op (1..x DIV n) (\k. f (k * n) n))) by thenl_
  (then_
     (then_
        (then_
           (then_
              (then_
                 (then_
                    (then_ (REPEAT STRIP_TAC)
                       (ASM_SIMP_TAC
                          [ITERATE_ITERATE_PRODUCT;
                          FINITE_NUMSEG;
                          FINITE_DIVISORS;
                          IN_NUMSEG;
                          LE_1]))
                    (MATCH_MP_TAC
                       (REWRITE_RULE [RIGHT_IMP_FORALL_THM; IMP_IMP]
                          ITERATE_EQ_GENERAL_INVERSES)))
                 (MAP_EVERY EXISTS_TAC
                    [`\(n,d). d,n DIV d`;
                    `\(n:num,k). n * k,n`]))
              (ASM_SIMP_TAC [FORALL_PAIR_THM; IN_ELIM_PAIR_THM; PAIR_EQ]))
           CONJ_TAC) (REWRITE_TAC [IN_ELIM_THM]))
     (X_GEN_TAC `n:num`))
  [then_
     (then_
        (then_
           (then_ (X_GEN_TAC `k:num`)
              (SIMP_TAC [DIV_MULT; LE_1; GSYM LE_RDIV_EQ]))
           (SIMP_TAC
              [MULT_EQ_0; ARITH_RULE `1 <= x <=> ~(x = 0)`]))
        (DISCH_THEN (K ALL_TAC))) NUMBER_TAC;
  then_
    (then_
       (then_
          (thenl_
             (then_
                (then_
                   (then_
                      (thenl_
                         (then_
                            (then_ (X_GEN_TAC `d:num`)
                               (ASM_CASES_TAC `d = 0`))
                            (ASM_REWRITE_TAC [DIVIDES_ZERO]))
                         [ARITH_TAC; ALL_TAC]) STRIP_TAC)
                   (ASM_SIMP_TAC [DIV_MONO])) CONJ_TAC)
             [ALL_TAC; ASM_MESON_TAC [DIVIDES_DIV_MULT; MULT_SYM]])
          (FIRST_X_ASSUM ((o) MP_TAC (MATCH_MP DIVIDES_LE))))
       (ASM_SIMP_TAC
          [DIV_EQ_0; ARITH_RULE `1 <= x <=> ~(x = 0)`]))
    ASM_ARITH_TAC];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Fermat's Little theorem / Fermat-Euler theorem.                           *)
(* ------------------------------------------------------------------------- *)

let FERMAT_LITTLE = Miz3_inline.prove
 (`!a n. coprime(a,n) ==> (a EXP (phi n) == 1) (mod n)`,
  ("@binding:Library/pocklington.ml:1441:4:FERMAT_LITTLE:0", {miz|!a n. num_coprime (a,n) ==> (a EXP phi n == 1) (num_mod n) [1]
proof
  let a n be num;
  n = 0 ==> num_coprime (a,n) ==> (a EXP phi n == 1) (num_mod n) [2]
  proof
    assume n = 0 [3];
    a = 1 ==> 1 EXP 0 = 1 [4]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC NUM_REDUCE_CONV),3;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [COPRIME_0; PHI_0; CONG_MOD_0]),3,4;
  ~(n = 0) ==> num_coprime (a,n) ==> (a EXP phi n == 1) (num_mod n) [5]
  proof
    assume ~(n = 0) [6];
    num_coprime (a,n) ==> (a EXP phi n == 1) (num_mod n) [7]
    proof
      assume num_coprime (a,n) [8];
      nproduct {d | num_coprime (d,n) /\ d < n} (\m. (a * m) MOD n) =
      nproduct {d | num_coprime (d,n) /\ d < n} (\x. x MOD n)
      ==> (nproduct {m | num_coprime (m,n) /\ m < n} (\m. m) ==
           nproduct {m | num_coprime (m,n) /\ m < n} (\x. x MOD n))
          (num_mod n) [9]
      proof
        assume nproduct {d | num_coprime (d,n) /\ d < n}
               (\m. (a * m) MOD n) =
               nproduct {d | num_coprime (d,n) /\ d < n} (\x. x MOD n) [10];
        FINITE {m | num_coprime (m,n) /\ m < n} /\ ~(n = 0) [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [PHI_FINITE_LEMMA]),6,8,10;
        (nproduct {m | num_coprime (m,n) /\ m < n} (\x. x MOD n) ==
         nproduct {m | num_coprime (m,n) /\ m < n} (\m. m))
        (num_mod n) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC NPRODUCT_MOD),6,8,10,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [CONG_SYM]),6,8,10,12;
      (monoidal (*) /\
       num_coprime (a,n) /\
       (!x y.
            (x == y) (num_mod n) ==> (\x. x MOD n) x = (\x. x MOD n) y)
       ==> iterate (*) {d | num_coprime (d,n) /\ d < n}
           (\m. (\x. x MOD n) (a * m)) =
           iterate (*) {d | num_coprime (d,n) /\ d < n} (\x. x MOD n))
      ==> (nproduct {m | num_coprime (m,n) /\ m < n} (\m. m) ==
           nproduct {m | num_coprime (m,n) /\ m < n}
           (\m. (a * m) MOD n))
          (num_mod n) [13]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [MONOIDAL_MUL; GSYM CONG; GSYM nproduct])),6,8,9;
      (nproduct {m | num_coprime (m,n) /\ m < n} (\m. m) ==
       nproduct {m | num_coprime (m,n) /\ m < n} (\m. (a * m) MOD n))
      (num_mod n) [14] by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "( * ):num->num->num";
     parse_term "\\x. x MOD n";
     parse_term "n:num";
     parse_term "a:num"] ITERATE_OVER_COPRIME)),6,8,13;
      (nproduct {m | num_coprime (m,n) /\ m < n} (\m. m) ==
       nproduct {m | num_coprime (m,n) /\ m < n} (\m. (a * m) MOD n))
      (num_mod n) /\
      (nproduct {m | num_coprime (m,n) /\ m < n} (\m. (a * m) MOD n) ==
       nproduct {m | num_coprime (m,n) /\ m < n} (\m. a * m))
      (num_mod n) [15]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [NPRODUCT_MOD; PHI_FINITE_LEMMA]),6,8,14;
      ?y.
          (nproduct {m | num_coprime (m,n) /\ m < n} (\m. m) == y)
          (num_mod n) /\
          (y == nproduct {m | num_coprime (m,n) /\ m < n} (\m. a * m))
          (num_mod n) [16]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC
  (parse_term "nproduct {m | coprime(m,n) /\\ m < n} (\\m. (a * m) MOD n)")),6,8,15;
      (nproduct {m | num_coprime (m,n) /\ m < n} (\m. m) ==
       nproduct {m | num_coprime (m,n) /\ m < n} (\m. a * m))
      (num_mod n) [17]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC CONG_TRANS),6,8,16;
      (nproduct {m | num_coprime (m,n) /\ m < n} (\m. a * m) ==
       nproduct {m | num_coprime (m,n) /\ m < n} (\m. m))
      (num_mod n) [18]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [CONG_SYM]),6,8,17;
      num_coprime (nproduct {m | num_coprime (m,n) /\ m < n} (\m. m),n) /\
      (a EXP CARD {m | num_coprime (m,n) /\ m < n} *
       nproduct {m | num_coprime (m,n) /\ m < n} (\m. m) ==
       nproduct {m | num_coprime (m,n) /\ m < n} (\m. m))
      (num_mod n) [19] by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC
  [IN_ELIM_THM;
  ONCE_REWRITE_RULE [COPRIME_SYM] COPRIME_NPRODUCT;
  PHI_FINITE_LEMMA;
  GSYM NPRODUCT_CMUL]),6,8,18;
      num_coprime (nproduct {m | num_coprime (m,n) /\ m < n} (\m. m),n) /\
      (a EXP phi n * nproduct {m | num_coprime (m,n) /\ m < n} (\m. m) ==
       1 * nproduct {m | num_coprime (m,n) /\ m < n} (\m. m))
      (num_mod n) [20]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [PHI_ALT; MULT_CLAUSES]),6,8,19;
      num_coprime (nproduct {m | num_coprime (m,n) /\ m < n} (\m. m),n) /\
      (nproduct {m | num_coprime (m,n) /\ m < n} (\m. m) * a EXP phi n ==
       nproduct {m | num_coprime (m,n) /\ m < n} (\m. m) * 1)
      (num_mod n) [21]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [MULT_SYM]),6,8,20;
      ?a'.
          num_coprime (a',n) /\
          (a' * a EXP phi n == a' * 1) (num_mod n) [22]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "nproduct {m | coprime (m,n) /\\ m < n} (\\m. m)")),6,8,21;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC CONG_MULT_LCANCEL),6,8,22;
  qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),6,7;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),2,5;
|miz}));;

let FERMAT_LITTLE_PRIME = Miz3_inline.prove
 (`!a p. prime p /\ coprime(a,p) ==> (a EXP (p - 1) == 1) (mod p)`,
  ("@binding:Library/pocklington.ml:1459:4:FERMAT_LITTLE_PRIME:0", {miz|forall a p. prime p /\ coprime (a,p) ==> (a EXP (p - 1) == 1) (mod p) by MESON_TAC [FERMAT_LITTLE; PHI_PRIME_EQ];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Lucas's theorem.                                                          *)
(* ------------------------------------------------------------------------- *)

let LUCAS_COPRIME_LEMMA = Miz3_inline.prove
 (`!m n a. ~(m = 0) /\ (a EXP m == 1) (mod n) ==> coprime(a,n)`,
  ("@binding:Library/pocklington.ml:1467:4:LUCAS_COPRIME_LEMMA:0", {miz|!m n a. ~(m = 0) /\ (a EXP m == 1) (num_mod n) ==> num_coprime (a,n) [1]
proof
  !m a n. ~(m = 0) /\ (a EXP m == 1) (num_mod n) ==> num_coprime (a,n) [2]
  proof
    let m a n be num;
    n = 0 ==> ~(m = 0) /\ (a EXP m == 1) (num_mod n) ==> num_coprime (a,n) [3]
    proof
      assume n = 0 [4];
      m = 0 ==> ~(m = 0) /\ (a = 1 \/ m = 0) ==> num_coprime (a,0) [5]
      proof
        assume m = 0 [6];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,6;
      ~(m = 0) ==> ~(m = 0) /\ (a = 1 \/ m = 0) ==> num_coprime (a,0) [7]
      proof
        assume ~(m = 0) [8];
        a = 1 ==> num_coprime (0,a) [9]
          by MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC [COPRIME_1]),4,8;
        a = 1 ==> num_coprime (a,0) [10]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [COPRIME_SYM]),4,8,9;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,8,10;
      ~(m = 0) /\ (a = 1 \/ m = 0) ==> num_coprime (a,0) [11]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "m = 0")),4,5,7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [CONG_MOD_0; EXP_EQ_1]),4,11;
    ~(n = 0) ==> ~(m = 0) /\ (a EXP m == 1) (num_mod n) ==> num_coprime (a,n) [12]
    proof
      assume ~(n = 0) [13];
      n = 1
      ==> ~(m = 0) /\ (a EXP m == 1) (num_mod n)
      ==> num_coprime (a,n) [14]
      proof
        assume n = 1 [15];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [COPRIME_1]),13,15;
      ~(n = 1)
      ==> ~(m = 0) /\ (a EXP m == 1) (num_mod n)
      ==> num_coprime (a,n) [16]
      proof
        assume ~(n = 1) [17];
        (a EXP m == 1) (num_mod n) ==> ~(m = 0) ==> num_coprime (a,n) [18]
        proof
          assume (a EXP m == 1) (num_mod n) [19];
          assume ~(m = 0) [20];
          !d. num_divides d a /\ num_divides d n ==> d = 1 [21]
          proof
            let d be num;
            num_divides d n ==> num_divides d a ==> d = 1 [22]
            proof
              assume num_divides d n [23];
              assume num_divides d a [24];
              ~(n = 1) ==> ~(n = 0) ==> 1 < n [25]
                by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),20,24,23;
              1 < n [26]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC [parse_term "~(n = 0)"; parse_term "~(n = 1)"]),13,17,20,24,23,25;
              1 = 0 * n + 1 /\ 1 < n [27]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES]),13,17,20,24,23,26;
              ?q. 1 = q * n + 1 /\ 1 < n [28]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "0")),13,17,20,24,23,27;
              1 MOD n = 1 [29]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MOD_UNIQ),13,17,20,24,23,28;
              a EXP m MOD n = 1 ==> d = 1 [30]
              proof
                assume a EXP m MOD n = 1 [31];
                ~(m = 0) ==> m = SUC (m - 1) [32]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ARITH_TAC),13,17,24,23,31;
                m = SUC (m - 1) [33]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(m = 0)")),13,17,20,24,23,31,32;
                num_divides d (a EXP SUC (m - 1)) [34]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [EXP; DIVIDES_RMUL]),13,17,20,24,23,31;
                num_divides d (a EXP m) [35]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "m = SUC(m - 1)") SUBST1_TAC),13,17,20,24,23,31,33,34;
                num_divides d (a EXP m DIV n * n) /\
                num_divides d (a EXP m DIV n * n + a EXP m MOD n) [36]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM DIVISION; DIVIDES_LMUL]),13,17,20,24,23,31,35;
                ?a'.
                    num_divides d a' /\
                    num_divides d (a' + a EXP m MOD n) [37]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "a EXP m DIV n * n")),13,17,20,24,23,31,36;
                num_divides d (a EXP m MOD n) [38]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_ADD_REVR),13,17,20,24,23,31,37;
                num_divides d (a EXP m MOD n) ==> d = 1 [39]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [DIVIDES_ONE]),13,17,20,24,23,31;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "d divides (a EXP m) MOD n") MP_TAC),13,17,20,24,23,31,38,39;
              a EXP m MOD n = 1 MOD n ==> d = 1 [40]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "1 MOD n = 1") SUBST1_TAC),13,17,20,24,23,29,30;
              (a EXP m == 1) (num_mod n) ==> d = 1 [41]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CONG]),13,17,20,24,23,40;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(a EXP m == 1) (mod n)")),13,17,20,19,24,23,41;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),13,17,20,19,22;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [coprime]),13,17,20,19,21;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT STRIP_TAC),13,17,18;
    qed
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n = 1")),13,14,16;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),3,12;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let LUCAS_WEAK = Miz3_inline.prove
 (`!a n. 2 <= n /\
         (a EXP (n - 1) == 1) (mod n) /\
         (!m. 0 < m /\ m < n - 1 ==> ~(a EXP m == 1) (mod n))
         ==> prime(n)`,
  ("@binding:Library/pocklington.ml:1494:4:LUCAS_WEAK:0", {miz|!a n. (2 <= n /\
(a EXP (n - 1) == 1) (mod n) /\
(forall m. 0 < m /\ m < n - 1 ==> ~(a EXP m == 1) (mod n))
==> prime n)
proof
  let a n be num;
  assume 2 <= n /\
  (a EXP (n - 1) == 1) (mod n) /\
  (forall m. 0 < m /\ m < n - 1 ==> ~(a EXP m == 1) (mod n)) [hyp];
  2 <= n [part] by MESON_TAC, hyp;
  (a EXP (n - 1) == 1) (mod n) [part2] by MESON_TAC, hyp;
  forall m. 0 < m /\ m < n - 1 ==> ~(a EXP m == 1) (mod n) [part3] by MESON_TAC, hyp;
  0 < phi n /\ phi n < n - 1 ==> ~(a EXP phi n == 1) (mod n) [fact] by SPEC `phi n`, part3;
  coprime (a,n) [first]
  proof
    exists m. ~(m = 0) /\ (a EXP m == 1) (mod n) [sufficient3]
    proof
      take n - 1;
    qed by ASM_SIMP_TAC [ARITH_RULE `2 <= n ==> ~(n - 1 = 0)`], part, part2;
  qed by MATCH_MP_TAC LUCAS_COPRIME_LEMMA, sufficient3;
  ~(0 < phi n /\ phi n < n - 1) ==> n - 1 <= phi n [second]
  proof
    0 < phi n [sufficient5] by ASM_SIMP_TAC [PHI_LOWERBOUND_1; ARITH_RULE `1 <= n ==> 0 < n`], part;
    ~(0 < phi n /\ phi n < n - 1) ==> ~(phi n < n - 1) [sufficient4] by MATCH_MP_TAC (TAUT `a ==> ~(a /\ b) ==> ~b`), sufficient5;
  qed by REWRITE_TAC [GSYM NOT_LT], sufficient4;
  (0 < phi n /\ phi n < n - 1 ==> ~(a EXP phi n == 1) (mod n))
  ==> n - 1 <= phi n [sufficient2] by SUBGOAL_THEN `coprime(a,n)`
    (fun th -> SIMP_TAC [FERMAT_LITTLE; th]), part, part2, first, second;
  n - 1 <= phi n [sufficient] by MATCH_MP_TAC, sufficient2, fact;
qed by ASM_SIMP_TAC
  [GSYM PHI_PRIME_EQ;
  PHI_LIMIT_STRONG;
  GSYM LE_ANTISYM;
  ARITH_RULE `2 <= n ==> ~(n = 0) /\ ~(n = 1)`], part, part2, part3, sufficient;
|miz}));;

let LUCAS = Miz3_inline.prove
 (`!a n. 2 <= n /\
         (a EXP (n - 1) == 1) (mod n) /\
         (!p. prime(p) /\ p divides (n - 1)
              ==> ~(a EXP ((n - 1) DIV p) == 1) (mod n))
         ==> prime(n)`,
  ("@binding:Library/pocklington.ml:1510:4:LUCAS:0", {miz|!a n.
    2 <= n /\
    (a EXP (n - 1) == 1) (num_mod n) /\
    (!p.
         prime p /\ num_divides p (n - 1)
         ==> ~(a EXP ((n - 1) DIV p) == 1) (num_mod n))
    ==> prime n [1]
proof
  !a n.
      (!p.
           prime p /\ num_divides p (n - 1)
           ==> ~(a EXP ((n - 1) DIV p) == 1) (num_mod n))
      ==> (a EXP (n - 1) == 1) (num_mod n)
      ==> 2 <= n
      ==> prime n [2]
  proof
    let a n be num;
    assume !p.
               prime p /\ num_divides p (n - 1)
               ==> ~(a EXP ((n - 1) DIV p) == 1) (num_mod n) [3];
    assume (a EXP (n - 1) == 1) (num_mod n) [4];
    assume 2 <= n [5];
    ~(n = 0) ==> prime n [6]
    proof
      assume ~(n = 0) [7];
      !m.
          (!m'.
               m' < m
               ==> ~((0 < m' /\ m' < n - 1) /\
                     (a EXP m' == 1) (num_mod n)))
          ==> (a EXP m == 1) (num_mod n)
          ==> m < n - 1
          ==> 0 < m
          ==> F [8]
      proof
        let m be num;
        assume !m'.
                   m' < m
                   ==> ~((0 < m' /\ m' < n - 1) /\
                         (a EXP m' == 1) (num_mod n)) [9];
        assume (a EXP m == 1) (num_mod n) [10];
        assume m < n - 1 [11];
        assume 0 < m [12];
        ~(m = 0) ==> F [13]
        proof
          assume ~(m = 0) [14];
          0 < (n - 1) MOD m ==> F [15]
          proof
            assume 0 < (n - 1) MOD m [16];
            (n - 1) MOD m < m /\ m < n - 1 [17]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [DIVISION]),5,4,3,7,12,11,10,14,16;
            ?n'. (n - 1) MOD m < n' /\ n' < n - 1 [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "m:num")),5,4,3,7,12,11,10,14,16,17;
            (n - 1) MOD m < n - 1 [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LT_TRANS),5,4,3,7,12,11,10,14,16,18;
            ~(m = 0) /\ (a EXP m == 1) (num_mod n) [20]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),5,4,3,7,12,11,10,14,16;
            ?m. ~(m = 0) /\ (a EXP m == 1) (num_mod n) [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "m:num")),5,4,3,7,12,11,10,14,16,20;
            num_coprime (a,n) [22]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LUCAS_COPRIME_LEMMA),5,4,3,7,12,11,10,14,16,21;
            num_coprime (n,a) [23]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COPRIME_SYM]),5,4,3,7,12,11,10,14,16,22;
            num_coprime (n,a EXP ((n - 1) DIV m * m)) [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COPRIME_EXP),5,4,3,7,12,11,10,14,16,23;
            num_coprime (a EXP ((n - 1) DIV m * m),n) [25]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COPRIME_SYM]),5,4,3,7,12,11,10,14,16,24;
            a EXP (n - 1) MOD n = 1 MOD n
            ==> a EXP m MOD n = 1 MOD n
            ==> 1 MOD n = a EXP m EXP ((n - 1) DIV m) MOD n [26]
            proof
              assume a EXP (n - 1) MOD n = 1 MOD n [27];
              assume a EXP m MOD n = 1 MOD n [28];
              1 MOD n = 1 EXP ((n - 1) DIV m) MOD n [29]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [EXP_ONE]),5,3,7,12,11,14,16,28,27;
              1 MOD n = (1 MOD n) EXP ((n - 1) DIV m) MOD n [30]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [MOD_EXP_MOD]),5,3,7,12,11,14,16,28,27,29;
              1 MOD n = (a EXP m MOD n) EXP ((n - 1) DIV m) MOD n [31]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,3,7,12,11,14,16,28,27,30;
              (a EXP m MOD n) EXP ((n - 1) DIV m) MOD n =
              a EXP m EXP ((n - 1) DIV m) MOD n [32]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [MOD_EXP_MOD]),5,3,7,12,11,14,16,28,27;
              1 MOD n = (a EXP m MOD n) EXP ((n - 1) DIV m) MOD n /\
              (a EXP m MOD n) EXP ((n - 1) DIV m) MOD n =
              a EXP m EXP ((n - 1) DIV m) MOD n [33]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,3,7,12,11,14,16,28,27,31,32;
              ?y. 1 MOD n = y /\ y = a EXP m EXP ((n - 1) DIV m) MOD n [34]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "((a EXP m) MOD n) EXP ((n - 1) DIV m) MOD n")),5,3,7,12,11,14,16,28,27,33;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_TRANS),5,3,7,12,11,14,16,28,27,34;
            a EXP m MOD n = 1 MOD n
            ==> a EXP (n - 1) MOD n = 1 MOD n
            ==> 1 MOD n = a EXP m EXP ((n - 1) DIV m) MOD n [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT DISCH_TAC),5,3,7,12,11,14,16,26;
            (a EXP m == 1) (num_mod n)
            ==> (a EXP (n - 1) == 1) (num_mod n)
            ==> (a EXP (n - 1) == a EXP m EXP ((n - 1) DIV m))
                (num_mod n) [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CONG]),5,3,7,12,11,14,16,35;
            (a EXP (n - 1) == 1) (num_mod n)
            ==> (a EXP (n - 1) == a EXP m EXP ((n - 1) DIV m))
                (num_mod n) [37]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(a EXP m == 1) (mod n)")),5,3,7,12,11,10,14,16,36;
            (a EXP (n - 1) == a EXP m EXP ((n - 1) DIV m)) (num_mod n) [38]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(a EXP (n - 1) == 1) (mod n)")),5,4,3,7,12,11,10,14,16,37;
            (a EXP (n - 1) == a EXP (m * (n - 1) DIV m)) (num_mod n) [39]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM EXP_EXP]),5,4,3,7,12,11,10,14,16,38;
            (a EXP (n - 1) == a EXP ((n - 1) DIV m * m)) (num_mod n) [40]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [MULT_SYM]),5,4,3,7,12,11,10,14,16,39;
            (a EXP (n - 1) == a EXP ((n - 1) DIV m * m) * 1)
            (num_mod n) [41]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MULT_CLAUSES]),5,4,3,7,12,11,10,14,16,40;
            (a EXP ((n - 1) DIV m * m + (n - 1) MOD m) ==
             a EXP ((n - 1) DIV m * m) * 1)
            (num_mod n) [42]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM DIVISION]),5,4,3,7,12,11,10,14,16,41;
            (a EXP ((n - 1) DIV m * m) * a EXP ((n - 1) MOD m) ==
             a EXP ((n - 1) DIV m * m) * 1)
            (num_mod n) [43]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM EXP_ADD]),5,4,3,7,12,11,10,14,16,42;
            num_coprime (a EXP ((n - 1) DIV m * m),n) /\
            (a EXP ((n - 1) DIV m * m) * a EXP ((n - 1) MOD m) ==
             a EXP ((n - 1) DIV m * m) * 1)
            (num_mod n) [44]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,7,12,11,10,14,16,25,43;
            ?a'.
                num_coprime (a',n) /\
                (a' * a EXP ((n - 1) MOD m) == a' * 1) (num_mod n) [45]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "a EXP ((n - 1) DIV m * m)")),5,4,3,7,12,11,10,14,16,44;
            (a EXP ((n - 1) MOD m) == 1) (num_mod n) [46]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONG_MULT_LCANCEL),5,4,3,7,12,11,10,14,16,45;
            (n - 1) MOD m < n - 1 /\
            (a EXP ((n - 1) MOD m) == 1) (num_mod n) [47]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,7,12,11,10,14,16,19,46;
            ((n - 1) MOD m < m
             ==> ~((0 < (n - 1) MOD m /\ (n - 1) MOD m < n - 1) /\
                   (a EXP ((n - 1) MOD m) == 1) (num_mod n)))
            ==> F [48]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [DIVISION]),5,4,3,7,12,11,10,14,16,47;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "(n - 1) MOD m")))),5,4,3,7,12,11,10,9,14,16,48;
          ~(0 < (n - 1) MOD m) [49]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),5,4,3,7,12,11,10,9,14,15;
          (n - 1) MOD m = 0 [50]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "~(0 < n) ==> (n = 0)"))),5,4,3,7,12,11,10,9,14,49;
          ?x. n - 1 = x * m [51]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM MOD_EQ_0]),5,4,3,7,12,11,10,9,14,50;
          ?x. n - 1 = m * x [52]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [MULT_SYM]),5,4,3,7,12,11,10,9,14,51;
          num_divides m (n - 1) [53]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [divides]),5,4,3,7,12,11,10,9,14,52;
          !r.
              ~(m = 0)
              ==> (!m'.
                       m' < m
                       ==> ~((0 < m' /\ m' < m * r) /\
                             (a EXP m' == 1) (num_mod n)))
              ==> (a EXP m == 1) (num_mod n)
              ==> m < m * r
              ==> 0 < m
              ==> ~(n = 0)
              ==> (!p.
                       prime p /\ num_divides p (m * r)
                       ==> ~(a EXP ((m * r) DIV p) == 1) (num_mod n))
              ==> (a EXP (m * r) == 1) (num_mod n)
              ==> F [54]
          proof
            let r be num;
            assume ~(m = 0) [55];
            assume !m'.
                       m' < m
                       ==> ~((0 < m' /\ m' < m * r) /\
                             (a EXP m' == 1) (num_mod n)) [56];
            assume (a EXP m == 1) (num_mod n) [57];
            assume m < m * r [58];
            assume 0 < m [59];
            assume ~(n = 0) [60];
            assume !p.
                       prime p /\ num_divides p (m * r)
                       ==> ~(a EXP ((m * r) DIV p) == 1) (num_mod n) [61];
            assume (a EXP (m * r) == 1) (num_mod n) [62];
            ~ ~(r = 1) ==> ~(m < m * r) [63]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [MULT_CLAUSES; LT_REFL]),5,62,61,60,59,57,56,55;
            m < m * r ==> ~(r = 1) [64]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC CONTRAPOS_CONV),5,62,61,60,59,57,56,55,63;
            ~(r = 1) [65]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "m < m * r")),5,62,61,60,59,58,57,56,55,64;
            !p. prime p /\ num_divides p r ==> F [66]
            proof
              let p be num;
              num_divides p r ==> prime p ==> F [67]
              proof
                assume num_divides p r [68];
                assume prime p [69];
                p = 0
                ==> prime p
                ==> m * r = (m * r DIV p) * p + 0 /\ 0 < p [70]
                proof
                  assume p = 0 [71];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [PRIME_0]),5,62,60,59,58,57,56,55,68,71;
                ~(p = 0)
                ==> prime p
                ==> m * r = (m * r DIV p) * p + 0 /\ 0 < p [72]
                proof
                  assume ~(p = 0) [73];
                  prime p ==> m * r = (m * r DIV p) * p + 0 [74]
                  proof
                    assume prime p [75];
                    !x. r = p * x ==> r = r DIV p * p [76]
                    proof
                      let x be num;
                      assume r = p * x [77];
                      p * x = x * p [78]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [MULT_AC]),5,62,60,59,58,57,56,55,73,75,77;
                      p * x = (p * x) DIV p * p [79]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [DIV_MULT]),5,62,60,59,58,57,56,55,73,75,77,78;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,62,60,59,58,57,56,55,73,75,77,79;
                    (?x. r = p * x) ==> r = r DIV p * p [80]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),5,62,60,59,58,57,56,55,73,75,76;
                    num_divides p r ==> r = r DIV p * p [81]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [divides]),5,62,60,59,58,57,56,55,73,75,80;
                    r = r DIV p * p [82]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "p divides r")),5,62,60,59,58,57,56,55,68,73,75,81;
                    m * r = m * r DIV p * p [83]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),5,62,60,59,58,57,56,55,68,73,75,82;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES; GSYM MULT_ASSOC]),5,62,60,59,58,57,56,55,68,73,75,83;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "~(p = 0) ==> 0 < p")]),5,62,60,59,58,57,56,55,68,73,74;
                prime p ==> m * r = (m * r DIV p) * p + 0 /\ 0 < p [84]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "p = 0")),5,62,60,59,58,57,56,55,68,70,72;
                m * r = (m * r DIV p) * p + 0 /\ 0 < p [85]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "prime p")),5,62,60,59,58,57,56,55,69,68,84;
                ?r'. m * r = (m * r DIV p) * p + r' /\ r' < p [86]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "0")),5,62,60,59,58,57,56,55,69,68,85;
                (m * r) DIV p = m * r DIV p [87]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIV_UNIQ),5,62,60,59,58,57,56,55,69,68,86;
                a EXP m EXP (r DIV p) MOD n = 1 EXP (r DIV p) MOD n
                ==> a EXP (m * r DIV p) MOD n = 1 MOD n [88]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [EXP_EXP; EXP_ONE]),5,62,60,59,58,56,55,69,68;
                (a EXP m MOD n) EXP (r DIV p) MOD n =
                (1 MOD n) EXP (r DIV p) MOD n
                ==> a EXP (m * r DIV p) MOD n = 1 MOD n [89]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [MOD_EXP_MOD]),5,62,60,59,58,56,55,69,68,88;
                (a EXP m MOD n) EXP (r DIV p) = (1 MOD n) EXP (r DIV p)
                ==> a EXP (m * r DIV p) MOD n = 1 MOD n [90] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (C AP_THM (parse_term "n:num")))
     (AP_TERM (parse_term "(MOD)")))),5,62,60,59,58,56,55,69,68,89;
                a EXP m MOD n = 1 MOD n
                ==> a EXP (m * r DIV p) MOD n = 1 MOD n [91] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (C AP_THM (parse_term "r DIV p")))
     (AP_TERM (parse_term "(EXP)")))),5,62,60,59,58,56,55,69,68,90;
                (a EXP m == 1) (num_mod n)
                ==> (a EXP (m * r DIV p) == 1) (num_mod n) [92]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CONG]),5,62,60,59,58,56,55,69,68,91;
                (a EXP (m * r DIV p) == 1) (num_mod n) [93]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(a EXP m == 1) (mod n)")),5,62,60,59,58,57,56,55,69,68,92;
                (a EXP ((m * r) DIV p) == 1) (num_mod n) [94]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(m * r) DIV p = m * (r DIV p)") SUBST1_TAC),5,62,60,59,58,57,56,55,69,68,87,93;
                (prime p /\ num_divides p (m * r)
                 ==> ~(a EXP ((m * r) DIV p) == 1) (num_mod n))
                ==> F [95]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [DIVIDES_LMUL]),5,62,60,59,58,57,56,55,69,68,94;
                (!p.
                     prime p /\ num_divides p (m * r)
                     ==> ~(a EXP ((m * r) DIV p) == 1) (num_mod n))
                ==> F [96]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "p:num")))),5,62,60,59,58,57,56,55,69,68,95;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "!p. prime p /\\ p divides m * r\n                   ==> ~(a EXP ((m * r) DIV p) == 1) (mod n)")),5,62,61,60,59,58,57,56,55,69,68,96;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),5,62,61,60,59,58,57,56,55,67;
            (?p. prime p /\ num_divides p r) ==> F [97]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "p:num") MP_TAC)),5,62,61,60,59,58,57,56,55,66;
            ~(r = 1) ==> F [98]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP PRIME_FACTOR))),5,62,61,60,59,58,57,56,55,97;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(r = 1)") MP_TAC),5,62,61,60,59,58,57,56,55,65,98;
          ~(?x. n - 1 = m * x) [99]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "r:num") SUBST_ALL_TAC)),5,4,3,7,12,11,10,9,14,54;
          num_divides m (n - 1) ==> F [100]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [divides]),5,4,3,7,12,11,10,9,14,99;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "m divides (n - 1)") MP_TAC),5,4,3,7,12,11,10,9,14,53,100;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ASSUME_TAC (MATCH_MP (ARITH_RULE (parse_term "0 < n ==> ~(n = 0)"))))),5,4,3,7,12,11,10,9,13;
      ~(?m.
            ((0 < m /\ m < n - 1) /\ (a EXP m == 1) (num_mod n)) /\
            (!m'.
                 m' < m
                 ==> ~((0 < m' /\ m' < n - 1) /\
                       (a EXP m' == 1) (num_mod n)))) [101]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "m:num") STRIP_ASSUME_TAC)),5,4,3,7,8;
      ~(?m. (0 < m /\ m < n - 1) /\ (a EXP m == 1) (num_mod n)) [102]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [num_WOP]),5,4,3,7,101;
      !m. 0 < m /\ m < n - 1 ==> ~(a EXP m == 1) (num_mod n) [103]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC
  [TAUT (parse_term "a ==> ~b <=> ~(a /\\ b)"); GSYM NOT_EXISTS_THM]),5,4,3,7,102;
      2 <= n /\
      (a EXP (n - 1) == 1) (num_mod n) /\
      (!m. 0 < m /\ m < n - 1 ==> ~(a EXP m == 1) (num_mod n)) [104]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,7,103;
      ?a.
          2 <= n /\
          (a EXP (n - 1) == 1) (num_mod n) /\
          (!m. 0 < m /\ m < n - 1 ==> ~(a EXP m == 1) (num_mod n)) [105]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "a:num")),5,4,3,7,104;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC LUCAS_WEAK),5,4,3,7,105;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM
  ((o) ASSUME_TAC (MATCH_MP (ARITH_RULE (parse_term "2 <= n ==> ~(n = 0)"))))),5,4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Definition of the order of a number mod n (always 0 in non-coprime case). *)
(* ------------------------------------------------------------------------- *)

let order = new_definition
 `order n a = @d. !k. (a EXP k == 1) (mod n) <=> d divides k`;;

let EXP_ITER = Miz3_inline.prove
 (`!x n. x EXP n = ITER n (\y. x * y) (1)`,
  ("@binding:Library/pocklington.ml:1579:4:EXP_ITER:0", {miz|forall x n. x EXP n = ITER n (\y. x * y) 1
proof
  let x be num;
  x EXP 0 = ITER 0 (\y. x * y) 1 [base] by ASM_REWRITE_TAC [ITER; EXP];
  now [step]
    let n be num;
    assume x EXP n = ITER n (\y. x * y) 1 [hyp];
    thus x EXP SUC n = ITER (SUC n) (\y. x * y) 1 by ASM_REWRITE_TAC [ITER; EXP], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let ORDER_DIVIDES = Miz3_inline.prove
 (`!n a d. (a EXP d == 1) (mod n) <=> order(n) a divides d`,
  ("@binding:Library/pocklington.ml:1583:4:ORDER_DIVIDES:0", {miz|forall n a d. (a EXP d == 1) (mod n) <=> order n a divides d
proof
  let n be num;
  let a be num;
  ((1 == 1) (mod n) /\
   (forall x y. (x == y) (mod n) ==> (y == x) (mod n)) /\
   (forall x y z.
        (x == y) (mod n) /\ (y == z) (mod n) ==> (x == z) (mod n)) /\
   (forall x y. (x == y) (mod n) ==> (a * x == a * y) (mod n))
   ==> (exists d. forall n'. (a EXP n' == 1) (mod n) <=> d divides n'))
  ==> (exists d. forall k. (a EXP k == 1) (mod n) <=> d divides k) [sufficient4] by (DISCH_THEN MATCH_MP_TAC THEN NUMBER_TAC);
  ((\x y. (x == y) (mod n)) 1 1 /\
   (forall x y.
        (\x y. (x == y) (mod n)) x y ==> (\x y. (x == y) (mod n)) y x) /\
   (forall x y z.
        (\x y. (x == y) (mod n)) x y /\ (\x y. (x == y) (mod n)) y z
        ==> (\x y. (x == y) (mod n)) x z) /\
   (forall x y.
        (\x y. (x == y) (mod n)) x y
        ==> (\x y. (x == y) (mod n)) ((\x. a * x) x) ((\x. a * x) y))
   ==> (exists d.
            forall n'.
                (\x y. (x == y) (mod n)) (ITER n' (\x. a * x) 1) 1 <=>
                d divides n'))
  ==> (exists d. forall k. (a EXP k == 1) (mod n) <=> d divides k) [sufficient3] by REWRITE_TAC [GSYM EXP_ITER], sufficient4;
  exists d. forall k. (a EXP k == 1) (mod n) <=> d divides k [sufficient2] by MP_TAC
    (ISPECL
       [`\x y:num. (x == y) (mod n)`;
       `\x:num. a * x`;
       `1`] ORDER_EXISTENCE_ITER), sufficient3;
  forall d.
      (a EXP d == 1) (mod n) <=>
      (@d. forall k. (a EXP k == 1) (mod n) <=> d divides k) divides d [sufficient] by CONV_TAC SELECT_CONV, sufficient2;
qed by REWRITE_TAC [order], sufficient;
|miz}));;

let ORDER = Miz3_inline.prove
 (`!n a. (a EXP (order(n) a) == 1) (mod n)`,
  ("@binding:Library/pocklington.ml:1591:4:ORDER:0", {miz|forall n a. (a EXP order n a == 1) (mod n) by REWRITE_TAC [ORDER_DIVIDES; DIVIDES_REFL];
|miz}));;

let ORDER_UNIQUE_ALT = Miz3_inline.prove
 (`!n a d. order n a = d <=> !k. (a EXP k == 1) (mod n) <=> d divides k`,
  ("@binding:Library/pocklington.ml:1595:4:ORDER_UNIQUE_ALT:0", {miz|forall n a d.
    order n a = d <=>
    (forall k. (a EXP k == 1) (mod n) <=> d divides k) by (REWRITE_TAC [ORDER_DIVIDES; GSYM DIVIDES_ANTISYM] THEN MESON_TAC [DIVIDES_REFL; DIVIDES_TRANS]);
|miz}));;

let ORDER_MINIMAL = Miz3_inline.prove
 (`!n a m. 0 < m /\ m < order(n) a ==> ~((a EXP m == 1) (mod n))`,
  ("@binding:Library/pocklington.ml:1600:4:ORDER_MINIMAL:0", {miz|forall n a m. 0 < m /\ m < order n a ==> ~(a EXP m == 1) (mod n)
proof
  now [sufficient2]
    let n a m be num;
    assume 0 < m [hyp];
    assume m < order n a [hyp2];
    assume order n a divides m [hyp3];
    thus false
    proof
      order n a <= m \/ m = 0 [fact] by MATCH_MP DIVIDES_LE, hyp3;
      order n a <= m \/ m = 0 ==> false [sufficient3] by ASM_ARITH_TAC, hyp, hyp2;
    qed by MATCH_MP_TAC, sufficient3, fact;
  end;
  forall n a m. 0 < m /\ m < order n a ==> ~(order n a divides m) [sufficient] by REPEAT STRIP_TAC, sufficient2;
qed by REWRITE_TAC [ORDER_DIVIDES], sufficient;
|miz}));;

let ORDER_WORKS = Miz3_inline.prove
 (`!n a. (a EXP (order(n) a) == 1) (mod n) /\
         !m. 0 < m /\ m < order(n) a ==> ~((a EXP m == 1) (mod n))`,
  ("@binding:Library/pocklington.ml:1605:4:ORDER_WORKS:0", {miz|!n a. ((a EXP order n a == 1) (mod n) /\
(forall m. 0 < m /\ m < order n a ==> ~(a EXP m == 1) (mod n))) by MESON_TAC [ORDER; ORDER_MINIMAL];
|miz}));;

let ORDER_1 = Miz3_inline.prove
 (`!n. order n 1 = 1`,
  ("@binding:Library/pocklington.ml:1610:4:ORDER_1:0", {miz|forall n. order n 1 = 1 by REWRITE_TAC [GSYM DIVIDES_ONE; GSYM ORDER_DIVIDES; EXP_1; CONG_REFL];
|miz}));;

let ORDER_EQ_0 = Miz3_inline.prove
 (`!n a. order(n) a = 0 <=> ~coprime(n,a)`,
  ("@binding:Library/pocklington.ml:1614:4:ORDER_EQ_0:0", {miz|forall n a. order n a = 0 <=> ~coprime (n,a) by thenl_ (then_ (then_ (REPEAT GEN_TAC) EQ_TAC) DISCH_TAC)
  [then_
     (then_
        (then_ (then_ (ONCE_REWRITE_TAC [COPRIME_SYM]) DISCH_TAC)
           (FIRST_ASSUM ((o) MP_TAC (MATCH_MP FERMAT_LITTLE))))
        (ASM_REWRITE_TAC [ORDER_DIVIDES; DIVIDES_ZERO; PHI_EQ_0]))
     (ASM_MESON_TAC [COPRIME_0; ORDER_1; ARITH_RULE `~(1 = 0)`]);
  then_
    (then_
       (then_
          (then_
             (then_
                (then_
                   (MP_TAC
                      (SPECL [`n:num`; `a:num`] ORDER))
                   (SPEC_TAC (`order n a`, `m:num`)))
                INDUCT_TAC) (REWRITE_TAC []))
          (FIRST_ASSUM
             ((o) MATCH_MP_TAC
                (MATCH_MP (TAUT `~p ==> (q ==> p) ==> q ==> r`)))))
       (REWRITE_TAC [EXP])) (CONV_TAC NUMBER_RULE)];
|miz}));;

let ORDER_EQ_1 = Miz3_inline.prove
 (`!n a. order n a = 1 <=> (a == 1) (mod n)`,
  ("@binding:Library/pocklington.ml:1627:4:ORDER_EQ_1:0", {miz|forall n a. order n a = 1 <=> (a == 1) (mod n) by (REWRITE_TAC [ORDER_UNIQUE_ALT; DIVIDES_1] THEN MESON_TAC [CONG_EXP_1; EXP_1]);
|miz}));;

let ORDER_UNIQUE_PRIME = Miz3_inline.prove
 (`!n a p.
        prime p
        ==> (order n a = p <=> ~((a == 1) (mod n)) /\ (a EXP p == 1) (mod n))`,
  ("@binding:Library/pocklington.ml:1632:4:ORDER_UNIQUE_PRIME:0", {miz|forall n a p.
    prime p
    ==> (order n a = p <=> ~(a == 1) (mod n) /\ (a EXP p == 1) (mod n))
proof
  forall n a p.
      prime p
      ==> (order n a = p <=> ~(order n a = 1) /\ order n a divides p) [sufficient2] by (REWRITE_TAC [prime] THEN MESON_TAC [NUMBER_RULE `1 divides n /\ n divides n`]);
  forall n a p.
      prime p
      ==> (order n a = p <=> ~(a == 1) (mod n) /\ order n a divides p) [sufficient] by REWRITE_TAC [GSYM ORDER_EQ_1], sufficient2;
qed by SIMP_TAC [ORDER_DIVIDES], sufficient;
|miz}));;

let ORDER_CONG = Miz3_inline.prove
 (`!n a b. (a == b) (mod n) ==> order n a = order n b`,
  ("@binding:Library/pocklington.ml:1640:4:ORDER_CONG:0", {miz|forall n a b. (a == b) (mod n) ==> order n a = order n b
proof
  let n a b be num;
  assume (a == b) (mod n) [hyp];
  now [sufficient3]
    let d be num;
    thus (forall k. (a EXP k == 1) (mod n) <=> d divides k) <=>
    (forall k. (b EXP k == 1) (mod n) <=> d divides k) by ASM_MESON_TAC [CONG_EXP; CONG_REFL; CONG_SYM; CONG_TRANS], hyp;
  end;
  (\d. forall k. (a EXP k == 1) (mod n) <=> d divides k) =
  (\d. forall k. (b EXP k == 1) (mod n) <=> d divides k) [sufficient2] by ABS_TAC, hyp, sufficient3;
  (@d. forall k. (a EXP k == 1) (mod n) <=> d divides k) =
  (@d. forall k. (b EXP k == 1) (mod n) <=> d divides k) [sufficient] by AP_TERM_TAC, sufficient2;
qed by REWRITE_TAC [order], sufficient;
|miz}));;

let ORDER_MOD = Miz3_inline.prove
 (`!p n. order p (n MOD p) = order p n`,
  ("@binding:Library/pocklington.ml:1646:4:ORDER_MOD:0", {miz|forall p n. order p (n MOD p) = order p n
proof
  let p n be num;
  (n MOD p == n) (mod p) [sufficient] by REWRITE_TAC [CONG_LMOD; CONG_REFL];
qed by MATCH_MP_TAC ORDER_CONG, sufficient;
|miz}));;

let COPRIME_ORDER = Miz3_inline.prove
 (`!n a. coprime(n,a)
         ==> order(n) a > 0 /\
            (a EXP (order(n) a) == 1) (mod n) /\
            !m. 0 < m /\ m < order(n) a ==> ~((a EXP m == 1) (mod n))`,
  ("@binding:Library/pocklington.ml:1651:4:COPRIME_ORDER:0", {miz|!n a. (coprime (n,a)
==> order n a > 0 /\
    (a EXP order n a == 1) (mod n) /\
    (forall m. 0 < m /\ m < order n a ==> ~(a EXP m == 1) (mod n))) by (SIMP_TAC [ARITH_RULE `n > 0 <=> ~(n = 0)`; ORDER_EQ_0] THEN MESON_TAC [ORDER; ORDER_MINIMAL]);
|miz}));;

let ORDER_DIVIDES_PHI = Miz3_inline.prove
 (`!a n. coprime(n,a) ==> (order n a) divides (phi n)`,
  ("@binding:Library/pocklington.ml:1659:4:ORDER_DIVIDES_PHI:0", {miz|forall a n. coprime (n,a) ==> order n a divides phi n by MESON_TAC [ORDER_DIVIDES; FERMAT_LITTLE; COPRIME_SYM];
|miz}));;

let ORDER_LE_PHI = Miz3_inline.prove
 (`!n. ~(n = 0) ==> order n a <= phi n`,
  ("@binding:Library/pocklington.ml:1663:4:ORDER_LE_PHI:0", {miz|parameter a be num;
forall n. ~(n = 0) ==> order n a <= phi n by then_
  (then_
     (then_
        (then_
           (then_
              (then_ (REPEAT STRIP_TAC)
                 (ASM_CASES_TAC `order n a = 0`))
              (ASM_REWRITE_TAC [LE_0])) (MATCH_MP_TAC DIVIDES_LE_IMP))
        (ASM_REWRITE_TAC [PHI_EQ_0])) (MATCH_MP_TAC ORDER_DIVIDES_PHI))
  (ASM_MESON_TAC [ORDER_EQ_0]);
|miz}));;

let ORDER_DIVIDES_EXPDIFF = Miz3_inline.prove
 (`!a n d e. coprime(n,a)
             ==> ((a EXP d == a EXP e) (mod n) <=> (d == e) (mod (order n a)))`,
  ("@binding:Library/pocklington.ml:1671:4:ORDER_DIVIDES_EXPDIFF:0", {miz|forall a n d e.
    coprime (n,a)
    ==> ((a EXP d == a EXP e) (mod n) <=> (d == e) (mod order n a))
proof
  forall a n d e.
      coprime (n,a) /\ e <= d
      ==> ((a EXP d == a EXP e) (mod n) <=> (d == e) (mod order n a)) [sufficient]
  proof
    let a n d e be num;
    assume coprime (n,a) /\ e <= d [hyp];
    coprime (n,a) [part] by MESON_TAC, hyp;
    e <= d [part2] by MESON_TAC, hyp;
    now [sufficient3]
      let c be num;
      thus (a EXP (e + c) == a EXP e) (mod n) <=> (e + c == e) (mod order n a)
      proof
        (a EXP c == a EXP 0) (mod n) <=> (c == 0) (mod order n a) [sufficient7] by REWRITE_TAC [EXP; CONG_0_DIVIDES; ORDER_DIVIDES];
        (a EXP e * a EXP c == a EXP e * a EXP 0) (mod n) <=>
        (e + c == e + 0) (mod order n a) [sufficient6] by ASM_SIMP_TAC
          [CONG_ADD_LCANCEL_EQ;
          COPRIME_EXP;
          ONCE_REWRITE_RULE [COPRIME_SYM] CONG_MULT_LCANCEL_EQ], part, sufficient7;
        (a EXP (e + c) == a EXP (e + 0)) (mod n) <=>
        (e + c == e + 0) (mod order n a) [sufficient5] by REWRITE_TAC [EXP_ADD], sufficient6;
        (a EXP ((e + 0) + c) == a EXP (e + 0)) (mod n) <=>
        ((e + 0) + c == e + 0) (mod order n a) [sufficient4] by REWRITE_TAC [ARITH_RULE `(e + 0) + c = e + c`], sufficient5;
      qed by SUBST1_TAC (ARITH_RULE `e = e + 0`), part, sufficient4;
    end;
    (exists d'. d = e + d')
    ==> ((a EXP d == a EXP e) (mod n) <=> (d == e) (mod order n a)) [sufficient2] by DISCH_THEN (X_CHOOSE_THEN `c:num` SUBST1_TAC), part, sufficient3;
  qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [LE_EXISTS])), part, part2, sufficient2;
qed by SUBGOAL_THEN
  `!a n d e. coprime(n,a) /\ e <= d
              ==> ((a EXP d == a EXP e) (mod n) <=> (d == e) (mod (order n a)))`
  (fun th -> MESON_TAC [th; LE_CASES; CONG_SYM]), sufficient;
|miz}));;

let ORDER_UNIQUE = Miz3_inline.prove
 (`!n a k. 0 < k /\
           (a EXP k == 1) (mod n) /\
           (!m. 0 < m /\ m < k ==> ~(a EXP m == 1) (mod n))
           ==> order n a = k`,
  ("@binding:Library/pocklington.ml:1688:4:ORDER_UNIQUE:0", {miz|!n a k. (0 < k /\
(a EXP k == 1) (mod n) /\
(forall m. 0 < m /\ m < k ==> ~(a EXP m == 1) (mod n))
==> order n a = k) by then_
  (then_
     (then_
        (then_
           (then_
              (thenl_
                 (then_
                    (then_
                       (then_
                          (then_
                             (then_
                                (then_ (REPEAT STRIP_TAC)
                                   (FIRST_X_ASSUM
                                      ((o) MP_TAC
                                         (SPEC `order n a`))))
                                (MP_TAC
                                   (ISPECL
                                      [`n:num`;
                                      `a:num`] ORDER_WORKS)))
                             (DISCH_THEN
                                (CONJUNCTS_THEN2 ASSUME_TAC
                                   ((o) MP_TAC (SPEC `k:num`)))))
                          (ASM_REWRITE_TAC []))
                       (ASM_CASES_TAC `order n a = 0`))
                    (ASM_REWRITE_TAC [])) [ALL_TAC; ASM_ARITH_TAC])
              (FIRST_X_ASSUM
                 ((o) ASSUME_TAC (GEN_REWRITE_RULE I [ORDER_EQ_0]))))
           (MP_TAC
              (ISPECL
                 [`n:num`; `a:num`; `k:num`]
                 COPRIME_REXP))) (ASM_SIMP_TAC [LE_1; LT]))
     (UNDISCH_TAC `(a EXP k == 1) (mod n)`))
  (CONV_TAC NUMBER_RULE);
|miz}));;

let ORDER_MUL_LCM = Miz3_inline.prove
 (`!m n a. coprime(m,n) ==> order (m * n) a = lcm(order m a,order n a)`,
  ("@binding:Library/pocklington.ml:1704:4:ORDER_MUL_LCM:0", {miz|forall m n a.
    coprime (m,n) ==> order (m * n) a = lcm (order m a,order n a)
proof
  let m n a be num;
  assume coprime (m,n) [hyp];
  forall k.
      (a EXP k == 1) (mod m) /\ (a EXP k == 1) (mod n) <=>
      lcm (order m a,order n a) divides k [sufficient2] by REWRITE_TAC [ORDER_DIVIDES; LCM_DIVIDES];
  forall k.
      (a EXP k == 1) (mod (m * n)) <=>
      lcm (order m a,order n a) divides k [sufficient] by ASM_SIMP_TAC
    [NUMBER_RULE
       `coprime(m,n)
      ==> ((x == y) (mod (m * n)) <=>
           (x == y) (mod m) /\ (x == y) (mod n))`], hyp, sufficient2;
qed by REWRITE_TAC [ORDER_UNIQUE_ALT], sufficient;
|miz}));;

let ORDER_EXP_GEN = Miz3_inline.prove
 (`!p a k. order p (a EXP k) =
           if k = 0 then 1 else order p a DIV gcd(order p a,k)`,
  ("@binding:Library/pocklington.ml:1713:4:ORDER_EXP_GEN:0", {miz|forall p a k.
    order p (a EXP k) =
    (if k = 0 then 1 else order p a DIV gcd (order p a,k)) by then_
  (then_
     (then_
        (then_
           (thenl_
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
                                            (then_ (REPEAT GEN_TAC)
                                               COND_CASES_TAC)
                                            (ASM_REWRITE_TAC [ORDER_1; EXP]))
                                         (ASM_CASES_TAC
                                            `order p a = 0`))
                                      [then_
                                         (ASM_REWRITE_TAC
                                            [DIV_0; ORDER_EQ_0; COPRIME_REXP])
                                         (ASM_REWRITE_TAC [GSYM ORDER_EQ_0]);
                                      ALL_TAC])
                                   (REWRITE_TAC [ORDER_UNIQUE_ALT; EXP_EXP]))
                                (X_GEN_TAC `j:num`))
                             (REWRITE_TAC [ORDER_DIVIDES]))
                          (MP_TAC
                             (NUMBER_RULE
                                `gcd(order p a,k) divides order p a`)))
                       (GEN_REWRITE_TAC LAND_CONV [divides]))
                    (ABBREV_TAC `d = gcd(order p a,k)`))
                 (ASM_CASES_TAC `d = 0`))
              [ASM_MESON_TAC [GCD_ZERO]; ALL_TAC])
           (DISCH_THEN (X_CHOOSE_TAC `e:num`)))
        (ASM_SIMP_TAC [DIV_MULT])) (REPEAT (POP_ASSUM MP_TAC)))
  (CONV_TAC NUMBER_RULE);
|miz}));;

let ORDER_EXP = Miz3_inline.prove
 (`!p a k. ~(k = 0) /\ k divides order p a
           ==> order p (a EXP k) = order p a DIV k`,
  ("@binding:Library/pocklington.ml:1731:4:ORDER_EXP:0", {miz|forall p a k.
    ~(k = 0) /\ k divides order p a
    ==> order p (a EXP k) = order p a DIV k
proof
  let p a k be num;
  assume ~(k = 0) /\ k divides order p a [hyp];
  order p a DIV gcd (order p a,k) = order p a DIV k [sufficient] by (AP_TERM_TAC THEN ASM_REWRITE_TAC [GSYM DIVIDES_GCD_RIGHT]), hyp;
qed by ASM_REWRITE_TAC [ORDER_EXP_GEN], hyp, sufficient;
|miz}));;

let ORDER_INVERSE_MOD = Miz3_inline.prove
 (`!n a. coprime(n,a) ==> order n (inverse_mod n a) = order n a`,
  ("@binding:Library/pocklington.ml:1737:4:ORDER_INVERSE_MOD:0", {miz|forall n a. coprime (n,a) ==> order n (inverse_mod n a) = order n a
proof
  let n a be num;
  assume coprime (n,a) [hyp];
  now [sufficient4]
    let d be num;
    thus (\d. forall k. (inverse_mod n a EXP k == 1) (mod n) <=> d divides k) d <=>
    (\d. forall k. (a EXP k == 1) (mod n) <=> d divides k) d
    proof
      now [sufficient8]
        let k be num;
        thus (\k. (inverse_mod n a EXP k == 1) (mod n) <=> d divides k) k <=>
        (\k. (a EXP k == 1) (mod n) <=> d divides k) k
        proof
          (inverse_mod n a * a == 1) (mod n) [sufficient14] by ASM_REWRITE_TAC [INVERSE_MOD_LMUL_EQ], hyp;
          ((inverse_mod n a * a) EXP k == 1) (mod n) [sufficient13] by MATCH_MP_TAC CONG_EXP_1, sufficient14;
          (inverse_mod n a EXP k * a EXP k == 1) (mod n) [sufficient12] by REWRITE_TAC [GSYM MULT_EXP], sufficient13;
          (inverse_mod n a EXP k == 1) (mod n) <=> (a EXP k == 1) (mod n) [sufficient11] by MATCH_MP_TAC
            (NUMBER_RULE
               `(a * b == 1) (mod n) ==> ((a == 1) (mod n) <=> (b == 1) (mod n))`), sufficient12;
          (<=>) ((inverse_mod n a EXP k == 1) (mod n)) =
          (<=>) ((a EXP k == 1) (mod n)) [sufficient10] by AP_TERM_TAC, sufficient11;
          ((inverse_mod n a EXP k == 1) (mod n) <=> d divides k) <=>
          (a EXP k == 1) (mod n) <=>
          d divides k [sufficient9] by AP_THM_TAC, hyp, sufficient10;
        qed by REWRITE_TAC [], sufficient9;
      end;
      forall x.
          (\k. (inverse_mod n a EXP k == 1) (mod n) <=> d divides k) x <=>
          (\k. (a EXP k == 1) (mod n) <=> d divides k) x [sufficient7] by X_GEN_TAC `k:num`, hyp, sufficient8;
      (\k. (inverse_mod n a EXP k == 1) (mod n) <=> d divides k) =
      (\k. (a EXP k == 1) (mod n) <=> d divides k) [sufficient6] by GEN_REWRITE_TAC I [FUN_EQ_THM], hyp, sufficient7;
      (forall k. (inverse_mod n a EXP k == 1) (mod n) <=> d divides k) <=>
      (forall k. (a EXP k == 1) (mod n) <=> d divides k) [sufficient5] by AP_TERM_TAC, sufficient6;
    qed by REWRITE_TAC [], sufficient5;
  end;
  forall x.
      (\d.
           forall k. (inverse_mod n a EXP k == 1) (mod n) <=> d divides k)
      x <=>
      (\d. forall k. (a EXP k == 1) (mod n) <=> d divides k) x [sufficient3] by X_GEN_TAC `d:num`, hyp, sufficient4;
  (\d. forall k. (inverse_mod n a EXP k == 1) (mod n) <=> d divides k) =
  (\d. forall k. (a EXP k == 1) (mod n) <=> d divides k) [sufficient2] by GEN_REWRITE_TAC I [FUN_EQ_THM], hyp, sufficient3;
  (@d. forall k. (inverse_mod n a EXP k == 1) (mod n) <=> d divides k) =
  (@d. forall k. (a EXP k == 1) (mod n) <=> d divides k) [sufficient] by AP_TERM_TAC, sufficient2;
qed by REWRITE_TAC [order], sufficient;
|miz}));;

let ORDER_MUL_DIVIDES = Miz3_inline.prove
 (`!p a b. order p (a * b) divides order p a * order p b`,
  ("@binding:Library/pocklington.ml:1749:4:ORDER_MUL_DIVIDES:0", {miz|forall p a b. order p (a * b) divides order p a * order p b
proof
  let p a b be num;
  (a EXP (order p a * order p b) == 1) (mod p) /\
  (b EXP (order p a * order p b) == 1) (mod p) [sufficient3] by (REWRITE_TAC [ORDER_DIVIDES] THEN NUMBER_TAC);
  (a EXP (order p a * order p b) * b EXP (order p a * order p b) == 1)
  (mod p) [sufficient2] by MATCH_MP_TAC CONG_MULT_1, sufficient3;
  ((a * b) EXP (order p a * order p b) == 1) (mod p) [sufficient] by REWRITE_TAC [MULT_EXP], sufficient2;
qed by REWRITE_TAC [GSYM ORDER_DIVIDES], sufficient;
|miz}));;

let ORDER_MUL_EQ = Miz3_inline.prove
 (`!p a b. coprime(order p a,order p b)
           ==> order p (a * b) = order p a * order p b`,
  ("@binding:Library/pocklington.ml:1755:4:ORDER_MUL_EQ:0", {miz|forall p a b.
    coprime (order p a,order p b)
    ==> order p (a * b) = order p a * order p b
proof
  let p a b be num;
  assume coprime (order p a,order p b) [hyp];
  (a EXP (order p b * order p (a * b)) == 1) (mod p) /\
  (b EXP (order p a * order p (a * b)) == 1) (mod p) [sufficient4]
  proof
    thus (a EXP (order p b * order p (a * b)) == 1) (mod p)
    proof
      exists y.
          (a EXP (order p b * order p (a * b)) == y) (mod p) /\
          (y == 1) (mod p) [sufficient11]
      proof
        take (a * b) EXP (order p b * order p (a * b));
        (b EXP order p b == 1) (mod p) [sufficient16] by REWRITE_TAC [ORDER_WORKS];
        (a EXP order p b == a EXP order p b * b EXP order p b) (mod p) [sufficient15] by MATCH_MP_TAC
          (NUMBER_RULE `(b == 1) (mod n) ==> (a == a * b) (mod n)`), sufficient16;
        (a EXP order p b == (a * b) EXP order p b) (mod p) [sufficient14] by REWRITE_TAC [MULT_EXP], sufficient15;
        (a EXP order p b EXP order p (a * b) ==
         (a * b) EXP order p b EXP order p (a * b))
        (mod p) [sufficient13] by MATCH_MP_TAC CONG_EXP, sufficient14;
        (a EXP (order p b * order p (a * b)) ==
         (a * b) EXP (order p b * order p (a * b)))
        (mod p) [sufficient12] by REWRITE_TAC [GSYM EXP_EXP], sufficient13;
      qed by thenl_ CONJ_TAC
        [ALL_TAC;
        then_
          (then_
             (then_
                (GEN_REWRITE_TAC ((o) ((o) RATOR_CONV LAND_CONV) RAND_CONV)
                   [MULT_SYM]) (REWRITE_TAC [GSYM EXP_EXP]))
             (MATCH_MP_TAC CONG_EXP_1)) (REWRITE_TAC [ORDER_WORKS])], hyp, sufficient12;
    qed by MATCH_MP_TAC CONG_TRANS, sufficient11;
    thus (b EXP (order p a * order p (a * b)) == 1) (mod p)
    proof
      exists y.
          (b EXP (order p a * order p (a * b)) == y) (mod p) /\
          (y == 1) (mod p) [sufficient5]
      proof
        take (a * b) EXP (order p a * order p (a * b));
        (a EXP order p a == 1) (mod p) [sufficient10] by REWRITE_TAC [ORDER_WORKS];
        (b EXP order p a == a EXP order p a * b EXP order p a) (mod p) [sufficient9] by MATCH_MP_TAC
          (NUMBER_RULE `(a == 1) (mod n) ==> (b == a * b) (mod n)`), sufficient10;
        (b EXP order p a == (a * b) EXP order p a) (mod p) [sufficient8] by REWRITE_TAC [MULT_EXP], sufficient9;
        (b EXP order p a EXP order p (a * b) ==
         (a * b) EXP order p a EXP order p (a * b))
        (mod p) [sufficient7] by MATCH_MP_TAC CONG_EXP, sufficient8;
        (b EXP (order p a * order p (a * b)) ==
         (a * b) EXP (order p a * order p (a * b)))
        (mod p) [sufficient6] by REWRITE_TAC [GSYM EXP_EXP], sufficient7;
      qed by thenl_ CONJ_TAC
        [ALL_TAC;
        then_
          (then_
             (then_
                (GEN_REWRITE_TAC ((o) ((o) RATOR_CONV LAND_CONV) RAND_CONV)
                   [MULT_SYM]) (REWRITE_TAC [GSYM EXP_EXP]))
             (MATCH_MP_TAC CONG_EXP_1)) (REWRITE_TAC [ORDER_WORKS])], hyp, sufficient6;
    qed by MATCH_MP_TAC CONG_TRANS, sufficient5;
  end;
  order p a divides order p b * order p (a * b) /\
  order p b divides order p a * order p (a * b) /\
  coprime (order p a,order p b) [sufficient3] by ASM_REWRITE_TAC [GSYM ORDER_DIVIDES], hyp, sufficient4;
  order p a * order p b divides order p (a * b) [sufficient2] by MATCH_MP_TAC
    (NUMBER_RULE
       `(a:num) divides (b * c) /\ b divides (a * c) /\ coprime(a,b)
      ==> (a * b) divides c`), sufficient3;
  order p (a * b) divides order p a * order p b /\
  order p a * order p b divides order p (a * b) [sufficient] by ASM_SIMP_TAC [ORDER_MUL_DIVIDES], hyp, sufficient2;
qed by REWRITE_TAC [GSYM DIVIDES_ANTISYM], sufficient;
|miz}));;

let ORDER_LCM_EXISTS = Miz3_inline.prove
 (`!p a b. ?c. order p c = lcm(order p a,order p b)`,
  ("@binding:Library/pocklington.ml:1778:4:ORDER_LCM_EXISTS:0", {miz|forall p a b. exists c. order p c = lcm (order p a,order p b) by then_
  (then_
     (then_
        (then_
           (then_
              (then_
                 (then_
                    (then_
                       (then_
                          (then_
                             (then_
                                (then_
                                   (then_
                                      (then_
                                         (then_
                                            (then_
                                               (then_
                                                  (then_
                                                     (thenl_
                                                        (then_
                                                           (thenl_
                                                              (then_
                                                                 (REPEAT
                                                                    GEN_TAC)
                                                                 (ASM_CASES_TAC
                                                                    `order p a = 0`))
                                                              [ASM_MESON_TAC
                                                                 [LCM_0];
                                                              ALL_TAC])
                                                           (ASM_CASES_TAC
                                                              `order p b = 0`))
                                                        [ASM_MESON_TAC
                                                           [LCM_0];
                                                        ALL_TAC])
                                                     (MP_TAC
                                                        (SPECL
                                                           [`order p a`;
                                                           `order p b`]
                                                           LCM_COPRIME_DECOMP)))
                                                  (REWRITE_TAC
                                                     [LEFT_IMP_EXISTS_THM]))
                                               (MAP_EVERY X_GEN_TAC
                                                  [`m:num`;
                                                  `n:num`]))
                                            (REWRITE_TAC
                                               [divides;
                                               IMP_CONJ;
                                               LEFT_IMP_EXISTS_THM]))
                                         (X_GEN_TAC `m':num`))
                                      DISCH_TAC)
                                   (X_GEN_TAC `n':num`))
                                DISCH_TAC) DISCH_TAC)
                          (DISCH_THEN
                             (fun th ->
                                then_ (SUBST1_TAC (SYM th))
                                  (ASSUME_TAC (SYM th)))))
                       (EXISTS_TAC `a EXP m' * b EXP n'`))
                    (SUBGOAL_THEN
                       `order p (a EXP m') = m /\ order p (b EXP n') = n`
                       (fun th -> ASM_SIMP_TAC [th; ORDER_MUL_EQ])))
                 (ASM_SIMP_TAC [ORDER_EXP_GEN])) CONJ_TAC)
           (thenl_ COND_CASES_TAC [ASM_MESON_TAC [MULT_CLAUSES]; ALL_TAC]))
        (REWRITE_TAC
           [NUMBER_RULE
              `gcd(a * b:num,a) = a /\ gcd(a * b,b) = b`]))
     (ONCE_REWRITE_TAC [MULT_SYM])) (ASM_SIMP_TAC [DIV_MULT]);
|miz}));;

let ORDER_DIVIDES_MAXIMAL = Miz3_inline.prove
 (`!p. ~(p = 1)
       ==> ?n. coprime(p,n) /\
               !m. coprime(p,m) ==> order p m divides order p n`,
  ("@binding:Library/pocklington.ml:1802:4:ORDER_DIVIDES_MAXIMAL:0", {miz|!p.
    ~(p = 1)
    ==> (?n.
             num_coprime (p,n) /\
             (!m.
                  num_coprime (p,m)
                  ==> num_divides (order p m) (order p n))) [1]
proof
  let p be num;
  assume ~(p = 1) [2];
  p = 0
  ==> (?n.
           num_coprime (p,n) /\
           (!m.
                num_coprime (p,m)
                ==> num_divides (order p m) (order p n))) [3]
  proof
    assume p = 0 [4];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [COPRIME_0; DIVIDES_REFL; UNWIND_THM2]),2,4;
  ~(p = 0)
  ==> (?n.
           num_coprime (p,n) /\
           (!m.
                num_coprime (p,m)
                ==> num_divides (order p m) (order p n))) [5]
  proof
    assume ~(p = 0) [6];
    ?x. x < p [7]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [LE_1]),2,6;
    !n.
    n < p /\ (!x'. x' < p ==> order p x' <= order p n)
    ==> num_coprime (p,n) /\
    (!m. num_coprime (p,m) ==> num_divides (order p m) (order p n)) [8]
    proof
      let n be num;
      (!x'. x' < p ==> order p x' <= order p n)
      ==> n < p
      ==> num_coprime (p,n) /\
          (!m.
               num_coprime (p,m)
               ==> num_divides (order p m) (order p n)) [9]
      proof
        assume !x'. x' < p ==> order p x' <= order p n [10];
        assume n < p [11];
        1 < p [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_ARITH_TAC),2,6,11,10;
        num_coprime (p,n)
        ==> num_coprime (p,n) /\
            (!m.
                 num_coprime (p,m)
                 ==> num_divides (order p m) (order p n)) [13]
        proof
          assume num_coprime (p,n) [14];
          !m. num_coprime (p,m) ==> num_divides (order p m) (order p n) [15]
          proof
            let m be num;
            num_coprime (p,m) ==> num_divides (order p m) (order p n) [16]
            proof
              assume num_coprime (p,m) [17];
              !q.
                  order p q = num_lcm (order p m,order p n)
                  ==> num_divides (order p m) (order p n) [18]
              proof
                let q be num;
                assume order p q = num_lcm (order p m,order p n) [19];
                (order p n <= num_lcm (order p m,order p n)
                 ==> num_lcm (order p m,order p n) = order p n)
                ==> num_divides (order p m) (order p n) [20]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LE_LCM; GSYM DIVIDES_LCM_RIGHT; ORDER_EQ_0]),2,6,11,14,17,19;
                num_lcm (order p m,order p n) <= order p n
                ==> num_divides (order p m) (order p n) [21]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP (ARITH_RULE (parse_term "a:num <= b ==> b <= a ==> a = b"))))),2,6,11,14,17,19,20;
                (q MOD p < p ==> order p (q MOD p) <= order p n)
                ==> num_divides (order p m) (order p n) [22]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ORDER_MOD; MOD_LT_EQ]),2,6,11,14,17,19,21;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "q MOD p")))),2,6,11,10,14,17,19,22;
              (?c. order p c = num_lcm (order p m,order p n))
              ==> num_divides (order p m) (order p n) [23]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "q:num"))),2,6,11,10,14,17,18;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "p:num"; parse_term "m:num"; parse_term "n:num"]
     ORDER_LCM_EXISTS)),2,6,11,10,14,17,23;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_TAC),2,6,11,10,14,16;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,6,11,10,14,15;
        (~(order p 1 = 0) ==> ~(order p n = 0))
        ==> num_coprime (p,n) /\
            (!m.
                 num_coprime (p,m)
                 ==> num_divides (order p m) (order p n)) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [ORDER_EQ_0; COPRIME_1]),2,6,11,10,13;
        order p 1 <= order p n
        ==> num_coprime (p,n) /\
            (!m.
                 num_coprime (p,m)
                 ==> num_divides (order p m) (order p n)) [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP (ARITH_RULE (parse_term "a <= b ==> ~(a = 0) ==> ~(b = 0)"))))),2,6,11,10,24;
        (1 < p ==> order p 1 <= order p n)
        ==> num_coprime (p,n) /\
            (!m.
                 num_coprime (p,m)
                 ==> num_divides (order p m) (order p n)) [26]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ANTS_TAC),2,6,11,10,12,25;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (SPEC (parse_term "1")))),2,6,11,10,26;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),2,6,9;
    (?x. x < p /\ (!x'. x' < p ==> order p x' <= order p x))
    ==> (?n.
    num_coprime (p,n) /\
    (!m. num_coprime (p,m) ==> num_divides (order p m) (order p n))) [27]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),2,6,8;
    (?m.
    m IN IMAGE (order p) {k | k < p} /\
    (!x. x IN IMAGE (order p) {k | k < p} ==> x <= m))
    ==> (?n.
    num_coprime (p,n) /\
    (!m. num_coprime (p,m) ==> num_divides (order p m) (order p n))) [28]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXISTS_IN_IMAGE; FORALL_IN_IMAGE; IN_ELIM_THM]),2,6,27;
    ((?x. x < p)
    ==> (?m.
    m IN IMAGE (order p) {k | k < p} /\
    (!x. x IN IMAGE (order p) {k | k < p} ==> x <= m)))
    ==> (?n.
    num_coprime (p,n) /\
    (!m. num_coprime (p,m) ==> num_divides (order p m) (order p n))) [29]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ANTS_TAC),2,6,7,28;
    (~({k | k < p} = {})
    ==> (?m.
    m IN IMAGE (order p) {k | k < p} /\
    (!x. x IN IMAGE (order p) {k | k < p} ==> x <= m)))
    ==> (?n.
    num_coprime (p,n) /\
    (!m. num_coprime (p,m) ==> num_divides (order p m) (order p n))) [30]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM]),2,6,29;
    ((?x. x IN IMAGE (order p) {k | k < p})
    ==> (?m.
    m IN IMAGE (order p) {k | k < p} /\
    (!x. x IN IMAGE (order p) {k | k < p} ==> x <= m)))
    ==> (?n.
    num_coprime (p,n) /\
    (!m. num_coprime (p,m) ==> num_divides (order p m) (order p n))) [31]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [MEMBER_NOT_EMPTY; IMAGE_EQ_EMPTY]),2,6,30;
    ((?x. x IN IMAGE (order p) {k | k < p}) /\
    (?M. !x. x IN IMAGE (order p) {k | k < p} ==> x <= M)
    ==> (?m.
    m IN IMAGE (order p) {k | k < p} /\
    (!x. x IN IMAGE (order p) {k | k < p} ==> x <= m)))
    ==> (?n.
    num_coprime (p,n) /\
    (!m. num_coprime (p,m) ==> num_divides (order p m) (order p n))) [32]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [GSYM num_FINITE; FINITE_IMAGE; FINITE_NUMSEG_LT]),2,6,31;
    ((?x. IMAGE (order p) {k | k < p} x) /\
    (?M. !x. IMAGE (order p) {k | k < p} x ==> x <= M)
    ==> (?m.
    IMAGE (order p) {k | k < p} m /\
    (!x. IMAGE (order p) {k | k < p} x ==> x <= m)))
    ==> (?n.
    num_coprime (p,n) /\
    (!m. num_coprime (p,m) ==> num_divides (order p m) (order p n))) [33]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [MESON [IN] (parse_term "IMAGE f s x <=> x IN IMAGE f s")]),2,6,32;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (fst
     (EQ_IMP_RULE (ISPEC (parse_term "IMAGE (order p) {k | k < p}") num_MAX)))),2,6,33;
qed
  by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "p = 0")),2,3,5;
|miz}));;

let POWER_RESIDUE_MODULO_COPRIME = Miz3_inline.prove
 (`!n a k. coprime(n,a) /\ coprime(k,phi n)
           ==> ?x. (x EXP k == a) (mod n)`,
  ("@binding:Library/pocklington.ml:1831:4:POWER_RESIDUE_MODULO_COPRIME:0", {miz|forall n a k.
    coprime (n,a) /\ coprime (k,phi n)
    ==> (exists x. (x EXP k == a) (mod n))
proof
  let n a k be num;
  assume coprime (n,a) /\ coprime (k,phi n) [hyp];
  coprime (n,a) [part] by MESON_TAC, hyp;
  coprime (k,phi n) [part2] by MESON_TAC, hyp;
  (exists x. (k * x == 1) (mod phi n))
  ==> (exists x. (x EXP k == a) (mod n)) [sufficient]
  proof
    assume exists x. (k * x == 1) (mod phi n) [given];
    consider l such that (k * l == 1) (mod phi n) [given_fact] by MESON_TAC, given;
    take a EXP l;
    order n a divides phi n [fact] by MATCH_MP ORDER_DIVIDES_PHI, part;
    (k * l == 1) (mod phi n)
    ==> order n a divides phi n
    ==> (k * l == 1) (mod order n a) [sufficient7] by NUMBER_TAC;
    order n a divides phi n ==> (k * l == 1) (mod order n a) [sufficient6] by MATCH_MP_TAC, sufficient7, given_fact;
    (k * l == 1) (mod order n a) [sufficient5] by MATCH_MP_TAC, sufficient6, fact;
    (a EXP (k * l) == a EXP 1) (mod n) [sufficient4] by ASM_SIMP_TAC [ORDER_DIVIDES_EXPDIFF], part, given_fact, sufficient5;
    (a EXP (k * l) == a) (mod n) [sufficient3] by GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1], part, given_fact, sufficient4;
    (a EXP (l * k) == a) (mod n) [sufficient2] by ONCE_REWRITE_TAC [MULT_SYM], sufficient3;
  qed by REWRITE_TAC [EXP_EXP], sufficient2;
qed by FIRST_X_ASSUM
  ((o) ((o) MP_TAC (SPEC `1`)) (MATCH_MP CONG_SOLVE)), part, part2, sufficient;
|miz}));;

let POWER_RESIDUE_MODULO_PRIME = Miz3_inline.prove
 (`!p a k. prime p /\ ~(p divides a) /\ coprime(k,p - 1)
           ==> ?x. (x EXP k == a) (mod p)`,
  ("@binding:Library/pocklington.ml:1843:4:POWER_RESIDUE_MODULO_PRIME:0", {miz|forall p a k.
    prime p /\ ~(p divides a) /\ coprime (k,p - 1)
    ==> (exists x. (x EXP k == a) (mod p))
proof
  let p a k be num;
  assume prime p /\ ~(p divides a) /\ coprime (k,p - 1) [hyp];
  coprime (p,a) /\ coprime (k,phi p) [sufficient] by ASM_SIMP_TAC [PHI_PRIME; PRIME_COPRIME_EQ], hyp;
qed by MATCH_MP_TAC POWER_RESIDUE_MODULO_COPRIME, sufficient;
|miz}));;

let INJECTIVE_EXP_MODULO = Miz3_inline.prove
 (`!n a b k.
        coprime(k,phi n) /\
        coprime(n,a) /\ coprime(n,b) /\
        (a EXP k == b EXP k) (mod n)
        ==> (a == b) (mod n)`,
  ("@binding:Library/pocklington.ml:1850:4:INJECTIVE_EXP_MODULO:0", {miz|!n a b k. (coprime (k,phi n) /\
coprime (n,a) /\
coprime (n,b) /\
(a EXP k == b EXP k) (mod n)
==> (a == b) (mod n))
proof
  let n a b k be num;
  assume coprime (k,phi n) /\
  coprime (n,a) /\
  coprime (n,b) /\
  (a EXP k == b EXP k) (mod n) [hyp];
  exists l. (k * l == 1) (mod phi n) [first] by ASM_MESON_TAC [CONG_SOLVE], hyp;
  now [second]
    let l be num;
    assume (k * l == 1) (mod phi n) [hyp2];
    thus (a == b) (mod n)
    proof
      (a EXP k EXP l == b EXP k EXP l) (mod n) [first2] by ASM_MESON_TAC [CONG_EXP], hyp, hyp2;
      (a EXP k EXP l == b EXP k EXP l) (mod n) ==> (a == b) (mod n) [second2]
      proof
        (a EXP k EXP l == a) (mod n) /\ (b EXP k EXP l == b) (mod n) [sufficient]
        proof
          thus (a EXP k EXP l == a) (mod n)
          proof
            order n a divides phi n [sufficient7] by ASM_SIMP_TAC [ORDER_DIVIDES_PHI], hyp;
            (k * l == 1) (mod order n a) [sufficient6] by FIRST_X_ASSUM
              ((o) MATCH_MP_TAC
                 (MATCH_MP
                    (NUMBER_RULE
                       `(a:num == b) (mod d) ==> e divides d ==> (a == b) (mod e)`))), hyp, hyp2, sufficient7;
            (a EXP k EXP l == a EXP 1) (mod n) [sufficient5] by ASM_SIMP_TAC [ORDER_DIVIDES_EXPDIFF; EXP_EXP], hyp, hyp2, sufficient6;
          qed by GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1], hyp, hyp2, sufficient5;
          thus (b EXP k EXP l == b) (mod n)
          proof
            order n b divides phi n [sufficient4] by ASM_SIMP_TAC [ORDER_DIVIDES_PHI], hyp;
            (k * l == 1) (mod order n b) [sufficient3] by FIRST_X_ASSUM
              ((o) MATCH_MP_TAC
                 (MATCH_MP
                    (NUMBER_RULE
                       `(a:num == b) (mod d) ==> e divides d ==> (a == b) (mod e)`))), hyp, hyp2, sufficient4;
            (b EXP k EXP l == b EXP 1) (mod n) [sufficient2] by ASM_SIMP_TAC [ORDER_DIVIDES_EXPDIFF; EXP_EXP], hyp, hyp2, sufficient3;
          qed by GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1], hyp, hyp2, sufficient2;
        end;
      qed by MATCH_MP_TAC
        (NUMBER_RULE
           `(a':num == a) (mod n) /\ (b' == b) (mod n)
          ==> (a' == b') (mod n) ==> (a == b) (mod n)`), sufficient;
    qed by SUBGOAL_THEN `(a EXP k EXP l == b EXP k EXP l) (mod n)` MP_TAC, hyp, hyp2, first2, second2;
  end;
qed by SUBGOAL_THEN `?l. (k * l == 1) (mod phi n)` STRIP_ASSUME_TAC, hyp, first, second;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Properties of primitive roots (when they exist).                          *)
(* ------------------------------------------------------------------------- *)

let PRIMITIVE_ROOT_IMP_COPRIME = Miz3_inline.prove
 (`!n g. order n g = phi n ==> n = 0 \/ coprime(n,g)`,
  ("@binding:Library/pocklington.ml:1874:4:PRIMITIVE_ROOT_IMP_COPRIME:0", {miz|forall n g. order n g = phi n ==> n = 0 \/ coprime (n,g) by MESON_TAC [ORDER_EQ_0; PHI_EQ_0];
|miz}));;

let PRIMITIVE_ROOT_IMP_PRIME = Miz3_inline.prove
 (`!p g. order p g = p - 1 ==> p = 0 \/ prime p`,
  ("@binding:Library/pocklington.ml:1878:4:PRIMITIVE_ROOT_IMP_PRIME:0", {miz|forall p g. order p g = p - 1 ==> p = 0 \/ prime p by then_
  (then_
     (then_
        (then_
           (thenl_
              (then_ (REPEAT GEN_TAC) (ASM_CASES_TAC `p = 0`))
              [ASM_REWRITE_TAC []; REWRITE_TAC [GSYM PHI_EQ_PRIME]])
           (ASM_CASES_TAC `p = 1`))
        (ASM_REWRITE_TAC [SUB_REFL; ORDER_EQ_0; COPRIME_1]))
     (MATCH_MP_TAC
        (ARITH_RULE
           `h <= p - 1 /\ g <= h ==> g = p - 1 ==> h = p - 1`)))
  (ASM_SIMP_TAC [PHI_LIMIT_STRONG; ORDER_LE_PHI]);
|miz}));;

let PRIMITIVE_ROOT_IMAGE = Miz3_inline.prove
 (`!n g. order n g = phi n
         ==> IMAGE (\i. (g EXP i) MOD n) {i | i < phi n} =
             {a | coprime(a,n) /\ a < n}`,
  ("@binding:Library/pocklington.ml:1888:4:PRIMITIVE_ROOT_IMAGE:0", {miz|!n g. (order n g = phi n
==> IMAGE (\i. g EXP i MOD n) {i | i < phi n} =
    {a | coprime (a,n) /\ a < n}) by then_
  (then_
     (thenl_
        (then_
           (then_
              (then_
                 (then_
                    (thenl_
                       (then_
                          (then_
                             (then_
                                (thenl_
                                   (then_
                                      (then_
                                         (then_
                                            (then_ (REPEAT GEN_TAC)
                                               (ASM_CASES_TAC
                                                  `n = 0`))
                                            (ASM_REWRITE_TAC
                                               [PHI_0;
                                               CONJUNCT1 LT;
                                               EMPTY_GSPEC;
                                               IMAGE_CLAUSES])) DISCH_TAC)
                                      (SUBGOAL_THEN
                                         `coprime(n:num,g)`
                                         ASSUME_TAC))
                                   [ASM_MESON_TAC [ORDER_EQ_0; PHI_EQ_0];
                                   ALL_TAC]) (MATCH_MP_TAC SUBSET_ANTISYM))
                             (MATCH_MP_TAC
                                (TAUT
                                   `p /\ (p ==> q) ==> p /\ q`)))
                          CONJ_TAC)
                       [then_
                          (then_
                             (REWRITE_TAC
                                [SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM])
                             (ASM_REWRITE_TAC
                                [COPRIME_LMOD; COPRIME_LEXP; MOD_LT_EQ]))
                          (ASM_MESON_TAC [COPRIME_SYM]);
                       DISCH_TAC])
                    (REWRITE_TAC
                       [SET_RULE
                          `t SUBSET IMAGE f s <=> !y. y IN t ==> ?x. x IN s /\ f x = y`]))
                 (W
                    ((o)
                       ((o) MP_TAC
                          (PART_MATCH ((o) lhand rand)
                             SURJECTIVE_IFF_INJECTIVE_GEN)) snd)))
              (ASM_REWRITE_TAC
                 [FINITE_NUMSEG_LT; GSYM PHI_ALT; CARD_NUMSEG_LT])) ANTS_TAC)
        [then_
           (then_
              (then_ (MATCH_MP_TAC FINITE_SUBSET)
                 (EXISTS_TAC `{i:num | i < n}`))
              (REWRITE_TAC [FINITE_NUMSEG_LT])) (SET_TAC []);
        DISCH_THEN SUBST1_TAC])
     (ASM_SIMP_TAC [IN_ELIM_THM; GSYM CONG; ORDER_DIVIDES_EXPDIFF]))
  (MESON_TAC [CONG_IMP_EQ]);
|miz}));;

let PRIMITIVE_ROOT_IMAGE_PRIME = Miz3_inline.prove
 (`!p g. order p g = p - 1
         ==> IMAGE (\i. (g EXP i) MOD p) {i | i < p - 1} =
             {a | 0 < a /\ a < p}`,
  ("@binding:Library/pocklington.ml:1915:4:PRIMITIVE_ROOT_IMAGE_PRIME:0", {miz|!p g.
    order p g = p - 1
    ==> IMAGE (\i. g EXP i MOD p) {i | i < p - 1} =
        {a | 0 < a /\ a < p} [1]
proof
  !g p.
      order p g = p - 1
      ==> IMAGE (\i. g EXP i MOD p) {i | i < p - 1} =
          {a | 0 < a /\ a < p} [2]
  proof
    let g p be num;
    assume order p g = p - 1 [3];
    p = 0 ==> IMAGE (\i. g EXP i MOD p) {i | i < p - 1} = {a | 0 < a /\ a < p} [4]
    proof
      assume p = 0 [5];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [ARITH; CONJUNCT1 LT; EMPTY_GSPEC; IMAGE_CLAUSES]),3,5;
    ~(p = 0) ==> IMAGE (\i. g EXP i MOD p) {i | i < p - 1} = {a | 0 < a /\ a < p} [6]
    proof
      assume ~(p = 0) [7];
      prime p
      ==> IMAGE (\i. g EXP i MOD p) {i | i < p - 1} =
          {a | 0 < a /\ a < p} [8]
      proof
        assume prime p [9];
        !a. (num_coprime (a,p) /\ a < p) = (0 < a /\ a < p) [10]
        proof
          let a be num;
          a < p ==> (num_coprime (a,p) /\ a < p) = (0 < a /\ a < p) [11]
          proof
            assume a < p [12];
            a = 0 ==> ~num_divides p a = (0 < a) [13]
            proof
              assume a = 0 [14];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LT_REFL; DIVIDES_0]),3,7,9,12,14;
            ~(a = 0) ==> ~num_divides p a = (0 < a) [15]
            proof
              assume ~(a = 0) [16];
              1 <= p /\ p <= a \/ a = 0 ==> F [17]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_ARITH_TAC),3,7,9,12,16;
              ~num_divides p a [18]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP DIVIDES_LE_STRONG))),3,7,9,12,16,17;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ARITH_RULE (parse_term "0 < a <=> ~(a = 0)")]),3,7,9,12,16,18;
            ~num_divides p a = (0 < a) [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "a = 0")),3,7,9,12,13,15;
            num_coprime (p,a) = (0 < a) [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [PRIME_COPRIME_EQ]),3,7,9,12,19;
            num_coprime (a,p) = (0 < a) [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COPRIME_SYM]),3,7,9,12,20;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,7,9,12,21;
          ~(a < p) ==> (num_coprime (a,p) /\ a < p) = (0 < a /\ a < p) [22]
          proof
            assume ~(a < p) [23];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),3,7,9,23;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "a:num < p")),3,7,9,11,22;
        !x. (num_coprime (x,p) /\ x < p) = (0 < x /\ x < p) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "a:num")),3,7,9,10;
        {a | num_coprime (a,p) /\ a < p} = {a | 0 < a /\ a < p} [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM]),3,7,9,24;
        IMAGE (\i. g EXP i MOD p) {i | i < p - 1} =
        {a | num_coprime (a,p) /\ a < p}
        ==> {a | num_coprime (a,p) /\ a < p} = {a | 0 < a /\ a < p} [26]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),3,7,9,25;
        (order p g = phi p
         ==> IMAGE (\i. g EXP i MOD p) {i | i < phi p} =
             {a | num_coprime (a,p) /\ a < p})
        ==> IMAGE (\i. g EXP i MOD p) {i | i < p - 1} =
            {a | 0 < a /\ a < p} [27]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [PHI_PRIME]),3,7,9,26;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (SPECL [parse_term "p:num"; parse_term "g:num"] PRIMITIVE_ROOT_IMAGE)),3,7,9,27;
      p = 0 \/ prime p
      ==> IMAGE (\i. g EXP i MOD p) {i | i < p - 1} =
          {a | 0 < a /\ a < p} [28]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,7,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP PRIMITIVE_ROOT_IMP_PRIME))),3,7,28;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "p = 0")),3,4,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let PRIMITIVE_ROOT_SURJECTIVE = Miz3_inline.prove
 (`!n g a. ~(n = 0) /\ order n g = phi n /\ coprime(a,n)
           ==> ?m. m < phi n /\ (a == g EXP m) (mod n)`,
  ("@binding:Library/pocklington.ml:1933:4:PRIMITIVE_ROOT_SURJECTIVE:0", {miz|forall n g a.
    ~(n = 0) /\ order n g = phi n /\ coprime (a,n)
    ==> (exists m. m < phi n /\ (a == g EXP m) (mod n))
proof
  let n g a be num;
  assume ~(n = 0) /\ order n g = phi n /\ coprime (a,n) [hyp];
  ~(n = 0) [part] by MESON_TAC, hyp;
  order n g = phi n [part2] by MESON_TAC, hyp;
  coprime (a,n) [part3] by MESON_TAC, hyp;
  IMAGE (\i. g EXP i MOD n) {i | i < phi n} =
  {a | coprime (a,n) /\ a < n} [fact] by MATCH_MP PRIMITIVE_ROOT_IMAGE, part2;
  (a MOD n IN {a | coprime (a,n) /\ a < n}
   ==> (exists x.
            x IN {i | i < phi n} /\ (\i. g EXP i MOD n) x = a MOD n))
  ==> (exists m. m < phi n /\ (a == g EXP m) (mod n)) [sufficient3] by (ASM_REWRITE_TAC [IN_ELIM_THM; COPRIME_LMOD; MOD_LT_EQ] THEN MESON_TAC [CONG]), part, part2, part3;
  (forall y.
       y IN {a | coprime (a,n) /\ a < n}
       ==> (exists x. x IN {i | i < phi n} /\ (\i. g EXP i MOD n) x = y))
  ==> (exists m. m < phi n /\ (a == g EXP m) (mod n)) [sufficient2] by DISCH_THEN ((o) MP_TAC (SPEC `a MOD n`)), part, part2, part3, sufficient3;
  IMAGE (\i. g EXP i MOD n) {i | i < phi n} =
  {a | coprime (a,n) /\ a < n}
  ==> (exists m. m < phi n /\ (a == g EXP m) (mod n)) [sufficient] by DISCH_THEN
    ((o) MP_TAC
       (MATCH_MP
          (SET_RULE
             `IMAGE f s = t ==> !y. y IN t ==> ?x. x IN s /\ f x = y`))), part, part2, part3, sufficient2;
qed by MATCH_MP_TAC, sufficient, fact;
|miz}));;

let PRIMITIVE_ROOT_SURJECTIVE_ALT = Miz3_inline.prove
 (`!n g a. order n g = phi n /\ coprime(a,n)
           ==> ?m. (a == g EXP m) (mod n)`,
  ("@binding:Library/pocklington.ml:1944:4:PRIMITIVE_ROOT_SURJECTIVE_ALT:0", {miz|forall n g a.
    order n g = phi n /\ coprime (a,n)
    ==> (exists m. (a == g EXP m) (mod n)) by then_
  (then_
     (thenl_ (then_ (REPEAT GEN_TAC) (ASM_CASES_TAC `n = 0`))
        [ALL_TAC; ASM_MESON_TAC [PRIMITIVE_ROOT_SURJECTIVE]])
     (ASM_SIMP_TAC [COPRIME_0; CONG_MOD_0])) (MESON_TAC [EXP]);
|miz}));;

let PRIMITIVE_ROOT_SURJECTIVE_PRIME = Miz3_inline.prove
 (`!p g a. ~(p = 0) /\ order p g = p - 1 /\ coprime(a,p)
           ==> ?m. m < p - 1 /\ (a == g EXP m) (mod p)`,
  ("@binding:Library/pocklington.ml:1951:4:PRIMITIVE_ROOT_SURJECTIVE_PRIME:0", {miz|forall p g a.
    ~(p = 0) /\ order p g = p - 1 /\ coprime (a,p)
    ==> (exists m. m < p - 1 /\ (a == g EXP m) (mod p))
proof
  let p g a be num;
  assume ~(p = 0) /\ order p g = p - 1 /\ coprime (a,p) [hyp];
  ~(p = 0) [part] by MESON_TAC, hyp;
  order p g = p - 1 [part2] by MESON_TAC, hyp;
  coprime (a,p) [part3] by MESON_TAC, hyp;
  IMAGE (\i. g EXP i MOD p) {i | i < p - 1} = {a | 0 < a /\ a < p} [fact] by MATCH_MP PRIMITIVE_ROOT_IMAGE_PRIME, part2;
  (~(p divides a) ==> (exists x. x < p - 1 /\ g EXP x MOD p = a MOD p))
  ==> (exists m. m < p - 1 /\ a MOD p = g EXP m MOD p) [sufficient5] by ASM_MESON_TAC [PRIME_COPRIME_EQ; COPRIME_SYM; PRIMITIVE_ROOT_IMP_PRIME], part, part2, part3;
  (0 < a MOD p ==> (exists x. x < p - 1 /\ g EXP x MOD p = a MOD p))
  ==> (exists m. m < p - 1 /\ (a == g EXP m) (mod p)) [sufficient4] by REWRITE_TAC
    [CONG; ARITH_RULE `0 < n <=> ~(n = 0)`; GSYM DIVIDES_MOD], sufficient5;
  (a MOD p IN {a | 0 < a /\ a < p}
   ==> (exists x.
            x IN {i | i < p - 1} /\ (\i. g EXP i MOD p) x = a MOD p))
  ==> (exists m. m < p - 1 /\ (a == g EXP m) (mod p)) [sufficient3] by ASM_REWRITE_TAC [IN_ELIM_THM; COPRIME_LMOD; MOD_LT_EQ], part, part2, part3, sufficient4;
  (forall y.
       y IN {a | 0 < a /\ a < p}
       ==> (exists x. x IN {i | i < p - 1} /\ (\i. g EXP i MOD p) x = y))
  ==> (exists m. m < p - 1 /\ (a == g EXP m) (mod p)) [sufficient2] by DISCH_THEN ((o) MP_TAC (SPEC `a MOD p`)), part, part2, part3, sufficient3;
  IMAGE (\i. g EXP i MOD p) {i | i < p - 1} = {a | 0 < a /\ a < p}
  ==> (exists m. m < p - 1 /\ (a == g EXP m) (mod p)) [sufficient] by DISCH_THEN
    ((o) MP_TAC
       (MATCH_MP
          (SET_RULE
             `IMAGE f s = t ==> !y. y IN t ==> ?x. x IN s /\ f x = y`))), part, part2, part3, sufficient2;
qed by MATCH_MP_TAC, sufficient, fact;
|miz}));;

let PRIMITIVE_ROOT_SURJECTIVE_PRIME_ALT = Miz3_inline.prove
 (`!p g a. order p g = p - 1 /\ coprime(a,p)
           ==> ?m. (a == g EXP m) (mod p)`,
  ("@binding:Library/pocklington.ml:1963:4:PRIMITIVE_ROOT_SURJECTIVE_PRIME_ALT:0", {miz|forall p g a.
    order p g = p - 1 /\ coprime (a,p)
    ==> (exists m. (a == g EXP m) (mod p)) by then_
  (then_
     (thenl_ (then_ (REPEAT GEN_TAC) (ASM_CASES_TAC `p = 0`))
        [ALL_TAC; ASM_MESON_TAC [PRIMITIVE_ROOT_SURJECTIVE_PRIME]])
     (ASM_SIMP_TAC [COPRIME_0; CONG_MOD_0])) (MESON_TAC [EXP]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Another trivial primality characterization.                               *)
(* ------------------------------------------------------------------------- *)

let PRIME_DIVISOR_SQRT = Miz3_inline.prove
 (`!n. prime(n) <=> ~(n = 1) /\ !d. d divides n /\ d EXP 2 <= n ==> (d = 1)`,
  ("@binding:Library/pocklington.ml:1974:4:PRIME_DIVISOR_SQRT:0", {miz|!n.
    prime n =
    (~(n = 1) /\ (!d. num_divides d n /\ d EXP 2 <= n ==> d = 1)) [1]
proof
  let n be num;
  n = 1
  ==> (~(n = 1) /\ (!x. num_divides x n ==> x = 1 \/ x = n)) =
      (~(n = 1) /\ (!d. num_divides d n /\ d EXP 2 <= n ==> d = 1)) [2]
  proof
    assume n = 1 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [DIVIDES_ONE]),3;
  ~(n = 1)
  ==> (~(n = 1) /\ (!x. num_divides x n ==> x = 1 \/ x = n)) =
      (~(n = 1) /\ (!d. num_divides d n /\ d EXP 2 <= n ==> d = 1)) [4]
  proof
    assume ~(n = 1) [5];
    n = 0
    ==> (!x. num_divides x n ==> x = 1 \/ x = n) =
    (!d. num_divides d n /\ d EXP 2 <= n ==> d = 1) [6]
    proof
      assume n = 0 [7];
      2 = 1 \/ 2 = 0 ==> F [8]
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [ARITH]),5,7;
      ~(!x. x = 1 \/ x = 0) [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "2")))),5,7,8;
      (0 = 0 ==> 0 = 1) ==> F [10]
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [ARITH]),5,7;
      ~(!d. d = 0 ==> d = 1) [11]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "0")))),5,7,10;
      ~(!x. x = 1 \/ x = 0) /\ ~(!d. d = 0 ==> d = 1) [12]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),5,7,9,11;
      (!x. x = 1 \/ x = 0) = (!d. d = 0 ==> d = 1) [13]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "~a /\\ ~b ==> (a <=> b)"))),5,7,12;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [DIVIDES_0; LE; EXP_EQ_0; ARITH_EQ]),5,7,13;
    ~(n = 0)
    ==> (!x. num_divides x n ==> x = 1 \/ x = n) =
    (!d. num_divides d n /\ d EXP 2 <= n ==> d = 1) [14]
    proof
      assume ~(n = 0) [15];
      (!x. num_divides x n ==> x = 1 \/ x = n)
      ==> (!d. num_divides d n /\ d EXP 2 <= n ==> d = 1) [16]
      proof
        assume !x. num_divides x n ==> x = 1 \/ x = n [17];
        !d. num_divides d n /\ d EXP 2 <= n ==> d = 1 [18]
        proof
          let d be num;
          d EXP 2 <= n ==> num_divides d n ==> d = 1 [19]
          proof
            assume d EXP 2 <= n [20];
            assume num_divides d n [21];
            d = n ==> d = 1 [22]
            proof
              assume d = n [23];
              ~(n = 1) ==> ~(n = 0) ==> 1 < n [24]
                by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),17,21,23;
              1 < n [25]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC [parse_term "~(n = 0)"; parse_term "~(n = 1)"]),5,15,17,21,23,24;
              n * 1 < n * n [26]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LT_MULT_LCANCEL]),5,15,17,21,23,25;
              ~(n EXP 2 <= n) [27]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [EXP_2; ARITH_RULE (parse_term "~(n * n <= n) <=> n * 1 < n * n")]),5,15,17,21,23,26;
              d EXP 2 <= n ==> d = 1 [28]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,15,17,21,23,27;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "d EXP 2 <= n")),5,15,17,21,20,23,28;
            ~(d = n) ==> d = 1 [29]
            proof
              assume ~(d = n) [30];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,15,17,21,20,30;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "d = n:num")),5,15,17,21,20,22,29;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),5,15,17,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "d:num")),5,15,17,18;
      (!d. num_divides d n /\ d EXP 2 <= n ==> d = 1)
      ==> (!x. num_divides x n ==> x = 1 \/ x = n) [31]
      proof
        assume !d. num_divides d n /\ d EXP 2 <= n ==> d = 1 [32];
        !d. num_divides d n ==> d = 1 \/ d = n [33]
        proof
          let d be num;
          num_divides d n ==> d = 1 \/ d = n [34]
          proof
            assume num_divides d n [35];
            !e.
                (!d'.
                     num_divides d' (d * e) /\ d' EXP 2 <= d * e
                     ==> d' = 1)
                ==> ~(d * e = 0)
                ==> ~(d * e = 1)
                ==> d = 1 \/ d = d * e [36]
            proof
              let e be num;
              assume !d'.
                         num_divides d' (d * e) /\ d' EXP 2 <= d * e
                         ==> d' = 1 [37];
              assume ~(d * e = 0) [38];
              assume ~(d * e = 1) [39];
              (d = 0 \/ d <= e) \/ e <= d \/ e = 0 [40]
                by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),39,38,37;
              d EXP 2 <= d * e \/ e EXP 2 <= d * e [41]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EXP_2; LE_MULT_LCANCEL; LE_MULT_RCANCEL]),39,38,37,40;
              d EXP 2 <= d * e ==> d = 1 \/ d = d * e [42]
              proof
                assume d EXP 2 <= d * e [43];
                (num_divides d (d * e) /\ d EXP 2 <= d * e ==> d = 1)
                ==> d = 1 \/ d = d * e [44]
                  by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [DIVIDES_RMUL; DIVIDES_LMUL; DIVIDES_REFL; MULT_CLAUSES]),39,38,43;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "d:num")))),39,38,37,43,44;
              e EXP 2 <= d * e ==> d = 1 \/ d = d * e [45]
              proof
                assume e EXP 2 <= d * e [46];
                (num_divides e (d * e) /\ e EXP 2 <= d * e ==> e = 1)
                ==> d = 1 \/ d = d * e [47]
                  by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [DIVIDES_RMUL; DIVIDES_LMUL; DIVIDES_REFL; MULT_CLAUSES]),39,38,46;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "e:num")))),39,38,37,46,47;
              d EXP 2 <= d * e \/ e EXP 2 <= d * e
              ==> d = 1 \/ d = d * e [48]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (DISCH_THEN DISJ_CASES_TAC),39,38,37,42,45;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "d EXP 2 <= d * e \\/ e EXP 2 <= d * e") MP_TAC),39,38,37,41,48;
            (?x. n = d * x) ==> d = 1 \/ d = n [49]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "e:num") SUBST_ALL_TAC)),5,15,32,36;
            num_divides d n ==> d = 1 \/ d = n [50]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [divides]),5,15,32,49;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "d divides n")),5,15,32,35,50;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),5,15,32,34;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "d:num")),5,15,32,33;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (EQ_TAC),5,15,16,31;
    (!x. num_divides x n ==> x = 1 \/ x = n) =
    (!d. num_divides d n /\ d EXP 2 <= n ==> d = 1) [51]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n = 0")),5,6,14;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [DIVIDES_ONE]),5,51;
  (~(n = 1) /\ (!x. num_divides x n ==> x = 1 \/ x = n)) =
  (~(n = 1) /\ (!d. num_divides d n /\ d EXP 2 <= n ==> d = 1)) [52]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 1")),2,4;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [prime]),52;
|miz}));;

let PRIME_PRIME_FACTOR_SQRT = Miz3_inline.prove
 (`!n. prime n <=>
       ~(n = 0) /\ ~(n = 1) /\ ~(?p. prime p /\ p divides n /\ p EXP 2 <= n)`,
  ("@binding:Library/pocklington.ml:2002:4:PRIME_PRIME_FACTOR_SQRT:0", {miz|!n.
    prime n =
    (~(n = 0) /\
     ~(n = 1) /\
     ~(?p. prime p /\ num_divides p n /\ p EXP 2 <= n)) [1]
proof
  let n be num;
  n = 1
  ==> prime n =
      (~(n = 0) /\
       ~(n = 1) /\
       ~(?p. prime p /\ num_divides p n /\ p EXP 2 <= n)) [2]
  proof
    assume n = 1 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [PRIME_1]),3;
  ~(n = 1)
  ==> prime n =
      (~(n = 0) /\
       ~(n = 1) /\
       ~(?p. prime p /\ num_divides p n /\ p EXP 2 <= n)) [4]
  proof
    assume ~(n = 1) [5];
    n = 0
    ==> prime n = (~(n = 0) /\ ~(?p. prime p /\ num_divides p n /\ p EXP 2 <= n)) [6]
    proof
      assume n = 0 [7];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [PRIME_0]),5,7;
    ~(n = 0)
    ==> prime n = (~(n = 0) /\ ~(?p. prime p /\ num_divides p n /\ p EXP 2 <= n)) [8]
    proof
      assume ~(n = 0) [9];
      ~(n = 1) /\ (!d. num_divides d n /\ d EXP 2 <= n ==> d = 1)
      ==> ~(?p. prime p /\ num_divides p n /\ p EXP 2 <= n) [10]
        by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [PRIME_1]),5,9;
      (!p. ~(prime p /\ num_divides p n /\ p EXP 2 <= n))
      ==> ~(n = 1) /\ (!d. num_divides d n /\ d EXP 2 <= n ==> d = 1) [11]
      proof
        assume !p. ~(prime p /\ num_divides p n /\ p EXP 2 <= n) [12];
        !d. num_divides d n /\ d EXP 2 <= n ==> d = 1 [13]
        proof
          let d be num;
          d EXP 2 <= n ==> num_divides d n ==> d = 1 [14]
          proof
            assume d EXP 2 <= n [15];
            assume num_divides d n [16];
            d = 1 ==> d = 1 [17]
            proof
              assume d = 1 [18];
            qed by ACCEPT_TAC,18;
            ~(d = 1) ==> d = 1 [19]
            proof
              assume ~(d = 1) [20];
              !p. num_divides p d ==> prime p ==> F [21]
              proof
                let p be num;
                assume num_divides p d [22];
                assume prime p [23];
                num_divides p n [24]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIVIDES_TRANS]),5,9,16,15,23,22;
                p <= d [25]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIVIDES_LE; DIVIDES_ZERO]),5,9,16,15,23,22;
                p EXP 2 <= d EXP 2 [26]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [num_CONV (parse_term "2"); EXP_MONO_LE; NOT_SUC]),5,9,16,15,23,22,25;
                p EXP 2 <= d EXP 2 /\ d EXP 2 <= n [27]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,9,16,15,23,22,26;
                ?n'. p EXP 2 <= n' /\ n' <= n [28]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "d EXP 2")),5,9,16,15,23,22,27;
                p EXP 2 <= n [29]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),5,9,16,15,23,22,28;
                num_divides p n /\ p EXP 2 <= n [30]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,9,16,15,23,22,24,29;
                ~(prime p /\ num_divides p n /\ p EXP 2 <= n) ==> F [31]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,9,16,15,23,22,30;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "p:num")))),5,9,12,16,15,23,22,31;
              (?p. prime p /\ num_divides p d) ==> F [32]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "p:num") STRIP_ASSUME_TAC)),5,9,12,16,15,21;
              F [33]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (MATCH_MP PRIME_FACTOR))),5,9,12,16,15,20,32;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,9,12,16,15,20,33;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "d = 1")),5,9,12,16,15,17,19;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),5,9,12,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),5,9,12,13;
      ~(?p. prime p /\ num_divides p n /\ p EXP 2 <= n)
      ==> ~(n = 1) /\ (!d. num_divides d n /\ d EXP 2 <= n ==> d = 1) [34]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NOT_EXISTS_THM]),5,9,11;
      (~(n = 1) /\ (!d. num_divides d n /\ d EXP 2 <= n ==> d = 1)) =
      ~(?p. prime p /\ num_divides p n /\ p EXP 2 <= n) [35]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (EQ_TAC),5,9,10,34;
      prime n = ~(?p. prime p /\ num_divides p n /\ p EXP 2 <= n) [36]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [PRIME_DIVISOR_SQRT]),5,9,35;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [PRIME_0]),5,9,36;
    prime n = (~(n = 0) /\ ~(?p. prime p /\ num_divides p n /\ p EXP 2 <= n)) [37]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n = 0")),5,6,8;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [PRIME_1]),5,37;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 1")),2,4;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Pocklington theorem.                                                      *)
(* ------------------------------------------------------------------------- *)

let POCKLINGTON_LEMMA = Miz3_inline.prove
 (`!a n q r.
        2 <= n /\ (n - 1 = q * r) /\
        (a EXP (n - 1) == 1) (mod n) /\
        (!p. prime(p) /\ p divides q
             ==> coprime(a EXP ((n - 1) DIV p) - 1,n))
        ==> !p. prime p /\ p divides n ==> (p == 1) (mod q)`,
  ("@binding:Library/pocklington.ml:2024:4:POCKLINGTON_LEMMA:0", {miz|!a n q r.
    2 <= n /\
    n - 1 = q * r /\
    (a EXP (n - 1) == 1) (num_mod n) /\
    (!p.
         prime p /\ num_divides p q
         ==> num_coprime (a EXP ((n - 1) DIV p) - 1,n))
    ==> (!p. prime p /\ num_divides p n ==> (p == 1) (num_mod q)) [1]
proof
  !a r n p q.
      num_divides p n
      ==> prime p
      ==> (!p.
               prime p /\ num_divides p q
               ==> num_coprime (a EXP ((n - 1) DIV p) - 1,n))
      ==> (a EXP (n - 1) == 1) (num_mod n)
      ==> n - 1 = q * r
      ==> 2 <= n
      ==> (p == 1) (num_mod q) [2]
  proof
    let a r n p q be num;
    assume num_divides p n [3];
    assume prime p [4];
    assume !p.
               prime p /\ num_divides p q
               ==> num_coprime (a EXP ((n - 1) DIV p) - 1,n) [5];
    assume (a EXP (n - 1) == 1) (num_mod n) [6];
    assume n - 1 = q * r [7];
    assume 2 <= n [8];
    !b.
    prime p
    ==> (!p'.
       prime p' /\ num_divides p' q
       ==> num_coprime (a EXP ((p * b - 1) DIV p') - 1,p * b))
    ==> p * b - 1 = q * r
    ==> 2 <= p * b
    ==> (a EXP (q * r) == 1) (num_mod (p * b))
    ==> (a EXP (q * r) == 1) (num_mod p) [9]
    proof
      let b be num;
      assume prime p [10];
      assume !p'.
                 prime p' /\ num_divides p' q
                 ==> num_coprime (a EXP ((p * b - 1) DIV p') - 1,p * b) [11];
      assume p * b - 1 = q * r [12];
      assume 2 <= p * b [13];
      (?q1 q2. a EXP (q * r) + (p * b) * q1 = 1 + (p * b) * q2)
      ==> (?q1 q2. a EXP (q * r) + p * q1 = 1 + p * q2) [14]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (MESON_TAC [MULT_AC]),13,12,11,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [cong; nat_mod]),13,12,11,10,14;
    (?x. n = p * x)
    ==> (a EXP (q * r) == 1) (num_mod n)
    ==> (a EXP (q * r) == 1) (num_mod p) [15]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "b:num") SUBST_ALL_TAC)),8,7,5,4,9;
    num_divides p n
    ==> (a EXP (q * r) == 1) (num_mod n)
    ==> (a EXP (q * r) == 1) (num_mod p) [16]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [divides]),8,7,5,4,15;
    (a EXP (q * r) == 1) (num_mod n) ==> (a EXP (q * r) == 1) (num_mod p) [17]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "p divides n")),8,7,5,4,3,16;
    (a EXP (n - 1) == 1) (num_mod n) ==> (a EXP (q * r) == 1) (num_mod p) [18]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,5,4,3,17;
    (a EXP (q * r) == 1) (num_mod p) [19]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(a EXP (n - 1) == 1) (mod n)")),8,7,6,5,4,3,18;
    (a EXP (r * q) == 1) (num_mod p) [20]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [MULT_SYM]),8,7,6,5,4,3,19;
    num_divides (order p (a EXP r)) q [21]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM ORDER_DIVIDES; EXP_EXP]),8,7,6,5,4,3,20;
    !d. q = order p (a EXP r) * d ==> order p (a EXP r) = q [22]
    proof
      let d be num;
      d = 1 ==> q = order p (a EXP r) * d ==> order p (a EXP r) = q [23]
      proof
        assume d = 1 [24];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [MULT_CLAUSES]),8,7,6,5,4,3,24;
      ~(d = 1) ==> q = order p (a EXP r) * d ==> order p (a EXP r) = q [25]
      proof
        assume ~(d = 1) [26];
        order p (a EXP r) * d = q
        ==> order p (a EXP r) = order p (a EXP r) * d [27]
        proof
          assume order p (a EXP r) * d = q [28];
          !P.
              num_divides P d
              ==> prime P
              ==> order p (a EXP r) = order p (a EXP r) * d [29]
          proof
            let P be num;
            assume num_divides P d [30];
            assume prime P [31];
            num_divides P q [32]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIVIDES_LMUL]),8,7,6,5,4,3,26,28,31,30;
            num_divides P q
            ==> order p (a EXP r) = order p (a EXP r) * d [33]
            proof
              assume num_divides P q [34];
              !s.
                  num_divides P d
                  ==> prime P
                  ==> order p (a EXP r) * d = P * s
                  ==> ~(d = 1)
                  ==> num_divides p n
                  ==> prime p
                  ==> (a EXP (n - 1) == 1) (num_mod n)
                  ==> n - 1 = (P * s) * r
                  ==> ~num_coprime (a EXP (((P * s) * r) DIV P) - 1,n) [35]
              proof
                let s be num;
                assume num_divides P d [36];
                assume prime P [37];
                assume order p (a EXP r) * d = P * s [38];
                assume ~(d = 1) [39];
                assume num_divides p n [40];
                assume prime p [41];
                assume (a EXP (n - 1) == 1) (num_mod n) [42];
                assume n - 1 = (P * s) * r [43];
                ~(P = 0) [44]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_0]),8,43,42,41,40,39,38,37,36;
                ~(P = 0)
                ==> ~num_coprime (a EXP ((P * s * r) DIV P) - 1,n) [45]
                proof
                  assume ~(P = 0) [46];
                  !t.
                      ~(P = 0)
                      ==> prime P
                      ==> order p (a EXP r) * P * t = P * s
                      ==> ~(P * t = 1)
                      ==> ~num_coprime (a EXP (s * r) - 1,n) [47]
                  proof
                    let t be num;
                    assume ~(P = 0) [48];
                    assume prime P [49];
                    assume order p (a EXP r) * P * t = P * s [50];
                    assume ~(P * t = 1) [51];
                    ~(P = 0)
                    ==> prime P
                    ==> ~(P * t = 1)
                    ==> num_divides p n
                    ==> prime p
                    ==> (a EXP (n - 1) == 1) (num_mod n)
                    ==> n - 1 = (P * order p (a EXP r) * t) * r
                    ==> ~num_coprime
                         (a EXP ((order p (a EXP r) * t) * r) - 1,n) [52]
                    proof
                      assume ~(P = 0) [53];
                      assume prime P [54];
                      assume ~(P * t = 1) [55];
                      assume num_divides p n [56];
                      assume prime p [57];
                      assume (a EXP (n - 1) == 1) (num_mod n) [58];
                      assume n - 1 = (P * order p (a EXP r) * t) * r [59];
                      (1 EXP t == 1) (num_mod p) [60]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [EXP_ONE; CONG_REFL]),8,59,58,57,56,55,54,53;
                      (a EXP r EXP order p (a EXP r) EXP t == 1 EXP t)
                      (num_mod p) /\
                      (1 EXP t == 1) (num_mod p) [61]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [CONG_EXP; ORDER]),8,59,58,57,56,55,54,53,60;
                      ?y.
                          (a EXP r EXP order p (a EXP r) EXP t == y)
                          (num_mod p) /\
                          (y == 1) (num_mod p) [62]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "1 EXP t")),8,59,58,57,56,55,54,53,61;
                      (a EXP r EXP order p (a EXP r) EXP t == 1)
                      (num_mod p) [63]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONG_TRANS),8,59,58,57,56,55,54,53,62;
                      num_divides p
                      (a EXP r EXP order p (a EXP r) EXP t - 1) [64]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONG_1_DIVIDES),8,59,58,57,56,55,54,53,63;
                      num_divides p
                      (a EXP (r * order p (a EXP r) * t) - 1) [65]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXP_MULT]),8,59,58,57,56,55,54,53,64;
                      num_divides p
                      (a EXP ((order p (a EXP r) * t) * r) - 1) [66]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [AC MULT_AC (parse_term "(d * t) * r = r * d * t")]),8,59,58,57,56,55,54,53,65;
                      num_divides p
                      (a EXP ((order p (a EXP r) * t) * r) - 1) /\
                      num_divides p n [67]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,59,58,57,56,55,54,53,66;
                      ~(p = 1) [68]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_1]),8,59,58,57,56,55,54,53;
                      (num_divides p
                       (a EXP ((order p (a EXP r) * t) * r) - 1) /\
                       num_divides p n) /\
                      ~(p = 1) [69]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),8,59,58,57,56,55,54,53,67,68;
                      (num_divides p
                       (a EXP ((order p (a EXP r) * t) * r) - 1) /\
                       num_divides p n
                       ==> p = 1)
                      ==> F [70]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_IMP]),8,59,58,57,56,55,54,53,69;
                      ~(!d.
                            num_divides d
                            (a EXP ((order p (a EXP r) * t) * r) - 1) /\
                            num_divides d n
                            ==> d = 1) [71]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "p:num")))),8,59,58,57,56,55,54,53,70;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [coprime]),8,59,58,57,56,55,54,53,71;
                    order p (a EXP r) * t = s
                    ==> ~num_coprime (a EXP (s * r) - 1,n) [72]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST_ALL_TAC SYM)),8,43,42,41,40,51,49,48,52;
                    P = 0 \/ order p (a EXP r) * t = s
                    ==> ~num_coprime (a EXP (s * r) - 1,n) [73]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,43,42,41,40,51,49,48,72;
                    P * order p (a EXP r) * t = P * s
                    ==> ~num_coprime (a EXP (s * r) - 1,n) [74]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EQ_MULT_LCANCEL]),8,43,42,41,40,51,49,48,73;
                    order p (a EXP r) * P * t = P * s
                    ==> ~num_coprime (a EXP (s * r) - 1,n) [75]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [ARITH_RULE (parse_term "(a * p * b = p * c) <=> (p * a * b = p * c)")]),8,43,42,41,40,51,49,48,74;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "order p (a EXP r) * P * t = P * s")),8,43,42,41,40,51,50,49,48,75;
                  (?x. d = P * x)
                  ==> ~num_coprime (a EXP (s * r) - 1,n) [76]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "t:num") SUBST_ALL_TAC)),8,43,42,41,40,39,38,37,46,47;
                  num_divides P d
                  ==> ~num_coprime (a EXP (s * r) - 1,n) [77]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [divides]),8,43,42,41,40,39,38,37,46,76;
                  ~num_coprime (a EXP (s * r) - 1,n) [78]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "P divides d")),8,43,42,41,40,39,38,37,36,46,77;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [DIV_MULT]),8,43,42,41,40,39,38,37,36,46,78;
                ~num_coprime (a EXP ((P * s * r) DIV P) - 1,n) [79]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(P = 0)") ASSUME_TAC),8,43,42,41,40,39,38,37,36,44,45;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM MULT_ASSOC]),8,43,42,41,40,39,38,37,36,79;
              (?x. q = P * x)
              ==> ~num_coprime (a EXP ((q * r) DIV P) - 1,n) [80]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "s:num") SUBST_ALL_TAC)),8,7,6,4,3,26,28,31,30,35;
              num_divides P q
              ==> ~num_coprime (a EXP ((q * r) DIV P) - 1,n) [81]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [divides]),8,7,6,4,3,26,28,31,30,80;
              ~num_coprime (a EXP ((q * r) DIV P) - 1,n) [82]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "P divides q")),8,7,6,4,3,26,28,31,30,34,81;
              num_coprime (a EXP ((q * r) DIV P) - 1,n)
              ==> order p (a EXP r) = q [83]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "~a ==> a ==> b"))),8,7,6,4,3,26,28,31,30,34,82;
              (prime P /\ num_divides P q
               ==> num_coprime (a EXP ((n - 1) DIV P) - 1,n))
              ==> order p (a EXP r) = order p (a EXP r) * d [84]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,4,3,26,28,31,30,34,83;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "P:num")))),8,7,6,5,4,3,26,28,31,30,34,84;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "P divides q") ASSUME_TAC),8,7,6,5,4,3,26,28,31,30,32,33;
          (?p. prime p /\ num_divides p d)
          ==> order p (a EXP r) = order p (a EXP r) * d [85]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "P:num") STRIP_ASSUME_TAC)),8,7,6,5,4,3,26,28,29;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP PRIME_FACTOR))),8,7,6,5,4,3,26,28,85;
        q = order p (a EXP r) * d
        ==> order p (a EXP r) = order p (a EXP r) * d [86]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) ASSUME_TAC SYM)),8,7,6,5,4,3,26,27;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [MULT_CLAUSES]),8,7,6,5,4,3,26,86;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "d = 1")),8,7,6,5,4,3,23,25;
    !x. q = order p (a EXP r) * x ==> order p (a EXP r) = q [87]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "d:num")),8,7,6,5,4,3,22;
    num_divides (order p (a EXP r)) q ==> order p (a EXP r) = q [88]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [divides; LEFT_IMP_EXISTS_THM]),8,7,6,5,4,3,87;
    order p (a EXP r) = q [89]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(order p (a EXP r)) divides q") MP_TAC),8,7,6,5,4,3,21,88;
    order p (a EXP r) = q ==> (p == 1) (num_mod q) [90]
    proof
      assume order p (a EXP r) = q [91];
      !d.
          ~(d = 1)
          ==> num_divides d a
          ==> num_divides d p
          ==> ~(a EXP (n - 1) == 1) (num_mod n) [92]
      proof
        let d be num;
        assume ~(d = 1) [93];
        assume num_divides d a [94];
        assume num_divides d p [95];
        d = p [96]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [prime]),8,7,5,4,3,91,95,94,93;
        ~(p = 1)
        ==> num_divides p a
        ==> num_divides p p
        ==> ~(a EXP (n - 1) == 1) (num_mod n) [97]
        proof
          assume ~(p = 1) [98];
          assume num_divides p a [99];
          assume num_divides p p [100];
          num_divides p (a * a EXP (n - 2)) [101]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [DIVIDES_RMUL]),8,7,5,4,3,91,100,99,98;
          num_divides p (a EXP SUC (n - 2)) [102]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXP]),8,7,5,4,3,91,100,99,98,101;
          num_divides p (a EXP (n - 1)) [103]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) SUBST1_TAC
     (MATCH_MP (ARITH_RULE (parse_term "2 <= n ==> (n - 1 = SUC(n - 2))"))))),8,7,5,4,3,91,100,99,98,102;
          num_divides p (a EXP (n - 1))
          ==> ~(a EXP (n - 1) == 1) (num_mod n) [104]
          proof
            assume num_divides p (a EXP (n - 1)) [105];
            ~num_divides p 1 [106]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIVIDES_ONE; PRIME_1]),8,7,5,4,3,91,100,99,98,105;
            ~num_divides p 1
            ==> ~(?q1 q2. a EXP (n - 1) + n * q1 = 1 + n * q2) [107]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIVIDES_RMUL; DIVIDES_ADD; DIVIDES_ADD_REVL]),8,7,5,4,3,91,100,99,98,105;
            ~(?q1 q2. a EXP (n - 1) + n * q1 = 1 + n * q2) [108]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(p divides 1)") MP_TAC),8,7,5,4,3,91,100,99,98,105,106,107;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [cong; nat_mod]),8,7,5,4,3,91,100,99,98,105,108;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "p divides (a EXP (n - 1))") ASSUME_TAC),8,7,5,4,3,91,100,99,98,103,104;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "d = p:num") SUBST_ALL_TAC),8,7,5,4,3,91,95,94,93,96,97;
      (?d. (num_divides d p /\ num_divides d a) /\ ~(d = 1))
      ==> ~(a EXP (n - 1) == 1) (num_mod n) [109]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:num") STRIP_ASSUME_TAC)),8,7,5,4,3,91,92;
      ~num_coprime (p,a) ==> ~(a EXP (n - 1) == 1) (num_mod n) [110]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [coprime; NOT_FORALL_THM; NOT_IMP]),8,7,5,4,3,91,109;
      (a EXP (n - 1) == 1) (num_mod n) ==> num_coprime (p,a) [111]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM]),8,7,5,4,3,91,110;
      num_coprime (p,a) [112]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(a EXP (n - 1) == 1) (mod n)")),8,7,6,5,4,3,91,111;
      num_coprime (p,a EXP r) [113]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COPRIME_EXP),8,7,6,5,4,3,91,112;
      num_coprime (a EXP r,p) [114]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COPRIME_SYM]),8,7,6,5,4,3,91,113;
      phi p = p - 1 [115]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PHI_PRIME_EQ]),8,7,6,5,4,3,91;
      !d. p - 1 = q * d ==> (p == 1) (num_mod q) [116]
      proof
        let d be num;
        (~(p = 0) ==> p + q * 0 = 1 + q * d)
        ==> (?q1 q2. p + q * q1 = 1 + q * q2) [117]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_0]),8,7,6,5,4,3,91;
        (~(p = 0) ==> p + q * 0 = 1 + q * d) ==> (p == 1) (num_mod q) [118]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [nat_mod; cong]),8,7,6,5,4,3,91,117;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP
        (ARITH_RULE
           (parse_term
              "(p - 1 = q * d) ==> ~(p = 0) ==> (p + q * 0 = 1 + q * d)"))))),8,7,6,5,4,3,91,118;
      !x. p - 1 = q * x ==> (p == 1) (num_mod q) [119]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "d:num")),8,7,6,5,4,3,91,116;
      num_divides q (p - 1) ==> (p == 1) (num_mod q) [120]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [divides; LEFT_IMP_EXISTS_THM]),8,7,6,5,4,3,91,119;
      num_divides q (phi p) ==> (p == 1) (num_mod q) [121]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "phi p = p - 1") SUBST1_TAC),8,7,6,5,4,3,91,115,120;
      (a EXP r EXP phi p == 1) (num_mod p) ==> (p == 1) (num_mod q) [122]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ORDER_DIVIDES]),8,7,6,5,4,3,91,121;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "coprime(a EXP r,p)")
  ((o) MP_TAC (MATCH_MP FERMAT_LITTLE))),8,7,6,5,4,3,91,114,122;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "order p (a EXP r) = q") ASSUME_TAC),8,7,6,5,4,3,89,90;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let POCKLINGTON = Miz3_inline.prove
 (`!a n q r.
        2 <= n /\ (n - 1 = q * r) /\ n <= q EXP 2 /\
        (a EXP (n - 1) == 1) (mod n) /\
        (!p. prime(p) /\ p divides q
             ==> coprime(a EXP ((n - 1) DIV p) - 1,n))
        ==> prime(n)`,
  ("@binding:Library/pocklington.ml:2099:4:POCKLINGTON:0", {miz|!a n q r. (2 <= n /\
n - 1 = q * r /\
n <= q EXP 2 /\
(a EXP (n - 1) == 1) (mod n) /\
(forall p.
     prime p /\ p divides q ==> coprime (a EXP ((n - 1) DIV p) - 1,n))
==> prime n)
proof
  let a n q r be num;
  assume 2 <= n /\
  n - 1 = q * r /\
  n <= q EXP 2 /\
  (a EXP (n - 1) == 1) (mod n) /\
  (forall p.
       prime p /\ p divides q ==> coprime (a EXP ((n - 1) DIV p) - 1,n)) [hyp];
  now [sufficient3]
    let p be num;
    assume prime p [hyp2];
    assume p divides n [hyp3];
    assume p EXP 2 <= n [hyp4];
    thus false
    proof
      p EXP 2 <= q EXP 2 [first] by ASM_MESON_TAC [LE_TRANS], hyp, hyp2, hyp3, hyp4;
      p EXP 2 <= q EXP 2 ==> ~(p == 1) (mod q) [second]
      proof
        2 <= p [fact] by MATCH_MP PRIME_GE_2, hyp2;
        2 <= p ==> q <= p - 1 \/ p - 1 = 0 ==> ~(p <= q) [sufficient13] by ARITH_TAC, hyp, hyp2, hyp3, hyp4;
        q <= p - 1 \/ p - 1 = 0 ==> ~(p <= q) [sufficient12] by MATCH_MP_TAC, sufficient13, fact;
        q divides p - 1 ==> ~(p <= q) [sufficient11] by DISCH_THEN ((o) MP_TAC (MATCH_MP DIVIDES_LE)), hyp, hyp2, hyp3, hyp4, sufficient12;
        (p == 1) (mod q) ==> ~(p <= q) [sufficient10] by DISCH_THEN ((o) MP_TAC (MATCH_MP CONG_1_DIVIDES)), hyp, hyp2, hyp3, hyp4, sufficient11;
        ~ ~(p == 1) (mod q) ==> ~(p <= q) [sufficient9] by REWRITE_TAC [], sufficient10;
        p <= q ==> ~(p == 1) (mod q) [sufficient8] by ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM], sufficient9;
      qed by REWRITE_TAC [num_CONV `2`; EXP_MONO_LE; NOT_SUC], sufficient8;
      ~(p == 1) (mod q) [sufficient7] by SUBGOAL_THEN `p EXP 2 <= q EXP 2` MP_TAC, hyp, hyp2, hyp3, hyp4, first, second;
      (prime p /\ p divides n ==> (p == 1) (mod q)) ==> false [sufficient6] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, sufficient7;
      ~(forall p. prime p /\ p divides n ==> (p == 1) (mod q)) [sufficient5] by DISCH_THEN ((o) MP_TAC (SPEC `p:num`)), hyp, hyp2, hyp3, hyp4, sufficient6;
      (2 <= n /\
       n - 1 = q * r /\
       (a EXP (n - 1) == 1) (mod n) /\
       (forall p.
            prime p /\ p divides q ==> coprime (a EXP ((n - 1) DIV p) - 1,n))
       ==> (forall p. prime p /\ p divides n ==> (p == 1) (mod q)))
      ==> false [sufficient4] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, sufficient5;
    qed by MP_TAC
      (SPECL
         [`a:num`;
         `n:num`;
         `q:num`;
         `r:num`] POCKLINGTON_LEMMA), hyp, hyp2, hyp3, hyp4, sufficient4;
  end;
  ~(exists p. prime p /\ p divides n /\ p EXP 2 <= n) [sufficient2] by DISCH_THEN (X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC), hyp, sufficient3;
  ~(n = 0) /\
  ~(n = 1) /\
  ~(exists p. prime p /\ p divides n /\ p EXP 2 <= n) [sufficient] by ASM_SIMP_TAC [ARITH_RULE `2 <= n ==> ~(n = 0) /\ ~(n = 1)`], hyp, sufficient2;
qed by ONCE_REWRITE_TAC [PRIME_PRIME_FACTOR_SQRT], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Variant for application, to separate the exponentiation.                  *)
(* ------------------------------------------------------------------------- *)

let POCKLINGTON_ALT = Miz3_inline.prove
 (`!a n q r.
        2 <= n /\ (n - 1 = q * r) /\ n <= q EXP 2 /\
        (a EXP (n - 1) == 1) (mod n) /\
        (!p. prime(p) /\ p divides q
             ==> ?b. (a EXP ((n - 1) DIV p) == b) (mod n) /\
                     coprime(b - 1,n))
        ==> prime(n)`,
  ("@binding:Library/pocklington.ml:2124:4:POCKLINGTON_ALT:0", {miz|!a n q r. (2 <= n /\
n - 1 = q * r /\
n <= q EXP 2 /\
(a EXP (n - 1) == 1) (mod n) /\
(forall p.
     prime p /\ p divides q
     ==> (exists b.
              (a EXP ((n - 1) DIV p) == b) (mod n) /\ coprime (b - 1,n)))
==> prime n)
proof
  let a n q r be num;
  assume 2 <= n /\
  n - 1 = q * r /\
  n <= q EXP 2 /\
  (a EXP (n - 1) == 1) (mod n) /\
  (forall p.
       prime p /\ p divides q
       ==> (exists b.
                (a EXP ((n - 1) DIV p) == b) (mod n) /\ coprime (b - 1,n))) [hyp];
  2 <= n [part] by MESON_TAC, hyp;
  n - 1 = q * r [part2] by MESON_TAC, hyp;
  n <= q EXP 2 [part3] by MESON_TAC, hyp;
  (a EXP (n - 1) == 1) (mod n) [part4] by MESON_TAC, hyp;
  forall p.
      prime p /\ p divides q
      ==> (exists b.
               (a EXP ((n - 1) DIV p) == b) (mod n) /\ coprime (b - 1,n)) [part5] by MESON_TAC, hyp;
  forall p.
      prime p /\ p divides q ==> coprime (a EXP ((q * r) DIV p) - 1,n) [sufficient3]
  proof
    let p be num;
    assume prime p /\ p divides q [hyp2];
    prime p [part6] by MESON_TAC, hyp2;
    p divides q [part7] by MESON_TAC, hyp2;
    prime p /\ p divides q
    ==> (exists b.
             (a EXP ((n - 1) DIV p) == b) (mod n) /\ coprime (b - 1,n)) [fact] by SPEC `p:num`, part5;
    now [sufficient6]
      let b be num;
      assume (a EXP ((q * r) DIV p) == b) (mod n) [hyp3];
      assume coprime (b - 1,n) [hyp4];
      thus coprime (a EXP ((q * r) DIV p) - 1,n)
      proof
        ~(a = 0) [fact2]
        proof
          now [sufficient26]
            assume a = 0 [hyp5];
            thus false
            proof
              2 <= n ==> ~(n = 1) [sufficient32] by ARITH_TAC, part2, part3, part6, part7, hyp3, hyp4, hyp5;
              ~(n = 1) [sufficient31] by MATCH_MP_TAC, sufficient32, part;
              ~(1 == 0) (mod n) [sufficient30] by REWRITE_TAC [CONG_0_DIVIDES; DIVIDES_ONE], sufficient31;
              ~(0 == 1) (mod n) [sufficient29] by ONCE_REWRITE_TAC [CONG_SYM], sufficient30;
              ~(0 EXP SUC (n - 2) == 1) (mod n) [sufficient28] by REWRITE_TAC [MULT_CLAUSES; EXP], sufficient29;
              (a EXP (n - 1) == 1) (mod n) ==> false [sufficient27] by SIMP_TAC
                [ARITH_RULE `2 <= n ==> (n - 1 = SUC(n - 2))`;
                ASSUME `a = 0`;
                ASSUME `2 <= n`], part, part2, part3, part6, part7, hyp3, hyp4, hyp5, sufficient28;
            qed by MATCH_MP_TAC, sufficient27, part4;
          end;
        qed by DISCH_TAC, part, part2, part3, part4, part6, part7, hyp3, hyp4, sufficient26;
        ~(n divides a EXP (n - 1)) [first] by ASM_MESON_TAC
          [CONG_DIVIDES; DIVIDES_ONE; ARITH_RULE `~(2 <= 1)`], part, part2, part3, part4, part6, part7, hyp4, fact2;
        ~(n divides a EXP (n - 1)) ==> ~(n divides a EXP ((q * r) DIV p)) [second]
        proof
          now [sufficient20]
            let d be num;
            thus n divides a EXP (((p * d) * r) DIV p) ==> n divides a EXP ((p * d) * r)
            proof
              ~(p = 0) [fact3] by ASM_MESON_TAC [PRIME_0], part, part2, part3, part4, part6, hyp4, fact2;
              p = SUC (p - 1) [first2]
              proof
                ~(p = 0) ==> p = SUC (p - 1) [sufficient25] by ARITH_TAC, part, part2, part3, part4, part6, hyp4, fact2;
              qed by MATCH_MP_TAC, sufficient25, fact3;
              n divides a EXP (d * r) ==> n divides a EXP (d * r) EXP SUC (p - 1) [second2] by REWRITE_TAC [EXP; DIVIDES_RMUL];
              n divides a EXP (d * r) ==> n divides a EXP (d * r) EXP p [sufficient24] by SUBGOAL_THEN `p = SUC(p - 1)` SUBST1_TAC, part, part2, part3, part4, part6, hyp4, fact2, fact3, first2, second2;
              n divides a EXP (d * r) ==> n divides a EXP ((d * r) * p) [sufficient23] by GEN_REWRITE_TAC ((o) RAND_CONV ONCE_DEPTH_CONV) [EXP_MULT], part, part2, part3, part4, part6, hyp4, fact2, fact3, sufficient24;
              n divides a EXP (d * r) ==> n divides a EXP (p * d * r) [sufficient22] by GEN_REWRITE_TAC ((o) RAND_CONV ONCE_DEPTH_CONV) [MULT_SYM], part, part2, part3, part4, part6, hyp4, fact2, fact3, sufficient23;
              n divides a EXP ((p * d * r) DIV p) ==> n divides a EXP (p * d * r) [sufficient21] by ASM_SIMP_TAC [DIV_MULT], part, part2, part3, part4, part6, hyp4, fact2, fact3, sufficient22;
            qed by REWRITE_TAC [GSYM MULT_ASSOC], sufficient21;
          end;
          (exists x. q = p * x)
          ==> n divides a EXP ((q * r) DIV p)
          ==> n divides a EXP (q * r) [sufficient19] by DISCH_THEN (X_CHOOSE_THEN `d:num` SUBST1_TAC), part, part2, part3, part4, part6, hyp4, fact2, sufficient20;
          p divides q
          ==> n divides a EXP ((q * r) DIV p)
          ==> n divides a EXP (q * r) [sufficient18] by GEN_REWRITE_TAC LAND_CONV [divides], part, part2, part3, part4, part6, hyp4, fact2, sufficient19;
          n divides a EXP ((q * r) DIV p) ==> n divides a EXP (q * r) [sufficient17] by MATCH_MP_TAC, sufficient18, part7;
        qed by ASM_REWRITE_TAC [CONTRAPOS_THM], part, part2, part3, part4, part6, part7, hyp4, fact2, sufficient17;
        ~(n divides a EXP ((q * r) DIV p)) [sufficient16] by SUBGOAL_THEN `~(n divides (a EXP (n - 1)))` MP_TAC, part, part2, part3, part4, part6, part7, hyp4, fact2, first, second;
        ~(a EXP ((q * r) DIV p) == 0) (mod n) [sufficient15] by REWRITE_TAC [CONG_0_DIVIDES], sufficient16;
        b = 0 ==> ~(a EXP ((q * r) DIV p) == b) (mod n) [sufficient14] by DISCH_THEN SUBST1_TAC, part, part2, part3, part4, part6, part7, hyp4, fact2, sufficient15;
        ~ ~(b = 0) ==> ~(a EXP ((q * r) DIV p) == b) (mod n) [sufficient13] by REWRITE_TAC [], sufficient14;
        (a EXP ((q * r) DIV p) == b) (mod n) ==> ~(b = 0) [sufficient12] by ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM], sufficient13;
        ~(b = 0) [sufficient11] by MATCH_MP_TAC, sufficient12, hyp3;
        ~(a = 0 /\ ~((q * r) DIV p = 0)) /\ ~(b = 0) [sufficient10] by ASM_REWRITE_TAC [], part, part2, part3, part4, part6, part7, hyp3, hyp4, fact2, sufficient11;
        1 <= a EXP ((q * r) DIV p) /\ 1 <= b [sufficient9] by REWRITE_TAC [ARITH_RULE `1 <= n <=> ~(n = 0)`; EXP_EQ_0], sufficient10;
        (a EXP ((q * r) DIV p) == b) (mod n) /\
        (1 == 1) (mod n) /\
        1 <= a EXP ((q * r) DIV p) /\
        1 <= b [sufficient8] by ASM_REWRITE_TAC [CONG_REFL], part, part2, part3, part4, part6, part7, hyp3, hyp4, sufficient9;
        (a EXP ((q * r) DIV p) - 1 == b - 1) (mod n) [sufficient7] by MATCH_MP_TAC CONG_SUB, sufficient8;
      qed by SUBGOAL_THEN `(a EXP ((q * r) DIV p) - 1 == b - 1) (mod n)`
        (fun th -> ASM_MESON_TAC [CONG_COPRIME; COPRIME_SYM; th]), part, part2, part3, part4, part6, part7, hyp3, hyp4, sufficient7;
    end;
    (exists b. (a EXP ((q * r) DIV p) == b) (mod n) /\ coprime (b - 1,n))
    ==> coprime (a EXP ((q * r) DIV p) - 1,n) [sufficient5] by DISCH_THEN (X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC), part, part2, part3, part4, part6, part7, sufficient6;
    (prime p /\ p divides q
     ==> (exists b.
              (a EXP ((n - 1) DIV p) == b) (mod n) /\ coprime (b - 1,n)))
    ==> coprime (a EXP ((q * r) DIV p) - 1,n) [sufficient4] by ASM_REWRITE_TAC [], part, part2, part3, part4, part6, part7, sufficient5;
  qed by MATCH_MP_TAC, sufficient4, fact;
  2 <= n /\
  n - 1 = q * r /\
  n <= q EXP 2 /\
  (a EXP (n - 1) == 1) (mod n) /\
  (forall p.
       prime p /\ p divides q ==> coprime (a EXP ((n - 1) DIV p) - 1,n)) [sufficient2] by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, sufficient3;
  exists a q r.
      2 <= n /\
      n - 1 = q * r /\
      n <= q EXP 2 /\
      (a EXP (n - 1) == 1) (mod n) /\
      (forall p.
           prime p /\ p divides q
           ==> coprime (a EXP ((n - 1) DIV p) - 1,n)) [sufficient] by MAP_EVERY EXISTS_TAC
    [`a:num`; `q:num`; `r:num`], part, part2, part3, part4, part5, sufficient2;
qed by MATCH_MP_TAC POCKLINGTON, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Prime factorizations.                                                     *)
(* ------------------------------------------------------------------------- *)

let primefact = new_definition
  `primefact ps n <=> (ITLIST (*) ps 1 = n) /\ !p. MEM p ps ==> prime(p)`;;

let PRIMEFACT = Miz3_inline.prove
 (`!n. ~(n = 0) ==> ?ps. primefact ps n`,
  ("@binding:Library/pocklington.ml:2178:4:PRIMEFACT:0", {miz|!n. ~(n = 0) ==> (?ps. primefact ps n) [1]
proof
  !n.
      (!m. m < n ==> ~(m = 0) ==> (?ps. primefact ps m))
      ==> ~(n = 0)
      ==> (?ps. primefact ps n) [2]
  proof
    let n be num;
    n = 1
    ==> (!m. m < n ==> ~(m = 0) ==> (?ps. primefact ps m))
    ==> ~(n = 0)
    ==> (?ps. primefact ps n) [3]
    proof
      assume n = 1 [4];
      ~(1 = 0)
      ==> (!m. m < 1 ==> ~(m = 0) ==> (?ps. primefact ps m))
      ==> (?ps. primefact ps 1) [5]
      proof
        assume ~(1 = 0) [6];
        assume !m. m < 1 ==> ~(m = 0) ==> (?ps. primefact ps m) [7];
        primefact [] 1 [8]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [primefact; ITLIST; MEM]),4,7,6;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "[]:num list")),4,7,6,8;
      (!m. m < 1 ==> ~(m = 0) ==> (?ps. primefact ps m))
      ==> ~(1 = 0)
      ==> (?ps. primefact ps 1) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (REPEAT DISCH_TAC),4,5;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,9;
    ~(n = 1)
    ==> (!m. m < n ==> ~(m = 0) ==> (?ps. primefact ps m))
    ==> ~(n = 0)
    ==> (?ps. primefact ps n) [10]
    proof
      assume ~(n = 1) [11];
      (!m. m < n ==> ~(m = 0) ==> (?ps. primefact ps m))
      ==> ~(n = 0)
      ==> (?ps. primefact ps n) [12]
      proof
        assume !m. m < n ==> ~(m = 0) ==> (?ps. primefact ps m) [13];
        ~(n = 0) ==> (?ps. primefact ps n) [14]
        proof
          assume ~(n = 0) [15];
          !p. num_divides p n ==> prime p ==> (?ps. primefact ps n) [16]
          proof
            let p be num;
            assume num_divides p n [17];
            assume prime p [18];
            !m.
                prime p
                ==> ~(p * m = 0)
                ==> (!m'.
                         m' < p * m
                         ==> ~(m' = 0)
                         ==> (?ps. primefact ps m'))
                ==> ~(p * m = 1)
                ==> (?ps. primefact ps (p * m)) [19]
            proof
              let m be num;
              assume prime p [20];
              assume ~(p * m = 0) [21];
              assume !m'.
                         m' < p * m
                         ==> ~(m' = 0)
                         ==> (?ps. primefact ps m') [22];
              assume ~(p * m = 1) [23];
              m = 0
              ==> ~(p * m = 0)
              ==> (m < p * m ==> ~(m = 0) ==> (?ps. primefact ps m))
              ==> (?ps. primefact ps (p * m)) [24]
              proof
                assume m = 0 [25];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [MULT_CLAUSES]),23,20,25;
              ~(m = 0)
              ==> ~(p * m = 0)
              ==> (m < p * m ==> ~(m = 0) ==> (?ps. primefact ps m))
              ==> (?ps. primefact ps (p * m)) [26]
              proof
                assume ~(m = 0) [27];
                ~(p * m = 0)
                ==> (m < p * m ==> (?ps. primefact ps m))
                ==> (?ps. primefact ps (p * m)) [28]
                proof
                  assume ~(p * m = 0) [29];
                  p = 0 ==> F [30]
                  proof
                    assume p = 0 [31];
                    prime p ==> F [32]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [PRIME_0; PRIME_1]),23,27,29,31;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "prime p")),23,20,27,29,31,32;
                  p = 1 ==> F [33]
                  proof
                    assume p = 1 [34];
                    prime p ==> F [35]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [PRIME_0; PRIME_1]),23,27,29,34;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "prime p")),23,20,27,29,34,35;
                  ~(p = 0) /\ ~(p = 1) [36]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (REPEAT STRIP_TAC),23,20,27,29,30,33;
                  1 < p [37]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "~(p = 0) /\\ ~(p = 1) ==> 1 < p"))),23,20,27,29,36;
                  !ps.
                      ITLIST (*) ps 1 = m /\ (!p. MEM p ps ==> prime p)
                      ==> (?ps.
                               ITLIST (*) ps 1 = p * m /\
                               (!p. MEM p ps ==> prime p)) [38]
                  proof
                    let ps be (num)list;
                    assume ITLIST (*) ps 1 = m /\
                           (!p. MEM p ps ==> prime p) [39];
                    !p'. p' = p \/ MEM p' ps ==> prime p' [40]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),23,20,27,29,39;
                    ITLIST (*) (CONS p ps) 1 = p * m /\
                    (!p'. MEM p' (CONS p ps) ==> prime p') [41]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MEM; ITLIST]),23,20,27,29,39,40;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "CONS (p:num) ps")),23,20,27,29,39,41;
                  (?ps.
                       ITLIST (*) ps 1 = m /\
                       (!p. MEM p ps ==> prime p))
                  ==> (?ps.
                           ITLIST (*) ps 1 = p * m /\
                           (!p. MEM p ps ==> prime p)) [42]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "ps:num list") ASSUME_TAC)),23,20,27,29,38;
                  (?ps. primefact ps m) ==> (?ps. primefact ps (p * m)) [43]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [primefact]),23,20,27,29,42;
                  (1 < p ==> (?ps. primefact ps m))
                  ==> (?ps. primefact ps (p * m)) [44]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "1 < p") (fun th -> REWRITE_TAC [th])),23,20,27,29,37,43;
                  (1 * m < p * m ==> (?ps. primefact ps m))
                  ==> (?ps. primefact ps (p * m)) [45]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LT_MULT_RCANCEL]),23,20,27,29,44;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC (funpow 3 LAND_CONV) [ARITH_RULE (parse_term "n = 1 * n")]),23,20,27,29,45;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES]),23,20,27,28;
              ~(p * m = 0)
              ==> (m < p * m ==> ~(m = 0) ==> (?ps. primefact ps m))
              ==> (?ps. primefact ps (p * m)) [46]
                by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "m = 0")),23,20,24,26;
              (m < p * m ==> ~(m = 0) ==> (?ps. primefact ps m))
              ==> (?ps. primefact ps (p * m)) [47]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(p * m = 0)")),23,21,20,46;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "m:num")))),23,22,21,20,47;
            (?x. n = p * x) ==> (?ps. primefact ps n) [48]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "m:num") SUBST_ALL_TAC)),11,13,15,18,19;
            num_divides p n ==> (?ps. primefact ps n) [49]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [divides]),11,13,15,18,48;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "p divides n")),11,13,15,18,17,49;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "p:num") STRIP_ASSUME_TAC)
     (MATCH_MP PRIME_FACTOR))),11,13,15,16;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),11,13,14;
    qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),11,12;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 1")),3,10;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC num_WF),2;
|miz}));;

let PRIMAFACT_CONTAINS = Miz3_inline.prove
 (`!ps n. primefact ps n ==> !p. prime p /\ p divides n ==> MEM p ps`,
  ("@binding:Library/pocklington.ml:2203:4:PRIMAFACT_CONTAINS:0", {miz|forall ps n.
    primefact ps n ==> (forall p. prime p /\ p divides n ==> MEM p ps) by then_
  (then_
     (then_
        (then_
           (then_
              (thenl_
                 (then_
                    (then_
                       (then_
                          (then_
                             (then_
                                (then_ (REPEAT GEN_TAC)
                                   (REWRITE_TAC [primefact]))
                                (DISCH_THEN
                                   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))
                             (POP_ASSUM ((o) SUBST1_TAC SYM)))
                          (SPEC_TAC
                             (`ps:num list`,
                               `ps:num list`))) LIST_INDUCT_TAC)
                    (REWRITE_TAC [ITLIST; MEM]))
                 [ASM_MESON_TAC [DIVIDES_ONE; PRIME_1]; ALL_TAC]) STRIP_TAC)
           GEN_TAC)
        (DISCH_THEN (fun th -> then_ (ASSUME_TAC (CONJUNCT1 th)) (MP_TAC th))))
     (DISCH_THEN ((o) DISJ_CASES_TAC (MATCH_MP PRIME_DIVPROD))))
  (ASM_MESON_TAC [prime; PRIME_1]);
|miz}));;

let PRIMEFACT_VARIANT = Miz3_inline.prove
 (`!ps n. primefact ps n <=> (ITLIST (*) ps 1 = n) /\ ALL prime ps`,
  ("@binding:Library/pocklington.ml:2216:4:PRIMEFACT_VARIANT:0", {miz|forall ps n. primefact ps n <=> ITLIST (*) ps 1 = n /\ ALL prime ps
proof
  let ps be (num)list;
  let n be num;
  ((forall p. MEM p [] ==> prime p) <=> ALL prime []) [base] by ASM_REWRITE_TAC [MEM; ALL];
  now [step]
    let h be num;
    let t be (num)list;
    assume (forall p. MEM p t ==> prime p) <=> ALL prime t [hyp];
    thus (forall p. MEM p (CONS h t) ==> prime p) <=> ALL prime (CONS h t) by (ASM_REWRITE_TAC [MEM; ALL] THEN ASM_MESON_TAC []), hyp;
  end;
  forall ps. (forall p. MEM p ps ==> prime p) <=> ALL prime ps [sufficient3] by LIST_INDUCT_TAC, base, step;
  (forall p. MEM p ps ==> prime p) <=> ALL prime ps [sufficient2] by SPEC_TAC (`ps:num list`, `ps:num list`), sufficient3;
  ITLIST (*) ps 1 = n /\ (forall p. MEM p ps ==> prime p) <=>
  ITLIST (*) ps 1 = n /\ ALL prime ps [sufficient] by AP_TERM_TAC, sufficient2;
qed by REWRITE_TAC [primefact], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Variant of Lucas theorem.                                                 *)
(* ------------------------------------------------------------------------- *)

let LUCAS_PRIMEFACT = Miz3_inline.prove
 (`2 <= n /\
   (a EXP (n - 1) == 1) (mod n) /\
   (ITLIST (*) ps 1 = n - 1) /\
   ALL (\p. prime p /\ ~(a EXP ((n - 1) DIV p) == 1) (mod n)) ps
   ==> prime n`,
  ("@binding:Library/pocklington.ml:2226:4:LUCAS_PRIMEFACT:0", {miz|parameter a n be num;
parameter ps be (num)list;
2 <= n /\
(a EXP (n - 1) == 1) (mod n) /\
ITLIST (*) ps 1 = n - 1 /\
ALL (\p. prime p /\ ~(a EXP ((n - 1) DIV p) == 1) (mod n)) ps
==> prime n
proof
  assume 2 <= n /\
  (a EXP (n - 1) == 1) (mod n) /\
  ITLIST (*) ps 1 = n - 1 /\
  ALL (\p. prime p /\ ~(a EXP ((n - 1) DIV p) == 1) (mod n)) ps [hyp];
  primefact ps (n - 1) [first]
  proof
    exists P. (forall x. MEM x ps /\ P x ==> prime x) /\ ALL P ps [sufficient5]
    proof
      take \p. prime p /\ ~(a EXP ((n - 1) DIV p) == 1) (mod n);
    qed by ASM_SIMP_TAC [], hyp;
    ALL prime ps [sufficient4] by MATCH_MP_TAC ALL_IMP, sufficient5;
  qed by ASM_REWRITE_TAC [PRIMEFACT_VARIANT], hyp, sufficient4;
  primefact ps (n - 1)
  ==> (forall p.
           prime p /\ p divides n - 1
           ==> ~(a EXP ((n - 1) DIV p) == 1) (mod n)) [second]
  proof
    now [sufficient6]
      assume forall p. prime p /\ p divides n - 1 ==> MEM p ps [hyp2];
      thus forall p.
          prime p /\ p divides n - 1
          ==> ~(a EXP ((n - 1) DIV p) == 1) (mod n)
      proof
        let p be num;
        ALL (\p. prime p /\ ~(a EXP ((n - 1) DIV p) == 1) (mod n)) []
        ==> MEM p []
        ==> ~(a EXP ((n - 1) DIV p) == 1) (mod n) [base] by SIMP_TAC [ALL; MEM];
        now [step]
          let h be num;
          let t be (num)list;
          assume ALL (\p. prime p /\ ~(a EXP ((n - 1) DIV p) == 1) (mod n)) t
          ==> MEM p t
          ==> ~(a EXP ((n - 1) DIV p) == 1) (mod n) [hyp3];
          thus ALL (\p. prime p /\ ~(a EXP ((n - 1) DIV p) == 1) (mod n)) (CONS h t)
          ==> MEM p (CONS h t)
          ==> ~(a EXP ((n - 1) DIV p) == 1) (mod n) by (SIMP_TAC [ALL; MEM] THEN ASM_MESON_TAC []), hyp, hyp2, hyp3;
        end;
        forall ps.
            ALL (\p. prime p /\ ~(a EXP ((n - 1) DIV p) == 1) (mod n)) ps
            ==> MEM p ps
            ==> ~(a EXP ((n - 1) DIV p) == 1) (mod n) [sufficient9] by LIST_INDUCT_TAC, base, step;
        ALL (\p. prime p /\ ~(a EXP ((n - 1) DIV p) == 1) (mod n)) ps
        ==> MEM p ps
        ==> ~(a EXP ((n - 1) DIV p) == 1) (mod n) [sufficient8] by SPEC_TAC (`ps:num list`, `ps:num list`), hyp, hyp2, sufficient9;
        MEM p ps ==> ~(a EXP ((n - 1) DIV p) == 1) (mod n) [sufficient7] by MATCH_MP_TAC, sufficient8, hyp;
      qed by DISCH_THEN (ANTE_RES_THEN MP_TAC), hyp, hyp2, sufficient7;
    end;
  qed by DISCH_THEN ((o) ASSUME_TAC (MATCH_MP PRIMAFACT_CONTAINS)), hyp, sufficient6;
  forall p.
      prime p /\ p divides n - 1
      ==> ~(a EXP ((n - 1) DIV p) == 1) (mod n) [sufficient3] by SUBGOAL_THEN `primefact ps (n - 1)` MP_TAC, hyp, first, second;
  2 <= n /\
  (a EXP (n - 1) == 1) (mod n) /\
  (forall p.
       prime p /\ p divides n - 1
       ==> ~(a EXP ((n - 1) DIV p) == 1) (mod n)) [sufficient2] by ASM_REWRITE_TAC [], hyp, sufficient3;
  exists a.
      2 <= n /\
      (a EXP (n - 1) == 1) (mod n) /\
      (forall p.
           prime p /\ p divides n - 1
           ==> ~(a EXP ((n - 1) DIV p) == 1) (mod n)) [sufficient] by EXISTS_TAC `a:num`, hyp, sufficient2;
qed by MATCH_MP_TAC LUCAS, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Variant of Pocklington theorem.                                           *)
(* ------------------------------------------------------------------------- *)

let POCKLINGTON_PRIMEFACT = Miz3_inline.prove
 (`2 <= n /\ (q * r = n - 1) /\ n <= q * q
   ==> ((a EXP r) MOD n = b)
       ==> (ITLIST (*) ps 1 = q)
           ==> ((b EXP q) MOD n = 1)
               ==> ALL (\p. prime p /\
                            coprime((b EXP (q DIV p)) MOD n - 1,n)) ps
                   ==> prime n`,
  ("@binding:Library/pocklington.ml:2248:4:POCKLINGTON_PRIMEFACT:0", {miz|parameter a r b q n be num;
parameter ps be (num)list;
2 <= n /\ q * r = n - 1 /\ n <= q * q
==> a EXP r MOD n = b
==> ITLIST (*) ps 1 = q
==> b EXP q MOD n = 1
==> ALL (\p. prime p /\ num_coprime (b EXP (q DIV p) MOD n - 1,n)) ps
==> prime n [1]
proof
  ALL (\p. prime p /\ num_coprime (a EXP (q DIV p * r) MOD n - 1,n)) ps
  ==> a EXP (n - 1) MOD n = 1
  ==> ITLIST (*) ps 1 = q
  ==> n <= q * q
  ==> q * r = n - 1
  ==> 2 <= n
  ==> prime n [2]
  proof
    assume ALL
           (\p.
                prime p /\
                num_coprime (a EXP (q DIV p * r) MOD n - 1,n))
           ps [3];
    assume a EXP (n - 1) MOD n = 1 [4];
    assume ITLIST (*) ps 1 = q [5];
    assume n <= q * q [6];
    assume q * r = n - 1 [7];
    assume 2 <= n [8];
    1 < n
    ==> a EXP (n - 1) = a EXP (n - 1) DIV n * n + 1
    ==> (a EXP (n - 1) == 1) (num_mod n) [9]
    proof
      assume 1 < n [10];
      assume a EXP (n - 1) = a EXP (n - 1) DIV n * n + 1 [11];
      !Q.
          a EXP (n - 1) DIV n = Q
          ==> 1 < n
          ==> a EXP (n - 1) = Q * n + 1
          ==> (a EXP (n - 1) == 1) (num_mod n) [12]
      proof
        let Q be num;
        assume a EXP (n - 1) DIV n = Q [13];
        assume 1 < n [14];
        assume a EXP (n - 1) = Q * n + 1 [15];
        (Q * n + 1) + n * 0 = 1 + n * Q [16]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),8,7,6,5,4,3,15,14,13;
        ?q1 q2. (Q * n + 1) + n * q1 = 1 + n * q2 [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "0"; parse_term "Q:num"]),8,7,6,5,4,3,15,14,13,16;
        (Q * n + 1 == 1) (num_mod n) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [cong; nat_mod]),8,7,6,5,4,3,15,14,13,17;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_ASM_REWRITE_TAC []),8,7,6,5,4,3,15,14,13,18;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "Q = a EXP (n - 1) DIV n")),8,7,6,5,4,3,11,10,12;
    a EXP (n - 1) = a EXP (n - 1) DIV n * n + 1 /\ 1 < n
    ==> (a EXP (n - 1) == 1) (num_mod n) [19]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),8,7,6,5,4,3,9;
    (~(n = 0)
    ==> a EXP (n - 1) = a EXP (n - 1) DIV n * n + a EXP (n - 1) MOD n /\
    a EXP (n - 1) MOD n < n)
    ==> (a EXP (n - 1) == 1) (num_mod n) [20]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "2 <= n ==> ~(n = 0)")]),8,7,6,5,4,3,19;
    (a EXP (n - 1) == 1) (num_mod n) [21]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPECL [parse_term "a EXP (n - 1)"; parse_term "n:num"] DIVISION)),8,7,6,5,4,3,20;
    (!x.
    MEM x ps /\
    (\p. prime p /\ num_coprime (a EXP (q DIV p * r) MOD n - 1,n)) x
    ==> prime x) /\
    ALL (\p. prime p /\ num_coprime (a EXP (q DIV p * r) MOD n - 1,n)) ps [22]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [])),8,7,6,5,4,3;
    ?P. (!x. MEM x ps /\ P x ==> prime x) /\ ALL P ps [23]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term "\\p. prime p /\\ coprime(a EXP (q DIV p * r) MOD n - 1,n)")),8,7,6,5,4,3,22;
    ALL prime ps [24]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ALL_IMP),8,7,6,5,4,3,23;
    primefact ps q [25]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [PRIMEFACT_VARIANT]),8,7,6,5,4,3,24;
    (!p. prime p /\ num_divides p q ==> MEM p ps)
    ==> (!p.
    prime p /\ num_divides p q
    ==> num_coprime (a EXP ((n - 1) DIV p) - 1,n)) [26]
    proof
      assume !p. prime p /\ num_divides p q ==> MEM p ps [27];
      !p.
          prime p /\ num_divides p q
          ==> num_coprime (a EXP ((n - 1) DIV p) - 1,n) [28]
      proof
        let p be num;
        num_divides p q
        ==> prime p
        ==> prime p /\ num_divides p q
        ==> num_coprime (a EXP ((n - 1) DIV p) - 1,n) [29]
        proof
          assume num_divides p q [30];
          assume prime p [31];
          num_divides p q
          ==> prime p
          ==> (!p. prime p /\ num_divides p q ==> MEM p ps)
          ==> (!x.
                   MEM x ps
                   ==> prime x /\
                       num_coprime (a EXP (q DIV x * r) MOD n - 1,n))
          ==> MEM p ps
          ==> num_coprime (a EXP ((n - 1) DIV p) - 1,n) [32]
          proof
            assume num_divides p q [33];
            assume prime p [34];
            assume !p. prime p /\ num_divides p q ==> MEM p ps [35];
            assume !x.
                       MEM x ps
                       ==> prime x /\
                           num_coprime
                           (a EXP (q DIV x * r) MOD n - 1,n) [36];
            ~(p = 0) [37]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_0]),8,7,6,5,4,36,35,34,33,34;
            ~(p = 0)
            ==> num_coprime (n,a EXP (q DIV p * r) MOD n - 1) =
                num_coprime (n,a EXP ((n - 1) DIV p) - 1) [38]
            proof
              assume ~(p = 0) [39];
              !d.
                  ~(p = 0)
                  ==> prime p
                  ==> prime p
                  ==> (!p'.
                           prime p' /\ num_divides p' (p * d)
                           ==> MEM p' ps)
                  ==> (!x.
                           MEM x ps
                           ==> prime x /\
                               num_coprime
                               (a EXP ((p * d) DIV x * r) MOD n - 1,n))
                  ==> a EXP (n - 1) MOD n = 1
                  ==> ITLIST (*) ps 1 = p * d
                  ==> n <= (p * d) * p * d
                  ==> (p * d) * r = n - 1
                  ==> (p * d) DIV p * r = (n - 1) DIV p [40]
              proof
                let d be num;
                assume ~(p = 0) [41];
                assume prime p [42];
                assume prime p [43];
                assume !p'.
                           prime p' /\ num_divides p' (p * d)
                           ==> MEM p' ps [44];
                assume !x.
                           MEM x ps
                           ==> prime x /\
                               num_coprime
                               (a EXP ((p * d) DIV x * r) MOD n - 1,n) [45];
                assume a EXP (n - 1) MOD n = 1 [46];
                assume ITLIST (*) ps 1 = p * d [47];
                assume n <= (p * d) * p * d [48];
                assume (p * d) * r = n - 1 [49];
                (p * d) DIV p * r = ((p * d) * r) DIV p [50]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [DIV_MULT; GSYM MULT_ASSOC]),8,48,47,46,45,44,43,43,41;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_THEN (parse_term "(p * d) * r = n - 1") ((o) SUBST1_TAC SYM)),8,49,48,47,46,45,44,43,43,41,50;
              (?x. q = p * x) ==> q DIV p * r = (n - 1) DIV p [51]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:num") SUBST_ALL_TAC)),8,7,6,5,4,36,35,34,34,39,40;
              num_divides p q ==> q DIV p * r = (n - 1) DIV p [52]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [divides]),8,7,6,5,4,36,35,34,34,39,51;
              q DIV p * r = (n - 1) DIV p [53]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "p divides q")),8,7,6,5,4,36,35,34,33,34,39,52;
              !s. a EXP ((n - 1) DIV p) = s * n ==> F [54]
              proof
                let s be num;
                !d. ((p * d) * r) DIV p * p = (p * d) * r [55]
                proof
                  let d be num;
                  (p * d * r) DIV p * p = p * d * r [56]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIV_MULT; MULT_AC; PRIME_0]),8,7,6,5,4,36,35,34,34,39;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM MULT_ASSOC]),8,7,6,5,4,36,35,34,34,39,56;
                (?x. q = p * x) ==> (q * r) DIV p * p = q * r [57]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:num") SUBST1_TAC)),8,7,6,5,4,36,35,34,34,39,55;
                num_divides p q ==> (q * r) DIV p * p = q * r [58]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [divides]),8,7,6,5,4,36,35,34,34,39,57;
                (q * r) DIV p * p = q * r [59]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "p divides q")),8,7,6,5,4,36,35,34,33,34,39,58;
                (n - 1) DIV p * p = n - 1 [60]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBST1_TAC (SYM (ASSUME (parse_term "q * r = n - 1")))),8,7,6,5,4,36,35,34,33,34,39,59;
                ~(1 = 0) [61]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [ARITH_EQ]),8,7,6,5,4,36,35,34,33,34,39;
                ~(1 = (n * s * (n * s) EXP (p - 1)) MOD n) [62]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [MOD_MULT; ARITH_RULE (parse_term "2 <= n ==> ~(n = 0)")]),8,7,6,5,4,36,35,34,33,34,39,61;
                ~(1 = (n * s) EXP SUC (p - 1) MOD n) [63]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXP; GSYM MULT_ASSOC]),8,7,6,5,4,36,35,34,33,34,39,62;
                ~(1 = (s * n) EXP SUC (p - 1) MOD n) [64]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [MULT_SYM]),8,7,6,5,4,36,35,34,33,34,39,63;
                ~(1 = (s * n) EXP p MOD n) [65]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) SUBST1_TAC
     (MATCH_MP (ARITH_RULE (parse_term "~(p = 0) ==> (p = SUC(p - 1))"))))),8,7,6,5,4,36,35,34,33,34,39,64;
                a EXP (n - 1) MOD n = (s * n) EXP p MOD n ==> F [66]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,36,35,34,33,34,39,65;
                ~(a EXP (n - 1) = (s * n) EXP p) [67] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (C AP_THM (parse_term "n:num")))
     (AP_TERM (parse_term "(MOD)")))),8,7,6,5,4,36,35,34,33,34,39,66;
                ~(a EXP ((n - 1) DIV p * p) = (s * n) EXP p) [68]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(n - 1) DIV p * p = n - 1") SUBST1_TAC),8,7,6,5,4,36,35,34,33,34,39,60,67;
                a EXP ((n - 1) DIV p) EXP p = (s * n) EXP p ==> F [69]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXP_EXP]),8,7,6,5,4,36,35,34,33,34,39,68;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (C AP_THM (parse_term "p:num")))
     (AP_TERM (parse_term "(EXP)")))),8,7,6,5,4,36,35,34,33,34,39,69;
              ~(?q. a EXP ((n - 1) DIV p) = q * n) [70]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "s:num") MP_TAC)),8,7,6,5,4,36,35,34,33,34,39,54;
              ~(a EXP ((n - 1) DIV p) MOD n = 0) [71]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [MOD_EQ_0; ARITH_RULE (parse_term "2 <= n ==> ~(n = 0)")]),8,7,6,5,4,36,35,34,33,34,39,70;
              a EXP ((n - 1) DIV p) MOD n <= a EXP ((n - 1) DIV p) /\
              ~(a EXP ((n - 1) DIV p) MOD n = 0) [72]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [MOD_LE; ARITH_RULE (parse_term "2 <= n ==> ~(n = 0)")]),8,7,6,5,4,36,35,34,33,34,39,71;
              1 <= a EXP ((n - 1) DIV p) MOD n /\
              1 <= a EXP ((n - 1) DIV p) [73]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE (parse_term "a <= b /\\ ~(a = 0) ==> 1 <= a /\\ 1 <= b"))),8,7,6,5,4,36,35,34,33,34,39,72;
              (a EXP ((n - 1) DIV p) MOD n == a EXP ((n - 1) DIV p))
              (num_mod n) /\
              (1 == 1) (num_mod n) /\
              1 <= a EXP ((n - 1) DIV p) MOD n /\
              1 <= a EXP ((n - 1) DIV p) [74]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [CONG_MOD; ARITH_RULE (parse_term "2 <= n ==> ~(n = 0)"); CONG_REFL]),8,7,6,5,4,36,35,34,33,34,39,73;
              (a EXP ((n - 1) DIV p) MOD n - 1 ==
               a EXP ((n - 1) DIV p) - 1)
              (num_mod n) [75]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONG_SUB),8,7,6,5,4,36,35,34,33,34,39,74;
              num_coprime (n,a EXP ((n - 1) DIV p) MOD n - 1) =
              num_coprime (n,a EXP ((n - 1) DIV p) - 1) [76]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONG_COPRIME),8,7,6,5,4,36,35,34,33,34,39,75;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "q DIV p * r = (n - 1) DIV p") SUBST1_TAC),8,7,6,5,4,36,35,34,33,34,39,53,76;
            num_coprime (n,a EXP (q DIV p * r) MOD n - 1) =
            num_coprime (n,a EXP ((n - 1) DIV p) - 1) [77]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(p = 0)") ASSUME_TAC),8,7,6,5,4,36,35,34,33,34,37,38;
            num_coprime (a EXP (q DIV p * r) MOD n - 1,n) =
            num_coprime (a EXP ((n - 1) DIV p) - 1,n) [78]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COPRIME_SYM]),8,7,6,5,4,36,35,34,33,34,77;
            prime p
            ==> num_coprime (a EXP (q DIV p * r) MOD n - 1,n) =
                num_coprime (a EXP ((n - 1) DIV p) - 1,n) [79]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),8,7,6,5,4,36,35,34,33,78;
            prime p /\ num_coprime (a EXP (q DIV p * r) MOD n - 1,n)
            ==> num_coprime (a EXP ((n - 1) DIV p) - 1,n) [80]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(a ==> (b <=> c)) ==> a /\\ b ==> c"))),8,7,6,5,4,36,35,34,33,79;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (ANTE_RES_THEN MP_TAC)),8,7,6,5,4,36,35,34,33,80;
          MEM p ps ==> num_coprime (a EXP ((n - 1) DIV p) - 1,n) [81]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [GSYM ALL_MEM])),8,7,6,5,4,3,27,31,30,32;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (ANTE_RES_THEN MP_TAC)),8,7,6,5,4,3,27,31,30,81;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ (STRIP_ASSUME_TAC th) (MP_TAC th))),8,7,6,5,4,3,27,29;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "p:num")),8,7,6,5,4,3,27,28;
    primefact ps q
    ==> (!p.
    prime p /\ num_divides p q
    ==> num_coprime (a EXP ((n - 1) DIV p) - 1,n)) [82]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) ASSUME_TAC (MATCH_MP PRIMAFACT_CONTAINS))),8,7,6,5,4,3,26;
    !p. prime p /\ num_divides p q ==> num_coprime (a EXP ((n - 1) DIV p) - 1,n) [83]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "primefact ps q") MP_TAC),8,7,6,5,4,3,25,82;
    (a EXP (n - 1) == 1) (num_mod n) /\
    (!p.
    prime p /\ num_divides p q ==> num_coprime (a EXP ((n - 1) DIV p) - 1,n)) [84]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),8,7,6,5,4,3,21,83;
    2 <= n /\
    n - 1 = q * r /\
    n <= q EXP 2 /\
    (a EXP (n - 1) == 1) (num_mod n) /\
    (!p.
    prime p /\ num_divides p q ==> num_coprime (a EXP ((n - 1) DIV p) - 1,n)) [85]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [EXP_2]),8,7,6,5,4,3,84;
    ?a q r.
    2 <= n /\
    n - 1 = q * r /\
    n <= q EXP 2 /\
    (a EXP (n - 1) == 1) (num_mod n) /\
    (!p.
    prime p /\ num_divides p q
    ==> num_coprime (a EXP ((n - 1) DIV p) - 1,n)) [86]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "a:num"; parse_term "q:num"; parse_term "r:num"]),8,7,6,5,4,3,85;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC POCKLINGTON),8,7,6,5,4,3,86;
  2 <= n /\ q * r = n - 1 /\ n <= q * q
  ==> ITLIST (*) ps 1 = q
  ==> a EXP (n - 1) MOD n = 1
  ==> ALL
      (\p. prime p /\ num_coprime (a EXP (q DIV p * r) MOD n - 1,n))
      ps
  ==> prime n [87] by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
  2 <= n /\ q * r = n - 1 /\ n <= q * q
  ==> ITLIST (*) ps 1 = q
  ==> a EXP r EXP q MOD n = 1
  ==> ALL
      (\p. prime p /\ num_coprime (a EXP r EXP (q DIV p) MOD n - 1,n))
      ps
  ==> prime n [88]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [ONCE_REWRITE_RULE [MULT_SYM] EXP_EXP]),87;
  2 <= n /\ q * r = n - 1 /\ n <= q * q
  ==> ITLIST (*) ps 1 = q
  ==> (a EXP r MOD n) EXP q MOD n = 1
  ==> ALL
      (\p.
           prime p /\
           num_coprime ((a EXP r MOD n) EXP (q DIV p) MOD n - 1,n))
      ps
  ==> prime n [89]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [MOD_EXP_MOD; ARITH_RULE (parse_term "2 <= n ==> ~(n = 0)")]),88;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (fun th -> then_ (DISCH_THEN ((o) SUBST1_TAC SYM)) (MP_TAC th))),89;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Utility functions.                                                        *)
(* ------------------------------------------------------------------------- *)

let even_num n =
  mod_num n num_2 =/ num_0;;

let odd_num = not o even_num;;

(* ------------------------------------------------------------------------- *)
(* Least p >= 0 with x <= 2^p.                                               *)
(* ------------------------------------------------------------------------- *)

let log2 =
  let rec log2 x y =
    if x </ num_1 then y
    else log2 (quo_num x num_2) (y +/ num_1) in
  fun x -> log2 (x -/ num_1) num_0;;

(* ------------------------------------------------------------------------- *)
(* Raise number to power (x^m) modulo n.                                     *)
(* ------------------------------------------------------------------------- *)

let rec powermod x m n =
  if m =/ num_0 then num_1 else
  let y = powermod x (quo_num m num_2) n in
  let z = mod_num (y */ y) n in
  if even_num m then z else
  mod_num (x */ z) n;;

(* ------------------------------------------------------------------------- *)
(* Make a call to PARI/GP to factor a number into (probable) primes.         *)
(* ------------------------------------------------------------------------- *)

let factor =
  let suck_file s = let data = string_of_file s in Sys.remove s; data in
  let extract_output s =
    let l0 = explode s in
    let l0' = rev l0 in
    let l1 = snd(chop_list(index "]" l0') l0') in
    let l2 = "["::rev(fst(chop_list(index "[" l1) l1)) in
    let tm = parse_term (implode l2) in
    map ((dest_numeral F_F dest_numeral) o dest_pair) (dest_list tm) in
  fun n ->
    if n =/ num_1 then [] else
    let filename = Filename.temp_file "pocklington" ".out" in
    let s = "echo 'print(factorint(" ^
            (string_of_num n) ^
            "))  \n quit' | gp >" ^ filename ^ " 2>/dev/null" in
    if Sys.command s = 0 then
      let output = suck_file filename in
      extract_output output
    else
       failwith "factor: Call to GP/PARI failed";;

(* ------------------------------------------------------------------------- *)
(* Alternative giving multiset instead of set plus indices.                  *)
(* Also just use a stupid algorithm for small enough numbers or if PARI/GP   *)
(* is not installed. I should really write a better factoring algorithm.     *)
(* ------------------------------------------------------------------------- *)

let PARI_THRESHOLD = pow2 25;;

let multifactor =
  let rec findfactor m n =
    if mod_num n m =/ num_0 then m
    else if m */ m >/ n then n
    else findfactor (m +/ num_1) n in
  let rec stupidfactor n =
    let p = findfactor num_2 n in
    if p =/ n then [n] else p::(stupidfactor(quo_num n p)) in
  let rec multilist l =
    if l = [] then [] else
    let (x,n) = hd l in
    replicate x (Num.int_of_num n) @ multilist (tl l) in
  fun n -> try if n </ PARI_THRESHOLD then failwith ""
               else multilist (factor n)
           with Failure _ -> sort (</) (stupidfactor n);;

(* ------------------------------------------------------------------------- *)
(* Recursive creation of Pratt primality certificates.                       *)
(* ------------------------------------------------------------------------- *)

type certificate =
    Prime_2
  | Primroot_and_factors of
      ((num * num list) * num * (num * certificate) list);;

let find_primitive_root =
  let rec find_primitive_root a m ms n =
    if gcd_num a n =/ num_1 &&
       powermod a m n =/ num_1 &&
       forall (fun k -> powermod a k n <>/ num_1) ms
    then a
    else find_primitive_root (a +/ num_1) m ms n in
  let find_primitive_root_from_2 = find_primitive_root num_2 in
  fun m ms n ->
    if n </ num_2 then failwith "find_primitive_root: input too small"
    else find_primitive_root_from_2 m ms n;;

let uniq_num =
  let rec uniq x l =
    match l with
      [] -> raise Unchanged
    | (h::t) -> if x =/ h then
                  try uniq x t
                  with Unchanged -> l
                else x::(uniq h t) in
  fun l -> if l = [] then [] else uniq (hd l) (tl l);;

let setify_num s =
  let s' = sort (<=/) s in
  try uniq_num s' with Unchanged -> s';;

let general_certify_prime factorizer =
  let rec cert_prime n =
    if n <=/ num_2 then
       if n =/ num_2 then Prime_2
       else failwith "certify_prime: not a prime!"
    else
      let m = n -/ num_1 in
      let pfact = factorizer m in
      let primes = setify_num pfact in
      let ms = map (fun d -> div_num m d) primes in
      let a = find_primitive_root m ms n in
      Primroot_and_factors((n,pfact),a,map (fun n -> n,cert_prime n) primes) in
  fun n -> if length(factorizer n) = 1 then cert_prime n
           else failwith "guided_certify_prime: input is not a prime";;

let certify_prime = general_certify_prime multifactor;;

(* ------------------------------------------------------------------------- *)
(* HOL checking of primality certificate, using Pocklington shortcut.        *)
(* ------------------------------------------------------------------------- *)

let prime_theorem_cache = ref [];;

let rec lookup_under_num n l =
  if l = [] then failwith "lookup_under_num" else
  let h = hd l in
  if fst h =/ n then snd h
  else lookup_under_num n (tl l);;

let rec split_factors q qs ps n =
  if q */ q >=/ n then rev qs,ps
  else split_factors (q */ hd ps) (hd ps :: qs) (tl ps) n;;

let check_certificate =
  let n_tm = `n:num`
  and a_tm = `a:num`
  and q_tm = `q:num`
  and r_tm = `r:num`
  and b_tm = `b:num`
  and ps_tm = `ps:num list`
  and conv_itlist =
   GEN_REWRITE_CONV TOP_DEPTH_CONV [ITLIST] THENC NUM_REDUCE_CONV
  and conv_all =
   GEN_REWRITE_CONV TOP_DEPTH_CONV
    [ALL; BETA_THM; TAUT `a /\ T <=> a`] THENC
   GEN_REWRITE_CONV DEPTH_CONV
    [TAUT `(a /\ a /\ b <=> a /\ b) /\ (a /\ a <=> a)`]
  and subarith_conv =
    let gconv_net = itlist (uncurry net_of_conv)
      [`a - b`,NUM_SUB_CONV;
       `a DIV b`,NUM_DIV_CONV;
       `(a EXP b) MOD c`,EXP_MOD_CONV;
       `coprime(a,b)`,COPRIME_CONV;
       `p /\ T`,REWR_CONV(TAUT `p /\ T <=> p`);
       `T /\ p`,REWR_CONV(TAUT `T /\ p <=> p`)]
      empty_net  in
    DEPTH_CONV(REWRITES_CONV gconv_net) in
  let rec check_certificate cert =
    match cert with
      Prime_2 ->
          PRIME_2
    | Primroot_and_factors((n,ps),a,ncerts) ->
          try lookup_under_num n (!prime_theorem_cache) with Failure _ ->
          let qs,rs = split_factors num_1 [] (rev ps) n in
          let q = itlist ( */ ) qs num_1
          and r = itlist ( */ ) rs num_1 in
          let th1 = INST [mk_numeral n,n_tm;
                          mk_flist (map mk_numeral qs),ps_tm;
                          mk_numeral q,q_tm;
                          mk_numeral r,r_tm;
                          mk_numeral a,a_tm]
                         POCKLINGTON_PRIMEFACT in
          let th2 = MP th1 (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th1)))) in
          let tha = EXP_MOD_CONV(lhand(lhand(concl th2))) in
          let thb = MP (INST [rand(concl tha),b_tm] th2) tha in
          let th3 = MP thb (EQT_ELIM(conv_itlist (lhand(concl thb)))) in
          let th4 = MP th3 (EXP_MOD_CONV (lhand(lhand(concl th3)))) in
          let th5 = conv_all(lhand(concl th4)) in
          let th6 = TRANS th5 (subarith_conv(rand(concl th5))) in
          let th7 = IMP_TRANS (snd(EQ_IMP_RULE th6)) th4 in
          let ants = conjuncts(lhand(concl th7)) in
          let certs =
            map (fun t -> lookup_under_num (dest_numeral(rand t)) ncerts)
                ants in
          let ths = map check_certificate certs in
          let fth = MP th7 (end_itlist CONJ ths) in
          prime_theorem_cache := (n,fth)::(!prime_theorem_cache); fth in
  check_certificate;;

(* ------------------------------------------------------------------------- *)
(* Hence a primality-proving rule.                                           *)
(* ------------------------------------------------------------------------- *)

let PROVE_PRIME = check_certificate o certify_prime;;

(* ------------------------------------------------------------------------- *)
(* Rule to generate prime factorization theorems.                            *)
(* ------------------------------------------------------------------------- *)

let PROVE_PRIMEFACT =
  let pth = SPEC_ALL PRIMEFACT_VARIANT
  and start_CONV = PURE_REWRITE_CONV[ITLIST; ALL] THENC NUM_REDUCE_CONV
  and ps_tm = `ps:num list`
  and n_tm = `n:num` in
  fun n ->
     let pfact = multifactor n in
     let th1 = INST [mk_flist(map mk_numeral pfact),ps_tm;
                     mk_numeral n,n_tm] pth in
     let th2 = TRANS th1 (start_CONV(rand(concl th1))) in
     let ths = map PROVE_PRIME pfact in
     EQ_MP (SYM th2) (end_itlist CONJ ths);;

(* ------------------------------------------------------------------------- *)
(* Conversion for truth or falsity of primality assertion.                   *)
(* ------------------------------------------------------------------------- *)

let PRIME_TEST =
  let NOT_PRIME_THM = Miz3_inline.prove
   (`((m = 1) <=> F) ==> ((m = p) <=> F) ==> (m * n = p) ==> (prime(p) <=> F)`,
    ("@binding:Library/pocklington.ml:2542:22:__miz3_local_113412:0", {miz|parameter m n p be num;
(m = 1 <=> false)
==> (m = p <=> false)
==> m * n = p
==> (prime p <=> false) by MESON_TAC [prime; divides];
|miz}))
  and m_tm = `m:num` and n_tm = `n:num` and p_tm = `p:num` in
  fun tm ->
    let p = dest_numeral tm in
    if p =/ num_0 then EQF_INTRO PRIME_0
    else if p =/ num_1 then EQF_INTRO PRIME_1 else
    let pfact = multifactor p in
    if length pfact = 1 then
     (remark ("proving that " ^ string_of_num p ^ " is prime");
      EQT_INTRO(PROVE_PRIME p))
    else
     (remark ("proving that " ^ string_of_num p ^ " is composite");
      let m = hd pfact and n = end_itlist ( */ ) (tl pfact) in
      let th0 = INST [mk_numeral m,m_tm; mk_numeral n,n_tm; mk_numeral p,p_tm]
                     NOT_PRIME_THM in
      let th1 = MP th0 (NUM_EQ_CONV (lhand(lhand(concl th0)))) in
      let th2 = MP th1 (NUM_EQ_CONV (lhand(lhand(concl th1)))) in
      MP th2 (NUM_MULT_CONV(lhand(lhand(concl th2)))));;

let PRIME_CONV =
  let prime_tm = `prime` in
  fun tm0 ->
    let ptm,tm = dest_comb tm0 in
    if ptm <> prime_tm then failwith "expected term of form prime(n)"
    else PRIME_TEST tm;;

(* ------------------------------------------------------------------------- *)
(* A version where the hereditary sub-factors are given by the user.         *)
(* This makes the rule usable without separate factoring software,           *)
(* and faster even where it is available.                                    *)
(* ------------------------------------------------------------------------- *)

let extract_primes_from_certificate =
  let rec extr cert acc =
    match cert with
      Prime_2 -> num_2::acc
    | Primroot_and_factors((p,_),_,l) ->
        itlist (fun (q,d) a -> extr d (q::a)) l (p::acc) in
  fun n ->
    uniq(map string_of_num (sort (</) (extr (certify_prime n) [])));;

let guided_certify_prime hints =
  let rec guidedfactor n =
    if exists (fun p -> p =/ n) hints then [n] else
    let p = find (fun p -> mod_num n p =/ num_0) hints in
    p::(guidedfactor (quo_num n p)) in
  general_certify_prime guidedfactor;;

let GUIDED_PROVE_PRIME hints = check_certificate o guided_certify_prime hints;;

let PRIME_RULE =
  let prime_tm = `prime` in
  fun hints tm0 ->
    let ptm,tm = dest_comb tm0 in
    if ptm <> prime_tm then failwith "expected term of form prime(n)" else
    let n = dest_numeral tm in
    GUIDED_PROVE_PRIME (map num_of_string hints @ [n]) n;;

(* ------------------------------------------------------------------------- *)
(* Example.                                                                  *)
(* ------------------------------------------------------------------------- *)

map (time PRIME_TEST o mk_small_numeral) (0--50);;

(Miz3_inline.theorem "@binding:Library/pocklington.ml:2608:0:__miz3_expression_2608_0:0" {miz|prime 65535 = F [1] by ACCEPT_TAC (time PRIME_TEST (parse_term "65535"));
|miz});;

(Miz3_inline.theorem "@binding:Library/pocklington.ml:2610:0:__miz3_expression_2610_0:0" {miz|prime 65536 = F [1] by ACCEPT_TAC (time PRIME_TEST (parse_term "65536"));
|miz});;

(Miz3_inline.theorem "@binding:Library/pocklington.ml:2612:0:__miz3_expression_2612_0:0" {miz|prime 65537 = T [1] by ACCEPT_TAC (time PRIME_TEST (parse_term "65537"));
|miz});;

(Miz3_inline.theorem "@binding:Library/pocklington.ml:2614:0:__miz3_expression_2614_0:0" {miz|primefact [2; 3; 37] 222 [1] by ACCEPT_TAC (time PROVE_PRIMEFACT (num 222));
|miz});;

(Miz3_inline.theorem "@binding:Library/pocklington.ml:2616:0:__miz3_expression_2616_0:0" {miz|primefact [151] 151 [1] by ACCEPT_TAC (time PROVE_PRIMEFACT (num 151));
|miz});;

(* ------------------------------------------------------------------------- *)
(* The "Landau trick" in Erdos's proof of Chebyshev-Bertrand theorem.        *)
(* ------------------------------------------------------------------------- *)

map (time PRIME_TEST o mk_small_numeral)
  [3; 5; 7; 13; 23; 43; 83; 163; 317; 631; 1259; 2503; 4001];;

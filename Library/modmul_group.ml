(* ========================================================================= *)
(* The multiplicative group of integers modulo n.                            *)
(* ========================================================================= *)

needs "Library/grouptheory.ml";;
needs "Library/primitive.ml";;

(* ------------------------------------------------------------------------- *)
(* A trivial general lemma used to dispose of degnerate cases.               *)
(* ------------------------------------------------------------------------- *)

let MULT_EQ_2 = Miz3_inline.prove_block
 (`!m n. m * n = 2 <=> m = 1 /\ n = 2 \/ m = 2 /\ n = 1`,
  ("@binding:Library/modmul_group.ml:12:4:MULT_EQ_2:0", {miz|proof
  let m n be num;
  cases;
  suppose m = 0 [case_hyp];
  qed by ASM_REWRITE_TAC [MULT_CLAUSES; ARITH], case_hyp;
  suppose ~(m = 0) [case_hyp2];
    cases;
    suppose n = 0 [case_hyp3];
    qed by ASM_REWRITE_TAC [MULT_CLAUSES; ARITH], case_hyp3;
    suppose ~(n = 0) [case_hyp4];
      cases;
      suppose m = 1 [case_hyp5];
      qed by ASM_REWRITE_TAC [MULT_CLAUSES; ARITH], case_hyp5;
      suppose ~(m = 1) [case_hyp6];
        m * n = 2 <=> m = 2 /\ n = 1 [sufficient]
        proof
          cases;
          suppose n = 1 [case_hyp7];
          qed by ASM_REWRITE_TAC [MULT_CLAUSES; ARITH], case_hyp7;
          suppose ~(n = 1) [case_hyp8];
            2 <= m /\ 2 <= n [sufficient4] by ASM_ARITH_TAC, case_hyp2, case_hyp4, case_hyp6, case_hyp8;
            2 * 2 <= m * n [sufficient3] by MATCH_MP_TAC LE_MULT2, sufficient4;
            ~(m * n = 2) [sufficient2] by MATCH_MP_TAC (ARITH_RULE `2 * 2 <= p ==> ~(p = 2)`), sufficient3;
          qed by ASM_REWRITE_TAC [MULT_CLAUSES; ARITH], case_hyp2, case_hyp4, case_hyp6, case_hyp8, sufficient2;
        end;
      qed by ASM_REWRITE_TAC [MULT_CLAUSES; ARITH], case_hyp2, case_hyp4, case_hyp6, sufficient;
    end;
  end;
end;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Multiplicative group of integers mod n, with degenerate {1} for n <= 1.   *)
(* ------------------------------------------------------------------------- *)

let modmul_group = new_definition
 `modmul_group n =
        if n <= 1 then singleton_group 1
        else group({m | m < n /\ coprime(m,n)},
                   1,inverse_mod n,(\a b. (a * b) MOD n))`;;

let MODMUL_GROUP = Miz3_inline.prove_block
 (`(!n. group_carrier(modmul_group n) =
        if n <= 1 then {1} else {m | m < n /\ coprime(m,n)}) /\
   (!n. group_id(modmul_group n) = 1) /\
   (!n. group_inv(modmul_group n) = inverse_mod n) /\
   (!n. group_mul(modmul_group n) =
        if n <= 1 then (\a b. 1) else (\a b. (a * b) MOD n))`,
  ("@binding:Library/modmul_group.ml:32:4:MODMUL_GROUP:0", {miz|proof
  forall n.
      group_carrier (modmul_group n) =
      (if n <= 1 then {1} else {m | m < n /\ coprime (m,n)}) /\
      group_id (modmul_group n) = 1 /\
      group_inv (modmul_group n) = inverse_mod n /\
      group_mul (modmul_group n) =
      (if n <= 1 then \a b. 1 else \a b. (a * b) MOD n) [sufficient]
  proof
    let n be num;
    group_carrier
    (if n <= 1
     then singleton_group 1
     else group
          ({m | m < n /\ coprime (m,n)},
           1,
           inverse_mod n,
           (\a b. (a * b) MOD n))) =
    (if n <= 1 then {1} else {m | m < n /\ coprime (m,n)}) /\
    group_id
    (if n <= 1
     then singleton_group 1
     else group
          ({m | m < n /\ coprime (m,n)},
           1,
           inverse_mod n,
           (\a b. (a * b) MOD n))) =
    1 /\
    group_inv
    (if n <= 1
     then singleton_group 1
     else group
          ({m | m < n /\ coprime (m,n)},
           1,
           inverse_mod n,
           (\a b. (a * b) MOD n))) =
    inverse_mod n /\
    group_mul
    (if n <= 1
     then singleton_group 1
     else group
          ({m | m < n /\ coprime (m,n)},
           1,
           inverse_mod n,
           (\a b. (a * b) MOD n))) =
    (if n <= 1 then \a b. 1 else \a b. (a * b) MOD n) [sufficient2]
    proof
      cases;
      suppose n <= 1 [case_hyp];
        group_carrier (singleton_group 1) = {1} /\
        group_id (singleton_group 1) = 1 /\
        group_inv (singleton_group 1) = inverse_mod n /\
        group_mul (singleton_group 1) = (\a b. 1) [sufficient3] by (REWRITE_TAC [SINGLETON_GROUP] THEN ASM_REWRITE_TAC [FUN_EQ_THM; inverse_mod]), case_hyp;
      qed by ASM_REWRITE_TAC [], case_hyp, sufficient3;
      suppose ~(n <= 1) [case_hyp2];
        now [sufficient5]
          assume 2 <= n [hyp];
          thus group_carrier
          (group
          ({m | m < n /\ coprime (m,n)},1,inverse_mod n,(\a b. (a * b) MOD n))) =
          {m | m < n /\ coprime (m,n)} /\
          group_id
          (group
          ({m | m < n /\ coprime (m,n)},1,inverse_mod n,(\a b. (a * b) MOD n))) =
          1 /\
          group_inv
          (group
          ({m | m < n /\ coprime (m,n)},1,inverse_mod n,(\a b. (a * b) MOD n))) =
          inverse_mod n /\
          group_mul
          (group
          ({m | m < n /\ coprime (m,n)},1,inverse_mod n,(\a b. (a * b) MOD n))) =
          (\a b. (a * b) MOD n)
          proof
            forall x.
                x < n /\ coprime (x,n)
                ==> inverse_mod n x < n /\ coprime (inverse_mod n x,n) [branch]
            proof
              now [sufficient10]
                let m be num;
                thus m < n /\ coprime (m,n)
                ==> inverse_mod n m < n /\ coprime (inverse_mod n m,n)
                proof
                  assume m < n /\ coprime (m,n) [hyp2];
                  exists m'. (inverse_mod n m * m' == 1) (mod n) [sufficient12]
                  proof
                    take m;
                  qed by (REWRITE_TAC [INVERSE_MOD_LMUL_EQ] THEN ASM_MESON_TAC [COPRIME_SYM]), hyp, hyp2;
                  coprime (inverse_mod n m,n) [sufficient11] by MATCH_MP_TAC
                    (NUMBER_RULE `!m. (a * m == 1) (mod n) ==> coprime(a,n)`), sufficient12;
                qed by ASM_REWRITE_TAC [INVERSE_MOD_BOUND], hyp, hyp2, sufficient11;
              end;
            qed by X_GEN_TAC `m:num`, hyp, sufficient10;
            forall x y.
                (x < n /\ coprime (x,n)) /\ y < n /\ coprime (y,n)
                ==> (x * y) MOD n < n /\ coprime ((x * y) MOD n,n) [branch2] by (REWRITE_TAC [COPRIME_LMOD; COPRIME_LMUL] THEN ASM_SIMP_TAC [MOD_LT_EQ; ARITH_RULE `2 <= n ==> ~(n = 0)`]), hyp;
            forall x y z.
                (x < n /\ coprime (x,n)) /\
                (y < n /\ coprime (y,n)) /\
                z < n /\
                coprime (z,n)
                ==> (x * (y * z) MOD n) MOD n = ((x * y) MOD n * z) MOD n [branch3]
            proof
              let x y z be num;
              assume (x < n /\ coprime (x,n)) /\
              (y < n /\ coprime (y,n)) /\
              z < n /\
              coprime (z,n) [hyp3];
              (x MOD n * (y * z) MOD n) MOD n = ((x * y) MOD n * z MOD n) MOD n [sufficient14] by REWRITE_TAC [MOD_MULT_MOD2; MULT_ASSOC];
              (x MOD n * (y * z) MOD n MOD n) MOD n =
              ((x * y) MOD n MOD n * z MOD n) MOD n [sufficient13] by REWRITE_TAC [MOD_MOD_REFL], sufficient14;
            qed by ONCE_REWRITE_TAC [GSYM MOD_MULT_MOD2], sufficient13;
            forall x.
                x < n /\ coprime (x,n) ==> (1 * x) MOD n = x /\ (x * 1) MOD n = x [branch4] by SIMP_TAC [MULT_CLAUSES; MOD_LT];
            forall x.
                x < n /\ coprime (x,n)
                ==> (inverse_mod n x * x) MOD n = 1 /\
                    (x * inverse_mod n x) MOD n = 1 [branch5]
            proof
              forall x.
                  x < n /\ coprime (x,n)
                  ==> ((n = 0 /\ inverse_mod n x * x = 1 \/ 1 < n) /\ coprime (n,x)) /\
                      (n = 0 /\ x * inverse_mod n x = 1 \/ 1 < n) /\
                      coprime (n,x) [sufficient15] by (ASM_SIMP_TAC [ARITH_RULE `2 <= n ==> 1 < n`] THEN MESON_TAC [COPRIME_SYM]), hyp;
            qed by REWRITE_TAC [MOD_UNIQUE; INVERSE_MOD_RMUL_EQ; INVERSE_MOD_LMUL_EQ], sufficient15;
            (forall x.
                 x < n /\ coprime (x,n)
                 ==> inverse_mod n x < n /\ coprime (inverse_mod n x,n)) /\
            (forall x y.
                 (x < n /\ coprime (x,n)) /\ y < n /\ coprime (y,n)
                 ==> (x * y) MOD n < n /\ coprime ((x * y) MOD n,n)) /\
            (forall x y z.
                 (x < n /\ coprime (x,n)) /\
                 (y < n /\ coprime (y,n)) /\
                 z < n /\
                 coprime (z,n)
                 ==> (x * (y * z) MOD n) MOD n = ((x * y) MOD n * z) MOD n) /\
            (forall x.
                 x < n /\ coprime (x,n) ==> (1 * x) MOD n = x /\ (x * 1) MOD n = x) /\
            (forall x.
                 x < n /\ coprime (x,n)
                 ==> (inverse_mod n x * x) MOD n = 1 /\
                     (x * inverse_mod n x) MOD n = 1) [sufficient9] by REPEAT CONJ_TAC, hyp, branch, branch2, branch3, branch4, branch5;
            coprime (1,n) /\
            (forall x.
                 x < n /\ coprime (x,n)
                 ==> inverse_mod n x < n /\ coprime (inverse_mod n x,n)) /\
            (forall x y.
                 (x < n /\ coprime (x,n)) /\ y < n /\ coprime (y,n)
                 ==> (x * y) MOD n < n /\ coprime ((x * y) MOD n,n)) /\
            (forall x y z.
                 (x < n /\ coprime (x,n)) /\
                 (y < n /\ coprime (y,n)) /\
                 z < n /\
                 coprime (z,n)
                 ==> (x * (y * z) MOD n) MOD n = ((x * y) MOD n * z) MOD n) /\
            (forall x.
                 x < n /\ coprime (x,n) ==> (1 * x) MOD n,(x * 1) MOD n = x,x) /\
            (forall x.
                 x < n /\ coprime (x,n)
                 ==> (inverse_mod n x * x) MOD n,(x * inverse_mod n x) MOD n = 1,1) [sufficient8] by REWRITE_TAC [NUMBER_RULE `coprime(1,n)`; PAIR_EQ], sufficient9;
            1 IN {m | m < n /\ coprime (m,n)} /\
            (forall x.
                 x IN {m | m < n /\ coprime (m,n)}
                 ==> inverse_mod n x IN {m | m < n /\ coprime (m,n)}) /\
            (forall x y.
                 x IN {m | m < n /\ coprime (m,n)} /\
                 y IN {m | m < n /\ coprime (m,n)}
                 ==> (x * y) MOD n IN {m | m < n /\ coprime (m,n)}) /\
            (forall x y z.
                 x IN {m | m < n /\ coprime (m,n)} /\
                 y IN {m | m < n /\ coprime (m,n)} /\
                 z IN {m | m < n /\ coprime (m,n)}
                 ==> (x * (y * z) MOD n) MOD n = ((x * y) MOD n * z) MOD n) /\
            (forall x.
                 x IN {m | m < n /\ coprime (m,n)}
                 ==> (1 * x) MOD n,(x * 1) MOD n = x,x) /\
            (forall x.
                 x IN {m | m < n /\ coprime (m,n)}
                 ==> (inverse_mod n x * x) MOD n,(x * inverse_mod n x) MOD n = 1,1) [sufficient7] by ASM_REWRITE_TAC [IN_ELIM_THM; ARITH_RULE `1 < n <=> 2 <= n`], hyp, sufficient8;
            FST
            (group_operations
            (group
            ({m | m < n /\ coprime (m,n)},1,inverse_mod n,(\a b. (a * b) MOD n)))) =
            {m | m < n /\ coprime (m,n)} /\
            FST
            (SND
            (group_operations
            (group
            ({m | m < n /\ coprime (m,n)},1,inverse_mod n,(\a b. (a * b) MOD n))))) =
            1 /\
            FST
            (SND
            (SND
            (group_operations
            (group
            ({m | m < n /\ coprime (m,n)},1,inverse_mod n,(\a b. (a * b) MOD n)))))) =
            inverse_mod n /\
            SND
            (SND
            (SND
            (group_operations
            (group
            ({m | m < n /\ coprime (m,n)},1,inverse_mod n,(\a b. (a * b) MOD n)))))) =
            (\a b. (a * b) MOD n) [sufficient6] by REWRITE_TAC [GSYM PAIR_EQ; GSYM (CONJUNCT2 group_tybij)], sufficient7;
          qed by REWRITE_TAC [group_carrier; group_id; group_inv; group_mul], sufficient6;
        end;
        group_carrier
        (group
        ({m | m < n /\ coprime (m,n)},1,inverse_mod n,(\a b. (a * b) MOD n))) =
        {m | m < n /\ coprime (m,n)} /\
        group_id
        (group
        ({m | m < n /\ coprime (m,n)},1,inverse_mod n,(\a b. (a * b) MOD n))) =
        1 /\
        group_inv
        (group
        ({m | m < n /\ coprime (m,n)},1,inverse_mod n,(\a b. (a * b) MOD n))) =
        inverse_mod n /\
        group_mul
        (group
        ({m | m < n /\ coprime (m,n)},1,inverse_mod n,(\a b. (a * b) MOD n))) =
        (\a b. (a * b) MOD n) [sufficient4] by RULE_ASSUM_TAC
          (REWRITE_RULE [ARITH_RULE `~(n <= 1) <=> 2 <= n`]), case_hyp2, sufficient5;
      qed by ASM_REWRITE_TAC [], case_hyp2, sufficient4;
    end;
  qed by REWRITE_TAC [modmul_group], sufficient2;
qed by REWRITE_TAC [AND_FORALL_THM], sufficient;
|miz}));;

let FINITE_MODMUL_GROUP = Miz3_inline.prove_block
 (`!n. FINITE(group_carrier(modmul_group n))`,
  ("@binding:Library/modmul_group.ml:64:4:FINITE_MODMUL_GROUP:0", {miz|proof
  let n be num;
  FINITE (if n <= 1 then {1} else {m | m < n /\ coprime (m,n)}) [sufficient]
  proof
    cases;
    suppose n <= 1 [case_hyp];
    qed by ASM_REWRITE_TAC [FINITE_SING], case_hyp;
    suppose ~(n <= 1) [case_hyp2];
      exists t. FINITE t /\ {m | m < n /\ coprime (m,n)} SUBSET t [sufficient2]
      proof
        take 0..n;
      qed by (REWRITE_TAC [FINITE_NUMSEG; SUBSET; IN_ELIM_THM; IN_NUMSEG] THEN ARITH_TAC), case_hyp2;
      FINITE {m | m < n /\ coprime (m,n)} [reduced] by MATCH_MP_TAC FINITE_SUBSET, sufficient2;
    qed by REWRITE_TAC, case_hyp2, reduced;
  end;
qed by REWRITE_TAC [MODMUL_GROUP], sufficient;
|miz}));;

let ORDER_MODMUL_GROUP = Miz3_inline.prove_block
 (`!n. CARD(group_carrier(modmul_group n)) =
       if n = 0 then 1 else phi n`,
  ("@binding:Library/modmul_group.ml:72:4:ORDER_MODMUL_GROUP:0", {miz|proof
  let n be num;
  cases;
  suppose n = 0 [case_hyp];
  qed by ASM_REWRITE_TAC [MODMUL_GROUP; LE_0; CARD_SING], case_hyp;
  suppose ~(n = 0) [case_hyp2];
    CARD (if n <= 1 then {1} else {m | m < n /\ coprime (m,n)}) = phi n [sufficient]
    proof
      cases;
      suppose n = 1 [case_hyp3];
      qed by ASM_REWRITE_TAC [LE_REFL; PHI_1; CARD_SING], case_hyp3;
      suppose ~(n = 1) [case_hyp4];
        CARD {m | m < n /\ coprime (m,n)} = phi n [sufficient2] by (ONCE_REWRITE_TAC [CONJ_SYM] THEN REWRITE_TAC [PHI_ALT]), case_hyp2, case_hyp4;
      qed by ASM_REWRITE_TAC [ARITH_RULE `n <= 1 <=> n = 0 \/ n = 1`], case_hyp2, case_hyp4, sufficient2;
    end;
    CARD (group_carrier (modmul_group n)) = phi n [reduced] by ASM_REWRITE_TAC [MODMUL_GROUP; LE_0; CARD_SING], case_hyp2, sufficient;
  qed by REWRITE_TAC, case_hyp2, reduced;
end;
|miz}));;

let HAS_SIZE_MODMUL_GROUP = Miz3_inline.prove
 (`!n. ~(n = 0) ==> group_carrier(modmul_group n) HAS_SIZE phi n`,
  ("@binding:Library/modmul_group.ml:81:4:HAS_SIZE_MODMUL_GROUP:0", {miz|forall n. ~(n = 0) ==> group_carrier (modmul_group n) HAS_SIZE phi n by SIMP_TAC [HAS_SIZE; FINITE_MODMUL_GROUP; ORDER_MODMUL_GROUP];
|miz}));;

let ABELIAN_MODMUL_GROUP = Miz3_inline.prove_block
 (`!n. abelian_group(modmul_group n)`,
  ("@binding:Library/modmul_group.ml:86:4:ABELIAN_MODMUL_GROUP:0", {miz|proof
  let n be num;
  forall x y.
      x IN (if n <= 1 then {1} else {m | m < n /\ coprime (m,n)}) /\
      y IN (if n <= 1 then {1} else {m | m < n /\ coprime (m,n)})
      ==> (if n <= 1 then \a b. 1 else \a b. (a * b) MOD n) x y =
          (if n <= 1 then \a b. 1 else \a b. (a * b) MOD n) y x [sufficient]
  proof
    let x y be num;
    cases;
    suppose n <= 1 [case_hyp];
    qed by REWRITE_TAC, case_hyp;
    suppose ~(n <= 1) [case_hyp2];
      x IN {m | m < n /\ coprime (m,n)} /\ y IN {m | m < n /\ coprime (m,n)}
      ==> (if false then \a b. 1 else \a b. (a * b) MOD n) x y =
          (if false then \a b. 1 else \a b. (a * b) MOD n) y x [reduced] by (ASM_REWRITE_TAC [] THEN REWRITE_TAC [MULT_SYM]), case_hyp2;
    qed by REWRITE_TAC, case_hyp2, reduced;
  end;
qed by REWRITE_TAC [abelian_group; MODMUL_GROUP], sufficient;
|miz}));;

let TRIVIAL_MODMUL_GROUP = Miz3_inline.prove_block
 (`!n. trivial_group(modmul_group n) <=> n <= 2`,
  ("@binding:Library/modmul_group.ml:92:4:TRIVIAL_MODMUL_GROUP:0", {miz|proof
  let n be num;
  (if n = 0 then 1 else phi n) = 1 <=> n <= 2 [sufficient3]
  proof
    cases;
    suppose n = 0 [case_hyp];
    qed by ASM_REWRITE_TAC [ARITH], case_hyp;
    suppose ~(n = 0) [case_hyp2];
      phi n = 1 <=> n <= 2 [reduced]
      proof
        cases;
        suppose n = 1 [case_hyp3];
        qed by ASM_REWRITE_TAC [PHI_1; ARITH], case_hyp3;
        suppose ~(n = 1) [case_hyp4];
          cases;
          suppose n = 2 [case_hyp5];
          qed by ASM_REWRITE_TAC [PHI_2; ARITH], case_hyp5;
          suppose ~(n = 2) [case_hyp6];
            ~(n <= 2) /\ 2 <= phi n [sufficient4]
            proof
              thus ~(n <= 2) by ASM_ARITH_TAC, case_hyp2, case_hyp4, case_hyp6;
              thus 2 <= phi n
              proof
                3 <= n [sufficient5] by ASM_ARITH_TAC, case_hyp2, case_hyp4, case_hyp6;
              qed by MATCH_MP_TAC PHI_LOWERBOUND_2, sufficient5;
            end;
          qed by MATCH_MP_TAC
            (ARITH_RULE `~(n <= 2) /\ 2 <= p ==> (p = 1 <=> n <= 2)`), sufficient4;
        end;
      end;
    qed by REWRITE_TAC, case_hyp2, reduced;
  end;
  CARD (group_carrier (modmul_group n)) = 1 <=> n <= 2 [sufficient2] by REWRITE_TAC [ORDER_MODMUL_GROUP], sufficient3;
  FINITE (group_carrier (modmul_group n)) /\
  CARD (group_carrier (modmul_group n)) = 1 <=>
  n <= 2 [sufficient] by REWRITE_TAC [FINITE_MODMUL_GROUP], sufficient2;
qed by REWRITE_TAC [TRIVIAL_GROUP_HAS_SIZE_1; HAS_SIZE], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Chinese remainder theorem in group-theoretic language.                    *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_PROD_MODMUL_GROUP = Miz3_inline.prove_block
 (`!m n. 2 <= m /\ 2 <= n
         ==> group_homomorphism (modmul_group(m * n),
                                 prod_group (modmul_group m)
                                            (modmul_group n))
                                (\a. (a MOD m),(a MOD n))`,
  ("@binding:Library/modmul_group.ml:108:4:GROUP_HOMOMORPHISM_PROD_MODMUL_GROUP:0", {miz|proof
  let m n be num;
  assume 2 <= m /\ 2 <= n [hyp];
  (forall x.
       x < m * n /\ coprime (x,m * n) ==> coprime (x,m) /\ coprime (x,n)) /\
  (forall x y.
       (x < m * n /\ coprime (x,m * n)) /\ y < m * n /\ coprime (y,m * n)
       ==> (x * y) MOD (m * n) MOD m = (x MOD m * y MOD m) MOD m /\
           (x * y) MOD (m * n) MOD n = (x MOD n * y MOD n) MOD n) [sufficient5] by (SIMP_TAC [COPRIME_RMUL; MOD_MOD; ONCE_REWRITE_RULE [MULT_SYM] MOD_MOD] THEN REWRITE_TAC [MOD_MULT_MOD2]), hyp;
  (forall x.
       x IN
       (if m * n = 0 \/ m * n = 1
        then {1}
        else {m' | m' < m * n /\ coprime (m',m * n)})
       ==> x MOD m IN
           (if m = 0 \/ m = 1
            then {1}
            else {m' | m' < m /\ coprime (m',m)}) /\
           x MOD n IN
           (if n = 0 \/ n = 1 then {1} else {m | m < n /\ coprime (m,n)})) /\
  (forall x y.
       x IN
       (if m * n = 0 \/ m * n = 1
        then {1}
        else {m' | m' < m * n /\ coprime (m',m * n)}) /\
       y IN
       (if m * n = 0 \/ m * n = 1
        then {1}
        else {m' | m' < m * n /\ coprime (m',m * n)})
       ==> (if m * n = 0 \/ m * n = 1
            then \a b. 1
            else \a b. (a * b) MOD (m * n))
           x
           y MOD
           m,
           (if m * n = 0 \/ m * n = 1
            then \a b. 1
            else \a b. (a * b) MOD (m * n))
           x
           y MOD
           n =
           (if m = 0 \/ m = 1 then \a b. 1 else \a b. (a * b) MOD m)
           (x MOD m)
           (y MOD m),
           (if n = 0 \/ n = 1 then \a b. 1 else \a b. (a * b) MOD n)
           (x MOD n)
           (y MOD n)) [sufficient4] by ASM_SIMP_TAC
    [MULT_EQ_0;
    MULT_EQ_1;
    IN_ELIM_THM;
    MOD_LT_EQ;
    COPRIME_LMOD;
    PAIR_EQ;
    ARITH_RULE `2 <= n ==> ~(n = 0) /\ ~(n = 1)`], hyp, sufficient5;
  (forall x.
       x IN
       (if m * n <= 1
        then {1}
        else {m' | m' < m * n /\ coprime (m',m * n)})
       ==> x MOD m IN
           (if m <= 1 then {1} else {m' | m' < m /\ coprime (m',m)}) /\
           x MOD n IN
           (if n <= 1 then {1} else {m | m < n /\ coprime (m,n)})) /\
  (forall x y.
       x IN
       (if m * n <= 1
        then {1}
        else {m' | m' < m * n /\ coprime (m',m * n)}) /\
       y IN
       (if m * n <= 1
        then {1}
        else {m' | m' < m * n /\ coprime (m',m * n)})
       ==> (if m * n <= 1 then \a b. 1 else \a b. (a * b) MOD (m * n)) x
           y MOD
           m,
           (if m * n <= 1 then \a b. 1 else \a b. (a * b) MOD (m * n)) x
           y MOD
           n =
           (if m <= 1 then \a b. 1 else \a b. (a * b) MOD m) (x MOD m)
           (y MOD m),
           (if n <= 1 then \a b. 1 else \a b. (a * b) MOD n) (x MOD n)
           (y MOD n)) [sufficient3] by REWRITE_TAC [ARITH_RULE `n <= 1 <=> n = 0 \/ n = 1`], sufficient4;
  (forall x.
       x IN group_carrier (modmul_group (m * n))
       ==> x MOD m IN group_carrier (modmul_group m) /\
           x MOD n IN group_carrier (modmul_group n)) /\
  (forall x y.
       x IN group_carrier (modmul_group (m * n)) /\
       y IN group_carrier (modmul_group (m * n))
       ==> group_mul (modmul_group (m * n)) x y MOD m,
           group_mul (modmul_group (m * n)) x y MOD n =
           group_mul (modmul_group m) (x MOD m) (y MOD m),
           group_mul (modmul_group n) (x MOD n) (y MOD n)) [sufficient2] by REWRITE_TAC [MODMUL_GROUP], sufficient3;
  (forall x.
       x IN
       IMAGE (\a. a MOD m,a MOD n) (group_carrier (modmul_group (m * n)))
       ==> x IN
           group_carrier (modmul_group m) CROSS
           group_carrier (modmul_group n)) /\
  (forall x y.
       x IN group_carrier (modmul_group (m * n)) /\
       y IN group_carrier (modmul_group (m * n))
       ==> group_mul (modmul_group (m * n)) x y MOD m,
           group_mul (modmul_group (m * n)) x y MOD n =
           group_mul (modmul_group m) (x MOD m) (y MOD m),
           group_mul (modmul_group n) (x MOD n) (y MOD n)) [sufficient] by REWRITE_TAC [FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS], sufficient2;
qed by REWRITE_TAC [GROUP_HOMOMORPHISM; PROD_GROUP; SUBSET], sufficient;
|miz}));;

let GROUP_ISOMORPHISM_PROD_MODMUL_GROUP = Miz3_inline.prove
 (`!m n. 2 <= m /\ 2 <= n /\ coprime(m,n)
         ==> group_isomorphism (modmul_group(m * n),
                                prod_group (modmul_group m)
                                           (modmul_group n))
                               (\a. (a MOD m),(a MOD n))`,
  ("@binding:Library/modmul_group.ml:124:4:GROUP_ISOMORPHISM_PROD_MODMUL_GROUP:0", {miz|!(m:num) (n:num).
    2 <= (m:num) /\
    2 <= (n:num) /\
    (num_coprime:num#num->bool) ((m:num),(n:num))
    ==> (group_isomorphism:(num)group#(num#num)group->(num->num#num)->bool)
        ((modmul_group:num->(num)group) ((m:num) * (n:num)),
         (prod_group:(num)group->(num)group->(num#num)group)
         ((modmul_group:num->(num)group) (m:num))
         ((modmul_group:num->(num)group) (n:num)))
        (\(a:num). (a:num) MOD (m:num),(a:num) MOD (n:num)) [1]
proof
  !(m:num) (n:num).
      (num_coprime:num#num->bool) ((m:num),(n:num))
      ==> 2 <= (n:num)
      ==> 2 <= (m:num)
      ==> (group_isomorphism:(num)group#(num#num)group->(num->num#num)->bool)
          ((modmul_group:num->(num)group) ((m:num) * (n:num)),
           (prod_group:(num)group->(num)group->(num#num)group)
           ((modmul_group:num->(num)group) (m:num))
           ((modmul_group:num->(num)group) (n:num)))
          (\(a:num). (a:num) MOD (m:num),(a:num) MOD (n:num)) [2]
  proof
    let m n be num;
    assume (num_coprime:num#num->bool) ((m:num),(n:num)) [3];
    assume 2 <= (n:num) [4];
    assume 2 <= (m:num) [5];
    !(x:num) (y:num).
    ((x:num) == (y:num)) ((num_mod:num->num->num->bool) (n:num))
    ==> ((x:num) == (y:num)) ((num_mod:num->num->num->bool) (m:num))
    ==> (num_coprime:num#num->bool) ((y:num),(m:num) * (n:num))
    ==> (y:num) < (m:num) * (n:num)
    ==> (num_coprime:num#num->bool) ((x:num),(m:num) * (n:num))
    ==> (x:num) < (m:num) * (n:num)
    ==> (x:num) = (y:num) [6]
    proof
      let x y be num;
      assume ((x:num) == (y:num))
             ((num_mod:num->num->num->bool) (n:num)) [7];
      assume ((x:num) == (y:num))
             ((num_mod:num->num->num->bool) (m:num)) [8];
      assume (num_coprime:num#num->bool) ((y:num),(m:num) * (n:num)) [9];
      assume (y:num) < (m:num) * (n:num) [10];
      assume (num_coprime:num#num->bool) ((x:num),(m:num) * (n:num)) [11];
      assume (x:num) < (m:num) * (n:num) [12];
      ((x:num) == (y:num))
      ((num_mod:num->num->num->bool) ((m:num) * (n:num))) [13]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [NUMBER_RULE
     (parse_term
        "coprime(m:num,n) /\\ (x == y) (mod m) /\\ (x == y) (mod n)\n    ==> (x == y) (mod(m * n))")]),5,4,3,12,11,10,9,8,7;
      (x:num) < (m:num) * (n:num) /\
      (y:num) < (m:num) * (n:num) /\
      ((x:num) == (y:num))
      ((num_mod:num->num->num->bool) ((m:num) * (n:num))) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,12,11,10,9,8,7,13;
      ?(n:num).
          (x:num) < (n:num) /\
          (y:num) < (n:num) /\
          ((x:num) == (y:num)) ((num_mod:num->num->num->bool) (n:num)) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "m * n:num")),5,4,3,12,11,10,9,8,7,14;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONG_IMP_EQ),5,4,3,12,11,10,9,8,7,15;
    !(x:num) (y:num).
    ((x:num) < (m:num) * (n:num) /\
    (num_coprime:num#num->bool) ((x:num),(m:num) * (n:num))) /\
    ((y:num) < (m:num) * (n:num) /\
    (num_coprime:num#num->bool) ((y:num),(m:num) * (n:num))) /\
    ((x:num) == (y:num)) ((num_mod:num->num->num->bool) (m:num)) /\
    ((x:num) == (y:num)) ((num_mod:num->num->num->bool) (n:num))
    ==> (x:num) = (y:num) [16]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),5,4,3,6;
    !(x:num) (y:num).
    (x:num) IN
    {(m':num) | (m':num) < (m:num) * (n:num) /\
          (num_coprime:num#num->bool) ((m':num),(m:num) * (n:num))} /\
    (y:num) IN
    {(m':num) | (m':num) < (m:num) * (n:num) /\
          (num_coprime:num#num->bool) ((m':num),(m:num) * (n:num))} /\
    (x:num) MOD (m:num),(x:num) MOD (n:num) =
    (y:num) MOD (m:num),(y:num) MOD (n:num)
    ==> (x:num) = (y:num) [17]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [PAIR_EQ; IN_ELIM_THM; GSYM CONG]),5,4,3,16;
    !(x:num) (y:num).
    (x:num) IN
    (group_carrier:(num)group->num->bool)
    ((modmul_group:num->(num)group) ((m:num) * (n:num))) /\
    (y:num) IN
    (group_carrier:(num)group->num->bool)
    ((modmul_group:num->(num)group) ((m:num) * (n:num))) /\
    (x:num) MOD (m:num),(x:num) MOD (n:num) =
    (y:num) MOD (m:num),(y:num) MOD (n:num)
    ==> (x:num) = (y:num) [18] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC
  [MODMUL_GROUP;
  MULT_EQ_0;
  MULT_EQ_1;
  ARITH_RULE (parse_term "n <= 1 <=> n = 0 \\/ n = 1");
  ARITH_RULE (parse_term "2 <= n ==> ~(n = 0) /\\ ~(n = 1)")]),5,4,3,17;
    (group_homomorphism:(num)group#(num#num)group->(num->num#num)->bool)
    ((modmul_group:num->(num)group) ((m:num) * (n:num)),
    (prod_group:(num)group->(num)group->(num#num)group)
    ((modmul_group:num->(num)group) (m:num))
    ((modmul_group:num->(num)group) (n:num)))
    (\(a:num). (a:num) MOD (m:num),(a:num) MOD (n:num)) /\
    (!(x:num) (y:num).
    (x:num) IN
    (group_carrier:(num)group->num->bool)
    ((modmul_group:num->(num)group) ((m:num) * (n:num))) /\
    (y:num) IN
    (group_carrier:(num)group->num->bool)
    ((modmul_group:num->(num)group) ((m:num) * (n:num))) /\
    (x:num) MOD (m:num),(x:num) MOD (n:num) =
    (y:num) MOD (m:num),(y:num) MOD (n:num)
    ==> (x:num) = (y:num)) [19]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [GROUP_HOMOMORPHISM_PROD_MODMUL_GROUP]),5,4,3,18;
    (group_monomorphism:(num)group#(num#num)group->(num->num#num)->bool)
    ((modmul_group:num->(num)group) ((m:num) * (n:num)),
    (prod_group:(num)group->(num)group->(num#num)group)
    ((modmul_group:num->(num)group) (m:num))
    ((modmul_group:num->(num)group) (n:num)))
    (\(a:num). (a:num) MOD (m:num),(a:num) MOD (n:num)) [20]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [group_monomorphism]),5,4,3,19;
    (group_isomorphism:(num)group#(num#num)group->(num->num#num)->bool)
    ((modmul_group:num->(num)group) ((m:num) * (n:num)),
    (prod_group:(num)group->(num)group->(num#num)group)
    ((modmul_group:num->(num)group) (m:num))
    ((modmul_group:num->(num)group) (n:num)))
    (\(a:num). (a:num) MOD (m:num),(a:num) MOD (n:num)) =
    (group_monomorphism:(num)group#(num#num)group->(num->num#num)->bool)
    ((modmul_group:num->(num)group) ((m:num) * (n:num)),
    (prod_group:(num)group->(num)group->(num#num)group)
    ((modmul_group:num->(num)group) (m:num))
    ((modmul_group:num->(num)group) (n:num)))
    (\(a:num). (a:num) MOD (m:num),(a:num) MOD (n:num))
    ==> (group_monomorphism:(num)group#(num#num)group->(num->num#num)->bool)
    ((modmul_group:num->(num)group) ((m:num) * (n:num)),
    (prod_group:(num)group->(num)group->(num#num)group)
    ((modmul_group:num->(num)group) (m:num))
    ((modmul_group:num->(num)group) (n:num)))
    (\(a:num). (a:num) MOD (m:num),(a:num) MOD (n:num)) [21]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),5,4,3,20;
    ((FINITE:(num->bool)->bool)
    ((group_carrier:(num)group->num->bool)
    ((modmul_group:num->(num)group) ((m:num) * (n:num)))) /\
    (FINITE:(num#num->bool)->bool)
    ((group_carrier:(num#num)group->num#num->bool)
    ((prod_group:(num)group->(num)group->(num#num)group)
    ((modmul_group:num->(num)group) (m:num))
    ((modmul_group:num->(num)group) (n:num)))) /\
    (CARD:(num->bool)->num)
    ((group_carrier:(num)group->num->bool)
    ((modmul_group:num->(num)group) ((m:num) * (n:num)))) =
    (CARD:(num#num->bool)->num)
    ((group_carrier:(num#num)group->num#num->bool)
    ((prod_group:(num)group->(num)group->(num#num)group)
    ((modmul_group:num->(num)group) (m:num))
    ((modmul_group:num->(num)group) (n:num))))
    ==> (group_isomorphism:(num)group#(num#num)group->(num->num#num)->bool)
    ((modmul_group:num->(num)group) ((m:num) * (n:num)),
    (prod_group:(num)group->(num)group->(num#num)group)
    ((modmul_group:num->(num)group) (m:num))
    ((modmul_group:num->(num)group) (n:num)))
    (\(a:num). (a:num) MOD (m:num),(a:num) MOD (n:num)) =
    (group_monomorphism:(num)group#(num#num)group->(num->num#num)->bool)
    ((modmul_group:num->(num)group) ((m:num) * (n:num)),
    (prod_group:(num)group->(num)group->(num#num)group)
    ((modmul_group:num->(num)group) (m:num))
    ((modmul_group:num->(num)group) (n:num)))
    (\(a:num). (a:num) MOD (m:num),(a:num) MOD (n:num)))
    ==> (group_isomorphism:(num)group#(num#num)group->(num->num#num)->bool)
    ((modmul_group:num->(num)group) ((m:num) * (n:num)),
    (prod_group:(num)group->(num)group->(num#num)group)
    ((modmul_group:num->(num)group) (m:num))
    ((modmul_group:num->(num)group) (n:num)))
    (\(a:num). (a:num) MOD (m:num),(a:num) MOD (n:num)) [22] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC
  [ORDER_MODMUL_GROUP;
  FINITE_PROD_GROUP;
  FINITE_MODMUL_GROUP;
  MULT_EQ_0;
  CONJUNCT1 PROD_GROUP;
  CARD_CROSS;
  PHI_MULTIPLICATIVE;
  ARITH_RULE (parse_term "2 <= n ==> ~(n = 0)")]),5,4,3,21;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (W
  ((o)
     ((o) MP_TAC
        (PART_MATCH ((o) lhand rand) GROUP_ISOMORPHISM_EQ_MONOMORPHISM_FINITE))
     snd)),5,4,3,22;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let ISOMORPHIC_GROUP_MODMUL_GROUP = Miz3_inline.prove
 (`!m n. coprime(m,n)
         ==> prod_group (modmul_group m)
                        (modmul_group n)
             isomorphic_group (modmul_group (m * n))`,
  ("@binding:Library/modmul_group.ml:149:4:ISOMORPHIC_GROUP_MODMUL_GROUP:0", {miz|!(m:num) (n:num).
    (num_coprime:num#num->bool) ((m:num),(n:num))
    ==> (prod_group:(num)group->(num)group->(num#num)group)
        ((modmul_group:num->(num)group) (m:num))
        ((modmul_group:num->(num)group) (n:num)) isomorphic_group
        (modmul_group:num->(num)group) ((m:num) * (n:num)) [1]
proof
  let m n be num;
  assume (num_coprime:num#num->bool) ((m:num),(n:num)) [2];
  (m:num) = 0
  ==> (num_coprime:num#num->bool) ((m:num),(n:num))
  ==> ((m:num) <= 2 /\ (n:num) <= 2) = ((m:num) * (n:num) <= 2) /\
      (~((m:num) <= 2 /\ (n:num) <= 2) /\ ~((m:num) * (n:num) <= 2)
       ==> (prod_group:(num)group->(num)group->(num#num)group)
           ((modmul_group:num->(num)group) (m:num))
           ((modmul_group:num->(num)group) (n:num)) isomorphic_group
           (modmul_group:num->(num)group) ((m:num) * (n:num))) [3]
  proof
    assume (m:num) = 0 [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [COPRIME_0; ARITH]),4;
  ~((m:num) = 0)
  ==> (num_coprime:num#num->bool) ((m:num),(n:num))
  ==> ((m:num) <= 2 /\ (n:num) <= 2) = ((m:num) * (n:num) <= 2) /\
      (~((m:num) <= 2 /\ (n:num) <= 2) /\ ~((m:num) * (n:num) <= 2)
       ==> (prod_group:(num)group->(num)group->(num#num)group)
           ((modmul_group:num->(num)group) (m:num))
           ((modmul_group:num->(num)group) (n:num)) isomorphic_group
           (modmul_group:num->(num)group) ((m:num) * (n:num))) [5]
  proof
    assume ~((m:num) = 0) [6];
    (n:num) = 0
    ==> (num_coprime:num#num->bool) ((m:num),(n:num))
    ==> ((m:num) <= 2 /\ (n:num) <= 2) = ((m:num) * (n:num) <= 2) /\
    (~((m:num) <= 2 /\ (n:num) <= 2) /\ ~((m:num) * (n:num) <= 2)
    ==> (prod_group:(num)group->(num)group->(num#num)group)
    ((modmul_group:num->(num)group) (m:num))
    ((modmul_group:num->(num)group) (n:num)) isomorphic_group
    (modmul_group:num->(num)group) ((m:num) * (n:num))) [7]
    proof
      assume (n:num) = 0 [8];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [COPRIME_0; ARITH]),6,8;
    ~((n:num) = 0)
    ==> (num_coprime:num#num->bool) ((m:num),(n:num))
    ==> ((m:num) <= 2 /\ (n:num) <= 2) = ((m:num) * (n:num) <= 2) /\
    (~((m:num) <= 2 /\ (n:num) <= 2) /\ ~((m:num) * (n:num) <= 2)
    ==> (prod_group:(num)group->(num)group->(num#num)group)
    ((modmul_group:num->(num)group) (m:num))
    ((modmul_group:num->(num)group) (n:num)) isomorphic_group
    (modmul_group:num->(num)group) ((m:num) * (n:num))) [9]
    proof
      assume ~((n:num) = 0) [10];
      (num_coprime:num#num->bool) ((m:num),(n:num))
      ==> ((m:num) <= 2 /\ (n:num) <= 2) = ((m:num) * (n:num) <= 2) /\
          (~((m:num) <= 2 /\ (n:num) <= 2) /\ ~((m:num) * (n:num) <= 2)
           ==> (prod_group:(num)group->(num)group->(num#num)group)
               ((modmul_group:num->(num)group) (m:num))
               ((modmul_group:num->(num)group) (n:num)) isomorphic_group
               (modmul_group:num->(num)group) ((m:num) * (n:num))) [11]
      proof
        assume (num_coprime:num#num->bool) ((m:num),(n:num)) [12];
        (m:num) = 1
        ==> ((m:num) <= 2 /\ (n:num) <= 2) = ((m:num) * (n:num) <= 2) /\
            (~((m:num) <= 2 /\ (n:num) <= 2) /\
             ~((m:num) * (n:num) <= 2)
             ==> (prod_group:(num)group->(num)group->(num#num)group)
                 ((modmul_group:num->(num)group) (m:num))
                 ((modmul_group:num->(num)group) (n:num)) isomorphic_group
                 (modmul_group:num->(num)group) ((m:num) * (n:num))) [13]
        proof
          assume (m:num) = 1 [14];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC
  [MULT_CLAUSES; ISOMORPHIC_PROD_TRIVIAL_GROUP; TRIVIAL_MODMUL_GROUP; ARITH]),6,10,12,14;
        ~((m:num) = 1)
        ==> ((m:num) <= 2 /\ (n:num) <= 2) = ((m:num) * (n:num) <= 2) /\
            (~((m:num) <= 2 /\ (n:num) <= 2) /\
             ~((m:num) * (n:num) <= 2)
             ==> (prod_group:(num)group->(num)group->(num#num)group)
                 ((modmul_group:num->(num)group) (m:num))
                 ((modmul_group:num->(num)group) (n:num)) isomorphic_group
                 (modmul_group:num->(num)group) ((m:num) * (n:num))) [15]
        proof
          assume ~((m:num) = 1) [16];
          (n:num) = 1
          ==> ((m:num) <= 2 /\ (n:num) <= 2) = ((m:num) * (n:num) <= 2) /\
              (~((m:num) <= 2 /\ (n:num) <= 2) /\
               ~((m:num) * (n:num) <= 2)
               ==> (prod_group:(num)group->(num)group->(num#num)group)
                   ((modmul_group:num->(num)group) (m:num))
                   ((modmul_group:num->(num)group) (n:num)) isomorphic_group
                   (modmul_group:num->(num)group) ((m:num) * (n:num))) [17]
          proof
            assume (n:num) = 1 [18];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [MULT_CLAUSES; ISOMORPHIC_PROD_TRIVIAL_GROUP; TRIVIAL_MODMUL_GROUP; ARITH]),6,10,12,16,18;
          ~((n:num) = 1)
          ==> ((m:num) <= 2 /\ (n:num) <= 2) = ((m:num) * (n:num) <= 2) /\
              (~((m:num) <= 2 /\ (n:num) <= 2) /\
               ~((m:num) * (n:num) <= 2)
               ==> (prod_group:(num)group->(num)group->(num#num)group)
                   ((modmul_group:num->(num)group) (m:num))
                   ((modmul_group:num->(num)group) (n:num)) isomorphic_group
                   (modmul_group:num->(num)group) ((m:num) * (n:num))) [19]
          proof
            assume ~((n:num) = 1) [20];
            ~((m:num) = 2 /\ (n:num) = 2) [21]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [COPRIME_REFL]),6,10,12,16,20;
            2 <= (m:num) /\ 2 <= (n:num) [22]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_ARITH_TAC),6,10,12,16,20;
            2 <= (m:num) /\
            2 <= (n:num) /\
            (num_coprime:num#num->bool) ((m:num),(n:num)) [23]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,10,12,16,20,22;
            (group_isomorphism:(num)group#(num#num)group->(num->num#num)->bool)
            ((modmul_group:num->(num)group) ((m:num) * (n:num)),
             (prod_group:(num)group->(num)group->(num#num)group)
             ((modmul_group:num->(num)group) (m:num))
             ((modmul_group:num->(num)group) (n:num)))
            (\(a:num). (a:num) MOD (m:num),(a:num) MOD (n:num)) [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC GROUP_ISOMORPHISM_PROD_MODMUL_GROUP),6,10,12,16,20,23;
            ?(f:num->num#num).
                (group_isomorphism:(num)group#(num#num)group->(num->num#num)->bool)
                ((modmul_group:num->(num)group) ((m:num) * (n:num)),
                 (prod_group:(num)group->(num)group->(num#num)group)
                 ((modmul_group:num->(num)group) (m:num))
                 ((modmul_group:num->(num)group) (n:num)))
                (f:num->num#num) [25]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\a. (a MOD m),(a MOD n)")),6,10,12,16,20,24;
            (modmul_group:num->(num)group) ((m:num) * (n:num)) isomorphic_group
            (prod_group:(num)group->(num)group->(num#num)group)
            ((modmul_group:num->(num)group) (m:num))
            ((modmul_group:num->(num)group) (n:num)) [26]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [isomorphic_group]),6,10,12,16,20,25;
            (prod_group:(num)group->(num)group->(num#num)group)
            ((modmul_group:num->(num)group) (m:num))
            ((modmul_group:num->(num)group) (n:num)) isomorphic_group
            (modmul_group:num->(num)group) ((m:num) * (n:num)) [27]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ISOMORPHIC_GROUP_SYM]),6,10,12,16,20,26;
            ~((m:num) = 2 /\ (n:num) = 2)
            ==> (prod_group:(num)group->(num)group->(num#num)group)
                ((modmul_group:num->(num)group) (m:num))
                ((modmul_group:num->(num)group) (n:num)) isomorphic_group
                (modmul_group:num->(num)group) ((m:num) * (n:num)) [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),6,10,12,16,20,27;
            ~((m:num) = 2 /\ (n:num) = 2) /\
            (~((m:num) = 2 /\ (n:num) = 2)
             ==> (prod_group:(num)group->(num)group->(num#num)group)
                 ((modmul_group:num->(num)group) (m:num))
                 ((modmul_group:num->(num)group) (n:num)) isomorphic_group
                 (modmul_group:num->(num)group) ((m:num) * (n:num))) [29]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),6,10,12,16,20,21,28;
            ((m:num) = 2 /\ (n:num) = 2) =
            ((m:num) * (n:num) = 0 \/
             (m:num) * (n:num) = 1 \/
             (m:num) * (n:num) = 2) /\
            (~((m:num) = 2 /\ (n:num) = 2) /\
             ~((m:num) * (n:num) = 0 \/
               (m:num) * (n:num) = 1 \/
               (m:num) * (n:num) = 2)
             ==> (prod_group:(num)group->(num)group->(num#num)group)
                 ((modmul_group:num->(num)group) (m:num))
                 ((modmul_group:num->(num)group) (n:num)) isomorphic_group
                 (modmul_group:num->(num)group) ((m:num) * (n:num))) [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MULT_EQ_0; MULT_EQ_1; MULT_EQ_2]),6,10,12,16,20,29;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [ARITH_RULE (parse_term "n <= 2 <=> n = 0 \\/ n = 1 \\/ n = 2")]),6,10,12,16,20,30;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "n = 1")),6,10,12,16,17,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "m = 1")),6,10,12,13,15;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),6,10,11;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n = 0")),6,7,9;
  (num_coprime:num#num->bool) ((m:num),(n:num))
  ==> ((m:num) <= 2 /\ (n:num) <= 2) = ((m:num) * (n:num) <= 2) /\
      (~((m:num) <= 2 /\ (n:num) <= 2) /\ ~((m:num) * (n:num) <= 2)
       ==> (prod_group:(num)group->(num)group->(num#num)group)
           ((modmul_group:num->(num)group) (m:num))
           ((modmul_group:num->(num)group) (n:num)) isomorphic_group
           (modmul_group:num->(num)group) ((m:num) * (n:num))) [31]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "m = 0")),3,5;
  ((m:num) <= 2 /\ (n:num) <= 2) = ((m:num) * (n:num) <= 2) /\
  (~((m:num) <= 2 /\ (n:num) <= 2) /\ ~((m:num) * (n:num) <= 2)
   ==> (prod_group:(num)group->(num)group->(num#num)group)
       ((modmul_group:num->(num)group) (m:num))
       ((modmul_group:num->(num)group) (n:num)) isomorphic_group
       (modmul_group:num->(num)group) ((m:num) * (n:num))) [32]
    by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),2,31;
  (trivial_group:(num#num)group->bool)
  ((prod_group:(num)group->(num)group->(num#num)group)
   ((modmul_group:num->(num)group) (m:num))
  ((modmul_group:num->(num)group) (n:num))) =
  (trivial_group:(num)group->bool)
  ((modmul_group:num->(num)group) ((m:num) * (n:num))) /\
  (~(trivial_group:(num#num)group->bool)
    ((prod_group:(num)group->(num)group->(num#num)group)
     ((modmul_group:num->(num)group) (m:num))
    ((modmul_group:num->(num)group) (n:num))) /\
   ~(trivial_group:(num)group->bool)
    ((modmul_group:num->(num)group) ((m:num) * (n:num)))
   ==> (prod_group:(num)group->(num)group->(num#num)group)
       ((modmul_group:num->(num)group) (m:num))
       ((modmul_group:num->(num)group) (n:num)) isomorphic_group
       (modmul_group:num->(num)group) ((m:num) * (n:num))) [33]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [TRIVIAL_PROD_GROUP; TRIVIAL_MODMUL_GROUP]),2,32;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC
  (MESON [ISOMORPHIC_TRIVIAL_GROUPS]
     (parse_term
        "(trivial_group G <=> trivial_group H) /\\\n    (~trivial_group G /\\ ~trivial_group H ==> G isomorphic_group H)\n    ==> G isomorphic_group H"))),2,33;
|miz}));;

let GROUP_POW_MODMUL_GROUP = Miz3_inline.prove_block
 (`!n a k. group_pow (modmul_group n) a k =
           if n <= 1 then 1 else (a EXP k) MOD n`,
  ("@binding:Library/modmul_group.ml:178:4:GROUP_POW_MODMUL_GROUP:0", {miz|proof
  let n be num;
  let a be num;
  group_pow (modmul_group n) a 0 = (if n <= 1 then 1 else a EXP 0 MOD n) [base]
  proof
    1 = (if n <= 1 then 1 else a EXP 0 MOD n) [sufficient]
    proof
      cases;
      suppose n <= 1 [case_hyp];
      qed by REWRITE_TAC, case_hyp;
      suppose ~(n <= 1) [case_hyp2];
        1 < n [sufficient4] by ASM_ARITH_TAC, case_hyp2;
        1 MOD n = 1 [sufficient3] by MATCH_MP_TAC MOD_LT, sufficient4;
        1 = 1 MOD n [sufficient2] by CONV_TAC SYM_CONV, case_hyp2, sufficient3;
        1 = a EXP 0 MOD n [reduced] by ASM_REWRITE_TAC [EXP], case_hyp2, sufficient2;
      qed by REWRITE_TAC, case_hyp2, reduced;
    end;
  qed by ASM_REWRITE_TAC [group_pow; MODMUL_GROUP], sufficient;
  now [step]
    let k be num;
    assume group_pow (modmul_group n) a k = (if n <= 1 then 1 else a EXP k MOD n) [hyp];
    thus group_pow (modmul_group n) a (SUC k) =
    (if n <= 1 then 1 else a EXP SUC k MOD n)
    proof
      (if n <= 1 then \a b. 1 else \a b. (a * b) MOD n) a
      (if n <= 1 then 1 else a EXP k MOD n) =
      (if n <= 1 then 1 else a EXP SUC k MOD n) [sufficient5]
      proof
        cases;
        suppose n <= 1 [case_hyp3];
        qed by REWRITE_TAC, case_hyp3;
        suppose ~(n <= 1) [case_hyp4];
          (\a b. (a * b) MOD n) a (if false then 1 else a EXP k MOD n) =
          (if false then 1 else a EXP SUC k MOD n) [reduced2] by (ASM_REWRITE_TAC [EXP] THEN MESON_TAC [MOD_MULT_MOD2; MOD_MOD_REFL; MOD_EXP_MOD]), hyp, case_hyp4;
        qed by REWRITE_TAC, case_hyp4, reduced2;
      end;
    qed by ASM_REWRITE_TAC [group_pow; MODMUL_GROUP], hyp, sufficient5;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let GROUP_ELEMENT_ORDER_MODMUL_GROUP = Miz3_inline.prove_block
 (`!n a. a IN group_carrier(modmul_group n)
         ==> group_element_order (modmul_group n) a = order n a`,
  ("@binding:Library/modmul_group.ml:187:4:GROUP_ELEMENT_ORDER_MODMUL_GROUP:0", {miz|proof
  let n a be num;
  assume a IN group_carrier (modmul_group n) [hyp];
  now [sufficient3]
    let k be num;
    thus group_pow (modmul_group n) a k = group_id (modmul_group n) <=>
    (a EXP k == 1) (mod n)
    proof
      a IN (if n <= 1 then {1} else {m | m < n /\ coprime (m,n)})
      ==> ((if n <= 1 then 1 else a EXP k MOD n) = 1 <=>
           (a EXP k == 1) (mod n)) [sufficient6]
      proof
        cases;
        suppose n <= 1 [case_hyp];
        qed by ASM_SIMP_TAC [IN_SING; EXP_ONE; CONG], case_hyp;
        suppose ~(n <= 1) [case_hyp2];
          now [sufficient9]
            assume 1 < n [hyp2];
            thus a EXP k MOD n = 1 <=> a EXP k MOD n = 1 MOD n by ASM_SIMP_TAC [MOD_LT], hyp2;
          end;
          a EXP k MOD n = 1 <=> a EXP k MOD n = 1 MOD n [sufficient8] by RULE_ASSUM_TAC (REWRITE_RULE [NOT_LE]), case_hyp2, sufficient9;
          a IN {m | m < n /\ coprime (m,n)}
          ==> (a EXP k MOD n = 1 <=> a EXP k MOD n = 1 MOD n) [sufficient7] by DISCH_THEN (K ALL_TAC), case_hyp2, sufficient8;
          a IN {m | m < n /\ coprime (m,n)}
          ==> ((if false then 1 else a EXP k MOD n) = 1 <=>
               (a EXP k == 1) (mod n)) [reduced] by ASM_SIMP_TAC [IN_SING; EXP_ONE; CONG], case_hyp2, sufficient7;
        qed by REWRITE_TAC, case_hyp2, reduced;
      end;
      a IN group_carrier (modmul_group n)
      ==> ((if n <= 1 then 1 else a EXP k MOD n) = group_id (modmul_group n) <=>
           (a EXP k == 1) (mod n)) [sufficient5] by REWRITE_TAC [MODMUL_GROUP], sufficient6;
      a IN group_carrier (modmul_group n)
      ==> (group_pow (modmul_group n) a k = group_id (modmul_group n) <=>
           (a EXP k == 1) (mod n)) [sufficient4] by REWRITE_TAC [GROUP_POW_MODMUL_GROUP], sufficient5;
    qed by MATCH_MP_TAC, sufficient4, hyp;
  end;
  forall n'.
      group_pow (modmul_group n) a n' = group_id (modmul_group n) <=>
      (a EXP n' == 1) (mod n) [sufficient2] by X_GEN_TAC `k:num`, hyp, sufficient3;
  forall n'.
      group_pow (modmul_group n) a n' = group_id (modmul_group n) <=>
      order n a divides n' [sufficient] by REWRITE_TAC [GSYM ORDER_DIVIDES], sufficient2;
qed by ASM_SIMP_TAC [GROUP_ELEMENT_ORDER_UNIQUE], hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Existence of primitive roots in group-theoretic language.                 *)
(* ------------------------------------------------------------------------- *)

let CYCLIC_MODMUL_GROUP = Miz3_inline.prove_block
 (`!n. cyclic_group(modmul_group n) <=>
       n = 0 \/ n = 1 \/ n = 2 \/ n = 4 \/
       ?p k. prime p /\ 3 <= p /\ (n = p EXP k \/ n = 2 * p EXP k)`,
  ("@binding:Library/modmul_group.ml:204:4:CYCLIC_MODMUL_GROUP:0", {miz|proof
  let n be num;
  cases;
  suppose n <= 2 [case_hyp];
  qed by (ASM_SIMP_TAC [TRIVIAL_MODMUL_GROUP; TRIVIAL_IMP_CYCLIC_GROUP] THEN ASM_ARITH_TAC), case_hyp;
  suppose ~(n <= 2) [case_hyp2];
    now [sufficient]
      assume 2 < n [hyp];
      thus cyclic_group (modmul_group n) <=>
      n = 0 \/
      n = 1 \/
      n = 2 \/
      n = 4 \/
      (exists p k. prime p /\ 3 <= p /\ (n = p EXP k \/ n = 2 * p EXP k))
      proof
        (exists a. (a < n /\ coprime (a,n)) /\ order n a = phi n)
        ==> (exists x. order n x = phi n) [forward] by MESON_TAC [], hyp;
        (exists x. order n x = phi n)
        ==> (exists a. (a < n /\ coprime (a,n)) /\ order n a = phi n) [backward]
        proof
          assume exists x. order n x = phi n [given];
          consider k such that order n k = phi n [given_fact] by MESON_TAC, given;
          take k MOD n;
          (k MOD n == k) (mod n) [sufficient16] by REWRITE_TAC [CONG_LMOD; CONG_REFL];
          order n (k MOD n) = order n k [sufficient15] by MATCH_MP_TAC ORDER_CONG, sufficient16;
          order n (k MOD n) = phi n [sufficient14] by FIRST_X_ASSUM ((o) SUBST1_TAC SYM), hyp, given_fact, sufficient15;
          (0 = order n (k MOD n) ==> ~(phi n = 0)) /\ order n (k MOD n) = phi n [sufficient13] by ASM_SIMP_TAC [PHI_EQ_0; ARITH_RULE `2 < n ==> ~(n = 0)`], hyp, given_fact, sufficient14;
          (order n (k MOD n) = 0 ==> ~(0 = phi n)) /\ order n (k MOD n) = phi n [sufficient12] by GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [EQ_SYM_EQ], hyp, given_fact, sufficient13;
          (~coprime (n,k MOD n) ==> ~(order n (k MOD n) = phi n)) /\
          order n (k MOD n) = phi n [sufficient11] by SIMP_TAC [GSYM ORDER_EQ_0], hyp, given_fact, sufficient12;
          (~coprime (k MOD n,n) ==> ~(order n (k MOD n) = phi n)) /\
          order n (k MOD n) = phi n [sufficient10] by ONCE_REWRITE_TAC [COPRIME_SYM], sufficient11;
          coprime (k MOD n,n) /\ order n (k MOD n) = phi n [sufficient9] by MATCH_MP_TAC (TAUT `(~p ==> ~q) /\ q ==> p /\ q`), sufficient10;
        qed by ASM_SIMP_TAC [MOD_LT_EQ; ARITH_RULE `2 < n ==> ~(n = 0)`], hyp, given_fact, sufficient9;
        (exists a. (a < n /\ coprime (a,n)) /\ order n a = phi n) <=>
        (exists x. order n x = phi n) [sufficient8] by EQ_TAC, forward, backward;
        ((exists x. order n x = phi n) <=>
         n = 2 \/
         n = 4 \/
         (exists p k. prime p /\ 3 <= p /\ (n = p EXP k \/ n = 2 * p EXP k)))
        ==> ((exists a. (a < n /\ coprime (a,n)) /\ order n a = phi n) <=>
             n = 2 \/
             n = 4 \/
             (exists p k.
                  prime p /\ 3 <= p /\ (n = p EXP k \/ n = 2 * p EXP k))) [sufficient7] by DISCH_THEN ((o) SUBST1_TAC SYM), hyp, sufficient8;
        ((exists x. order n x = phi n) <=>
         n = 2 \/
         n = 4 \/
         (exists p k. prime p /\ 3 <= p /\ (n = p EXP k \/ n = 2 * p EXP k)))
        ==> ((exists a.
                  ~(a IN {m | m < n /\ coprime (m,n)} ==> ~(order n a = phi n))) <=>
             n = 2 \/
             n = 4 \/
             (exists p k.
                  ~(prime p ==> ~(3 <= p /\ (n = p EXP k \/ n = 2 * p EXP k))))) [sufficient6] by REWRITE_TAC [IN_ELIM_THM; NOT_IMP], sufficient7;
        ((exists x. order n x = phi n) <=>
         n = 0 \/
         n = 2 \/
         n = 4 \/
         (exists p k. prime p /\ 3 <= p /\ (n = p EXP k \/ n = 2 * p EXP k)))
        ==> ((exists a.
                  ~(a IN group_carrier (modmul_group n)
                    ==> ~(order n a = CARD (group_carrier (modmul_group n))))) <=>
             n = 0 \/
             n = 1 \/
             n = 2 \/
             n = 4 \/
             (exists p k.
                  ~(prime p ==> ~(3 <= p /\ (n = p EXP k \/ n = 2 * p EXP k))))) [sufficient5] by ASM_SIMP_TAC
          [ORDER_MODMUL_GROUP;
          FINITE_MODMUL_GROUP;
          MODMUL_GROUP;
          ARITH_RULE `2 < n ==> ~(n = 0) /\ ~(n = 1) /\ ~(n <= 1)`], hyp, sufficient6;
        (exists a.
             ~(a IN group_carrier (modmul_group n)
               ==> ~(order n a = CARD (group_carrier (modmul_group n))))) <=>
        n = 0 \/
        n = 1 \/
        n = 2 \/
        n = 4 \/
        (exists p k.
             ~(prime p ==> ~(3 <= p /\ (n = p EXP k \/ n = 2 * p EXP k)))) [sufficient4] by MP_TAC (SPEC `n:num` PRIMITIVE_ROOT_EXISTS), hyp, sufficient5;
        (exists a.
             ~(a IN group_carrier (modmul_group n)
               ==> ~(group_element_order (modmul_group n) a =
                     CARD (group_carrier (modmul_group n))))) <=>
        n = 0 \/
        n = 1 \/
        n = 2 \/
        n = 4 \/
        (exists p k.
             ~(prime p ==> ~(3 <= p /\ (n = p EXP k \/ n = 2 * p EXP k)))) [sufficient3] by SIMP_TAC [GROUP_ELEMENT_ORDER_MODMUL_GROUP], hyp, sufficient4;
        (exists a.
             a IN group_carrier (modmul_group n) /\
             group_element_order (modmul_group n) a =
             CARD (group_carrier (modmul_group n))) <=>
        n = 0 \/
        n = 1 \/
        n = 2 \/
        n = 4 \/
        (exists p k. prime p /\ 3 <= p /\ (n = p EXP k \/ n = 2 * p EXP k)) [sufficient2] by ONCE_REWRITE_TAC [TAUT `p /\ q <=> ~(p ==> ~q)`], sufficient3;
      qed by SIMP_TAC [CYCLIC_GROUP_ELEMENT_ORDER; FINITE_MODMUL_GROUP], hyp, sufficient2;
    end;
  qed by RULE_ASSUM_TAC (REWRITE_RULE [NOT_LE]), case_hyp2, sufficient;
end;
|miz}));;

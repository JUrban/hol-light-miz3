(* ========================================================================= *)
(* Construction of p-adic numbers.                                           *)
(* ========================================================================= *)

needs "Library/prime.ml";;              (* For the "index" function only *)
needs "Multivariate/metric.ml";;        (* For metric spaces             *)

(* ------------------------------------------------------------------------- *)
(* p-adic norm on the rationals (call it "qnorm" then extend it to "pnorm"). *)
(* ------------------------------------------------------------------------- *)

let [qnorm_def; QNORM_EQ_0; QNORM_ABS] =
  let qnorm_exists = prove
   (`?qnorm.
          (!p m n. prime p /\ ~(m = 0) /\ ~(n = 0)
                   ==> qnorm p (&m / &n) =
                       &p pow (index p n) / &p pow (index p m)) /\
          (!p x. qnorm p x = &0 <=> ~prime p \/ ~rational x \/ x = &0) /\
          (!p x. qnorm p (abs x) = qnorm p x)`,
    SUBGOAL_THEN
     `?padic. !p m n.
          padic p (&m / &n) =
          if ~prime p \/ m = 0 \/ n = 0 then &0
          else &p pow (index p n) / &p pow (index p m)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SKOLEM_THM] THEN GEN_TAC THEN
      REWRITE_TAC[FORALL_UNPAIR_THM] THEN
      GEN_REWRITE_TAC BINDER_CONV [GSYM FUN_EQ_THM] THEN
      GEN_REWRITE_TAC (BINDER_CONV o LAND_CONV) [GSYM o_DEF] THEN
      CONV_TAC (ONCE_DEPTH_CONV SYM_CONV) THEN
      GEN_REWRITE_TAC I [GSYM FUNCTION_FACTORS_LEFT] THEN
      REWRITE_TAC[FORALL_PAIR_THM] THEN
      MAP_EVERY X_GEN_TAC [`a1:num`; `b1:num`; `a2:num`; `b2:num`] THEN
      ASM_CASES_TAC `prime p` THEN ASM_REWRITE_TAC[real_div] THEN
      MAP_EVERY (fun t ->
        ASM_CASES_TAC t THENL
         [ASM_REWRITE_TAC[] THEN
          ASM_METIS_TAC[REAL_INV_EQ_0; REAL_ENTIRE; REAL_OF_NUM_EQ];
          ALL_TAC]) [`a1 = 0`; `a2 = 0`; `b1 = 0`; `b2 = 0`] THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
      ASM_SIMP_TAC[REAL_POW_EQ_0; REAL_OF_NUM_EQ; REAL_FIELD
       `~(y1 = &0) /\ ~(y2 = &0)
        ==> (x1 * inv y1 = x2 * inv y2 <=> x1 * y2 = x2 * y1)`] THEN
      REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_POW; REAL_OF_NUM_EQ] THEN
      REWRITE_TAC[GSYM EXP_ADD] THEN DISCH_THEN(MP_TAC o AP_TERM `index p`) THEN
      ASM_SIMP_TAC[ONCE_REWRITE_RULE[ADD_SYM] INDEX_MUL];
      EXISTS_TAC `\p x. if rational x then (padic:num->real->real) p (abs x)
                        else &0` THEN
      ASM_SIMP_TAC[RATIONAL_ABS_EQ; REAL_ABS_ABS; RATIONAL_CLOSED] THEN
      REWRITE_TAC[MESON[]
       `((if q then y else &0) = &0 <=> ~p \/ ~q \/ x = &0) <=>
        (q ==> (y = &0 <=> ~p \/ x = &0))`] THEN
      REWRITE_TAC[RATIONAL_ALT; LEFT_IMP_EXISTS_THM] THEN
      ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ABS_NUM] THEN
      MAP_EVERY X_GEN_TAC [`p:num`; `x:real`; `m:num`; `n:num`] THEN
      ASM_CASES_TAC `prime p` THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN REWRITE_TAC[REAL_DIV_EQ_0; REAL_POW_EQ_0] THEN
      ASM_SIMP_TAC[REAL_ABS_ZERO; real_div; REAL_MUL_LZERO; INDEX_EQ_0] THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
      ASM_SIMP_TAC[REAL_OF_NUM_EQ] THEN MATCH_MP_TAC(REAL_ARITH
       `~(a = &0) ==> abs x = a ==> ~(x = &0)`) THEN
      ASM_REWRITE_TAC[REAL_ENTIRE; REAL_INV_EQ_0; REAL_OF_NUM_EQ]]) in
  CONJUNCTS(new_specification ["qnorm"] qnorm_exists);;

let qnorm = Miz3_inline.prove
 (`!p m n. qnorm p (&m / &n) =
           if ~prime p \/ m = 0 \/ n = 0 then &0
           else &p pow (index p n) / &p pow (index p m)`,
  ("@binding:Examples/padics.ml:66:4:qnorm:0", {miz|!p m n. (qnorm p (&m / &n) =
(if ~prime p \/ m = 0 \/ n = 0
 then &0
 else &p pow index p n / &p pow index p m))
proof
  let p m n be num;
  cases;
  suppose ~prime p \/ m = 0 \/ n = 0 [case_hyp];
  qed by ASM_SIMP_TAC [RATIONAL_CLOSED; QNORM_EQ_0; REAL_DIV_EQ_0; REAL_OF_NUM_EQ], case_hyp;
  suppose ~(~prime p \/ m = 0 \/ n = 0) [case_hyp2];
    now [sufficient]
      assume prime p /\ ~(m = 0) /\ ~(n = 0) [hyp];
      thus qnorm p (&m / &n) = &p pow index p n / &p pow index p m by ASM_SIMP_TAC [qnorm_def], hyp;
    end;
    qnorm p (&m / &n) = &p pow index p n / &p pow index p m [reduced] by RULE_ASSUM_TAC (REWRITE_RULE [DE_MORGAN_THM]), case_hyp2, sufficient;
  qed by REWRITE_TAC, case_hyp2, reduced;
end;
|miz}));;

let QNORM_NEG = Miz3_inline.prove
 (`!p x. qnorm p (--x) = qnorm p x`,
  ("@binding:Examples/padics.ml:74:4:QNORM_NEG:0", {miz|forall p x. qnorm p (--x) = qnorm p x by MESON_TAC [QNORM_ABS; REAL_ABS_NEG];
|miz}));;

let QNORM_0 = Miz3_inline.prove
 (`!p. qnorm p (&0) = &0`,
  ("@binding:Examples/padics.ml:78:4:QNORM_0:0", {miz|forall p. qnorm p (&0) = &0 by REWRITE_TAC [QNORM_EQ_0];
|miz}));;

let QNORM_MUL = Miz3_inline.prove
 (`!p x y. (rational (x * y) ==> rational x /\ rational y)
           ==> qnorm p (x * y) = qnorm p x * qnorm p y`,
  ("@binding:Examples/padics.ml:82:4:QNORM_MUL:0", {miz|forall p x y.
    (rational (x * y) ==> rational x /\ rational y)
    ==> qnorm p (x * y) = qnorm p x * qnorm p y
proof
  let p be num;
  let x y be real;
  now [sufficient]
    assume prime p [hyp];
    assume rational x [hyp2];
    assume rational y [hyp3];
    thus (rational (x * y) ==> rational x /\ rational y)
    ==> qnorm p (x * y) = qnorm p x * qnorm p y
    proof
      now [sufficient7]
        let a1 b1 be num;
        thus ~(b1 = 0) /\ abs x = &a1 / &b1
        ==> (forall p'' q'.
                 ~(q' = 0) /\ abs y = &p'' / &q'
                 ==> qnorm p (&a1 / &b1 * &p'' / &q') =
                     qnorm p (&a1 / &b1) * qnorm p (&p'' / &q'))
        proof
          assume ~(b1 = 0) /\ abs x = &a1 / &b1 [hyp4];
          now [sufficient8]
            let a2 b2 be num;
            thus ~(b2 = 0) /\ abs y = &a2 / &b2
            ==> qnorm p (&a1 / &b1 * &a2 / &b2) =
                qnorm p (&a1 / &b1) * qnorm p (&a2 / &b2)
            proof
              assume ~(b2 = 0) /\ abs y = &a2 / &b2 [hyp5];
              (if a1 = 0 \/ a2 = 0
               then &0
               else &p pow index p (b1 * b2) / &p pow index p (a1 * a2)) =
              (if a1 = 0 then &0 else &p pow index p b1 / &p pow index p a1) *
              (if a2 = 0 then &0 else &p pow index p b2 / &p pow index p a2) [sufficient11]
              proof
                cases;
                suppose a1 = 0 [case_hyp];
                qed by ASM_REWRITE_TAC [REAL_MUL_LZERO], hyp, hyp4, hyp5, case_hyp;
                suppose ~(a1 = 0) [case_hyp2];
                  (if a2 = 0
                   then &0
                   else &p pow index p (b1 * b2) / &p pow index p (a1 * a2)) =
                  &p pow index p b1 / &p pow index p a1 *
                  (if a2 = 0 then &0 else &p pow index p b2 / &p pow index p a2) [sufficient12]
                  proof
                    cases;
                    suppose a2 = 0 [case_hyp3];
                    qed by ASM_REWRITE_TAC [REAL_MUL_RZERO], hyp, hyp4, hyp5, case_hyp2, case_hyp3;
                    suppose ~(a2 = 0) [case_hyp4];
                      ~(p = 0) [fact] by MATCH_MP PRIME_IMP_NZ, hyp;
                      ~(p = 0)
                      ==> (&p pow index p b1 * &p pow index p b2) /
                          (&p pow index p a1 * &p pow index p a2) =
                          &p pow index p b1 / &p pow index p a1 *
                          &p pow index p b2 / &p pow index p a2 [sufficient15] by (REWRITE_TAC [GSYM REAL_OF_NUM_EQ] THEN CONV_TAC REAL_FIELD), hyp, hyp4, hyp5, case_hyp2, case_hyp4;
                      (&p pow index p b1 * &p pow index p b2) /
                      (&p pow index p a1 * &p pow index p a2) =
                      &p pow index p b1 / &p pow index p a1 *
                      &p pow index p b2 / &p pow index p a2 [sufficient14] by MATCH_MP_TAC, sufficient15, fact;
                      &p pow index p (b1 * b2) / &p pow index p (a1 * a2) =
                      &p pow index p b1 / &p pow index p a1 *
                      &p pow index p b2 / &p pow index p a2 [sufficient13] by ASM_SIMP_TAC [INDEX_MUL; REAL_POW_ADD], hyp, hyp4, hyp5, case_hyp2, case_hyp4, sufficient14;
                    qed by ASM_REWRITE_TAC [REAL_MUL_RZERO], hyp, hyp4, hyp5, case_hyp2, case_hyp4, sufficient13;
                  end;
                qed by ASM_REWRITE_TAC [REAL_MUL_LZERO], hyp, hyp4, hyp5, case_hyp2, sufficient12;
              end;
              qnorm p (&(a1 * a2) * inv (&(b1 * b2))) =
              qnorm p (&a1 / &b1) * qnorm p (&a2 / &b2) [sufficient10] by ASM_REWRITE_TAC [qnorm; GSYM real_div; MULT_EQ_0], hyp, hyp4, hyp5, sufficient11;
              qnorm p ((&a1 * &a2) * inv (&b1) * inv (&b2)) =
              qnorm p (&a1 / &b1) * qnorm p (&a2 / &b2) [sufficient9] by REWRITE_TAC [GSYM REAL_INV_MUL; REAL_OF_NUM_MUL], sufficient10;
            qed by REWRITE_TAC
              [REAL_ARITH
                 `a1 / b1 * a2 / b2:real = (a1 * a2) * inv b1 * inv b2`], sufficient9;
          end;
        qed by MAP_EVERY X_GEN_TAC [`a2:num`; `b2:num`], hyp, hyp4, sufficient8;
      end;
      forall p' q.
          ~(q = 0) /\ abs x = &p' / &q
          ==> (forall p'' q'.
                   ~(q' = 0) /\ abs y = &p'' / &q'
                   ==> qnorm p (&p' / &q * &p'' / &q') =
                       qnorm p (&p' / &q) * qnorm p (&p'' / &q')) [sufficient6] by MAP_EVERY X_GEN_TAC [`a1:num`; `b1:num`], hyp, sufficient7;
      rational x
      ==> rational y
      ==> qnorm p (abs x * abs y) = qnorm p (abs x) * qnorm p (abs y) [sufficient5] by SIMP_TAC [RATIONAL_ALT; LEFT_IMP_EXISTS_THM], hyp, sufficient6;
      qnorm p (abs x * abs y) = qnorm p (abs x) * qnorm p (abs y) [sufficient4] by MAP_EVERY UNDISCH_TAC [`rational y`; `rational x`], hyp, hyp2, hyp3, sufficient5;
      qnorm p (abs (x * y)) = qnorm p (abs x) * qnorm p (abs y) [sufficient3] by REWRITE_TAC [REAL_ABS_MUL], sufficient4;
      qnorm p (x * y) = qnorm p x * qnorm p y [sufficient2] by ONCE_REWRITE_TAC [GSYM QNORM_ABS], sufficient3;
    qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, sufficient2;
  end;
qed by MAP_EVERY
  (fun t ->
     thenl_ (ASM_CASES_TAC t)
       [ALL_TAC; ASM_METIS_TAC [QNORM_EQ_0; REAL_ENTIRE]])
  [`prime p`; `rational x`; `rational y`], sufficient;
|miz}));;

let QNORM_1 = Miz3_inline.prove
 (`!p. qnorm p (&1) = if prime p then &1 else &0`,
  ("@binding:Examples/padics.ml:105:4:QNORM_1:0", {miz|forall p. qnorm p (&1) = (if prime p then &1 else &0)
proof
  let p be num;
  cases;
  suppose prime p [case_hyp];
    ~(&1 = &0) /\ qnorm p (&1 * &1) = qnorm p (&1) [sufficient2] by (REWRITE_TAC [REAL_MUL_LID] THEN CONV_TAC REAL_RAT_REDUCE_CONV), case_hyp;
    ~(qnorm p (&1) = &0) /\ qnorm p (&1) * qnorm p (&1) = qnorm p (&1) [sufficient] by ASM_SIMP_TAC [QNORM_EQ_0; RATIONAL_CLOSED; GSYM QNORM_MUL], case_hyp, sufficient2;
    qnorm p (&1) = &1 [reduced] by MATCH_MP_TAC (REAL_RING `~(x = &0) /\ x * x = x ==> x = &1`), sufficient;
  qed by REWRITE_TAC, case_hyp, reduced;
  suppose ~prime p [case_hyp2];
  qed by ASM_REWRITE_TAC [QNORM_EQ_0], case_hyp2;
end;
|miz}));;

let QNORM_INV = Miz3_inline.prove
 (`!p x. rational x ==> qnorm p (inv x) = inv(qnorm p x)`,
  ("@binding:Examples/padics.ml:112:4:QNORM_INV:0", {miz|forall p x. rational x ==> qnorm p (inv x) = inv (qnorm p x)
proof
  let p be num;
  let x be real;
  assume rational x [hyp];
  cases;
  suppose x = &0 [case_hyp];
  qed by ASM_REWRITE_TAC [REAL_INV_0; QNORM_0], case_hyp;
  suppose ~(x = &0) [case_hyp2];
    cases;
    suppose prime p [case_hyp3];
      qnorm p (inv x) * qnorm p x = &1 [sufficient] by ASM_SIMP_TAC [GSYM QNORM_MUL; RATIONAL_CLOSED; REAL_MUL_LINV; QNORM_1], hyp, case_hyp2, case_hyp3;
    qed by MATCH_MP_TAC (REAL_FIELD `x * y = &1 ==> x = inv y`), sufficient;
    suppose ~prime p [case_hyp4];
    qed by ASM_METIS_TAC [QNORM_EQ_0; REAL_INV_0], hyp, case_hyp2, case_hyp4;
  end;
end;
|miz}));;

let QNORM_POS_LE = Miz3_inline.prove
 (`!p x. &0 <= qnorm p x`,
  ("@binding:Examples/padics.ml:121:4:QNORM_POS_LE:0", {miz|forall p x. &0 <= qnorm p x
proof
  let p be num;
  let x be real;
  prime p /\ rational x /\ ~(x = &0) ==> &0 <= qnorm p x [sufficient2]
  proof
    assume prime p /\ rational x /\ ~(x = &0) [hyp];
    prime p [part] by MESON_TAC, hyp;
    rational x [part2] by MESON_TAC, hyp;
    ~(x = &0) [part3] by MESON_TAC, hyp;
    forall p' q.
        ~(q = 0) /\ abs x = &p' / &q
        ==> ~(abs x = &0)
        ==> &0 <= qnorm p (&p' / &q) [sufficient6] by (SIMP_TAC [REAL_DIV_EQ_0; REAL_OF_NUM_EQ] THEN ASM_SIMP_TAC [qnorm_def; REAL_LE_DIV; REAL_POW_LE; REAL_POS]), part;
    forall p' q.
        ~(q = 0) /\ abs x = &p' / &q
        ==> ~(x = &0)
        ==> &0 <= qnorm p (&p' / &q) [sufficient5] by ONCE_REWRITE_TAC [GSYM REAL_ABS_ZERO], sufficient6;
    rational x ==> ~(x = &0) ==> &0 <= qnorm p (abs x) [sufficient4] by SIMP_TAC [RATIONAL_ALT; LEFT_IMP_EXISTS_THM], part, sufficient5;
    &0 <= qnorm p (abs x) [sufficient3] by MAP_EVERY UNDISCH_TAC [`~(x = &0)`; `rational x`], part, part2, part3, sufficient4;
  qed by ONCE_REWRITE_TAC [GSYM QNORM_ABS], sufficient3;
  ~(qnorm p x = &0) ==> &0 <= qnorm p x [sufficient] by REWRITE_TAC [QNORM_EQ_0; DE_MORGAN_THM], sufficient2;
qed by MATCH_MP_TAC (REAL_ARITH `(~(x = &0) ==> &0 <= x) ==> &0 <= x`), sufficient;
|miz}));;

let QNORM_POS_LT = Miz3_inline.prove
 (`!p x. &0 < qnorm p x <=> prime p /\ rational x /\ ~(x = &0)`,
  ("@binding:Examples/padics.ml:133:4:QNORM_POS_LT:0", {miz|forall p x. &0 < qnorm p x <=> prime p /\ rational x /\ ~(x = &0)
proof
  forall p x.
      &0 <= qnorm p x /\ ~(qnorm p x = &0) <=>
      prime p /\ rational x /\ ~(x = &0) [sufficient] by (REWRITE_TAC [QNORM_POS_LE; QNORM_EQ_0] THEN CONV_TAC TAUT);
qed by REWRITE_TAC [REAL_ARITH `&0 < x <=> &0 <= x /\ ~(x = &0)`], sufficient;
|miz}));;

let QNORM_ULTRA = Miz3_inline.prove
 (`!p x y. (rational(x + y) ==> rational x /\ rational y)
           ==> qnorm p (x + y) <= max (qnorm p x) (qnorm p y)`,
  ("@binding:Examples/padics.ml:138:4:QNORM_ULTRA:0", {miz|!(p:num) (x:real) (y:real).
    ((rational:real->bool)
     ((real_add:real->real->real) (x:real) (y:real))
     ==> (rational:real->bool) (x:real) /\
         (rational:real->bool) (y:real))
    ==> (real_le:real->real->bool)
        ((qnorm:num->real->real) (p:num)
        ((real_add:real->real->real) (x:real) (y:real)))
        ((real_max:real->real->real)
         ((qnorm:num->real->real) (p:num) (x:real))
        ((qnorm:num->real->real) (p:num) (y:real))) [1]
proof
  !(x:real) (y:real) (p:num).
      ((rational:real->bool)
       ((real_add:real->real->real) (x:real) (y:real))
       ==> (rational:real->bool) (x:real) /\
           (rational:real->bool) (y:real))
      ==> (real_le:real->real->bool)
          ((qnorm:num->real->real) (p:num)
          ((real_add:real->real->real) (x:real) (y:real)))
          ((real_max:real->real->real)
           ((qnorm:num->real->real) (p:num) (x:real))
          ((qnorm:num->real->real) (p:num) (y:real))) [2]
  proof
    let x y be real;
    let p be num;
    (x:real) = (real_of_num:num->real)0
    ==> ((rational:real->bool) ((real_add:real->real->real) (x:real) (y:real))
    ==> (rational:real->bool) (x:real) /\ (rational:real->bool) (y:real))
    ==> (real_le:real->real->bool)
    ((qnorm:num->real->real) (p:num)
    ((real_add:real->real->real) (x:real) (y:real)))
    ((real_max:real->real->real) ((qnorm:num->real->real) (p:num) (x:real))
    ((qnorm:num->real->real) (p:num) (y:real))) [3]
    proof
      assume (x:real) = (real_of_num:num->real)0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [REAL_ADD_LID; REAL_ARITH (parse_term "y <= max x y")]),4;
    ~((x:real) = (real_of_num:num->real)0)
    ==> ((rational:real->bool) ((real_add:real->real->real) (x:real) (y:real))
    ==> (rational:real->bool) (x:real) /\ (rational:real->bool) (y:real))
    ==> (real_le:real->real->bool)
    ((qnorm:num->real->real) (p:num)
    ((real_add:real->real->real) (x:real) (y:real)))
    ((real_max:real->real->real) ((qnorm:num->real->real) (p:num) (x:real))
    ((qnorm:num->real->real) (p:num) (y:real))) [5]
    proof
      assume ~((x:real) = (real_of_num:num->real)0) [6];
      (y:real) = (real_of_num:num->real)0
      ==> ((rational:real->bool)
           ((real_add:real->real->real) (x:real) (y:real))
           ==> (rational:real->bool) (x:real) /\
               (rational:real->bool) (y:real))
      ==> (real_le:real->real->bool)
          ((qnorm:num->real->real) (p:num)
          ((real_add:real->real->real) (x:real) (y:real)))
          ((real_max:real->real->real)
           ((qnorm:num->real->real) (p:num) (x:real))
          ((qnorm:num->real->real) (p:num) (y:real))) [7]
      proof
        assume (y:real) = (real_of_num:num->real)0 [8];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [REAL_ADD_RID; REAL_ARITH (parse_term "x <= max x y")]),6,8;
      ~((y:real) = (real_of_num:num->real)0)
      ==> ((rational:real->bool)
           ((real_add:real->real->real) (x:real) (y:real))
           ==> (rational:real->bool) (x:real) /\
               (rational:real->bool) (y:real))
      ==> (real_le:real->real->bool)
          ((qnorm:num->real->real) (p:num)
          ((real_add:real->real->real) (x:real) (y:real)))
          ((real_max:real->real->real)
           ((qnorm:num->real->real) (p:num) (x:real))
          ((qnorm:num->real->real) (p:num) (y:real))) [9]
      proof
        assume ~((y:real) = (real_of_num:num->real)0) [10];
        (prime:num->bool) (p:num)
        ==> ((rational:real->bool)
             ((real_add:real->real->real) (x:real) (y:real))
             ==> (rational:real->bool) (x:real) /\
                 (rational:real->bool) (y:real))
        ==> (real_le:real->real->bool)
            ((qnorm:num->real->real) (p:num)
            ((real_add:real->real->real) (x:real) (y:real)))
            ((real_max:real->real->real)
             ((qnorm:num->real->real) (p:num) (x:real))
            ((qnorm:num->real->real) (p:num) (y:real))) [11]
        proof
          assume (prime:num->bool) (p:num) [12];
          (rational:real->bool)
          ((real_add:real->real->real) (x:real) (y:real))
          ==> ((rational:real->bool)
               ((real_add:real->real->real) (x:real) (y:real))
               ==> (rational:real->bool) (x:real) /\
                   (rational:real->bool) (y:real))
          ==> (real_le:real->real->bool)
              ((qnorm:num->real->real) (p:num)
              ((real_add:real->real->real) (x:real) (y:real)))
              ((real_max:real->real->real)
               ((qnorm:num->real->real) (p:num) (x:real))
              ((qnorm:num->real->real) (p:num) (y:real))) [13]
          proof
            assume (rational:real->bool)
                   ((real_add:real->real->real) (x:real) (y:real)) [14];
            !(x:real) (y:real).
                (~((x:real) = (real_of_num:num->real)0)
                 ==> ~((y:real) = (real_of_num:num->real)0)
                 ==> (prime:num->bool) (p:num)
                 ==> (rational:real->bool)
                     ((real_add:real->real->real) (x:real) (y:real))
                 ==> (rational:real->bool) (x:real) /\
                     (rational:real->bool) (y:real)
                 ==> (real_le:real->real->bool)
                     ((qnorm:num->real->real) (p:num)
                     ((real_add:real->real->real) (x:real) (y:real)))
                     ((real_max:real->real->real)
                      ((qnorm:num->real->real) (p:num) (x:real))
                     ((qnorm:num->real->real) (p:num) (y:real))))
                ==> ~((y:real) = (real_of_num:num->real)0)
                ==> ~((x:real) = (real_of_num:num->real)0)
                ==> (prime:num->bool) (p:num)
                ==> (rational:real->bool)
                    ((real_add:real->real->real) (y:real) (x:real))
                ==> (rational:real->bool) (y:real) /\
                    (rational:real->bool) (x:real)
                ==> (real_le:real->real->bool)
                    ((qnorm:num->real->real) (p:num)
                    ((real_add:real->real->real) (y:real) (x:real)))
                    ((real_max:real->real->real)
                     ((qnorm:num->real->real) (p:num) (y:real))
                    ((qnorm:num->real->real) (p:num) (x:real))) [15]
              from MESON_TAC [REAL_ADD_SYM; REAL_ARITH (parse_term "max a b = max b a")];
            !(x:real) (y:real).
                (rational:real->bool) (y:real)
                ==> (rational:real->bool) (x:real)
                ==> (rational:real->bool)
                    ((real_add:real->real->real) (x:real) (y:real))
                ==> (prime:num->bool) (p:num)
                ==> ~((y:real) = (real_of_num:num->real)0)
                ==> ~((x:real) = (real_of_num:num->real)0)
                ==> (real_le:real->real->bool)
                    ((real_abs:real->real) (y:real))
                    ((real_abs:real->real) (x:real))
                ==> (real_le:real->real->bool)
                    ((qnorm:num->real->real) (p:num)
                    ((real_add:real->real->real) (x:real) (y:real)))
                    ((real_max:real->real->real)
                     ((qnorm:num->real->real) (p:num) (x:real))
                    ((qnorm:num->real->real) (p:num) (y:real))) [16]
            proof
              let x y be real;
              assume (rational:real->bool) (y:real) [17];
              assume (rational:real->bool) (x:real) [18];
              assume (rational:real->bool)
                     ((real_add:real->real->real) (x:real) (y:real)) [19];
              assume (prime:num->bool) (p:num) [20];
              assume ~((y:real) = (real_of_num:num->real)0) [21];
              assume ~((x:real) = (real_of_num:num->real)0) [22];
              assume (real_le:real->real->bool)
                     ((real_abs:real->real) (y:real))
                     ((real_abs:real->real) (x:real)) [23];
              !(a1:num) (b1:num).
                  ~((b1:num) = 0) /\
                  (real_abs:real->real) (x:real) =
                  (real_div:real->real->real)
                  ((real_of_num:num->real)(a1:num))
                  ((real_of_num:num->real)(b1:num))
                  ==> (!(p':num) (q:num).
                           ~((q:num) = 0) /\
                           (real_abs:real->real) (y:real) =
                           (real_div:real->real->real)
                           ((real_of_num:num->real)(p':num))
                           ((real_of_num:num->real)(q:num))
                           ==> ~((y:real) = (real_of_num:num->real)0)
                           ==> ~((x:real) = (real_of_num:num->real)0)
                           ==> (real_le:real->real->bool)
                               ((qnorm:num->real->real) (p:num)
                               ((real_add:real->real->real) (x:real)
                               (y:real)))
                               ((real_max:real->real->real)
                                ((qnorm:num->real->real) (p:num)
                                (x:real))
                               ((qnorm:num->real->real) (p:num)
                               (y:real)))) [24]
              proof
                let a1 b1 be num;
                (real_abs:real->real) (x:real) =
                (real_div:real->real->real)
                ((real_of_num:num->real)(a1:num))
                ((real_of_num:num->real)(b1:num))
                ==> ~((b1:num) = 0)
                ==> (!(p':num) (q:num).
                         ~((q:num) = 0) /\
                         (real_abs:real->real) (y:real) =
                         (real_div:real->real->real)
                         ((real_of_num:num->real)(p':num))
                         ((real_of_num:num->real)(q:num))
                         ==> ~((y:real) = (real_of_num:num->real)0)
                         ==> ~((x:real) = (real_of_num:num->real)0)
                         ==> (real_le:real->real->bool)
                             ((qnorm:num->real->real) (p:num)
                             ((real_add:real->real->real) (x:real)
                             (y:real)))
                             ((real_max:real->real->real)
                              ((qnorm:num->real->real) (p:num)
                              (x:real))
                             ((qnorm:num->real->real) (p:num) (y:real)))) [25]
                proof
                  assume (real_abs:real->real) (x:real) =
                         (real_div:real->real->real)
                         ((real_of_num:num->real)(a1:num))
                         ((real_of_num:num->real)(b1:num)) [26];
                  assume ~((b1:num) = 0) [27];
                  !(a2:num) (b2:num).
                      ~((b2:num) = 0) /\
                      (real_abs:real->real) (y:real) =
                      (real_div:real->real->real)
                      ((real_of_num:num->real)(a2:num))
                      ((real_of_num:num->real)(b2:num))
                      ==> ~((y:real) = (real_of_num:num->real)0)
                      ==> ~((x:real) = (real_of_num:num->real)0)
                      ==> (real_le:real->real->bool)
                          ((qnorm:num->real->real) (p:num)
                          ((real_add:real->real->real) (x:real)
                          (y:real)))
                          ((real_max:real->real->real)
                           ((qnorm:num->real->real) (p:num) (x:real))
                          ((qnorm:num->real->real) (p:num) (y:real))) [28]
                  proof
                    let a2 b2 be num;
                    (real_abs:real->real) (y:real) =
                    (real_div:real->real->real)
                    ((real_of_num:num->real)(a2:num))
                    ((real_of_num:num->real)(b2:num))
                    ==> ~((b2:num) = 0)
                    ==> ~((y:real) = (real_of_num:num->real)0)
                    ==> ~((x:real) = (real_of_num:num->real)0)
                    ==> (real_le:real->real->bool)
                        ((qnorm:num->real->real) (p:num)
                        ((real_add:real->real->real) (x:real) (y:real)))
                        ((real_max:real->real->real)
                         ((qnorm:num->real->real) (p:num) (x:real))
                        ((qnorm:num->real->real) (p:num) (y:real))) [29]
                    proof
                      assume (real_abs:real->real) (y:real) =
                             (real_div:real->real->real)
                             ((real_of_num:num->real)(a2:num))
                             ((real_of_num:num->real)(b2:num)) [30];
                      assume ~((b2:num) = 0) [31];
                      ~((a1:num) = 0)
                      ==> ~((a2:num) = 0)
                      ==> (real_le:real->real->bool)
                          ((qnorm:num->real->real) (p:num)
                          ((real_add:real->real->real) (x:real)
                          (y:real)))
                          ((real_max:real->real->real)
                           ((qnorm:num->real->real) (p:num) (x:real))
                          ((qnorm:num->real->real) (p:num) (y:real))) [32]
                      proof
                        assume ~((a1:num) = 0) [33];
                        assume ~((a2:num) = 0) [34];
                        (a2:num) * (b1:num) <= (a1:num) * (b2:num)
                        ==> (real_le:real->real->bool)
                            ((qnorm:num->real->real) (p:num)
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)((a1:num) *
                                                      (b2:num) +
                                                      (a2:num) *
                                                      (b1:num)))
                            ((real_of_num:num->real)((b1:num) *
                                                     (b2:num)))))
                            ((real_max:real->real->real)
                             ((qnorm:num->real->real) (p:num)
                             ((real_div:real->real->real)
                              ((real_of_num:num->real)(a1:num))
                             ((real_of_num:num->real)(b1:num))))
                            ((qnorm:num->real->real) (p:num)
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)(a2:num))
                            ((real_of_num:num->real)(b2:num))))) [35]
                        proof
                          assume (a2:num) * (b1:num) <=
                                 (a1:num) * (b2:num) [36];
                          ~((p:num) = 0)
                          ==> (real_le:real->real->bool)
                              ((real_div:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_of_num:num->real)(p:num))
                               ((index:num->num->num) (p:num)
                               ((b1:num) * (b2:num))))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num)
                              ((a1:num) * (b2:num) +
                               (a2:num) * (b1:num)))))
                              ((real_div:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_of_num:num->real)(p:num))
                               ((index:num->num->num) (p:num) (b1:num)))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num) (a1:num)))) \/
                              (real_le:real->real->bool)
                              ((real_div:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_of_num:num->real)(p:num))
                               ((index:num->num->num) (p:num)
                               ((b1:num) * (b2:num))))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num)
                              ((a1:num) * (b2:num) +
                               (a2:num) * (b1:num)))))
                              ((real_div:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_of_num:num->real)(p:num))
                               ((index:num->num->num) (p:num) (b2:num)))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num) (a2:num)))) [37]
                          proof
                            assume ~((p:num) = 0) [38];
                            (MIN:num->num->num)
                            ((index:num->num->num) (p:num)
                            ((a1:num) * (b2:num)))
                            ((index:num->num->num) (p:num)
                            ((a2:num) * (b1:num))) <=
                            (index:num->num->num) (p:num)
                            ((a1:num) * (b2:num) + (a2:num) * (b1:num)) [39]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [INDEX_ADD_MIN]),20,19,27,26,31,30,34,33,36,38;
                            (MIN:num->num->num)
                            ((index:num->num->num) (p:num)
                            ((b2:num) * (a1:num)))
                            ((index:num->num->num) (p:num)
                            ((b1:num) * (a2:num))) <=
                            (index:num->num->num) (p:num)
                            ((a1:num) * (b2:num) + (a2:num) * (b1:num)) [40]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [MULT_SYM]),20,19,27,26,31,30,34,33,36,38,39;
                            (index:num->num->num) (p:num)
                            ((b2:num) * (a1:num)) <=
                            (index:num->num->num) (p:num)
                            ((a1:num) * (b2:num) + (a2:num) * (b1:num)) \/
                            (index:num->num->num) (p:num)
                            ((b1:num) * (a2:num)) <=
                            (index:num->num->num) (p:num)
                            ((a1:num) * (b2:num) + (a2:num) * (b1:num)) [41]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "x <= z \\/ y <= z <=> MIN x y <= z")]),20,19,27,26,31,30,34,33,36,38,40;
                            (index:num->num->num) (p:num) (b2:num) +
                            (index:num->num->num) (p:num) (a1:num) <=
                            (index:num->num->num) (p:num)
                            ((a1:num) * (b2:num) + (a2:num) * (b1:num)) \/
                            (index:num->num->num) (p:num) (b1:num) +
                            (index:num->num->num) (p:num) (a2:num) <=
                            (index:num->num->num) (p:num)
                            ((a1:num) * (b2:num) + (a2:num) * (b1:num)) [42]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM INDEX_MUL]),20,19,27,26,31,30,34,33,36,38,41;
                            (index:num->num->num) (p:num) (b2:num) +
                            (index:num->num->num) (p:num) (a1:num) <=
                            (index:num->num->num) (p:num)
                            ((a1:num) * (b2:num) + (a2:num) * (b1:num)) \/
                            ((index:num->num->num) (p:num) (b1:num) +
                             (index:num->num->num) (p:num) (b2:num)) +
                            (index:num->num->num) (p:num) (a2:num) <=
                            (index:num->num->num) (p:num) (b2:num) +
                            (index:num->num->num) (p:num)
                            ((a1:num) * (b2:num) + (a2:num) * (b1:num)) [43]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [ARITH_RULE (parse_term "(b1 + b2) + a1:num <= b2 + c <=> b1 + a1 <= c")]),20,19,27,26,31,30,34,33,36,38,42;
                            ((index:num->num->num) (p:num) (b1:num) +
                             (index:num->num->num) (p:num) (b2:num)) +
                            (index:num->num->num) (p:num) (a1:num) <=
                            (index:num->num->num) (p:num) (b1:num) +
                            (index:num->num->num) (p:num)
                            ((a1:num) * (b2:num) + (a2:num) * (b1:num)) \/
                            ((index:num->num->num) (p:num) (b1:num) +
                             (index:num->num->num) (p:num) (b2:num)) +
                            (index:num->num->num) (p:num) (a2:num) <=
                            (index:num->num->num) (p:num) (b2:num) +
                            (index:num->num->num) (p:num)
                            ((a1:num) * (b2:num) + (a2:num) * (b1:num)) [44]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [ARITH_RULE (parse_term "(b1 + b2) + a1:num <= b1 + c <=> b2 + a1 <= c")]),20,19,27,26,31,30,34,33,36,38,43;
                            (real_le:real->real->bool)
                            ((real_of_num:num->real)1)
                            ((real_of_num:num->real)(p:num)) /\
                            ((index:num->num->num) (p:num)
                             ((b1:num) * (b2:num)) +
                             (index:num->num->num) (p:num) (a1:num) <=
                             (index:num->num->num) (p:num) (b1:num) +
                             (index:num->num->num) (p:num)
                             ((a1:num) * (b2:num) +
                              (a2:num) * (b1:num)) \/
                             (index:num->num->num) (p:num)
                             ((b1:num) * (b2:num)) +
                             (index:num->num->num) (p:num) (a2:num) <=
                             (index:num->num->num) (p:num) (b2:num) +
                             (index:num->num->num) (p:num)
                             ((a1:num) * (b2:num) +
                              (a2:num) * (b1:num))) [45]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_OF_NUM_LE; PRIME_IMP_NZ; LE_1; INDEX_MUL]),20,19,27,26,31,30,34,33,36,38,44;
                            (real_le:real->real->bool)
                            ((real_pow:real->num->real)
                             ((real_of_num:num->real)(p:num))
                            ((index:num->num->num) (p:num)
                             ((b1:num) * (b2:num)) +
                             (index:num->num->num) (p:num) (a1:num)))
                            ((real_pow:real->num->real)
                             ((real_of_num:num->real)(p:num))
                            ((index:num->num->num) (p:num) (b1:num) +
                             (index:num->num->num) (p:num)
                             ((a1:num) * (b2:num) +
                              (a2:num) * (b1:num)))) \/
                            (real_le:real->real->bool)
                            ((real_pow:real->num->real)
                             ((real_of_num:num->real)(p:num))
                            ((index:num->num->num) (p:num)
                             ((b1:num) * (b2:num)) +
                             (index:num->num->num) (p:num) (a2:num)))
                            ((real_pow:real->num->real)
                             ((real_of_num:num->real)(p:num))
                            ((index:num->num->num) (p:num) (b2:num) +
                             (index:num->num->num) (p:num)
                             ((a1:num) * (b2:num) +
                              (a2:num) * (b1:num)))) [46]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (MESON [REAL_POW_MONO]
     (parse_term
        "&1 <= p /\\ (u <= v \\/ x <= y)\n    ==> p pow u <= p pow v \\/ p pow x <= p pow y"))),20,19,27,26,31,30,34,33,36,38,45;
                            (real_le:real->real->bool)
                            ((real_mul:real->real->real)
                             ((real_pow:real->num->real)
                              ((real_of_num:num->real)(p:num))
                             ((index:num->num->num) (p:num)
                             ((b1:num) * (b2:num))))
                            ((real_pow:real->num->real)
                             ((real_of_num:num->real)(p:num))
                            ((index:num->num->num) (p:num) (a1:num))))
                            ((real_mul:real->real->real)
                             ((real_pow:real->num->real)
                              ((real_of_num:num->real)(p:num))
                             ((index:num->num->num) (p:num) (b1:num)))
                            ((real_pow:real->num->real)
                             ((real_of_num:num->real)(p:num))
                            ((index:num->num->num) (p:num)
                            ((a1:num) * (b2:num) + (a2:num) * (b1:num))))) \/
                            (real_le:real->real->bool)
                            ((real_mul:real->real->real)
                             ((real_pow:real->num->real)
                              ((real_of_num:num->real)(p:num))
                             ((index:num->num->num) (p:num)
                             ((b1:num) * (b2:num))))
                            ((real_pow:real->num->real)
                             ((real_of_num:num->real)(p:num))
                            ((index:num->num->num) (p:num) (a2:num))))
                            ((real_mul:real->real->real)
                             ((real_pow:real->num->real)
                              ((real_of_num:num->real)(p:num))
                             ((index:num->num->num) (p:num) (b2:num)))
                            ((real_pow:real->num->real)
                             ((real_of_num:num->real)(p:num))
                            ((index:num->num->num) (p:num)
                            ((a1:num) * (b2:num) + (a2:num) * (b1:num))))) [47]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_POW_ADD]),20,19,27,26,31,30,34,33,36,38,46;
                            (real_le:real->real->bool)
                            ((real_div:real->real->real)
                             ((real_mul:real->real->real)
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num)
                              ((b1:num) * (b2:num))))
                             ((real_pow:real->num->real)
                              ((real_of_num:num->real)(p:num))
                             ((index:num->num->num) (p:num) (a1:num))))
                            ((real_pow:real->num->real)
                             ((real_of_num:num->real)(p:num))
                            ((index:num->num->num) (p:num)
                            ((a1:num) * (b2:num) + (a2:num) * (b1:num)))))
                            ((real_pow:real->num->real)
                             ((real_of_num:num->real)(p:num))
                            ((index:num->num->num) (p:num) (b1:num))) \/
                            (real_le:real->real->bool)
                            ((real_div:real->real->real)
                             ((real_mul:real->real->real)
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num)
                              ((b1:num) * (b2:num))))
                             ((real_pow:real->num->real)
                              ((real_of_num:num->real)(p:num))
                             ((index:num->num->num) (p:num) (a2:num))))
                            ((real_pow:real->num->real)
                             ((real_of_num:num->real)(p:num))
                            ((index:num->num->num) (p:num)
                            ((a1:num) * (b2:num) + (a2:num) * (b1:num)))))
                            ((real_pow:real->num->real)
                             ((real_of_num:num->real)(p:num))
                            ((index:num->num->num) (p:num) (b2:num))) [48]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LE_LDIV_EQ; REAL_OF_NUM_LT; LE_1; REAL_POW_LT]),20,19,27,26,31,30,34,33,36,38,47;
                            (real_le:real->real->bool)
                            ((real_mul:real->real->real)
                             ((real_div:real->real->real)
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num)
                              ((b1:num) * (b2:num))))
                             ((real_pow:real->num->real)
                              ((real_of_num:num->real)(p:num))
                             ((index:num->num->num) (p:num)
                             ((a1:num) * (b2:num) +
                              (a2:num) * (b1:num)))))
                            ((real_pow:real->num->real)
                             ((real_of_num:num->real)(p:num))
                            ((index:num->num->num) (p:num) (a1:num))))
                            ((real_pow:real->num->real)
                             ((real_of_num:num->real)(p:num))
                            ((index:num->num->num) (p:num) (b1:num))) \/
                            (real_le:real->real->bool)
                            ((real_mul:real->real->real)
                             ((real_div:real->real->real)
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num)
                              ((b1:num) * (b2:num))))
                             ((real_pow:real->num->real)
                              ((real_of_num:num->real)(p:num))
                             ((index:num->num->num) (p:num)
                             ((a1:num) * (b2:num) +
                              (a2:num) * (b1:num)))))
                            ((real_pow:real->num->real)
                             ((real_of_num:num->real)(p:num))
                            ((index:num->num->num) (p:num) (a2:num))))
                            ((real_pow:real->num->real)
                             ((real_of_num:num->real)(p:num))
                            ((index:num->num->num) (p:num) (b2:num))) [49]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ARITH (parse_term "a / b * c:real = (a * c) / b")]),20,19,27,26,31,30,34,33,36,38,48;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LE_RDIV_EQ; REAL_OF_NUM_LT; LE_1; REAL_POW_LT]),20,19,27,26,31,30,34,33,36,38,49;
                          (real_le:real->real->bool)
                          ((real_div:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_of_num:num->real)(p:num))
                           ((index:num->num->num) (p:num)
                           ((b1:num) * (b2:num))))
                          ((real_pow:real->num->real)
                           ((real_of_num:num->real)(p:num))
                          ((index:num->num->num) (p:num)
                          ((a1:num) * (b2:num) + (a2:num) * (b1:num)))))
                          ((real_div:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_of_num:num->real)(p:num))
                           ((index:num->num->num) (p:num) (b1:num)))
                          ((real_pow:real->num->real)
                           ((real_of_num:num->real)(p:num))
                          ((index:num->num->num) (p:num) (a1:num)))) \/
                          (real_le:real->real->bool)
                          ((real_div:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_of_num:num->real)(p:num))
                           ((index:num->num->num) (p:num)
                           ((b1:num) * (b2:num))))
                          ((real_pow:real->num->real)
                           ((real_of_num:num->real)(p:num))
                          ((index:num->num->num) (p:num)
                          ((a1:num) * (b2:num) + (a2:num) * (b1:num)))))
                          ((real_div:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_of_num:num->real)(p:num))
                           ((index:num->num->num) (p:num) (b2:num)))
                          ((real_pow:real->num->real)
                           ((real_of_num:num->real)(p:num))
                          ((index:num->num->num) (p:num) (a2:num)))) [50]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP PRIME_IMP_NZ))),20,19,27,26,31,30,34,33,36,37;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [qnorm; MULT_EQ_0; REAL_LE_MAX; ADD_EQ_0]),20,19,27,26,31,30,34,33,36,50;
                        (real_le:real->real->bool)
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)(a2:num))
                        ((real_of_num:num->real)(b1:num)))
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)(a1:num))
                        ((real_of_num:num->real)(b2:num)))
                        ==> (real_le:real->real->bool)
                            ((qnorm:num->real->real) (p:num)
                            ((real_div:real->real->real)
                             ((real_add:real->real->real)
                              ((real_mul:real->real->real)
                               ((real_of_num:num->real)(a1:num))
                              ((real_of_num:num->real)(b2:num)))
                             ((real_mul:real->real->real)
                              ((real_of_num:num->real)(a2:num))
                             ((real_of_num:num->real)(b1:num))))
                            ((real_mul:real->real->real)
                             ((real_of_num:num->real)(b1:num))
                            ((real_of_num:num->real)(b2:num)))))
                            ((real_max:real->real->real)
                             ((qnorm:num->real->real) (p:num)
                             ((real_div:real->real->real)
                              ((real_of_num:num->real)(a1:num))
                             ((real_of_num:num->real)(b1:num))))
                            ((qnorm:num->real->real) (p:num)
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)(a2:num))
                            ((real_of_num:num->real)(b2:num))))) [51]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_MUL; REAL_OF_NUM_ADD; REAL_OF_NUM_LE]),20,19,27,26,31,30,34,33,35;
                        (real_le:real->real->bool)
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)(a2:num))
                        ((real_of_num:num->real)(b1:num)))
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)(a1:num))
                        ((real_of_num:num->real)(b2:num)))
                        ==> (real_le:real->real->bool)
                            ((qnorm:num->real->real) (p:num)
                            ((real_add:real->real->real)
                             ((real_div:real->real->real)
                              ((real_of_num:num->real)(a1:num))
                             ((real_of_num:num->real)(b1:num)))
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)(a2:num))
                            ((real_of_num:num->real)(b2:num)))))
                            ((real_max:real->real->real)
                             ((qnorm:num->real->real) (p:num)
                             ((real_div:real->real->real)
                              ((real_of_num:num->real)(a1:num))
                             ((real_of_num:num->real)(b1:num))))
                            ((qnorm:num->real->real) (p:num)
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)(a2:num))
                            ((real_of_num:num->real)(b2:num))))) [52]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [REAL_OF_NUM_EQ;
  REAL_FIELD
    (parse_term
       "~(b1 = &0) /\\ ~(b2 = &0)\n    ==> a1 / b1 + a2 / b2 = (a1 * b2 + a2 * b1) / (b1 * b2) /\\\n        a1 / b1 - a2 / b2 = (a1 * b2 - a2 * b1) / (b1 * b2)")]),20,19,27,26,31,30,34,33,51;
                        (real_le:real->real->bool)
                        ((real_div:real->real->real)
                         ((real_mul:real->real->real)
                          ((real_of_num:num->real)(a2:num))
                         ((real_of_num:num->real)(b1:num)))
                        ((real_of_num:num->real)(b2:num)))
                        ((real_of_num:num->real)(a1:num))
                        ==> (real_le:real->real->bool)
                            ((qnorm:num->real->real) (p:num)
                            ((real_add:real->real->real)
                             ((real_div:real->real->real)
                              ((real_of_num:num->real)(a1:num))
                             ((real_of_num:num->real)(b1:num)))
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)(a2:num))
                            ((real_of_num:num->real)(b2:num)))))
                            ((real_max:real->real->real)
                             ((qnorm:num->real->real) (p:num)
                             ((real_div:real->real->real)
                              ((real_of_num:num->real)(a1:num))
                             ((real_of_num:num->real)(b1:num))))
                            ((qnorm:num->real->real) (p:num)
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)(a2:num))
                            ((real_of_num:num->real)(b2:num))))) [53]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LE_LDIV_EQ; REAL_OF_NUM_LT; LE_1]),20,19,27,26,31,30,34,33,52;
                        (real_le:real->real->bool)
                        ((real_mul:real->real->real)
                         ((real_div:real->real->real)
                          ((real_of_num:num->real)(a2:num))
                         ((real_of_num:num->real)(b2:num)))
                        ((real_of_num:num->real)(b1:num)))
                        ((real_of_num:num->real)(a1:num))
                        ==> (real_le:real->real->bool)
                            ((qnorm:num->real->real) (p:num)
                            ((real_add:real->real->real)
                             ((real_div:real->real->real)
                              ((real_of_num:num->real)(a1:num))
                             ((real_of_num:num->real)(b1:num)))
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)(a2:num))
                            ((real_of_num:num->real)(b2:num)))))
                            ((real_max:real->real->real)
                             ((qnorm:num->real->real) (p:num)
                             ((real_div:real->real->real)
                              ((real_of_num:num->real)(a1:num))
                             ((real_of_num:num->real)(b1:num))))
                            ((qnorm:num->real->real) (p:num)
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)(a2:num))
                            ((real_of_num:num->real)(b2:num))))) [54]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ARITH (parse_term "a / b * c:real = (a * c) / b")]),20,19,27,26,31,30,34,33,53;
                        (real_le:real->real->bool)
                        ((real_abs:real->real) (y:real))
                        ((real_abs:real->real) (x:real))
                        ==> (real_le:real->real->bool)
                            ((qnorm:num->real->real) (p:num)
                            ((real_add:real->real->real)
                             ((real_abs:real->real) (x:real))
                            ((real_abs:real->real) (y:real))))
                            ((real_max:real->real->real)
                             ((qnorm:num->real->real) (p:num)
                             ((real_abs:real->real) (x:real)))
                            ((qnorm:num->real->real) (p:num)
                            ((real_abs:real->real) (y:real)))) [55]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LE_RDIV_EQ; REAL_OF_NUM_LT; LE_1]),20,19,27,26,31,30,34,33,54;
                        (real_le:real->real->bool)
                        ((qnorm:num->real->real) (p:num)
                        ((real_add:real->real->real)
                         ((real_abs:real->real) (x:real))
                        ((real_abs:real->real) (y:real))))
                        ((real_max:real->real->real)
                         ((qnorm:num->real->real) (p:num)
                         ((real_abs:real->real) (x:real)))
                        ((qnorm:num->real->real) (p:num)
                        ((real_abs:real->real) (y:real)))) [56]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "abs y <= abs x")),23,20,19,27,26,31,30,34,33,55;
                        (a2:num) * (b1:num) <= (a1:num) * (b2:num)
                        ==> (real_le:real->real->bool)
                            ((qnorm:num->real->real) (p:num)
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)((a1:num) *
                                                      (b2:num) -
                                                      (a2:num) *
                                                      (b1:num)))
                            ((real_of_num:num->real)((b1:num) *
                                                     (b2:num)))))
                            ((real_max:real->real->real)
                             ((qnorm:num->real->real) (p:num)
                             ((real_div:real->real->real)
                              ((real_of_num:num->real)(a1:num))
                             ((real_of_num:num->real)(b1:num))))
                            ((qnorm:num->real->real) (p:num)
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)(a2:num))
                            ((real_of_num:num->real)(b2:num))))) [57]
                        proof
                          assume (a2:num) * (b1:num) <=
                                 (a1:num) * (b2:num) [58];
                          (a1:num) * (b2:num) - (a2:num) * (b1:num) = 0
                          ==> (real_le:real->real->bool)
                              ((real_of_num:num->real)0)
                              ((real_div:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_of_num:num->real)(p:num))
                               ((index:num->num->num) (p:num) (b1:num)))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num) (a1:num)))) \/
                              (real_le:real->real->bool)
                              ((real_of_num:num->real)0)
                              ((real_div:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_of_num:num->real)(p:num))
                               ((index:num->num->num) (p:num) (b2:num)))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num) (a2:num)))) [59]
                          proof
                            assume (a1:num) * (b2:num) -
                                   (a2:num) * (b1:num) =
                                   0 [60];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [REAL_LE_DIV; REAL_POW_LE; REAL_POS]),20,19,27,26,31,30,34,33,58,60;
                          ~((a1:num) * (b2:num) - (a2:num) * (b1:num) =
                            0)
                          ==> (real_le:real->real->bool)
                              ((real_div:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_of_num:num->real)(p:num))
                               ((index:num->num->num) (p:num)
                               ((b1:num) * (b2:num))))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num)
                              ((a1:num) * (b2:num) -
                               (a2:num) * (b1:num)))))
                              ((real_div:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_of_num:num->real)(p:num))
                               ((index:num->num->num) (p:num) (b1:num)))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num) (a1:num)))) \/
                              (real_le:real->real->bool)
                              ((real_div:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_of_num:num->real)(p:num))
                               ((index:num->num->num) (p:num)
                               ((b1:num) * (b2:num))))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num)
                              ((a1:num) * (b2:num) -
                               (a2:num) * (b1:num)))))
                              ((real_div:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_of_num:num->real)(p:num))
                               ((index:num->num->num) (p:num) (b2:num)))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num) (a2:num)))) [61]
                          proof
                            assume ~((a1:num) * (b2:num) -
                                     (a2:num) * (b1:num) =
                                     0) [62];
                            ~((p:num) = 0)
                            ==> (real_le:real->real->bool)
                                ((real_div:real->real->real)
                                 ((real_pow:real->num->real)
                                  ((real_of_num:num->real)(p:num))
                                 ((index:num->num->num) (p:num)
                                 ((b1:num) * (b2:num))))
                                ((real_pow:real->num->real)
                                 ((real_of_num:num->real)(p:num))
                                ((index:num->num->num) (p:num)
                                ((a1:num) * (b2:num) -
                                 (a2:num) * (b1:num)))))
                                ((real_div:real->real->real)
                                 ((real_pow:real->num->real)
                                  ((real_of_num:num->real)(p:num))
                                 ((index:num->num->num) (p:num)
                                 (b1:num)))
                                ((real_pow:real->num->real)
                                 ((real_of_num:num->real)(p:num))
                                ((index:num->num->num) (p:num)
                                (a1:num)))) \/
                                (real_le:real->real->bool)
                                ((real_div:real->real->real)
                                 ((real_pow:real->num->real)
                                  ((real_of_num:num->real)(p:num))
                                 ((index:num->num->num) (p:num)
                                 ((b1:num) * (b2:num))))
                                ((real_pow:real->num->real)
                                 ((real_of_num:num->real)(p:num))
                                ((index:num->num->num) (p:num)
                                ((a1:num) * (b2:num) -
                                 (a2:num) * (b1:num)))))
                                ((real_div:real->real->real)
                                 ((real_pow:real->num->real)
                                  ((real_of_num:num->real)(p:num))
                                 ((index:num->num->num) (p:num)
                                 (b2:num)))
                                ((real_pow:real->num->real)
                                 ((real_of_num:num->real)(p:num))
                                ((index:num->num->num) (p:num)
                                (a2:num)))) [63]
                            proof
                              assume ~((p:num) = 0) [64];
                              (a2:num) * (b1:num) < (a1:num) * (b2:num) [65]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),20,19,27,26,31,30,34,33,58,62,64;
                              (MIN:num->num->num)
                              ((index:num->num->num) (p:num)
                              ((a1:num) * (b2:num)))
                              ((index:num->num->num) (p:num)
                              ((a2:num) * (b1:num))) <=
                              (index:num->num->num) (p:num)
                              ((a1:num) * (b2:num) -
                               (a2:num) * (b1:num)) [66]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INDEX_SUB_MIN),20,19,27,26,31,30,34,33,58,62,64,65;
                              (MIN:num->num->num)
                              ((index:num->num->num) (p:num)
                              ((b2:num) * (a1:num)))
                              ((index:num->num->num) (p:num)
                              ((b1:num) * (a2:num))) <=
                              (index:num->num->num) (p:num)
                              ((a1:num) * (b2:num) -
                               (a2:num) * (b1:num)) [67]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [MULT_SYM]),20,19,27,26,31,30,34,33,58,62,64,66;
                              (index:num->num->num) (p:num)
                              ((b2:num) * (a1:num)) <=
                              (index:num->num->num) (p:num)
                              ((a1:num) * (b2:num) -
                               (a2:num) * (b1:num)) \/
                              (index:num->num->num) (p:num)
                              ((b1:num) * (a2:num)) <=
                              (index:num->num->num) (p:num)
                              ((a1:num) * (b2:num) -
                               (a2:num) * (b1:num)) [68]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "x <= z \\/ y <= z <=> MIN x y <= z")]),20,19,27,26,31,30,34,33,58,62,64,67;
                              (index:num->num->num) (p:num) (b2:num) +
                              (index:num->num->num) (p:num) (a1:num) <=
                              (index:num->num->num) (p:num)
                              ((a1:num) * (b2:num) -
                               (a2:num) * (b1:num)) \/
                              (index:num->num->num) (p:num) (b1:num) +
                              (index:num->num->num) (p:num) (a2:num) <=
                              (index:num->num->num) (p:num)
                              ((a1:num) * (b2:num) -
                               (a2:num) * (b1:num)) [69]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM INDEX_MUL]),20,19,27,26,31,30,34,33,58,62,64,68;
                              (index:num->num->num) (p:num) (b2:num) +
                              (index:num->num->num) (p:num) (a1:num) <=
                              (index:num->num->num) (p:num)
                              ((a1:num) * (b2:num) -
                               (a2:num) * (b1:num)) \/
                              ((index:num->num->num) (p:num) (b1:num) +
                               (index:num->num->num) (p:num) (b2:num)) +
                              (index:num->num->num) (p:num) (a2:num) <=
                              (index:num->num->num) (p:num) (b2:num) +
                              (index:num->num->num) (p:num)
                              ((a1:num) * (b2:num) -
                               (a2:num) * (b1:num)) [70]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [ARITH_RULE (parse_term "(b1 + b2) + a1:num <= b2 + c <=> b1 + a1 <= c")]),20,19,27,26,31,30,34,33,58,62,64,69;
                              ((index:num->num->num) (p:num) (b1:num) +
                               (index:num->num->num) (p:num) (b2:num)) +
                              (index:num->num->num) (p:num) (a1:num) <=
                              (index:num->num->num) (p:num) (b1:num) +
                              (index:num->num->num) (p:num)
                              ((a1:num) * (b2:num) -
                               (a2:num) * (b1:num)) \/
                              ((index:num->num->num) (p:num) (b1:num) +
                               (index:num->num->num) (p:num) (b2:num)) +
                              (index:num->num->num) (p:num) (a2:num) <=
                              (index:num->num->num) (p:num) (b2:num) +
                              (index:num->num->num) (p:num)
                              ((a1:num) * (b2:num) -
                               (a2:num) * (b1:num)) [71]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [ARITH_RULE (parse_term "(b1 + b2) + a1:num <= b1 + c <=> b2 + a1 <= c")]),20,19,27,26,31,30,34,33,58,62,64,70;
                              (real_le:real->real->bool)
                              ((real_of_num:num->real)1)
                              ((real_of_num:num->real)(p:num)) /\
                              ((index:num->num->num) (p:num)
                               ((b1:num) * (b2:num)) +
                               (index:num->num->num) (p:num) (a1:num) <=
                               (index:num->num->num) (p:num) (b1:num) +
                               (index:num->num->num) (p:num)
                               ((a1:num) * (b2:num) -
                                (a2:num) * (b1:num)) \/
                               (index:num->num->num) (p:num)
                               ((b1:num) * (b2:num)) +
                               (index:num->num->num) (p:num) (a2:num) <=
                               (index:num->num->num) (p:num) (b2:num) +
                               (index:num->num->num) (p:num)
                               ((a1:num) * (b2:num) -
                                (a2:num) * (b1:num))) [72]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_OF_NUM_LE; PRIME_IMP_NZ; LE_1; INDEX_MUL]),20,19,27,26,31,30,34,33,58,62,64,71;
                              (real_le:real->real->bool)
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num)
                               ((b1:num) * (b2:num)) +
                               (index:num->num->num) (p:num) (a1:num)))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num) (b1:num) +
                               (index:num->num->num) (p:num)
                               ((a1:num) * (b2:num) -
                                (a2:num) * (b1:num)))) \/
                              (real_le:real->real->bool)
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num)
                               ((b1:num) * (b2:num)) +
                               (index:num->num->num) (p:num) (a2:num)))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num) (b2:num) +
                               (index:num->num->num) (p:num)
                               ((a1:num) * (b2:num) -
                                (a2:num) * (b1:num)))) [73]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (MESON [REAL_POW_MONO]
     (parse_term
        "&1 <= p /\\ (u <= v \\/ x <= y)\n    ==> p pow u <= p pow v \\/ p pow x <= p pow y"))),20,19,27,26,31,30,34,33,58,62,64,72;
                              (real_le:real->real->bool)
                              ((real_mul:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_of_num:num->real)(p:num))
                               ((index:num->num->num) (p:num)
                               ((b1:num) * (b2:num))))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num) (a1:num))))
                              ((real_mul:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_of_num:num->real)(p:num))
                               ((index:num->num->num) (p:num) (b1:num)))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num)
                              ((a1:num) * (b2:num) -
                               (a2:num) * (b1:num))))) \/
                              (real_le:real->real->bool)
                              ((real_mul:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_of_num:num->real)(p:num))
                               ((index:num->num->num) (p:num)
                               ((b1:num) * (b2:num))))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num) (a2:num))))
                              ((real_mul:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_of_num:num->real)(p:num))
                               ((index:num->num->num) (p:num) (b2:num)))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num)
                              ((a1:num) * (b2:num) -
                               (a2:num) * (b1:num))))) [74]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_POW_ADD]),20,19,27,26,31,30,34,33,58,62,64,73;
                              (real_le:real->real->bool)
                              ((real_div:real->real->real)
                               ((real_mul:real->real->real)
                                ((real_pow:real->num->real)
                                 ((real_of_num:num->real)(p:num))
                                ((index:num->num->num) (p:num)
                                ((b1:num) * (b2:num))))
                               ((real_pow:real->num->real)
                                ((real_of_num:num->real)(p:num))
                               ((index:num->num->num) (p:num) (a1:num))))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num)
                              ((a1:num) * (b2:num) -
                               (a2:num) * (b1:num)))))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num) (b1:num))) \/
                              (real_le:real->real->bool)
                              ((real_div:real->real->real)
                               ((real_mul:real->real->real)
                                ((real_pow:real->num->real)
                                 ((real_of_num:num->real)(p:num))
                                ((index:num->num->num) (p:num)
                                ((b1:num) * (b2:num))))
                               ((real_pow:real->num->real)
                                ((real_of_num:num->real)(p:num))
                               ((index:num->num->num) (p:num) (a2:num))))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num)
                              ((a1:num) * (b2:num) -
                               (a2:num) * (b1:num)))))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num) (b2:num))) [75]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LE_LDIV_EQ; REAL_OF_NUM_LT; LE_1; REAL_POW_LT]),20,19,27,26,31,30,34,33,58,62,64,74;
                              (real_le:real->real->bool)
                              ((real_mul:real->real->real)
                               ((real_div:real->real->real)
                                ((real_pow:real->num->real)
                                 ((real_of_num:num->real)(p:num))
                                ((index:num->num->num) (p:num)
                                ((b1:num) * (b2:num))))
                               ((real_pow:real->num->real)
                                ((real_of_num:num->real)(p:num))
                               ((index:num->num->num) (p:num)
                               ((a1:num) * (b2:num) -
                                (a2:num) * (b1:num)))))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num) (a1:num))))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num) (b1:num))) \/
                              (real_le:real->real->bool)
                              ((real_mul:real->real->real)
                               ((real_div:real->real->real)
                                ((real_pow:real->num->real)
                                 ((real_of_num:num->real)(p:num))
                                ((index:num->num->num) (p:num)
                                ((b1:num) * (b2:num))))
                               ((real_pow:real->num->real)
                                ((real_of_num:num->real)(p:num))
                               ((index:num->num->num) (p:num)
                               ((a1:num) * (b2:num) -
                                (a2:num) * (b1:num)))))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num) (a2:num))))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num) (b2:num))) [76]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ARITH (parse_term "a / b * c:real = (a * c) / b")]),20,19,27,26,31,30,34,33,58,62,64,75;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LE_RDIV_EQ; REAL_OF_NUM_LT; LE_1; REAL_POW_LT]),20,19,27,26,31,30,34,33,58,62,64,76;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP PRIME_IMP_NZ))),20,19,27,26,31,30,34,33,58,62,63;
                          (real_le:real->real->bool)
                          (if (a1:num) * (b2:num) - (a2:num) * (b1:num) =
                              0
                           then (real_of_num:num->real)0
                           else (real_div:real->real->real)
                                ((real_pow:real->num->real)
                                 ((real_of_num:num->real)(p:num))
                                ((index:num->num->num) (p:num)
                                ((b1:num) * (b2:num))))
                                ((real_pow:real->num->real)
                                 ((real_of_num:num->real)(p:num))
                                ((index:num->num->num) (p:num)
                                ((a1:num) * (b2:num) -
                                 (a2:num) * (b1:num)))))
                          ((real_div:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_of_num:num->real)(p:num))
                           ((index:num->num->num) (p:num) (b1:num)))
                          ((real_pow:real->num->real)
                           ((real_of_num:num->real)(p:num))
                          ((index:num->num->num) (p:num) (a1:num)))) \/
                          (real_le:real->real->bool)
                          (if (a1:num) * (b2:num) - (a2:num) * (b1:num) =
                              0
                           then (real_of_num:num->real)0
                           else (real_div:real->real->real)
                                ((real_pow:real->num->real)
                                 ((real_of_num:num->real)(p:num))
                                ((index:num->num->num) (p:num)
                                ((b1:num) * (b2:num))))
                                ((real_pow:real->num->real)
                                 ((real_of_num:num->real)(p:num))
                                ((index:num->num->num) (p:num)
                                ((a1:num) * (b2:num) -
                                 (a2:num) * (b1:num)))))
                          ((real_div:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_of_num:num->real)(p:num))
                           ((index:num->num->num) (p:num) (b2:num)))
                          ((real_pow:real->num->real)
                           ((real_of_num:num->real)(p:num))
                          ((index:num->num->num) (p:num) (a2:num)))) [77]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (TRY COND_CASES_TAC),20,19,27,26,31,30,34,33,58,59,61;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [qnorm; MULT_EQ_0; REAL_LE_MAX; ADD_EQ_0]),20,19,27,26,31,30,34,33,58,77;
                        (a2:num) * (b1:num) <= (a1:num) * (b2:num)
                        ==> (real_le:real->real->bool)
                            ((qnorm:num->real->real) (p:num)
                            ((real_div:real->real->real)
                             ((real_sub:real->real->real)
                              ((real_of_num:num->real)((a1:num) *
                                                       (b2:num)))
                             ((real_of_num:num->real)((a2:num) *
                                                      (b1:num))))
                            ((real_of_num:num->real)((b1:num) *
                                                     (b2:num)))))
                            ((real_max:real->real->real)
                             ((qnorm:num->real->real) (p:num)
                             ((real_div:real->real->real)
                              ((real_of_num:num->real)(a1:num))
                             ((real_of_num:num->real)(b1:num))))
                            ((qnorm:num->real->real) (p:num)
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)(a2:num))
                            ((real_of_num:num->real)(b2:num))))) [78]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [REAL_OF_NUM_SUB]),20,19,27,26,31,30,34,33,57;
                        (real_le:real->real->bool)
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)(a2:num))
                        ((real_of_num:num->real)(b1:num)))
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)(a1:num))
                        ((real_of_num:num->real)(b2:num)))
                        ==> (real_le:real->real->bool)
                            ((qnorm:num->real->real) (p:num)
                            ((real_div:real->real->real)
                             ((real_sub:real->real->real)
                              ((real_mul:real->real->real)
                               ((real_of_num:num->real)(a1:num))
                              ((real_of_num:num->real)(b2:num)))
                             ((real_mul:real->real->real)
                              ((real_of_num:num->real)(a2:num))
                             ((real_of_num:num->real)(b1:num))))
                            ((real_mul:real->real->real)
                             ((real_of_num:num->real)(b1:num))
                            ((real_of_num:num->real)(b2:num)))))
                            ((real_max:real->real->real)
                             ((qnorm:num->real->real) (p:num)
                             ((real_div:real->real->real)
                              ((real_of_num:num->real)(a1:num))
                             ((real_of_num:num->real)(b1:num))))
                            ((qnorm:num->real->real) (p:num)
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)(a2:num))
                            ((real_of_num:num->real)(b2:num))))) [79]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_MUL; REAL_OF_NUM_ADD; REAL_OF_NUM_LE]),20,19,27,26,31,30,34,33,78;
                        (real_le:real->real->bool)
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)(a2:num))
                        ((real_of_num:num->real)(b1:num)))
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)(a1:num))
                        ((real_of_num:num->real)(b2:num)))
                        ==> (real_le:real->real->bool)
                            ((qnorm:num->real->real) (p:num)
                            ((real_sub:real->real->real)
                             ((real_div:real->real->real)
                              ((real_of_num:num->real)(a1:num))
                             ((real_of_num:num->real)(b1:num)))
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)(a2:num))
                            ((real_of_num:num->real)(b2:num)))))
                            ((real_max:real->real->real)
                             ((qnorm:num->real->real) (p:num)
                             ((real_div:real->real->real)
                              ((real_of_num:num->real)(a1:num))
                             ((real_of_num:num->real)(b1:num))))
                            ((qnorm:num->real->real) (p:num)
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)(a2:num))
                            ((real_of_num:num->real)(b2:num))))) [80]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [REAL_OF_NUM_EQ;
  REAL_FIELD
    (parse_term
       "~(b1 = &0) /\\ ~(b2 = &0)\n    ==> a1 / b1 + a2 / b2 = (a1 * b2 + a2 * b1) / (b1 * b2) /\\\n        a1 / b1 - a2 / b2 = (a1 * b2 - a2 * b1) / (b1 * b2)")]),20,19,27,26,31,30,34,33,79;
                        (real_le:real->real->bool)
                        ((real_div:real->real->real)
                         ((real_mul:real->real->real)
                          ((real_of_num:num->real)(a2:num))
                         ((real_of_num:num->real)(b1:num)))
                        ((real_of_num:num->real)(b2:num)))
                        ((real_of_num:num->real)(a1:num))
                        ==> (real_le:real->real->bool)
                            ((qnorm:num->real->real) (p:num)
                            ((real_sub:real->real->real)
                             ((real_div:real->real->real)
                              ((real_of_num:num->real)(a1:num))
                             ((real_of_num:num->real)(b1:num)))
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)(a2:num))
                            ((real_of_num:num->real)(b2:num)))))
                            ((real_max:real->real->real)
                             ((qnorm:num->real->real) (p:num)
                             ((real_div:real->real->real)
                              ((real_of_num:num->real)(a1:num))
                             ((real_of_num:num->real)(b1:num))))
                            ((qnorm:num->real->real) (p:num)
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)(a2:num))
                            ((real_of_num:num->real)(b2:num))))) [81]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LE_LDIV_EQ; REAL_OF_NUM_LT; LE_1]),20,19,27,26,31,30,34,33,80;
                        (real_le:real->real->bool)
                        ((real_mul:real->real->real)
                         ((real_div:real->real->real)
                          ((real_of_num:num->real)(a2:num))
                         ((real_of_num:num->real)(b2:num)))
                        ((real_of_num:num->real)(b1:num)))
                        ((real_of_num:num->real)(a1:num))
                        ==> (real_le:real->real->bool)
                            ((qnorm:num->real->real) (p:num)
                            ((real_sub:real->real->real)
                             ((real_div:real->real->real)
                              ((real_of_num:num->real)(a1:num))
                             ((real_of_num:num->real)(b1:num)))
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)(a2:num))
                            ((real_of_num:num->real)(b2:num)))))
                            ((real_max:real->real->real)
                             ((qnorm:num->real->real) (p:num)
                             ((real_div:real->real->real)
                              ((real_of_num:num->real)(a1:num))
                             ((real_of_num:num->real)(b1:num))))
                            ((qnorm:num->real->real) (p:num)
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)(a2:num))
                            ((real_of_num:num->real)(b2:num))))) [82]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ARITH (parse_term "a / b * c:real = (a * c) / b")]),20,19,27,26,31,30,34,33,81;
                        (real_le:real->real->bool)
                        ((real_abs:real->real) (y:real))
                        ((real_abs:real->real) (x:real))
                        ==> (real_le:real->real->bool)
                            ((qnorm:num->real->real) (p:num)
                            ((real_sub:real->real->real)
                             ((real_abs:real->real) (x:real))
                            ((real_abs:real->real) (y:real))))
                            ((real_max:real->real->real)
                             ((qnorm:num->real->real) (p:num)
                             ((real_abs:real->real) (x:real)))
                            ((qnorm:num->real->real) (p:num)
                            ((real_abs:real->real) (y:real)))) [83]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LE_RDIV_EQ; REAL_OF_NUM_LT; LE_1]),20,19,27,26,31,30,34,33,82;
                        (real_le:real->real->bool)
                        ((qnorm:num->real->real) (p:num)
                        ((real_sub:real->real->real)
                         ((real_abs:real->real) (x:real))
                        ((real_abs:real->real) (y:real))))
                        ((real_max:real->real->real)
                         ((qnorm:num->real->real) (p:num)
                         ((real_abs:real->real) (x:real)))
                        ((qnorm:num->real->real) (p:num)
                        ((real_abs:real->real) (y:real)))) [84]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "abs y <= abs x")),23,20,19,27,26,31,30,34,33,83;
                        (real_le:real->real->bool)
                        ((qnorm:num->real->real) (p:num)
                        ((real_abs:real->real)
                        ((real_add:real->real->real) (x:real) (y:real))))
                        ((real_max:real->real->real)
                         ((qnorm:num->real->real) (p:num)
                         ((real_abs:real->real) (x:real)))
                        ((qnorm:num->real->real) (p:num)
                        ((real_abs:real->real) (y:real)))) [85]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (FIRST_ASSUM
  ((o) (DISJ_CASES_THEN SUBST1_TAC)
     (MATCH_MP
        (REAL_ARITH
           (parse_term
              "abs y <= abs x ==> abs(x + y) = abs x + abs y \\/\n                                   abs(x + y) = abs x - abs y"))))),23,20,19,27,26,31,30,34,33,56,84;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM QNORM_ABS]),23,20,19,27,26,31,30,34,33,85;
                      ~((a2:num) = 0)
                      ==> ~((a1:num) = 0)
                      ==> (real_le:real->real->bool)
                          ((qnorm:num->real->real) (p:num)
                          ((real_add:real->real->real) (x:real)
                          (y:real)))
                          ((real_max:real->real->real)
                           ((qnorm:num->real->real) (p:num) (x:real))
                          ((qnorm:num->real->real) (p:num) (y:real))) [86]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT DISCH_TAC),23,20,19,27,26,31,30,32;
                      ~((real_of_num:num->real)(a2:num) =
                        (real_of_num:num->real)0 \/
                        (real_of_num:num->real)(b2:num) =
                        (real_of_num:num->real)0)
                      ==> ~((real_of_num:num->real)(a1:num) =
                            (real_of_num:num->real)0 \/
                            (real_of_num:num->real)(b1:num) =
                            (real_of_num:num->real)0)
                      ==> (real_le:real->real->bool)
                          ((qnorm:num->real->real) (p:num)
                          ((real_add:real->real->real) (x:real)
                          (y:real)))
                          ((real_max:real->real->real)
                           ((qnorm:num->real->real) (p:num) (x:real))
                          ((qnorm:num->real->real) (p:num) (y:real))) [87]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_OF_NUM_EQ]),23,20,19,27,26,31,30,86;
                      ~((real_abs:real->real) (y:real) =
                        (real_of_num:num->real)0)
                      ==> ~((real_abs:real->real) (x:real) =
                            (real_of_num:num->real)0)
                      ==> (real_le:real->real->bool)
                          ((qnorm:num->real->real) (p:num)
                          ((real_add:real->real->real) (x:real)
                          (y:real)))
                          ((real_max:real->real->real)
                           ((qnorm:num->real->real) (p:num) (x:real))
                          ((qnorm:num->real->real) (p:num) (y:real))) [88]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_DIV_EQ_0]),23,20,19,27,26,31,30,87;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM REAL_ABS_ZERO]),23,20,19,27,26,31,30,88;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),23,20,19,27,26,29;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "a2:num"; parse_term "b2:num"]),23,20,19,27,26,28;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),23,20,19,25;
              !(p':num) (q:num).
                  ~((q:num) = 0) /\
                  (real_abs:real->real) (x:real) =
                  (real_div:real->real->real)
                  ((real_of_num:num->real)(p':num))
                  ((real_of_num:num->real)(q:num))
                  ==> (!(p':num) (q:num).
                           ~((q:num) = 0) /\
                           (real_abs:real->real) (y:real) =
                           (real_div:real->real->real)
                           ((real_of_num:num->real)(p':num))
                           ((real_of_num:num->real)(q:num))
                           ==> ~((y:real) = (real_of_num:num->real)0)
                           ==> ~((x:real) = (real_of_num:num->real)0)
                           ==> (real_le:real->real->bool)
                               ((qnorm:num->real->real) (p:num)
                               ((real_add:real->real->real) (x:real)
                               (y:real)))
                               ((real_max:real->real->real)
                                ((qnorm:num->real->real) (p:num)
                                (x:real))
                               ((qnorm:num->real->real) (p:num)
                               (y:real)))) [89]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "a1:num"; parse_term "b1:num"]),23,20,19,24;
              (rational:real->bool) (x:real)
              ==> (rational:real->bool) (y:real)
              ==> ~((y:real) = (real_of_num:num->real)0)
              ==> ~((x:real) = (real_of_num:num->real)0)
              ==> (real_le:real->real->bool)
                  ((qnorm:num->real->real) (p:num)
                  ((real_add:real->real->real) (x:real) (y:real)))
                  ((real_max:real->real->real)
                   ((qnorm:num->real->real) (p:num) (x:real))
                  ((qnorm:num->real->real) (p:num) (y:real))) [90]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [RATIONAL_ALT; LEFT_IMP_EXISTS_THM]),23,20,19,89;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "~(x = &0)";
  parse_term "~(y = &0)";
  parse_term "rational y";
  parse_term "rational x"]),23,22,21,20,19,18,17,90;
            !(x:real) (y:real).
                (real_le:real->real->bool)
                ((real_abs:real->real) (y:real))
                ((real_abs:real->real) (x:real))
                ==> ~((x:real) = (real_of_num:num->real)0)
                ==> ~((y:real) = (real_of_num:num->real)0)
                ==> (prime:num->bool) (p:num)
                ==> (rational:real->bool)
                    ((real_add:real->real->real) (x:real) (y:real))
                ==> (rational:real->bool) (x:real) /\
                    (rational:real->bool) (y:real)
                ==> (real_le:real->real->bool)
                    ((qnorm:num->real->real) (p:num)
                    ((real_add:real->real->real) (x:real) (y:real)))
                    ((real_max:real->real->real)
                     ((qnorm:num->real->real) (p:num) (x:real))
                    ((qnorm:num->real->real) (p:num) (y:real))) [91]
              by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),16;
            (!(x:real) (y:real).
                 (~((x:real) = (real_of_num:num->real)0)
                  ==> ~((y:real) = (real_of_num:num->real)0)
                  ==> (prime:num->bool) (p:num)
                  ==> (rational:real->bool)
                      ((real_add:real->real->real) (x:real) (y:real))
                  ==> (rational:real->bool) (x:real) /\
                      (rational:real->bool) (y:real)
                  ==> (real_le:real->real->bool)
                      ((qnorm:num->real->real) (p:num)
                      ((real_add:real->real->real) (x:real) (y:real)))
                      ((real_max:real->real->real)
                       ((qnorm:num->real->real) (p:num) (x:real))
                      ((qnorm:num->real->real) (p:num) (y:real))))
                 ==> ~((y:real) = (real_of_num:num->real)0)
                 ==> ~((x:real) = (real_of_num:num->real)0)
                 ==> (prime:num->bool) (p:num)
                 ==> (rational:real->bool)
                     ((real_add:real->real->real) (y:real) (x:real))
                 ==> (rational:real->bool) (y:real) /\
                     (rational:real->bool) (x:real)
                 ==> (real_le:real->real->bool)
                     ((qnorm:num->real->real) (p:num)
                     ((real_add:real->real->real) (y:real) (x:real)))
                     ((real_max:real->real->real)
                      ((qnorm:num->real->real) (p:num) (y:real))
                     ((qnorm:num->real->real) (p:num) (x:real)))) /\
            (!(x:real) (y:real).
                 (real_le:real->real->bool)
                 ((real_abs:real->real) (y:real))
                 ((real_abs:real->real) (x:real))
                 ==> ~((x:real) = (real_of_num:num->real)0)
                 ==> ~((y:real) = (real_of_num:num->real)0)
                 ==> (prime:num->bool) (p:num)
                 ==> (rational:real->bool)
                     ((real_add:real->real->real) (x:real) (y:real))
                 ==> (rational:real->bool) (x:real) /\
                     (rational:real->bool) (y:real)
                 ==> (real_le:real->real->bool)
                     ((qnorm:num->real->real) (p:num)
                     ((real_add:real->real->real) (x:real) (y:real)))
                     ((real_max:real->real->real)
                      ((qnorm:num->real->real) (p:num) (x:real))
                     ((qnorm:num->real->real) (p:num) (y:real)))) [92]
              by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),15,91;
            !(x:real) (y:real).
                ~((x:real) = (real_of_num:num->real)0)
                ==> ~((y:real) = (real_of_num:num->real)0)
                ==> (prime:num->bool) (p:num)
                ==> (rational:real->bool)
                    ((real_add:real->real->real) (x:real) (y:real))
                ==> (rational:real->bool) (x:real) /\
                    (rational:real->bool) (y:real)
                ==> (real_le:real->real->bool)
                    ((qnorm:num->real->real) (p:num)
                    ((real_add:real->real->real) (x:real) (y:real)))
                    ((real_max:real->real->real)
                     ((qnorm:num->real->real) (p:num) (x:real))
                    ((qnorm:num->real->real) (p:num) (y:real))) [93]
              by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (MESON [REAL_LE_TOTAL]
     (parse_term
        "(!x y. P x y ==> P y x) /\\ (!x y. abs y <= abs x ==> P x y)\n    ==> (!x y. P x y)"))),92;
            ~((x:real) = (real_of_num:num->real)0)
            ==> ~((y:real) = (real_of_num:num->real)0)
            ==> (prime:num->bool) (p:num)
            ==> (rational:real->bool)
                ((real_add:real->real->real) (x:real) (y:real))
            ==> (rational:real->bool) (x:real) /\
                (rational:real->bool) (y:real)
            ==> (real_le:real->real->bool)
                ((qnorm:num->real->real) (p:num)
                ((real_add:real->real->real) (x:real) (y:real)))
                ((real_max:real->real->real)
                 ((qnorm:num->real->real) (p:num) (x:real))
                ((qnorm:num->real->real) (p:num) (y:real))) [94] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY (fun t -> SPEC_TAC (t, t))
  [parse_term "y:real"; parse_term "x:real"]),93;
            (rational:real->bool) (x:real) /\
            (rational:real->bool) (y:real)
            ==> (real_le:real->real->bool)
                ((qnorm:num->real->real) (p:num)
                ((real_add:real->real->real) (x:real) (y:real)))
                ((real_max:real->real->real)
                 ((qnorm:num->real->real) (p:num) (x:real))
                ((qnorm:num->real->real) (p:num) (y:real))) [95]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),6,10,12,14,94;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,10,12,14,95;
          ~(rational:real->bool)
           ((real_add:real->real->real) (x:real) (y:real))
          ==> ((rational:real->bool)
               ((real_add:real->real->real) (x:real) (y:real))
               ==> (rational:real->bool) (x:real) /\
                   (rational:real->bool) (y:real))
          ==> (real_le:real->real->bool)
              ((qnorm:num->real->real) (p:num)
              ((real_add:real->real->real) (x:real) (y:real)))
              ((real_max:real->real->real)
               ((qnorm:num->real->real) (p:num) (x:real))
              ((qnorm:num->real->real) (p:num) (y:real))) [96]
          proof
            assume ~(rational:real->bool)
                    ((real_add:real->real->real) (x:real) (y:real)) [97];
            (qnorm:num->real->real) (p:num)
            ((real_add:real->real->real) (x:real) (y:real)) =
            (real_of_num:num->real)0 /\
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            ((qnorm:num->real->real) (p:num) (x:real)) [98]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [QNORM_POS_LE; QNORM_EQ_0]),6,10,12,97;
            (real_le:real->real->bool)
            ((qnorm:num->real->real) (p:num)
            ((real_add:real->real->real) (x:real) (y:real)))
            ((real_max:real->real->real)
             ((qnorm:num->real->real) (p:num) (x:real))
            ((qnorm:num->real->real) (p:num) (y:real))) [99]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "x = &0 /\\ &0 <= y ==> x <= max y z"))),6,10,12,97,98;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,10,12,97,99;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "rational(x + y)")),6,10,12,13,96;
        ~(prime:num->bool) (p:num)
        ==> ((rational:real->bool)
             ((real_add:real->real->real) (x:real) (y:real))
             ==> (rational:real->bool) (x:real) /\
                 (rational:real->bool) (y:real))
        ==> (real_le:real->real->bool)
            ((qnorm:num->real->real) (p:num)
            ((real_add:real->real->real) (x:real) (y:real)))
            ((real_max:real->real->real)
             ((qnorm:num->real->real) (p:num) (x:real))
            ((qnorm:num->real->real) (p:num) (y:real))) [100]
        proof
          assume ~(prime:num->bool) (p:num) [101];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_METIS_TAC [QNORM_EQ_0; REAL_ARITH (parse_term "x <= max x x")]),6,10,101;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "prime p")),6,10,11,100;
    qed
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "y = &0")),6,7,9;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "x = &0")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let QNORM_TRIANGLE = Miz3_inline.prove
 (`!p x y. (rational(x + y) ==> rational x /\ rational y)
           ==> qnorm p (x + y) <= qnorm p x + qnorm p y`,
  ("@binding:Examples/padics.ml:199:4:QNORM_TRIANGLE:0", {miz|forall p x y.
    (rational (x + y) ==> rational x /\ rational y)
    ==> qnorm p (x + y) <= qnorm p x + qnorm p y
proof
  let p be num;
  let x y be real;
  &0 <= qnorm p x /\ &0 <= qnorm p y [sufficient3] by REWRITE_TAC [QNORM_POS_LE];
  max (qnorm p x) (qnorm p y) <= qnorm p x + qnorm p y [sufficient2] by MATCH_MP_TAC
    (REAL_ARITH `&0 <= x /\ &0 <= y ==> max x y <= x + y`), sufficient3;
  qnorm p (x + y) <= max (qnorm p x) (qnorm p y)
  ==> qnorm p (x + y) <= qnorm p x + qnorm p y [sufficient] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] REAL_LE_TRANS), sufficient2;
qed by DISCH_THEN
  ((o) ((o) MP_TAC (SPEC `p:num`)) (MATCH_MP QNORM_ULTRA)), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* p-adic metric on the rationals. To keep theorems cleaner, we default to   *)
(* p = 2 in the case where p is non-prime.                                   *)
(* ------------------------------------------------------------------------- *)

let qadic_metric = new_definition
  `qadic_metric p =
        metric(rational,(\(x,y). qnorm (if prime p then p else 2) (x - y)))`;;

let QADIC_METRIC = Miz3_inline.prove
 (`(!p. mspace(qadic_metric p) = rational) /\
   (!p x y. mdist(qadic_metric p) (x,y) =
                if prime p then qnorm p (x - y)
                else qnorm 2 (x - y))`,
  ("@binding:Examples/padics.ml:217:4:QADIC_METRIC:0", {miz|(forall p. mspace (qadic_metric p) = rational) /\
(forall p x y.
     mdist (qadic_metric p) (x,y) =
     (if prime p then qnorm p (x - y) else qnorm 2 (x - y)))
proof
  forall p.
      mspace (qadic_metric p) = rational /\
      (forall x y.
           mdist (qadic_metric p) (x,y) =
           (if prime p then qnorm p (x - y) else qnorm 2 (x - y))) [sufficient]
  proof
    let p be num;
    (is_metric_space
     (rational,(\(x,y). qnorm (if prime p then p else 2) (x - y)))
     ==> mspace
         (metric
         (rational,(\(x,y). qnorm (if prime p then p else 2) (x - y)))) =
         rational /\
         mdist
         (metric
         (rational,(\(x,y). qnorm (if prime p then p else 2) (x - y)))) =
         (\(x,y). qnorm (if prime p then p else 2) (x - y)))
    ==> mspace (qadic_metric p) = rational /\
        (forall x y.
             mdist (qadic_metric p) (x,y) =
             (if prime p then qnorm p (x - y) else qnorm 2 (x - y))) [sufficient2]
    proof
      cases;
      suppose prime p [case_hyp];
        forall x y z.
            rational x /\ rational y /\ rational z
            ==> qnorm p (x - z) <= qnorm p (x - y) + qnorm p (y - z) [sufficient8]
        proof
          let x y z be real;
          assume rational x /\ rational y /\ rational z [hyp];
        qed by (SUBST1_TAC (REAL_ARITH `x - z:real = (x - y) + (y - z)`) THEN ASM_SIMP_TAC [QNORM_TRIANGLE; RATIONAL_CLOSED]), case_hyp, hyp;
        (forall x y.
             rational x /\ rational y ==> qnorm p (x - y) = qnorm p (y - x)) /\
        (forall x y z.
             rational x /\ rational y /\ rational z
             ==> qnorm p (x - z) <= qnorm p (x - y) + qnorm p (y - z)) [sufficient7] by thenl_ CONJ_TAC [MESON_TAC [QNORM_ABS; REAL_ABS_SUB]; ALL_TAC], case_hyp, sufficient8;
        (forall x y. x IN rational /\ y IN rational ==> &0 <= qnorm p (x - y)) /\
        (forall x y.
             x IN rational /\ y IN rational
             ==> (qnorm p (x - y) = &0 <=> x = y)) /\
        (forall x y.
             x IN rational /\ y IN rational
             ==> qnorm p (x - y) = qnorm p (y - x)) /\
        (forall x y z.
             x IN rational /\ y IN rational /\ z IN rational
             ==> qnorm p (x - z) <= qnorm p (x - y) + qnorm p (y - z)) [sufficient6] by ASM_SIMP_TAC
          [QNORM_POS_LE; QNORM_EQ_0; RATIONAL_CLOSED; REAL_SUB_0; PRIME_2; IN], case_hyp, sufficient7;
        is_metric_space (rational,(\(x,y). qnorm p (x - y))) [sufficient5] by REWRITE_TAC [is_metric_space], sufficient6;
        (is_metric_space (rational,(\(x,y). qnorm p (x - y)))
         ==> (forall x.
                  mspace (metric (rational,(\(x,y). qnorm p (x - y)))) x <=>
                  rational x) /\
             (forall p1 p2.
                  mdist (metric (rational,(\(x,y). qnorm p (x - y)))) (p1,p2) =
                  qnorm p (p1 - p2)))
        ==> (forall x.
                 mspace (metric (rational,(\(x,y). qnorm p (x - y)))) x <=>
                 rational x) /\
            (forall x y.
                 mdist (metric (rational,(\(x,y). qnorm p (x - y)))) (x,y) =
                 qnorm p (x - y)) [sufficient4] by DISCH_THEN MATCH_MP_TAC, case_hyp, sufficient5;
        (is_metric_space (rational,(\(x,y). qnorm p (x - y)))
         ==> mspace (metric (rational,(\(x,y). qnorm p (x - y)))) = rational /\
             mdist (metric (rational,(\(x,y). qnorm p (x - y)))) =
             (\(x,y). qnorm p (x - y)))
        ==> mspace (metric (rational,(\(x,y). qnorm p (x - y)))) = rational /\
            (forall x y.
                 mdist (metric (rational,(\(x,y). qnorm p (x - y)))) (x,y) =
                 qnorm p (x - y)) [sufficient3] by REWRITE_TAC [FUN_EQ_THM; FORALL_PAIR_THM], sufficient4;
      qed by ASM_REWRITE_TAC [qadic_metric], case_hyp, sufficient3;
      suppose ~prime p [case_hyp2];
        forall x y z.
            rational x /\ rational y /\ rational z
            ==> qnorm 2 (x - z) <= qnorm 2 (x - y) + qnorm 2 (y - z) [sufficient14]
        proof
          let x y z be real;
          assume rational x /\ rational y /\ rational z [hyp2];
        qed by (SUBST1_TAC (REAL_ARITH `x - z:real = (x - y) + (y - z)`) THEN ASM_SIMP_TAC [QNORM_TRIANGLE; RATIONAL_CLOSED]), case_hyp2, hyp2;
        (forall x y.
             rational x /\ rational y ==> qnorm 2 (x - y) = qnorm 2 (y - x)) /\
        (forall x y z.
             rational x /\ rational y /\ rational z
             ==> qnorm 2 (x - z) <= qnorm 2 (x - y) + qnorm 2 (y - z)) [sufficient13] by thenl_ CONJ_TAC [MESON_TAC [QNORM_ABS; REAL_ABS_SUB]; ALL_TAC], case_hyp2, sufficient14;
        (forall x y. x IN rational /\ y IN rational ==> &0 <= qnorm 2 (x - y)) /\
        (forall x y.
             x IN rational /\ y IN rational
             ==> (qnorm 2 (x - y) = &0 <=> x = y)) /\
        (forall x y.
             x IN rational /\ y IN rational
             ==> qnorm 2 (x - y) = qnorm 2 (y - x)) /\
        (forall x y z.
             x IN rational /\ y IN rational /\ z IN rational
             ==> qnorm 2 (x - z) <= qnorm 2 (x - y) + qnorm 2 (y - z)) [sufficient12] by ASM_SIMP_TAC
          [QNORM_POS_LE; QNORM_EQ_0; RATIONAL_CLOSED; REAL_SUB_0; PRIME_2; IN], case_hyp2, sufficient13;
        is_metric_space (rational,(\(x,y). qnorm 2 (x - y))) [sufficient11] by REWRITE_TAC [is_metric_space], sufficient12;
        (is_metric_space (rational,(\(x,y). qnorm 2 (x - y)))
         ==> (forall x.
                  mspace (metric (rational,(\(x,y). qnorm 2 (x - y)))) x <=>
                  rational x) /\
             (forall p1 p2.
                  mdist (metric (rational,(\(x,y). qnorm 2 (x - y)))) (p1,p2) =
                  qnorm 2 (p1 - p2)))
        ==> (forall x.
                 mspace (metric (rational,(\(x,y). qnorm 2 (x - y)))) x <=>
                 rational x) /\
            (forall x y.
                 mdist (metric (rational,(\(x,y). qnorm 2 (x - y)))) (x,y) =
                 qnorm 2 (x - y)) [sufficient10] by DISCH_THEN MATCH_MP_TAC, case_hyp2, sufficient11;
        (is_metric_space (rational,(\(x,y). qnorm 2 (x - y)))
         ==> mspace (metric (rational,(\(x,y). qnorm 2 (x - y)))) = rational /\
             mdist (metric (rational,(\(x,y). qnorm 2 (x - y)))) =
             (\(x,y). qnorm 2 (x - y)))
        ==> mspace (metric (rational,(\(x,y). qnorm 2 (x - y)))) = rational /\
            (forall x y.
                 mdist (metric (rational,(\(x,y). qnorm 2 (x - y)))) (x,y) =
                 qnorm 2 (x - y)) [sufficient9] by REWRITE_TAC [FUN_EQ_THM; FORALL_PAIR_THM], sufficient10;
      qed by ASM_REWRITE_TAC [qadic_metric], case_hyp2, sufficient9;
    end;
  qed by MP_TAC
    (ISPECL
       [`rational`;
       `\(x,y). qnorm (if prime p then p else 2) (x - y)`] METRIC), sufficient2;
qed by REWRITE_TAC [AND_FORALL_THM], sufficient;
|miz}));;

let QADIC_ULTRAMETRIC = Miz3_inline.prove
 (`!p x y z.
        x IN mspace(qadic_metric p) /\
        y IN mspace(qadic_metric p) /\
        z IN mspace(qadic_metric p)
        ==> mdist(qadic_metric p) (x,z) <=
            max (mdist(qadic_metric p) (x,y)) (mdist(qadic_metric p) (y,z))`,
  ("@binding:Examples/padics.ml:235:4:QADIC_ULTRAMETRIC:0", {miz|!p x y z. (x IN mspace (qadic_metric p) /\
y IN mspace (qadic_metric p) /\
z IN mspace (qadic_metric p)
==> mdist (qadic_metric p) (x,z) <=
    max (mdist (qadic_metric p) (x,y)) (mdist (qadic_metric p) (y,z)))
proof
  let p be num;
  cases;
  suppose prime p [case_hyp];
    forall x y z.
        rational x /\ rational y /\ rational z
        ==> qnorm p (x - z) <= max (qnorm p (x - y)) (qnorm p (y - z)) [sufficient2]
    proof
      let x y z be real;
      assume rational x /\ rational y /\ rational z [hyp];
    qed by (SUBST1_TAC (REAL_ARITH `x - z:real = (x - y) + (y - z)`) THEN ASM_SIMP_TAC [QNORM_ULTRA; RATIONAL_CLOSED]), case_hyp, hyp;
    forall x y z.
        x IN rational /\ y IN rational /\ z IN rational
        ==> qnorm p (x - z) <= max (qnorm p (x - y)) (qnorm p (y - z)) [sufficient] by REWRITE_TAC [IN], sufficient2;
  qed by ASM_REWRITE_TAC [QADIC_METRIC], case_hyp, sufficient;
  suppose ~prime p [case_hyp2];
    forall x y z.
        rational x /\ rational y /\ rational z
        ==> qnorm 2 (x - z) <= max (qnorm 2 (x - y)) (qnorm 2 (y - z)) [sufficient4]
    proof
      let x y z be real;
      assume rational x /\ rational y /\ rational z [hyp2];
    qed by (SUBST1_TAC (REAL_ARITH `x - z:real = (x - y) + (y - z)`) THEN ASM_SIMP_TAC [QNORM_ULTRA; RATIONAL_CLOSED]), case_hyp2, hyp2;
    forall x y z.
        x IN rational /\ y IN rational /\ z IN rational
        ==> qnorm 2 (x - z) <= max (qnorm 2 (x - y)) (qnorm 2 (y - z)) [sufficient3] by REWRITE_TAC [IN], sufficient4;
  qed by ASM_REWRITE_TAC [QADIC_METRIC], case_hyp2, sufficient3;
end;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Actual padics; make them a whole type ":padic", overlaying the versions   *)
(* for different p's with the same embedding of the rationals (using some    *)
(* arbitrary countably infinite subset that's the same for each value of p). *)
(* ------------------------------------------------------------------------- *)

let padic_tybij =
  let th = prove(`?x:real. T`,REWRITE_TAC[]) in
  REWRITE_RULE[] (new_type_definition "padic" ("mk_padic","dest_padic") th);;

let CARD_EQ_PADIC = Miz3_inline.prove
 (`(:padic) =_c (:real)`,
  ("@binding:Examples/padics.ml:258:4:CARD_EQ_PADIC:0", {miz|(:padic) =_c (:real)
proof
  (((?) :((padic->real)->bool)->bool)
   (\(f :padic->real).
    (((?) :((real->padic)->bool)->bool)
     (\(g :real->padic).
      ((((/\) :bool->bool->bool)
        (((!) :(padic->bool)->bool)
         (\(x :padic).
          ((((=) :padic->padic->bool)
            ((g :real->padic) ((f :padic->real) (x :padic)))) (x :padic)))))
       (((!) :(real->bool)->bool)
        (\(y :real).
         ((((=) :real->real->bool)
           ((f :padic->real) ((g :real->padic) (y :real)))) (y :real))))))))) [sufficient] by (MAP_EVERY EXISTS_TAC [`dest_padic`; `mk_padic`] THEN MESON_TAC [padic_tybij]);
qed by REWRITE_TAC [EQ_C_BIJECTIONS; IN_UNIV], sufficient;
|miz}));;

let prational =
  let th = prove
   (`?s:padic->bool. s =_c (:num)`,
    REWRITE_TAC[CARD_LE_EQ_SUBSET_UNIV] THEN
    TRANS_TAC CARD_LE_TRANS `(:real)` THEN
    SIMP_TAC[CARD_LT_NUM_REAL; CARD_LT_IMP_LE] THEN
    MATCH_MP_TAC CARD_EQ_IMP_LE THEN
    ONCE_REWRITE_TAC[CARD_EQ_SYM] THEN
    MATCH_ACCEPT_TAC CARD_EQ_PADIC) in
  new_specification ["prational"] th;;

let padic_of_rational,rational_of_padic =
  let th = prove
   (`prational =_c rational`,
    TRANS_TAC CARD_EQ_TRANS `(:num)` THEN
    MESON_TAC[CARD_EQ_RATIONAL; CARD_EQ_SYM; prational]) in
  CONJ_PAIR(new_specification ["rational_of_padic"; "padic_of_rational"]
   (REWRITE_RULE[EQ_C_BIJECTIONS; IN_UNIV] th));;

let IMAGE_PADIC_OF_RATIONAL_RATIONAL = Miz3_inline.prove
 (`IMAGE padic_of_rational rational = prational`,
  ("@binding:Examples/padics.ml:283:4:IMAGE_PADIC_OF_RATIONAL_RATIONAL:0", {miz|IMAGE padic_of_rational rational = prational
proof
  (forall x.
       x IN prational
       ==> rational_of_padic x IN rational /\
           padic_of_rational (rational_of_padic x) = x)
  ==> IMAGE padic_of_rational rational = prational [sufficient] by (MP_TAC rational_of_padic THEN SET_TAC []);
qed by MP_TAC padic_of_rational, sufficient;
|miz}));;

let padic_metric =
  let PADICS_EXIST = prove
   (`!p. ?(m:padic metric).
          mcomplete m /\
          mspace m = (:padic) /\
          mtopology m closure_of prational = (:padic) /\
          mtopology m derived_set_of prational = (:padic) /\
          !x y. rational x /\ rational y
                ==> mdist m (padic_of_rational x,padic_of_rational y) =
                    qnorm (if prime p then p else 2) (x - y)`,
    X_GEN_TAC `p:num` THEN
    MP_TAC(ISPEC `qadic_metric p` METRIC_COMPLETION_EXPLICIT) THEN
    REWRITE_TAC[QADIC_METRIC; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`s:(real->real)->bool`; `f:real->real->real`] THEN
    ABBREV_TAC `m = funspace rational real_euclidean_metric` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `mtopology (submetric m s) derived_set_of
                (IMAGE f rational):(real->real)->bool = s`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [TRANS_TAC SUBSET_TRANS
         `mtopology (submetric m s) derived_set_of s:(real->real)->bool` THEN
        ASM_SIMP_TAC[DERIVED_SET_OF_MONO] THEN
        REWRITE_TAC[DERIVED_SET_SUBSET_GEN; TOPSPACE_MTOPOLOGY] THEN
        MATCH_MP_TAC MCOMPLETE_IMP_CLOSED_IN THEN
        REWRITE_TAC[INTER_SUBSET; SUBMETRIC; SUBMETRIC_SUBMETRIC] THEN
        ASM_SIMP_TAC[SET_RULE
         `s SUBSET m ==> s INTER (s INTER m) INTER s = s`];
        TRANS_TAC SUBSET_TRANS
          `mtopology(submetric m s) closure_of
           (IMAGE (f:real->real->real) rational)` THEN
        CONJ_TAC THENL
         [REWRITE_TAC[MTOPOLOGY_SUBMETRIC; CLOSURE_OF_SUBTOPOLOGY] THEN
          ASM_SIMP_TAC[SET_RULE `t SUBSET s ==> s INTER t = t`; SUBSET_REFL];
          ALL_TAC] THEN
        REWRITE_TAC[CLOSURE_OF] THEN MATCH_MP_TAC(SET_RULE
         `u SUBSET v /\ t SUBSET u ==> s INTER (t UNION u) SUBSET v`) THEN
        ASM_SIMP_TAC[DERIVED_SET_OF_MONO] THEN
        REWRITE_TAC[METRIC_DERIVED_SET_OF; SUBSET; FORALL_IN_IMAGE] THEN
        ONCE_REWRITE_TAC[TAUT `p /\ q /\ r <=> q /\ p /\ r`] THEN
        REWRITE_TAC[EXISTS_IN_IMAGE; IN_ELIM_THM; IN_MBALL; SUBMETRIC] THEN
        X_GEN_TAC `x:real` THEN DISCH_TAC THEN CONJ_TAC THENL
         [ASM SET_TAC[]; X_GEN_TAC `r:real` THEN DISCH_TAC] THEN
        RULE_ASSUM_TAC(REWRITE_RULE[IN]) THEN REWRITE_TAC[IN] THEN
        RULE_ASSUM_TAC(REWRITE_RULE[MESON[]
         `(if prime p then qnorm p x else qnorm q x) =
          qnorm (if prime p then p else q) x`]) THEN
        ABBREV_TAC `p' = if prime p then p else 2` THEN
        SUBGOAL_THEN `prime p' /\ 2 <= p'` STRIP_ASSUME_TAC THENL
         [ASM_MESON_TAC[PRIME_2; PRIME_GE_2]; ALL_TAC] THEN
        MP_TAC(ISPECL [`inv(&p')`; `r:real`] REAL_ARCH_POW_INV) THEN
        ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
         [MATCH_MP_TAC REAL_INV_LT_1 THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN
          ASM_ARITH_TAC;
          ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
        ABBREV_TAC `y = x + &p' pow n` THEN EXISTS_TAC `y:real` THEN
        MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
        CONJ_TAC THENL [ASM_MESON_TAC[RATIONAL_CLOSED]; DISCH_TAC] THEN
        REWRITE_TAC[INTER; IN_ELIM_THM] THEN ONCE_REWRITE_TAC[TAUT
         `p /\ q /\ r /\ s <=> (q /\ r) /\ (q /\ r ==> p /\ s)`] THEN
        CONJ_TAC THENL [ASM SET_TAC[]; STRIP_TAC] THEN
        MP_TAC(ISPEC `m:(real->real)metric` (GSYM MDIST_0)) THEN
        ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
        EXPAND_TAC "y" THEN REWRITE_TAC[REAL_ADD_SUB] THEN
        ONCE_REWRITE_TAC[GSYM QNORM_ABS] THEN
        REWRITE_TAC[REAL_ARITH `abs(x - (x + y)) = abs y`] THEN
        ONCE_REWRITE_TAC[REAL_ARITH `abs x = abs(x / &1)`] THEN
        ASM_REWRITE_TAC[QNORM_ABS; qnorm; REAL_OF_NUM_POW] THEN
        CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ] THEN
        ASM_SIMP_TAC[INDEX_1; INDEX_EXP; INDEX_REFL; EXP] THEN
        ASM_REWRITE_TAC[ARITH_RULE `p <= 1 <=> ~(2 <= p)`] THEN
        REWRITE_TAC[real_div; MULT_CLAUSES; REAL_MUL_LID] THEN
        ASM_REWRITE_TAC[GSYM REAL_OF_NUM_POW; REAL_INV_POW] THEN
        REWRITE_TAC[REAL_POW_EQ_0; REAL_INV_EQ_0; REAL_OF_NUM_EQ] THEN
        ASM_SIMP_TAC[PRIME_IMP_NZ]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(s:(real->real)->bool) =_c (:real)` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM CARD_LE_ANTISYM] THEN CONJ_TAC THENL
       [TRANS_TAC CARD_LE_TRANS `mspace m:(real->real)->bool` THEN
        ASM_SIMP_TAC[CARD_LE_SUBSET] THEN EXPAND_TAC "m" THEN
        TRANS_TAC CARD_LE_TRANS `(:real) ^_c rational` THEN CONJ_TAC THENL
         [REWRITE_TAC[EXP_C; FUNSPACE; REAL_EUCLIDEAN_METRIC] THEN
          MATCH_MP_TAC CARD_LE_SUBSET THEN SET_TAC[];
          SIMP_TAC[CARD_EXP_LE_REAL; CARD_LE_REFL; COUNTABLE_RATIONAL]];
        MATCH_MP_TAC CARD_GE_PERFECT_SET THEN
        EXISTS_TAC `mtopology(submetric m (s:(real->real)->bool))` THEN
        ASM_SIMP_TAC[COMPLETELY_METRIZABLE_SPACE_MTOPOLOGY] THEN
        ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN CONJ_TAC THENL
         [ALL_TAC; MP_TAC RATIONAL_NUM THEN ASM SET_TAC[]] THEN
        MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
         [W(MP_TAC o PART_MATCH lhand DERIVED_SET_OF_SUBSET_CLOSURE_OF o
            lhand o snd) THEN
          REWRITE_TAC[CLOSURE_OF_SUBTOPOLOGY; MTOPOLOGY_SUBMETRIC] THEN
          ASM SET_TAC[];
          TRANS_TAC SUBSET_TRANS
           `mtopology (submetric m s) derived_set_of
              (IMAGE f rational):(real->real)->bool` THEN
          ASM_SIMP_TAC[DERIVED_SET_OF_MONO; SUBSET_REFL]]];
      ALL_TAC] THEN
    MP_TAC(fst(EQ_IMP_RULE(ISPECL [`f:real->real->real`; `rational`]
        INJECTIVE_ON_LEFT_INVERSE))) THEN
    ANTS_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `y:real`]) THEN
      ASM_REWRITE_TAC[] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) MDIST_REFL o lhand o lhand o
        snd) THEN
      ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN]) THEN
      CONV_TAC(LAND_CONV SYM_CONV) THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[QNORM_EQ_0; PRIME_2; RATIONAL_CLOSED] THEN
      REAL_ARITH_TAC;
      DISCH_THEN(X_CHOOSE_TAC `f':(real->real)->real`)] THEN
    MP_TAC(ISPECL
     [`padic_of_rational o (f':(real->real)->real)`;
      `(f:real->real->real) o rational_of_padic`;
      `IMAGE (f:real->real->real) rational`; `s:(real->real)->bool`;
      `prational`; `(:padic)`] EQ_C_BIJECTIONS_EXTEND) THEN
    ASM_REWRITE_TAC[IN_UNIV; SUBSET_UNIV] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC CARD_DIFF_CONG THEN ASM_REWRITE_TAC[SUBSET_UNIV] THEN
        REPEAT CONJ_TAC THENL
         [TRANS_TAC CARD_EQ_TRANS `(:real)` THEN ASM_REWRITE_TAC[] THEN
          ONCE_REWRITE_TAC[CARD_EQ_SYM] THEN REWRITE_TAC[CARD_EQ_PADIC];
          TRANS_TAC CARD_EQ_TRANS `rational` THEN CONJ_TAC THENL
           [MATCH_MP_TAC CARD_EQ_IMAGE THEN ASM SET_TAC[];
            TRANS_TAC CARD_EQ_TRANS `(:num)` THEN
            REWRITE_TAC[CARD_EQ_RATIONAL] THEN
            ONCE_REWRITE_TAC[CARD_EQ_SYM] THEN REWRITE_TAC[prational]];
          DISCH_THEN(K ALL_TAC) THEN TRANS_TAC CARD_LET_TRANS `rational` THEN
          REWRITE_TAC[CARD_LE_IMAGE] THEN
          TRANS_TAC CARD_LET_TRANS `(:num)` THEN
          SIMP_TAC[CARD_EQ_RATIONAL; CARD_EQ_IMP_LE] THEN
          TRANS_TAC CARD_LTE_TRANS `(:real)` THEN
          REWRITE_TAC[CARD_LT_NUM_REAL] THEN
          ASM_MESON_TAC[CARD_EQ_IMP_LE; CARD_EQ_SYM]];
        ASM_SIMP_TAC[FORALL_IN_IMAGE; o_THM] THEN
        MP_TAC rational_of_padic THEN MP_TAC padic_of_rational THEN
        ASM SET_TAC[]];
      REWRITE_TAC[LEFT_IMP_EXISTS_THM; FORALL_IN_IMAGE; IN_UNIV]] THEN
    MAP_EVERY X_GEN_TAC [`g:(real->real)->padic`; `h:padic->(real->real)`] THEN
    ASM_SIMP_TAC[FORALL_AND_THM; o_THM] THEN STRIP_TAC THEN
    ABBREV_TAC `m' = metric(IMAGE (g:(real->real)->padic) s,
                   (\(x,y). mdist m ((h:padic->real->real) x,h y)))` THEN
    EXISTS_TAC `m':padic metric` THEN
    MP_TAC(ISPECL
     [`IMAGE (g:(real->real)->padic) s`;
      `\(x,y). mdist m ((h:padic->real->real) x,h y)`] METRIC) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[is_metric_space; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
      REWRITE_TAC[FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
      ASM_SIMP_TAC[MDIST_POS_LE; MDIST_0; MDIST_TRIANGLE] THEN
      ASM_MESON_TAC[MDIST_SYM];
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [FUN_EQ_THM] THEN
      REWRITE_TAC[FORALL_PAIR_THM] THEN STRIP_TAC] THEN
    REWRITE_TAC[IMAGE_o; o_THM] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [mcomplete]) THEN
      REWRITE_TAC[CAUCHY_IN_SUBMETRIC; mcomplete; LIMIT_METRIC] THEN
      REWRITE_TAC[SUBMETRIC; cauchy_in] THEN DISCH_THEN(LABEL_TAC "*") THEN
      X_GEN_TAC `x:num->padic` THEN STRIP_TAC THEN FIRST_X_ASSUM
       (MP_TAC o SPEC `(h:padic->real->real) o (x:num->padic)`) THEN
      ASM_REWRITE_TAC[o_THM] THEN ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[EXISTS_IN_IMAGE; IN_INTER] THEN MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `l:real->real` THEN
      DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_FORALL THEN
      GEN_TAC THEN MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `prational = IMAGE (g:(real->real)->padic)
                        (IMAGE (f:real->real->real) rational)`
    SUBST1_TAC THENL
     [MP_TAC rational_of_padic THEN MP_TAC padic_of_rational THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC
     `!x. x IN rational
          ==> g ((f:real->real->real) x) = padic_of_rational x` THEN
    REWRITE_TAC[IN] THEN
    DISCH_THEN(fun th -> SIMP_TAC[GSYM th]) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (free_in `prational` o concl))) THEN
    MATCH_MP_TAC(TAUT `(q ==> p) /\ q /\ r ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[CLOSURE_OF; TOPSPACE_MTOPOLOGY] THEN ASM SET_TAC[];
      REWRITE_TAC[METRIC_DERIVED_SET_OF] THEN
      ASM_REWRITE_TAC[SET_RULE `{y | y IN IMAGE f s /\ P y} =
          IMAGE f {x | x IN s /\ P(f x)}`] THEN
      SUBGOAL_THEN `(:padic) = IMAGE (g:(real->real)->padic) s`
      SUBST1_TAC THENL [ASM SET_TAC[]; AP_TERM_TAC] THEN
      FIRST_X_ASSUM
       (MP_TAC o GEN_REWRITE_RULE LAND_CONV [METRIC_DERIVED_SET_OF]) THEN
      ASM_REWRITE_TAC[SUBMETRIC; IN_MBALL] THEN
      ONCE_REWRITE_TAC[TAUT `p /\ q /\ r <=> q /\ p /\ r`] THEN
      REWRITE_TAC[EXISTS_IN_IMAGE; IN_MBALL; SUBMETRIC] THEN
      ASM_SIMP_TAC[SET_RULE `s SUBSET m ==> s INTER m = s`] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `k:real->real` THEN
      ASM_CASES_TAC `(k:real->real) IN s` THEN ASM_REWRITE_TAC[] THEN
      AP_TERM_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
      X_GEN_TAC `r:real` THEN ASM_CASES_TAC `&0 < r` THEN
      ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN ABS_TAC THEN ASM SET_TAC[];
      MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `y:real`]) THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[]]) in
  new_specification ["padic_metric"]
   (REWRITE_RULE[SKOLEM_THM] PADICS_EXIST);;

(* ------------------------------------------------------------------------- *)
(* Extract the individual characteristics.                                   *)
(* ------------------------------------------------------------------------- *)

let MSPACE_PADIC_METRIC = Miz3_inline.prove
 (`!p. mspace(padic_metric p) = (:padic)`,
  ("@binding:Examples/padics.ml:504:4:MSPACE_PADIC_METRIC:0", {miz|!p. (mspace (padic_metric p) = (:padic)) by REWRITE_TAC [padic_metric];
|miz}));;

let MCOMPLETE_PADIC_METRIC = Miz3_inline.prove
 (`!p. mcomplete (padic_metric p)`,
  ("@binding:Examples/padics.ml:508:4:MCOMPLETE_PADIC_METRIC:0", {miz|forall p. mcomplete (padic_metric p) by REWRITE_TAC [padic_metric];
|miz}));;

let padic_topology = new_definition
 `padic_topology p = mtopology (padic_metric p)`;;

let TOPSPACE_PADIC_TOPOLOGY = Miz3_inline.prove
 (`!p. topspace(padic_topology p) = (:padic)`,
  ("@binding:Examples/padics.ml:515:4:TOPSPACE_PADIC_TOPOLOGY:0", {miz|!p. (topspace (padic_topology p) = (:padic)) by REWRITE_TAC [padic_topology; TOPSPACE_MTOPOLOGY; MSPACE_PADIC_METRIC];
|miz}));;

let HAUSDORFF_SPACE_PADIC_TOPOLOGY = Miz3_inline.prove
 (`!p. hausdorff_space (padic_topology p)`,
  ("@binding:Examples/padics.ml:519:4:HAUSDORFF_SPACE_PADIC_TOPOLOGY:0", {miz|forall p. hausdorff_space (padic_topology p) by REWRITE_TAC [padic_topology; HAUSDORFF_SPACE_MTOPOLOGY];
|miz}));;

let CLOSURE_OF_PRATIONAL = Miz3_inline.prove
 (`!p. (padic_topology p) closure_of prational = (:padic)`,
  ("@binding:Examples/padics.ml:523:4:CLOSURE_OF_PRATIONAL:0", {miz|!p. (padic_topology p closure_of prational = (:padic)) by REWRITE_TAC [padic_topology; padic_metric];
|miz}));;

let DERIVED_SET_OF_PRATIONAL = Miz3_inline.prove
 (`!p. (padic_topology p) derived_set_of prational = (:padic)`,
  ("@binding:Examples/padics.ml:527:4:DERIVED_SET_OF_PRATIONAL:0", {miz|!p. (padic_topology p derived_set_of prational = (:padic)) by REWRITE_TAC [padic_topology; padic_metric];
|miz}));;

let pdist = new_definition
 `pdist p = mdist (padic_metric p)`;;

let PDIST_GEN = Miz3_inline.prove
 (`!p q r. rational q /\ rational r
         ==> pdist p (padic_of_rational q,padic_of_rational r) =
             if prime p then qnorm p (q - r) else qnorm 2 (q - r)`,
  ("@binding:Examples/padics.ml:534:4:PDIST_GEN:0", {miz|forall p q r.
    rational q /\ rational r
    ==> pdist p (padic_of_rational q,padic_of_rational r) =
        (if prime p then qnorm p (q - r) else qnorm 2 (q - r)) by (SIMP_TAC [pdist; padic_metric] THEN MESON_TAC []);
|miz}));;

let PDIST = Miz3_inline.prove
 (`!p q r. prime p /\ rational q /\ rational r
           ==> pdist p (padic_of_rational q,padic_of_rational r) =
               qnorm p (q - r)`,
  ("@binding:Examples/padics.ml:540:4:PDIST:0", {miz|!p q r. (prime p /\ rational q /\ rational r
==> pdist p (padic_of_rational q,padic_of_rational r) = qnorm p (q - r)) by SIMP_TAC [PDIST_GEN];
|miz}));;

let PDIST_ALT = Miz3_inline.prove
 (`!p q r. rational q /\ rational r
           ==> pdist p (padic_of_rational q,padic_of_rational r) =
               qnorm (if prime p then p else 2) (q - r)`,
  ("@binding:Examples/padics.ml:546:4:PDIST_ALT:0", {miz|forall p q r.
    rational q /\ rational r
    ==> pdist p (padic_of_rational q,padic_of_rational r) =
        qnorm (if prime p then p else 2) (q - r) by (SIMP_TAC [PDIST_GEN] THEN MESON_TAC []);
|miz}));;

let PDIST_POS_LE = Miz3_inline.prove
 (`!p x y. &0 <= pdist p (x,y)`,
  ("@binding:Examples/padics.ml:552:4:PDIST_POS_LE:0", {miz|forall p x y. &0 <= pdist p (x,y) by SIMP_TAC [pdist; MDIST_POS_LE; MSPACE_PADIC_METRIC; IN_UNIV];
|miz}));;

let PDIST_REFL = Miz3_inline.prove
 (`!p x. pdist p (x,x) = &0`,
  ("@binding:Examples/padics.ml:556:4:PDIST_REFL:0", {miz|forall p x. pdist p (x,x) = &0 by SIMP_TAC [pdist; MDIST_REFL; MSPACE_PADIC_METRIC; IN_UNIV];
|miz}));;

let PDIST_SYM = Miz3_inline.prove
 (`!p x y. pdist p (x,y) = pdist p (y,x)`,
  ("@binding:Examples/padics.ml:560:4:PDIST_SYM:0", {miz|forall p x y. pdist p (x,y) = pdist p (y,x) by SIMP_TAC [pdist; MDIST_SYM; MSPACE_PADIC_METRIC; IN_UNIV];
|miz}));;

let PDIST_EQ_0 = Miz3_inline.prove
 (`!p x y. pdist p (x,y) = &0 <=> x = y`,
  ("@binding:Examples/padics.ml:564:4:PDIST_EQ_0:0", {miz|forall p x y. pdist p (x,y) = &0 <=> x = y by SIMP_TAC [pdist; MDIST_0; MSPACE_PADIC_METRIC; IN_UNIV];
|miz}));;

let PDIST_TRIANGLE = Miz3_inline.prove
 (`!p x y z.
        pdist p (x,z) <= pdist p (x,y) + pdist p (y,z)`,
  ("@binding:Examples/padics.ml:568:4:PDIST_TRIANGLE:0", {miz|forall p x y z. pdist p (x,z) <= pdist p (x,y) + pdist p (y,z) by SIMP_TAC [pdist; MDIST_TRIANGLE; MSPACE_PADIC_METRIC; IN_UNIV];
|miz}));;

let PDIST_ULTRA = Miz3_inline.prove
 (`!p x y z.
        pdist p (x,z) <= max (pdist p (x,y)) (pdist p (y,z))`,
  ("@binding:Examples/padics.ml:573:4:PDIST_ULTRA:0", {miz|forall p x y z. pdist p (x,z) <= max (pdist p (x,y)) (pdist p (y,z))
proof
  let p be num;
  (forall x.
       x IN rational
       ==> (forall x'.
                x' IN rational
                ==> (forall x''.
                         x'' IN rational
                         ==> pdist p
                             (padic_of_rational x,padic_of_rational x'') <=
                             max
                             (pdist p
                             (padic_of_rational x,padic_of_rational x'))
                             (pdist p
                             (padic_of_rational x',padic_of_rational x''))))) /\
  closed_in
  (prod_topology (padic_topology p)
  (prod_topology (padic_topology p) (padic_topology p)))
  {x | x IN
       topspace
       (prod_topology (padic_topology p)
       (prod_topology (padic_topology p) (padic_topology p))) /\
       (\(x,y,z). pdist p (x,z) <= max (pdist p (x,y)) (pdist p (y,z))) x} [sufficient6]
  proof
    thus forall x.
        x IN rational
        ==> (forall x'.
                 x' IN rational
                 ==> (forall x''.
                          x'' IN rational
                          ==> pdist p
                              (padic_of_rational x,padic_of_rational x'') <=
                              max
                              (pdist p
                              (padic_of_rational x,padic_of_rational x'))
                              (pdist p
                              (padic_of_rational x',padic_of_rational x''))))
    proof
      forall x.
          rational x
          ==> (forall x'.
                   rational x'
                   ==> (forall x''.
                            rational x''
                            ==> pdist p
                                (padic_of_rational x,padic_of_rational x'') <=
                                max
                                (pdist p
                                (padic_of_rational x,padic_of_rational x'))
                                (pdist p
                                (padic_of_rational x',padic_of_rational x'')))) [sufficient26]
      proof
        let x be real;
        assume rational x [hyp];
        let x' be real;
        assume rational x' [hyp2];
        let x'' be real;
        assume rational x'' [hyp3];
        (if prime p then qnorm p (x - x'') else qnorm 2 (x - x'')) <=
        max (if prime p then qnorm p (x - x') else qnorm 2 (x - x'))
        (if prime p then qnorm p (x' - x'') else qnorm 2 (x' - x'')) [sufficient27]
        proof
          cases;
          suppose prime p [case_hyp];
            qnorm p (x - x' + x' - x'') = qnorm p (x - x'') [sufficient33] by (AP_TERM_TAC THEN REAL_ARITH_TAC), hyp, hyp2, hyp3, case_hyp;
            (<=) (qnorm p (x - x' + x' - x'')) = (<=) (qnorm p (x - x'')) [sufficient32] by AP_TERM_TAC, sufficient33;
            qnorm p (x - x' + x' - x'') <=
            max (qnorm p (x - x')) (qnorm p (x' - x'')) <=>
            qnorm p (x - x'') <= max (qnorm p (x - x')) (qnorm p (x' - x'')) [sufficient31] by AP_THM_TAC, hyp, hyp2, hyp3, case_hyp, sufficient32;
            qnorm p (x - x' + x' - x'') <=
            max (qnorm p (x - x')) (qnorm p (x' - x''))
            ==> qnorm p (x - x'') <= max (qnorm p (x - x')) (qnorm p (x' - x'')) [sufficient30] by MATCH_MP_TAC EQ_IMP, sufficient31;
            ((rational (x - x' + x' - x'')
              ==> rational (x - x') /\ rational (x' - x''))
             ==> qnorm p (x - x' + x' - x'') <=
                 max (qnorm p (x - x')) (qnorm p (x' - x'')))
            ==> qnorm p (x - x'') <= max (qnorm p (x - x')) (qnorm p (x' - x'')) [sufficient29] by ASM_SIMP_TAC [RATIONAL_CLOSED], hyp, hyp2, hyp3, case_hyp, sufficient30;
            qnorm p (x - x'') <= max (qnorm p (x - x')) (qnorm p (x' - x'')) [sufficient28] by W ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) rand rand) QNORM_ULTRA)) rand) snd), hyp, hyp2, hyp3, case_hyp, sufficient29;
            qnorm p (x - x'') <=
            max (if true then qnorm p (x - x') else qnorm 2 (x - x'))
            (if true then qnorm p (x' - x'') else qnorm 2 (x' - x'')) [reduced] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, case_hyp, sufficient28;
          qed by REWRITE_TAC, case_hyp, reduced;
          suppose ~prime p [case_hyp2];
            qnorm 2 (x - x' + x' - x'') = qnorm 2 (x - x'') [sufficient39] by (AP_TERM_TAC THEN REAL_ARITH_TAC), hyp, hyp2, hyp3, case_hyp2;
            (<=) (qnorm 2 (x - x' + x' - x'')) = (<=) (qnorm 2 (x - x'')) [sufficient38] by AP_TERM_TAC, sufficient39;
            qnorm 2 (x - x' + x' - x'') <=
            max (qnorm 2 (x - x')) (qnorm 2 (x' - x'')) <=>
            qnorm 2 (x - x'') <= max (qnorm 2 (x - x')) (qnorm 2 (x' - x'')) [sufficient37] by AP_THM_TAC, hyp, hyp2, hyp3, case_hyp2, sufficient38;
            qnorm 2 (x - x' + x' - x'') <=
            max (qnorm 2 (x - x')) (qnorm 2 (x' - x''))
            ==> qnorm 2 (x - x'') <= max (qnorm 2 (x - x')) (qnorm 2 (x' - x'')) [sufficient36] by MATCH_MP_TAC EQ_IMP, sufficient37;
            ((rational (x - x' + x' - x'')
              ==> rational (x - x') /\ rational (x' - x''))
             ==> qnorm 2 (x - x' + x' - x'') <=
                 max (qnorm 2 (x - x')) (qnorm 2 (x' - x'')))
            ==> qnorm 2 (x - x'') <= max (qnorm 2 (x - x')) (qnorm 2 (x' - x'')) [sufficient35] by ASM_SIMP_TAC [RATIONAL_CLOSED], hyp, hyp2, hyp3, case_hyp2, sufficient36;
            qnorm 2 (x - x'') <= max (qnorm 2 (x - x')) (qnorm 2 (x' - x'')) [sufficient34] by W ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) rand rand) QNORM_ULTRA)) rand) snd), hyp, hyp2, hyp3, case_hyp2, sufficient35;
            qnorm 2 (x - x'') <=
            max (if false then qnorm p (x - x') else qnorm 2 (x - x'))
            (if false then qnorm p (x' - x'') else qnorm 2 (x' - x'')) [reduced2] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, case_hyp2, sufficient34;
          qed by REWRITE_TAC, case_hyp2, reduced2;
        end;
      qed by ASM_SIMP_TAC [PDIST_GEN], hyp, hyp2, hyp3, sufficient27;
    qed by REWRITE_TAC [IN], sufficient26;
    thus closed_in
    (prod_topology (padic_topology p)
    (prod_topology (padic_topology p) (padic_topology p)))
    {x | x IN
         topspace
         (prod_topology (padic_topology p)
         (prod_topology (padic_topology p) (padic_topology p))) /\
         (\(x,y,z). pdist p (x,z) <= max (pdist p (x,y)) (pdist p (y,z))) x}
    proof
      exists top'.
          continuous_map
          (prod_topology (padic_topology p)
           (prod_topology (padic_topology p) (padic_topology p)),
           top')
          (\x.
               max (pdist p (FST x,FST (SND x)))
               (pdist p (FST (SND x),SND (SND x))) -
               pdist p (FST x,SND (SND x))) /\
          closed_in top' {t | &0 <= t} [sufficient9]
      proof
        take euclideanreal;
        thus continuous_map
        (prod_topology (padic_topology p)
         (prod_topology (padic_topology p) (padic_topology p)),
         euclideanreal)
        (\x.
             max (pdist p (FST x,FST (SND x)))
             (pdist p (FST (SND x),SND (SND x))) -
             pdist p (FST x,SND (SND x)))
        proof
          continuous_map
          (prod_topology (padic_topology p)
           (prod_topology (padic_topology p) (padic_topology p)),
           euclideanreal)
          (\x.
               max (pdist p (FST x,FST (SND x)))
               (pdist p (FST (SND x),SND (SND x)))) /\
          continuous_map
          (prod_topology (padic_topology p)
           (prod_topology (padic_topology p) (padic_topology p)),
           euclideanreal)
          (\x. pdist p (FST x,SND (SND x))) [sufficient10]
          proof
            thus continuous_map
            (prod_topology (padic_topology p)
             (prod_topology (padic_topology p) (padic_topology p)),
             euclideanreal)
            (\x.
                 max (pdist p (FST x,FST (SND x)))
                 (pdist p (FST (SND x),SND (SND x))))
            proof
              continuous_map
              (prod_topology (padic_topology p)
               (prod_topology (padic_topology p) (padic_topology p)),
               euclideanreal)
              (\x. pdist p (FST x,FST (SND x))) [first]
              proof
                exists top2.
                    continuous_map
                    (prod_topology (padic_topology p)
                     (prod_topology (padic_topology p) (padic_topology p)),
                     prod_topology (padic_topology p) top2)
                    SND [sufficient20] by MESON_TAC [CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND];
                continuous_map
                (prod_topology (padic_topology p)
                 (prod_topology (padic_topology p) (padic_topology p)),
                 padic_topology p)
                (\x. FST (SND x)) [sufficient19] by REPEAT
                  (orelse_ (MATCH_MP_TAC CONTINUOUS_MAP_FST_OF)
                     (MATCH_MP_TAC CONTINUOUS_MAP_SND_OF)), sufficient20;
                continuous_map
                (prod_topology (padic_topology p)
                 (prod_topology (padic_topology p) (padic_topology p)),
                 padic_topology p)
                FST /\
                continuous_map
                (prod_topology (padic_topology p)
                 (prod_topology (padic_topology p) (padic_topology p)),
                 padic_topology p)
                (\x. FST (SND x)) [sufficient18] by REWRITE_TAC [CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND], sufficient19;
                continuous_map
                (prod_topology (padic_topology p)
                 (prod_topology (padic_topology p) (padic_topology p)),
                 mtopology (padic_metric p))
                FST /\
                continuous_map
                (prod_topology (padic_topology p)
                 (prod_topology (padic_topology p) (padic_topology p)),
                 mtopology (padic_metric p))
                (\x. FST (SND x)) [sufficient17] by REWRITE_TAC [GSYM padic_topology], sufficient18;
                continuous_map
                (prod_topology (padic_topology p)
                 (prod_topology (padic_topology p) (padic_topology p)),
                 euclideanreal)
                (\x. mdist (padic_metric p) (FST x,FST (SND x))) [sufficient16] by MATCH_MP_TAC CONTINUOUS_MAP_MDIST, sufficient17;
              qed by PURE_REWRITE_TAC [pdist], sufficient16;
              continuous_map
              (prod_topology (padic_topology p)
               (prod_topology (padic_topology p) (padic_topology p)),
               euclideanreal)
              (\x. pdist p (FST (SND x),SND (SND x))) [second]
              proof
                continuous_map
                (prod_topology (padic_topology p)
                 (prod_topology (padic_topology p) (padic_topology p)),
                 padic_topology p)
                (\x. FST (SND x)) /\
                continuous_map
                (prod_topology (padic_topology p)
                 (prod_topology (padic_topology p) (padic_topology p)),
                 padic_topology p)
                (\x. SND (SND x)) [sufficient23]
                proof
                  thus continuous_map
                  (prod_topology (padic_topology p)
                   (prod_topology (padic_topology p) (padic_topology p)),
                   padic_topology p)
                  (\x. FST (SND x))
                  proof
                    exists top2.
                        continuous_map
                        (prod_topology (padic_topology p)
                         (prod_topology (padic_topology p) (padic_topology p)),
                         prod_topology (padic_topology p) top2)
                        SND [sufficient25] by MESON_TAC [CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND];
                  qed by REPEAT
                    (orelse_ (MATCH_MP_TAC CONTINUOUS_MAP_FST_OF)
                       (MATCH_MP_TAC CONTINUOUS_MAP_SND_OF)), sufficient25;
                  thus continuous_map
                  (prod_topology (padic_topology p)
                   (prod_topology (padic_topology p) (padic_topology p)),
                   padic_topology p)
                  (\x. SND (SND x))
                  proof
                    exists top1.
                        continuous_map
                        (prod_topology (padic_topology p)
                         (prod_topology (padic_topology p) (padic_topology p)),
                         prod_topology top1 (padic_topology p))
                        SND [sufficient24] by MESON_TAC [CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND];
                  qed by REPEAT
                    (orelse_ (MATCH_MP_TAC CONTINUOUS_MAP_FST_OF)
                       (MATCH_MP_TAC CONTINUOUS_MAP_SND_OF)), sufficient24;
                end;
                continuous_map
                (prod_topology (padic_topology p)
                 (prod_topology (padic_topology p) (padic_topology p)),
                 mtopology (padic_metric p))
                (\x. FST (SND x)) /\
                continuous_map
                (prod_topology (padic_topology p)
                 (prod_topology (padic_topology p) (padic_topology p)),
                 mtopology (padic_metric p))
                (\x. SND (SND x)) [sufficient22] by REWRITE_TAC [GSYM padic_topology], sufficient23;
                continuous_map
                (prod_topology (padic_topology p)
                 (prod_topology (padic_topology p) (padic_topology p)),
                 euclideanreal)
                (\x. mdist (padic_metric p) (FST (SND x),SND (SND x))) [sufficient21] by MATCH_MP_TAC CONTINUOUS_MAP_MDIST, sufficient22;
              qed by PURE_REWRITE_TAC [pdist], sufficient21;
            qed by TRY (then_ (MATCH_MP_TAC CONTINUOUS_MAP_REAL_MAX) CONJ_TAC), first, second;
            thus continuous_map
            (prod_topology (padic_topology p)
             (prod_topology (padic_topology p) (padic_topology p)),
             euclideanreal)
            (\x. pdist p (FST x,SND (SND x)))
            proof
              exists top1.
                  continuous_map
                  (prod_topology (padic_topology p)
                   (prod_topology (padic_topology p) (padic_topology p)),
                   prod_topology top1 (padic_topology p))
                  SND [sufficient15] by MESON_TAC [CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND];
              continuous_map
              (prod_topology (padic_topology p)
               (prod_topology (padic_topology p) (padic_topology p)),
               padic_topology p)
              (\x. SND (SND x)) [sufficient14] by REPEAT
                (orelse_ (MATCH_MP_TAC CONTINUOUS_MAP_FST_OF)
                   (MATCH_MP_TAC CONTINUOUS_MAP_SND_OF)), sufficient15;
              continuous_map
              (prod_topology (padic_topology p)
               (prod_topology (padic_topology p) (padic_topology p)),
               padic_topology p)
              FST /\
              continuous_map
              (prod_topology (padic_topology p)
               (prod_topology (padic_topology p) (padic_topology p)),
               padic_topology p)
              (\x. SND (SND x)) [sufficient13] by REWRITE_TAC [CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND], sufficient14;
              continuous_map
              (prod_topology (padic_topology p)
               (prod_topology (padic_topology p) (padic_topology p)),
               mtopology (padic_metric p))
              FST /\
              continuous_map
              (prod_topology (padic_topology p)
               (prod_topology (padic_topology p) (padic_topology p)),
               mtopology (padic_metric p))
              (\x. SND (SND x)) [sufficient12] by REWRITE_TAC [GSYM padic_topology], sufficient13;
              continuous_map
              (prod_topology (padic_topology p)
               (prod_topology (padic_topology p) (padic_topology p)),
               euclideanreal)
              (\x. mdist (padic_metric p) (FST x,SND (SND x))) [sufficient11] by MATCH_MP_TAC CONTINUOUS_MAP_MDIST, sufficient12;
            qed by PURE_REWRITE_TAC [pdist], sufficient11;
          end;
        qed by MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB, sufficient10;
        thus closed_in euclideanreal {t | &0 <= t} by REWRITE_TAC [GSYM REAL_CLOSED_IN; GSYM real_ge; REAL_CLOSED_HALFSPACE_GE];
      end;
      closed_in
      (prod_topology (padic_topology p)
      (prod_topology (padic_topology p) (padic_topology p)))
      {x | x IN
           topspace
           (prod_topology (padic_topology p)
           (prod_topology (padic_topology p) (padic_topology p))) /\
           max (pdist p (FST x,FST (SND x)))
           (pdist p (FST (SND x),SND (SND x))) -
           pdist p (FST x,SND (SND x)) IN
           {t | &0 <= t}} [sufficient8] by MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE, sufficient9;
      closed_in
      (prod_topology (padic_topology p)
      (prod_topology (padic_topology p) (padic_topology p)))
      {x | x IN
           topspace
           (prod_topology (padic_topology p)
           (prod_topology (padic_topology p) (padic_topology p))) /\
           (\(x,y,z).
                &0 <= max (pdist p (x,y)) (pdist p (y,z)) - pdist p (x,z))
           x} [sufficient7] by exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"!p. (\\\\(x,y,z). &0 <= f x y z) p <=>\\n         f (FST p) (FST(SND p)) (SND(SND p)) IN {t | &0 <= t}\"),\n      (REWRITE_TAC [FORALL_PAIR_THM; IN_ELIM_THM])) in\nPURE_REWRITE_TAC [lemma]", sufficient8;
    qed by ONCE_REWRITE_TAC [GSYM REAL_SUB_LE], sufficient7;
  end;
  (forall x y z.
       x IN IMAGE padic_of_rational rational /\
       y IN IMAGE padic_of_rational rational /\
       z IN IMAGE padic_of_rational rational
       ==> pdist p (x,z) <= max (pdist p (x,y)) (pdist p (y,z))) /\
  closed_in
  (prod_topology (padic_topology p)
  (prod_topology (padic_topology p) (padic_topology p)))
  {x | x IN
       topspace
       (prod_topology (padic_topology p)
       (prod_topology (padic_topology p) (padic_topology p))) /\
       (\(x,y,z). pdist p (x,z) <= max (pdist p (x,y)) (pdist p (y,z))) x} [sufficient5] by REWRITE_TAC [RIGHT_FORALL_IMP_THM; IMP_CONJ; FORALL_IN_IMAGE], sufficient6;
  (forall x y z.
       x IN prational /\ y IN prational /\ z IN prational
       ==> pdist p (x,z) <= max (pdist p (x,y)) (pdist p (y,z))) /\
  closed_in
  (prod_topology (padic_topology p)
  (prod_topology (padic_topology p) (padic_topology p)))
  {x | x IN
       topspace
       (prod_topology (padic_topology p)
       (prod_topology (padic_topology p) (padic_topology p))) /\
       (\(x,y,z). pdist p (x,z) <= max (pdist p (x,y)) (pdist p (y,z))) x} [sufficient4] by REWRITE_TAC [GSYM IMAGE_PADIC_OF_RATIONAL_RATIONAL], sufficient5;
  ((forall p1 p1' p2.
        p1 IN prational /\ p1' IN prational /\ p2 IN prational
        ==> pdist p (p1,p2) <= max (pdist p (p1,p1')) (pdist p (p1',p2))) /\
   closed_in
   (prod_topology (padic_topology p)
   (prod_topology (padic_topology p) (padic_topology p)))
   {x | x IN
        topspace
        (prod_topology (padic_topology p)
        (prod_topology (padic_topology p) (padic_topology p))) /\
        (\(x,y,z). pdist p (x,z) <= max (pdist p (x,y)) (pdist p (y,z)))
        x}
   ==> (forall p1 p1' p2.
            pdist p (p1,p2) <= max (pdist p (p1,p1')) (pdist p (p1',p2))))
  ==> (forall x y z.
           pdist p (x,z) <= max (pdist p (x,y)) (pdist p (y,z))) [sufficient3] by DISCH_THEN MATCH_MP_TAC, sufficient4;
  ((forall p1 p1' p2.
        p1 IN prational /\ p1' IN prational /\ p2 IN prational
        ==> pdist p (p1,p2) <= max (pdist p (p1,p1')) (pdist p (p1',p2))) /\
   closed_in
   (prod_topology (padic_topology p)
   (prod_topology (padic_topology p) (padic_topology p)))
   {x | x IN
        topspace
        (prod_topology (padic_topology p)
        (prod_topology (padic_topology p) (padic_topology p))) /\
        (\(x,y,z). pdist p (x,z) <= max (pdist p (x,y)) (pdist p (y,z)))
        x}
   ==> (forall p1 p1' p2.
            p1 IN padic_topology p closure_of prational /\
            p1' IN padic_topology p closure_of prational /\
            p2 IN padic_topology p closure_of prational
            ==> pdist p (p1,p2) <=
                max (pdist p (p1,p1')) (pdist p (p1',p2))))
  ==> (forall x y z.
           pdist p (x,z) <= max (pdist p (x,y)) (pdist p (y,z))) [sufficient2] by REWRITE_TAC [CLOSURE_OF_PRATIONAL; IN_UNIV], sufficient3;
  ((forall x.
        x IN prational CROSS prational CROSS prational
        ==> (\(x,y,z).
                 pdist p (x,z) <= max (pdist p (x,y)) (pdist p (y,z)))
            x) /\
   closed_in
   (prod_topology (padic_topology p)
   (prod_topology (padic_topology p) (padic_topology p)))
   {x | x IN
        topspace
        (prod_topology (padic_topology p)
        (prod_topology (padic_topology p) (padic_topology p))) /\
        (\(x,y,z). pdist p (x,z) <= max (pdist p (x,y)) (pdist p (y,z)))
        x}
   ==> (forall x.
            x IN
            prod_topology (padic_topology p)
            (prod_topology (padic_topology p) (padic_topology p)) closure_of
            prational CROSS prational CROSS prational
            ==> (\(x,y,z).
                     pdist p (x,z) <= max (pdist p (x,y)) (pdist p (y,z)))
                x))
  ==> (forall x y z.
           pdist p (x,z) <= max (pdist p (x,y)) (pdist p (y,z))) [sufficient] by REWRITE_TAC [FORALL_PAIR_THM; IN_CROSS; CLOSURE_OF_CROSS], sufficient2;
qed by MP_TAC
  (ISPECL
     [`prod_topology (padic_topology p)
                   (prod_topology (padic_topology p) (padic_topology p))`;
     `\(x,y,z). pdist p (x,z)
               <= max (pdist p (x,y)) (pdist p (y,z))`;
     `prational CROSS prational CROSS prational`]
     FORALL_IN_CLOSURE_OF), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Extend addition and multiplication operations from the rationals.         *)
(* Also introduce a few natural derived operations.                          *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_PADIC_ADDITION,PADIC_ADD_OF_RATIONAL =
  let lemma = prove
   (`!p x y. cauchy_in (qadic_metric p) x /\ cauchy_in (qadic_metric p) y
           ==> cauchy_in (qadic_metric p) (\n. x n + y n)`,
    GEN_TAC THEN REWRITE_TAC[cauchy_in; QADIC_METRIC] THEN
    ONCE_REWRITE_TAC[GSYM COND_RATOR] THEN REWRITE_TAC[ETA_AX] THEN
    ONCE_REWRITE_TAC[GSYM COND_RAND] THEN
    ABBREV_TAC `p' = if prime p then p else 2` THEN
    SUBGOAL_THEN `prime p'` MP_TAC THENL [ASM_MESON_TAC[PRIME_2]; ALL_TAC] THEN
    SPEC_TAC(`p':num`,`p':num`) THEN POP_ASSUM_LIST(K ALL_TAC) THEN
    X_GEN_TAC `p:num` THEN DISCH_TAC THEN REWRITE_TAC[IN] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[RATIONAL_CLOSED] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `e:real`)) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `M:num` THEN DISCH_TAC THEN
    X_GEN_TAC `N:num` THEN DISCH_TAC THEN EXISTS_TAC `MAX M N` THEN
    REWRITE_TAC[ARITH_RULE `MAX M N <= n <=> M <= n /\ N <= n`] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ARITH
     `(x + y) - (x' + y'):real = (x - x') + (y - y')`] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) QNORM_ULTRA o lhand o snd) THEN
    ASM_SIMP_TAC[RATIONAL_CLOSED] THEN MATCH_MP_TAC(REAL_ARITH
     `a < e /\ b < e ==> x <= max a b ==> x < e`) THEN
    ASM_SIMP_TAC[]) in
  let padic_addition_exists = prove
   (`!p. ?plus.
        continuous_map
         (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
         (\(a,b). plus a b) /\
        !x y. rational x /\ rational y
              ==> plus (padic_of_rational x) (padic_of_rational y) =
                  padic_of_rational (x + y)`,
    GEN_TAC THEN
    MP_TAC(ISPECL
     [`prod_metric (padic_metric p) (padic_metric p)`;
      `padic_metric p`;
      `\(x,y). padic_of_rational
           (rational_of_padic x + rational_of_padic y)`;
      `prational CROSS prational`]
     CAUCHY_CONTINUOUS_MAP_EXTENDS_TO_CONTINUOUS_CLOSURE_OF) THEN
    REWRITE_TAC[MTOPOLOGY_PROD_METRIC; CLOSURE_OF_CROSS] THEN
    REWRITE_TAC[GSYM padic_topology; CLOSURE_OF_PRATIONAL] THEN
    REWRITE_TAC[CROSS_UNIV; SUBTOPOLOGY_UNIV] THEN
    REWRITE_TAC[MCOMPLETE_PADIC_METRIC; SUBMETRIC_PROD_METRIC] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[cauchy_continuous_map; FORALL_PAIR_FUN_THM] THEN
      REWRITE_TAC[CAUCHY_IN_PROD_METRIC; o_DEF; ETA_AX] THEN
      REWRITE_TAC[CAUCHY_IN_SUBMETRIC; TAUT
       `(p /\ p') /\ q /\ q' ==> r <=> p ==> q ==> p' /\ q' ==> r`] THEN
      REWRITE_TAC[GSYM IMAGE_PADIC_OF_RATIONAL_RATIONAL; IN_IMAGE] THEN
      REWRITE_TAC[SKOLEM_THM; RIGHT_FORALL_IMP_THM; FORALL_AND_THM] THEN
      ONCE_REWRITE_TAC[GSYM FUN_EQ_THM] THEN
      REWRITE_TAC[LEFT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM] THEN
      ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN
      REWRITE_TAC[IMP_CONJ; FORALL_UNWIND_THM2] THEN
      X_GEN_TAC `x:num->real` THEN DISCH_TAC THEN
      ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN
      REWRITE_TAC[FORALL_UNWIND_THM2] THEN
      X_GEN_TAC `y:num->real` THEN DISCH_TAC THEN
      REWRITE_TAC[cauchy_in; MSPACE_PADIC_METRIC; IN_UNIV] THEN
      ASM_SIMP_TAC[rational_of_padic; GSYM pdist] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN]) THEN
      ASM_SIMP_TAC[PDIST_ALT; RATIONAL_CLOSED] THEN
      MP_TAC(ISPECL [`p:num`; `x:num->real`; `y:num->real`] lemma) THEN
      ASM_REWRITE_TAC[cauchy_in; QADIC_METRIC] THEN
      ASM_CASES_TAC `prime p` THEN ASM_SIMP_TAC[IN; RATIONAL_CLOSED];
      REWRITE_TAC[EXISTS_CURRY; FORALL_PAIR_THM] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `plus:padic->padic->padic` THEN
      REWRITE_TAC[IN_CROSS] THEN
      REWRITE_TAC[GSYM IMAGE_PADIC_OF_RATIONAL_RATIONAL; FORALL_IN_IMAGE_2] THEN
      SIMP_TAC[rational_of_padic] THEN SIMP_TAC[IN]]) in
  let th = new_specification ["padic_add"]
    (REWRITE_RULE[SKOLEM_THM] padic_addition_exists) in
  CONJ_PAIR(REWRITE_RULE[FORALL_AND_THM] th);;

let CONTINUOUS_MAP_PADIC_MULTIPLICATION,PADIC_MUL_OF_RATIONAL =
  let sublemma = prove
   (`!p x. prime p /\ cauchy_in (qadic_metric p) x
           ==> ?b. &0 < b /\ !n. qnorm p (x n) <= b`,
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP CAUCHY_IN_IMP_MBOUNDED) THEN
    REWRITE_TAC[MBOUNDED_POS; mcball; QADIC_METRIC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM; SUBSET; FORALL_IN_GSPEC] THEN
    MAP_EVERY X_GEN_TAC [`c:real`; `b:real`] THEN
    ASM_REWRITE_TAC[IN_UNIV; IN_ELIM_THM; FORALL_AND_THM] THEN
    REWRITE_TAC[IN] THEN STRIP_TAC THEN EXISTS_TAC `qnorm p c + b` THEN
    ASM_SIMP_TAC[REAL_LET_ADD; QNORM_POS_LE] THEN X_GEN_TAC `n:num` THEN
    SUBST1_TAC(REAL_ARITH `(x:num->real) n = --(c - x n) + c`) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) QNORM_TRIANGLE o lhand o snd) THEN
    ASM_SIMP_TAC[RATIONAL_CLOSED; QNORM_NEG] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `n:num`)) THEN REAL_ARITH_TAC) in
  let lemma = prove
   (`!p x y. cauchy_in (qadic_metric p) x /\ cauchy_in (qadic_metric p) y
           ==> cauchy_in (qadic_metric p) (\n. x n * y n)`,
    REPEAT GEN_TAC THEN
    ABBREV_TAC `p' = if prime p then p else 2` THEN
    SUBGOAL_THEN `qadic_metric p = qadic_metric p'` SUBST1_TAC THENL
     [EXPAND_TAC "p'" THEN REWRITE_TAC[qadic_metric] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN
      ASM_CASES_TAC `prime p` THEN ASM_REWRITE_TAC[PRIME_2];
      SUBGOAL_THEN `prime p'` MP_TAC THENL
       [ASM_MESON_TAC[PRIME_2]; POP_ASSUM_LIST(K ALL_TAC)] THEN
      SPEC_TAC(`p':num`,`p:num`)] THEN
    GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `?B. &0 < B /\
          (!n:num. qnorm p (x n) <= B) /\
          (!n:num. qnorm p (y n) <= B)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(SPEC `p:num` sublemma) THEN DISCH_THEN(fun th ->
        MP_TAC(SPEC `y:num->real` th) THEN MP_TAC(SPEC `x:num->real` th)) THEN
      ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      X_GEN_TAC `B:real` THEN STRIP_TAC THEN
      X_GEN_TAC `C:real` THEN STRIP_TAC THEN
      EXISTS_TAC `max B C:real` THEN
      ASM_REWRITE_TAC[REAL_LT_MAX; REAL_LE_MAX];
      FIRST_X_ASSUM(CONJUNCTS_THEN MP_TAC)] THEN
    ASM_SIMP_TAC[cauchy_in; QADIC_METRIC; IN; RATIONAL_CLOSED; IMP_IMP] THEN
    DISCH_THEN(CONJUNCTS_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    REWRITE_TAC[IMP_IMP; AND_FORALL_THM] THEN DISCH_TAC THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e / &3 / B`) THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 < &3`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_TAC `M:num`) (X_CHOOSE_TAC `N:num`)) THEN
    EXISTS_TAC `MAX M N` THEN MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN
    REWRITE_TAC[ARITH_RULE `MAX M N <= n <=> M <= n /\ N <= n`] THEN
    STRIP_TAC THEN SUBST1_TAC(REAL_ARITH
     `(x:num->real) m * y m - x n * y n =
      x m * (y m - y n) + y n * (x m - x n)`) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) QNORM_TRIANGLE o lhand o snd)  THEN
    ASM_SIMP_TAC[RATIONAL_CLOSED; QNORM_MUL] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] REAL_LET_TRANS) THEN
    TRANS_TAC REAL_LET_TRANS `B * e / &3 / B + B * e / &3 / B` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[QNORM_POS_LE; REAL_LT_IMP_LE];
      ASM_SIMP_TAC[REAL_DIV_LMUL; REAL_LT_IMP_NZ] THEN ASM_REAL_ARITH_TAC]) in
  let padic_multiplication_exists = prove
   (`!p. ?plus.
        continuous_map
         (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
         (\(a,b). plus a b) /\
        !x y. rational x /\ rational y
              ==> plus (padic_of_rational x) (padic_of_rational y) =
                  padic_of_rational (x * y)`,
    GEN_TAC THEN
    MP_TAC(ISPECL
     [`prod_metric (padic_metric p) (padic_metric p)`;
      `padic_metric p`;
      `\(x,y). padic_of_rational
           (rational_of_padic x * rational_of_padic y)`;
      `prational CROSS prational`]
     CAUCHY_CONTINUOUS_MAP_EXTENDS_TO_CONTINUOUS_CLOSURE_OF) THEN
    REWRITE_TAC[MTOPOLOGY_PROD_METRIC; CLOSURE_OF_CROSS] THEN
    REWRITE_TAC[GSYM padic_topology; CLOSURE_OF_PRATIONAL] THEN
    REWRITE_TAC[CROSS_UNIV; SUBTOPOLOGY_UNIV] THEN
    REWRITE_TAC[MCOMPLETE_PADIC_METRIC; SUBMETRIC_PROD_METRIC] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[cauchy_continuous_map; FORALL_PAIR_FUN_THM] THEN
      REWRITE_TAC[CAUCHY_IN_PROD_METRIC; o_DEF; ETA_AX] THEN
      REWRITE_TAC[CAUCHY_IN_SUBMETRIC; TAUT
       `(p /\ p') /\ q /\ q' ==> r <=> p ==> q ==> p' /\ q' ==> r`] THEN
      REWRITE_TAC[GSYM IMAGE_PADIC_OF_RATIONAL_RATIONAL; IN_IMAGE] THEN
      REWRITE_TAC[SKOLEM_THM; RIGHT_FORALL_IMP_THM; FORALL_AND_THM] THEN
      ONCE_REWRITE_TAC[GSYM FUN_EQ_THM] THEN
      REWRITE_TAC[LEFT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM] THEN
      ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN
      REWRITE_TAC[IMP_CONJ; FORALL_UNWIND_THM2] THEN
      X_GEN_TAC `x:num->real` THEN DISCH_TAC THEN
      ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN
      REWRITE_TAC[FORALL_UNWIND_THM2] THEN
      X_GEN_TAC `y:num->real` THEN DISCH_TAC THEN
      REWRITE_TAC[cauchy_in; MSPACE_PADIC_METRIC; IN_UNIV] THEN
      ASM_SIMP_TAC[rational_of_padic; GSYM pdist] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN]) THEN
      ASM_SIMP_TAC[PDIST_ALT; RATIONAL_CLOSED] THEN
      MP_TAC(ISPECL [`p:num`; `x:num->real`; `y:num->real`] lemma) THEN
      ASM_REWRITE_TAC[cauchy_in; QADIC_METRIC] THEN
      ASM_CASES_TAC `prime p` THEN ASM_SIMP_TAC[IN; RATIONAL_CLOSED];
      REWRITE_TAC[EXISTS_CURRY; FORALL_PAIR_THM] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `plus:padic->padic->padic` THEN
      REWRITE_TAC[IN_CROSS] THEN
      REWRITE_TAC[GSYM IMAGE_PADIC_OF_RATIONAL_RATIONAL; FORALL_IN_IMAGE_2] THEN
      SIMP_TAC[rational_of_padic] THEN SIMP_TAC[IN]]) in
  let th = new_specification ["padic_mul"]
    (REWRITE_RULE[SKOLEM_THM] padic_multiplication_exists) in
  CONJ_PAIR(REWRITE_RULE[FORALL_AND_THM] th);;

let padic_of_num = new_definition
 `padic_of_num n = padic_of_rational(&n)`;;

let padic_neg = new_definition
 `padic_neg p x = padic_mul p (padic_of_rational(-- &1)) x`;;

let padic_sub = new_definition
 `padic_sub p x y = padic_add p x (padic_neg p y)`;;

let PADIC_NEG_OF_RATIONAL = Miz3_inline.prove
 (`!p x. rational x
         ==> padic_neg p (padic_of_rational x) =
             padic_of_rational (--x)`,
  ("@binding:Examples/padics.ml:818:4:PADIC_NEG_OF_RATIONAL:0", {miz|forall p x.
    rational x
    ==> padic_neg p (padic_of_rational x) = padic_of_rational (--x) by (SIMP_TAC [padic_neg; PADIC_MUL_OF_RATIONAL; RATIONAL_CLOSED] THEN REWRITE_TAC [REAL_MUL_LNEG; REAL_MUL_LID]);
|miz}));;

let PADIC_SUB_OF_RATIONAL = Miz3_inline.prove
 (`!p x y.
         rational x /\ rational y
         ==> padic_sub p (padic_of_rational x) (padic_of_rational y) =
             padic_of_rational (x - y)`,
  ("@binding:Examples/padics.ml:825:4:PADIC_SUB_OF_RATIONAL:0", {miz|forall p x y.
    rational x /\ rational y
    ==> padic_sub p (padic_of_rational x) (padic_of_rational y) =
        padic_of_rational (x - y) by SIMP_TAC
  [padic_sub;
  PADIC_NEG_OF_RATIONAL;
  PADIC_ADD_OF_RATIONAL;
  RATIONAL_CLOSED;
  real_sub];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Continuity lemmas.                                                        *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_PADIC_ADD = Miz3_inline.prove
 (`!p top f g:A->padic.
      continuous_map (top,padic_topology p) f /\
      continuous_map (top,padic_topology p) g
      ==> continuous_map (top,padic_topology p) (\x. padic_add p (f x) (g x))`,
  ("@binding:Examples/padics.ml:837:4:CONTINUOUS_MAP_PADIC_ADD:0", {miz|!p (top:(A)topology) f g. (continuous_map (top,padic_topology p) f /\
continuous_map (top,padic_topology p) g
==> continuous_map (top,padic_topology p) (\x. padic_add p (f x) (g x)))
proof
  let p be num;
  let top be (A)topology;
  let f g be A->padic;
  assume continuous_map (top,padic_topology p) f /\
  continuous_map (top,padic_topology p) g [hyp];
  (\x. padic_add p (f x) (g x)) =
  (\(x,y). padic_add p x y) o (\a. f a,g a) [first] by REWRITE_TAC [FUN_EQ_THM; o_THM; FORALL_PAIR_THM];
  continuous_map (top,padic_topology p)
  ((\(x,y). padic_add p x y) o (\a. f a,g a)) [second]
  proof
    exists top'.
        continuous_map (top,top') (\a. f a,g a) /\
        continuous_map (top',padic_topology p) (\(x,y). padic_add p x y) [sufficient]
    proof
      take prod_topology (padic_topology p) (padic_topology p);
      continuous_map
      (top,prod_topology (padic_topology p) (padic_topology p))
      (\a. f a,g a) [sufficient2] by (REWRITE_TAC [CONTINUOUS_MAP_PAIRWISE; o_DEF] THEN ASM_REWRITE_TAC [ETA_AX]), hyp;
    qed by REWRITE_TAC [CONTINUOUS_MAP_PADIC_ADDITION], sufficient2;
  qed by MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE, sufficient;
qed by SUBGOAL_THEN
  `(\x. padic_add p (f x) (g x)) =
    (\(x,y). padic_add p x y) o (\a. (f:A->padic) a,g a)`
  SUBST1_TAC, hyp, first, second;
|miz}));;

let CONTINUOUS_MAP_PADIC_MUL = Miz3_inline.prove
 (`!p top f g:A->padic.
      continuous_map (top,padic_topology p) f /\
      continuous_map (top,padic_topology p) g
      ==> continuous_map (top,padic_topology p) (\x. padic_mul p (f x) (g x))`,
  ("@binding:Examples/padics.ml:854:4:CONTINUOUS_MAP_PADIC_MUL:0", {miz|!p (top:(A)topology) f g. (continuous_map (top,padic_topology p) f /\
continuous_map (top,padic_topology p) g
==> continuous_map (top,padic_topology p) (\x. padic_mul p (f x) (g x)))
proof
  let p be num;
  let top be (A)topology;
  let f g be A->padic;
  assume continuous_map (top,padic_topology p) f /\
  continuous_map (top,padic_topology p) g [hyp];
  (\x. padic_mul p (f x) (g x)) =
  (\(x,y). padic_mul p x y) o (\a. f a,g a) [first] by REWRITE_TAC [FUN_EQ_THM; o_THM; FORALL_PAIR_THM];
  continuous_map (top,padic_topology p)
  ((\(x,y). padic_mul p x y) o (\a. f a,g a)) [second]
  proof
    exists top'.
        continuous_map (top,top') (\a. f a,g a) /\
        continuous_map (top',padic_topology p) (\(x,y). padic_mul p x y) [sufficient]
    proof
      take prod_topology (padic_topology p) (padic_topology p);
      continuous_map
      (top,prod_topology (padic_topology p) (padic_topology p))
      (\a. f a,g a) [sufficient2] by (REWRITE_TAC [CONTINUOUS_MAP_PAIRWISE; o_DEF] THEN ASM_REWRITE_TAC [ETA_AX]), hyp;
    qed by REWRITE_TAC [CONTINUOUS_MAP_PADIC_MULTIPLICATION], sufficient2;
  qed by MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE, sufficient;
qed by SUBGOAL_THEN
  `(\x. padic_mul p (f x) (g x)) =
    (\(x,y). padic_mul p x y) o (\a. (f:A->padic) a,g a)`
  SUBST1_TAC, hyp, first, second;
|miz}));;

let CONTINUOUS_MAP_PADIC_NEG = Miz3_inline.prove
 (`!p top f:A->padic.
        continuous_map (top,padic_topology p) f
        ==> continuous_map (top,padic_topology p) (\x. padic_neg p (f x))`,
  ("@binding:Examples/padics.ml:871:4:CONTINUOUS_MAP_PADIC_NEG:0", {miz|!p (top:(A)topology) f. (continuous_map (top,padic_topology p) f
==> continuous_map (top,padic_topology p) (\x. padic_neg p (f x))) by SIMP_TAC
  [padic_neg;
  CONTINUOUS_MAP_PADIC_MUL;
  CONTINUOUS_MAP_CONST;
  TOPSPACE_PADIC_TOPOLOGY;
  IN_UNIV];
|miz}));;

let CONTINUOUS_MAP_PADIC_SUB = Miz3_inline.prove
 (`!p top f g:A->padic.
      continuous_map (top,padic_topology p) f /\
      continuous_map (top,padic_topology p) g
      ==> continuous_map (top,padic_topology p) (\x. padic_sub p (f x) (g x))`,
  ("@binding:Examples/padics.ml:878:4:CONTINUOUS_MAP_PADIC_SUB:0", {miz|!p (top:(A)topology) f g. (continuous_map (top,padic_topology p) f /\
continuous_map (top,padic_topology p) g
==> continuous_map (top,padic_topology p) (\x. padic_sub p (f x) (g x))) by SIMP_TAC [padic_sub; CONTINUOUS_MAP_PADIC_ADD; CONTINUOUS_MAP_PADIC_NEG];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Bootstrap some basic field properties by continuity.                      *)
(* ------------------------------------------------------------------------- *)

let FORALL_IN_PADIC_CLOSURE_OF = Miz3_inline.prove
 (`!p top s f g:A->padic.
        (continuous_map (top,padic_topology p) f /\
         continuous_map (top,padic_topology p) g) /\
        (!x. x IN s ==> f x = g x)
        ==> (!x. x IN top closure_of s ==> f x = g x)`,
  ("@binding:Examples/padics.ml:889:4:FORALL_IN_PADIC_CLOSURE_OF:0", {miz|!p (top:(A)topology) s f g. ((continuous_map (top,padic_topology p) f /\
 continuous_map (top,padic_topology p) g) /\
(forall x. x IN s ==> f x = g x)
==> (forall x. x IN top closure_of s ==> f x = g x))
proof
  let p be num;
  let top be (A)topology;
  let s be A->bool;
  let f g be A->padic;
  assume (continuous_map (top,padic_topology p) f /\
   continuous_map (top,padic_topology p) g) /\
  (forall x. x IN s ==> f x = g x) [hyp];
  exists top'.
      hausdorff_space top' /\
      continuous_map (top,top') f /\
      continuous_map (top,top') g /\
      (forall x. x IN s ==> f x = g x) [sufficient]
  proof
    take padic_topology p;
  qed by ASM_REWRITE_TAC [HAUSDORFF_SPACE_PADIC_TOPOLOGY], hyp;
qed by MATCH_MP_TAC FORALL_IN_CLOSURE_OF_EQ, sufficient;
|miz}));;

let SIMPLE_PADIC_ARITH_TAC =
  TRY(X_GEN_TAC `p:num`) THEN
  REWRITE_TAC[FORALL_UNPAIR_THM] THEN
  ONCE_REWRITE_TAC[SET_RULE `(!x. P x) <=> (!x. x IN UNIV ==> P x)`] THEN
  REWRITE_TAC[GSYM CROSS_UNIV] THEN
  REWRITE_TAC[GSYM CLOSURE_OF_PRATIONAL] THEN
  REWRITE_TAC[GSYM CLOSURE_OF_CROSS] THEN
  MATCH_MP_TAC FORALL_IN_PADIC_CLOSURE_OF THEN EXISTS_TAC `p:num` THEN
  CONJ_TAC THENL
   [CONJ_TAC THEN
    REPEAT((MATCH_MP_TAC CONTINUOUS_MAP_PADIC_ADD THEN CONJ_TAC) ORELSE
           (MATCH_MP_TAC CONTINUOUS_MAP_PADIC_SUB THEN CONJ_TAC) ORELSE
           (MATCH_MP_TAC CONTINUOUS_MAP_PADIC_MUL THEN CONJ_TAC) ORELSE
           (MATCH_MP_TAC CONTINUOUS_MAP_PADIC_NEG)) THEN
    REPEAT(GEN_REWRITE_TAC I
             [CONTINUOUS_MAP_OF_FST; CONTINUOUS_MAP_OF_SND] THEN
           DISJ2_TAC) THEN
    REWRITE_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND;
                CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST] THEN
    REWRITE_TAC[TOPSPACE_PADIC_TOPOLOGY; IN_UNIV];
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; GSYM CONJ_ASSOC] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    REWRITE_TAC[GSYM IMAGE_PADIC_OF_RATIONAL_RATIONAL] THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN
    REWRITE_TAC[IN; RIGHT_IMP_FORALL_THM; IMP_IMP; GSYM CONJ_ASSOC] THEN
    SIMP_TAC[padic_of_num; PADIC_ADD_OF_RATIONAL; PADIC_SUB_OF_RATIONAL;
      PADIC_NEG_OF_RATIONAL; PADIC_MUL_OF_RATIONAL; RATIONAL_CLOSED] THEN
    REPEAT GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN AP_TERM_TAC THEN
    CONV_TAC REAL_RING];;

let PADIC_ADD_SYM = Miz3_inline.prove
 (`!p x y. padic_add p x y = padic_add p y x`,
  ("@binding:Examples/padics.ml:930:4:PADIC_ADD_SYM:0", {miz|forall p x y. padic_add p x y = padic_add p y x by SIMPLE_PADIC_ARITH_TAC;
|miz}));;

let PADIC_ADD_ASSOC = Miz3_inline.prove
 (`!p x y z. padic_add p x (padic_add p y z) =
             padic_add p (padic_add p x y) z`,
  ("@binding:Examples/padics.ml:934:4:PADIC_ADD_ASSOC:0", {miz|forall p x y z.
    padic_add p x (padic_add p y z) = padic_add p (padic_add p x y) z by SIMPLE_PADIC_ARITH_TAC;
|miz}));;

let PADIC_ADD_LID = Miz3_inline.prove
 (`!p x. padic_add p (padic_of_num 0) x = x`,
  ("@binding:Examples/padics.ml:939:4:PADIC_ADD_LID:0", {miz|forall p x. padic_add p (padic_of_num 0) x = x by SIMPLE_PADIC_ARITH_TAC;
|miz}));;

let PADIC_ADD_LINV = Miz3_inline.prove
 (`!p x. padic_add p (padic_neg p x) x = padic_of_num 0`,
  ("@binding:Examples/padics.ml:943:4:PADIC_ADD_LINV:0", {miz|forall p x. padic_add p (padic_neg p x) x = padic_of_num 0 by SIMPLE_PADIC_ARITH_TAC;
|miz}));;

let PADIC_MUL_SYM = Miz3_inline.prove
 (`!p x y. padic_mul p x y = padic_mul p y x`,
  ("@binding:Examples/padics.ml:947:4:PADIC_MUL_SYM:0", {miz|forall p x y. padic_mul p x y = padic_mul p y x by SIMPLE_PADIC_ARITH_TAC;
|miz}));;

let PADIC_MUL_ASSOC = Miz3_inline.prove
 (`!p x y z. padic_mul p x (padic_mul p y z) =
             padic_mul p (padic_mul p x y) z`,
  ("@binding:Examples/padics.ml:951:4:PADIC_MUL_ASSOC:0", {miz|forall p x y z.
    padic_mul p x (padic_mul p y z) = padic_mul p (padic_mul p x y) z by SIMPLE_PADIC_ARITH_TAC;
|miz}));;

let PADIC_MUL_LID = Miz3_inline.prove
 (`!p x. padic_mul p (padic_of_num 1) x = x`,
  ("@binding:Examples/padics.ml:956:4:PADIC_MUL_LID:0", {miz|forall p x. padic_mul p (padic_of_num 1) x = x by SIMPLE_PADIC_ARITH_TAC;
|miz}));;

let PADIC_ADD_LDISTRIB = Miz3_inline.prove
 (`!p x y z. padic_mul p x (padic_add p y z) =
             padic_add p (padic_mul p x y)  (padic_mul p x z)`,
  ("@binding:Examples/padics.ml:960:4:PADIC_ADD_LDISTRIB:0", {miz|forall p x y z.
    padic_mul p x (padic_add p y z) =
    padic_add p (padic_mul p x y) (padic_mul p x z) by SIMPLE_PADIC_ARITH_TAC;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Also define the padic norm explicitly. Our connection to qnorm is a bit   *)
(* roundabout because we are using completion machinery that is specifically *)
(* about metric spaces. So we go qnorm -> qdist -> pdist -> pnorm.           *)
(* ------------------------------------------------------------------------- *)

let pnorm = new_definition
 `pnorm p x = pdist p (padic_of_num 0,x)`;;

let PDIST_PNORM = Miz3_inline.prove
 (`!p x y. pdist p (x,y) = pnorm p (padic_sub p x y)`,
  ("@binding:Examples/padics.ml:974:4:PDIST_PNORM:0", {miz|forall p x y. pdist p (x,y) = pnorm p (padic_sub p x y)
proof
  forall p x y. pdist p (x,y) = pdist p (padic_of_num 0,padic_sub p x y) [sufficient]
  proof
    let p be num;
    exists top'.
        hausdorff_space top' /\
        continuous_map
        (prod_topology (padic_topology p) (padic_topology p),top')
        (\z. pdist p z) /\
        continuous_map
        (prod_topology (padic_topology p) (padic_topology p),top')
        (\z. pdist p (padic_of_num 0,padic_sub p (FST z) (SND z))) /\
        (forall z.
             z IN prational CROSS prational
             ==> pdist p z =
                 pdist p (padic_of_num 0,padic_sub p (FST z) (SND z))) [sufficient7]
    proof
      take euclideanreal;
      (continuous_map
       (prod_topology (padic_topology p) (padic_topology p),euclideanreal)
       (\z. pdist p z) /\
       continuous_map
       (prod_topology (padic_topology p) (padic_topology p),euclideanreal)
       (\z. pdist p (padic_of_num 0,padic_sub p (FST z) (SND z)))) /\
      (forall z.
           z IN prational CROSS prational
           ==> pdist p z =
               pdist p (padic_of_num 0,padic_sub p (FST z) (SND z))) [sufficient8]
      proof
        thus continuous_map
        (prod_topology (padic_topology p) (padic_topology p),euclideanreal)
        (\z. pdist p z) /\
        continuous_map
        (prod_topology (padic_topology p) (padic_topology p),euclideanreal)
        (\z. pdist p (padic_of_num 0,padic_sub p (FST z) (SND z)))
        proof
          thus continuous_map
          (prod_topology (padic_topology p) (padic_topology p),euclideanreal)
          (\z. pdist p z)
          proof
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),
             prod_topology (mtopology (padic_metric p))
             (mtopology (padic_metric p)))
            (\z. z) [sufficient18] by REWRITE_TAC [GSYM padic_topology; CONTINUOUS_MAP_ID];
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),euclideanreal)
            (\z. mdist (padic_metric p) z) [sufficient17] by MATCH_MP_TAC CONTINUOUS_MAP_MDIST_ALT, sufficient18;
          qed by REWRITE_TAC [pdist], sufficient17;
          thus continuous_map
          (prod_topology (padic_topology p) (padic_topology p),euclideanreal)
          (\z. pdist p (padic_of_num 0,padic_sub p (FST z) (SND z)))
          proof
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
            FST /\
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
            SND [sufficient16] by REWRITE_TAC [CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND];
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
            (\x. padic_sub p (FST x) (SND x)) [sufficient15] by MATCH_MP_TAC CONTINUOUS_MAP_PADIC_SUB, sufficient16;
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
            (\x. padic_of_num 0) /\
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
            (\x. padic_sub p (FST x) (SND x)) [sufficient14] by REWRITE_TAC [CONTINUOUS_MAP_CONST; TOPSPACE_PADIC_TOPOLOGY; IN_UNIV], sufficient15;
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),
             prod_topology (padic_topology p) (padic_topology p))
            (\z. padic_of_num 0,padic_sub p (FST z) (SND z)) [sufficient13] by REWRITE_TAC [CONTINUOUS_MAP_PAIRWISE; o_DEF], sufficient14;
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),
             prod_topology (mtopology (padic_metric p))
             (mtopology (padic_metric p)))
            (\z. padic_of_num 0,padic_sub p (FST z) (SND z)) [sufficient12] by REWRITE_TAC [GSYM padic_topology; CONTINUOUS_MAP_ID], sufficient13;
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),euclideanreal)
            (\z.
                 mdist (padic_metric p)
                 (padic_of_num 0,padic_sub p (FST z) (SND z))) [sufficient11] by MATCH_MP_TAC CONTINUOUS_MAP_MDIST_ALT, sufficient12;
          qed by REWRITE_TAC [pdist], sufficient11;
        end;
        thus forall z.
            z IN prational CROSS prational
            ==> pdist p z =
                pdist p (padic_of_num 0,padic_sub p (FST z) (SND z))
        proof
          forall p1 p2.
              p1 IN rational /\ p2 IN rational
              ==> mdist (padic_metric p)
                  (padic_of_rational p1,padic_of_rational p2) =
                  mdist (padic_metric p)
                  (padic_of_num 0,
                   padic_sub p (padic_of_rational p1) (padic_of_rational p2)) [sufficient10] by (SIMP_TAC
            [IN; padic_metric; padic_of_num; RATIONAL_CLOSED; PADIC_SUB_OF_RATIONAL] THEN REWRITE_TAC [REAL_SUB_LZERO; QNORM_NEG]);
          forall p1 p2.
              p1 IN prational /\ p2 IN prational
              ==> mdist (padic_metric p) (p1,p2) =
                  mdist (padic_metric p) (padic_of_num 0,padic_sub p p1 p2) [sufficient9] by REWRITE_TAC [GSYM IMAGE_PADIC_OF_RATIONAL_RATIONAL; FORALL_IN_IMAGE_2], sufficient10;
        qed by REWRITE_TAC [FORALL_PAIR_THM; IN_CROSS; pdist], sufficient9;
      end;
    qed by REWRITE_TAC [HAUSDORFF_SPACE_EUCLIDEANREAL; CONJ_ASSOC], sufficient8;
    forall z.
        z IN
        prod_topology (padic_topology p) (padic_topology p) closure_of
        prational CROSS prational
        ==> pdist p z =
            pdist p (padic_of_num 0,padic_sub p (FST z) (SND z)) [sufficient6] by MATCH_MP_TAC FORALL_IN_CLOSURE_OF_EQ, sufficient7;
    forall z.
        z IN
        (padic_topology p closure_of prational) CROSS
        (padic_topology p closure_of prational)
        ==> pdist p z =
            pdist p (padic_of_num 0,padic_sub p (FST z) (SND z)) [sufficient5] by REWRITE_TAC [GSYM CLOSURE_OF_CROSS], sufficient6;
    forall z.
        z IN (:padic) CROSS (:padic)
        ==> pdist p z =
            pdist p (padic_of_num 0,padic_sub p (FST z) (SND z)) [sufficient4] by REWRITE_TAC [GSYM CLOSURE_OF_PRATIONAL], sufficient5;
    forall z.
        z IN (:padic#padic)
        ==> pdist p z =
            pdist p (padic_of_num 0,padic_sub p (FST z) (SND z)) [sufficient3] by REWRITE_TAC [GSYM CROSS_UNIV], sufficient4;
    forall z.
        pdist p z = pdist p (padic_of_num 0,padic_sub p (FST z) (SND z)) [sufficient2] by ONCE_REWRITE_TAC
      [SET_RULE `(!x. P x) <=> (!x. x IN UNIV ==> P x)`], sufficient3;
  qed by REWRITE_TAC [FORALL_UNPAIR_THM], sufficient2;
qed by REWRITE_TAC [pnorm], sufficient;
|miz}));;

let PNORM_0 = Miz3_inline.prove
 (`!p. pnorm p (padic_of_num 0) = &0`,
  ("@binding:Examples/padics.ml:998:4:PNORM_0:0", {miz|forall p. pnorm p (padic_of_num 0) = &0 by REWRITE_TAC [pnorm; PDIST_REFL];
|miz}));;

let PNORM_RATIONAL = Miz3_inline.prove
 (`!p x. rational x
         ==> pnorm p (padic_of_rational x) =
             qnorm (if prime p then p else 2) x`,
  ("@binding:Examples/padics.ml:1002:4:PNORM_RATIONAL:0", {miz|!p x. (rational x
==> pnorm p (padic_of_rational x) = qnorm (if prime p then p else 2) x)
proof
  forall p x.
      rational x
      ==> mdist (padic_metric p)
          (padic_of_rational (&0),padic_of_rational x) =
          qnorm (if prime p then p else 2) x [sufficient] by (SIMP_TAC [padic_metric; RATIONAL_CLOSED] THEN REWRITE_TAC [REAL_SUB_LZERO; QNORM_NEG]);
qed by REWRITE_TAC [pnorm; pdist; padic_of_num], sufficient;
|miz}));;

let PNORM_1 = Miz3_inline.prove
 (`!p. pnorm p (padic_of_num 1) = &1`,
  ("@binding:Examples/padics.ml:1010:4:PNORM_1:0", {miz|forall p. pnorm p (padic_of_num 1) = &1
proof
  forall p. qnorm (if prime p then p else 2) (&1) = &1 [sufficient] by (REWRITE_TAC [QNORM_1] THEN MESON_TAC [PRIME_2]);
qed by SIMP_TAC [PNORM_RATIONAL; padic_of_num; RATIONAL_CLOSED], sufficient;
|miz}));;

let PNORM_NEG = Miz3_inline.prove
 (`!p x. pnorm p (padic_neg p x) = pnorm p x`,
  ("@binding:Examples/padics.ml:1015:4:PNORM_NEG:0", {miz|forall p x. pnorm p (padic_neg p x) = pnorm p x
proof
  let p be num;
  let x be padic;
  forall x. padic_neg p x = padic_sub p (padic_of_num 0) x [sufficient4] by SIMPLE_PADIC_ARITH_TAC;
  padic_neg p x = padic_sub p (padic_of_num 0) x [sufficient3] by SPEC_TAC (`x:padic`, `x:padic`), sufficient4;
  pnorm p (padic_neg p x) = pnorm p (padic_sub p (padic_of_num 0) x) [sufficient2] by AP_TERM_TAC, sufficient3;
  pnorm p (padic_neg p x) = pdist p (padic_of_num 0,x) [sufficient] by REWRITE_TAC [PDIST_PNORM], sufficient2;
qed by GEN_REWRITE_TAC RAND_CONV [pnorm], sufficient;
|miz}));;

let PNORM_POS_LE = Miz3_inline.prove
 (`!p x. &0 <= pnorm p x`,
  ("@binding:Examples/padics.ml:1022:4:PNORM_POS_LE:0", {miz|forall p x. &0 <= pnorm p x by REWRITE_TAC [pnorm; PDIST_POS_LE];
|miz}));;

let PNORM_0 = Miz3_inline.prove
 (`!p x. pnorm p (padic_of_num 0) = &0`,
  ("@binding:Examples/padics.ml:1026:4:PNORM_0:0", {miz|!p (x:?467377). (pnorm p (padic_of_num 0) = &0) by REWRITE_TAC [pnorm; PDIST_REFL];
|miz}));;

let PNORM_EQ_0 = Miz3_inline.prove
 (`!p x. pnorm p x = &0 <=> x = padic_of_num 0`,
  ("@binding:Examples/padics.ml:1030:4:PNORM_EQ_0:0", {miz|forall p x. pnorm p x = &0 <=> x = padic_of_num 0 by (REWRITE_TAC [pnorm; PDIST_EQ_0] THEN MESON_TAC []);
|miz}));;

let PNORM_POS_LT = Miz3_inline.prove
 (`!p x. &0 < pnorm p x <=> ~(x = padic_of_num 0)`,
  ("@binding:Examples/padics.ml:1034:4:PNORM_POS_LT:0", {miz|forall p x. &0 < pnorm p x <=> ~(x = padic_of_num 0) by REWRITE_TAC [REAL_ARITH `&0 < x <=> &0 <= x /\ ~(x = &0)`; PNORM_POS_LE; PNORM_EQ_0];
|miz}));;

let PNORM_ULTRA = Miz3_inline.prove
 (`!p x y. pnorm p (padic_add p x y) <= max (pnorm p x) (pnorm p y)`,
  ("@binding:Examples/padics.ml:1039:4:PNORM_ULTRA:0", {miz|forall p x y. pnorm p (padic_add p x y) <= max (pnorm p x) (pnorm p y)
proof
  let p be num;
  let x y be padic;
  pnorm p (padic_add p x y) <= pnorm p (padic_sub p x (padic_neg p y)) /\
  pnorm p (padic_sub p x (padic_neg p y)) <= max (pnorm p x) (pnorm p y) [sufficient]
  proof
    thus pnorm p (padic_add p x y) <= pnorm p (padic_sub p x (padic_neg p y))
    proof
      forall x y. padic_add p x y = padic_sub p x (padic_neg p y) [sufficient8] by SIMPLE_PADIC_ARITH_TAC;
      padic_add p x y = padic_sub p x (padic_neg p y) [sufficient7] by MAP_EVERY (fun t -> SPEC_TAC (t, t))
        [`y:padic`; `x:padic`], sufficient8;
      pnorm p (padic_add p x y) = pnorm p (padic_sub p x (padic_neg p y)) [sufficient6] by AP_TERM_TAC, sufficient7;
    qed by MATCH_MP_TAC REAL_EQ_IMP_LE, sufficient6;
    thus pnorm p (padic_sub p x (padic_neg p y)) <= max (pnorm p x) (pnorm p y)
    proof
      pdist p (x,padic_neg p y) <=
      max (pdist p (x,padic_of_num 0))
      (pdist p (padic_of_num 0,padic_neg p y))
      ==> pdist p (x,padic_neg p y) <=
          max (pdist p (padic_of_num 0,x))
          (pdist p (padic_of_num 0,padic_neg p y)) [sufficient5] by REWRITE_TAC [PDIST_SYM];
      pdist p (x,padic_neg p y) <=
      max (pdist p (padic_of_num 0,x))
      (pdist p (padic_of_num 0,padic_neg p y)) [sufficient4] by MP_TAC
        (ISPECL
           [`p:num`;
           `x:padic`;
           `padic_of_num 0`;
           `padic_neg p y`] PDIST_ULTRA), sufficient5;
      pdist p (x,padic_neg p y) <= max (pnorm p x) (pnorm p (padic_neg p y)) [sufficient3] by REWRITE_TAC [pnorm], sufficient4;
      pdist p (x,padic_neg p y) <= max (pnorm p x) (pnorm p y) [sufficient2] by GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM PNORM_NEG], sufficient3;
    qed by REWRITE_TAC [GSYM PDIST_PNORM], sufficient2;
  end;
qed by TRANS_TAC REAL_LE_TRANS
  `pnorm p (padic_sub p x (padic_neg p y))`, sufficient;
|miz}));;

let PNORM_TRIANGLE = Miz3_inline.prove
 (`!p x y. pnorm p (padic_add p x y) <= pnorm p x + pnorm p y`,
  ("@binding:Examples/padics.ml:1054:4:PNORM_TRIANGLE:0", {miz|forall p x y. pnorm p (padic_add p x y) <= pnorm p x + pnorm p y
proof
  let p be num;
  let x y be padic;
  pnorm p (padic_add p x y) <= max (pnorm p x) (pnorm p y) /\
  &0 <= pnorm p x /\
  &0 <= pnorm p y [sufficient] by REWRITE_TAC [PNORM_ULTRA; PNORM_POS_LE];
qed by MATCH_MP_TAC
  (REAL_ARITH
     `x <= max y z /\ &0 <= y /\ &0 <= z ==> x <= y + z`), sufficient;
|miz}));;

let PNORM_MUL = Miz3_inline.prove
 (`!p x y. pnorm p (padic_mul p x y) = pnorm p x * pnorm p y`,
  ("@binding:Examples/padics.ml:1060:4:PNORM_MUL:0", {miz|forall p x y. pnorm p (padic_mul p x y) = pnorm p x * pnorm p y
proof
  forall p x y.
      pdist p (padic_of_num 0,padic_mul p x y) =
      pdist p (padic_of_num 0,x) * pdist p (padic_of_num 0,y) [sufficient]
  proof
    let p be num;
    exists top'.
        hausdorff_space top' /\
        continuous_map
        (prod_topology (padic_topology p) (padic_topology p),top')
        (\z. pdist p (padic_of_num 0,padic_mul p (FST z) (SND z))) /\
        continuous_map
        (prod_topology (padic_topology p) (padic_topology p),top')
        (\z.
             pdist p (padic_of_num 0,FST z) *
             pdist p (padic_of_num 0,SND z)) /\
        (forall z.
             z IN prational CROSS prational
             ==> pdist p (padic_of_num 0,padic_mul p (FST z) (SND z)) =
                 pdist p (padic_of_num 0,FST z) *
                 pdist p (padic_of_num 0,SND z)) [sufficient7]
    proof
      take euclideanreal;
      (continuous_map
       (prod_topology (padic_topology p) (padic_topology p),euclideanreal)
       (\z. pdist p (padic_of_num 0,padic_mul p (FST z) (SND z))) /\
       continuous_map
       (prod_topology (padic_topology p) (padic_topology p),euclideanreal)
       (\z. pdist p (padic_of_num 0,FST z) * pdist p (padic_of_num 0,SND z))) /\
      (forall z.
           z IN prational CROSS prational
           ==> pdist p (padic_of_num 0,padic_mul p (FST z) (SND z)) =
               pdist p (padic_of_num 0,FST z) *
               pdist p (padic_of_num 0,SND z)) [sufficient8]
      proof
        thus continuous_map
        (prod_topology (padic_topology p) (padic_topology p),euclideanreal)
        (\z. pdist p (padic_of_num 0,padic_mul p (FST z) (SND z))) /\
        continuous_map
        (prod_topology (padic_topology p) (padic_topology p),euclideanreal)
        (\z. pdist p (padic_of_num 0,FST z) * pdist p (padic_of_num 0,SND z))
        proof
          thus continuous_map
          (prod_topology (padic_topology p) (padic_topology p),euclideanreal)
          (\z. pdist p (padic_of_num 0,padic_mul p (FST z) (SND z)))
          proof
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
            (\x. padic_mul p (FST x) (SND x)) [sufficient25] by (TRY (MATCH_MP_TAC CONTINUOUS_MAP_PADIC_MUL) THEN REWRITE_TAC [CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND; ETA_AX]);
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
            (\x. padic_of_num 0) /\
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
            (\x. padic_mul p (FST x) (SND x)) [sufficient24] by REWRITE_TAC [CONTINUOUS_MAP_CONST; TOPSPACE_PADIC_TOPOLOGY; IN_UNIV], sufficient25;
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),
             mtopology (padic_metric p))
            (\x. padic_of_num 0) /\
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),
             mtopology (padic_metric p))
            (\x. padic_mul p (FST x) (SND x)) [sufficient23] by REWRITE_TAC [GSYM padic_topology; CONTINUOUS_MAP_ID], sufficient24;
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),
             prod_topology (mtopology (padic_metric p))
             (mtopology (padic_metric p)))
            (\z. padic_of_num 0,padic_mul p (FST z) (SND z)) [sufficient22] by REWRITE_TAC [CONTINUOUS_MAP_PAIRWISE; o_DEF], sufficient23;
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),euclideanreal)
            (\z.
                 mdist (padic_metric p)
                 (padic_of_num 0,padic_mul p (FST z) (SND z))) [sufficient21] by MATCH_MP_TAC CONTINUOUS_MAP_MDIST_ALT, sufficient22;
          qed by REWRITE_TAC [pdist], sufficient21;
          thus continuous_map
          (prod_topology (padic_topology p) (padic_topology p),euclideanreal)
          (\z. pdist p (padic_of_num 0,FST z) * pdist p (padic_of_num 0,SND z))
          proof
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),euclideanreal)
            (\z. mdist (padic_metric p) (padic_of_num 0,FST z)) [first]
            proof
              continuous_map
              (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
              (\x. FST x) [sufficient16] by REWRITE_TAC [CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND; ETA_AX];
              continuous_map
              (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
              (\x. padic_of_num 0) /\
              continuous_map
              (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
              (\x. FST x) [sufficient15] by REWRITE_TAC [CONTINUOUS_MAP_CONST; TOPSPACE_PADIC_TOPOLOGY; IN_UNIV], sufficient16;
              continuous_map
              (prod_topology (padic_topology p) (padic_topology p),
               mtopology (padic_metric p))
              (\x. padic_of_num 0) /\
              continuous_map
              (prod_topology (padic_topology p) (padic_topology p),
               mtopology (padic_metric p))
              (\x. FST x) [sufficient14] by REWRITE_TAC [GSYM padic_topology; CONTINUOUS_MAP_ID], sufficient15;
              continuous_map
              (prod_topology (padic_topology p) (padic_topology p),
               prod_topology (mtopology (padic_metric p))
               (mtopology (padic_metric p)))
              (\z. padic_of_num 0,FST z) [sufficient13] by REWRITE_TAC [CONTINUOUS_MAP_PAIRWISE; o_DEF], sufficient14;
            qed by MATCH_MP_TAC CONTINUOUS_MAP_MDIST_ALT, sufficient13;
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),euclideanreal)
            (\z. mdist (padic_metric p) (padic_of_num 0,SND z)) [second]
            proof
              continuous_map
              (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
              (\x. SND x) [sufficient20] by REWRITE_TAC [CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND; ETA_AX];
              continuous_map
              (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
              (\x. padic_of_num 0) /\
              continuous_map
              (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
              (\x. SND x) [sufficient19] by REWRITE_TAC [CONTINUOUS_MAP_CONST; TOPSPACE_PADIC_TOPOLOGY; IN_UNIV], sufficient20;
              continuous_map
              (prod_topology (padic_topology p) (padic_topology p),
               mtopology (padic_metric p))
              (\x. padic_of_num 0) /\
              continuous_map
              (prod_topology (padic_topology p) (padic_topology p),
               mtopology (padic_metric p))
              (\x. SND x) [sufficient18] by REWRITE_TAC [GSYM padic_topology; CONTINUOUS_MAP_ID], sufficient19;
              continuous_map
              (prod_topology (padic_topology p) (padic_topology p),
               prod_topology (mtopology (padic_metric p))
               (mtopology (padic_metric p)))
              (\z. padic_of_num 0,SND z) [sufficient17] by REWRITE_TAC [CONTINUOUS_MAP_PAIRWISE; o_DEF], sufficient18;
            qed by MATCH_MP_TAC CONTINUOUS_MAP_MDIST_ALT, sufficient17;
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),euclideanreal)
            (\z.
                 mdist (padic_metric p) (padic_of_num 0,FST z) *
                 mdist (padic_metric p) (padic_of_num 0,SND z)) [sufficient12] by TRY (then_ (MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL) CONJ_TAC), first, second;
          qed by REWRITE_TAC [pdist], sufficient12;
        end;
        thus forall z.
            z IN prational CROSS prational
            ==> pdist p (padic_of_num 0,padic_mul p (FST z) (SND z)) =
                pdist p (padic_of_num 0,FST z) * pdist p (padic_of_num 0,SND z)
        proof
          forall p1 p2.
              rational p1 /\ rational p2
              ==> qnorm (if prime p then p else 2) (&0 - p1 * p2) =
                  qnorm (if prime p then p else 2) (&0 - p1) *
                  qnorm (if prime p then p else 2) (&0 - p2) [sufficient11] by (REWRITE_TAC [REAL_SUB_LZERO; QNORM_NEG] THEN SIMP_TAC [QNORM_MUL]);
          forall p1 p2.
              p1 IN rational /\ p2 IN rational
              ==> mdist (padic_metric p)
                  (padic_of_num 0,
                   padic_mul p (padic_of_rational p1) (padic_of_rational p2)) =
                  mdist (padic_metric p) (padic_of_num 0,padic_of_rational p1) *
                  mdist (padic_metric p) (padic_of_num 0,padic_of_rational p2) [sufficient10] by SIMP_TAC
            [IN; padic_metric; padic_of_num; RATIONAL_CLOSED; PADIC_MUL_OF_RATIONAL], sufficient11;
          forall p1 p2.
              p1 IN prational /\ p2 IN prational
              ==> mdist (padic_metric p) (padic_of_num 0,padic_mul p p1 p2) =
                  mdist (padic_metric p) (padic_of_num 0,p1) *
                  mdist (padic_metric p) (padic_of_num 0,p2) [sufficient9] by REWRITE_TAC [GSYM IMAGE_PADIC_OF_RATIONAL_RATIONAL; FORALL_IN_IMAGE_2], sufficient10;
        qed by REWRITE_TAC [FORALL_PAIR_THM; IN_CROSS; pdist], sufficient9;
      end;
    qed by REWRITE_TAC [HAUSDORFF_SPACE_EUCLIDEANREAL; CONJ_ASSOC], sufficient8;
    forall z.
        z IN
        prod_topology (padic_topology p) (padic_topology p) closure_of
        prational CROSS prational
        ==> pdist p (padic_of_num 0,padic_mul p (FST z) (SND z)) =
            pdist p (padic_of_num 0,FST z) * pdist p (padic_of_num 0,SND z) [sufficient6] by MATCH_MP_TAC FORALL_IN_CLOSURE_OF_EQ, sufficient7;
    forall z.
        z IN
        (padic_topology p closure_of prational) CROSS
        (padic_topology p closure_of prational)
        ==> pdist p (padic_of_num 0,padic_mul p (FST z) (SND z)) =
            pdist p (padic_of_num 0,FST z) * pdist p (padic_of_num 0,SND z) [sufficient5] by REWRITE_TAC [GSYM CLOSURE_OF_CROSS], sufficient6;
    forall z.
        z IN (:padic) CROSS (:padic)
        ==> pdist p (padic_of_num 0,padic_mul p (FST z) (SND z)) =
            pdist p (padic_of_num 0,FST z) * pdist p (padic_of_num 0,SND z) [sufficient4] by REWRITE_TAC [GSYM CLOSURE_OF_PRATIONAL], sufficient5;
    forall z.
        z IN (:padic#padic)
        ==> pdist p (padic_of_num 0,padic_mul p (FST z) (SND z)) =
            pdist p (padic_of_num 0,FST z) * pdist p (padic_of_num 0,SND z) [sufficient3] by REWRITE_TAC [GSYM CROSS_UNIV], sufficient4;
    forall z.
        pdist p (padic_of_num 0,padic_mul p (FST z) (SND z)) =
        pdist p (padic_of_num 0,FST z) * pdist p (padic_of_num 0,SND z) [sufficient2] by ONCE_REWRITE_TAC
      [SET_RULE `(!x. P x) <=> (!x. x IN UNIV ==> P x)`], sufficient3;
  qed by REWRITE_TAC [FORALL_UNPAIR_THM], sufficient2;
qed by REWRITE_TAC [pnorm], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Deduce the existence of multiplicative inverses.                          *)
(* ------------------------------------------------------------------------- *)

let PADIC_ENTIRE = Miz3_inline.prove
 (`!p x y. padic_mul p x y = padic_of_num 0 <=>
          x = padic_of_num 0 \/ y = padic_of_num 0`,
  ("@binding:Examples/padics.ml:1090:4:PADIC_ENTIRE:0", {miz|forall p x y.
    padic_mul p x y = padic_of_num 0 <=>
    x = padic_of_num 0 \/ y = padic_of_num 0 by REWRITE_TAC [GSYM PNORM_EQ_0; PNORM_MUL; REAL_ENTIRE];
|miz}));;

let padic_inv = new_definition
 `padic_inv p x = if x = padic_of_num 0 then padic_of_num 0
                  else @y. padic_mul p x y = padic_of_num 1`;;

let PADIC_INV_0 = Miz3_inline.prove
 (`!p. padic_inv p (padic_of_num 0) = padic_of_num 0`,
  ("@binding:Examples/padics.ml:1099:4:PADIC_INV_0:0", {miz|forall p. padic_inv p (padic_of_num 0) = padic_of_num 0 by REWRITE_TAC [padic_inv];
|miz}));;

let PADIC_MUL_RINV = Miz3_inline.prove
 (`!p x. ~(x = padic_of_num 0)
         ==> padic_mul p x (padic_inv p x) = padic_of_num 1`,
  ("@binding:Examples/padics.ml:1103:4:PADIC_MUL_RINV:0", {miz|forall p x.
    ~(x = padic_of_num 0)
    ==> padic_mul p x (padic_inv p x) = padic_of_num 1
proof
  let p be num;
  let x be padic;
  assume ~(x = padic_of_num 0) [hyp];
  now [sufficient14]
    let q be num->real;
    assume forall n. rational (q n) [hyp2];
    assume limit (padic_topology p) (\n. padic_of_rational (q n)) x sequentially [hyp3];
    thus exists y. padic_mul p x y = padic_of_num 1
    proof
      set e = pnorm p x / &2 [definition];
      pnorm p x / &2 = e [fold] by SYM, definition;
      &0 < e [fact]
      proof
        &0 < pnorm p x / &2 [sufficient66] by (REWRITE_TAC [REAL_HALF; PNORM_POS_LT] THEN ASM_REWRITE_TAC []), hyp, hyp2, hyp3, fold;
      qed by EXPAND_TAC "e", hyp, hyp2, hyp3, fold, sufficient66;
      eventually (\n. ~(q n = &0) /\ e <= pnorm p (padic_of_rational (q n)))
      sequentially [fact2]
      proof
        now [sufficient60]
          let n be num;
          thus (\x'.
               padic_of_rational (q x') IN mspace (padic_metric p) /\
               mdist (padic_metric p) (padic_of_rational (q x'),x) < e / &2)
          n
          ==> (\n. ~(q n = &0) /\ e <= pnorm p (padic_of_rational (q n))) n
          proof
            mdist (padic_metric p) (padic_of_num 0,x) / &2 = e /\
            padic_of_num 0 IN mspace (padic_metric p) /\
            x IN mspace (padic_metric p) [sufficient65] by (REWRITE_TAC [MSPACE_PADIC_METRIC; IN_UNIV; GSYM pdist; GSYM pnorm] THEN ASM_REWRITE_TAC []), hyp, hyp2, hyp3, fold, fact;
            padic_of_rational (q n) IN mspace (padic_metric p) /\
            mdist (padic_metric p) (padic_of_rational (q n),x) < e / &2
            ==> e <=
                mdist (padic_metric p) (padic_of_num 0,padic_of_rational (q n)) [sufficient64] by MATCH_MP_TAC
              (METRIC_ARITH
                 `mdist m (z:padic,x) / &2 = e /\ z IN mspace m /\ x IN mspace m
                  ==> q IN mspace m /\ mdist m (q,x) < e / &2
                      ==> e <= mdist m (z,q)`), sufficient65;
            (q n = &0 ==> ~(e <= &0)) /\
            (padic_of_rational (q n) IN mspace (padic_metric p) /\
             mdist (padic_metric p) (padic_of_rational (q n),x) < e / &2
             ==> e <= pnorm p (padic_of_rational (q n))) [sufficient63] by ASM_REWRITE_TAC [REAL_NOT_LE; pnorm; pdist], hyp, hyp2, hyp3, fold, fact, sufficient64;
            (q n = &0 ==> ~(e <= pnorm p (padic_of_rational (q n)))) /\
            (padic_of_rational (q n) IN mspace (padic_metric p) /\
             mdist (padic_metric p) (padic_of_rational (q n),x) < e / &2
             ==> e <= pnorm p (padic_of_rational (q n))) [sufficient62] by SIMP_TAC [GSYM padic_of_num; PNORM_0], hyp, hyp2, hyp3, fold, fact, sufficient63;
            padic_of_rational (q n) IN mspace (padic_metric p) /\
            mdist (padic_metric p) (padic_of_rational (q n),x) < e / &2
            ==> ~(q n = &0) /\ e <= pnorm p (padic_of_rational (q n)) [sufficient61] by MATCH_MP_TAC
              (TAUT `(q ==> ~r) /\ (p ==> r) ==> p ==> ~q /\ r`), sufficient62;
          qed by REWRITE_TAC [], sufficient61;
        end;
        forall x'.
            (\x'.
                 padic_of_rational (q x') IN mspace (padic_metric p) /\
                 mdist (padic_metric p) (padic_of_rational (q x'),x) < e / &2)
            x'
            ==> (\n. ~(q n = &0) /\ e <= pnorm p (padic_of_rational (q n))) x' [sufficient59] by X_GEN_TAC `n:num`, hyp, hyp2, hyp3, fold, fact, sufficient60;
        eventually
        (\x'.
             padic_of_rational (q x') IN mspace (padic_metric p) /\
             mdist (padic_metric p) (padic_of_rational (q x'),x) < e / &2)
        sequentially
        ==> eventually
            (\n. ~(q n = &0) /\ e <= pnorm p (padic_of_rational (q n)))
            sequentially [sufficient58] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] EVENTUALLY_MONO), sufficient59;
        (&0 < e / &2
         ==> eventually
             (\x'.
                  (\n. padic_of_rational (q n)) x' IN mspace (padic_metric p) /\
                  mdist (padic_metric p) ((\n. padic_of_rational (q n)) x',x) <
                  e / &2)
             sequentially)
        ==> eventually
            (\n. ~(q n = &0) /\ e <= pnorm p (padic_of_rational (q n)))
            sequentially [sufficient57] by ASM_REWRITE_TAC [REAL_HALF], hyp, hyp2, hyp3, fold, fact, sufficient58;
        x IN mspace (padic_metric p) /\
        (forall e.
             &0 < e
             ==> eventually
                 (\x'.
                      (\n. padic_of_rational (q n)) x' IN
                      mspace (padic_metric p) /\
                      mdist (padic_metric p)
                      ((\n. padic_of_rational (q n)) x',x) <
                      e)
                 sequentially)
        ==> eventually
            (\n. ~(q n = &0) /\ e <= pnorm p (padic_of_rational (q n)))
            sequentially [sufficient56] by DISCH_THEN ((o) ((o) MP_TAC (SPEC `e / &2`)) CONJUNCT2), hyp, hyp2, hyp3, fold, fact, sufficient57;
      qed by FIRST_ASSUM
        ((o) ((o) MP_TAC (GEN_REWRITE_RULE I [LIMIT_METRIC]))
           (REWRITE_RULE [padic_topology])), hyp, hyp2, hyp3, fold, fact, sufficient56;
      cauchy_in (padic_metric p) (padic_of_rational o inv o q) [first]
      proof
        now [sufficient19]
          let d be real;
          thus &0 < d
          ==> (exists N.
                   forall n n'.
                       N <= n /\ N <= n'
                       ==> mdist (padic_metric p)
                           ((padic_of_rational o inv o q) n,
                            (padic_of_rational o inv o q) n') <
                           d)
          proof
            assume &0 < d [hyp4];
            (exists N.
                 forall n n'.
                     N <= n /\ N <= n'
                     ==> mdist (padic_metric p)
                         (padic_of_rational (q n),padic_of_rational (q n')) <
                         d * e pow 2)
            ==> (exists N.
                     forall n n'.
                         N <= n /\ N <= n'
                         ==> mdist (padic_metric p)
                             ((padic_of_rational o inv o q) n,
                              (padic_of_rational o inv o q) n') <
                             d) [sufficient23]
            proof
              assume exists N.
                  forall n n'.
                      N <= n /\ N <= n'
                      ==> mdist (padic_metric p)
                          (padic_of_rational (q n),padic_of_rational (q n')) <
                          d * e pow 2 [given2];
              consider N such that forall n n'.
                  N <= n /\ N <= n'
                  ==> mdist (padic_metric p)
                      (padic_of_rational (q n),padic_of_rational (q n')) <
                      d * e pow 2 [given_fact] by MESON_TAC, given2;
              now [sufficient26]
                let M be num;
                thus (forall n.
                     M <= n ==> ~(q n = &0) /\ e <= pnorm p (padic_of_rational (q n)))
                ==> (exists N.
                         forall n n'.
                             N <= n /\ N <= n'
                             ==> mdist (padic_metric p)
                                 ((padic_of_rational o inv o q) n,
                                  (padic_of_rational o inv o q) n') <
                                 d)
                proof
                  assume forall n.
                      M <= n ==> ~(q n = &0) /\ e <= pnorm p (padic_of_rational (q n)) [hyp5];
                  take MAX M N;
                  now [sufficient27]
                    let m n be num;
                    thus MAX M N <= m /\ MAX M N <= n
                    ==> mdist (padic_metric p)
                        ((padic_of_rational o inv o q) m,(padic_of_rational o inv o q) n) <
                        d
                    proof
                      (M <= m /\ N <= m) /\ M <= n /\ N <= n
                      ==> mdist (padic_metric p)
                          ((padic_of_rational o inv o q) m,(padic_of_rational o inv o q) n) <
                          d [sufficient28]
                      proof
                        assume (M <= m /\ N <= m) /\ M <= n /\ N <= n [hyp6];
                        forall x. e <= x ==> &0 < x [first2] by ASM_REAL_ARITH_TAC, hyp, hyp2, hyp3, fold, fact, hyp4, given_fact, hyp5, hyp6;
                        (forall x. e <= x ==> &0 < x)
                        ==> qnorm (if prime p then p else 2) (--(q m - q n)) /
                            pnorm p (padic_of_rational (q m)) /
                            pnorm p (padic_of_rational (q n)) <
                            d [second]
                        proof
                          N <= m /\ N <= n
                          ==> mdist (padic_metric p)
                              (padic_of_rational (q m),padic_of_rational (q n)) <
                              d * e pow 2 [fact3] by SPECL [`m:num`; `n:num`], given_fact;
                          d * e pow 2 <=
                          (d * pnorm p (padic_of_rational (q n))) *
                          pnorm p (padic_of_rational (q m)) [sufficient44] by ASM_SIMP_TAC [GSYM REAL_MUL_ASSOC; REAL_POW_2; REAL_LE_LMUL_EQ; REAL_LE_MUL2; REAL_LT_IMP_LE], hyp, hyp2, hyp3, fold, fact, hyp4, hyp5, hyp6;
                          pnorm p (padic_of_rational (q m - q n)) < d * e pow 2
                          ==> pnorm p (padic_of_rational (q m - q n)) <
                              (d * pnorm p (padic_of_rational (q n))) *
                              pnorm p (padic_of_rational (q m)) [sufficient43] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] REAL_LTE_TRANS), sufficient44;
                          pnorm p
                          (padic_sub p (padic_of_rational (q m)) (padic_of_rational (q n))) <
                          d * e pow 2
                          ==> pnorm p (padic_of_rational (q m - q n)) <
                              (d * pnorm p (padic_of_rational (q n))) *
                              pnorm p (padic_of_rational (q m)) [sufficient42] by ASM_SIMP_TAC [PADIC_SUB_OF_RATIONAL], hyp, hyp2, hyp3, fold, fact, hyp4, hyp5, hyp6, sufficient43;
                          (N <= m /\ N <= n
                           ==> mdist (padic_metric p)
                               (padic_of_rational (q m),padic_of_rational (q n)) <
                               d * e pow 2)
                          ==> pnorm p (padic_of_rational (q m - q n)) <
                              (d * pnorm p (padic_of_rational (q n))) *
                              pnorm p (padic_of_rational (q m)) [sufficient41] by ASM_REWRITE_TAC [GSYM pdist; PDIST_PNORM], hyp, hyp2, hyp3, fold, fact, hyp4, hyp5, hyp6, sufficient42;
                          pnorm p (padic_of_rational (q m - q n)) <
                          (d * pnorm p (padic_of_rational (q n))) *
                          pnorm p (padic_of_rational (q m)) [sufficient40] by MATCH_MP_TAC, sufficient41, fact3;
                          qnorm (if prime p then p else 2) (--(q m - q n)) <
                          (d * pnorm p (padic_of_rational (q n))) *
                          pnorm p (padic_of_rational (q m)) [sufficient39] by ASM_SIMP_TAC
                            [GSYM PNORM_RATIONAL;
                            PNORM_NEG;
                            RATIONAL_CLOSED;
                            GSYM PADIC_NEG_OF_RATIONAL], hyp, hyp2, hyp3, fold, fact, hyp4, given_fact, hyp5, hyp6, sufficient40;
                          (forall x. e <= x ==> &0 < x)
                          ==> qnorm (if prime p then p else 2) (--(q m - q n)) <
                              (d * pnorm p (padic_of_rational (q n))) *
                              pnorm p (padic_of_rational (q m)) [sufficient38] by DISCH_THEN (K ALL_TAC), hyp, hyp2, hyp3, fold, fact, hyp4, given_fact, hyp5, hyp6, sufficient39;
                        qed by ASM_SIMP_TAC [REAL_LT_LDIV_EQ], hyp, hyp2, hyp3, fold, fact, hyp4, given_fact, hyp5, hyp6, sufficient38;
                        qnorm (if prime p then p else 2) (--(q m - q n)) /
                        pnorm p (padic_of_rational (q m)) /
                        pnorm p (padic_of_rational (q n)) <
                        d [sufficient37] by SUBGOAL_THEN `!x. e <= x ==> &0 < x` MP_TAC, hyp, hyp2, hyp3, fold, fact, hyp4, given_fact, hyp5, hyp6, first2, second;
                        (qnorm (if prime p then p else 2) (--(q m - q n)) *
                         inv (pnorm p (padic_of_rational (q m)))) *
                        inv (pnorm p (padic_of_rational (q n))) <
                        d [sufficient36] by REWRITE_TAC [GSYM real_div], sufficient37;
                        qnorm (if prime p then p else 2) (--(q m - q n)) *
                        inv (pnorm p (padic_of_rational (q m))) *
                        inv (pnorm p (padic_of_rational (q n))) <
                        d [sufficient35] by REWRITE_TAC [REAL_MUL_ASSOC], sufficient36;
                        qnorm (if prime p then p else 2) (--(q m - q n)) *
                        inv (qnorm (if prime p then p else 2) (q m)) *
                        inv (qnorm (if prime p then p else 2) (q n)) <
                        d [sufficient34] by ASM_SIMP_TAC [GSYM PNORM_RATIONAL], hyp, hyp2, hyp3, fold, fact, hyp4, given_fact, hyp5, hyp6, sufficient35;
                        pnorm p (padic_of_rational (--(q m - q n))) *
                        pnorm p (padic_of_rational (inv (q m))) *
                        pnorm p (padic_of_rational (inv (q n))) <
                        d [sufficient33] by ASM_SIMP_TAC [PNORM_RATIONAL; RATIONAL_CLOSED; QNORM_INV], hyp, hyp2, hyp3, fold, fact, hyp4, given_fact, hyp5, hyp6, sufficient34;
                        pnorm p
                        (padic_mul p (padic_of_rational (--(q m - q n)))
                        (padic_mul p (padic_of_rational (inv (q m)))
                        (padic_of_rational (inv (q n))))) <
                        d [sufficient32] by REWRITE_TAC [PNORM_MUL], sufficient33;
                        pnorm p (padic_of_rational (--(q m - q n) * inv (q m) * inv (q n))) < d [sufficient31] by ASM_SIMP_TAC [GSYM PADIC_MUL_OF_RATIONAL; RATIONAL_CLOSED], hyp, hyp2, hyp3, fold, fact, hyp4, given_fact, hyp5, hyp6, sufficient32;
                        pnorm p (padic_of_rational (inv (q m) - inv (q n))) < d [sufficient30] by ASM_SIMP_TAC
                          [REAL_FIELD
                             `~(x = &0) /\ ~(y = &0)
                              ==> inv x - inv y = --(x - y) * inv(x) * inv(y)`], hyp, hyp2, hyp3, fold, fact, hyp4, given_fact, hyp5, hyp6, sufficient31;
                        pnorm p
                        (padic_sub p (padic_of_rational (inv (q m)))
                        (padic_of_rational (inv (q n)))) <
                        d [sufficient29] by ASM_SIMP_TAC [PADIC_SUB_OF_RATIONAL; RATIONAL_CLOSED], hyp, hyp2, hyp3, fold, fact, hyp4, given_fact, hyp5, hyp6, sufficient30;
                      qed by REWRITE_TAC [o_THM; GSYM pdist; PDIST_PNORM], sufficient29;
                    qed by REWRITE_TAC [ARITH_RULE `MAX M N <= n <=> M <= n /\ N <= n`], sufficient28;
                  end;
                qed by MAP_EVERY X_GEN_TAC [`m:num`; `n:num`], hyp, hyp2, hyp3, fold, fact, hyp4, given_fact, hyp5, sufficient27;
              end;
              forall N.
                  (forall n.
                       N <= n
                       ==> ~(q n = &0) /\ e <= pnorm p (padic_of_rational (q n)))
                  ==> (exists N.
                           forall n n'.
                               N <= n /\ N <= n'
                               ==> mdist (padic_metric p)
                                   ((padic_of_rational o inv o q) n,
                                    (padic_of_rational o inv o q) n') <
                                   d) [sufficient25] by X_GEN_TAC `M:num`, hyp, hyp2, hyp3, fold, fact, hyp4, given_fact, sufficient26;
              (exists N.
                   forall n.
                       N <= n
                       ==> (\n.
                                ~(q n = &0) /\ e <= pnorm p (padic_of_rational (q n)))
                           n)
              ==> (exists N.
                       forall n n'.
                           N <= n /\ N <= n'
                           ==> mdist (padic_metric p)
                               ((padic_of_rational o inv o q) n,
                                (padic_of_rational o inv o q) n') <
                               d) [sufficient24] by REWRITE_TAC [LEFT_IMP_EXISTS_THM], sufficient25;
            qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [EVENTUALLY_SEQUENTIALLY])), hyp, hyp2, hyp3, fold, fact, fact2, hyp4, given_fact, sufficient24;
            (&0 < d * e pow 2
             ==> (exists N.
                      forall n n'.
                          N <= n /\ N <= n'
                          ==> mdist (padic_metric p)
                              (padic_of_rational (q n),padic_of_rational (q n')) <
                              d * e pow 2))
            ==> (exists N.
                     forall n n'.
                         N <= n /\ N <= n'
                         ==> mdist (padic_metric p)
                             ((padic_of_rational o inv o q) n,
                              (padic_of_rational o inv o q) n') <
                             d) [sufficient22] by ASM_SIMP_TAC [REAL_LT_MUL; REAL_POW_LT], hyp, hyp2, hyp3, fold, fact, fact2, hyp4, sufficient23;
            (forall e.
                 &0 < e
                 ==> (exists N.
                          forall n n'.
                              N <= n /\ N <= n'
                              ==> mdist (padic_metric p)
                                  (padic_of_rational (q n),
                                   padic_of_rational (q n')) <
                                  e))
            ==> (exists N.
                     forall n n'.
                         N <= n /\ N <= n'
                         ==> mdist (padic_metric p)
                             ((padic_of_rational o inv o q) n,
                              (padic_of_rational o inv o q) n') <
                             d) [sufficient21] by DISCH_THEN ((o) MP_TAC (SPEC `(d:real) * e pow 2`)), hyp, hyp2, hyp3, fold, fact, fact2, hyp4, sufficient22;
            ((forall n. (\n. padic_of_rational (q n)) n IN mspace (padic_metric p))
             ==> cauchy_in (padic_metric p) (\n. padic_of_rational (q n)))
            ==> (exists N.
                     forall n n'.
                         N <= n /\ N <= n'
                         ==> mdist (padic_metric p)
                             ((padic_of_rational o inv o q) n,
                              (padic_of_rational o inv o q) n') <
                             d) [sufficient20] by REWRITE_TAC [cauchy_in; MSPACE_PADIC_METRIC; IN_UNIV], sufficient21;
          qed by FIRST_ASSUM
            ((o)
               ((o) MP_TAC
                  (MATCH_MP (REWRITE_RULE [IMP_CONJ_ALT] CONVERGENT_IMP_CAUCHY_IN)))
               (REWRITE_RULE [padic_topology])), hyp, hyp2, hyp3, fold, fact, fact2, hyp4, sufficient20;
        end;
        forall e.
            &0 < e
            ==> (exists N.
                     forall n n'.
                         N <= n /\ N <= n'
                         ==> mdist (padic_metric p)
                             ((padic_of_rational o inv o q) n,
                              (padic_of_rational o inv o q) n') <
                             e) [sufficient18] by X_GEN_TAC `d:real`, hyp, hyp2, hyp3, fold, fact, fact2, sufficient19;
      qed by REWRITE_TAC [cauchy_in; MSPACE_PADIC_METRIC; IN_UNIV], sufficient18;
      (exists x.
           limit (mtopology (padic_metric p)) (padic_of_rational o inv o q) x
           sequentially)
      ==> (exists y. padic_mul p x y = padic_of_num 1) [second2]
      proof
        forall y.
            limit (mtopology (padic_metric p)) (padic_of_rational o inv o q) y
            sequentially
            ==> padic_mul p x y = padic_of_num 1 [sufficient45]
        proof
          let y be padic;
          assume limit (mtopology (padic_metric p)) (padic_of_rational o inv o q) y
          sequentially [hyp7];
          exists m f.
              ~trivial_limit sequentially /\
              limit (mtopology m) f (padic_mul p x y) sequentially /\
              limit (mtopology m) f (padic_of_num 1) sequentially [sufficient46]
          proof
            take padic_metric p;
            take (\(x,y). padic_mul p x y) o
            (\n. padic_of_rational (q n),padic_of_rational (inv (q n)));
            limit (mtopology (padic_metric p))
            ((\(x,y). padic_mul p x y) o
             (\n. padic_of_rational (q n),padic_of_rational (inv (q n))))
            (padic_mul p x y)
            sequentially /\
            limit (mtopology (padic_metric p))
            ((\(x,y). padic_mul p x y) o
             (\n. padic_of_rational (q n),padic_of_rational (inv (q n))))
            (padic_of_num 1)
            sequentially [sufficient47]
            proof
              thus limit (mtopology (padic_metric p))
              ((\(x,y). padic_mul p x y) o
               (\n. padic_of_rational (q n),padic_of_rational (inv (q n))))
              (padic_mul p x y)
              sequentially
              proof
                padic_mul p x y = (\(x,y). padic_mul p x y) (x,y) [first3] by REWRITE_TAC [];
                limit (mtopology (padic_metric p))
                ((\(x,y). padic_mul p x y) o
                 (\n. padic_of_rational (q n),padic_of_rational (inv (q n))))
                ((\(x,y). padic_mul p x y) (x,y))
                sequentially [second3]
                proof
                  exists top.
                      continuous_map (top,mtopology (padic_metric p))
                      (\(x,y). padic_mul p x y) /\
                      limit top
                      (\n. padic_of_rational (q n),padic_of_rational (inv (q n)))
                      (x,y)
                      sequentially [sufficient53]
                  proof
                    take prod_topology (padic_topology p) (padic_topology p);
                    now [sufficient55]
                      assume limit (padic_topology p) (\x. padic_of_rational (inv (q x))) y
                      sequentially [hyp8];
                      thus limit (prod_topology (padic_topology p) (padic_topology p))
                      (\n. padic_of_rational (q n),padic_of_rational (inv (q n)))
                      (x,y)
                      sequentially by ASM_REWRITE_TAC [LIMIT_PAIRWISE; o_DEF], hyp, hyp2, hyp3, fold, fact, fact2, hyp8;
                    end;
                    limit (prod_topology (padic_topology p) (padic_topology p))
                    (\n. padic_of_rational (q n),padic_of_rational (inv (q n)))
                    (x,y)
                    sequentially [sufficient54] by RULE_ASSUM_TAC (REWRITE_RULE [o_DEF; GSYM padic_topology]), hyp, hyp2, hyp3, fold, fact, fact2, hyp7, sufficient55;
                  qed by SIMP_TAC [CONTINUOUS_MAP_PADIC_MULTIPLICATION; GSYM padic_topology], hyp, hyp2, hyp3, fold, fact, fact2, hyp7, sufficient54;
                qed by MATCH_MP_TAC CONTINUOUS_MAP_LIMIT, sufficient53;
              qed by SUBGOAL_THEN
                `padic_mul p x y = (\(x,y). padic_mul p x y) (x,y)`
                SUBST1_TAC, hyp, hyp2, hyp3, fold, fact, fact2, hyp7, first3, second3;
              thus limit (mtopology (padic_metric p))
              ((\(x,y). padic_mul p x y) o
               (\n. padic_of_rational (q n),padic_of_rational (inv (q n))))
              (padic_of_num 1)
              sequentially
              proof
                now [sufficient52]
                  let n be num;
                  thus (\n. ~(q n = &0) /\ e <= pnorm p (padic_of_rational (q n))) n
                  ==> (\x. padic_of_rational (q x * inv (q x)) = padic_of_num 1) n by SIMP_TAC [REAL_MUL_RINV; padic_of_num];
                end;
                forall x.
                    (\n. ~(q n = &0) /\ e <= pnorm p (padic_of_rational (q n))) x
                    ==> (\x. padic_of_rational (q x * inv (q x)) = padic_of_num 1) x [sufficient51] by X_GEN_TAC `n:num`, hyp, hyp2, hyp3, fold, fact, hyp7, sufficient52;
                eventually (\x. padic_of_rational (q x * inv (q x)) = padic_of_num 1)
                sequentially [sufficient50] by FIRST_X_ASSUM
                  ((o) MATCH_MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ_ALT] EVENTUALLY_MONO))), hyp, hyp2, hyp3, fold, fact, fact2, hyp7, sufficient51;
                padic_of_num 1 IN (:padic) /\
                eventually
                (\x.
                     padic_mul p (padic_of_rational (q x))
                     (padic_of_rational (inv (q x))) =
                     padic_of_num 1)
                sequentially [sufficient49] by ASM_SIMP_TAC [IN_UNIV; PADIC_MUL_OF_RATIONAL; RATIONAL_CLOSED], hyp, hyp2, hyp3, fold, fact, fact2, hyp7, sufficient50;
                padic_of_num 1 IN topspace (mtopology (padic_metric p)) /\
                eventually
                (\x.
                     ((\(x,y). padic_mul p x y) o
                      (\n. padic_of_rational (q n),padic_of_rational (inv (q n))))
                     x =
                     padic_of_num 1)
                sequentially [sufficient48] by REWRITE_TAC [o_DEF; GSYM padic_topology; TOPSPACE_PADIC_TOPOLOGY], sufficient49;
              qed by MATCH_MP_TAC LIMIT_EVENTUALLY, sufficient48;
            end;
          qed by REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY], sufficient47;
        qed by MATCH_MP_TAC (ISPEC `sequentially` LIMIT_METRIC_UNIQUE), sufficient46;
      qed by MATCH_MP_TAC MONO_EXISTS, sufficient45;
      (cauchy_in (padic_metric p) (padic_of_rational o inv o q)
       ==> (exists x.
                limit (mtopology (padic_metric p))
                (padic_of_rational o inv o q)
                x
                sequentially))
      ==> (exists y. padic_mul p x y = padic_of_num 1) [sufficient17] by ANTS_TAC, hyp, hyp2, hyp3, fold, fact, fact2, first, second2;
      (forall s.
           cauchy_in (padic_metric p) s
           ==> (exists x.
                    limit (mtopology (padic_metric p)) s x sequentially))
      ==> (exists y. padic_mul p x y = padic_of_num 1) [sufficient16] by DISCH_THEN
        ((o) MP_TAC (SPEC `padic_of_rational o inv o (q:num->real)`)), hyp, hyp2, hyp3, fold, fact, fact2, sufficient17;
      mcomplete (padic_metric p)
      ==> (exists y. padic_mul p x y = padic_of_num 1) [sufficient15] by REWRITE_TAC [mcomplete], sufficient16;
    qed by MP_TAC (SPEC `p:num` MCOMPLETE_PADIC_METRIC), hyp, hyp2, hyp3, fold, fact, fact2, sufficient15;
  end;
  (exists x'.
       (forall n. rational (x' n)) /\
       limit (padic_topology p) (\n. padic_of_rational (x' n)) x
       sequentially)
  ==> (exists y. padic_mul p x y = padic_of_num 1) [sufficient13] by DISCH_THEN (X_CHOOSE_THEN `q:num->real` STRIP_ASSUME_TAC), hyp, sufficient14;
  (exists x' f.
       (f = (\n. padic_of_rational (x' n)) /\
        (forall n. x' n IN rational)) /\
       limit (padic_topology p) f x sequentially)
  ==> (exists y. padic_mul p x y = padic_of_num 1) [sufficient12] by REWRITE_TAC [GSYM CONJ_ASSOC; UNWIND_THM2; IN], sufficient13;
  (exists f x'.
       (f = (\n. padic_of_rational (x' n)) /\
        (forall n. x' n IN rational)) /\
       limit (padic_topology p) f x sequentially)
  ==> (exists y. padic_mul p x y = padic_of_num 1) [sufficient11] by ONCE_REWRITE_TAC [SWAP_EXISTS_THM], sufficient12;
  (exists f.
       (exists x.
            f = (\n. padic_of_rational (x n)) /\
            (forall n. x n IN rational)) /\
       limit (padic_topology p) f x sequentially)
  ==> (exists y. padic_mul p x y = padic_of_num 1) [sufficient10] by REWRITE_TAC [LEFT_AND_EXISTS_THM], sufficient11;
  (exists f.
       (exists x.
            (forall n. f n = padic_of_rational (x n)) /\
            (forall n. x n IN rational)) /\
       limit (padic_topology p) f x sequentially)
  ==> (exists y. padic_mul p x y = padic_of_num 1) [sufficient9] by ONCE_REWRITE_TAC [GSYM FUN_EQ_THM], sufficient10;
  (exists f.
       (forall n. exists x. f n = padic_of_rational x /\ x IN rational) /\
       limit (padic_topology p) f x sequentially)
  ==> (exists y. padic_mul p x y = padic_of_num 1) [sufficient8] by REWRITE_TAC [SKOLEM_THM; FORALL_AND_THM], sufficient9;
  (exists f.
       (forall n. f n IN IMAGE padic_of_rational rational) /\
       limit (padic_topology p) f x sequentially)
  ==> (exists y. padic_mul p x y = padic_of_num 1) [sufficient7] by REWRITE_TAC [IN_IMAGE], sufficient8;
  (forall x.
       exists f.
           (forall n. f n IN IMAGE padic_of_rational rational) /\
           limit (padic_topology p) f x sequentially)
  ==> (exists y. padic_mul p x y = padic_of_num 1) [sufficient6] by DISCH_THEN ((o) MP_TAC (SPEC `x:padic`)), hyp, sufficient7;
  (forall x.
       exists f.
           (forall n. f n IN prational) /\
           limit (padic_topology p) f x sequentially)
  ==> (exists y. padic_mul p x y = padic_of_num 1) [sufficient5] by REWRITE_TAC [GSYM IMAGE_PADIC_OF_RATIONAL_RATIONAL], sufficient6;
  (:padic) =
  {x | exists f.
           (forall n. f n IN prational) /\
           limit (padic_topology p) f x sequentially}
  ==> (exists y. padic_mul p x y = padic_of_num 1) [sufficient4] by REWRITE_TAC [EXTENSION; IN_UNIV; IN_ELIM_THM], sufficient5;
  mtopology (padic_metric p) closure_of prational =
  {x | x IN mspace (padic_metric p) /\
       (exists f.
            (forall n. f n IN prational INTER mspace (padic_metric p)) /\
            limit (mtopology (padic_metric p)) f x sequentially)}
  ==> (exists y. padic_mul p x y = padic_of_num 1) [sufficient3] by REWRITE_TAC
    [CLOSURE_OF_PRATIONAL;
    MSPACE_PADIC_METRIC;
    GSYM padic_topology;
    INTER_UNIV;
    IN_UNIV], sufficient4;
  exists y. padic_mul p x y = padic_of_num 1 [sufficient2] by MP_TAC
    (ISPECL [`padic_metric p`; `prational`]
       CLOSURE_OF_SEQUENTIALLY), hyp, sufficient3;
  padic_mul p x (@y. padic_mul p x y = padic_of_num 1) = padic_of_num 1 [sufficient] by CONV_TAC SELECT_CONV, hyp, sufficient2;
qed by ASM_REWRITE_TAC [padic_inv], hyp, sufficient;
|miz}));;

let PADIC_MUL_LINV = Miz3_inline.prove
 (`!p x. ~(x = padic_of_num 0)
         ==> padic_mul p (padic_inv p x) x = padic_of_num 1`,
  ("@binding:Examples/padics.ml:1201:4:PADIC_MUL_LINV:0", {miz|forall p x.
    ~(x = padic_of_num 0)
    ==> padic_mul p (padic_inv p x) x = padic_of_num 1 by (ONCE_REWRITE_TAC [PADIC_MUL_SYM] THEN REWRITE_TAC [PADIC_MUL_RINV]);
|miz}));;

let PNORM_INV = Miz3_inline.prove
 (`!p x. pnorm p (padic_inv p x) = inv(pnorm p x)`,
  ("@binding:Examples/padics.ml:1206:4:PNORM_INV:0", {miz|forall p x. pnorm p (padic_inv p x) = inv (pnorm p x)
proof
  let p be num;
  let x be padic;
  cases;
  suppose x = padic_of_num 0 [case_hyp];
  qed by ASM_REWRITE_TAC [REAL_INV_0; PADIC_INV_0; PNORM_0], case_hyp;
  suppose ~(x = padic_of_num 0) [case_hyp2];
    pnorm p (padic_inv p x) * pnorm p x = &1 [sufficient] by ASM_SIMP_TAC [GSYM PNORM_MUL; PADIC_MUL_LINV; PNORM_1], case_hyp2;
  qed by MATCH_MP_TAC (REAL_FIELD `x * y = &1 ==> x = inv y`), sufficient;
end;
|miz}));;
